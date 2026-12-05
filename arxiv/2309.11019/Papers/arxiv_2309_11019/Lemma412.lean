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
public import CslibFrontier.Computability.GenericRAM.Native.BooleanSearch
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Bounds
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Foundations.Data.BitString.Basic
public import Papers.arxiv_2309_11019.Algorithm1
public import Papers.arxiv_2309_11019.Defs
public import Papers.arxiv_2309_11019.KWiseHashEval
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Quantitative
import CslibFrontier.Foundations.Data.BitString.Enumeration
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2309_11019.ExistentialExtractors
import Papers.arxiv_2309_11019.InputReduction

/-!
# Section 4.3 (Part 2b): General Explicit Extractor Constructor (Lemma 4.12)

This module formalizes Lemma 4.12 (`lem:t-wise-independent-extractor-constructive-general`,
`sections/constructions.tex:356-367`) of arXiv:2309.11019 and the shared Algorithm-1 parameter
schedule and resource bounds reused by Theorem 4.13 (`ExplicitExtractor`).

## Main definitions

* `unarySqrt`: polynomial-time unary integer square root (`unarySqrt a = Nat.sqrt a`).
* `lemma412Constructor`, `lemma412Eval`: general Algorithm-1 extractor constructor and
  polynomial-time evaluator for Lemma 4.12.

## Main results

* `isBinaryPolySource_prefix`: prefix projections preserve binary degree-`≤ d` polynomial sources.
* `lem_t_wise_independent_extractor_constructive_general`: **Lemma 4.12** — explicit extractor
  constructor running in time `O((d + 1) ^ C + 2 ^ (C * #{S : Finset (Fin (88 * r + 264)) |
  #S ≤ d} * (g + r + 1) ^ 2))`, extracting `r` bits with error `≤ 2 ^ (-r)`.
-/

public section

namespace Papers.arxiv_2309_11019

open Cslib Cslib.BitString Cslib.GenericRAM Cslib.Probability Cslib.Probability.PMF
open Turing.MultiTapeTM
open scoped Finset ENNReal

/-! ### Unary square root and basic polynomial-source helpers -/

/-- Unary integer square root computed by counting `s ≤ a` with `s * s ≤ a`. -/
@[expose] def unarySqrt (a : ℕ) : ℕ :=
  ((List.range (a + 1)).filter fun s ↦ decide (s * s ≤ a)).length - 1

theorem unarySqrt_eq_sqrt (a : ℕ) : unarySqrt a = Nat.sqrt a := by
  unfold unarySqrt
  have hnodup : ((List.range (a + 1)).filter fun s ↦ decide (s * s ≤ a)).Nodup :=
    List.nodup_range.filter _
  have hto : ((List.range (a + 1)).filter fun s ↦ decide (s * s ≤ a)).toFinset =
      Finset.range (Nat.sqrt a + 1) := by
    ext s
    simp only [List.mem_toFinset, List.mem_filter, List.mem_range, decide_eq_true_eq,
      Finset.mem_range]
    constructor
    · rintro ⟨_, hsq⟩
      exact Nat.lt_succ_of_le (Nat.le_sqrt.mpr hsq)
    · intro hs
      have hle : s ≤ Nat.sqrt a := Nat.lt_succ_iff.mp hs
      exact ⟨Nat.lt_succ_of_le (hle.trans (Nat.sqrt_le_self a)), Nat.le_sqrt.mp hle⟩
  have hlen : ((List.range (a + 1)).filter fun s ↦ decide (s * s ≤ a)).length =
      Nat.sqrt a + 1 := by
    rw [← List.toFinset_card_of_nodup hnodup, hto, Finset.card_range]
  omega

theorem computableInPolyTime_unarySqrt :
    ComputableInPolyTime unarySqrt encUnary encUnary := by
  have htest : ComputableInPolyTime (fun p : ℕ × ℕ ↦ decide (p.2 * p.2 ≤ p.1))
      (encPair encUnary encUnary) encBool := by
    fun_prop
  have hrange : ComputableInPolyTime (fun a : ℕ ↦ List.range (a + 1))
      encUnary (encList encUnary) :=
    ComputableInPolyTime.range.comp
      (ComputableInPolyTime.unary_succ.comp (ComputableInPolyTime.id' (encIn := encUnary)))
  have hfilt := ComputableInPolyTime.filterWith htest
    (ComputableInPolyTime.id' (encIn := encUnary)) hrange
  have hlen := (ComputableInPolyTime.length (enc := encUnary)).comp hfilt
  exact (ComputableInPolyTime.unary_sub.comp
    (hlen.prod (ComputableInPolyTime.const 1))).of_enc_eq fun _ ↦ rfl

/-- Projecting a degree-`d` binary polynomial source onto its first `n₀ ≤ n` coordinates yields a
degree-`d` binary polynomial source on `𝔽₂^{n₀}`. -/
theorem isBinaryPolySource_prefix {n n₀ d : ℕ} (hn₀ : n₀ ≤ n) {X : PMF (BitString n)}
    (hX : IsBinaryPolySource d X) :
    IsBinaryPolySource d (X.map fun x ↦ x ∘ Fin.castLE hn₀) := by
  obtain ⟨m, P, hdeg, hmap⟩ := hX
  refine ⟨m, fun i ↦ P (Fin.castLE hn₀ i), fun i ↦ hdeg (Fin.castLE hn₀ i), ?_⟩
  have hcomm : (zmod2EquivBitString n₀).symm ∘ (fun x : BitString n ↦ x ∘ Fin.castLE hn₀) =
      (fun v : Fin n → ZMod 2 ↦ v ∘ Fin.castLE hn₀) ∘ (zmod2EquivBitString n).symm := by
    funext x i
    rfl
  rw [PMF.map_comp, hcomm, ← PMF.map_comp, hmap, PMF.map_comp]
  rfl

theorem monomialMasks_pos (ℓ d : ℕ) : 1 ≤ (monomialMasks ℓ d).length := by
  rw [length_monomialMasks]
  exact Finset.card_pos.mpr ⟨∅, by simp⟩

theorem card_subsets_min_eq (ℓ d : ℕ) :
    #{S : Finset (Fin ℓ) | #S ≤ min d ℓ} = #{S : Finset (Fin ℓ) | #S ≤ d} := by
  congr 1
  ext S
  have hle : #S ≤ ℓ := by simpa using Finset.card_le_univ S
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  omega

theorem isBinaryPolySourceWithInputs_min_iff {ℓ n₀ d : ℕ} (Y : PMF (BitString n₀)) :
    IsBinaryPolySourceWithInputs (min d ℓ) ℓ Y ↔ IsBinaryPolySourceWithInputs d ℓ Y := by
  rw [isBinaryPolySourceWithInputs_iff_exists_evalPolyMapBits,
    isBinaryPolySourceWithInputs_iff_exists_evalPolyMapBits, monomialMasks_min_eq]

private theorem list_take_ofFn {n n₀ : ℕ} (hn₀ : n₀ ≤ n) (x : BitString n) :
    (List.ofFn x).take n₀ = List.ofFn (x ∘ Fin.castLE hn₀) := by
  refine List.ext_getElem (by simp [hn₀]) fun i hi _ ↦ ?_
  simp only [List.length_take, List.length_ofFn, Nat.min_eq_left hn₀] at hi
  simp

/-! ### Core Algorithm-1 parameter schedule and shared soundness/completeness -/

/-- Target min-entropy threshold `k₀ = 8 * r + 24` for extracting `r` bits. -/
@[expose] def lemma412K0 (r : ℕ) : ℕ := 8 * r + 24

/-- Reduced input length `ℓ = 11 * k₀ = 88 * r + 264` from Input Reduction (Theorem 4.1). -/
@[expose] def lemma412Ell (r : ℕ) : ℕ := 11 * lemma412K0 r

/-- Prefix length `n₀ = g + k₀` used in Lemma 4.12 and Theorem 4.13. -/
@[expose] def lemma412N0 (g r : ℕ) : ℕ := g + lemma412K0 r

/-- Parameter tuple for Algorithm 1 given `(d, g, r)` and a unary budget `N`. -/
@[expose] def lemma412ParamsOfN (d g r N : ℕ) : AlgoParams :=
  let k₀ := lemma412K0 r
  let ℓ := lemma412Ell r
  let d' := min d ℓ
  let n₀ := lemma412N0 g r
  let M := (monomialMasks (effLen ℓ N) d').length
  let t := 2 * (n₀ * M + k₀ + 2)
  (((d', ℓ), (n₀, k₀ - 1)), ((r, r + 1), t))

/-- Closed linear formula for `lemma412Ell`. -/
theorem lemma412Ell_eq_linear (r : ℕ) : lemma412Ell r = 88 * r + 264 := by
  unfold lemma412Ell lemma412K0
  ring

/-- `r ≤ lemma412N0 g r`. -/
theorem le_lemma412N0 (g r : ℕ) : r ≤ lemma412N0 g r := by
  unfold lemma412N0 lemma412K0
  omega

/-- Subtracting `lemma412K0 r + 2` from a budget `B` keeps `lemma412N0` bounded by `B`. -/
theorem lemma412N0_sub_le {B r : ℕ} (h : lemma412K0 r + 2 ≤ B) :
    lemma412N0 (B - (lemma412K0 r + 2)) r ≤ B := by
  unfold lemma412N0
  omega

/-- Polynomial-time computability of `lemma412K0`. -/
theorem computableInPolyTime_lemma412K0 :
    ComputableInPolyTime lemma412K0 encUnary encUnary := by
  unfold lemma412K0
  exact ComputableInPolyTime.unary_add.comp
    ((ComputableInPolyTime.unary_mul.comp
      ((ComputableInPolyTime.const 8).prod ComputableInPolyTime.id')).prod
      (ComputableInPolyTime.const 24))

/-- Polynomial-time computability of `lemma412Ell`. -/
theorem computableInPolyTime_lemma412Ell :
    ComputableInPolyTime lemma412Ell encUnary encUnary := by
  unfold lemma412Ell
  exact ComputableInPolyTime.unary_mul.comp
    ((ComputableInPolyTime.const 11).prod computableInPolyTime_lemma412K0)

/-- Expansion of the two-level Algorithm 1 search-cost factor for `lemma412ParamsOfN`. -/
theorem lemma412ParamsOfN_searchCost_eq (d g r N : ℕ) :
    let p := lemma412ParamsOfN d g r N
    let M := (monomialMasks (effLen (lemma412Ell r) N) (min d (lemma412Ell r))).length
    let n₀ := lemma412N0 g r
    let t := 2 * (n₀ * M + lemma412K0 r + 2)
    (2 ^ (p.2.2 * max p.1.2.1 p.2.1.1) + 1) *
        (2 ^ (p.1.2.1 * (monomialMasks (effLen p.1.1.2 N) p.1.1.1).length) + 1) =
      (2 ^ (t * max n₀ r) + 1) * (2 ^ (n₀ * M) + 1) := rfl

/-- Shared soundness and completeness of Algorithm 1 under the Lemma 4.12 parameter schedule
for any unary budget `N ≥ 2 ^ lemma412Ell r`. -/
theorem algo1_extractor_of_params {d g r N n : ℕ} {k : ℝ}
    (hN : 2 ^ lemma412Ell r ≤ N) (hn₀ : lemma412N0 g r ≤ n) (hk : (n : ℝ) - g ≤ k)
    (hr : 4 * (d : ℝ) + Real.logb 2 ((g : ℝ) + 1) ≤ (r : ℝ)) :
    let p := lemma412ParamsOfN d g r N
    let setup := kWiseSetup p.1.2.1 p.2.1.1 p.2.2
    ∃ seed : List Bool,
      algo1Search ((p, N), setup) = some seed ∧
      seed.length = p.2.2 * p.1.2.1 ∧
      IsSeedlessExtractor
        (fun x : BitString n ↦
          bitsToBitString r (kWiseEval p.1.2.1 r p.2.2 setup seed ((List.ofFn x).take p.1.2.1)))
        (BinaryPolySources n d k) ((2 : ℝ) ^ (-(r : ℝ))) := by
  classical
  set k₀ := lemma412K0 r
  set ℓ := lemma412Ell r
  set d' := min d ℓ
  set n₀ := lemma412N0 g r
  set M := (monomialMasks (effLen ℓ N) d').length
  set t := 2 * (n₀ * M + k₀ + 2)
  set p := lemma412ParamsOfN d g r N
  set setup := kWiseSetup n₀ r t
  have heff : effLen ℓ N = ℓ := effLen_eq_of_pow_le hN
  have hM_eq : M = #{S : Finset (Fin ℓ) | #S ≤ d} := by
    dsimp only [M, d']
    rw [heff, length_monomialMasks, card_subsets_min_eq]
  have hM_pos : 1 ≤ M := by
    simp only [M]; exact monomialMasks_pos _ _
  have hmax : max n₀ r = n₀ := max_eq_left (by simp only [n₀, lemma412N0, lemma412K0]; omega)
  have hk₀_le : k₀ - 1 ≤ ℓ := by simp only [ℓ, lemma412Ell, k₀, lemma412K0]; omega
  have hr_le : r ≤ ℓ := by simp only [ℓ, lemma412Ell, lemma412K0]; omega
  have hq_le : r + 1 ≤ ℓ := by simp only [ℓ, lemma412Ell, lemma412K0]; omega
  -- Step 1: Completeness via Lemma 4.8 + Lemma 4.11 + `algo1Search_complete`.
  have hex : ∃ seed : List Bool, algo1Search ((p, N), setup) = some seed := by
    refine algo1Search_complete (p := p) (N := N) (setup := setup) hN hk₀_le hr_le hq_le ?_
    obtain ⟨S_all, hS_all, hS_card⟩ := card_binaryPolySourcesWithInputs_le ℓ n₀ d'
    let C : Finset (PMF (BitString n₀)) := S_all.filter fun Y ↦ ((k₀ - 1 : ℕ) : ℝ) ≤ minEntropy Y
    have hh := lem_k_wise_independence_enumeration.1 n₀ r t
    set ε' : ℝ := (2 : ℝ) ^ (-((r + 1 : ℕ) : ℝ))
    have hε'_pos : 0 < ε' := by positivity
    have hε'_le1 : ε' ≤ 1 := by
      dsimp only [ε']
      exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
        (neg_nonpos.mpr (Nat.cast_nonneg _))
    have ht2 : 2 ≤ t := by simp only [t, k₀, lemma412K0]; omega
    have ht_bound : 2 * Real.logb 2 (((k₀ - 1 : ℕ) : ℝ) + C.card) ≤ (t : ℝ) := by
      have hC_le : C.card ≤ 2 ^ (n₀ * M) := by
        dsimp only [C]
        have h1 := (Finset.card_filter_le S_all fun Y ↦ ((k₀ - 1 : ℕ) : ℝ) ≤ minEntropy Y).trans
          hS_card
        rwa [card_subsets_min_eq ℓ d, ← hM_eq] at h1
      have hsum_le : ((k₀ - 1 : ℕ) : ℝ) + (C.card : ℝ) ≤ (2 : ℝ) ^ (n₀ * M + k₀ + 1) := by
        have h1 : (k₀ - 1 : ℕ) ≤ 2 ^ k₀ := (Nat.sub_le k₀ 1).trans (Nat.lt_two_pow_self.le)
        have h2 : 2 ^ k₀ ≤ 2 ^ (n₀ * M + k₀) :=
          Nat.pow_le_pow_right two_pos (Nat.le_add_left k₀ (n₀ * M))
        have h3 : 2 ^ (n₀ * M) ≤ 2 ^ (n₀ * M + k₀) :=
          Nat.pow_le_pow_right two_pos (Nat.le_add_right (n₀ * M) k₀)
        have hnat : (k₀ - 1) + C.card ≤ 2 ^ (n₀ * M + k₀ + 1) := by
          rw [pow_succ]; omega
        exact_mod_cast hnat
      have hpos_arg : (0 : ℝ) < ((k₀ - 1 : ℕ) : ℝ) + (C.card : ℝ) := by
        have hk1 : 1 ≤ k₀ - 1 := by simp only [k₀, lemma412K0]; omega
        have : (1 : ℝ) ≤ ((k₀ - 1 : ℕ) : ℝ) := by exact_mod_cast hk1
        linarith [Nat.cast_nonneg (α := ℝ) C.card]
      have hlog := Real.logb_le_logb_of_le (b := 2) (by norm_num) hpos_arg hsum_le
      rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hlog
      have hcast : ((n₀ * M + k₀ + 1 : ℕ) : ℝ) ≤ (n₀ * M + k₀ + 2 : ℕ) := by
        exact_mod_cast Nat.le_succ _
      have ht_cast : (t : ℝ) = 2 * ((n₀ * M + k₀ + 2 : ℕ) : ℝ) := by
        simp only [t]; push_cast; ring
      linarith
    have hm_bound : (r : ℝ) ≤ ((k₀ - 1 : ℕ) : ℝ) - 2 * Real.logb 2 ε'⁻¹ -
        Real.logb 2 (t : ℝ) - 2 := by
      have hlog_eps : Real.logb 2 ε'⁻¹ = (r : ℝ) + 1 := by
        dsimp only [ε']
        rw [← Real.rpow_neg two_pos.le, neg_neg, Real.logb_rpow two_pos (by norm_num)]
        push_cast; ring
      -- Show `(t : ℝ) ≤ 2 ^ (5 * r + 19)` from `hr`.
      have hlog_g_nonneg : 0 ≤ Real.logb 2 ((g : ℝ) + 1) :=
        Real.logb_nonneg (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) g])
      have hd_le : 4 * (d : ℝ) ≤ (r : ℝ) := by linarith
      have hg_le : (g : ℝ) + 1 ≤ (2 : ℝ) ^ (r : ℝ) := by
        have hpos : (0 : ℝ) < (g : ℝ) + 1 := by positivity
        rw [← Real.rpow_logb two_pos (by norm_num) hpos]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      have hn₀_le : (n₀ : ℝ) ≤ (2 : ℝ) ^ ((r : ℝ) + 5) := by
        have hr_pow : (r : ℝ) + 1 ≤ (2 : ℝ) ^ (r : ℝ) := by
          rw [Real.rpow_natCast]
          exact_mod_cast Nat.lt_two_pow_self
        have hk₀_le_pow : (k₀ : ℝ) ≤ 24 * (2 : ℝ) ^ (r : ℝ) := by
          have hk₀_eq : (k₀ : ℝ) = 8 * (r : ℝ) + 24 := by
            simp only [k₀, lemma412K0]; push_cast; ring
          linarith
        have hn₀_eq : (n₀ : ℝ) = (g : ℝ) + (k₀ : ℝ) := by
          simp only [n₀, lemma412N0]; push_cast; ring
        have h25 : (2 : ℝ) ^ ((r : ℝ) + 5) = 32 * (2 : ℝ) ^ (r : ℝ) := by
          rw [Real.rpow_add two_pos, show (2 : ℝ) ^ (5 : ℝ) = 32 by norm_num]; ring
        linarith
      have hM_le : (M : ℝ) ≤ (2 : ℝ) ^ ((3.5 : ℝ) * (r : ℝ) + 6) := by
        rw [hM_eq]
        have h1 := card_subsets_le_rpow_bound (11 * k₀) d (α := (1 : ℝ) / 64)
          (by norm_num) (by norm_num)
        have h65 : (1 + (1 : ℝ) / 64) ^ 44 ≤ 2 := by norm_num
        have hpow44 : (1 + (1 : ℝ) / 64) ^ (11 * k₀) ≤ (2 : ℝ) ^ ((k₀ : ℝ) / 4) := by
          have h4 : ((1 + (1 : ℝ) / 64) ^ (11 * k₀)) ^ 4 ≤ ((2 : ℝ) ^ ((k₀ : ℝ) / 4)) ^ 4 := by
            rw [← pow_mul, show 11 * k₀ * 4 = 44 * k₀ by ring, pow_mul,
              ← Real.rpow_natCast ((2 : ℝ) ^ ((k₀ : ℝ) / 4)) 4, ← Real.rpow_mul two_pos.le,
              show (k₀ : ℝ) / 4 * (4 : ℕ) = (k₀ : ℝ) by push_cast; ring, Real.rpow_natCast]
            exact pow_le_pow_left₀ (by positivity) h65 k₀
          exact le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) (by positivity) h4
        have h64 : ((1 : ℝ) / 64)⁻¹ ^ d = (2 : ℝ) ^ (6 * (d : ℝ)) := by
          rw [one_div, inv_inv, show (64 : ℝ) = (2 : ℝ) ^ 6 by norm_num, ← pow_mul,
            ← Real.rpow_natCast]; push_cast; ring_nf
        have hk₀_div : (k₀ : ℝ) / 4 = 2 * (r : ℝ) + 6 := by
          simp only [k₀, lemma412K0]; push_cast; ring
        calc (#{S : Finset (Fin ℓ) | #S ≤ d} : ℝ)
            ≤ ((1 : ℝ) / 64)⁻¹ ^ d * (1 + (1 : ℝ) / 64) ^ (11 * k₀) := h1
          _ ≤ (2 : ℝ) ^ (6 * (d : ℝ)) * (2 : ℝ) ^ ((k₀ : ℝ) / 4) := by
              rw [h64]; gcongr
          _ = (2 : ℝ) ^ (6 * (d : ℝ) + (k₀ : ℝ) / 4) := (Real.rpow_add two_pos _ _).symm
          _ ≤ (2 : ℝ) ^ ((3.5 : ℝ) * (r : ℝ) + 6) := by
              refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
              linarith
      have ht_le_pow : (t : ℝ) ≤ (2 : ℝ) ^ (5 * (r : ℝ) + 19) := by
        have ht_le8 : (t : ℝ) ≤ 8 * ((n₀ : ℝ) * (M : ℝ)) := by
          have hk2 : k₀ + 2 ≤ 2 * n₀ := by simp only [n₀, lemma412N0, k₀, lemma412K0]; omega
          have hn₀M : n₀ ≤ n₀ * M := Nat.le_mul_of_pos_right n₀ hM_pos
          have hnm : n₀ * M + k₀ + 2 ≤ 4 * (n₀ * M) := by omega
          have ht_nat : t ≤ 8 * (n₀ * M) := by dsimp only [t]; omega
          exact_mod_cast ht_nat
        calc (t : ℝ) ≤ 8 * ((n₀ : ℝ) * (M : ℝ)) := ht_le8
          _ ≤ 8 * ((2 : ℝ) ^ ((r : ℝ) + 5) * (2 : ℝ) ^ ((3.5 : ℝ) * (r : ℝ) + 6)) := by
              gcongr
          _ = (2 : ℝ) ^ ((4.5 : ℝ) * (r : ℝ) + 14) := by
              rw [← Real.rpow_add two_pos, show (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) by norm_num,
                ← Real.rpow_add two_pos]; congr 1; ring
          _ ≤ (2 : ℝ) ^ (5 * (r : ℝ) + 19) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num)
                (by linarith [Nat.cast_nonneg (α := ℝ) r])
      have hlog_t : Real.logb 2 (t : ℝ) ≤ 5 * (r : ℝ) + 19 := by
        have ht_pos : (0 : ℝ) < (t : ℝ) := by positivity
        have h := Real.logb_le_logb_of_le (b := 2) (by norm_num) ht_pos ht_le_pow
        rwa [Real.logb_rpow two_pos (by norm_num)] at h
      have hk₀_sub : ((k₀ - 1 : ℕ) : ℝ) = 8 * (r : ℝ) + 23 := by
        have h1 : k₀ - 1 = 8 * r + 23 := by simp only [k₀, lemma412K0]; omega
        rw [h1]; push_cast; ring
      linarith
    obtain ⟨s, hs⟩ := lem_t_wise_independent_general_family_extractor hh C
      (Nat.cast_nonneg _) hε'_pos hε'_le1 ht2 ht_bound hm_bound
      (fun Y hY ↦ (Finset.mem_filter.mp hY).2)
    refine ⟨s, fun Y ⟨⟨m', hm', hY_poly⟩, hY_min⟩ ↦ ?_⟩
    have hY_mem : Y ∈ C :=
      Finset.mem_filter.mpr ⟨(hS_all Y).mp (hY_poly.mono_inputs hm'), hY_min⟩
    exact hs Y hY_mem
  obtain ⟨seed, hseed⟩ := hex
  -- Step 2: Soundness via `algo1Search_sound`, Claim 4.10, Theorem 4.1, Fact 3.1.
  obtain ⟨hlen_s, hsound⟩ := algo1Search_sound (p := p) (N := N) (setup := setup)
    hN hk₀_le hr_le hq_le hseed
  change seed.length = p.2.2 * max n₀ r at hlen_s
  rw [hmax] at hlen_s
  refine ⟨seed, hseed, hlen_s, fun X ⟨hX_poly, hX_min⟩ ↦ ?_⟩
  let proj : BitString n → BitString n₀ := fun x ↦ x ∘ Fin.castLE hn₀
  let f : BitString n₀ → BitString r := fun y ↦
    bitsToBitString r (kWiseEval n₀ r t setup seed (List.ofFn y))
  have hmap_eq : X.map (fun x : BitString n ↦
        bitsToBitString r (kWiseEval n₀ r t setup seed ((List.ofFn x).take n₀))) =
      (X.map proj).map f := by
    rw [PMF.map_comp]
    have hfn : (fun x : BitString n ↦
        bitsToBitString r (kWiseEval n₀ r t setup seed ((List.ofFn x).take n₀))) = f ∘ proj := by
      funext x
      simp only [Function.comp_apply, f, proj, list_take_ofFn hn₀]
    rw [hfn]
  change dist (X.map (fun x : BitString n ↦
    bitsToBitString r (kWiseEval n₀ r t setup seed ((List.ofFn x).take n₀)))) _ ≤ _
  rw [hmap_eq]
  have hX0_poly : IsBinaryPolySource d (X.map proj) := isBinaryPolySource_prefix hn₀ hX_poly
  have hX0_min : (k₀ : ℝ) ≤ minEntropy (X.map proj) := by
    have h1 := minEntropy_prefix_ge hn₀ X
    have hn₀_cast : (n₀ : ℝ) = (g : ℝ) + (k₀ : ℝ) := by
      simp only [n₀, lemma412N0]; push_cast; ring
    linarith
  obtain ⟨Z, hZ_conv, hXZ⟩ := lem_new_input_reduction_lemma hX0_poly hX0_min
  have hZ_ext : dist (Z.map f) (PMF.uniformOfFintype (BitString r)) ≤
      (2 : ℝ) ^ (-((r + 1 : ℕ) : ℝ)) := by
    refine fact_convex_combination (C := BinaryPolySourcesBounded n₀ d ℓ ((k₀ : ℝ) - 1))
      (fun Y ⟨⟨m', hm', hY_poly⟩, hY_min⟩ ↦ ?_) hZ_conv
    have hY_d' : IsBinaryPolySourceWithInputs d' ℓ Y :=
      (isBinaryPolySourceWithInputs_min_iff Y).mpr (hY_poly.mono_inputs hm')
    have hk₀_cast : ((k₀ - 1 : ℕ) : ℝ) = (k₀ : ℝ) - 1 := by
      have : 1 ≤ k₀ := by simp only [k₀, lemma412K0]; omega
      rw [Nat.cast_sub this, Nat.cast_one]
    exact hsound Y ⟨⟨ℓ, le_rfl, hY_d'⟩, hk₀_cast ▸ hY_min⟩
  have h2k_le : (2 : ℝ) ^ (-(k₀ : ℝ)) ≤ (2 : ℝ) ^ (-((r + 1 : ℕ) : ℝ)) := by
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have hk_ge : r + 1 ≤ k₀ := by simp only [k₀, lemma412K0]; omega
    have : ((r + 1 : ℕ) : ℝ) ≤ (k₀ : ℝ) := by exact_mod_cast hk_ge
    linarith
  have htwo_half : (2 : ℝ) ^ (-((r + 1 : ℕ) : ℝ)) + (2 : ℝ) ^ (-((r + 1 : ℕ) : ℝ)) =
      (2 : ℝ) ^ (-(r : ℝ)) := by
    rw [← two_mul, show (-((r + 1 : ℕ) : ℝ)) = -1 + -(r : ℝ) by push_cast; ring,
      Real.rpow_add two_pos, ← mul_assoc, Real.rpow_neg_one, mul_inv_cancel₀ two_ne_zero, one_mul]
  calc dist ((X.map proj).map f) (PMF.uniformOfFintype (BitString r))
      ≤ dist ((X.map proj).map f) (Z.map f) +
          dist (Z.map f) (PMF.uniformOfFintype (BitString r)) := dist_triangle _ _ _
    _ ≤ dist (X.map proj) Z + dist (Z.map f) (PMF.uniformOfFintype (BitString r)) := by
          gcongr; exact dist_map_le _ _ f
    _ ≤ (2 : ℝ) ^ (-(k₀ : ℝ)) + (2 : ℝ) ^ (-((r + 1 : ℕ) : ℝ)) := by linarith
    _ ≤ (2 : ℝ) ^ (-(r : ℝ)) := by linarith

/-! ### Lemma 4.12: General explicit extractor constructor -/

/-- Executable constructor for Lemma 4.12 (`lem:t-wise-independent-extractor-constructive-general`):
computes `N = 2 ^ (88 * r + 264)`, builds the `t`-wise independent field modulus `setup`, and runs
Algorithm 1 to return `(setup, seed)`. -/
@[expose] def lemma412Constructor (d g r : ℕ) : List Bool × List Bool :=
  let N := 2 ^ lemma412Ell r
  let p := lemma412ParamsOfN d g r N
  let setup := kWiseSetup p.1.2.1 p.2.1.1 p.2.2
  let seed := (algo1Search ((p, N), setup)).getD []
  (setup, seed)

/-- Polynomial-time evaluator for an extractor produced by `lemma412Constructor`: recovers
`t = seed.length / n₀` and evaluates `kWiseEval n₀ r t setup seed` on the first `n₀` bits of `x`. -/
@[expose] def lemma412Eval (g r : ℕ) (setup seed x : List Bool) : List Bool :=
  let n₀ := lemma412N0 g r
  let t := seed.length / n₀
  kWiseEval n₀ r t setup seed (x.take n₀)

theorem computableInPolyTime_lemma412Eval :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × ((List Bool × List Bool) × List Bool) ↦
        lemma412Eval p.1.1 p.1.2 p.2.1.1 p.2.1.2 p.2.2)
      (encPair (encPair encUnary encUnary)
        (encPair (encPair encBits encBits) encBits)) encBits := by
  have hp1 := ComputableInPolyTime.fst (encPair encUnary encUnary)
    (encPair (encPair encBits encBits) encBits)
  have hp2 := ComputableInPolyTime.snd (encPair encUnary encUnary)
    (encPair (encPair encBits encBits) encBits)
  have hg := (ComputableInPolyTime.fst encUnary encUnary).comp hp1
  have hr := (ComputableInPolyTime.snd encUnary encUnary).comp hp1
  have hss := (ComputableInPolyTime.fst (encPair encBits encBits) encBits).comp hp2
  have hx := (ComputableInPolyTime.snd (encPair encBits encBits) encBits).comp hp2
  have hsetup := (ComputableInPolyTime.fst encBits encBits).comp hss
  have hseed := (ComputableInPolyTime.snd encBits encBits).comp hss
  have hn₀ : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × ((List Bool × List Bool) × List Bool) ↦ lemma412N0 p.1.1 p.1.2)
      (encPair (encPair encUnary encUnary) (encPair (encPair encBits encBits) encBits))
      encUnary := by
    unfold lemma412N0 lemma412K0
    exact ComputableInPolyTime.unary_add.comp (hg.prod (ComputableInPolyTime.unary_add.comp
      ((ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const 8).prod hr)).prod
        (ComputableInPolyTime.const 24))))
  have hseed_len := ((ComputableInPolyTime.length (enc := encBool)).comp
    ComputableInPolyTime.bitsToList).comp hseed
  have ht := ComputableInPolyTime.unary_div.comp (hseed_len.prod hn₀)
  have hx_take := ComputableInPolyTime.bitsTakeWithInput hx hn₀
  exact (computableInPolyTime_kWiseEval.comp
    (((hn₀.prod hr).prod ht).prod ((hsetup.prod hseed).prod hx_take))).of_enc_eq fun _ ↦ rfl

theorem computableInPolyTime_lemma412ParamsOfN :
    ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × ℕ) × ℕ ↦ lemma412ParamsOfN p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encUnary encUnary) encUnary) encUnary) encAlgoParams := by
  have hp1 := ComputableInPolyTime.fst (encPair (encPair encUnary encUnary) encUnary) encUnary
  have hN := ComputableInPolyTime.snd (encPair (encPair encUnary encUnary) encUnary) encUnary
  have hp11 := (ComputableInPolyTime.fst (encPair encUnary encUnary) encUnary).comp hp1
  have hd := (ComputableInPolyTime.fst encUnary encUnary).comp hp11
  have hg := (ComputableInPolyTime.snd encUnary encUnary).comp hp11
  have hr := (ComputableInPolyTime.snd (encPair encUnary encUnary) encUnary).comp hp1
  have hk₀ : ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × ℕ ↦ lemma412K0 p.1.2)
      (encPair (encPair (encPair encUnary encUnary) encUnary) encUnary) encUnary := by
    unfold lemma412K0
    exact ComputableInPolyTime.unary_add.comp
      ((ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const 8).prod hr)).prod
        (ComputableInPolyTime.const 24))
  have hℓ_raw : ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × ℕ ↦ lemma412Ell p.1.2)
      (encPair (encPair (encPair encUnary encUnary) encUnary) encUnary) encUnary := by
    unfold lemma412Ell
    exact ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const 11).prod hk₀)
  have hd' := ComputableInPolyTime.unary_min.comp (hd.prod hℓ_raw)
  have hn₀ : ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × ℕ ↦ lemma412N0 p.1.1.2 p.1.2)
      (encPair (encPair (encPair encUnary encUnary) encUnary) encUnary) encUnary := by
    unfold lemma412N0
    exact ComputableInPolyTime.unary_add.comp (hg.prod hk₀)
  have hℓ_eff : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × ℕ) × ℕ ↦ effLen (lemma412Ell p.1.2) p.2)
      (encPair (encPair (encPair encUnary encUnary) encUnary) encUnary) encUnary :=
    computableInPolyTime_effLen.comp (hℓ_raw.prod hN)
  have hN_pb : PolyBounded
      (fun p : ((ℕ × ℕ) × ℕ) × ℕ ↦
        (encPair (encPair (encPair encUnary encUnary) encUnary) encUnary p).length)
      (fun p ↦ p.2 + 1) :=
    hN.polyBounded.add (.const 1)
  have hmasks : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × ℕ) × ℕ ↦
        monomialMasks (effLen (lemma412Ell p.1.2) p.2) (min p.1.1.1 (lemma412Ell p.1.2)))
      (encPair (encPair (encPair encUnary encUnary) encUnary) encUnary) (encList encBits) :=
    computableInPolyTime_monomialMasks_of_polyBounded hℓ_eff hd'
      (hN_pb.mono fun p ↦ two_pow_effLen_le _ _)
  have hM := (ComputableInPolyTime.length (enc := encBits)).comp hmasks
  have ht := ComputableInPolyTime.unary_mul.comp
    ((ComputableInPolyTime.const 2).prod
      (ComputableInPolyTime.unary_add.comp
        ((ComputableInPolyTime.unary_add.comp
          ((ComputableInPolyTime.unary_mul.comp (hn₀.prod hM)).prod hk₀)).prod
          (ComputableInPolyTime.const 2))))
  have hk₀_pred := ComputableInPolyTime.unary_sub.comp
    (hk₀.prod (ComputableInPolyTime.const 1))
  have hr_succ := ComputableInPolyTime.unary_succ.comp hr
  exact ((((hd'.prod hℓ_raw).prod (hn₀.prod hk₀_pred)).prod ((hr.prod hr_succ).prod ht))).of_enc_eq
    fun _ ↦ rfl

/-- Core `ComputableInO` composition of `kWiseSetup` and `algo1Search` on `(((d, g), r), N)`:
shared between Lemma 4.12 (`N = 2 ^ ℓ`) and Theorem 4.13 (`N = n`). -/
theorem computableInO_runFromN :
    ∃ ov : (((ℕ × ℕ) × ℕ) × ℕ) → ℕ,
      PolyBounded
        (fun q : ((ℕ × ℕ) × ℕ) × ℕ ↦
          (encPair (encPair (encPair encUnary encUnary) encUnary) encUnary q).length) ov ∧
      ComputableInO
        (fun q : ((ℕ × ℕ) × ℕ) × ℕ ↦
          let p := lemma412ParamsOfN q.1.1.1 q.1.1.2 q.1.2 q.2
          let setup := kWiseSetup p.1.2.1 p.2.1.1 p.2.2
          let seed := (algo1Search ((p, q.2), setup)).getD []
          (setup, seed))
        (encPair (encPair (encPair encUnary encUnary) encUnary) encUnary)
        (encPair encBits encBits)
        (fun q ↦
          let p := lemma412ParamsOfN q.1.1.1 q.1.1.2 q.1.2 q.2
          let M := (monomialMasks (effLen p.1.1.2 q.2) p.1.1.1).length
          (2 ^ (p.2.2 * max p.1.2.1 p.2.1.1) + 1) * (2 ^ (p.1.2.1 * M) + 1) * ov q)
        ov := by
  let encQ := encPair (encPair (encPair encUnary encUnary) encUnary) encUnary
  obtain ⟨ovS, hovS, hsetupO⟩ := lem_k_wise_independence_enumeration.2.1
  obtain ⟨ovA, hovA, halgoO⟩ := computableInO_algo1Search
  have hp_poly := computableInPolyTime_lemma412ParamsOfN
  have hN_poly := ComputableInPolyTime.snd (encPair (encPair encUnary encUnary) encUnary) encUnary
  have hsetupArg : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × ℕ) × ℕ ↦
        let p := lemma412ParamsOfN q.1.1.1 q.1.1.2 q.1.2 q.2
        ((p.1.2.1, p.2.1.1), p.2.2))
      encQ (encPair (encPair encUnary encUnary) encUnary) := by
    have hp1 := (ComputableInPolyTime.fst
      (encPair (encPair encUnary encUnary) (encPair encUnary encUnary))
      (encPair (encPair encUnary encUnary) encUnary)).comp hp_poly
    have hp2 := (ComputableInPolyTime.snd
      (encPair (encPair encUnary encUnary) (encPair encUnary encUnary))
      (encPair (encPair encUnary encUnary) encUnary)).comp hp_poly
    have hp12 := (ComputableInPolyTime.snd (encPair encUnary encUnary)
      (encPair encUnary encUnary)).comp hp1
    have hp21 := (ComputableInPolyTime.fst (encPair encUnary encUnary) encUnary).comp hp2
    have hn₀ := (ComputableInPolyTime.fst encUnary encUnary).comp hp12
    have hr := (ComputableInPolyTime.fst encUnary encUnary).comp hp21
    have ht := (ComputableInPolyTime.snd (encPair encUnary encUnary) encUnary).comp hp2
    exact (hn₀.prod hr).prod ht
  obtain ⟨Tp, Sp, hTp, hSp, hpO⟩ := (hp_poly.prod hN_poly).exists_computableInO
  obtain ⟨Ta, Sa, hTa, hSa, haO⟩ := hsetupArg.exists_computableInO
  have hsetup_step := hsetupO.comp haO
  have hctx_step := hpO.prod hsetup_step
  have hsetup_copy := (ComputableInO.snd (encPair encAlgoParams encUnary) encBits).comp_linear
    hctx_step
  have halgo_step := halgoO.comp hctx_step
  have hpost : ComputableInPolyTime
      (fun r : List Bool × Option (List Bool) ↦ (r.1, r.2.getD []))
      (encPair encBits BooleanSearch.encResult) (encPair encBits encBits) := by
    have h1 := ComputableInPolyTime.fst encBits BooleanSearch.encResult
    have h2 := ComputableInPolyTime.snd encBits BooleanSearch.encResult
    have hget := ComputableInPolyTime.optionGetDWithInput h2
      (ComputableInPolyTime.const (α := List Bool × Option (List Bool)) ([] : List Bool))
    exact h1.prod (ComputableInPolyTime.listToBits.comp hget)
  obtain ⟨Tpo, Spo, hTpo, hSpo, hpoO⟩ := hpost.exists_computableInO
  have hfull := hpoO.comp (hsetup_copy.prod halgo_step)
  -- Establish polynomial bounds on intermediate encoded lengths.
  have hlen_a := hsetupArg.polyBounded_length
  have hlen_pN := (hp_poly.prod hN_poly).polyBounded_length
  obtain ⟨cS, hS_out⟩ := hsetup_step.length_le
  have hS_setup_pb : PolyBounded (fun q ↦ (encQ q).length)
      (fun q ↦ Sa q + ovS (((lemma412ParamsOfN q.1.1.1 q.1.1.2 q.1.2 q.2).1.2.1,
        (lemma412ParamsOfN q.1.1.1 q.1.1.2 q.1.2 q.2).2.1.1),
        (lemma412ParamsOfN q.1.1.1 q.1.1.2 q.1.2 q.2).2.2)) :=
    hSa.add (hovS.comp hlen_a)
  have hlen_ctx : PolyBounded (fun q ↦ (encQ q).length)
      (fun q ↦ (encOuterCtx ((lemma412ParamsOfN q.1.1.1 q.1.1.2 q.1.2 q.2, q.2),
        kWiseSetup (lemma412ParamsOfN q.1.1.1 q.1.1.2 q.1.2 q.2).1.2.1
          (lemma412ParamsOfN q.1.1.1 q.1.1.2 q.1.2 q.2).2.1.1
          (lemma412ParamsOfN q.1.1.1 q.1.1.2 q.1.2 q.2).2.2)).length) := by
    refine (((PolyBounded.const 3).mul hlen_pN).add
      (((PolyBounded.const cS).mul (hS_setup_pb.add (.const 1))).add (.const 2))).mono fun q ↦ ?_
    have ho := hS_out q
    dsimp only [Function.comp_apply] at ho
    change (encPair (encPair encAlgoParams encUnary) encBits _).length ≤ _
    rw [length_encPair]
    dsimp only
    omega
  obtain ⟨cA, hA_out⟩ := halgo_step.length_le
  have hS_algo_pb : PolyBounded (fun q ↦ (encQ q).length)
      (fun q ↦ (Sp q + (Sa q + ovS (((lemma412ParamsOfN q.1.1.1 q.1.1.2 q.1.2 q.2).1.2.1,
        (lemma412ParamsOfN q.1.1.1 q.1.1.2 q.1.2 q.2).2.1.1),
        (lemma412ParamsOfN q.1.1.1 q.1.1.2 q.1.2 q.2).2.2))) +
        ovA ((lemma412ParamsOfN q.1.1.1 q.1.1.2 q.1.2 q.2, q.2),
          kWiseSetup (lemma412ParamsOfN q.1.1.1 q.1.1.2 q.1.2 q.2).1.2.1
            (lemma412ParamsOfN q.1.1.1 q.1.1.2 q.1.2 q.2).2.1.1
            (lemma412ParamsOfN q.1.1.1 q.1.1.2 q.1.2 q.2).2.2)) :=
    (hSp.add hS_setup_pb).add (hovA.comp hlen_ctx)
  let pairOut (q : ((ℕ × ℕ) × ℕ) × ℕ) : List Bool × Option (List Bool) :=
    let p := lemma412ParamsOfN q.1.1.1 q.1.1.2 q.1.2 q.2
    let setup := kWiseSetup p.1.2.1 p.2.1.1 p.2.2
    (setup, algo1Search ((p, q.2), setup))
  have hlen_pair : PolyBounded (fun q ↦ (encQ q).length)
      (fun q ↦ (encPair encBits BooleanSearch.encResult (pairOut q)).length) := by
    refine ((((PolyBounded.const 2).mul ((PolyBounded.const cS).mul
      (hS_setup_pb.add (.const 1)))).add
      ((PolyBounded.const cA).mul (hS_algo_pb.add (.const 1)))).add (.const 4)).mono fun q ↦ ?_
    have hs := hS_out q
    have ha := hA_out q
    dsimp only [Function.comp_apply] at hs ha
    simp only [pairOut, length_encPair]
    omega
  let ov : (((ℕ × ℕ) × ℕ) × ℕ) → ℕ := fun q ↦
    let p := lemma412ParamsOfN q.1.1.1 q.1.1.2 q.1.2 q.2
    let setup := kWiseSetup p.1.2.1 p.2.1.1 p.2.2
    2 * (Tp q + Sp q + Ta q + Sa q + ovS ((p.1.2.1, p.2.1.1), p.2.2) +
      ovA ((p, q.2), setup) + Tpo (pairOut q) + Spo (pairOut q)) + 1
  have hov : PolyBounded (fun q ↦ (encQ q).length) ov :=
    ((PolyBounded.const 2).mul
      (((((((hTp.add hSp).add hTa).add hSa).add (hovS.comp hlen_a)).add
        (hovA.comp hlen_ctx)).add (hTpo.comp hlen_pair)).add (hSpo.comp hlen_pair))).add (.const 1)
  refine ⟨ov, hov, hfull.mono_le (fun q ↦ ?_) (fun q ↦ ?_)⟩
  · dsimp only [Function.comp_apply, ov, pairOut]
    set p := lemma412ParamsOfN q.1.1.1 q.1.1.2 q.1.2 q.2
    set setup := kWiseSetup p.1.2.1 p.2.1.1 p.2.2
    set M := (monomialMasks (effLen p.1.1.2 q.2) p.1.1.1).length
    set P1 := 2 ^ (p.2.2 * max p.1.2.1 p.2.1.1) + 1
    set P2 := 2 ^ (p.1.2.1 * M) + 1
    have hP1 : 1 ≤ P1 := Nat.le_add_left 1 _
    have hP2 : 1 ≤ P2 := Nat.le_add_left 1 _
    have hP12 : 1 ≤ P1 * P2 := Nat.mul_pos hP1 hP2
    have hS_le : P1 * ovS ((p.1.2.1, p.2.1.1), p.2.2) ≤
        P1 * P2 * ovS ((p.1.2.1, p.2.1.1), p.2.2) := by
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_left P1 (Nat.le_mul_of_pos_left _ hP2)
    have h1 : 2 * (Tp q + Ta q) + Tpo (setup, algo1Search ((p, q.2), setup)) ≤
        P1 * P2 * (2 * (Tp q + Ta q) + Tpo (setup, algo1Search ((p, q.2), setup))) :=
      Nat.le_mul_of_pos_left _ hP12
    have h2 : P1 * P2 * (2 * (Tp q + Ta q) + Tpo (setup, algo1Search ((p, q.2), setup)) +
        2 * ovS ((p.1.2.1, p.2.1.1), p.2.2) + ovA ((p, q.2), setup)) ≤
        P1 * P2 * (2 * (Tp q + Sp q + Ta q + Sa q + ovS ((p.1.2.1, p.2.1.1), p.2.2) +
          ovA ((p, q.2), setup) + Tpo (setup, algo1Search ((p, q.2), setup)) +
          Spo (setup, algo1Search ((p, q.2), setup))) + 1) := by
      refine Nat.mul_le_mul_left _ ?_; omega
    have hLHS : Tp q + (Ta q + P1 * ovS ((p.1.2.1, p.2.1.1), p.2.2)) +
        (Tp q + (Ta q + P1 * ovS ((p.1.2.1, p.2.1.1), p.2.2)) +
          P1 * P2 * ovA ((p, q.2), setup)) +
        Tpo (setup, algo1Search ((p, q.2), setup)) =
        (2 * (Tp q + Ta q) + Tpo (setup, algo1Search ((p, q.2), setup))) +
        2 * (P1 * ovS ((p.1.2.1, p.2.1.1), p.2.2)) + P1 * P2 * ovA ((p, q.2), setup) := by ring
    have hRHS_split : P1 * P2 * (2 * (Tp q + Ta q) + Tpo (setup, algo1Search ((p, q.2), setup))) +
        2 * (P1 * P2 * ovS ((p.1.2.1, p.2.1.1), p.2.2)) + P1 * P2 * ovA ((p, q.2), setup) =
        P1 * P2 * (2 * (Tp q + Ta q) + Tpo (setup, algo1Search ((p, q.2), setup)) +
          2 * ovS ((p.1.2.1, p.2.1.1), p.2.2) + ovA ((p, q.2), setup)) := by ring
    rw [hLHS]
    linarith only [hS_le, h1, h2, hRHS_split]
  · dsimp only [Function.comp_apply, ov, pairOut]; omega

/-- **Lemma 4.12** (`lem:t-wise-independent-extractor-constructive-general`,
`sections/constructions.tex:356-367`):
1. For any `d, g, n, r : ℕ` and `k : ℝ` with `g + 8 * r + 24 ≤ n`, `n - g ≤ k`, and
   `4 * d + log₂ (g + 1) ≤ r`, `lemma412Constructor d g r` constructs a `2 ^ (-r)`-extractor
   `BitString n → BitString r` for `BinaryPolySources n d k`.
2. `lemma412Constructor` runs on a MultiTapeTM in time
   `O((d + 1) ^ C + 2 ^ (C * #{S : Finset (Fin (88 * r + 264)) | #S ≤ d} * (g + r + 1) ^ 2))`
   and space `O((d + 1) ^ C + 2 ^ (C * (g + r + 1)))` for an explicit universal constant `C`
   (giving `2 ^ (O(binom(Θ(r), ≤ d) * g^2))` whenever `d, r ≤ O(g)`).
3. Evaluating the constructed extractor via `lemma412Eval` runs in polynomial time. -/
theorem lem_t_wise_independent_extractor_constructive_general :
    (∀ (d g n r : ℕ) (k : ℝ),
      g + (8 * r + 24) ≤ n →
      (n : ℝ) - g ≤ k →
      4 * (d : ℝ) + Real.logb 2 ((g : ℝ) + 1) ≤ (r : ℝ) →
      let res := lemma412Constructor d g r
      IsSeedlessExtractor
        (fun x : BitString n ↦ bitsToBitString r (lemma412Eval g r res.1 res.2 (List.ofFn x)))
        (BinaryPolySources n d k) ((2 : ℝ) ^ (-(r : ℝ)))) ∧
    (∃ C : ℕ,
      ComputableInO (fun p : (ℕ × ℕ) × ℕ ↦ lemma412Constructor p.1.1 p.1.2 p.2)
        (encPair (encPair encUnary encUnary) encUnary) (encPair encBits encBits)
        (fun p ↦ (p.1.1 + 1) ^ C +
          2 ^ (C * #{S : Finset (Fin (88 * p.2 + 264)) | #S ≤ p.1.1} * (p.1.2 + p.2 + 1) ^ 2))
        (fun p ↦ (p.1.1 + 1) ^ C + 2 ^ (C * (p.1.2 + p.2 + 1)))) ∧
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × ((List Bool × List Bool) × List Bool) ↦
        lemma412Eval p.1.1 p.1.2 p.2.1.1 p.2.1.2 p.2.2)
      (encPair (encPair encUnary encUnary)
        (encPair (encPair encBits encBits) encBits)) encBits := by
  refine ⟨?_, ?_, computableInPolyTime_lemma412Eval⟩
  · intro d g n r k hn₀ hk hr
    obtain ⟨seed, hseed, hlen, hext⟩ :=
      algo1_extractor_of_params (N := 2 ^ lemma412Ell r) le_rfl hn₀ hk hr
    dsimp only [lemma412Constructor]
    rw [hseed, Option.getD_some]
    have hn₀_pos : 0 < lemma412N0 g r := by simp only [lemma412N0, lemma412K0]; omega
    have hn₀_eq : (lemma412ParamsOfN d g r (2 ^ lemma412Ell r)).1.2.1 = lemma412N0 g r := rfl
    have ht_eq : seed.length / lemma412N0 g r =
        (lemma412ParamsOfN d g r (2 ^ lemma412Ell r)).2.2 := by
      rw [hlen, hn₀_eq]
      exact Nat.mul_div_cancel _ hn₀_pos
    simpa only [lemma412Eval, ht_eq, hn₀_eq] using hext
  · -- Clamp `d` to `min d (lemma412Ell r)` first so all downstream bounds are free of `d`.
    let encIn := encPair (encPair encUnary encUnary) encUnary
    let clamp : ((ℕ × ℕ) × ℕ) → ((ℕ × ℕ) × ℕ) :=
      fun p ↦ ((min p.1.1 (lemma412Ell p.2), p.1.2), p.2)
    have hclamp : ComputableInPolyTime clamp encIn encIn := by
      have hp1 := ComputableInPolyTime.fst (encPair encUnary encUnary) encUnary
      have hr := ComputableInPolyTime.snd (encPair encUnary encUnary) encUnary
      have hd := (ComputableInPolyTime.fst encUnary encUnary).comp hp1
      have hg := (ComputableInPolyTime.snd encUnary encUnary).comp hp1
      have hℓ : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ ↦ lemma412Ell p.2) encIn encUnary := by
        unfold lemma412Ell lemma412K0
        exact ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const 11).prod
          (ComputableInPolyTime.unary_add.comp
            ((ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const 8).prod hr)).prod
              (ComputableInPolyTime.const 24))))
      exact ((ComputableInPolyTime.unary_min.comp (hd.prod hℓ)).prod hg).prod hr
    obtain ⟨Tc, Sc, hTc, hSc, hcO⟩ := hclamp.exists_computableInO
    -- Compute `p ↦ (p, 2 ^ lemma412Ell p.2)` via `ComputableInO.unary_two_pow`.
    have hℓ_poly : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ ↦ lemma412Ell p.2) encIn encUnary := by
      have hr := ComputableInPolyTime.snd (encPair encUnary encUnary) encUnary
      unfold lemma412Ell lemma412K0
      exact ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const 11).prod
        (ComputableInPolyTime.unary_add.comp
          ((ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const 8).prod hr)).prod
            (ComputableInPolyTime.const 24))))
    obtain ⟨Tℓ, Sℓ, hTℓ, hSℓ, hℓO⟩ := hℓ_poly.exists_computableInO
    have hpowO := ComputableInO.unary_two_pow.comp hℓO
    have hwithN := (ComputableInO.of_eq (f := id) (encIn := encIn) (encMid := encIn)
      fun _ ↦ rfl).prod hpowO
    obtain ⟨ov, hov, hrunO⟩ := computableInO_runFromN
    have hcomp := (hrunO.comp hwithN).comp hcO
    have hsem : ∀ p : (ℕ × ℕ) × ℕ,
        let q := (clamp p, 2 ^ lemma412Ell (clamp p).2)
        let pr := lemma412ParamsOfN q.1.1.1 q.1.1.2 q.1.2 q.2
        (kWiseSetup pr.1.2.1 pr.2.1.1 pr.2.2, (algo1Search ((pr, q.2),
          kWiseSetup pr.1.2.1 pr.2.1.1 pr.2.2)).getD []) =
        lemma412Constructor p.1.1 p.1.2 p.2 := by
      intro p
      dsimp only [clamp, lemma412Constructor, lemma412ParamsOfN]
      have hmin : min (min p.1.1 (lemma412Ell p.2)) (lemma412Ell p.2) =
          min p.1.1 (lemma412Ell p.2) := min_eq_left (min_le_right _ _)
      rw [hmin]
    obtain ⟨aT, bT, hTc_le⟩ := hTc.exists_le
    obtain ⟨aS, bS, hSc_le⟩ := hSc.exists_le
    obtain ⟨aℓ, bℓ, hTℓ_le⟩ := hTℓ.exists_le
    obtain ⟨cℓ, dℓ, hSℓ_le⟩ := hSℓ.exists_le
    obtain ⟨aO, bO, hov_le⟩ := hov.exists_le
    have hadd_pow : ∀ (a b k : ℕ), (a + b) ^ k ≤ 2 ^ k * (a ^ k + b ^ k) := by
      intro a b k
      rcases le_total a b with h | h
      · have h1 : (a + b) ^ k ≤ (2 * b) ^ k := Nat.pow_le_pow_left (by omega) k
        rw [mul_pow] at h1
        exact h1.trans (Nat.mul_le_mul_left _ (Nat.le_add_left _ _))
      · have h1 : (a + b) ^ k ≤ (2 * a) ^ k := Nat.pow_le_pow_left (by omega) k
        rw [mul_pow] at h1
        exact h1.trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))
    let C : ℕ := max bT (max bS (max bℓ (max dℓ (2600 + 265 * bO))))
    let K : ℕ := 16 * (aT * 32 ^ bT + aS * 32 ^ bS + aℓ * 10000 ^ bℓ + cℓ * 10000 ^ dℓ +
      aO * 30000 ^ bO + 10000) + 1
    refine ⟨C, (hcomp.of_enc_eq fun p ↦ congrArg (encPair encBits encBits) (hsem p).symm).mono K
      (fun p ↦ ?_) (fun p ↦ ?_)⟩
    · dsimp only [Function.comp_apply, id_eq]
      set d := p.1.1
      set g := p.1.2
      set r := p.2
      set S := g + r + 1
      set ℓ := lemma412Ell r
      set M := #{S : Finset (Fin (88 * r + 264)) | #S ≤ d}
      have hS_pos : 1 ≤ S := by omega
      have hℓ_eq : ℓ = 88 * r + 264 := by simp only [ℓ, lemma412Ell, lemma412K0]; ring
      have hℓ_le : ℓ ≤ 264 * S := by omega
      have hM_pos : 1 ≤ M := Finset.card_pos.mpr ⟨∅, by simp⟩
      have hS_le_pow : S ≤ 2 ^ S := Nat.lt_two_pow_self.le
      have hS_le_MS2 : S ≤ M * S ^ 2 := by rw [sq]; nlinarith only [hM_pos, hS_pos]
      -- Bound `(encIn p).length + 1` and `(encIn (clamp p)).length + 1`.
      have hlen_p : (encIn p).length + 1 ≤ 16 * ((d + 1) + S) := by
        simp only [encIn, length_encPair, encUnary_apply, List.length_replicate]; omega
      have hlen_c : (encIn (clamp p)).length + 1 ≤ 10000 * S := by
        have hmin : min p.1.1 (lemma412Ell p.2) ≤ ℓ := min_le_right _ _
        simp only [encIn, clamp, length_encPair, encUnary_apply, List.length_replicate]
        omega
      have hlen_q : (encPair encIn encUnary (clamp p, 2 ^ ℓ)).length + 1 ≤
          30000 * 2 ^ (264 * S) := by
        have h1 : S ≤ 2 ^ (264 * S) := hS_le_pow.trans (Nat.pow_le_pow_right two_pos (by omega))
        have h2 : 2 ^ ℓ ≤ 2 ^ (264 * S) := Nat.pow_le_pow_right two_pos hℓ_le
        have h3 : (encIn (clamp p)).length + 1 ≤ 10000 * 2 ^ (264 * S) :=
          hlen_c.trans (Nat.mul_le_mul_left 10000 h1)
        simp only [length_encPair, encUnary_apply, List.length_replicate]
        omega
      have hTc_b : Tc p ≤ aT * 32 ^ bT * ((d + 1) ^ bT + 2 ^ (bT * S)) := by
        have h1 := (hTc_le p).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlen_p bT))
        rw [mul_pow] at h1
        have h2 := hadd_pow (d + 1) S bT
        have h3 : S ^ bT ≤ 2 ^ (bT * S) := by
          rw [mul_comm, pow_mul]; exact Nat.pow_le_pow_left hS_le_pow bT
        have h4 : 16 ^ bT * 2 ^ bT = 32 ^ bT := by rw [← mul_pow]; norm_num
        calc Tc p ≤ aT * (16 ^ bT * (d + 1 + S) ^ bT) := h1
          _ ≤ aT * (16 ^ bT * (2 ^ bT * ((d + 1) ^ bT + S ^ bT))) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h2)
          _ = aT * 32 ^ bT * ((d + 1) ^ bT + S ^ bT) := by
              rw [← mul_assoc, ← mul_assoc, mul_assoc aT, h4]
          _ ≤ aT * 32 ^ bT * ((d + 1) ^ bT + 2 ^ (bT * S)) :=
              Nat.mul_le_mul_left _ (Nat.add_le_add_left h3 _)
      have hTℓ_b : Tℓ (clamp p) ≤ aℓ * 10000 ^ bℓ * 2 ^ (bℓ * S) := by
        have h1 := (hTℓ_le (clamp p)).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlen_c bℓ))
        rw [mul_pow, ← mul_assoc] at h1
        have h2 : S ^ bℓ ≤ 2 ^ (bℓ * S) := by
          rw [mul_comm, pow_mul]; exact Nat.pow_le_pow_left hS_le_pow bℓ
        exact h1.trans (Nat.mul_le_mul_left _ h2)
      have hpow_b : (ℓ + 1) * 2 ^ ℓ ≤ 265 * 2 ^ (265 * S) := by
        have h1 : ℓ + 1 ≤ 265 * S := by omega
        have h2 : S * 2 ^ ℓ ≤ 2 ^ (265 * S) := by
          calc S * 2 ^ ℓ ≤ 2 ^ S * 2 ^ (264 * S) :=
                Nat.mul_le_mul hS_le_pow (Nat.pow_le_pow_right two_pos hℓ_le)
            _ = 2 ^ (265 * S) := by rw [← pow_add, show S + 264 * S = 265 * S by ring]
        calc (ℓ + 1) * 2 ^ ℓ ≤ (265 * S) * 2 ^ ℓ := Nat.mul_le_mul_right _ h1
          _ = 265 * (S * 2 ^ ℓ) := by ring
          _ ≤ 265 * 2 ^ (265 * S) := Nat.mul_le_mul_left _ h2
      have hov_b : ov (clamp p, 2 ^ ℓ) ≤ aO * 30000 ^ bO * 2 ^ (264 * bO * S) := by
        have h1 := (hov_le (clamp p, 2 ^ ℓ)).trans
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlen_q bO))
        rw [mul_pow, ← pow_mul, ← mul_assoc, show 264 * S * bO = 264 * bO * S by ring] at h1
        exact h1
      -- Bound the exponential product from `hrunO`.
      set pr := lemma412ParamsOfN (min d ℓ) g r (2 ^ ℓ)
      have heff_ℓ : effLen (lemma412Ell r) (2 ^ ℓ) = ℓ := effLen_eq_of_pow_le le_rfl
      have hcard_eq : ∀ {a b : ℕ}, a = b →
          #{S : Finset (Fin a) | #S ≤ d} = #{S : Finset (Fin b) | #S ≤ d} := by
        rintro a _ rfl; rfl
      have hM_pr : (monomialMasks (effLen pr.1.1.2 (2 ^ ℓ)) pr.1.1.1).length = M := by
        dsimp only [pr, lemma412ParamsOfN]
        rw [heff_ℓ, length_monomialMasks, min_eq_left (min_le_right _ _), card_subsets_min_eq]
        exact hcard_eq hℓ_eq
      have hexp_le : pr.2.2 * max pr.1.2.1 pr.2.1.1 + pr.1.2.1 * M ≤ 2500 * M * S ^ 2 := by
        have hn₀_le : lemma412N0 g r ≤ 24 * S := by simp only [lemma412N0, lemma412K0]; omega
        have hk₀_le : lemma412K0 r + 2 ≤ 26 * S := by simp only [lemma412K0]; omega
        have hmax_pr : max pr.1.2.1 pr.2.1.1 = lemma412N0 g r := by
          dsimp only [pr, lemma412ParamsOfN]
          exact max_eq_left (by simp only [lemma412N0, lemma412K0]; omega)
        have ht_pr : pr.2.2 = 2 * (lemma412N0 g r * M + lemma412K0 r + 2) := by
          dsimp only [pr, lemma412ParamsOfN]
          rw [heff_ℓ, length_monomialMasks, min_eq_left (min_le_right _ _), card_subsets_min_eq,
            hcard_eq hℓ_eq]
        have hn₀_eq : pr.1.2.1 = lemma412N0 g r := rfl
        rw [hmax_pr, ht_pr, hn₀_eq]
        have h1 : lemma412N0 g r * lemma412N0 g r ≤ 576 * S ^ 2 := by
          rw [sq]; nlinarith only [hn₀_le]
        have h2 : (lemma412K0 r + 2) * lemma412N0 g r ≤ 624 * S ^ 2 := by
          rw [sq]; nlinarith only [hk₀_le, hn₀_le]
        have h3 : 624 * S ^ 2 ≤ 624 * M * S ^ 2 := by nlinarith only [hM_pos]
        have h4 : lemma412N0 g r * M ≤ 24 * M * S ^ 2 := by
          have : lemma412N0 g r ≤ 24 * S ^ 2 := by rw [sq]; nlinarith only [hn₀_le, hS_pos]
          nlinarith only [this]
        have h5 : lemma412N0 g r * M * lemma412N0 g r ≤ 576 * M * S ^ 2 := by
          calc lemma412N0 g r * M * lemma412N0 g r
              = M * (lemma412N0 g r * lemma412N0 g r) := by ring
            _ ≤ M * (576 * S ^ 2) := Nat.mul_le_mul_left M h1
            _ = 576 * M * S ^ 2 := by ring
        nlinarith only [h2, h3, h4, h5]
      have hprod_le : (2 ^ (pr.2.2 * max pr.1.2.1 pr.2.1.1) + 1) *
          (2 ^ (pr.1.2.1 * (monomialMasks (effLen pr.1.1.2 (2 ^ ℓ)) pr.1.1.1).length) + 1) ≤
          4 * 2 ^ (2500 * M * S ^ 2) := by
        rw [hM_pr]
        have h1 : (2 ^ (pr.2.2 * max pr.1.2.1 pr.2.1.1) + 1) * (2 ^ (pr.1.2.1 * M) + 1) ≤
            (2 * 2 ^ (pr.2.2 * max pr.1.2.1 pr.2.1.1)) * (2 * 2 ^ (pr.1.2.1 * M)) :=
          Nat.mul_le_mul (by linarith [Nat.one_le_two_pow (n := pr.2.2 * max pr.1.2.1 pr.2.1.1)])
            (by linarith [Nat.one_le_two_pow (n := pr.1.2.1 * M)])
        have h2 : (2 * 2 ^ (pr.2.2 * max pr.1.2.1 pr.2.1.1)) * (2 * 2 ^ (pr.1.2.1 * M)) =
            4 * 2 ^ (pr.2.2 * max pr.1.2.1 pr.2.1.1 + pr.1.2.1 * M) := by
          rw [pow_add]; ring
        rw [h2] at h1
        exact h1.trans (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_right two_pos hexp_le))
      have hterm_run : (2 ^ (pr.2.2 * max pr.1.2.1 pr.2.1.1) + 1) *
          (2 ^ (pr.1.2.1 * (monomialMasks (effLen pr.1.1.2 (2 ^ ℓ)) pr.1.1.1).length) + 1) *
          ov (clamp p, 2 ^ ℓ) ≤ 4 * (aO * 30000 ^ bO) * 2 ^ (C * M * S ^ 2) := by
        have h1 := Nat.mul_le_mul hprod_le hov_b
        have h2 : 4 * 2 ^ (2500 * M * S ^ 2) * (aO * 30000 ^ bO * 2 ^ (264 * bO * S)) =
            4 * (aO * 30000 ^ bO) * 2 ^ (2500 * M * S ^ 2 + 264 * bO * S) := by
          rw [pow_add]; ring
        rw [h2] at h1
        have hexpC : 2500 * M * S ^ 2 + 264 * bO * S ≤ C * M * S ^ 2 := by
          have hCge : 2500 + 264 * bO ≤ C := by dsimp only [C]; omega
          have h1' : 264 * bO * S ≤ 264 * bO * (M * S ^ 2) := Nat.mul_le_mul_left _ hS_le_MS2
          have h2' : (2500 + 264 * bO) * (M * S ^ 2) ≤ C * (M * S ^ 2) :=
            Nat.mul_le_mul_right _ hCge
          nlinarith only [h1', h2']
        exact h1.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right two_pos hexpC))
      -- Compare each term to `(d + 1) ^ C + 2 ^ (C * M * S ^ 2)`.
      have hdC : (d + 1) ^ bT ≤ (d + 1) ^ C :=
        Nat.pow_le_pow_right (Nat.succ_pos d) (by dsimp only [C]; omega)
      have hbT_pow : 2 ^ (bT * S) ≤ 2 ^ (C * M * S ^ 2) := by
        refine Nat.pow_le_pow_right two_pos ?_
        have h1 : bT ≤ C := by dsimp only [C]; omega
        calc bT * S ≤ C * S := Nat.mul_le_mul_right S h1
          _ ≤ C * (M * S ^ 2) := Nat.mul_le_mul_left C hS_le_MS2
          _ = C * M * S ^ 2 := by ring
      have hbℓ_pow : 2 ^ (bℓ * S) ≤ 2 ^ (C * M * S ^ 2) := by
        refine Nat.pow_le_pow_right two_pos ?_
        have h1 : bℓ ≤ C := by dsimp only [C]; omega
        calc bℓ * S ≤ C * S := Nat.mul_le_mul_right S h1
          _ ≤ C * (M * S ^ 2) := Nat.mul_le_mul_left C hS_le_MS2
          _ = C * M * S ^ 2 := by ring
      have h265_pow : 2 ^ (265 * S) ≤ 2 ^ (C * M * S ^ 2) := by
        refine Nat.pow_le_pow_right two_pos ?_
        have h1 : 265 ≤ C := by dsimp only [C]; omega
        calc 265 * S ≤ C * S := Nat.mul_le_mul_right S h1
          _ ≤ C * (M * S ^ 2) := Nat.mul_le_mul_left C hS_le_MS2
          _ = C * M * S ^ 2 := by ring
      have hcl_pow : (encIn (clamp p)).length ≤ 10000 * 2 ^ (C * M * S ^ 2) := by
        have h1 : S ≤ 2 ^ (C * M * S ^ 2) := hS_le_pow.trans (Nat.pow_le_pow_right two_pos (by
          have hC1 : 1 ≤ C := by dsimp only [C]; omega
          calc S = 1 * S := (one_mul S).symm
            _ ≤ C * (M * S ^ 2) := Nat.mul_le_mul hC1 hS_le_MS2
            _ = C * M * S ^ 2 := by ring))
        exact (Nat.le_succ _).trans (hlen_c.trans (Nat.mul_le_mul_left 10000 h1))
      have hK1 : aT * 32 ^ bT + aℓ * 10000 ^ bℓ + 265 + 10000 + 4 * (aO * 30000 ^ bO) ≤ K := by
        dsimp only [K]; omega
      set E := (d + 1) ^ C + 2 ^ (C * M * S ^ 2)
      have hTc_E : Tc p ≤ aT * 32 ^ bT * E :=
        hTc_b.trans (Nat.mul_le_mul_left _ (Nat.add_le_add hdC hbT_pow))
      have hTℓ_E : Tℓ (clamp p) ≤ aℓ * 10000 ^ bℓ * E :=
        hTℓ_b.trans (Nat.mul_le_mul_left _ (hbℓ_pow.trans (Nat.le_add_left _ _)))
      have hpow_E : (ℓ + 1) * 2 ^ ℓ ≤ 265 * E :=
        hpow_b.trans (Nat.mul_le_mul_left _ (h265_pow.trans (Nat.le_add_left _ _)))
      have hcl_E : (encIn (clamp p)).length ≤ 10000 * E :=
        hcl_pow.trans (Nat.mul_le_mul_left _ (Nat.le_add_left _ _))
      have hrun_E : (2 ^ (pr.2.2 * max pr.1.2.1 pr.2.1.1) + 1) *
          (2 ^ (pr.1.2.1 * (monomialMasks (effLen pr.1.1.2 (2 ^ ℓ)) pr.1.1.1).length) + 1) *
          ov (clamp p, 2 ^ ℓ) ≤ 4 * (aO * 30000 ^ bO) * E :=
        hterm_run.trans (Nat.mul_le_mul_left _ (Nat.le_add_left _ _))
      have hsum_E : Tc p + ((encIn (clamp p)).length + (Tℓ (clamp p) + (ℓ + 1) * 2 ^ ℓ) +
          (2 ^ (pr.2.2 * max pr.1.2.1 pr.2.1.1) + 1) *
            (2 ^ (pr.1.2.1 * (monomialMasks (effLen pr.1.1.2 (2 ^ ℓ)) pr.1.1.1).length) + 1) *
            ov (clamp p, 2 ^ ℓ)) ≤
          (aT * 32 ^ bT + aℓ * 10000 ^ bℓ + 265 + 10000 + 4 * (aO * 30000 ^ bO)) * E := by
        nlinarith only [hTc_E, hTℓ_E, hpow_E, hcl_E, hrun_E]
      exact hsum_E.trans (Nat.mul_le_mul hK1 (Nat.le_succ E))
    · dsimp only [Function.comp_apply, id_eq]
      set d := p.1.1
      set g := p.1.2
      set r := p.2
      set S := g + r + 1
      set ℓ := lemma412Ell r
      have hS_pos : 1 ≤ S := by omega
      have hℓ_le : ℓ ≤ 264 * S := by simp only [ℓ, lemma412Ell, lemma412K0]; omega
      have hS_le_pow : S ≤ 2 ^ S := Nat.lt_two_pow_self.le
      have hlen_p : (encIn p).length + 1 ≤ 16 * ((d + 1) + S) := by
        simp only [encIn, length_encPair, encUnary_apply, List.length_replicate]; omega
      have hlen_c : (encIn (clamp p)).length + 1 ≤ 10000 * S := by
        have hmin : min p.1.1 (lemma412Ell p.2) ≤ ℓ := min_le_right _ _
        simp only [encIn, clamp, length_encPair, encUnary_apply, List.length_replicate]
        omega
      have hlen_q : (encPair encIn encUnary (clamp p, 2 ^ ℓ)).length + 1 ≤
          30000 * 2 ^ (264 * S) := by
        have h1 : S ≤ 2 ^ (264 * S) := hS_le_pow.trans (Nat.pow_le_pow_right two_pos (by omega))
        have h2 : 2 ^ ℓ ≤ 2 ^ (264 * S) := Nat.pow_le_pow_right two_pos hℓ_le
        have h3 : (encIn (clamp p)).length + 1 ≤ 10000 * 2 ^ (264 * S) :=
          hlen_c.trans (Nat.mul_le_mul_left 10000 h1)
        simp only [length_encPair, encUnary_apply, List.length_replicate]
        omega
      have hSc_b : Sc p ≤ aS * 32 ^ bS * ((d + 1) ^ bS + 2 ^ (bS * S)) := by
        have h1 := (hSc_le p).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlen_p bS))
        rw [mul_pow] at h1
        have h2 := hadd_pow (d + 1) S bS
        have h3 : S ^ bS ≤ 2 ^ (bS * S) := by
          rw [mul_comm, pow_mul]; exact Nat.pow_le_pow_left hS_le_pow bS
        have h4 : 16 ^ bS * 2 ^ bS = 32 ^ bS := by rw [← mul_pow]; norm_num
        calc Sc p ≤ aS * (16 ^ bS * (d + 1 + S) ^ bS) := h1
          _ ≤ aS * (16 ^ bS * (2 ^ bS * ((d + 1) ^ bS + S ^ bS))) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h2)
          _ = aS * 32 ^ bS * ((d + 1) ^ bS + S ^ bS) := by
              rw [← mul_assoc, ← mul_assoc, mul_assoc aS, h4]
          _ ≤ aS * 32 ^ bS * ((d + 1) ^ bS + 2 ^ (bS * S)) :=
              Nat.mul_le_mul_left _ (Nat.add_le_add_left h3 _)
      have hSℓ_b : Sℓ (clamp p) ≤ cℓ * 10000 ^ dℓ * 2 ^ (dℓ * S) := by
        have h1 := (hSℓ_le (clamp p)).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlen_c dℓ))
        rw [mul_pow, ← mul_assoc] at h1
        have h2 : S ^ dℓ ≤ 2 ^ (dℓ * S) := by
          rw [mul_comm, pow_mul]; exact Nat.pow_le_pow_left hS_le_pow dℓ
        exact h1.trans (Nat.mul_le_mul_left _ h2)
      have hov_b : ov (clamp p, 2 ^ ℓ) ≤ aO * 30000 ^ bO * 2 ^ (264 * bO * S) := by
        have h1 := (hov_le (clamp p, 2 ^ ℓ)).trans
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlen_q bO))
        rw [mul_pow, ← pow_mul, ← mul_assoc, show 264 * S * bO = 264 * bO * S by ring] at h1
        exact h1
      have hdC : (d + 1) ^ bS ≤ (d + 1) ^ C :=
        Nat.pow_le_pow_right (Nat.succ_pos d) (by dsimp only [C]; omega)
      have hbS_pow : 2 ^ (bS * S) ≤ 2 ^ (C * S) :=
        Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_right S (by dsimp only [C]; omega))
      have hdℓ_pow : 2 ^ (dℓ * S) ≤ 2 ^ (C * S) :=
        Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_right S (by dsimp only [C]; omega))
      have hℓ_pow : 2 ^ ℓ ≤ 2 ^ (C * S) :=
        Nat.pow_le_pow_right two_pos
          (hℓ_le.trans (Nat.mul_le_mul_right S (by dsimp only [C]; omega)))
      have hbO_pow : 2 ^ (264 * bO * S) ≤ 2 ^ (C * S) :=
        Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_right S (by dsimp only [C]; omega))
      have hcl_pow : (encIn (clamp p)).length ≤ 10000 * 2 ^ (C * S) := by
        have h1 : S ≤ 2 ^ (C * S) := hS_le_pow.trans
          (Nat.pow_le_pow_right two_pos (by
            have hC1 : 1 ≤ C := by dsimp only [C]; omega
            exact (one_mul S).symm.le.trans (Nat.mul_le_mul_right S hC1)))
        exact (Nat.le_succ _).trans (hlen_c.trans (Nat.mul_le_mul_left 10000 h1))
      have hK2 : aS * 32 ^ bS + cℓ * 10000 ^ dℓ + aO * 30000 ^ bO + 10001 ≤ K := by
        dsimp only [K]; omega
      set E := (d + 1) ^ C + 2 ^ (C * S)
      have hSc_E : Sc p ≤ aS * 32 ^ bS * E :=
        hSc_b.trans (Nat.mul_le_mul_left _ (Nat.add_le_add hdC hbS_pow))
      have hSℓ_E : Sℓ (clamp p) ≤ cℓ * 10000 ^ dℓ * E :=
        hSℓ_b.trans (Nat.mul_le_mul_left _ (hdℓ_pow.trans (Nat.le_add_left _ _)))
      have hℓ_E : 2 ^ ℓ ≤ E := hℓ_pow.trans (Nat.le_add_left _ _)
      have hov_E : ov (clamp p, 2 ^ ℓ) ≤ aO * 30000 ^ bO * E :=
        hov_b.trans (Nat.mul_le_mul_left _ (hbO_pow.trans (Nat.le_add_left _ _)))
      have hcl_E : (encIn (clamp p)).length ≤ 10000 * E :=
        hcl_pow.trans (Nat.mul_le_mul_left _ (Nat.le_add_left _ _))
      have hsum_E : Sc p + ((encIn (clamp p)).length + (Sℓ (clamp p) + 2 ^ ℓ) +
          ov (clamp p, 2 ^ ℓ)) ≤
          (aS * 32 ^ bS + cℓ * 10000 ^ dℓ + aO * 30000 ^ bO + 10001) * E := by
        nlinarith only [hSc_E, hSℓ_E, hℓ_E, hov_E, hcl_E]
      exact hsum_E.trans (Nat.mul_le_mul hK2 (Nat.le_succ E))


end Papers.arxiv_2309_11019
