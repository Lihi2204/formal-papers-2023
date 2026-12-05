module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mika Göös, Ziyi Guan, and Tiberiu Mosnoi,
   "Depth-3 Circuits for Inner Product", lipics-mfcs-2023-51, DOI:
   https://doi.org/10.4230/LIPIcs.MFCS.2023.51. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_mfcs_2023_51.CoveringLP
public import CslibFrontier.Foundations.Data.Nat.Choose.Entropy
public import CslibFrontier.Logics.Propositional.CNF.TwoCNF

import all Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Factorial.DoubleFactorial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Upper bound for $\mathrm{IP}_n$ (Section 2: Lemmas 3 and 4 warm-up, Claim 5)

This module formalizes the warm-up and Claim 5 components of Section 2 of `lipics-mfcs-2023-51`:

* `lemma3_cover` (**Lemma 3**): brute-force 2-CNFs `phiBF I` cover all `(x, y) ∈ IP_n⁻¹(1)` with
  `p₁₁(x, y) ≤ p ≤ 1/2` using at most `2^(n * binEntropy2 p)` CNFs.
* `claim5_phiColl_prob` (**Claim 5**): for every `(x, y)` with even pattern counts and `n = 2m`,
  the fraction of perfect matchings `M` whose collision CNF `phiColl M` accepts `(x, y)` is at
  least `(m + 1)⁻³ * 2^(-m * xPatternEntropy2 p)` whenever `1/4 ≤ p ≤ p₁₁(x, y) ≤ 1`.
* `lemma4_warmup_cover`: combining Claim 5 with the covering LP bound for `partialWarmupFun`.
-/

@[expose] public section

namespace Papers.lipics_mfcs_2023_51

open Cslib Cslib.Logic.PL Cslib.BitString
open Finset
open scoped Nat

/-! ### 1. Target sets and union covering bound -/

/-- Set of accepting inputs `IP_n⁻¹(1)`. -/
def ipAcceptSet (n : ℕ) : Finset (BitString (n + n)) :=
  univ.filter fun z => ipFun n z = true

/-- Filter characterization of `ipAcceptSet`. -/
theorem ipAcceptSet_eq_filter (n : ℕ) :
    ipAcceptSet n = univ.filter fun z => ipFun n z = true := rfl

/-- Low-`p₁₁` accepting inputs `{z ∈ IP_n⁻¹(1) | p₁₁(z) ≤ p}`. -/
noncomputable def ipLowSet (n : ℕ) (p : ℝ) : Finset (BitString (n + n)) :=
  univ.filter fun z => ipFun n z = true ∧ patternFrac (true, true) (fstBits z) (sndBits z) ≤ p

/-- High-`p₁₁` accepting inputs `{z ∈ IP_n⁻¹(1) | p ≤ p₁₁(z)}`. -/
noncomputable def ipHighSet (n : ℕ) (p : ℝ) : Finset (BitString (n + n)) :=
  univ.filter fun z => ipFun n z = true ∧ p ≤ patternFrac (true, true) (fstBits z) (sndBits z)

/-- Filter characterization of `ipHighSet`. -/
theorem ipHighSet_eq_filter (n : ℕ) (p : ℝ) :
    ipHighSet n p =
      univ.filter fun z =>
        ipFun n z = true ∧ p ≤ patternFrac (true, true) (fstBits z) (sndBits z) := rfl

theorem ipLowSet_subset (n : ℕ) (p : ℝ) : ipLowSet n p ⊆ ipAcceptSet n := by
  intro z hz
  simp only [ipLowSet, ipAcceptSet, mem_filter, mem_univ, true_and] at hz ⊢
  exact hz.1

theorem ipHighSet_subset (n : ℕ) (p : ℝ) : ipHighSet n p ⊆ ipAcceptSet n := by
  intro z hz
  simp only [ipHighSet, ipAcceptSet, mem_filter, mem_univ, true_and] at hz ⊢
  exact hz.1

theorem ipAcceptSet_eq_union (n : ℕ) (p : ℝ) :
    ipAcceptSet n = ipLowSet n p ∪ ipHighSet n p := by
  ext z
  simp only [ipAcceptSet, ipLowSet, ipHighSet, mem_union, mem_filter, mem_univ, true_and]
  constructor
  · intro h
    rcases le_total (patternFrac (true, true) (fstBits z) (sndBits z)) p with hp | hp
    · exact Or.inl ⟨h, hp⟩
    · exact Or.inr ⟨h, hp⟩
  · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h

/-- Integral covering optimum is subadditive over unions of target subsets. -/
theorem intCoverOpt_union_le {N : ℕ} {U₁ U₂ T : Finset (BitString N)}
    (h₁ : U₁ ⊆ T) (h₂ : U₂ ⊆ T) :
    intCoverOpt (U₁ ∪ U₂) T ≤ intCoverOpt U₁ T + intCoverOpt U₂ T := by
  classical
  obtain ⟨G₁, hG₁, hc₁⟩ := exists_isIntCover_card_eq h₁
  obtain ⟨G₂, hG₂, hc₂⟩ := exists_isIntCover_card_eq h₂
  have hG : IsIntCover (U₁ ∪ U₂) T (G₁ ∪ G₂) := by
    intro z hz
    rcases mem_union.1 hz with hz1 | hz2
    · obtain ⟨ψ, hψ, hψz⟩ := hG₁ z hz1
      exact ⟨ψ, mem_union_left _ hψ, hψz⟩
    · obtain ⟨ψ, hψ, hψz⟩ := hG₂ z hz2
      exact ⟨ψ, mem_union_right _ hψ, hψz⟩
  have hle := intCoverOpt_le_card hG
  have hcard : (G₁ ∪ G₂).card ≤ G₁.card + G₂.card := card_union_le G₁ G₂
  omega

/-! ### 2. Proof of Lemma 3 -/

/-- `phiBF I` is a 2-CNF. -/
theorem isTwoCNF_phiBF {n : ℕ} (I : Finset (Fin n)) : IsTwoCNF (phiBF I) := by
  intro c hc
  rw [phiBF_eq_append, List.mem_append] at hc
  rcases hc with h1 | h2
  · rw [List.mem_flatMap] at h1
    obtain ⟨i, -, hci⟩ := h1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hci
    rcases hci with rfl | rfl <;> simp
  · rw [List.mem_map] at h2
    obtain ⟨i, -, rfl⟩ := h2
    simp

/-- `phiBF I` accepts `(x, y)` iff `{i | (x i, y i) = (true, true)} = I`. -/
theorem eval_phiBF_eq_true_iff {n : ℕ} (I : Finset (Fin n)) (z : BitString (n + n)) :
    (phiBF I).eval z = true ↔
      (univ.filter fun i : Fin n => fstBits z i = true ∧ sndBits z i = true) = I := by
  rw [phiBF_eq_append, CNF.eval_append, Bool.and_eq_true, CNF.eval_eq_true_iff,
    CNF.eval_eq_true_iff]
  constructor
  · rintro ⟨h1, h2⟩
    ext i
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · intro hxy
      by_contra hi
      have hmem : i ∈ (univ \ I).toList := mem_toList.2 (mem_sdiff.2 ⟨mem_univ _, hi⟩)
      have hc := h2 [(Fin.castAdd n i, false), (Fin.natAdd n i, false)]
        (List.mem_map.2 ⟨i, hmem, rfl⟩)
      rw [Clause.eval_eq_true_iff] at hc
      obtain ⟨l, hl, hlz⟩ := hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl
      · simp only [fstBits_apply] at hxy; simp_all
      · simp only [sndBits_apply] at hxy; simp_all
    · intro hi
      have hmem : i ∈ I.toList := mem_toList.2 hi
      have hx := h1 [(Fin.castAdd n i, true)] (List.mem_flatMap.2 ⟨i, hmem, by simp⟩)
      have hy := h1 [(Fin.natAdd n i, true)] (List.mem_flatMap.2 ⟨i, hmem, by simp⟩)
      rw [Clause.eval_eq_true_iff] at hx hy
      obtain ⟨lx, hlx, hlxz⟩ := hx
      obtain ⟨ly, hly, hlyz⟩ := hy
      simp only [List.mem_singleton] at hlx hly
      subst hlx; subst hly
      exact ⟨hlxz, hlyz⟩
  · rintro hI
    refine ⟨fun c hc => ?_, fun c hc => ?_⟩
    · rw [List.mem_flatMap] at hc
      obtain ⟨i, hi, hci⟩ := hc
      have hmem : i ∈ univ.filter (fun i : Fin n => fstBits z i = true ∧ sndBits z i = true) :=
        hI.symm ▸ mem_toList.1 hi
      have hxy : fstBits z i = true ∧ sndBits z i = true := (mem_filter.1 hmem).2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hci
      rcases hci with rfl | rfl
      · rw [Clause.eval_eq_true_iff]
        exact ⟨(Fin.castAdd n i, true), by simp, hxy.1⟩
      · rw [Clause.eval_eq_true_iff]
        exact ⟨(Fin.natAdd n i, true), by simp, hxy.2⟩
    · rw [List.mem_map] at hc
      obtain ⟨i, hi, rfl⟩ := hc
      have hnotmem :
          i ∉ univ.filter (fun i : Fin n => fstBits z i = true ∧ sndBits z i = true) :=
        fun h => (mem_sdiff.1 (mem_toList.1 hi)).2 (hI ▸ h)
      have hnot : ¬ (fstBits z i = true ∧ sndBits z i = true) := by
        simpa [mem_filter] using hnotmem
      rw [Clause.eval_eq_true_iff]
      by_cases hx : fstBits z i = false
      · exact ⟨(Fin.castAdd n i, false), by simp, hx⟩
      · have hxt : fstBits z i = true := by cases h : fstBits z i <;> simp_all
        have hyf : sndBits z i = false := by cases h : sndBits z i <;> simp_all
        exact ⟨(Fin.natAdd n i, false), by simp, hyf⟩

/-- `phiBF I` is consistent with `ipFun n` whenever `Odd I.card`. -/
theorem isConsistentWith_ipFun_phiBF {n : ℕ} {I : Finset (Fin n)} (hodd : Odd I.card) :
    IsConsistentWith (ipFun n) (phiBF I) := by
  intro z hz
  rw [eval_phiBF_eq_true_iff] at hz
  have hcard : #{i : Fin n | fstBits z i = true ∧ sndBits z i = true} = I.card :=
    congrArg Finset.card hz
  rw [ipFun_eq_decide_odd, hcard]
  exact decide_eq_true hodd

/-- Base-2 exponential equals `Real.exp` of natural log times `log 2`. -/
private theorem two_rpow_eq_exp_mul_log (x : ℝ) : (2 : ℝ) ^ x = Real.exp (x * Real.log 2) := by
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]

/-- **Lemma 3**: for `p ∈ [0, 1/2]`, `ipLowSet n p` is covered inside `ipAcceptSet n` by at
most `2 ^ (n * binEntropy2 p)` consistent canonical 2-CNFs. -/
theorem lemma3_cover (n : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp12 : p ≤ 1 / 2) :
    (intCoverOpt (ipLowSet n p) (ipAcceptSet n) : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * binEntropy2 p) := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hemp : ipLowSet 0 p = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro z hz
      simp only [ipLowSet, mem_filter, mem_univ, true_and] at hz
      have hfalse : ipFun 0 z = false := by simp [ipFun_eq_decide_odd]
      rw [hfalse] at hz
      exact Bool.noConfusion hz.1
    have h0 : intCoverOpt (ipLowSet 0 p) (ipAcceptSet 0) = 0 := by
      rw [hemp]
      exact Nat.eq_zero_of_le_zero (intCoverOpt_le_card (G := ∅) (fun z hz => by simp at hz))
    rw [h0, Nat.cast_zero]
    positivity
  let r : ℕ := Nat.floor (p * n)
  let F : Finset (Finset (Fin n)) := univ.filter fun I : Finset (Fin n) => I.card ≤ r ∧ Odd I.card
  let G : Finset (ConsistentTwoCNF (ipAcceptSet n)) :=
    F.attach.image fun I =>
      ⟨cnfToCanonTwoCNF (phiBF I.1) (isTwoCNF_phiBF I.1), fun z hz => by
        rw [eval_cnfToCanonTwoCNF] at hz
        have hodd : Odd I.1.card := (mem_filter.1 I.2).2.2
        exact mem_filter.2 ⟨mem_univ _, isConsistentWith_ipFun_phiBF hodd z hz⟩⟩
  have hG : IsIntCover (ipLowSet n p) (ipAcceptSet n) G := by
    intro z hz
    simp only [ipLowSet, mem_filter, mem_univ, true_and] at hz
    let I : Finset (Fin n) := univ.filter fun i : Fin n => fstBits z i = true ∧ sndBits z i = true
    have hI_odd : Odd I.card := by
      have hz1 := hz.1
      rw [ipFun_eq_decide_odd] at hz1
      exact of_decide_eq_true hz1
    have hI_le : (I.card : ℝ) ≤ p * n := by
      have hcard_eq : I.card = patternCount (true, true) (fstBits z) (sndBits z) := by
        simp [I, patternCount_eq_card, Prod.ext_iff]
      have hpfrac := hz.2
      rw [patternFrac_eq_div, div_le_iff₀ (by exact_mod_cast hn)] at hpfrac
      exact hcard_eq ▸ hpfrac
    have hI_r : I.card ≤ r := Nat.le_floor hI_le
    have hIF : I ∈ F := mem_filter.2 ⟨mem_univ _, hI_r, hI_odd⟩
    refine ⟨_, mem_image.2 ⟨⟨I, hIF⟩, mem_attach _ _, rfl⟩, ?_⟩
    rw [eval_cnfToCanonTwoCNF, eval_phiBF_eq_true_iff]
  have hint_le : (intCoverOpt (ipLowSet n p) (ipAcceptSet n) : ℝ) ≤ F.card := by
    have h1 : intCoverOpt (ipLowSet n p) (ipAcceptSet n) ≤ G.card := intCoverOpt_le_card hG
    have h2 : G.card ≤ F.card := (Finset.card_image_le).trans (by simp)
    exact_mod_cast h1.trans h2
  have hF_sub : F ⊆ (range (r + 1)).biUnion (fun j => (univ : Finset (Fin n)).powersetCard j) := by
    intro I hI
    have hIr := (mem_filter.1 hI).2.1
    exact mem_biUnion.2 ⟨I.card, mem_range.2 (Nat.lt_succ_of_le hIr),
      mem_powersetCard.2 ⟨subset_univ _, rfl⟩⟩
  have hF_card : (F.card : ℝ) ≤ ∑ j ∈ range (r + 1), (n.choose j : ℝ) := by
    have hle : F.card ≤ ∑ j ∈ range (r + 1), ((univ : Finset (Fin n)).powersetCard j).card :=
      (Finset.card_le_card hF_sub).trans Finset.card_biUnion_le
    have heq : ∑ j ∈ range (r + 1), ((univ : Finset (Fin n)).powersetCard j).card =
        ∑ j ∈ range (r + 1), n.choose j := by
      refine sum_congr rfl fun j _ => ?_
      rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    exact_mod_cast hle.trans_eq heq
  have hr_le : (r : ℝ) ≤ p * n := Nat.floor_le (mul_nonneg hp0 (Nat.cast_nonneg n))
  have hexp := Cslib.sum_choose_le_exp_mul_binEntropy hp0 hp12 hr_le
  have h2eq : (2 : ℝ) ^ ((n : ℝ) * binEntropy2 p) = Real.exp (n * Real.binEntropy p) := by
    rw [binEntropy2_eq_div, two_rpow_eq_exp_mul_log]
    have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    congr 1
    field_simp [hlog2]
  rw [h2eq]
  exact hint_le.trans (hF_card.trans hexp)

/-! ### 3. Combinatorics and entropy for Claim 5 -/

/-- Exact identity `(2 * k)! = 2 ^ k * k ! * (2 * k - 1)‼` for all `k : ℕ`. -/
theorem two_mul_factorial_eq (k : ℕ) :
    (2 * k)! = 2 ^ k * k ! * (2 * k - 1)‼ := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep : (2 * (k + 1))! = (2 * k + 2) * (2 * k + 1) * (2 * k)! := by
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by ring, Nat.factorial_succ, Nat.factorial_succ]
      ring
    have hdf : (2 * (k + 1) - 1)‼ = (2 * k + 1) * (2 * k - 1)‼ := by
      rw [show 2 * (k + 1) - 1 = (2 * k) + 1 by omega, Nat.doubleFactorial_add_one (2 * k)]
    rw [hstep, ih, hdf, Nat.factorial_succ, pow_succ]
    ring

/-- Upper bound on a binomial coefficient via binary entropy:
`(N.choose K : ℝ) ≤ exp (N * binEntropy (K / N))`. -/
theorem choose_le_exp_mul_binEntropy {N K : ℕ} (hK : K ≤ N) :
    (N.choose K : ℝ) ≤ Real.exp (N * Real.binEntropy (K / N)) := by
  rcases Nat.eq_zero_or_pos K with rfl | hK0
  · simp
  rcases hK.eq_or_lt with rfl | hKN
  · have hKpos : (K : ℝ) ≠ 0 := by positivity
    simp [div_self hKpos]
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hK0.trans hKN
  let p : ℝ := K / N
  have hp0 : 0 < p := by positivity
  have hp1 : p < 1 := by rw [div_lt_one hNpos]; exact_mod_cast hKN
  have h1p : 0 < 1 - p := by linarith
  have hsingle : (N.choose K : ℝ) * p ^ K * (1 - p) ^ (N - K) ≤ 1 := by
    have hsum : ∑ j ∈ range (N + 1), (N.choose j : ℝ) * p ^ j * (1 - p) ^ (N - j) = 1 := by
      calc ∑ j ∈ range (N + 1), (N.choose j : ℝ) * p ^ j * (1 - p) ^ (N - j)
          = ∑ j ∈ range (N + 1), p ^ j * (1 - p) ^ (N - j) * (N.choose j : ℝ) :=
              sum_congr rfl fun j _ => by ring
        _ = (p + (1 - p)) ^ N := (add_pow p (1 - p) N).symm
        _ = 1 := by simp
    calc (N.choose K : ℝ) * p ^ K * (1 - p) ^ (N - K)
        ≤ ∑ j ∈ range (N + 1), (N.choose j : ℝ) * p ^ j * (1 - p) ^ (N - j) :=
            Finset.single_le_sum (f := fun j => (N.choose j : ℝ) * p ^ j * (1 - p) ^ (N - j))
              (fun j _ => by positivity) (mem_range.2 (Nat.lt_succ_of_le hK))
      _ = 1 := hsum
  have hent : p ^ K * (1 - p) ^ (N - K) = Real.exp (-(N * Real.binEntropy p)) := by
    have hNp : (N : ℝ) * p = K := by simp [p]; field_simp
    rw [← Real.exp_log (by positivity : 0 < p ^ K * (1 - p) ^ (N - K)),
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
      Nat.cast_sub hK, Real.binEntropy, Real.log_inv, Real.log_inv, ← hNp]
    congr 1
    ring
  rw [mul_assoc, hent, Real.exp_neg] at hsingle
  calc (N.choose K : ℝ) = ((N.choose K : ℝ) * (Real.exp (N * Real.binEntropy p))⁻¹) *
      Real.exp (N * Real.binEntropy p) := by
        rw [mul_assoc, inv_mul_cancel₀ (Real.exp_pos _).ne', mul_one]
    _ ≤ 1 * Real.exp (N * Real.binEntropy p) :=
        mul_le_mul_of_nonneg_right hsingle (Real.exp_pos _).le
    _ = Real.exp (N * Real.binEntropy p) := one_mul _

/-- Helper identity for weighted binary entropy scaling:
`N * binEntropy (K / N) = negMulLog K + negMulLog (N - K) - negMulLog N`. -/
theorem nat_mul_binEntropy_div {N K : ℕ} (hK : K ≤ N) :
    (N : ℝ) * Real.binEntropy (K / N) =
      Real.negMulLog K + Real.negMulLog ((N - K : ℕ) : ℝ) - Real.negMulLog N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN0
  · obtain rfl : K = 0 := by omega
    simp
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN0
  have hNK : ((N - K : ℕ) : ℝ) = N - K := by push_cast [hK]; ring
  rw [hNK, Real.binEntropy, Real.negMulLog, Real.negMulLog, Real.negMulLog,
    Real.log_inv, Real.log_inv]
  rcases Nat.eq_zero_or_pos K with rfl | hK0
  · simp
  rcases hK.eq_or_lt with rfl | hKN
  · simp [div_self hNpos.ne']
  have hKpos : (0 : ℝ) < K := by exact_mod_cast hK0
  have hNKpos : (0 : ℝ) < (N : ℝ) - K := by exact_mod_cast Nat.sub_pos_of_lt hKN
  rw [Real.log_div hKpos.ne' hNpos.ne',
    show (1 : ℝ) - (K : ℝ) / N = (N - K) / N by field_simp,
    Real.log_div hNKpos.ne' hNpos.ne']
  field_simp [hNpos.ne']
  ring

/-- Four-part multinomial ratio identity via three binomial coefficients. -/
theorem multinomial_four_eq {a b c d : ℕ} :
    ((a + b + c + d)! : ℝ) / (a ! * b ! * c ! * d ! : ℝ) =
      ((a + b + c + d).choose a : ℝ) * ((b + c + d).choose b : ℝ) * ((c + d).choose c : ℝ) := by
  have h1 := Nat.choose_mul_factorial_mul_factorial (show a ≤ a + b + c + d by omega)
  have h2 := Nat.choose_mul_factorial_mul_factorial (show b ≤ b + c + d by omega)
  have h3 := Nat.choose_mul_factorial_mul_factorial (show c ≤ c + d by omega)
  rw [show a + b + c + d - a = b + c + d by omega] at h1
  rw [show b + c + d - b = c + d by omega] at h2
  rw [show c + d - c = d by omega] at h3
  have ha : (a ! : ℝ) ≠ 0 := by positivity
  have hb : (b ! : ℝ) ≠ 0 := by positivity
  have hc : (c ! : ℝ) ≠ 0 := by positivity
  have hd : (d ! : ℝ) ≠ 0 := by positivity
  have h1' : ((a + b + c + d)! : ℝ) =
      ((a + b + c + d).choose a : ℝ) * a ! * (b + c + d)! := by exact_mod_cast h1.symm
  have h2' : ((b + c + d)! : ℝ) = ((b + c + d).choose b : ℝ) * b ! * (c + d)! := by
    exact_mod_cast h2.symm
  have h3' : ((c + d)! : ℝ) = ((c + d).choose c : ℝ) * c ! * d ! := by
    exact_mod_cast h3.symm
  rw [h1', h2', h3']
  field_simp [ha, hb, hc, hd]

/-- Entropy of a 4-tuple of counts `a, b, c, d` summing to `m`:
`m * ∑ negMulLog (k / m) = negMulLog a + negMulLog b + negMulLog c + negMulLog d - negMulLog m`. -/
theorem mul_sum_negMulLog_four {a b c d m : ℕ} (hm : a + b + c + d = m) :
    (m : ℝ) * (Real.negMulLog (a / m) + Real.negMulLog (b / m) +
        Real.negMulLog (c / m) + Real.negMulLog (d / m)) =
      Real.negMulLog a + Real.negMulLog b + Real.negMulLog c + Real.negMulLog d -
        Real.negMulLog m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · obtain ⟨rfl, rfl, rfl, rfl⟩ : a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by omega
    simp
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm0
  have hterm (k : ℕ) : (m : ℝ) * Real.negMulLog (k / m) =
      Real.negMulLog k + (k : ℝ) * Real.log m := by
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · simp
    have hkpos : (0 : ℝ) < k := by exact_mod_cast hk0
    rw [Real.negMulLog, Real.negMulLog, Real.log_div hkpos.ne' hmpos.ne']
    field_simp [hmpos.ne']
    ring
  rw [mul_add, mul_add, mul_add, hterm a, hterm b, hterm c, hterm d]
  have hsum : (a : ℝ) + b + c + d = m := by exact_mod_cast hm
  simp only [Real.negMulLog]
  linarith [show ((a : ℝ) * Real.log m + b * Real.log m + c * Real.log m + d * Real.log m) =
    m * Real.log m by rw [← hsum]; ring]

/-- Lower bound on four-part multinomial coefficient via binary entropy decomposition. -/
theorem exp_mul_entropy_le_multinomial_four {a b c d m : ℕ} (hm : a + b + c + d = m) :
    Real.exp (Real.negMulLog a + Real.negMulLog b + Real.negMulLog c +
        Real.negMulLog d - Real.negMulLog m) ≤
      ((m + 1 : ℝ) ^ 3) * ((m ! : ℝ) / (a ! * b ! * c ! * d ! : ℝ)) := by
  have h1 := Cslib.exp_mul_binEntropy_le_succ_mul_choose (show a ≤ m by omega)
  have h2 := Cslib.exp_mul_binEntropy_le_succ_mul_choose (show b ≤ b + c + d by omega)
  have h3 := Cslib.exp_mul_binEntropy_le_succ_mul_choose (show c ≤ c + d by omega)
  have hm_eq : m - a = b + c + d := by omega
  have he1 : (m : ℝ) * Real.binEntropy (a / m) =
      Real.negMulLog a + Real.negMulLog (b + c + d) - Real.negMulLog m := by
    rw [nat_mul_binEntropy_div (show a ≤ m by omega), hm_eq]; push_cast; ring
  have he2 : ((b + c + d : ℕ) : ℝ) * Real.binEntropy (b / (b + c + d : ℕ)) =
      Real.negMulLog b + Real.negMulLog (c + d) - Real.negMulLog (b + c + d : ℕ) := by
    rw [nat_mul_binEntropy_div (show b ≤ b + c + d by omega), show b + c + d - b = c + d by omega]
    push_cast; ring
  have he3 : ((c + d : ℕ) : ℝ) * Real.binEntropy (c / (c + d : ℕ)) =
      Real.negMulLog c + Real.negMulLog d - Real.negMulLog (c + d : ℕ) := by
    rw [nat_mul_binEntropy_div (show c ≤ c + d by omega), show c + d - c = d by omega]
  have hprod := mul_le_mul (mul_le_mul h1 h2 (Real.exp_pos _).le (by positivity))
    h3 (Real.exp_pos _).le (by positivity)
  rw [← Real.exp_add, ← Real.exp_add] at hprod
  have hexp_eq :
      (m : ℝ) * Real.binEntropy (a / m) +
        ((b + c + d : ℕ) : ℝ) * Real.binEntropy (b / (b + c + d : ℕ)) +
        ((c + d : ℕ) : ℝ) * Real.binEntropy (c / (c + d : ℕ)) =
        Real.negMulLog a + Real.negMulLog b + Real.negMulLog c + Real.negMulLog d -
          Real.negMulLog m := by
    rw [he1, he2, he3]
    push_cast
    ring
  rw [hexp_eq] at hprod
  have hrhs :
      (((m : ℝ) + 1) * (m.choose a : ℝ)) *
          ((((b + c + d : ℕ) : ℝ) + 1) * ((b + c + d).choose b : ℝ)) *
          ((((c + d : ℕ) : ℝ) + 1) * ((c + d).choose c : ℝ)) ≤
        (m + 1 : ℝ) ^ 3 * ((m ! : ℝ) / (a ! * b ! * c ! * d ! : ℝ)) := by
    subst hm
    have hle_m1 : ((b + c + d : ℕ) : ℝ) + 1 ≤ ((a + b + c + d : ℕ) : ℝ) + 1 := by
      exact_mod_cast (show b + c + d + 1 ≤ a + b + c + d + 1 by omega)
    have hle_m2 : ((c + d : ℕ) : ℝ) + 1 ≤ ((a + b + c + d : ℕ) : ℝ) + 1 := by
      exact_mod_cast (show c + d + 1 ≤ a + b + c + d + 1 by omega)
    rw [multinomial_four_eq]
    have hch1 : (((a + b + c + d : ℕ) : ℝ) + 1) * ((a + b + c + d).choose a : ℝ) *
        ((((b + c + d : ℕ) : ℝ) + 1) * ((b + c + d).choose b : ℝ)) *
        ((((c + d : ℕ) : ℝ) + 1) * ((c + d).choose c : ℝ)) =
        (((a + b + c + d : ℕ) : ℝ) + 1) * (((b + c + d : ℕ) : ℝ) + 1) *
          (((c + d : ℕ) : ℝ) + 1) *
          (((a + b + c + d).choose a : ℝ) * ((b + c + d).choose b : ℝ) *
            ((c + d).choose c : ℝ)) := by ring
    rw [hch1]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have hpow : (((a + b + c + d : ℕ) : ℝ) + 1) * (((b + c + d : ℕ) : ℝ) + 1) *
        (((c + d : ℕ) : ℝ) + 1) ≤
        (((a + b + c + d : ℕ) : ℝ) + 1) * (((a + b + c + d : ℕ) : ℝ) + 1) *
          (((a + b + c + d : ℕ) : ℝ) + 1) := by
      gcongr
    simpa [pow_three, mul_assoc] using hpow
  exact hprod.trans hrhs

/-- Upper bound on doubled four-part multinomial coefficient via binary entropy decomposition. -/
theorem multinomial_four_double_le_exp {a b c d m : ℕ} (hm : a + b + c + d = m) :
    ((2 * m)! : ℝ) / ((2 * a)! * (2 * b)! * (2 * c)! * (2 * d)! : ℝ) ≤
      Real.exp (2 * (Real.negMulLog a + Real.negMulLog b + Real.negMulLog c +
        Real.negMulLog d - Real.negMulLog m)) := by
  have hm2 : 2 * a + 2 * b + 2 * c + 2 * d = 2 * m := by omega
  rw [← hm2, multinomial_four_eq, hm2]
  have h1 := choose_le_exp_mul_binEntropy (show 2 * a ≤ 2 * m by omega)
  have h2 := choose_le_exp_mul_binEntropy (show 2 * b ≤ 2 * b + 2 * c + 2 * d by omega)
  have h3 := choose_le_exp_mul_binEntropy (show 2 * c ≤ 2 * c + 2 * d by omega)
  have hm_eq : 2 * m - 2 * a = 2 * b + 2 * c + 2 * d := by omega
  have he1 : ((2 * m : ℕ) : ℝ) * Real.binEntropy ((2 * a : ℕ) / (2 * m : ℕ)) =
      Real.negMulLog (2 * a : ℕ) + Real.negMulLog (2 * b + 2 * c + 2 * d : ℕ) -
        Real.negMulLog (2 * m : ℕ) := by
    rw [nat_mul_binEntropy_div (show 2 * a ≤ 2 * m by omega), hm_eq]
  have he2 : ((2 * b + 2 * c + 2 * d : ℕ) : ℝ) *
      Real.binEntropy ((2 * b : ℕ) / (2 * b + 2 * c + 2 * d : ℕ)) =
      Real.negMulLog (2 * b : ℕ) + Real.negMulLog (2 * c + 2 * d : ℕ) -
        Real.negMulLog (2 * b + 2 * c + 2 * d : ℕ) := by
    rw [nat_mul_binEntropy_div (show 2 * b ≤ 2 * b + 2 * c + 2 * d by omega),
      show 2 * b + 2 * c + 2 * d - 2 * b = 2 * c + 2 * d by omega]
  have he3 : ((2 * c + 2 * d : ℕ) : ℝ) *
      Real.binEntropy ((2 * c : ℕ) / (2 * c + 2 * d : ℕ)) =
      Real.negMulLog (2 * c : ℕ) + Real.negMulLog (2 * d : ℕ) -
        Real.negMulLog (2 * c + 2 * d : ℕ) := by
    rw [nat_mul_binEntropy_div (show 2 * c ≤ 2 * c + 2 * d by omega),
      show 2 * c + 2 * d - 2 * c = 2 * d by omega]
  have hprod := mul_le_mul (mul_le_mul h1 h2 (by positivity) (by positivity))
    h3 (by positivity) (by positivity)
  rw [← Real.exp_add, ← Real.exp_add, he1, he2, he3] at hprod
  have hneg2 (k : ℕ) : Real.negMulLog ((2 * k : ℕ) : ℝ) =
      2 * Real.negMulLog k - 2 * (k : ℝ) * Real.log 2 := by
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · simp
    have hkpos : (0 : ℝ) < k := by exact_mod_cast hk0
    push_cast
    rw [Real.negMulLog, Real.negMulLog, Real.log_mul (by norm_num) hkpos.ne']
    ring
  have hexp_double :
      (Real.negMulLog (2 * a : ℕ) + Real.negMulLog (2 * b + 2 * c + 2 * d : ℕ) -
          Real.negMulLog (2 * m : ℕ)) +
        (Real.negMulLog (2 * b : ℕ) + Real.negMulLog (2 * c + 2 * d : ℕ) -
          Real.negMulLog (2 * b + 2 * c + 2 * d : ℕ)) +
        (Real.negMulLog (2 * c : ℕ) + Real.negMulLog (2 * d : ℕ) -
          Real.negMulLog (2 * c + 2 * d : ℕ)) =
        2 * (Real.negMulLog a + Real.negMulLog b + Real.negMulLog c + Real.negMulLog d -
          Real.negMulLog m) := by
    rw [hneg2 a, hneg2 b, hneg2 c, hneg2 d, hneg2 m]
    have hsum : (a : ℝ) + b + c + d = m := by exact_mod_cast hm
    linarith [show 2 * (a : ℝ) * Real.log 2 + 2 * b * Real.log 2 + 2 * c * Real.log 2 +
      2 * d * Real.log 2 = 2 * m * Real.log 2 by rw [← hsum]; ring]
  rw [hexp_double] at hprod
  simpa only [show 2 * a + 2 * b + 2 * c + 2 * d = 2 * m by omega,
    show 2 * b + 2 * c + 2 * d = 2 * (b + c + d) by omega,
    show 2 * c + 2 * d = 2 * (c + d) by omega] using hprod

/-- Characterization of when a collision CNF `phiColl M` accepts `(x, y)`. -/
theorem eval_phiColl_eq_true_iff {n : ℕ} (M : TauCeti.PerfectMatching (Fin n))
    (x y : BitString n) :
    (phiColl M).eval (Fin.append x y) = true ↔
      ∀ i : Fin n, (x i, y i) = (x (M.val i), y (M.val i)) := by
  have hequiv (l₁ l₂ : Literal (Fin (n + n))) (z : BitString (n + n)) :
      (equivCNF l₁ l₂).eval z = true ↔ (z l₁.1 = l₁.2 ↔ z l₂.1 = l₂.2) := by
    rw [equivCNF_eq_clauses, CNF.eval_eq_true_iff]
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · intro h
      have hc1 := (Clause.eval_eq_true_iff z [l₁.negate, l₂]).1 (h _ (Or.inl rfl))
      have hc2 := (Clause.eval_eq_true_iff z [l₂.negate, l₁]).1 (h _ (Or.inr rfl))
      obtain ⟨m1, hm1, hm1z⟩ := hc1
      obtain ⟨m2, hm2, hm2z⟩ := hc2
      rw [List.mem_cons, List.mem_singleton] at hm1 hm2
      constructor
      · intro hl1
        rcases hm1 with rfl | rfl
        · exact absurd hl1 ((holds_negate z l₁).1 hm1z)
        · exact hm1z
      · intro hl2
        rcases hm2 with rfl | rfl
        · exact absurd hl2 ((holds_negate z l₂).1 hm2z)
        · exact hm2z
    · intro hiff c hc
      rcases hc with rfl | rfl
      · rw [Clause.eval_eq_true_iff]
        by_cases hl1 : z l₁.1 = l₁.2
        · exact ⟨l₂, by simp, hiff.1 hl1⟩
        · exact ⟨l₁.negate, by simp, (holds_negate z l₁).2 hl1⟩
      · rw [Clause.eval_eq_true_iff]
        by_cases hl2 : z l₂.1 = l₂.2
        · exact ⟨l₁, by simp, hiff.2 hl2⟩
        · exact ⟨l₂.negate, by simp, (holds_negate z l₂).2 hl2⟩
  rw [phiColl_eq_flatMap, CNF.eval_eq_true_iff]
  constructor
  · intro h i
    have hi1 : equivCNF (Fin.castAdd n i, true) (Fin.castAdd n (M.val i), true) ⊆ phiColl M := by
      intro c hc
      rw [phiColl_eq_flatMap, List.mem_flatMap]
      exact ⟨i, List.mem_finRange i, List.mem_append_left _ hc⟩
    have hi2 : equivCNF (Fin.natAdd n i, true) (Fin.natAdd n (M.val i), true) ⊆ phiColl M := by
      intro c hc
      rw [phiColl_eq_flatMap, List.mem_flatMap]
      exact ⟨i, List.mem_finRange i, List.mem_append_right _ hc⟩
    have hx := (hequiv _ _ (Fin.append x y)).1
      ((CNF.eval_eq_true_iff _ _).2 fun c hc => h c (hi1 hc))
    have hy := (hequiv _ _ (Fin.append x y)).1
      ((CNF.eval_eq_true_iff _ _).2 fun c hc => h c (hi2 hc))
    simp only [Fin.append_left, Fin.append_right] at hx hy
    exact Prod.ext (Bool.eq_iff_iff.2 hx) (Bool.eq_iff_iff.2 hy)
  · intro hall c hc
    rw [List.mem_flatMap] at hc
    obtain ⟨i, -, hci⟩ := hc
    rcases List.mem_append.1 hci with h1 | h2
    · refine (CNF.eval_eq_true_iff (Fin.append x y) _).1 ((hequiv _ _ _).2 ?_) c h1
      simp only [Fin.append_left]
      exact Bool.eq_iff_iff.1 (congrArg Prod.fst (hall i))
    · refine (CNF.eval_eq_true_iff (Fin.append x y) _).1 ((hequiv _ _ _).2 ?_) c h2
      simp only [Fin.append_right]
      exact Bool.eq_iff_iff.1 (congrArg Prod.snd (hall i))

/-- `phiColl M` is a 2-CNF. -/
theorem isTwoCNF_phiColl {n : ℕ} (M : TauCeti.PerfectMatching (Fin n)) : IsTwoCNF (phiColl M) := by
  intro c hc
  rw [phiColl_eq_flatMap, List.mem_flatMap] at hc
  obtain ⟨i, -, hci⟩ := hc
  rcases List.mem_append.1 hci with h | h <;>
  · simp only [equivCNF_eq_clauses, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> simp

/-- Bijection between perfect matchings accepted by `(x, y)` under `phiColl` and tuples of
perfect matchings on the four pattern fibers. -/
def phiCollAcceptedEquiv {n : ℕ} (x y : BitString n) :
    {M : TauCeti.PerfectMatching (Fin n) // (phiColl M).eval (Fin.append x y) = true} ≃
      ∀ s : Bool × Bool, TauCeti.PerfectMatching {i : Fin n // (x i, y i) = s} where
  toFun M s :=
    have hM (i : Fin n) : (x i, y i) = (x (M.1.val i), y (M.1.val i)) :=
      (eval_phiColl_eq_true_iff M.1 x y).1 M.2 i
    TauCeti.PerfectMatching.mk
      { toFun := fun i => ⟨M.1.val i.1, (hM i.1).symm.trans i.2⟩
        invFun := fun i => ⟨M.1.val i.1, (hM i.1).symm.trans i.2⟩
        left_inv := fun i => Subtype.ext (M.1.apply_apply i.1)
        right_inv := fun i => Subtype.ext (M.1.apply_apply i.1) }
      (fun i => Subtype.ext (M.1.apply_apply i.1))
      (fun i h => M.1.apply_ne i.1 (congrArg Subtype.val h))
  invFun f :=
    have hfn_inv (i : Fin n) :
        ((f (x ((f (x i, y i)).val ⟨i, rfl⟩).1, y ((f (x i, y i)).val ⟨i, rfl⟩).1)).val
          ⟨((f (x i, y i)).val ⟨i, rfl⟩).1, rfl⟩).1 = i := by
      have haux : ∀ s₁ s₂ (hs : s₁ = s₂) (a : {k : Fin n // (x k, y k) = s₁}),
          ((f s₂).val ⟨a.1, hs ▸ a.2⟩).1 = ((f s₁).val a).1 := by
        rintro s₁ _ rfl a; rfl
      have hs : (x i, y i) =
          (x ((f (x i, y i)).val ⟨i, rfl⟩).1, y ((f (x i, y i)).val ⟨i, rfl⟩).1) :=
        (((f (x i, y i)).val ⟨i, rfl⟩).2).symm
      rw [haux _ _ hs ((f (x i, y i)).val ⟨i, rfl⟩), (f (x i, y i)).apply_apply]
    let perm : Equiv.Perm (Fin n) :=
      { toFun := fun i => ((f (x i, y i)).val ⟨i, rfl⟩).1
        invFun := fun i => ((f (x i, y i)).val ⟨i, rfl⟩).1
        left_inv := fun i => hfn_inv i
        right_inv := fun i => hfn_inv i }
    let M : TauCeti.PerfectMatching (Fin n) :=
      TauCeti.PerfectMatching.mk perm hfn_inv
        (fun i h => (f (x i, y i)).apply_ne ⟨i, rfl⟩ (Subtype.ext h))
    ⟨M, (eval_phiColl_eq_true_iff M x y).2 fun i => by
      simp only [M, TauCeti.PerfectMatching.val_mk, perm, Equiv.coe_fn_mk]
      exact (((f (x i, y i)).val ⟨i, rfl⟩).2).symm⟩
  left_inv M := by
    ext i
    simp
  right_inv f := by
    ext s i
    rcases i with ⟨i, rfl⟩
    simp

/-- Exact counting formula (Equation 3) for `phiColl` acceptance count. -/
theorem card_phiColl_accepted {n : ℕ} (x y : BitString n) (k : Bool × Bool → ℕ)
    (hk : ∀ s, patternCount s x y = 2 * k s) :
    #{M : TauCeti.PerfectMatching (Fin n) | (phiColl M).eval (Fin.append x y) = true} =
      ∏ s : Bool × Bool, (2 * k s - 1)‼ := by
  classical
  have h1 : #{M : TauCeti.PerfectMatching (Fin n) | (phiColl M).eval (Fin.append x y) = true} =
      Fintype.card {M : TauCeti.PerfectMatching (Fin n) // (phiColl M).eval (Fin.append x y) =
        true} :=
    (Fintype.card_subtype _).symm
  rw [h1, Fintype.card_congr (phiCollAcceptedEquiv x y), Fintype.card_pi]
  refine Finset.prod_congr rfl fun s _ => ?_
  refine TauCeti.card_perfectMatching _ ?_
  rw [Fintype.card_subtype, ← hk s, patternCount_eq_card]

/-- Concavity inequality for 4-outcome Shannon entropy with fixed `p₁₁`:
`∑ s, negMulLog (P s) ≤ qaryEntropy 4 (1 - P (true, true))`. -/
theorem sum_negMulLog_le_qaryEntropy {P : Bool × Bool → ℝ} (hP0 : ∀ s, 0 ≤ P s)
    (hPsum : ∑ s : Bool × Bool, P s = 1) :
    ∑ s : Bool × Bool, Real.negMulLog (P s) ≤ Real.qaryEntropy 4 (1 - P (true, true)) := by
  let S3 : Finset (Bool × Bool) := {(true, false), (false, true), (false, false)}
  have hS3_eq (g : Bool × Bool → ℝ) :
      ∑ s ∈ S3, g s = g (true, false) + g (false, true) + g (false, false) := by
    dsimp [S3]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    ring
  have hS3_sum : ∑ s ∈ S3, P s = 1 - P (true, true) := by
    have hsplit : ∑ s : Bool × Bool, P s = P (true, true) + ∑ s ∈ S3, P s := by
      rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool, hS3_eq]
      ring
    linarith
  have hconc := Real.concaveOn_negMulLog.le_map_sum (t := S3)
    (w := fun _ => (1 / 3 : ℝ)) (p := P) (fun _ _ => by norm_num)
    (by rw [hS3_eq]; norm_num) (fun s _ => hP0 s)
  simp only [smul_eq_mul, ← Finset.mul_sum, hS3_sum] at hconc
  have h3conc : ∑ s ∈ S3, Real.negMulLog (P s) ≤
      3 * Real.negMulLog ((1 - P (true, true)) / 3) := by
    have : (1 / 3 : ℝ) * (1 - P (true, true)) = (1 - P (true, true)) / 3 := by ring
    rw [this] at hconc
    linarith
  have hq : Real.negMulLog (P (true, true)) + 3 * Real.negMulLog ((1 - P (true, true)) / 3) =
      Real.qaryEntropy 4 (1 - P (true, true)) := by
    have h1p0 : 0 ≤ 1 - P (true, true) := by rw [← hS3_sum]; exact sum_nonneg fun s _ => hP0 s
    rw [Real.qaryEntropy, show ((4 : ℕ) : ℤ) - 1 = (3 : ℤ) by norm_num, Int.cast_ofNat,
      Real.binEntropy_one_sub, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    rcases h1p0.eq_or_lt with hp1 | hp1
    · rw [← hp1]
      simp
    · simp only [Real.negMulLog]
      rw [Real.log_div hp1.ne' (by norm_num)]
      ring
  have hfull : ∑ s : Bool × Bool, Real.negMulLog (P s) =
      Real.negMulLog (P (true, true)) + ∑ s ∈ S3, Real.negMulLog (P s) := by
    rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool, hS3_eq]
    ring
  linarith

/-- Monotonicity of `xPatternEntropy2` on `[1/4, 1]` and maximality at `1/4`:
for `p ∈ [1/4, 1]` and any `q ∈ [0, 1]` with `max (1/4) p ≤ q` (or simply `p ≤ q` when `p ≥ 1/4`),
`Real.qaryEntropy 4 (1 - q) ≤ Real.qaryEntropy 4 (1 - p)`. -/
theorem qaryEntropy_four_one_sub_le {p q : ℝ} (hp14 : 1 / 4 ≤ p) (hpq : p ≤ q) (hq1 : q ≤ 1) :
    Real.qaryEntropy 4 (1 - q) ≤ Real.qaryEntropy 4 (1 - p) := by
  have hmono := Real.qaryEntropy_strictMonoOn (q := 4) (by norm_num)
  exact hmono.monotoneOn ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)

/-- Maximum of `Real.qaryEntropy 4` on `[0, 1]` is attained at `3/4` (so `xPatternEntropy2` is
maximized at `1/4`). -/
theorem qaryEntropy_four_le_three_quarters {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Real.qaryEntropy 4 t ≤ Real.qaryEntropy 4 (3 / 4) := by
  rcases le_total t (3 / 4) with ht | ht
  · exact (Real.qaryEntropy_strictMonoOn (q := 4) (by norm_num)).monotoneOn
      ⟨ht0, by linarith⟩ ⟨by norm_num, by norm_num⟩ ht
  · exact (Real.qaryEntropy_strictAntiOn (q := 4) (by norm_num)).antitoneOn
      ⟨by norm_num, by norm_num⟩ ⟨by linarith, ht1⟩ ht

/-- Core Claim 5 ratio bound for `m ≥ 1` in terms of `Real.qaryEntropy 4 (1 - p₁₁)`. -/
theorem claim5_phiColl_prob_core {m : ℕ} (hm0 : 0 < m) (x y : BitString (2 * m))
    (heven : ∀ s : Bool × Bool, Even (patternCount s x y)) :
    ((m + 1 : ℝ) ^ 3)⁻¹ *
        Real.exp (-((m : ℝ) * Real.qaryEntropy 4 (1 - patternFrac (true, true) x y))) ≤
      (#{M : TauCeti.PerfectMatching (Fin (2 * m)) |
          (phiColl M).eval (Fin.append x y) = true} : ℝ) /
        Fintype.card (TauCeti.PerfectMatching (Fin (2 * m))) ∧
      0 ≤ patternFrac (true, true) x y ∧ patternFrac (true, true) x y ≤ 1 := by
  let k : Bool × Bool → ℕ := fun s => patternCount s x y / 2
  have hk (s : Bool × Bool) : patternCount s x y = 2 * k s := by
    obtain ⟨r, hr⟩ := heven s
    have hr2 : patternCount s x y = 2 * r := by omega
    simp [k, hr2]
  have hsum_pat : ∑ s : Bool × Bool, patternCount s x y = 2 * m := by
    have : (univ : Finset (Fin (2 * m))).card =
        ∑ s : Bool × Bool, #{i : Fin (2 * m) | (x i, y i) = s} :=
      Finset.card_eq_sum_card_fiberwise (f := fun i => (x i, y i)) fun i _ => mem_univ _
    simpa [patternCount_eq_card] using this.symm
  have hsum_k : ∑ s : Bool × Bool, k s = m := by
    have : 2 * ∑ s : Bool × Bool, k s = 2 * m := by
      rw [Finset.mul_sum]
      calc ∑ s : Bool × Bool, 2 * k s = ∑ s : Bool × Bool, patternCount s x y :=
            sum_congr rfl fun s _ => (hk s).symm
        _ = 2 * m := hsum_pat
    omega
  rw [card_phiColl_accepted x y k hk,
    TauCeti.card_perfectMatching (Fin (2 * m)) (Fintype.card_fin (2 * m))]
  set a := k (true, true); set b := k (true, false)
  set c := k (false, true); set d := k (false, false)
  have habcd : a + b + c + d = m := by
    rw [← hsum_k, Fintype.sum_prod_type]; simp only [Fintype.sum_bool]; ring
  have hprod_df : (∏ s : Bool × Bool, (2 * k s - 1)‼) =
      (2 * a - 1)‼ * (2 * b - 1)‼ * (2 * c - 1)‼ * (2 * d - 1)‼ := by
    rw [Fintype.prod_prod_type]; simp only [Fintype.prod_bool]; ring
  have hratio_eq :
      ((∏ s : Bool × Bool, (2 * k s - 1)‼ : ℕ) : ℝ) / ((2 * m - 1)‼ : ℝ) =
        ((m ! : ℝ) / (a ! * b ! * c ! * d ! : ℝ)) /
          (((2 * m)! : ℝ) / ((2 * a)! * (2 * b)! * (2 * c)! * (2 * d)! : ℝ)) := by
    rw [hprod_df]; push_cast
    have ha_eq : ((2 * a)! : ℝ) = 2 ^ a * a ! * (2 * a - 1)‼ := by
      exact_mod_cast two_mul_factorial_eq a
    have hb_eq : ((2 * b)! : ℝ) = 2 ^ b * b ! * (2 * b - 1)‼ := by
      exact_mod_cast two_mul_factorial_eq b
    have hc_eq : ((2 * c)! : ℝ) = 2 ^ c * c ! * (2 * c - 1)‼ := by
      exact_mod_cast two_mul_factorial_eq c
    have hd_eq : ((2 * d)! : ℝ) = 2 ^ d * d ! * (2 * d - 1)‼ := by
      exact_mod_cast two_mul_factorial_eq d
    have hm_eq : ((2 * m)! : ℝ) = 2 ^ m * m ! * (2 * m - 1)‼ := by
      exact_mod_cast two_mul_factorial_eq m
    have hpow2 : (2 : ℝ) ^ a * (2 : ℝ) ^ b * (2 : ℝ) ^ c * (2 : ℝ) ^ d = (2 : ℝ) ^ m := by
      rw [← pow_add, ← pow_add, ← pow_add, habcd]
    rw [ha_eq, hb_eq, hc_eq, hd_eq, hm_eq]
    have hpos1 : ((2 * m - 1)‼ : ℝ) ≠ 0 := by exact_mod_cast (Nat.doubleFactorial_pos _).ne'
    have hpos2 : (m ! : ℝ) ≠ 0 := by positivity
    have hpos3 : (a ! : ℝ) ≠ 0 := by positivity
    have hpos4 : (b ! : ℝ) ≠ 0 := by positivity
    have hpos5 : (c ! : ℝ) ≠ 0 := by positivity
    have hpos6 : (d ! : ℝ) ≠ 0 := by positivity
    have hpos7 : ((2 * a - 1)‼ : ℝ) ≠ 0 := by exact_mod_cast (Nat.doubleFactorial_pos _).ne'
    have hpos8 : ((2 * b - 1)‼ : ℝ) ≠ 0 := by exact_mod_cast (Nat.doubleFactorial_pos _).ne'
    have hpos9 : ((2 * c - 1)‼ : ℝ) ≠ 0 := by exact_mod_cast (Nat.doubleFactorial_pos _).ne'
    have hpos10 : ((2 * d - 1)‼ : ℝ) ≠ 0 := by exact_mod_cast (Nat.doubleFactorial_pos _).ne'
    have h2pow : (2 : ℝ) ^ m ≠ 0 := by positivity
    field_simp [hpos1, hpos2, hpos3, hpos4, hpos5, hpos6, hpos7, hpos8, hpos9, hpos10, h2pow]
    exact hpow2.symm
  rw [hratio_eq]
  set E := Real.negMulLog a + Real.negMulLog b + Real.negMulLog c + Real.negMulLog d -
    Real.negMulLog m
  have hnum := exp_mul_entropy_le_multinomial_four habcd
  have hden := multinomial_four_double_le_exp habcd
  have hnum_div : ((m + 1 : ℝ) ^ 3)⁻¹ * Real.exp E ≤ ((m ! : ℝ) / (a ! * b ! * c ! * d ! : ℝ)) := by
    rw [inv_mul_eq_div, div_le_iff₀ (by positivity)]; linarith
  have hden_pos : (0 : ℝ) < ((2 * m)! : ℝ) / ((2 * a)! * (2 * b)! * (2 * c)! * (2 * d)! : ℝ) := by
    positivity
  have hcomb : ((m + 1 : ℝ) ^ 3)⁻¹ * Real.exp (-E) ≤
      ((m ! : ℝ) / (a ! * b ! * c ! * d ! : ℝ)) /
        (((2 * m)! : ℝ) / ((2 * a)! * (2 * b)! * (2 * c)! * (2 * d)! : ℝ)) := by
    calc ((m + 1 : ℝ) ^ 3)⁻¹ * Real.exp (-E)
        = (((m + 1 : ℝ) ^ 3)⁻¹ * Real.exp E) / Real.exp (2 * E) := by
            rw [mul_div_assoc, ← Real.exp_sub, show E - 2 * E = -E by ring]
      _ ≤ ((m ! : ℝ) / (a ! * b ! * c ! * d ! : ℝ)) /
            (((2 * m)! : ℝ) / ((2 * a)! * (2 * b)! * (2 * c)! * (2 * d)! : ℝ)) :=
            div_le_div₀ (by positivity) hnum_div hden_pos hden
  let P : Bool × Bool → ℝ := fun s => (k s : ℝ) / m
  have hP0 : ∀ s, 0 ≤ P s := fun s => by positivity
  have hPsum : ∑ s : Bool × Bool, P s = 1 := by
    rw [← Finset.sum_div]
    have hs : ∑ s : Bool × Bool, (k s : ℝ) = m := by exact_mod_cast hsum_k
    rw [hs, div_self (by positivity)]
  have hP11_eq : P (true, true) = patternFrac (true, true) x y := by
    simp only [P, k, patternFrac_eq_div]
    have h2 : (patternCount (true, true) x y : ℝ) =
        2 * ((patternCount (true, true) x y / 2 : ℕ) : ℝ) := by
      exact_mod_cast hk (true, true)
    rw [h2]; push_cast
    have hm_ne : (m : ℝ) ≠ 0 := by positivity
    field_simp [hm_ne]
  have hP11_le1 : P (true, true) ≤ 1 := by
    rw [← hPsum]; exact Finset.single_le_sum (fun s _ => hP0 s) (mem_univ (true, true))
  have hE_le : E ≤ (m : ℝ) * Real.qaryEntropy 4 (1 - patternFrac (true, true) x y) := by
    rw [show E = Real.negMulLog a + Real.negMulLog b + Real.negMulLog c + Real.negMulLog d -
      Real.negMulLog m from rfl, (mul_sum_negMulLog_four habcd).symm, ← hP11_eq]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg m)
    have hs := sum_negMulLog_le_qaryEntropy hP0 hPsum
    have hsum_eq : ∑ s : Bool × Bool, Real.negMulLog (P s) =
        Real.negMulLog (a / m) + Real.negMulLog (b / m) +
          Real.negMulLog (c / m) + Real.negMulLog (d / m) := by
      rw [Fintype.sum_prod_type]; simp only [Fintype.sum_bool, P, a, b, c, d]; ring
    linarith
  refine ⟨(mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg hE_le))
    (by positivity)).trans hcomb, hP11_eq ▸ hP0 (true, true), hP11_eq ▸ hP11_le1⟩

/-- **Claim 5**: for `n = 2 * m`, `(x, y)` with all pattern counts even, and `1/4 ≤ p ≤ p₁₁(x, y)`,
`Pr_M[phiColl M (x, y) = 1] ≥ ((m + 1) ^ 3)⁻¹ * 2 ^ (-m * xPatternEntropy2 p)`. -/
theorem claim5_phiColl_prob {m : ℕ} (x y : BitString (2 * m))
    (heven : ∀ s : Bool × Bool, Even (patternCount s x y))
    {p : ℝ} (hp14 : 1 / 4 ≤ p) (_hp1 : p ≤ 1)
    (hp11 : p ≤ patternFrac (true, true) x y) :
    ((m + 1 : ℝ) ^ 3)⁻¹ * (2 : ℝ) ^ (-((m : ℝ) * xPatternEntropy2 p)) ≤
      (#{M : TauCeti.PerfectMatching (Fin (2 * m)) |
          (phiColl M).eval (Fin.append x y) = true} : ℝ) /
        Fintype.card (TauCeti.PerfectMatching (Fin (2 * m))) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · let M₀ : TauCeti.PerfectMatching (Fin (2 * 0)) :=
      TauCeti.PerfectMatching.mk (Equiv.refl _) (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
    have huniq (M : TauCeti.PerfectMatching (Fin (2 * 0))) : M = M₀ :=
      Subtype.ext (Equiv.ext fun i => Fin.elim0 i)
    have hm : Fintype.card (TauCeti.PerfectMatching (Fin (2 * 0))) = 1 := by
      rw [TauCeti.card_perfectMatching _ (by simp : Fintype.card (Fin (2 * 0)) = 2 * 0)]; rfl
    have hacc : #{M : TauCeti.PerfectMatching (Fin (2 * 0)) |
        (phiColl M).eval (Fin.append x y) = true} = 1 := by
      rw [Finset.card_eq_one]
      refine ⟨M₀, Finset.ext fun M => ?_⟩
      simp only [mem_filter, mem_univ, true_and, mem_singleton, huniq M, iff_true]
      rw [eval_phiColl_eq_true_iff]
      exact fun i => Fin.elim0 i
    rw [hm, hacc]; norm_num
  obtain ⟨hcore, _, hle1⟩ := claim5_phiColl_prob_core hm0 x y heven
  have hqary := qaryEntropy_four_one_sub_le hp14 hp11 hle1
  have h2pow_eq : (2 : ℝ) ^ (-((m : ℝ) * xPatternEntropy2 p)) =
      Real.exp (-((m : ℝ) * Real.qaryEntropy 4 (1 - p))) := by
    rw [xPatternEntropy2_eq_div, two_rpow_eq_exp_mul_log]
    have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    congr 1; field_simp [hlog2]
  rw [h2pow_eq]
  refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg
    (mul_le_mul_of_nonneg_left hqary (Nat.cast_nonneg m)))) (by positivity)) hcore

/-- **Claim 5 (unconditional `1/4` bound)**: for any `(x, y)` with all pattern counts even,
`Pr_M[phiColl M (x, y) = 1] ≥ ((m + 1) ^ 3)⁻¹ * 2 ^ (-m * xPatternEntropy2 (1 / 4))`. -/
theorem claim5_phiColl_prob_quarter {m : ℕ} (x y : BitString (2 * m))
    (heven : ∀ s : Bool × Bool, Even (patternCount s x y)) :
    ((m + 1 : ℝ) ^ 3)⁻¹ * (2 : ℝ) ^ (-((m : ℝ) * xPatternEntropy2 (1 / 4))) ≤
      (#{M : TauCeti.PerfectMatching (Fin (2 * m)) |
          (phiColl M).eval (Fin.append x y) = true} : ℝ) /
        Fintype.card (TauCeti.PerfectMatching (Fin (2 * m))) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · let M₀ : TauCeti.PerfectMatching (Fin (2 * 0)) :=
      TauCeti.PerfectMatching.mk (Equiv.refl _) (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
    have huniq (M : TauCeti.PerfectMatching (Fin (2 * 0))) : M = M₀ :=
      Subtype.ext (Equiv.ext fun i => Fin.elim0 i)
    have hm : Fintype.card (TauCeti.PerfectMatching (Fin (2 * 0))) = 1 := by
      rw [TauCeti.card_perfectMatching _ (by simp : Fintype.card (Fin (2 * 0)) = 2 * 0)]; rfl
    have hacc : #{M : TauCeti.PerfectMatching (Fin (2 * 0)) |
        (phiColl M).eval (Fin.append x y) = true} = 1 := by
      rw [Finset.card_eq_one]
      refine ⟨M₀, Finset.ext fun M => ?_⟩
      simp only [mem_filter, mem_univ, true_and, mem_singleton, huniq M, iff_true]
      rw [eval_phiColl_eq_true_iff]
      exact fun i => Fin.elim0 i
    rw [hm, hacc]; norm_num
  obtain ⟨hcore, hge0, hle1⟩ := claim5_phiColl_prob_core hm0 x y heven
  have hmax := qaryEntropy_four_le_three_quarters (t := 1 - patternFrac (true, true) x y)
    (by linarith) (by linarith)
  have h2pow_eq : (2 : ℝ) ^ (-((m : ℝ) * xPatternEntropy2 (1 / 4))) =
      Real.exp (-((m : ℝ) * Real.qaryEntropy 4 (3 / 4))) := by
    rw [xPatternEntropy2_eq_div, two_rpow_eq_exp_mul_log]
    have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    have h34 : (1 : ℝ) - 1 / 4 = 3 / 4 := by norm_num
    rw [h34]; congr 1; field_simp [hlog2]
  rw [h2pow_eq]
  refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg
    (mul_le_mul_of_nonneg_left hmax (Nat.cast_nonneg m)))) (by positivity)) hcore

/-- Unified Claim 5 bound at `max (1/4) q` for any `q ≤ patternFrac (true, true) x y`. -/
theorem claim5_phiColl_prob_max {m : ℕ} (x y : BitString (2 * m))
    (heven : ∀ s : Bool × Bool, Even (patternCount s x y))
    {q : ℝ} (hq1 : q ≤ 1) (hq11 : q ≤ patternFrac (true, true) x y) :
    ((m + 1 : ℝ) ^ 3)⁻¹ * (2 : ℝ) ^ (-((m : ℝ) * xPatternEntropy2 (max (1 / 4) q))) ≤
      (#{M : TauCeti.PerfectMatching (Fin (2 * m)) |
          (phiColl M).eval (Fin.append x y) = true} : ℝ) /
        Fintype.card (TauCeti.PerfectMatching (Fin (2 * m))) := by
  rcases le_total (1 / 4 : ℝ) q with hq | hq
  · rw [max_eq_right hq]
    exact claim5_phiColl_prob x y heven hq hq1 hq11
  · rw [max_eq_left hq]
    exact claim5_phiColl_prob_quarter x y heven

/-! ### 4. Warm-up circuit for `fₙ` and Lemma 4 -/

/-- Target 1-inputs of `partialWarmupFun p`. -/
noncomputable def warmupOneSet (n : ℕ) (p : ℝ) : Finset (BitString (n + n)) :=
  univ.filter fun z => partialWarmupFun p (fstBits z) (sndBits z) = some true

/-- Allowed consistent-accept set `T_f` (`partialWarmupFun p ≠ some false`) for `fₙ`. -/
noncomputable def warmupAllowSet (n : ℕ) (p : ℝ) : Finset (BitString (n + n)) :=
  univ.filter fun z => partialWarmupFun p (fstBits z) (sndBits z) ≠ some false

/-- Filter characterization of `warmupAllowSet`. -/
theorem warmupAllowSet_eq_filter (n : ℕ) (p : ℝ) :
    warmupAllowSet n p =
      univ.filter fun z => partialWarmupFun p (fstBits z) (sndBits z) ≠ some false := rfl

theorem warmupOneSet_subset (n : ℕ) (p : ℝ) : warmupOneSet n p ⊆ warmupAllowSet n p := by
  intro z hz
  simp only [warmupOneSet, warmupAllowSet, mem_filter, mem_univ, true_and] at hz ⊢
  rw [hz]
  simp

/-- Every collision CNF `phiColl M` is consistent with `warmupAllowSet`. -/
theorem phiColl_mem_warmupAllowSet {n : ℕ} (M : TauCeti.PerfectMatching (Fin n))
    (p : ℝ) (z : BitString (n + n)) (hz : (phiColl M).eval z = true) :
    z ∈ warmupAllowSet n p := by
  have hev : ∀ s : Bool × Bool, Even (patternCount s (fstBits z) (sndBits z)) := by
    have hM : ∀ i : Fin n, (fstBits z i, sndBits z i) =
        (fstBits z (M.val i), sndBits z (M.val i)) := by
      have hz' : (phiColl M).eval (Fin.append (fstBits z) (sndBits z)) = true := by
        simpa [append_fstBits_sndBits] using hz
      exact (eval_phiColl_eq_true_iff M _ _).1 hz'
    intro s
    have hmaps : ∀ i ∈ (univ.filter fun i : Fin n => (fstBits z i, sndBits z i) = s),
        M.val i ∈ (univ.filter fun i : Fin n => (fstBits z i, sndBits z i) = s) := by
      intro i hi
      rw [mem_filter] at hi ⊢
      exact ⟨mem_univ _, (hM i).symm.trans hi.2⟩
    simpa [patternCount_eq_card] using M.prop.even_card_of_mapsTo hmaps
  have hnotodd : ¬ Odd (patternCount (true, true) (fstBits z) (sndBits z)) :=
    Nat.not_odd_iff_even.2 (hev (true, true))
  rw [warmupAllowSet, mem_filter]
  refine ⟨mem_univ _, ?_⟩
  rw [partialWarmupFun_eq_ite]
  simp only [hnotodd, ↓reduceIte]
  split_ifs <;> simp

private noncomputable def phiCollConsistent (m : ℕ) (q : ℝ)
    (M : TauCeti.PerfectMatching (Fin (2 * m))) :
    ConsistentTwoCNF (warmupAllowSet (2 * m) q) :=
  ⟨cnfToCanonTwoCNF (phiColl M) (isTwoCNF_phiColl M), fun z hz => by
    rw [eval_cnfToCanonTwoCNF] at hz
    exact phiColl_mem_warmupAllowSet M q z hz⟩

/-- **Warm-up cover for `f_{2m}`** for any `q ≤ 1`: `warmupOneSet (2 * m) q` is covered
inside `warmupAllowSet (2 * m) q` using at most
`(1 + 4 * m * log 2) * (m + 1)^3 * 2 ^ (m * xPatternEntropy2 (max (1/4) q))` canonical 2-CNFs. -/
theorem lemma4_warmup_cover (m : ℕ) {q : ℝ} (hq1 : q ≤ 1) :
    (intCoverOpt (warmupOneSet (2 * m) q) (warmupAllowSet (2 * m) q) : ℝ) ≤
      (1 + (2 * m + 2 * m : ℕ) * Real.log 2) * ((m + 1 : ℝ) ^ 3) *
        (2 : ℝ) ^ ((m : ℝ) * xPatternEntropy2 (max (1 / 4) q)) := by
  let N_M : ℝ := Fintype.card (TauCeti.PerfectMatching (Fin (2 * m)))
  have hNM_pos : 0 < N_M := by
    have hcard : Fintype.card (TauCeti.PerfectMatching (Fin (2 * m))) = (2 * m - 1)‼ :=
      TauCeti.card_perfectMatching _ (Fintype.card_fin _)
    have hnat : 0 < Fintype.card (TauCeti.PerfectMatching (Fin (2 * m))) :=
      hcard ▸ Nat.doubleFactorial_pos _
    dsimp only [N_M]
    exact_mod_cast hnat
  let w : TauCeti.PerfectMatching (Fin (2 * m)) → ℝ := fun _ => 1 / N_M
  have hw0 : ∀ M, 0 ≤ w M := fun _ => by positivity
  have hwsum : ∑ M : TauCeti.PerfectMatching (Fin (2 * m)), w M = 1 := by
    simp only [w, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [mul_one_div, div_self hNM_pos.ne']
  let L : ℝ := ((m + 1 : ℝ) ^ 3)⁻¹ *
    (2 : ℝ) ^ (-((m : ℝ) * xPatternEntropy2 (max (1 / 4) q)))
  have hL_pos : 0 < L := by positivity
  have hcov : ∀ z ∈ warmupOneSet (2 * m) q,
      L ≤ ∑ M : TauCeti.PerfectMatching (Fin (2 * m)) with
        (phiCollConsistent m q M).1.eval z = true, w M := by
    intro z hz
    rw [warmupOneSet, mem_filter] at hz
    replace hz := hz.2
    rw [partialWarmupFun_eq_ite] at hz
    split_ifs at hz with hodd hev_p
    · exact absurd hz (by simp)
    · have hsum_acc :
          ∑ M : TauCeti.PerfectMatching (Fin (2 * m)) with
            (phiCollConsistent m q M).1.eval z = true, w M =
            (#{M : TauCeti.PerfectMatching (Fin (2 * m)) |
              (phiColl M).eval (Fin.append (fstBits z) (sndBits z)) = true} : ℝ) / N_M := by
        simp only [w, Finset.sum_const, nsmul_eq_mul, mul_one_div]
        refine congrArg (· / N_M) (congrArg Nat.cast (congrArg Finset.card ?_))
        ext M
        simp only [mem_filter, mem_univ, true_and, phiCollConsistent, eval_cnfToCanonTwoCNF,
          append_fstBits_sndBits]
      rw [hsum_acc]
      dsimp only [L, N_M]
      exact claim5_phiColl_prob_max (fstBits z) (sndBits z) hev_p.1 hq1 hev_p.2
  have hscaled := intCoverOpt_le_of_pushforward (warmupOneSet_subset (2 * m) q)
    (phiCollConsistent m q) w hw0 hL_pos hwsum.le hcov
  have hL_inv : 1 / L =
      ((m + 1 : ℝ) ^ 3) * (2 : ℝ) ^ ((m : ℝ) * xPatternEntropy2 (max (1 / 4) q)) := by
    simp only [L]
    rw [one_div, mul_inv, inv_inv, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), neg_neg]
  rw [hL_inv] at hscaled
  simpa [mul_assoc] using hscaled

end Papers.lipics_mfcs_2023_51
