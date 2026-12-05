module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marta Irene García Cid, Laura Ortiz Martín,
   David Domingo Martín, Rodrigo Martín Sánchez-Ledesma, Juan Pedro Brito Méndez, Vicente Martín
   Ayuso, "A Feasible Hybrid Quantum-Assisted Digital Signature for Arbitrary Message Length",
   arXiv:2303.00767, https://arxiv.org/abs/2303.00767. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Foundations.Data.BitString
public import Cslib.Probability.PMF
public import Mathlib.Basic.Real.Basic
import CslibFrontier.Foundations.Data.BitString.Basic
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Security Strength Analysis: Collision, Second Preimage, Preimage, and XOF Extension

This module formalizes Section II.D (Security Strength, Table IV, Eq. (3), Eq. (4), and the XOF
block-extension analysis, `main.tex:276-333`) of `arXiv:2303.00767` (García Cid et al., 2023).

## Main definitions

- `birthdayCollisionProb`: exact birthday collision probability
  `1 - ∏_{i=0}^{q-1} (1 - i / N)` for a random map `Fin q → Fin N`.
- `paperCollisionBound`: the paper's Eq. (3) collision-resistance formula
  `P_col(x, k) = 1 - exp(-(2^x + 1)^2 / (2(2^k + 1 - 2^x)))` (`main.tex:303`).
- `secondPreimageStrength`: the paper's Eq. (4) second-preimage resistance formula
  `2PR = d - log_2(D / B)` (`main.tex:311`).
- `overallStrength`: minimum of `CR`, `PR`, and `2PR` (`main.tex:298`).

## Main results

- `prob_not_injective_eq_birthdayCollisionProb`, `prob_hash_collision_eq_birthdayCollisionProb`:
  exact collision probability of a uniformly random function `BitString x → BitString k`.
- `birthdayCollisionProb_le_paperCollisionBound`: proves that Eq. (3) is a universal analytic
  upper bound on the exact random-function collision probability whenever `x ≤ k` (`main.tex:303`).
- `one_sub_exp_le_birthdayCollisionProb`: standard birthday lower bound.
- `paperCollisionBound_pos`, `paperCollisionBound_lt_one`, `paperCollisionBound_strictMono_x`,
  `paperCollisionBound_strictAnti_k`, `sha256_collision_threshold`: monotonicity and threshold
  properties (`main.tex:303-305`).
- `exists_collision_of_lt`, `paperCollisionBound_neg_of_gt`: pigeonhole collision certainty for
  `k < x` and formalization-note counterexample showing Eq. (3) becomes negative when
  `2^k + 1 < 2^x`.
- `secondPreimageStrength_self`, `secondPreimageStrength_anti_msgLen`,
  `sha2_256_secondPreimage_range`, `sha2_512_secondPreimage_range`,
  `sha2_384_secondPreimage_const`, `sha2_224_secondPreimage_range`: exact verification of Eq. (4)
  and Table IV (`main.tex:280-296,307-316`).
- `overallStrength_eq_cr_of_le`, `shake_overallStrength_eq_cr`, `shake256_2048_strengths`,
  `shake256_secondPreimage_of_ge`: overall NIST hash strength governed by `CR`
  (`main.tex:298,323,332`).
- `preimageSearchSpace_card`, `xofExtension_otp_invariant`, `line323_block_length_note`: block
  preimage search space, XOF extension invariants, and block-length note (`main.tex:318-324`).
-/

public section

namespace Papers.arxiv_2303_00767

open Cslib Cslib.BitString

/-! ### Section II.D.1: Collision Resistance & Equation (3) (`main.tex:300-305`) -/

/-- Exact birthday-paradox collision probability `1 - ∏_{i=0}^{q-1} (1 - i / N)` for a uniformly
random function from a domain of size `q` to a codomain of size `N`. -/
noncomputable def birthdayCollisionProb (q N : ℕ) : ℝ :=
  1 - ∏ i ∈ Finset.range q, (1 - (i : ℝ) / (N : ℝ))

/-- The paper's Eq. (3) collision probability formula (`main.tex:303`):
`P_col(x, k) = 1 - exp(-(2^x + 1)^2 / (2 * (2^k + 1 - 2^x)))`, where `x` is the input bit-length
(`l_i = 2^x`) and `k` is the digest bit-length (`l_o = 2^k`). -/
noncomputable def paperCollisionBound (x k : ℕ) : ℝ :=
  1 - Real.exp (-((((2 : ℝ) ^ x + 1) ^ 2) / (2 * ((2 : ℝ) ^ k + 1 - (2 : ℝ) ^ x))))

/-- Exact product representation of `(N.descFactorial q : ℝ) / (N : ℝ)^q`. -/
private lemma descFactorial_div_pow_eq_prod {q N : ℕ} (hN : 0 < N) :
    (N.descFactorial q : ℝ) / (N : ℝ) ^ q =
      ∏ i ∈ Finset.range q, (1 - (i : ℝ) / (N : ℝ)) := by
  have hNr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hNne : (N : ℝ) ≠ 0 := ne_of_gt hNr
  by_cases hq : q ≤ N
  · rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
    have hpow : ((N : ℝ) ^ q) = ∏ _i ∈ Finset.range q, (N : ℝ) := by
      simp [Finset.prod_const]
    rw [hpow, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    rw [Nat.cast_sub (by omega : i ≤ N), sub_div, div_self hNne]
  · have hlt : N < q := Nat.lt_of_not_ge hq
    have hz_df : N.descFactorial q = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr hlt
    have hz_prod : ∏ i ∈ Finset.range q, (1 - (i : ℝ) / (N : ℝ)) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_range.mpr hlt) ?_
      rw [div_self hNne, sub_self]
    simp [hz_df, hz_prod]

/-- Under the uniform distribution on all functions `Fin q → Fin N` (`N ≠ 0`), the exact
probability of having a collision (`¬ Function.Injective f`) equals `birthdayCollisionProb q N`.
-/
theorem prob_not_injective_eq_birthdayCollisionProb (q N : ℕ) [NeZero N] :
    ((Cslib.Probability.PMF.uniformOfFintype (Fin q → Fin N)).toOuterMeasure
      {f | ¬ Function.Injective f}).toReal = birthdayCollisionProb q N := by
  classical
  have hN : 0 < N := NeZero.pos N
  have hcompl := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl
    (Cslib.Probability.PMF.uniformOfFintype (Fin q → Fin N)) {f | Function.Injective f}
  have hnot : {f : Fin q → Fin N | ¬ Function.Injective f} =
      {f : Fin q → Fin N | Function.Injective f}ᶜ := rfl
  rw [hnot]
  have hinj :
      ((Cslib.Probability.PMF.uniformOfFintype (Fin q → Fin N)).toOuterMeasure
        {f | Function.Injective f}).toReal =
        (N.descFactorial q : ℝ) / (N : ℝ) ^ q := by
    rw [Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal]
    have hcard_inj :
        (Finset.univ.filter fun f : Fin q → Fin N ↦ f ∈ {f | Function.Injective f}).card =
          N.descFactorial q := by
      rw [← Fintype.card_subtype]
      let e : {f : Fin q → Fin N // f ∈ {f | Function.Injective f}} ≃ (Fin q ↪ Fin N) :=
        { toFun := fun ⟨f, hf⟩ ↦ ⟨f, hf⟩
          invFun := fun g ↦ ⟨g, g.injective⟩
          left_inv := fun ⟨_, _⟩ ↦ rfl
          right_inv := fun ⟨_, _⟩ ↦ rfl }
      rw [Fintype.card_congr e, Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]
    have hcard_fun : Fintype.card (Fin q → Fin N) = N ^ q := by
      simp
    rw [hcard_inj, hcard_fun]
    push_cast
    rfl
  rw [birthdayCollisionProb, ← descFactorial_div_pow_eq_prod hN]
  linarith

/-- On the space of hash functions `BitString x → BitString k` mapping `x`-bit inputs to `k`-bit
digests (`l_i = 2^x`, `l_o = 2^k`, `main.tex:305`), the exact collision probability equals
`birthdayCollisionProb (2 ^ x) (2 ^ k)`. -/
theorem prob_hash_collision_eq_birthdayCollisionProb (x k : ℕ) :
    ((Cslib.Probability.PMF.uniformOfFintype (BitString x → BitString k)).toOuterMeasure
      {f | ∃ m₁ m₂, m₁ ≠ m₂ ∧ f m₁ = f m₂}).toReal = birthdayCollisionProb (2 ^ x) (2 ^ k) := by
  classical
  have hcompl := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl
    (Cslib.Probability.PMF.uniformOfFintype (BitString x → BitString k))
    {f | Function.Injective f}
  have hcol :
      {f : BitString x → BitString k | ∃ m₁ m₂, m₁ ≠ m₂ ∧ f m₁ = f m₂} =
        {f : BitString x → BitString k | Function.Injective f}ᶜ := by
    ext f
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Function.Injective]
    push Not
    exact ⟨fun ⟨a, b, hne, heq⟩ ↦ ⟨a, b, heq, hne⟩, fun ⟨a, b, heq, hne⟩ ↦ ⟨a, b, hne, heq⟩⟩
  rw [hcol]
  have hinj :
      ((Cslib.Probability.PMF.uniformOfFintype (BitString x → BitString k)).toOuterMeasure
        {f | Function.Injective f}).toReal =
        ((2 ^ k).descFactorial (2 ^ x) : ℝ) / ((2 ^ k : ℕ) : ℝ) ^ (2 ^ x) := by
    rw [Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal]
    have hcard_inj :
        (Finset.univ.filter fun f : BitString x → BitString k ↦
          f ∈ {f | Function.Injective f}).card = (2 ^ k).descFactorial (2 ^ x) := by
      rw [← Fintype.card_subtype]
      let e : {f : BitString x → BitString k // f ∈ {f | Function.Injective f}} ≃
          (BitString x ↪ BitString k) :=
        { toFun := fun ⟨f, hf⟩ ↦ ⟨f, hf⟩
          invFun := fun g ↦ ⟨g, g.injective⟩
          left_inv := fun ⟨_, _⟩ ↦ rfl
          right_inv := fun ⟨_, _⟩ ↦ rfl }
      rw [Fintype.card_congr e, Fintype.card_embedding_eq, BitString.card, BitString.card]
    have hcard_fun : Fintype.card (BitString x → BitString k) = (2 ^ k) ^ (2 ^ x) := by
      rw [Fintype.card_fun, BitString.card, BitString.card]
    rw [hcard_inj, hcard_fun]
    push_cast
    rfl
  rw [birthdayCollisionProb, ← descFactorial_div_pow_eq_prod (by positivity : 0 < 2 ^ k)]
  linarith

/-- Sum of `0 + 1 + ⋯ + (q - 1)` in `ℝ` equals `q * (q - 1) / 2`. -/
private lemma sum_range_cast_real (q : ℕ) :
    ∑ i ∈ Finset.range q, (i : ℝ) = (q : ℝ) * ((q : ℝ) - 1) / 2 := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

/-- Analytic upper bound justifying Eq. (3) (`main.tex:303`): whenever `x ≤ k` (so `2^x ≤ 2^k`),
the paper's formula `paperCollisionBound x k` upper-bounds the exact birthday collision probability
`birthdayCollisionProb (2 ^ x) (2 ^ k)`. -/
theorem birthdayCollisionProb_le_paperCollisionBound {x k : ℕ} (hxk : x ≤ k) :
    birthdayCollisionProb (2 ^ x) (2 ^ k) ≤ paperCollisionBound x k := by
  rw [birthdayCollisionProb, paperCollisionBound]
  suffices h :
      Real.exp (-((((2 : ℝ) ^ x + 1) ^ 2) / (2 * ((2 : ℝ) ^ k + 1 - (2 : ℝ) ^ x)))) ≤
        ∏ i ∈ Finset.range (2 ^ x), (1 - (i : ℝ) / ((2 ^ k : ℕ) : ℝ)) by
    linarith
  set q : ℕ := 2 ^ x
  set N : ℕ := 2 ^ k
  have hqN : q ≤ N := Nat.pow_le_pow_right (by decide) hxk
  have hN_pos : 0 < N := by positivity
  have hNr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hgap_pos : (0 : ℝ) < (N : ℝ) + 1 - (q : ℝ) := by
    have : (q : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hqN
    linarith
  have hstep : ∀ i ∈ Finset.range q,
      Real.exp (-((i : ℝ) / ((N : ℝ) + 1 - (q : ℝ)))) ≤ 1 - (i : ℝ) / (N : ℝ) := by
    intro i hi
    rw [Finset.mem_range] at hi
    have hi_le : (i : ℝ) ≤ (q : ℝ) - 1 := by
      have : i + 1 ≤ q := hi
      have : (i : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast this
      linarith
    have hNi_pos : (0 : ℝ) < (N : ℝ) - (i : ℝ) := by
      have : (i : ℝ) < (N : ℝ) := Nat.cast_lt.mpr (lt_of_lt_of_le hi hqN)
      linarith
    have hgap_le : (N : ℝ) + 1 - (q : ℝ) ≤ (N : ℝ) - (i : ℝ) := by linarith
    have hfrac_le : (i : ℝ) / ((N : ℝ) - (i : ℝ)) ≤ (i : ℝ) / ((N : ℝ) + 1 - (q : ℝ)) := by
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg i) hgap_pos hgap_le
    have hexp_ge : (N : ℝ) / ((N : ℝ) - (i : ℝ)) ≤
        Real.exp ((i : ℝ) / ((N : ℝ) + 1 - (q : ℝ))) := by
      have hid : (N : ℝ) / ((N : ℝ) - (i : ℝ)) = 1 + (i : ℝ) / ((N : ℝ) - (i : ℝ)) := by
        field_simp [ne_of_gt hNi_pos]
        ring
      rw [hid]
      have h1 : 1 + (i : ℝ) / ((N : ℝ) - (i : ℝ)) ≤
          (i : ℝ) / ((N : ℝ) + 1 - (q : ℝ)) + 1 := by linarith
      exact le_trans h1 (Real.add_one_le_exp _)
    have hinv : (Real.exp ((i : ℝ) / ((N : ℝ) + 1 - (q : ℝ))))⁻¹ ≤
        ((N : ℝ) / ((N : ℝ) - (i : ℝ)))⁻¹ :=
      inv_anti₀ (div_pos hNr hNi_pos) hexp_ge
    rw [Real.exp_neg]
    have hsimp : ((N : ℝ) / ((N : ℝ) - (i : ℝ)))⁻¹ = 1 - (i : ℝ) / (N : ℝ) := by
      field_simp [ne_of_gt hNr, ne_of_gt hNi_pos]
    rwa [hsimp] at hinv
  have hprod :
      Real.exp (∑ i ∈ Finset.range q, -((i : ℝ) / ((N : ℝ) + 1 - (q : ℝ)))) ≤
        ∏ i ∈ Finset.range q, (1 - (i : ℝ) / (N : ℝ)) := by
    rw [Real.exp_sum]
    exact Finset.prod_le_prod₀ (fun i _ ↦ le_of_lt (Real.exp_pos _)) hstep
  have hsum :
      ∑ i ∈ Finset.range q, -((i : ℝ) / ((N : ℝ) + 1 - (q : ℝ))) =
        -((q : ℝ) * ((q : ℝ) - 1) / (2 * ((N : ℝ) + 1 - (q : ℝ)))) := by
    rw [Finset.sum_neg_distrib, ← Finset.sum_div, sum_range_cast_real, div_div, mul_comm 2]
  have hcast_q : (q : ℝ) = (2 : ℝ) ^ x := by simp [q]
  have hcast_N : (N : ℝ) = (2 : ℝ) ^ k := by simp [N]
  have hexp_le :
      Real.exp (-((((2 : ℝ) ^ x + 1) ^ 2) / (2 * ((2 : ℝ) ^ k + 1 - (2 : ℝ) ^ x)))) ≤
        Real.exp (-((q : ℝ) * ((q : ℝ) - 1) / (2 * ((N : ℝ) + 1 - (q : ℝ))))) := by
    apply Real.exp_le_exp.mpr
    rw [← hcast_q, ← hcast_N]
    have hden_pos : (0 : ℝ) < 2 * ((N : ℝ) + 1 - (q : ℝ)) := by linarith
    refine neg_le_neg (div_le_div_of_nonneg_right ?_ (le_of_lt hden_pos))
    have hq_nn : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
    nlinarith [hq_nn]
  exact le_trans hexp_le (hsum ▸ hprod)

/-- Standard birthday lower bound: for `q ≤ N` with `0 < N`,
`1 - exp(-q(q - 1) / (2N)) ≤ birthdayCollisionProb q N`. -/
theorem one_sub_exp_le_birthdayCollisionProb {q N : ℕ} (hqN : q ≤ N) (hN : 0 < N) :
    1 - Real.exp (-((q : ℝ) * ((q : ℝ) - 1) / (2 * (N : ℝ)))) ≤ birthdayCollisionProb q N := by
  rw [birthdayCollisionProb]
  suffices h : ∏ i ∈ Finset.range q, (1 - (i : ℝ) / (N : ℝ)) ≤
      Real.exp (-((q : ℝ) * ((q : ℝ) - 1) / (2 * (N : ℝ)))) by
    linarith
  have hNr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hprod :
      ∏ i ∈ Finset.range q, (1 - (i : ℝ) / (N : ℝ)) ≤
        ∏ i ∈ Finset.range q, Real.exp (-((i : ℝ) / (N : ℝ))) := by
    refine Finset.prod_le_prod₀ ?_ ?_
    · intro i hi
      rw [Finset.mem_range] at hi
      have hle : (i : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (le_of_lt (lt_of_lt_of_le hi hqN))
      have : (i : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hNr).mpr hle
      linarith
    · intro i _
      have h1 : 1 - (i : ℝ) / (N : ℝ) = -((i : ℝ) / (N : ℝ)) + 1 := by ring
      rw [h1]
      exact Real.add_one_le_exp _
  rw [← Real.exp_sum] at hprod
  have hsum :
      ∑ i ∈ Finset.range q, -((i : ℝ) / (N : ℝ)) =
        -((q : ℝ) * ((q : ℝ) - 1) / (2 * (N : ℝ))) := by
    rw [Finset.sum_neg_distrib, ← Finset.sum_div, sum_range_cast_real, div_div, mul_comm 2]
  rwa [hsum] at hprod

/-- For `x ≤ k`, `paperCollisionBound x k` lies strictly in `(0, 1)`. -/
theorem paperCollisionBound_pos {x k : ℕ} (hxk : x ≤ k) :
    0 < paperCollisionBound x k := by
  rw [paperCollisionBound]
  have hpow : (2 : ℝ) ^ x ≤ (2 : ℝ) ^ k :=
    pow_le_pow_right₀ (by norm_num) hxk
  have hden : (0 : ℝ) < 2 * ((2 : ℝ) ^ k + 1 - (2 : ℝ) ^ x) := by linarith
  have hnum : (0 : ℝ) < ((2 : ℝ) ^ x + 1) ^ 2 := by positivity
  have harg : -((((2 : ℝ) ^ x + 1) ^ 2) / (2 * ((2 : ℝ) ^ k + 1 - (2 : ℝ) ^ x))) < 0 := by
    linarith [div_pos hnum hden]
  linarith [Real.exp_lt_one_iff.mpr harg]

theorem paperCollisionBound_lt_one (x k : ℕ) : paperCollisionBound x k < 1 := by
  rw [paperCollisionBound]
  linarith [Real.exp_pos (-((((2 : ℝ) ^ x + 1) ^ 2) / (2 * ((2 : ℝ) ^ k + 1 - (2 : ℝ) ^ x))))]

/-- `paperCollisionBound x k` is strictly increasing in input length `x` (for `x₁ < x₂ ≤ k`). -/
theorem paperCollisionBound_strictMono_x {x₁ x₂ k : ℕ} (hlt : x₁ < x₂) (h2k : x₂ ≤ k) :
    paperCollisionBound x₁ k < paperCollisionBound x₂ k := by
  rw [paperCollisionBound, paperCollisionBound]
  have h12 : (2 : ℝ) ^ x₁ < (2 : ℝ) ^ x₂ := pow_lt_pow_right₀ (by norm_num) hlt
  have h2k' : (2 : ℝ) ^ x₂ ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) h2k
  have hden₂ : (0 : ℝ) < 2 * ((2 : ℝ) ^ k + 1 - (2 : ℝ) ^ x₂) := by linarith
  have hden₁ : (0 : ℝ) < 2 * ((2 : ℝ) ^ k + 1 - (2 : ℝ) ^ x₁) := by linarith
  have hnum : ((2 : ℝ) ^ x₁ + 1) ^ 2 < ((2 : ℝ) ^ x₂ + 1) ^ 2 := by
    have hpos₁ : (0 : ℝ) < (2 : ℝ) ^ x₁ + 1 := by positivity
    nlinarith
  have hfrac :
      (((2 : ℝ) ^ x₁ + 1) ^ 2) / (2 * ((2 : ℝ) ^ k + 1 - (2 : ℝ) ^ x₁)) <
        (((2 : ℝ) ^ x₂ + 1) ^ 2) / (2 * ((2 : ℝ) ^ k + 1 - (2 : ℝ) ^ x₂)) := by
    rw [div_lt_div_iff₀ hden₁ hden₂]
    nlinarith
  have hexp : Real.exp (-((((2 : ℝ) ^ x₂ + 1) ^ 2) / (2 * ((2 : ℝ) ^ k + 1 - (2 : ℝ) ^ x₂)))) <
      Real.exp (-((((2 : ℝ) ^ x₁ + 1) ^ 2) / (2 * ((2 : ℝ) ^ k + 1 - (2 : ℝ) ^ x₁)))) :=
    Real.exp_lt_exp.mpr (by linarith)
  linarith

/-- `paperCollisionBound x k` is strictly decreasing in digest length `k` (for `x ≤ k₁ < k₂`). -/
theorem paperCollisionBound_strictAnti_k {x k₁ k₂ : ℕ} (hx1 : x ≤ k₁) (hlt : k₁ < k₂) :
    paperCollisionBound x k₂ < paperCollisionBound x k₁ := by
  rw [paperCollisionBound, paperCollisionBound]
  have hx1' : (2 : ℝ) ^ x ≤ (2 : ℝ) ^ k₁ := pow_le_pow_right₀ (by norm_num) hx1
  have h12 : (2 : ℝ) ^ k₁ < (2 : ℝ) ^ k₂ := pow_lt_pow_right₀ (by norm_num) hlt
  have hden₁ : (0 : ℝ) < 2 * ((2 : ℝ) ^ k₁ + 1 - (2 : ℝ) ^ x) := by linarith
  have hnum_pos : (0 : ℝ) < ((2 : ℝ) ^ x + 1) ^ 2 := by positivity
  have hfrac :
      (((2 : ℝ) ^ x + 1) ^ 2) / (2 * ((2 : ℝ) ^ k₂ + 1 - (2 : ℝ) ^ x)) <
        (((2 : ℝ) ^ x + 1) ^ 2) / (2 * ((2 : ℝ) ^ k₁ + 1 - (2 : ℝ) ^ x)) :=
    div_lt_div_of_pos_left hnum_pos hden₁ (by linarith)
  have hexp : Real.exp (-((((2 : ℝ) ^ x + 1) ^ 2) / (2 * ((2 : ℝ) ^ k₁ + 1 - (2 : ℝ) ^ x)))) <
      Real.exp (-((((2 : ℝ) ^ x + 1) ^ 2) / (2 * ((2 : ℝ) ^ k₂ + 1 - (2 : ℝ) ^ x)))) :=
    Real.exp_lt_exp.mpr (by linarith [hfrac])
  linarith

/-- At the SHA2-256 birthday work threshold `x = 128, k = 256` (`main.tex:305`: `2^128` work),
Eq. (3) strictly exceeds `1 - exp(-1 / 2)`. -/
theorem sha256_collision_threshold :
    1 - Real.exp (-(1 / 2 : ℝ)) < paperCollisionBound 128 256 := by
  rw [paperCollisionBound]
  have hden : (0 : ℝ) < 2 * ((2 : ℝ) ^ (256 : ℕ) + 1 - (2 : ℝ) ^ (128 : ℕ)) := by
    have hlt : (2 : ℝ) ^ (128 : ℕ) < (2 : ℝ) ^ (256 : ℕ) :=
      pow_lt_pow_right₀ (by norm_num) (by decide)
    linarith [hlt]
  have hfrac : (1 / 2 : ℝ) <
      (((2 : ℝ) ^ (128 : ℕ) + 1) ^ 2) / (2 * ((2 : ℝ) ^ (256 : ℕ) + 1 - (2 : ℝ) ^ (128 : ℕ))) := by
    rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 2) hden]
    have hsq : ((2 : ℝ) ^ (128 : ℕ)) ^ 2 = (2 : ℝ) ^ (256 : ℕ) := by
      rw [← pow_mul]
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (128 : ℕ) := by positivity
    nlinarith [hsq, hpos]
  have hexp :
      Real.exp (-((((2 : ℝ) ^ (128 : ℕ) + 1) ^ 2) /
        (2 * ((2 : ℝ) ^ (256 : ℕ) + 1 - (2 : ℝ) ^ (128 : ℕ))))) <
        Real.exp (-(1 / 2 : ℝ)) :=
    Real.exp_lt_exp.mpr (by linarith [hfrac])
  linarith [hexp]

/-- Pigeonhole certainty: when the input bit-length `x` strictly exceeds the digest length `k`,
every function `BitString x → BitString k` has a collision (true collision probability is `1`). -/
theorem exists_collision_of_lt {x k : ℕ} (hkx : k < x) (f : BitString x → BitString k) :
    ∃ m₁ m₂ : BitString x, m₁ ≠ m₂ ∧ f m₁ = f m₂ := by
  have hlt : Fintype.card (BitString k) < Fintype.card (BitString x) := by
    rw [BitString.card, BitString.card]
    exact Nat.pow_lt_pow_right (by decide) hkx
  have hnot : ¬ Function.Injective f := fun hinj ↦
    not_le.mpr hlt (Fintype.card_le_of_injective f hinj)
  rw [Function.Injective] at hnot
  push Not at hnot
  rcases hnot with ⟨m₁, m₂, heq, hne⟩
  exact ⟨m₁, m₂, hne, heq⟩

/-- Formalization Note (`main.tex:303`): outside the regime `x ≤ k`, whenever `2^k + 1 < 2^x`
(e.g. `x = 2, k = 1`), the denominator `2(2^k + 1 - 2^x)` in Eq. (3) is negative, making
`paperCollisionBound x k < 0` even though true collision probability is `1`. -/
theorem paperCollisionBound_neg_of_gt {x k : ℕ} (hgt : 2 ^ k + 1 < 2 ^ x) :
    paperCollisionBound x k < 0 := by
  rw [paperCollisionBound]
  have hgt_r : (2 : ℝ) ^ k + 1 < (2 : ℝ) ^ x := by
    exact_mod_cast hgt
  have hden_neg : 2 * ((2 : ℝ) ^ k + 1 - (2 : ℝ) ^ x) < 0 := by linarith
  have hnum_pos : (0 : ℝ) < ((2 : ℝ) ^ x + 1) ^ 2 := by positivity
  have hfrac_neg :
      (((2 : ℝ) ^ x + 1) ^ 2) / (2 * ((2 : ℝ) ^ k + 1 - (2 : ℝ) ^ x)) < 0 :=
    div_neg_of_pos_of_neg hnum_pos hden_neg
  have harg_pos : 0 < -((((2 : ℝ) ^ x + 1) ^ 2) / (2 * ((2 : ℝ) ^ k + 1 - (2 : ℝ) ^ x))) := by
    linarith
  linarith [Real.one_lt_exp_iff.mpr harg_pos]

/-- Concrete witness for the Eq. (3) domain note: `paperCollisionBound 2 1 < 0` while every map
`BitString 2 → BitString 1` collides. -/
theorem paperCollisionBound_2_1_neg :
    paperCollisionBound 2 1 < 0 ∧
      ∀ f : BitString 2 → BitString 1, ∃ m₁ m₂, m₁ ≠ m₂ ∧ f m₁ = f m₂ :=
  ⟨paperCollisionBound_neg_of_gt (by decide), fun f ↦ exists_collision_of_lt (by decide) f⟩

/-! ### Section II.D.2: Second Preimage Resistance & Equation (4) (`main.tex:307-316`) -/

/-- The paper's Eq. (4) second-preimage resistance formula (`main.tex:311`):
`2PR(d, D, B) = d - log_2(D / B)`, where `d` is the hash output (or internal state) bit-length,
`D` is the message length in bits, and `B` is the compression block length in bits. -/
noncomputable def secondPreimageStrength (d D B : ℝ) : ℝ :=
  d - Real.logb 2 (D / B)

/-- For a single-block message (`D = B > 0`), `2PR(d, B, B) = d`. -/
theorem secondPreimageStrength_self (d : ℝ) {B : ℝ} (hB : 0 < B) :
    secondPreimageStrength d B B = d := by
  rw [secondPreimageStrength, div_self (ne_of_gt hB), Real.logb_one, sub_zero]

/-- `secondPreimageStrength` is antitone in message length `D` (for `0 < B`, `0 < D₁ ≤ D₂`). -/
theorem secondPreimageStrength_anti_msgLen (d : ℝ) {D₁ D₂ B : ℝ}
    (hB : 0 < B) (hD₁ : 0 < D₁) (hle : D₁ ≤ D₂) :
    secondPreimageStrength d D₂ B ≤ secondPreimageStrength d D₁ B := by
  rw [secondPreimageStrength, secondPreimageStrength]
  have hlog : Real.logb 2 (D₁ / B) ≤ Real.logb 2 (D₂ / B) :=
    Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (div_pos hD₁ hB)
      (div_le_div_of_nonneg_right hle (le_of_lt hB))
  linarith

/-- Helper evaluation: `Real.logb 2 (2^a / 2^b) = a - b` for natural exponents. -/
private lemma logb_two_pow_div_pow (a b : ℕ) :
    Real.logb 2 ((2 : ℝ) ^ a / (2 : ℝ) ^ b) = (a : ℝ) - (b : ℝ) := by
  rw [Real.logb_div (by positivity) (by positivity), Real.logb_pow, Real.logb_pow,
    Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
  ring

/-- Table IV (`main.tex:286,311`): for SHA2-256 (`d = 256`, `B = 512 = 2^9`), the maximum message
length `D = 2^64` bits yields `2PR = 201`, and for all `512 ≤ D ≤ 2^64`, `2PR ∈ [201, 256]`. -/
theorem sha2_256_secondPreimage_range {D : ℝ} (hlo : 512 ≤ D) (hhi : D ≤ (2 : ℝ) ^ (64 : ℕ)) :
    secondPreimageStrength 256 ((2 : ℝ) ^ (64 : ℕ)) 512 = 201 ∧
      201 ≤ secondPreimageStrength 256 D 512 ∧
      secondPreimageStrength 256 D 512 ≤ 256 := by
  have h512 : (512 : ℝ) = (2 : ℝ) ^ (9 : ℕ) := by norm_num
  have hmin : secondPreimageStrength 256 ((2 : ℝ) ^ (64 : ℕ)) 512 = 201 := by
    rw [secondPreimageStrength, h512, logb_two_pow_div_pow]
    norm_num
  have hlo' : 201 ≤ secondPreimageStrength 256 D 512 := by
    rw [← hmin]
    exact secondPreimageStrength_anti_msgLen 256 (by norm_num) (by linarith) hhi
  have hhi' : secondPreimageStrength 256 D 512 ≤ 256 := by
    calc
      secondPreimageStrength 256 D 512 ≤ secondPreimageStrength 256 512 512 :=
        secondPreimageStrength_anti_msgLen 256 (by norm_num : (0 : ℝ) < 512)
          (by norm_num : (0 : ℝ) < 512) hlo
      _ = 256 := secondPreimageStrength_self 256 (by norm_num : (0 : ℝ) < 512)
  exact ⟨hmin, hlo', hhi'⟩

/-- Table IV (`main.tex:288,311`): for SHA2-512 (`d = 512`, `B = 1024 = 2^10`), the maximum
message length `D = 2^128` bits yields `2PR = 394`, and for all `1024 ≤ D ≤ 2^128`,
`2PR ∈ [394, 512]`. -/
theorem sha2_512_secondPreimage_range {D : ℝ} (hlo : 1024 ≤ D) (hhi : D ≤ (2 : ℝ) ^ (128 : ℕ)) :
    secondPreimageStrength 512 ((2 : ℝ) ^ (128 : ℕ)) 1024 = 394 ∧
      394 ≤ secondPreimageStrength 512 D 1024 ∧
      secondPreimageStrength 512 D 1024 ≤ 512 := by
  have h1024 : (1024 : ℝ) = (2 : ℝ) ^ (10 : ℕ) := by norm_num
  have hmin : secondPreimageStrength 512 ((2 : ℝ) ^ (128 : ℕ)) 1024 = 394 := by
    rw [secondPreimageStrength, h1024, logb_two_pow_div_pow]
    norm_num
  have hlo' : 394 ≤ secondPreimageStrength 512 D 1024 := by
    rw [← hmin]
    exact secondPreimageStrength_anti_msgLen 512 (by norm_num) (by linarith) hhi
  have hhi' : secondPreimageStrength 512 D 1024 ≤ 512 := by
    calc
      secondPreimageStrength 512 D 1024 ≤ secondPreimageStrength 512 1024 1024 :=
        secondPreimageStrength_anti_msgLen 512 (by norm_num : (0 : ℝ) < 1024)
          (by norm_num : (0 : ℝ) < 1024) hlo
      _ = 512 := secondPreimageStrength_self 512 (by norm_num : (0 : ℝ) < 1024)
  exact ⟨hmin, hlo', hhi'⟩

/-- Table IV & `main.tex:315`: for SHA2-384 (truncated from the 512-bit SHA2-512 state with
`B = 1024`), `min 384 (2PR(512, D, 1024)) = 384` for all `1024 ≤ D ≤ 2^128`, confirming that
SHA2-384's second-preimage resistance is constant at `384` bits independent of message length. -/
theorem sha2_384_secondPreimage_const {D : ℝ} (hlo : 1024 ≤ D) (hhi : D ≤ (2 : ℝ) ^ (128 : ℕ)) :
    min (384 : ℝ) (secondPreimageStrength 512 D 1024) = 384 := by
  have hge := (sha2_512_secondPreimage_range hlo hhi).2.1
  exact min_eq_left (by linarith)

/-- Table IV (`main.tex:285`): for SHA2-224 (truncated from the 256-bit SHA2-256 state with
`B = 512`), `min 224 (2PR(256, D, 512)) ∈ [201, 224]` for all `512 ≤ D ≤ 2^64`. -/
theorem sha2_224_secondPreimage_range {D : ℝ} (hlo : 512 ≤ D) (hhi : D ≤ (2 : ℝ) ^ (64 : ℕ)) :
    201 ≤ min (224 : ℝ) (secondPreimageStrength 256 D 512) ∧
      min (224 : ℝ) (secondPreimageStrength 256 D 512) ≤ 224 := by
  have hge := (sha2_256_secondPreimage_range hlo hhi).2.1
  exact ⟨le_min (by norm_num) hge, min_le_left _ _⟩

/-! ### Overall Hash Security Strength & Table IV (`main.tex:280-299,323,332`) -/

/-- Overall cryptographic security strength of a hash function requiring collision (`cr`),
preimage (`pr`), and second-preimage (`pr2`) resistance (`main.tex:298`). -/
def overallStrength (cr pr pr2 : ℝ) : ℝ :=
  min cr (min pr pr2)

/-- Whenever `cr ≤ pr` and `cr ≤ pr2` (which holds across all SHA-2, SHA-3, and SHAKE entries in
Table IV), the overall security strength is determined by collision resistance `cr`
(`main.tex:298`). -/
theorem overallStrength_eq_cr_of_le {cr pr pr2 : ℝ} (h1 : cr ≤ pr) (h2 : cr ≤ pr2) :
    overallStrength cr pr pr2 = cr :=
  min_eq_left (le_min h1 h2)

/-- For SHAKE-`c` (`c ∈ {128, 256}`, Table IV, `main.tex:293-294`) with output bit-length `δ ≥ 0`,
`CR = min(δ/2, c)`, `PR ≥ min(δ, c)`, and `2PR = min(δ, c)`, the overall strength is always
`CR = min(δ/2, c)`. -/
theorem shake_overallStrength_eq_cr {c δ pr : ℝ} (hδ : 0 ≤ δ) (hpr : min δ c ≤ pr) :
    overallStrength (min (δ / 2) c) pr (min δ c) = min (δ / 2) c := by
  have hhalf : min (δ / 2) c ≤ min δ c := min_le_min_right c (by linarith)
  exact overallStrength_eq_cr_of_le (le_trans hhalf hpr) hhalf

/-- Verification of the SHAKE-256 `(δ = 2048)` example (`main.tex:323`):
`CR = 256`, `2PR = 256`, and `overallStrength = 256` (for any `PR ≥ 256`). -/
theorem shake256_2048_strengths {pr : ℝ} (hpr : 256 ≤ pr) :
    min ((2048 : ℝ) / 2) 256 = 256 ∧
      min (2048 : ℝ) 256 = 256 ∧
      overallStrength (min ((2048 : ℝ) / 2) 256) pr (min (2048 : ℝ) 256) = 256 := by
  have h1 : min ((2048 : ℝ) / 2) 256 = 256 := by norm_num
  have h2 : min (2048 : ℝ) 256 = 256 := by norm_num
  refine ⟨h1, h2, ?_⟩
  rw [h1, h2]
  exact overallStrength_eq_cr_of_le hpr (le_refl 256)

/-- Verification of the Conclusions bound (`main.tex:332`): for SHAKE-256 with `δ ≥ 256`, the
second-preimage resistance is `256` bits (minimum work `2^256`). -/
theorem shake256_secondPreimage_of_ge {δ : ℝ} (hδ : 256 ≤ δ) :
    min δ (256 : ℝ) = 256 :=
  min_eq_right hδ

/-! ### Section II.D.3: Preimage Resistance & XOF Block Extension (`main.tex:318-324`) -/

/-- Brute-force preimage search space size for a `b`-bit block is `2^b` (`main.tex:319,323`:
`b = 4 → 2^4 = 16`, `b = 64 → 2^64`). -/
theorem preimageSearchSpace_card (b : ℕ) : Fintype.card (BitString b) = 2 ^ b :=
  BitString.card

/-- XOF block-extension invariant (`main.tex:321`): extending `k_1, k_2` to length `δ = n * b'`
and hashing the message to length `d = 2 * δ` preserves the OTP length equality `2 * δ = d`, while
enlarging block width from `b` to `b'` (`b ≤ b'`) monotonically increases brute-force preimage
search space `2^b ≤ 2^b'`. -/
theorem xofExtension_otp_invariant {n b b' : ℕ} (hle : b ≤ b') :
    2 * (n * b') = n * b' + n * b' ∧
      Fintype.card (BitString b) ≤ Fintype.card (BitString b') := by
  refine ⟨by ring, ?_⟩
  rw [BitString.card, BitString.card]
  exact Nat.pow_le_pow_right (by decide) hle

/-- Formalization Note witness (`main.tex:143,174,323`): extending each key `k_1, k_2` via
SHAKE-256 to `δ = 1024` bits and dividing each key into `n = 32` blocks yields `1024 / 32 = 32`
bits per block (not `64`), whereas `64`-bit blocks arise from `32` blocks across the combined
`2048`-bit string `k_1 || k_2` (i.e., `n = 16` blocks per key). -/
theorem line323_block_length_note :
    1024 / 32 = 32 ∧ 1024 / 32 ≠ 64 ∧ 2048 / 32 = 64 ∧ 1024 / 16 = 64 := by
  decide

end Papers.arxiv_2303_00767

end
