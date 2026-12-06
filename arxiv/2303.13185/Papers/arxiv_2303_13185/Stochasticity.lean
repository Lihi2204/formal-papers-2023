module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Alexey Semenov, Alexander Shen, Nikolay
Vereshchagin, "Kolmogorov's Last Discovery? (Kolmogorov and algorithmic statistics)",
arXiv:2303.13185 (v1), https://arxiv.org/abs/2303.13185. Original paper copyright (c) 2023 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2303_13185.StructureFunction

import PaperLib.Computability.KolmogorovComplexity.Symmetry

/-!
# Stochasticity, Randomness Deficiency, and Selection-Rule Stability

This module formalizes Section 3 (*Стохастичность*, compiled lines 386–576) of Alexey Semenov,
Alexander Shen, and Nikolay Vereshchagin, *Kolmogorov's Last Discovery? (Kolmogorov and
algorithmic statistics)* (`arXiv:2303.13185v1`), under standard Lean axioms:

- **$\Delta$-randomness in finite sets and majority counting bounds**: Kolmogorov's predicate
  `Papers.«arxiv-2303.13185».IsDeltaRandom` ($x \in M$ and $d(x \mid M) \le \Delta$), singleton
  and monotonicity laws, the general exponential tail bound
  $|\{x \in M \mid \neg\,\mathrm{IsDeltaRandom}(\Delta, x, M)\}| < 2\,|M|\,2^{-\Delta}$
  (`Papers.«arxiv-2303.13185».card_not_isDeltaRandom_lt`), the factor-free power-of-two
  specialization (`Papers.«arxiv-2303.13185».card_not_isDeltaRandom_lt_of_card_eq_two_pow`), and
  existence of $1$-random elements in every nonempty finite set
  (`Papers.«arxiv-2303.13185».exists_isDeltaRandom_one`).
- **Unconditional and conditional $(\alpha, \beta)$-stochasticity**: Kolmogorov's 1981 unconditional
  notion `Papers.«arxiv-2303.13185».IsUncondStochastic` ($\exists A \ni x,\; C(A) \le \alpha \wedge
  \log_2 |A| - \beta \le C(x)$) and Kolmogorov–Uspensky conditional $(\alpha, \beta)$-stochasticity
  `Papers.«arxiv-2303.13185».IsStochastic` ($\exists A \ni x,\; C(A) \le \alpha \wedge
  d(x \mid A) \le \beta$), together with two-way complexity transfers and calibrations on simple
  and incompressible strings.
- **Shen's existence of non-stochastic objects**: constructive stage-enumeration proof
  (`Papers.«arxiv-2303.13185».exists_nonStochastic_word`) producing $n$-bit strings that are
  neither unconditionally nor conditionally $(\alpha, \beta)$-stochastic whenever
  $2\alpha + \beta + O(\log_2(n + 2)) \le n$.
- **Selection-rule frequency stability on maximal-complexity binary words**: boolean mask selection
  `Papers.«arxiv-2303.13185».selectSubword`, complementary rejection
  `Papers.«arxiv-2303.13185».rejectSubword`, and primitive recursive reconstruction
  `Papers.«arxiv-2303.13185».interleaveSubwords`, establishing both the Shannon binary-entropy
  deficit bound (`Papers.«arxiv-2303.13185».binEntropy_deficit_selectSubword_le`) and the
  quadratic Pinsker frequency-stability bound (`Papers.«arxiv-2303.13185».sq_freq_selectSubword_le`)
  from Kolmogorov's October 14, 1982 seminar notes.
- **Kolmogorov–Levin deficiency decomposition and two-element separation**: the model-complexity
  independent upper bound $d(x \mid S) \le \delta(x \mid S) + O(\log_2(n + 2))$
  (`Papers.«arxiv-2303.13185».randDeficiency_le_optDeficiency_add_log`), the two-sided
  decomposition $|\delta(x \mid S) - (d(x \mid S) + C(S \mid x))| \le O(\log_2(n + 2))$
  (`Papers.«arxiv-2303.13185».abs_optDeficiency_sub_randDeficiency_add_cond`), and the
  Gács–Tromp–Vitányi two-element model $S = \{x, y\}$ separating $|d(x \mid S)| \le O(1)$ from
  $\delta(x \mid S) \ge n - O(1)$
  (`Papers.«arxiv-2303.13185».exists_pair_model_deficiency_separation`).

## Main declarations

- `Papers.«arxiv-2303.13185».IsDeltaRandom`,
  `Papers.«arxiv-2303.13185».card_not_isDeltaRandom_lt`,
  `Papers.«arxiv-2303.13185».card_not_isDeltaRandom_add_one_lt`,
  `Papers.«arxiv-2303.13185».card_not_isDeltaRandom_lt_of_card_eq_two_pow`,
  `Papers.«arxiv-2303.13185».exists_isDeltaRandom_one`.
- `Papers.«arxiv-2303.13185».IsUncondStochastic`, `Papers.«arxiv-2303.13185».IsStochastic`,
  `Papers.«arxiv-2303.13185».exists_isUncondStochastic_of_isStochastic`,
  `Papers.«arxiv-2303.13185».exists_isStochastic_of_isUncondStochastic`,
  `Papers.«arxiv-2303.13185».isStochastic_zero_of_plainComplexitySet_singleton_le`,
  `Papers.«arxiv-2303.13185».exists_isStochastic_of_mem_stringsOfLength`.
- `Papers.«arxiv-2303.13185».exists_nonStochastic_word`.
- `Papers.«arxiv-2303.13185».selectSubword`, `Papers.«arxiv-2303.13185».rejectSubword`,
  `Papers.«arxiv-2303.13185».interleaveSubwords`,
  `Papers.«arxiv-2303.13185».interleaveSubwords_selectSubword_rejectSubword`,
  `Papers.«arxiv-2303.13185».primrec_interleaveSubwords`,
  `Papers.«arxiv-2303.13185».binEntropy_deficit_selectSubword_le`,
  `Papers.«arxiv-2303.13185».sq_freq_selectSubword_le`.
- `Papers.«arxiv-2303.13185».randDeficiency_le_optDeficiency_add_log`,
  `Papers.«arxiv-2303.13185».abs_optDeficiency_sub_randDeficiency_add_cond`,
  `Papers.«arxiv-2303.13185».exists_pair_model_deficiency_separation`.

## Source correspondence

Corresponds to `arXiv:2303.13185v1`, Section 3 (*Стохастичность*, compiled lines 386–576):
- $\Delta$-randomness and majority randomness in finite sets:
  `Papers.«arxiv-2303.13185».IsDeltaRandom`, `Papers.«arxiv-2303.13185».card_not_isDeltaRandom_lt`,
  `Papers.«arxiv-2303.13185».card_not_isDeltaRandom_add_one_lt`,
  `Papers.«arxiv-2303.13185».card_not_isDeltaRandom_lt_of_card_eq_two_pow`,
  `Papers.«arxiv-2303.13185».exists_isDeltaRandom_one`.
- Unconditional and conditional $(\alpha, \beta)$-stochasticity and non-stochastic strings:
  `Papers.«arxiv-2303.13185».IsUncondStochastic`, `Papers.«arxiv-2303.13185».IsStochastic`,
  `Papers.«arxiv-2303.13185».exists_isUncondStochastic_of_isStochastic`,
  `Papers.«arxiv-2303.13185».exists_isStochastic_of_isUncondStochastic`,
  `Papers.«arxiv-2303.13185».isStochastic_zero_of_plainComplexitySet_singleton_le`,
  `Papers.«arxiv-2303.13185».exists_isStochastic_of_mem_stringsOfLength`,
  `Papers.«arxiv-2303.13185».exists_nonStochastic_word`.
- Selection-rule stability for maximal-complexity binary words (October 14, 1982 seminar note):
  `Papers.«arxiv-2303.13185».selectSubword`, `Papers.«arxiv-2303.13185».rejectSubword`,
  `Papers.«arxiv-2303.13185».interleaveSubwords`,
  `Papers.«arxiv-2303.13185».binEntropy_deficit_selectSubword_le`,
  `Papers.«arxiv-2303.13185».sq_freq_selectSubword_le`.
- Optimality vs. randomness deficiency and Gács–Tromp–Vitányi separation:
  `Papers.«arxiv-2303.13185».randDeficiency_le_optDeficiency_add_log`,
  `Papers.«arxiv-2303.13185».abs_optDeficiency_sub_randDeficiency_add_cond`,
  `Papers.«arxiv-2303.13185».exists_pair_model_deficiency_separation`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2303_13185

open Computability Encodable

section Helpers
private lemma plainComplexityCond_pos (x y : List Bool) : 0 < plainComplexityCond x y := by
  obtain ⟨p, hlen, hp⟩ := exists_prog_plainComplexityCond x y
  exact Nat.pos_of_ne_zero fun h0 ↦
    ne_nil_of_mem_univPlainMachine hp (List.eq_nil_of_length_eq_zero (hlen.trans h0))

private lemma nat_log2_le_logb {k : ℕ} (hk : 1 ≤ k) : (Nat.log2 k : ℝ) ≤ Real.logb 2 k := by
  have hcast : ((2 : ℝ) ^ Nat.log 2 k) ≤ (k : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  have hlog := Real.logb_le_logb_of_le one_lt_two (by positivity) hcast
  rwa [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one, ← Nat.log2_eq_log_two] at hlog

private lemma log2_le_of_le_add {a b c : ℕ} (h : a ≤ b + c) :
    Nat.log2 a ≤ Nat.log2 (b + 2) + c := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  · have h₁ : b + 3 ≤ 2 ^ (Nat.log2 (b + 2) + 1) := Nat.lt_log2_self
    have h₂ : c + 1 ≤ 2 ^ c := Nat.lt_two_pow_self
    have h₃ : a < (b + 3) * (c + 1) := by nlinarith
    have h₄ : (b + 3) * (c + 1) ≤ 2 ^ (Nat.log2 (b + 2) + c + 1) := by
      rw [Nat.add_right_comm _ c 1, Nat.pow_add]; exact Nat.mul_le_mul h₁ h₂
    exact Nat.le_of_lt_succ ((Nat.log2_lt ha).mpr (h₃.trans_le h₄))

private lemma length_bits_le_log2_add_two_succ {k n : ℕ} (hkn : k ≤ n) :
    k.bits.length ≤ Nat.log2 (n + 2) + 1 := by
  have h1 := length_bits_le_log2_add_one k
  have h2 : Nat.log2 k ≤ Nat.log2 (n + 2) := by
    simp only [Nat.log2_eq_log_two]; exact Nat.log_mono_right (by omega)
  omega

private lemma primrec_two_pow : Primrec (fun s : ℕ ↦ 2 ^ s) := by
  refine (Primrec.nat_iterate Primrec.id (Primrec.const 1)
    (Primrec.nat_double.comp Primrec.snd).to₂).of_eq fun s ↦ ?_
  dsimp only [id_eq]
  induction s with
  | zero => rfl
  | succ s ih => rw [Function.iterate_succ_apply', ih, Nat.pow_succ]; ring
end Helpers

/-! ### 1. $\Delta$-Randomness in Finite Sets and Majority Counting Bounds -/

section DeltaRandomness
/-- Kolmogorov's $\Delta$-randomness in a finite set of binary words: `x` is $\Delta$-random in `M`
if `x ∈ M` and its randomness deficiency $d(x \mid M) = \log_2 |M| - C(x \mid M)$ satisfies
`randDeficiency x M ≤ Δ`. -/
def IsDeltaRandom (Δ : ℝ) (x : List Bool) (M : Finset (List Bool)) : Prop :=
  x ∈ M ∧ randDeficiency x M ≤ Δ
lemma isDeltaRandom_def (Δ : ℝ) (x : List Bool) (M : Finset (List Bool)) :
    IsDeltaRandom Δ x M = (x ∈ M ∧ randDeficiency x M ≤ Δ) := by rfl
@[simp, grind =] lemma isDeltaRandom_iff {Δ : ℝ} {x : List Bool} {M : Finset (List Bool)} :
    IsDeltaRandom Δ x M ↔ x ∈ M ∧ randDeficiency x M ≤ Δ := Iff.rfl
/-- Classical decidability instance on `Papers.«arxiv-2303.13185».IsDeltaRandom`. -/
noncomputable instance instDecidableIsDeltaRandom (Δ : ℝ) (x : List Bool)
    (M : Finset (List Bool)) : Decidable (IsDeltaRandom Δ x M) :=
  Classical.propDecidable _
lemma IsDeltaRandom.mem {Δ : ℝ} {x : List Bool} {M : Finset (List Bool)}
    (h : IsDeltaRandom Δ x M) : x ∈ M := h.1
lemma IsDeltaRandom.randDeficiency_le {Δ : ℝ} {x : List Bool} {M : Finset (List Bool)}
    (h : IsDeltaRandom Δ x M) : randDeficiency x M ≤ Δ := h.2
/-- Monotonicity of `Papers.«arxiv-2303.13185».IsDeltaRandom` in the deficiency threshold `Δ`. -/
theorem IsDeltaRandom.mono {Δ₁ Δ₂ : ℝ} {x : List Bool} {M : Finset (List Bool)}
    (h : IsDeltaRandom Δ₁ x M) (hΔ : Δ₁ ≤ Δ₂) : IsDeltaRandom Δ₂ x M :=
  ⟨h.1, h.2.trans hΔ⟩
/-- Every binary word `x` is $0$-random in its singleton model `{x}`. -/
theorem isDeltaRandom_singleton_zero (x : List Bool) : IsDeltaRandom 0 x {x} := by
  rw [isDeltaRandom_iff, randDeficiency_def]
  refine ⟨Finset.mem_singleton_self x, ?_⟩
  simp only [Finset.card_singleton, Nat.cast_one, Real.logb_one, zero_sub]
  linarith [show (0 : ℝ) ≤ (plainComplexityCond x (encodeFinset {x}) : ℝ) from Nat.cast_nonneg _]

private lemma card_filter_plainComplexityCond_lt_le (M : Finset (List Bool))
    (y : List Bool) (m : ℕ) :
    (M.filter fun x ↦ plainComplexityCond x y < m).card ≤ 2 ^ m - 1 := by
  have : Finite {x : List Bool | plainComplexityCond x y < m} :=
    (finite_plainComplexityCond_lt y m).to_subtype
  let f : {x : List Bool // x ∈ M.filter fun x ↦ plainComplexityCond x y < m} →
      {x : List Bool | plainComplexityCond x y < m} :=
    fun x ↦ ⟨x.1, (Finset.mem_filter.mp x.2).2⟩
  have hinj : Function.Injective f := by
    rintro ⟨_, _⟩ ⟨_, _⟩ h; injection h with h; exact Subtype.ext h
  have hle := (Nat.card_le_card_of_injective f hinj).trans (card_plainComplexityCond_lt y m)
  rwa [Nat.card_eq_fintype_card, Fintype.card_coe] at hle

/-- Exponential tail bound for $\Delta$-randomness in any nonempty finite set `M`: for every real
threshold `Δ : ℝ`, strictly fewer than $2\,|M|\,2^{-\Delta}$ elements of `M` fail to be
$\Delta$-random in `M`. -/
theorem card_not_isDeltaRandom_lt (M : Finset (List Bool)) (hM : M.Nonempty) (Δ : ℝ) :
    ((M.filter fun x ↦ ¬ IsDeltaRandom Δ x M).card : ℝ) <
      2 * (M.card : ℝ) * (2 : ℝ) ^ (-Δ) := by
  have hN_pos : (0 : ℝ) < (M.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hM)
  set R : ℝ := Real.logb 2 (M.card : ℝ) - Δ
  have hrpow_eq : (2 : ℝ) ^ (R + 1) = 2 * (M.card : ℝ) * (2 : ℝ) ^ (-Δ) := by
    rw [show R + 1 = 1 + (Real.logb 2 (M.card : ℝ) + (-Δ)) by dsimp only [R]; ring,
      Real.rpow_add two_pos, Real.rpow_one, Real.rpow_add two_pos,
      Real.rpow_logb two_pos (by norm_num) hN_pos]; ring
  rcases le_or_gt R 0 with hR | hR
  · have hemp : (M.filter fun x ↦ ¬ IsDeltaRandom Δ x M) = ∅ := by
      rw [Finset.filter_eq_empty_iff]; intro x hx hnot
      rw [isDeltaRandom_iff, not_and, not_le, randDeficiency_def] at hnot
      have hgt := hnot hx
      have hnn : (0 : ℝ) ≤ (plainComplexityCond x (encodeFinset M) : ℝ) := Nat.cast_nonneg _
      dsimp only [R] at hR; linarith
    rw [hemp, Finset.card_empty, Nat.cast_zero, ← hrpow_eq]; exact Real.rpow_pos_of_pos two_pos _
  · set m : ℕ := Nat.ceil R
    have hm_ge : R ≤ (m : ℝ) := Nat.le_ceil R
    have hm_lt : (m : ℝ) < R + 1 := Nat.ceil_lt_add_one hR.le
    have hsub : (M.filter fun x ↦ ¬ IsDeltaRandom Δ x M) ⊆
        M.filter fun x ↦ plainComplexityCond x (encodeFinset M) < m := fun x hx ↦ by
      rw [Finset.mem_filter] at hx ⊢; refine ⟨hx.1, ?_⟩
      rw [isDeltaRandom_iff, not_and, not_le, randDeficiency_def] at hx
      have hgt := hx.2 hx.1
      exact_mod_cast (show (plainComplexityCond x (encodeFinset M) : ℝ) < (m : ℝ) by
        dsimp only [R] at hm_ge; linarith)
    have hcard_nat : (M.filter fun x ↦ ¬ IsDeltaRandom Δ x M).card ≤ 2 ^ m - 1 :=
      (Finset.card_le_card hsub).trans (card_filter_plainComplexityCond_lt_le M (encodeFinset M) m)
    have hpow_pos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    have hcard_lt_pow :
        ((M.filter fun x ↦ ¬ IsDeltaRandom Δ x M).card : ℝ) < (2 : ℝ) ^ (m : ℝ) := by
      rw [Real.rpow_natCast]
      have hcast :
          ((M.filter fun x ↦ ¬ IsDeltaRandom Δ x M).card : ℝ) ≤ ((2 ^ m - 1 : ℕ) : ℝ) := by
        exact_mod_cast hcard_nat
      rw [Nat.cast_sub hpow_pos, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at hcast; linarith
    exact hcard_lt_pow.trans ((Real.rpow_lt_rpow_of_exponent_lt one_lt_two hm_lt).trans_eq hrpow_eq)

/-- Shifted exponential tail bound: for every nonempty finite set `M` and real `Δ : ℝ`, strictly
fewer than $|M|\,2^{-\Delta}$ elements of `M` fail to be $(\Delta + 1)$-random in `M`. -/
theorem card_not_isDeltaRandom_add_one_lt (M : Finset (List Bool)) (hM : M.Nonempty) (Δ : ℝ) :
    ((M.filter fun x ↦ ¬ IsDeltaRandom (Δ + 1) x M).card : ℝ) <
      (M.card : ℝ) * (2 : ℝ) ^ (-Δ) := by
  have h := card_not_isDeltaRandom_lt M hM (Δ + 1)
  have hrpow : 2 * (M.card : ℝ) * (2 : ℝ) ^ (-(Δ + 1)) = (M.card : ℝ) * (2 : ℝ) ^ (-Δ) := by
    rw [show -(Δ + 1) = (-Δ) + (-1 : ℝ) by ring, Real.rpow_add two_pos,
      show (2 : ℝ) ^ (-1 : ℝ) = 1 / 2 by norm_num]; ring
  rwa [hrpow] at h

/-- Factor-free exponential tail bound for finite sets of dyadic cardinality $|M| = 2^k$: for every
`Δ : ℕ`, strictly fewer than $|M|\,2^{-\Delta}$ elements of `M` fail to be $\Delta$-random in
`M`. -/
theorem card_not_isDeltaRandom_lt_of_card_eq_two_pow {M : Finset (List Bool)} {k : ℕ}
    (hcard : M.card = 2 ^ k) (Δ : ℕ) :
    ((M.filter fun x ↦ ¬ IsDeltaRandom (Δ : ℝ) x M).card : ℝ) <
      (M.card : ℝ) * (2 : ℝ) ^ (-(Δ : ℝ)) := by
  have hlog : Real.logb 2 (M.card : ℝ) = (k : ℝ) := by
    rw [hcard, Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one one_lt_two,
      mul_one]
  have hrpow_rhs : (M.card : ℝ) * (2 : ℝ) ^ (-(Δ : ℝ)) = (2 : ℝ) ^ ((k : ℝ) - (Δ : ℝ)) := by
    rw [hcard, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast 2 k, ← Real.rpow_add two_pos,
      sub_eq_add_neg]
  rcases le_or_gt k Δ with hkΔ | hkΔ
  · have hemp : (M.filter fun x ↦ ¬ IsDeltaRandom (Δ : ℝ) x M) = ∅ := by
      rw [Finset.filter_eq_empty_iff]; intro x hx hnot
      rw [isDeltaRandom_iff, not_and, not_le, randDeficiency_def, hlog] at hnot
      have hgt := hnot hx
      have hk_real : (k : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hkΔ
      linarith [show (0 : ℝ) ≤ (plainComplexityCond x (encodeFinset M) : ℝ) from Nat.cast_nonneg _]
    rw [hemp, Finset.card_empty, Nat.cast_zero, hrpow_rhs]; exact Real.rpow_pos_of_pos two_pos _
  · set r : ℕ := k - Δ
    have hsub : (M.filter fun x ↦ ¬ IsDeltaRandom (Δ : ℝ) x M) ⊆
        M.filter fun x ↦ plainComplexityCond x (encodeFinset M) < r := fun x hx ↦ by
      rw [Finset.mem_filter] at hx ⊢; refine ⟨hx.1, ?_⟩
      rw [isDeltaRandom_iff, not_and, not_le, randDeficiency_def, hlog] at hx
      have hgt := hx.2 hx.1
      have hr_cast : (r : ℝ) = (k : ℝ) - (Δ : ℝ) := by dsimp only [r]; rw [Nat.cast_sub hkΔ.le]
      exact_mod_cast (show (plainComplexityCond x (encodeFinset M) : ℝ) < (r : ℝ) by linarith)
    have hcard_nat : (M.filter fun x ↦ ¬ IsDeltaRandom (Δ : ℝ) x M).card ≤ 2 ^ r - 1 :=
      (Finset.card_le_card hsub).trans (card_filter_plainComplexityCond_lt_le M (encodeFinset M) r)
    have hpow_pos : 1 ≤ 2 ^ r := Nat.one_le_two_pow
    have hcast : ((M.filter fun x ↦ ¬ IsDeltaRandom (Δ : ℝ) x M).card : ℝ) ≤
        ((2 ^ r - 1 : ℕ) : ℝ) := by exact_mod_cast hcard_nat
    rw [Nat.cast_sub hpow_pos, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at hcast
    have hr_eq : (2 : ℝ) ^ ((k : ℝ) - (Δ : ℝ)) = (2 : ℝ) ^ r := by
      rw [show (k : ℝ) - (Δ : ℝ) = (r : ℝ) by dsimp only [r]; rw [Nat.cast_sub hkΔ.le],
        Real.rpow_natCast]
    rw [hrpow_rhs, hr_eq]; linarith

/-- Every nonempty finite set `M` contains at least one $1$-random element. -/
theorem exists_isDeltaRandom_one (M : Finset (List Bool)) (hM : M.Nonempty) :
    ∃ x, IsDeltaRandom 1 x M := by
  by_contra hnone; push Not at hnone
  have hall : (M.filter fun x ↦ ¬ IsDeltaRandom 1 x M) = M :=
    Finset.filter_eq_self.mpr fun x _ ↦ hnone x
  have hlt := card_not_isDeltaRandom_add_one_lt M hM 0
  rw [zero_add, hall, neg_zero, Real.rpow_zero, mul_one] at hlt
  exact lt_irrefl _ hlt
end DeltaRandomness

/-! ### 2. Unconditional and Conditional $(\alpha, \beta)$-Stochasticity -/

section AlphaBetaStochasticity
/-- Kolmogorov's unconditional $(\alpha, \beta)$-stochasticity (1981 seminar / Shen 1983): a binary
word `x` is unconditionally $(\alpha, \beta)$-stochastic if some finite set `A` containing `x` has
`plainComplexitySet A ≤ α` and `Real.logb 2 A.card - (β : ℝ) ≤ (plainComplexity x : ℝ)`. -/
def IsUncondStochastic (α β : ℕ) (x : List Bool) : Prop :=
  ∃ A : Finset (List Bool),
    x ∈ A ∧ plainComplexitySet A ≤ α ∧ Real.logb 2 A.card - (β : ℝ) ≤ (plainComplexity x : ℝ)
lemma isUncondStochastic_def (α β : ℕ) (x : List Bool) :
    IsUncondStochastic α β x = (∃ A : Finset (List Bool), x ∈ A ∧ plainComplexitySet A ≤ α ∧
      Real.logb 2 A.card - (β : ℝ) ≤ (plainComplexity x : ℝ)) := by rfl
@[simp, grind =] lemma isUncondStochastic_iff {α β : ℕ} {x : List Bool} :
    IsUncondStochastic α β x ↔ ∃ A : Finset (List Bool), x ∈ A ∧ plainComplexitySet A ≤ α ∧
      Real.logb 2 A.card - (β : ℝ) ≤ (plainComplexity x : ℝ) := Iff.rfl

/-- Conditional $(\alpha, \beta)$-stochasticity (Kolmogorov–Uspensky 1987): a binary word `x` is
$(\alpha, \beta)$-stochastic if some finite set `A` containing `x` satisfies
`plainComplexitySet A ≤ α` and `randDeficiency x A ≤ (β : ℝ)`. -/
def IsStochastic (α β : ℕ) (x : List Bool) : Prop :=
  ∃ A : Finset (List Bool), x ∈ A ∧ plainComplexitySet A ≤ α ∧ randDeficiency x A ≤ (β : ℝ)
lemma isStochastic_def (α β : ℕ) (x : List Bool) :
    IsStochastic α β x =
      (∃ A : Finset (List Bool), x ∈ A ∧ plainComplexitySet A ≤ α ∧
        randDeficiency x A ≤ (β : ℝ)) := by rfl
@[simp, grind =] lemma isStochastic_iff {α β : ℕ} {x : List Bool} :
    IsStochastic α β x ↔
      ∃ A : Finset (List Bool), x ∈ A ∧ plainComplexitySet A ≤ α ∧
        randDeficiency x A ≤ (β : ℝ) := Iff.rfl

/-- Characterization of `Papers.«arxiv-2303.13185».IsStochastic` in terms of
`Papers.«arxiv-2303.13185».IsDeltaRandom`. -/
theorem isStochastic_iff_exists_isDeltaRandom {α β : ℕ} {x : List Bool} :
    IsStochastic α β x ↔
      ∃ A : Finset (List Bool), plainComplexitySet A ≤ α ∧ IsDeltaRandom (β : ℝ) x A := by
  simp only [isStochastic_iff, isDeltaRandom_iff]
  exact ⟨fun ⟨A, hx, hA, hd⟩ ↦ ⟨A, hA, hx, hd⟩, fun ⟨A, hA, hx, hd⟩ ↦ ⟨A, hx, hA, hd⟩⟩

/-- No binary word is unconditionally $(0, \beta)$-stochastic, since every finite set has strictly
positive plain complexity. -/
theorem not_isUncondStochastic_zero (β : ℕ) (x : List Bool) :
    ¬ IsUncondStochastic 0 β x := by
  rintro ⟨A, -, hA, -⟩; exact (Nat.not_lt.mpr hA) (plainComplexitySet_pos A)

/-- No binary word is conditionally $(0, \beta)$-stochastic, since every finite set has strictly
positive plain complexity. -/
theorem not_isStochastic_zero (β : ℕ) (x : List Bool) : ¬ IsStochastic 0 β x := by
  rintro ⟨A, -, hA, -⟩; exact (Nat.not_lt.mpr hA) (plainComplexitySet_pos A)

/-- Monotonicity of `Papers.«arxiv-2303.13185».IsUncondStochastic` in both parameters `α` and
`β`. -/
theorem IsUncondStochastic.mono {α₁ α₂ β₁ β₂ : ℕ} {x : List Bool}
    (h : IsUncondStochastic α₁ β₁ x) (hα : α₁ ≤ α₂) (hβ : β₁ ≤ β₂) :
    IsUncondStochastic α₂ β₂ x := by
  rcases h with ⟨A, hx, hA, hcard⟩
  have hβ_real : (β₁ : ℝ) ≤ (β₂ : ℝ) := by exact_mod_cast hβ
  exact ⟨A, hx, hA.trans hα, by linarith⟩

/-- Monotonicity of `Papers.«arxiv-2303.13185».IsStochastic` in both parameters `α` and `β`. -/
theorem IsStochastic.mono {α₁ α₂ β₁ β₂ : ℕ} {x : List Bool}
    (h : IsStochastic α₁ β₁ x) (hα : α₁ ≤ α₂) (hβ : β₁ ≤ β₂) :
    IsStochastic α₂ β₂ x := by
  rcases h with ⟨A, hx, hA, hd⟩
  have hβ_real : (β₁ : ℝ) ≤ (β₂ : ℝ) := by exact_mod_cast hβ
  exact ⟨A, hx, hA.trans hα, hd.trans hβ_real⟩

/-- Conditional $(\alpha, \beta)$-stochasticity implies unconditional $(\alpha, \beta + c)$-
stochasticity up to a uniform additive constant `c : ℕ`. -/
theorem exists_isUncondStochastic_of_isStochastic :
    ∃ c : ℕ, ∀ α β : ℕ, ∀ x : List Bool,
      IsStochastic α β x → IsUncondStochastic α (β + c) x := by
  obtain ⟨c, hc⟩ := plainComplexityCond_le_plainComplexity
  refine ⟨c, fun α β x ⟨A, hx, hA, hd⟩ ↦ ⟨A, hx, hA, ?_⟩⟩
  rw [randDeficiency_def] at hd
  have hcond : (plainComplexityCond x (encodeFinset A) : ℝ) ≤
      (plainComplexity x : ℝ) + (c : ℝ) := by exact_mod_cast hc x (encodeFinset A)
  push_cast; linarith

/-- Unconditional $(\alpha, \beta)$-stochasticity implies conditional
$(\alpha, \beta + \alpha + 2\lfloor \log_2 \alpha \rfloor + c)$-stochasticity, showing that both
definitions coincide when the model complexity $\alpha$ is small. -/
theorem exists_isStochastic_of_isUncondStochastic :
    ∃ c : ℕ, ∀ α β : ℕ, ∀ x : List Bool,
      IsUncondStochastic α β x → IsStochastic α (β + α + 2 * Nat.log2 α + c) x := by
  obtain ⟨c, hc⟩ := plainComplexity_le_add_cond
  refine ⟨c, fun α β x ⟨A, hx, hA, hcard⟩ ↦ ⟨A, hx, hA, ?_⟩⟩
  have hlog : Nat.log2 (plainComplexitySet A) ≤ Nat.log2 α := by
    simp only [Nat.log2_eq_log_two]; exact Nat.log_mono_right hA
  have hchain : plainComplexity x ≤
      α + plainComplexityCond x (encodeFinset A) + 2 * Nat.log2 α + c := by
    have h1 := hc (encodeFinset A) x; rw [← plainComplexitySet_def] at h1; omega
  have hchain_real : (plainComplexity x : ℝ) ≤
      (α : ℝ) + (plainComplexityCond x (encodeFinset A) : ℝ) +
        2 * (Nat.log2 α : ℝ) + (c : ℝ) := by exact_mod_cast hchain
  rw [randDeficiency_def]; push_cast; linarith

/-- Every binary word `x` with `plainComplexitySet {x} ≤ α` is unconditionally $(\alpha, 0)$-
stochastic. -/
theorem isUncondStochastic_zero_of_plainComplexitySet_singleton_le {α : ℕ} {x : List Bool}
    (h : plainComplexitySet {x} ≤ α) : IsUncondStochastic α 0 x := by
  refine ⟨{x}, Finset.mem_singleton_self x, h, ?_⟩
  simp only [Finset.card_singleton, Nat.cast_one, Real.logb_one, Nat.cast_zero, sub_zero]
  exact Nat.cast_nonneg _

/-- Every binary word `x` with `plainComplexitySet {x} ≤ α` is conditionally $(\alpha, 0)$-
stochastic. -/
theorem isStochastic_zero_of_plainComplexitySet_singleton_le {α : ℕ} {x : List Bool}
    (h : plainComplexitySet {x} ≤ α) : IsStochastic α 0 x :=
  ⟨{x}, Finset.mem_singleton_self x, h,
    by simpa using (isDeltaRandom_singleton_zero x).randDeficiency_le⟩

/-- Every binary word `x` of plain complexity at most `k` is
$(k + \mathrm{singletonModelOverhead}, 0)$-stochastic. -/
theorem isStochastic_of_plainComplexity_le {k : ℕ} {x : List Bool} (h : plainComplexity x ≤ k) :
    IsStochastic (k + singletonModelOverhead) 0 x :=
  isStochastic_zero_of_plainComplexitySet_singleton_le
    ((plainComplexitySet_singleton_le x).trans (Nat.add_le_add_right h _))

/-- Conditionally incompressible (up to defect `β`) $n$-bit strings are
$(\lfloor \log_2 n \rfloor + c, \beta)$-stochastic via the full level model `stringsOfLength n`. -/
theorem exists_isStochastic_of_mem_stringsOfLength :
    ∃ c : ℕ, ∀ n β : ℕ, ∀ x ∈ stringsOfLength n,
      n ≤ plainComplexityCond x (encodeFinset (stringsOfLength n)) + β →
        IsStochastic (Nat.log2 n + c) β x := by
  obtain ⟨c, hc⟩ := plainComplexitySet_stringsOfLength_le
  refine ⟨c, fun n β x hx hinc ↦ ⟨stringsOfLength n, hx, hc n, ?_⟩⟩
  rw [randDeficiency_def, card_stringsOfLength, Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow,
    Real.logb_self_eq_one one_lt_two, mul_one]
  have hinc_real : (n : ℝ) ≤
      (plainComplexityCond x (encodeFinset (stringsOfLength n)) : ℝ) + (β : ℝ) := by
    exact_mod_cast hinc
  linarith
end AlphaBetaStochasticity

/-! ### 3. Shen's Existence of Non-Stochastic Objects -/

section NonStochasticObjects
private def stageSetAt (c : Nat.Partrec.Code) (α σ : ℕ) : Option (Finset (List Bool)) :=
  if (stageProg σ).length ≤ α then
    (evalPlainStep c (stageProg σ) [] σ.unpair.1).bind decodeFinset
  else none

private lemma primrec_stageSetAt (c : Nat.Partrec.Code) : Primrec₂ (stageSetAt c) := by
  have hprog : Primrec (fun ασ : ℕ × ℕ ↦ stageProg ασ.2) := primrec_stageProg.comp Primrec.snd
  have hcond : PrimrecPred (fun ασ : ℕ × ℕ ↦ (stageProg ασ.2).length ≤ ασ.1) :=
    Primrec.nat_le.comp (Primrec.list_length.comp hprog) Primrec.fst
  have hstep : Primrec (fun ασ : ℕ × ℕ ↦ evalPlainStep c (stageProg ασ.2) [] ασ.2.unpair.1) :=
    (primrec_evalPlainStep_code c).comp
      ((hprog.pair (Primrec.const [])).pair (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd)))
  exact Primrec.ite hcond ((Primrec.option_bind₁ primrec_decodeFinset).comp hstep)
    (Primrec.const none)

private lemma plainComplexitySet_le_of_stageSetAt {c : Nat.Partrec.Code}
    (hc : evalPlainCode c = univPlainMachine) {α σ : ℕ} {A : Finset (List Bool)}
    (h : stageSetAt c α σ = some A) : plainComplexitySet A ≤ α := by
  simp only [stageSetAt] at h; split_ifs at h with hlen
  rcases Option.bind_eq_some_iff.mp h with ⟨u, hu, hdec⟩
  rw [decodeFinset_eq_some_iff.mp hdec] at hu
  have hmem := mem_evalPlainCode_of_mem_evalPlainStep hu
  rw [hc] at hmem; rw [plainComplexitySet_def]; exact (plainComplexity_le hmem).trans hlen

private lemma exists_stageSetAt_of_plainComplexitySet_le {c : Nat.Partrec.Code}
    (hc : evalPlainCode c = univPlainMachine) {A : Finset (List Bool)} {α : ℕ}
    (h : plainComplexitySet A ≤ α) : ∃ σ : ℕ, stageSetAt c α σ = some A := by
  rw [plainComplexitySet_def, plainComplexity_le_iff] at h
  obtain ⟨p, hp, hmem⟩ := h; rw [← hc] at hmem
  obtain ⟨t, ht⟩ := exists_mem_evalPlainStep_of_mem_evalPlainCode hmem
  rw [Option.mem_def] at ht
  exact ⟨Nat.pair t (encode p), by
    simp only [stageSetAt, stageProg_pair_encode, Nat.unpair_pair, hp, ↓reduceIte, ht,
      Option.bind_some, decodeFinset_encodeFinset]⟩

private lemma primrecRel_list_mem {α : Type*} [Primcodable α] :
    PrimrecRel (fun (L : List α) (b : α) ↦ b ∈ L) := by
  classical exact (PrimrecRel.exists_mem_list Primrec.eq).of_eq fun _ _ ↦ by simp

private def accumSets (step : ℕ → Option (Finset (List Bool))) : ℕ → List (Finset (List Bool))
  | 0 => []
  | N + 1 =>
    let L := accumSets step N
    match step N with
    | none => L
    | some A => if A ∈ L then L else L ++ [A]

private lemma primrec_accumSets {α : Type*} [Primcodable α]
    {g : α → ℕ → Option (Finset (List Bool))} (hg : Primrec₂ g) {f : α → ℕ} (hf : Primrec f) :
    Primrec (fun a ↦ accumSets (g a) (f a)) := by
  have ho : Primrec (fun p : α × (ℕ × List (Finset (List Bool))) ↦ g p.1 p.2.1) :=
    hg.comp Primrec.fst (Primrec.fst.comp Primrec.snd)
  have hL : Primrec (fun p : α × (ℕ × List (Finset (List Bool))) ↦ p.2.2) :=
    Primrec.snd.comp Primrec.snd
  have hbranch : Primrec₂
      (fun (p : α × (ℕ × List (Finset (List Bool)))) (A : Finset (List Bool)) ↦
        if A ∈ p.2.2 then p.2.2 else p.2.2 ++ [A]) :=
    Primrec.ite (primrecRel_list_mem.comp (hL.comp Primrec.fst) Primrec.snd)
      (hL.comp Primrec.fst) (Primrec.list_concat.comp (hL.comp Primrec.fst) Primrec.snd)
  refine (Primrec.nat_rec' hf (Primrec.const [])
    (Primrec.option_casesOn ho hL hbranch).to₂).of_eq fun a ↦ ?_
  induction f a with
  | zero => rfl
  | succ N ih =>
    change Option.casesOn (g a N) (Nat.rec [] _ N) _ = accumSets (g a) (N + 1)
    rw [ih]; simp only [accumSets]; rcases g a N <;> rfl

private lemma nodup_accumSets (step : ℕ → Option (Finset (List Bool))) (N : ℕ) :
    (accumSets step N).Nodup := by
  induction N with
  | zero => exact List.nodup_nil
  | succ N ih =>
    rcases hst : step N with _ | A <;> simp only [accumSets, hst]
    · exact ih
    · split_ifs with hmem
      · exact ih
      · exact List.nodup_append.mpr
          ⟨ih, List.nodup_singleton A, fun x hx y hy hxy ↦ hmem (by subst hxy; simp_all)⟩

private lemma mem_accumSets_iff {step : ℕ → Option (Finset (List Bool))} {N : ℕ}
    {A : Finset (List Bool)} :
    A ∈ accumSets step N ↔ ∃ σ < N, step σ = some A := by
  induction N with
  | zero => simp [accumSets]
  | succ N ih =>
    have hstep_iff : (∃ σ < N + 1, step σ = some A) ↔
        (∃ σ < N, step σ = some A) ∨ step N = some A := by
      refine ⟨fun ⟨σ, hσ, h⟩ ↦ ?_, ?_⟩
      · rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hσ) with rfl | hlt
        · exact Or.inr h
        · exact Or.inl ⟨σ, hlt, h⟩
      · rintro (⟨σ, hσ, h⟩ | h)
        · exact ⟨σ, Nat.lt_succ_of_lt hσ, h⟩
        · exact ⟨N, Nat.lt_succ_self N, h⟩
    rw [hstep_iff, ← ih]
    rcases hst : step N with _ | B <;> simp only [accumSets, hst, reduceCtorEq, or_false]
    split_ifs with hmem
    · simp only [Option.some.injEq, iff_self_or]; rintro rfl; exact hmem
    · simp [Option.some.injEq, eq_comm]

private def enumSetsUpTo (c : Nat.Partrec.Code) (α N : ℕ) : List (Finset (List Bool)) :=
  accumSets (stageSetAt c α) N
private lemma primrec_enumSetsUpTo (c : Nat.Partrec.Code) : Primrec₂ (enumSetsUpTo c) :=
  primrec_accumSets ((primrec_stageSetAt c).comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂
    Primrec.snd

private def parseQuadNat (p : List Bool) : Option (ℕ × ℕ × ℕ × ℕ) :=
  match unpairStrings p with
  | none => none
  | some (nb, r₁) =>
    match unpairStrings r₁ with
    | none => none
    | some (αb, r₂) =>
      match unpairStrings r₂ with
      | none => none
      | some (Bb, Mb) => some (ofBits nb, ofBits αb, ofBits Bb, ofBits Mb)

private lemma parseQuadNat_pairStrings (n α B M : ℕ) :
    parseQuadNat (pairStrings n.bits (pairStrings α.bits (pairStrings B.bits M.bits))) =
      some (n, α, B, M) := by simp [parseQuadNat]

private lemma primrec_parseQuadNat : Primrec parseQuadNat := by
  let f₃ (r₂ : List Bool) : Option (ℕ × ℕ) :=
    (unpairStrings r₂).map fun bm ↦ (ofBits bm.1, ofBits bm.2)
  have hf₃ : Primrec f₃ := Primrec.option_map primrec_unpairStrings
    ((primrec_ofBits.comp (Primrec.fst.comp Primrec.snd)).pair
      (primrec_ofBits.comp (Primrec.snd.comp Primrec.snd))).to₂
  let f₂ (r₁ : List Bool) : Option (ℕ × ℕ × ℕ) :=
    (unpairStrings r₁).bind fun a ↦ (f₃ a.2).map fun bm ↦ (ofBits a.1, bm)
  have hf₂ : Primrec f₂ := (Primrec.option_bind₁
    (Primrec.option_map (hf₃.comp Primrec.snd)
      ((primrec_ofBits.comp (Primrec.fst.comp Primrec.fst)).pair Primrec.snd).to₂)).comp
    primrec_unpairStrings
  refine ((Primrec.option_bind₁
    (Primrec.option_map (hf₂.comp Primrec.snd)
      ((primrec_ofBits.comp (Primrec.fst.comp Primrec.fst)).pair Primrec.snd).to₂)).comp
    primrec_unpairStrings).of_eq fun p ↦ ?_
  rcases h₁ : unpairStrings p with _ | ⟨nb, r₁⟩; · simp [parseQuadNat, f₂, f₃, h₁]
  rcases h₂ : unpairStrings r₁ with _ | ⟨αb, r₂⟩; · simp [parseQuadNat, f₂, f₃, h₁, h₂]
  rcases h₃ : unpairStrings r₂ with _ | ⟨Bb, Mb⟩ <;> simp [parseQuadNat, f₂, f₃, h₁, h₂, h₃]

private def firstUncoveredWord (n B : ℕ) (L : List (Finset (List Bool))) : Option (List Bool) :=
  ((wordsOfLength n).filter fun w ↦ !decide (∃ A ∈ L, A.card ≤ 2 ^ B ∧ w ∈ A)).head?

private lemma primrec_firstUncoveredWord :
    Primrec (fun a : (ℕ × ℕ) × List (Finset (List Bool)) ↦
      firstUncoveredWord a.1.1 a.1.2 a.2) := by
  have hcard : Primrec (Finset.card : Finset (List Bool) → ℕ) :=
    (Primrec.list_length.comp primrec_finsetSortedList).of_eq fun A ↦ length_finsetSortedList A
  have hmemA : PrimrecRel (fun (w : List Bool) (A : Finset (List Bool)) ↦ w ∈ A) :=
    (primrecRel_list_mem.comp (primrec_finsetSortedList.comp Primrec.snd) Primrec.fst).of_eq
      fun ⟨_, _⟩ ↦ mem_finsetSortedList
  have hinner : PrimrecRel
      (fun (A : Finset (List Bool)) (wBL : List Bool × ((ℕ × ℕ) × List (Finset (List Bool)))) ↦
        A.card ≤ 2 ^ wBL.2.1.2 ∧ wBL.1 ∈ A) :=
    (Primrec.nat_le.comp (hcard.comp Primrec.fst)
      (primrec_two_pow.comp
        (Primrec.snd.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))))).and
      (hmemA.comp (Primrec.fst.comp Primrec.snd) Primrec.fst)
  have hcov : PrimrecRel
      (fun (w : List Bool) (a : (ℕ × ℕ) × List (Finset (List Bool))) ↦
        ∃ A ∈ a.2, A.card ≤ 2 ^ a.1.2 ∧ w ∈ A) :=
    ((PrimrecRel.exists_mem_list hinner).comp (Primrec.snd.comp Primrec.snd) Primrec.id).of_eq
      fun _ ↦ Iff.rfl
  exact (Primrec.list_head?.comp
    (hcov.not.listFilter.comp
      (primrec_wordsOfLength.comp (Primrec.fst.comp Primrec.fst)) Primrec.id)).of_eq
    fun ⟨⟨n, B⟩, L⟩ ↦ by simp only [firstUncoveredWord, id_eq, decide_not]

private def nonStochStage (c : Nat.Partrec.Code) (p : List Bool) (N : ℕ) : Option (List Bool) :=
  match parseQuadNat p with
  | none => none
  | some (n, α, B, M) =>
    let L := enumSetsUpTo c α N
    if M ≤ L.length then firstUncoveredWord n B L else none

private lemma primrec_nonStochStage (c : Nat.Partrec.Code) :
    Primrec (fun pyN : (List Bool × List Bool) × ℕ ↦ nonStochStage c pyN.1.1 pyN.2) := by
  have hparse : Primrec (fun pyN : (List Bool × List Bool) × ℕ ↦ parseQuadNat pyN.1.1) :=
    primrec_parseQuadNat.comp (Primrec.fst.comp Primrec.fst)
  have hL : Primrec
      (fun q : ((List Bool × List Bool) × ℕ) × (ℕ × ℕ × ℕ × ℕ) ↦
        enumSetsUpTo c q.2.2.1 q.1.2) :=
    (primrec_enumSetsUpTo c).comp
      (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)) (Primrec.snd.comp Primrec.fst)
  have hcond : PrimrecPred
      (fun q : ((List Bool × List Bool) × ℕ) × (ℕ × ℕ × ℕ × ℕ) ↦
        q.2.2.2.2 ≤ (enumSetsUpTo c q.2.2.1 q.1.2).length) :=
    Primrec.nat_le.comp
      (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
      (Primrec.list_length.comp hL)
  have hword : Primrec
      (fun q : ((List Bool × List Bool) × ℕ) × (ℕ × ℕ × ℕ × ℕ) ↦
        firstUncoveredWord q.2.1 q.2.2.2.1 (enumSetsUpTo c q.2.2.1 q.1.2)) :=
    primrec_firstUncoveredWord.comp
      (((Primrec.fst.comp Primrec.snd).pair
        (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))).pair hL)
  refine (Primrec.option_casesOn hparse (Primrec.const none)
    (Primrec.ite hcond hword (Primrec.const none)).to₂).of_eq fun ⟨⟨p, _⟩, N⟩ ↦ ?_
  simp only [nonStochStage]; rcases parseQuadNat p with _ | ⟨n, α, B, M⟩ <;> rfl

private def nonStochMachine (c : Nat.Partrec.Code) (p _ : List Bool) : Part (List Bool) :=
  Nat.rfindOpt (nonStochStage c p)
private lemma isPlainMachine_nonStochMachine (c : Nat.Partrec.Code) :
    IsPlainMachine (nonStochMachine c) :=
  isPlainMachine_iff.mpr (Partrec.rfindOpt (primrec_nonStochStage c).to_comp.to₂)

private lemma exists_firstUncoveredWord {n α B : ℕ} {G : Finset (Finset (List Bool))}
    (hG_card : G.card ≤ 2 ^ (α + 1) - 1) (hn : α + 1 + B ≤ n)
    {L : List (Finset (List Bool))} (hLG : L.toFinset = G) :
    ∃ x, firstUncoveredWord n B L = some x ∧
      x ∈ stringsOfLength n ∧ ∀ A ∈ G, A.card ≤ 2 ^ B → x ∉ A := by
  let U := (G.filter fun A ↦ A.card ≤ 2 ^ B).biUnion id
  have hU_card : U.card < 2 ^ n := by
    have hbi : U.card ≤ (G.filter fun A ↦ A.card ≤ 2 ^ B).card * 2 ^ B :=
      Finset.card_biUnion_le_card_mul _ _ (2 ^ B) fun A hA ↦ (Finset.mem_filter.mp hA).2
    have hfilt : (G.filter fun A ↦ A.card ≤ 2 ^ B).card ≤ 2 ^ (α + 1) - 1 :=
      (Finset.card_filter_le _ _).trans hG_card
    have hpos_α : 1 ≤ 2 ^ (α + 1) := Nat.one_le_two_pow
    have hlt1 : (2 ^ (α + 1) - 1) * 2 ^ B < 2 ^ (α + 1) * 2 ^ B :=
      Nat.mul_lt_mul_of_pos_right (by omega) Nat.one_le_two_pow
    have hpow_le : 2 ^ (α + 1) * 2 ^ B ≤ 2 ^ n := by
      rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) hn
    exact (hbi.trans (Nat.mul_le_mul_right (2 ^ B) hfilt)).trans_lt (hlt1.trans_le hpow_le)
  let filt := (wordsOfLength n).filter fun w ↦ !decide (∃ A ∈ L, A.card ≤ 2 ^ B ∧ w ∈ A)
  have hfilt_ne : filt ≠ [] := fun hemp ↦ by
    have hsub : stringsOfLength n ⊆ U := fun w hw ↦ by
      have hw_list : w ∈ wordsOfLength n := by
        rwa [← List.mem_toFinset, toFinset_wordsOfLength]
      have hnot_mem : w ∉ filt := by simp [hemp]
      simp only [filt, List.mem_filter, hw_list, true_and, Bool.not_eq_true',
        decide_eq_false_iff_not, not_not] at hnot_mem
      rcases hnot_mem with ⟨A, hAL, hAB, hwA⟩
      exact Finset.mem_biUnion.mpr
        ⟨A, Finset.mem_filter.mpr ⟨hLG ▸ List.mem_toFinset.mpr hAL, hAB⟩, hwA⟩
    have hle := Finset.card_le_card hsub
    rw [card_stringsOfLength] at hle; exact (not_lt_of_ge hle) hU_card
  obtain ⟨x, xs, hxs⟩ := List.exists_cons_of_ne_nil hfilt_ne
  have hx_mem : x ∈ filt := by rw [hxs]; exact List.mem_cons_self
  simp only [filt, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not] at hx_mem
  refine ⟨x, by change filt.head? = some x; rw [hxs]; rfl, ?_, fun A hAG hAB hxA ↦
    hx_mem.2 ⟨A, List.mem_toFinset.mp (hLG.symm ▸ hAG), hAB, hxA⟩⟩
  rw [← toFinset_wordsOfLength, List.mem_toFinset]; exact hx_mem.1

/-- Shen's existence of non-stochastic objects (1983): there exist uniform constants `c₁ c₀ : ℕ`
such that whenever `2 * α + β + c₁ * Nat.log2 (n + 2) + c₀ ≤ n`, there exists a binary word
`x ∈ stringsOfLength n` that is neither unconditionally nor conditionally $(\alpha, \beta)$-
stochastic. -/
theorem exists_nonStochastic_word :
    ∃ c₁ c₀ : ℕ, ∀ α β n : ℕ,
      2 * α + β + c₁ * Nat.log2 (n + 2) + c₀ ≤ n →
        ∃ x ∈ stringsOfLength n, ¬ IsUncondStochastic α β x ∧ ¬ IsStochastic α β x := by
  obtain ⟨cU, hcU⟩ := exists_evalPlainCode_eq isPlainMachine_univPlainMachine
  obtain ⟨cM, hcM⟩ := plainComplexity_le_of_isPlainMachine (isPlainMachine_nonStochMachine cU)
  obtain ⟨c_cond, hc_cond⟩ := plainComplexityCond_le_plainComplexity
  refine ⟨6, cM + c_cond + 11, fun α β n hn ↦ ?_⟩
  classical
  have hfin := finite_plainComplexitySet_le α
  let G := hfin.toFinset
  let M := G.card
  have hG_card : M ≤ 2 ^ (α + 1) - 1 := by
    have : Finite {S : Finset (List Bool) | plainComplexitySet S ≤ α} := hfin.to_subtype
    let f : {A : Finset (List Bool) // A ∈ G} →
        {S : Finset (List Bool) | plainComplexitySet S ≤ α} :=
      fun A ↦ ⟨A.1, hfin.mem_toFinset.mp A.2⟩
    have hinj : Function.Injective f := by
      rintro ⟨_, _⟩ ⟨_, _⟩ h; injection h with h; exact Subtype.ext h
    have hle := (Nat.card_le_card_of_injective f hinj).trans (card_plainComplexitySet_le α)
    rwa [Nat.card_eq_fintype_card, Fintype.card_coe] at hle
  let B : ℕ := α + β + 6 * Nat.log2 (n + 2) + (cM + c_cond + 10)
  have hαB_le_n : α + 1 + B ≤ n := by dsimp only [B]; omega
  have hα_le_n : α ≤ n := by omega
  have hB_le_n : B ≤ n := by omega
  have hL_eq_of_ge : ∀ N : ℕ, M ≤ (enumSetsUpTo cU α N).length →
      (enumSetsUpTo cU α N).toFinset = G := fun N hge ↦ by
    have hsub : (enumSetsUpTo cU α N).toFinset ⊆ G := fun A hA ↦ by
      rw [List.mem_toFinset, enumSetsUpTo, mem_accumSets_iff] at hA
      rcases hA with ⟨σ, -, hσ⟩
      exact hfin.mem_toFinset.mpr (plainComplexitySet_le_of_stageSetAt hcU hσ)
    refine Finset.eq_of_subset_of_card_le hsub ?_
    rw [enumSetsUpTo, List.toFinset_card_of_nodup (nodup_accumSets (stageSetAt cU α) N)]
    exact hge
  have hex_stage : ∀ A ∈ G, ∃ σ, stageSetAt cU α σ = some A := fun A hA ↦
    exists_stageSetAt_of_plainComplexitySet_le hcU (hfin.mem_toFinset.mp hA)
  let stageOf (A : Finset (List Bool)) : ℕ :=
    if hA : A ∈ G then Classical.choose (hex_stage A hA) + 1 else 0
  let N₀ := G.sup stageOf
  have hN₀_ge : M ≤ (enumSetsUpTo cU α N₀).length := by
    have hsub : G ⊆ (enumSetsUpTo cU α N₀).toFinset := fun A hA ↦ by
      have hlt : Classical.choose (hex_stage A hA) < N₀ := by
        have hle : stageOf A ≤ N₀ := Finset.le_sup hA
        simp only [stageOf, hA, ↓reduceDIte] at hle; omega
      exact List.mem_toFinset.mpr
        (mem_accumSets_iff.mpr ⟨_, hlt, Classical.choose_spec (hex_stage A hA)⟩)
    rw [enumSetsUpTo, ← List.toFinset_card_of_nodup (nodup_accumSets (stageSetAt cU α) N₀)]
    exact Finset.card_le_card hsub
  let p := pairStrings n.bits (pairStrings α.bits (pairStrings B.bits M.bits))
  obtain ⟨x₀, hx₀_eq, -, -⟩ := exists_firstUncoveredWord hG_card hαB_le_n (hL_eq_of_ge N₀ hN₀_ge)
  have hdom : (nonStochMachine cU p []).Dom :=
    Nat.rfindOpt_dom.mpr ⟨N₀, x₀, by
      simp only [nonStochStage, p, parseQuadNat_pairStrings, hN₀_ge, ↓reduceIte, hx₀_eq,
        Option.mem_def]⟩
  let x := (nonStochMachine cU p []).get hdom
  have hx_mem_mach : x ∈ nonStochMachine cU p [] := Part.get_mem hdom
  obtain ⟨N₁, hN₁⟩ := Nat.rfindOpt_spec hx_mem_mach
  rw [Option.mem_def] at hN₁
  simp only [nonStochStage, p, parseQuadNat_pairStrings] at hN₁; split_ifs at hN₁ with hN₁_ge
  obtain ⟨x', hx'_eq, hx'_len, hx'_avoid⟩ :=
    exists_firstUncoveredWord hG_card hαB_le_n (hL_eq_of_ge N₁ hN₁_ge)
  rw [Option.some.inj (hN₁.symm.trans hx'_eq)] at hx_mem_mach
  have hM_bits : M.bits.length ≤ α + 1 := by
    rcases eq_or_ne M 0 with hM0 | hM0
    · simp [hM0]
    · have hpos_pow : 1 ≤ 2 ^ (α + 1) := Nat.one_le_two_pow
      have hlog_lt : Nat.log2 M < α + 1 := (Nat.log2_lt hM0).mpr (by omega)
      have hbits := length_bits_le_log2_add_one M; omega
  have hp_len : p.length ≤ α + 6 * Nat.log2 (n + 2) + 10 := by
    have := length_bits_le_log2_add_two_succ (le_refl n)
    have := length_bits_le_log2_add_two_succ hα_le_n
    have := length_bits_le_log2_add_two_succ hB_le_n
    simp only [p, length_pairStrings]; omega
  have hx'_compl : plainComplexity x' ≤ α + 6 * Nat.log2 (n + 2) + 10 + cM :=
    (hcM p x' hx_mem_mach).trans (by omega)
  have hlog_gt_B : ∀ {A : Finset (List Bool)}, x' ∈ A → plainComplexitySet A ≤ α →
      (B : ℝ) < Real.logb 2 (A.card : ℝ) := fun {A} hxA hAα ↦ by
    have hcard_gt : 2 ^ B < A.card :=
      Nat.lt_of_not_ge fun hle ↦ hx'_avoid A (hfin.mem_toFinset.mpr hAα) hle hxA
    have hcast_gt : ((2 : ℝ) ^ B) < (A.card : ℝ) := by exact_mod_cast hcard_gt
    have hlog_gt := Real.logb_lt_logb one_lt_two (by positivity) hcast_gt
    rwa [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one] at hlog_gt
  refine ⟨x', hx'_len, ?_, ?_⟩
  · rintro ⟨A, hxA, hAα, hcard⟩
    have hlog_gt := hlog_gt_B hxA hAα
    have hcompl_real : (plainComplexity x' : ℝ) + (β : ℝ) ≤ (B : ℝ) := by
      exact_mod_cast (show plainComplexity x' + β ≤ B by dsimp only [B]; omega)
    linarith
  · rintro ⟨A, hxA, hAα, hd⟩
    have hlog_gt := hlog_gt_B hxA hAα
    have hcond_real : (plainComplexityCond x' (encodeFinset A) : ℝ) + (β : ℝ) ≤ (B : ℝ) := by
      have h1 := hc_cond x' (encodeFinset A)
      exact_mod_cast (show plainComplexityCond x' (encodeFinset A) + β ≤ B by dsimp only [B]; omega)
    rw [randDeficiency_def] at hd; linarith
end NonStochasticObjects

/-! ### 4. Selection-Rule Frequency Stability on Maximal-Complexity Binary Words -/

section SelectionRuleStability
/-- Subword of `x` selected at coordinates where the boolean selection mask `sel` has `true`. -/
def selectSubword : List Bool → List Bool → List Bool
  | [], _ => []
  | _, [] => []
  | true :: s, b :: x => b :: selectSubword s x
  | false :: s, _ :: x => selectSubword s x
lemma selectSubword_def (sel x : List Bool) :
    selectSubword sel x = match sel, x with
      | [], _ => [] | _, [] => []
      | true :: s, b :: y => b :: selectSubword s y
      | false :: s, _ :: y => selectSubword s y := by
  rcases sel with _ | ⟨_ | _, s⟩ <;> rcases x with _ | ⟨b, y⟩ <;> rfl
@[simp, grind =] lemma selectSubword_nil_left (x : List Bool) : selectSubword [] x = [] := by rfl
@[simp, grind =] lemma selectSubword_nil_right (sel : List Bool) :
    selectSubword sel [] = [] := by cases sel <;> rfl
@[simp, grind =] lemma selectSubword_true_cons (s : List Bool) (b : Bool) (x : List Bool) :
    selectSubword (true :: s) (b :: x) = b :: selectSubword s x := by rfl
@[simp, grind =] lemma selectSubword_false_cons (s : List Bool) (b : Bool) (x : List Bool) :
    selectSubword (false :: s) (b :: x) = selectSubword s x := by rfl

/-- Complementary subword of `x` selected at coordinates where the boolean mask `sel` has
`false`. -/
def rejectSubword : List Bool → List Bool → List Bool
  | [], _ => []
  | _, [] => []
  | true :: s, _ :: x => rejectSubword s x
  | false :: s, b :: x => b :: rejectSubword s x
lemma rejectSubword_def (sel x : List Bool) :
    rejectSubword sel x = match sel, x with
      | [], _ => [] | _, [] => []
      | true :: s, _ :: y => rejectSubword s y
      | false :: s, b :: y => b :: rejectSubword s y := by
  rcases sel with _ | ⟨_ | _, s⟩ <;> rcases x with _ | ⟨b, y⟩ <;> rfl
@[simp, grind =] lemma rejectSubword_nil_left (x : List Bool) : rejectSubword [] x = [] := by rfl
@[simp, grind =] lemma rejectSubword_nil_right (sel : List Bool) :
    rejectSubword sel [] = [] := by cases sel <;> rfl
@[simp, grind =] lemma rejectSubword_true_cons (s : List Bool) (b : Bool) (x : List Bool) :
    rejectSubword (true :: s) (b :: x) = rejectSubword s x := by rfl
@[simp, grind =] lemma rejectSubword_false_cons (s : List Bool) (b : Bool) (x : List Bool) :
    rejectSubword (false :: s) (b :: x) = b :: rejectSubword s x := by rfl

/-- Reconstructs a binary word from a boolean selection mask `sel`, the selected subword `u`, and
the rejected subword `v`. -/
def interleaveSubwords : List Bool → List Bool → List Bool → List Bool
  | [], _, _ => []
  | true :: s, u, v => u.headI :: interleaveSubwords s u.tail v
  | false :: s, u, v => v.headI :: interleaveSubwords s u v.tail
lemma interleaveSubwords_def (sel u v : List Bool) :
    interleaveSubwords sel u v = match sel with
      | [] => []
      | true :: s => u.headI :: interleaveSubwords s u.tail v
      | false :: s => v.headI :: interleaveSubwords s u v.tail := by
  rcases sel with _ | ⟨_ | _, s⟩ <;> rfl
@[simp, grind =] lemma interleaveSubwords_nil (u v : List Bool) :
    interleaveSubwords [] u v = [] := by rfl
@[simp, grind =] lemma interleaveSubwords_true_cons (s u v : List Bool) :
    interleaveSubwords (true :: s) u v = u.headI :: interleaveSubwords s u.tail v := by rfl
@[simp, grind =] lemma interleaveSubwords_false_cons (s u v : List Bool) :
    interleaveSubwords (false :: s) u v = v.headI :: interleaveSubwords s u v.tail := by rfl

/-- When `sel.length = x.length`, `Papers.«arxiv-2303.13185».selectSubword sel x` has length
`sel.count true`. -/
theorem length_selectSubword {sel x : List Bool} (h : sel.length = x.length) :
    (selectSubword sel x).length = sel.count true := by
  induction sel generalizing x with
  | nil => simp
  | cons flag s ih =>
    rcases x with _ | ⟨b, y⟩; · simp at h
    cases flag <;> simp [ih (Nat.succ.inj h)]

/-- When `sel.length = x.length`, `Papers.«arxiv-2303.13185».rejectSubword sel x` has length
`sel.length - sel.count true`. -/
theorem length_rejectSubword {sel x : List Bool} (h : sel.length = x.length) :
    (rejectSubword sel x).length = sel.length - sel.count true := by
  induction sel generalizing x with
  | nil => simp
  | cons flag s ih =>
    rcases x with _ | ⟨b, y⟩; · simp at h
    have hsy := Nat.succ.inj h
    have hle : s.count true ≤ s.length := List.count_le_length
    cases flag
    · simp only [rejectSubword_false_cons, List.length_cons, ih hsy, List.count_cons_of_ne
        Bool.false_ne_true]; omega
    · simp only [rejectSubword_true_cons, ih hsy, List.length_cons, List.count_cons_self]; omega

/-- Partition of bit counts across `Papers.«arxiv-2303.13185».selectSubword` and
`Papers.«arxiv-2303.13185».rejectSubword` when `sel.length = x.length`. -/
theorem count_selectSubword_add_count_rejectSubword {sel x : List Bool}
    (h : sel.length = x.length) (b : Bool) :
    (selectSubword sel x).count b + (rejectSubword sel x).count b = x.count b := by
  induction sel generalizing x with
  | nil => have hx := List.eq_nil_of_length_eq_zero h.symm; subst hx; simp
  | cons flag s ih =>
    rcases x with _ | ⟨c, y⟩; · simp at h
    have hsy := ih (Nat.succ.inj h)
    cases flag <;> simp only [selectSubword_false_cons, rejectSubword_false_cons,
      selectSubword_true_cons, rejectSubword_true_cons, List.count_cons] <;> omega

/-- Exact reconstruction of `x` from `sel`, `selectSubword sel x`, and `rejectSubword sel x`
whenever `sel.length = x.length`. -/
@[simp, grind =] theorem interleaveSubwords_selectSubword_rejectSubword {sel x : List Bool}
    (h : sel.length = x.length) :
    interleaveSubwords sel (selectSubword sel x) (rejectSubword sel x) = x := by
  induction sel generalizing x with
  | nil => exact (List.eq_nil_of_length_eq_zero h.symm).symm
  | cons flag s ih =>
    rcases x with _ | ⟨b, y⟩; · simp at h
    cases flag <;> simp [ih (Nat.succ.inj h)]

/-- The reconstruction map `Papers.«arxiv-2303.13185».interleaveSubwords` is primitive recursive. -/
theorem primrec_interleaveSubwords :
    Primrec (fun a : List Bool × List Bool × List Bool ↦
      interleaveSubwords a.1 a.2.1 a.2.2) := by
  let step : ((List Bool × List Bool) × List Bool) → Bool →
      (List Bool × List Bool) × List Bool := fun st flag ↦
    if flag then ((st.1.1.tail, st.1.2), st.1.1.headI :: st.2)
    else ((st.1.1, st.1.2.tail), st.1.2.headI :: st.2)
  have hu := Primrec.fst.comp (Primrec.fst.comp (Primrec.fst
    (α := ((List Bool × List Bool) × List Bool)) (β := Bool)))
  have hv := Primrec.snd.comp (Primrec.fst.comp (Primrec.fst
    (α := ((List Bool × List Bool) × List Bool)) (β := Bool)))
  have hacc := Primrec.snd.comp (Primrec.fst
    (α := ((List Bool × List Bool) × List Bool)) (β := Bool))
  have hflag : PrimrecPred (fun p : ((List Bool × List Bool) × List Bool) × Bool ↦ p.2 = true) :=
    Primrec.eq.comp Primrec.snd (Primrec.const true)
  have hstep : Primrec₂ step :=
    (Primrec.ite hflag
      (((Primrec.list_tail.comp hu).pair hv).pair
        (Primrec.list_cons.comp (Primrec.list_headI.comp hu) hacc))
      ((hu.pair (Primrec.list_tail.comp hv)).pair
        (Primrec.list_cons.comp (Primrec.list_headI.comp hv) hacc))).to₂.of_eq
      fun st flag ↦ by cases flag <;> rfl
  have hfold : Primrec (fun a : List Bool × List Bool × List Bool ↦
      (a.1.foldl step ((a.2.1, a.2.2), [])).2.reverse) :=
    Primrec.list_reverse.comp (Primrec.snd.comp
      (Primrec.list_foldl Primrec.fst (Primrec.snd.pair (Primrec.const []))
        (hstep.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂))
  have hfold_eq : ∀ (sel u v acc : List Bool),
      (sel.foldl step ((u, v), acc)).2.reverse = acc.reverse ++ interleaveSubwords sel u v := by
    intro sel; induction sel with
    | nil => intro u v acc; simp
    | cons flag s ih => intro u v acc; cases flag <;> simp [step, ih, List.reverse_cons]
  exact hfold.of_eq fun ⟨sel, u, v⟩ ↦ by simpa using hfold_eq sel u v []

private lemma plainComplexity_le_selectSubword_add_rejectSubword :
    ∃ c₁ c₀ : ℕ, ∀ n : ℕ, ∀ sel x : List Bool, sel.length = n → x.length = n →
      plainComplexity x ≤
        plainComplexity sel + plainComplexity (selectSubword sel x) +
          plainComplexity (rejectSubword sel x) + c₁ * Nat.log2 (n + 2) + c₀ := by
  have hunp : Primrec (fun z : List Bool ↦ (unpairStrings z).getD ([], [])) :=
    Primrec.option_getD.comp primrec_unpairStrings (Primrec.const ([], []))
  have hrec : Computable (fun z : List Bool ↦
      let p₁ := (unpairStrings z).getD ([], [])
      let p₂ := (unpairStrings p₁.2).getD ([], [])
      interleaveSubwords p₁.1 p₂.1 p₂.2) :=
    (primrec_interleaveSubwords.comp
      ((Primrec.fst.comp hunp).pair (hunp.comp (Primrec.snd.comp hunp)))).to_comp
  obtain ⟨c_map, hc_map⟩ := plainComplexity_map_le hrec
  obtain ⟨c_pair, hc_pair⟩ := plainComplexityPair_le_add_two_log2
  obtain ⟨c_cond, hc_cond⟩ := plainComplexityCond_le_plainComplexity
  obtain ⟨c_len, hc_len⟩ := plainComplexity_le_length
  refine ⟨4, c_map + 2 * c_pair + 2 * c_cond + 4 * c_len, fun n sel x hsel hx ↦ ?_⟩
  set u := selectSubword sel x; set v := rejectSubword sel x
  have hlen_eq : sel.length = x.length := hsel.trans hx.symm
  have hu_len : u.length ≤ n := by
    rw [length_selectSubword hlen_eq, ← hsel]; exact List.count_le_length
  have h1 : plainComplexity x ≤ plainComplexityPair sel (pairStrings u v) + c_map := by
    simpa [u, v, plainComplexityPair_def, interleaveSubwords_selectSubword_rejectSubword hlen_eq]
      using hc_map (pairStrings sel (pairStrings u v))
  have h2 : plainComplexityPair sel (pairStrings u v) ≤
      plainComplexity sel + plainComplexityPair u v +
        2 * Nat.log2 (plainComplexity sel) + (c_pair + c_cond) := by
    have hp := hc_pair sel (pairStrings u v); have hc := hc_cond (pairStrings u v) sel
    rw [← plainComplexityPair_def] at hc; omega
  have h3 : plainComplexityPair u v ≤ plainComplexity u + plainComplexity v +
      2 * Nat.log2 (plainComplexity u) + (c_pair + c_cond) := by
    have := hc_pair u v; have := hc_cond v u; omega
  have := log2_le_of_le_add (hsel ▸ hc_len sel)
  have := log2_le_of_le_add ((hc_len u).trans (Nat.add_le_add_right hu_len c_len))
  omega

/-- Kolmogorov's selection-rule entropy-deficit bound (October 14, 1982 seminar note): there exist
uniform constants `c₁ c₀ : ℕ` such that if `x` has length `n ≥ 1` with plain complexity at least
$n H(m / n) / \ln 2 - \beta$ (where $m$ is the number of ones in `x`), and `sel` is a selection
mask of length `n` with `plainComplexity sel ≤ α` selecting $n_1$ bits (`1 ≤ n₁ < n`) and leaving
$n_2 = n - n_1$ non-selected bits, then the Shannon entropy deficit
$n H(m / n) / \ln 2 - \bigl(n_1 H(m_1 / n_1) / \ln 2 + n_2 H(m_2 / n_2) / \ln 2\bigr)$ is at most
$\alpha + \beta + c_1 \log_2(n + 2) + c_0$. -/
theorem binEntropy_deficit_selectSubword_le :
    ∃ c₁ c₀ : ℕ, ∀ (n α : ℕ) (β : ℝ) (sel x : List Bool),
      1 ≤ n → x.length = n → sel.length = n →
      1 ≤ sel.count true → sel.count true < n →
      plainComplexity sel ≤ α →
      (n : ℝ) * (Real.binEntropy ((x.count true : ℝ) / n) / Real.log 2) - β ≤
        (plainComplexity x : ℝ) →
        (n : ℝ) * (Real.binEntropy ((x.count true : ℝ) / n) / Real.log 2) -
          ((sel.count true : ℝ) *
              (Real.binEntropy (((selectSubword sel x).count true : ℝ) / sel.count true) /
                Real.log 2) +
            ((n - sel.count true : ℕ) : ℝ) *
              (Real.binEntropy
                (((rejectSubword sel x).count true : ℝ) / (n - sel.count true : ℕ)) /
                Real.log 2)) ≤
          (α : ℝ) + β + (c₁ : ℝ) * Real.logb 2 (n + 2) + (c₀ : ℝ) := by
  obtain ⟨r₁, r₀, hrec⟩ := plainComplexity_le_selectSubword_add_rejectSubword
  obtain ⟨e₁, e₀, hent⟩ := plainComplexity_le_binEntropy
  refine ⟨r₁ + 2 * e₁, r₀ + 2 * e₀,
    fun n α β sel x hn hx hsel hn₁_lo hn₁_hi hsel_α hx_compl ↦ ?_⟩
  set n₁ := sel.count true; set n₂ := n - n₁
  set u := selectSubword sel x; set v := rejectSubword sel x
  have hlen_eq : sel.length = x.length := hsel.trans hx.symm
  have hu_ent := hent n₁ hn₁_lo u (length_selectSubword hlen_eq)
  have hv_ent := hent n₂ (by omega) v (by rw [length_rejectSubword hlen_eq, hsel])
  have hlog_u : Real.logb 2 ((n₁ : ℝ) + 2) ≤ Real.logb 2 ((n : ℝ) + 2) :=
    Real.logb_le_logb_of_le one_lt_two (by positivity)
      (by have : (n₁ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn₁_hi.le
          linarith)
  have hlog_v : Real.logb 2 ((n₂ : ℝ) + 2) ≤ Real.logb 2 ((n : ℝ) + 2) :=
    Real.logb_le_logb_of_le one_lt_two (by positivity)
      (by have : (n₂ : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n n₁
          linarith)
  have hrec_nat : plainComplexity x ≤
      α + plainComplexity u + plainComplexity v + r₁ * Nat.log2 (n + 2) + r₀ := by
    have h := hrec n sel x hsel hx; dsimp only [u, v]; omega
  have hrec_real : (plainComplexity x : ℝ) ≤
      (α : ℝ) + (plainComplexity u : ℝ) + (plainComplexity v : ℝ) +
        (r₁ : ℝ) * (Nat.log2 (n + 2) : ℝ) + (r₀ : ℝ) := by exact_mod_cast hrec_nat
  have hlog_n2 : (Nat.log2 (n + 2) : ℝ) ≤ Real.logb 2 ((n : ℝ) + 2) := by
    simpa [Nat.cast_add, Nat.cast_ofNat] using nat_log2_le_logb (k := n + 2) (by omega)
  have hmul_r := mul_le_mul_of_nonneg_left hlog_n2 (Nat.cast_nonneg (α := ℝ) r₁)
  have hmul_u := mul_le_mul_of_nonneg_left hlog_u (Nat.cast_nonneg (α := ℝ) e₁)
  have hmul_v := mul_le_mul_of_nonneg_left hlog_v (Nat.cast_nonneg (α := ℝ) e₁)
  push_cast; linarith

private lemma concaveOn_binEntropy_add_two_sq :
    ConcaveOn ℝ (Set.Icc 0 1) (fun p ↦ Real.binEntropy p + 2 * p ^ 2) := by
  refine concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc 0 1)
    (f' := fun p ↦ Real.log (1 - p) - Real.log p + 4 * p)
    (f'' := fun p ↦ -1 / (p * (1 - p)) + 4)
    (Real.binEntropy_continuous.add (by fun_prop)).continuousOn ?_ ?_ ?_
  · intro p hp; rw [interior_Icc] at hp
    have hd₁ := Real.hasDerivAt_binEntropy hp.1.ne' hp.2.ne
    have hd₂ : HasDerivAt (fun x : ℝ ↦ 2 * x ^ 2) (2 * (2 * p ^ (2 - 1))) p :=
      (hasDerivAt_pow 2 p).const_mul (2 : ℝ)
    rw [show (2 : ℝ) * (2 * p ^ (2 - 1)) = 4 * p by ring] at hd₂
    exact (hd₁.add hd₂).hasDerivWithinAt
  · intro p hp; rw [interior_Icc] at hp
    have h1p : (1 : ℝ) - p ≠ 0 := sub_ne_zero.mpr hp.2.ne.symm
    have hd_log1 : HasDerivAt (fun x : ℝ ↦ Real.log (1 - x)) ((-1) / (1 - p)) p :=
      ((hasDerivAt_id p).const_sub (1 : ℝ)).log h1p
    have hd_log2 : HasDerivAt Real.log (1 / p) p := by
      simpa [one_div] using Real.hasDerivAt_log hp.1.ne'
    have hd_lin : HasDerivAt (fun x : ℝ ↦ 4 * x) 4 p := by
      simpa using (hasDerivAt_id p).const_mul (4 : ℝ)
    have hd_tot := (hd_log1.sub hd_log2).add hd_lin
    have heq : (-1) / (1 - p) - 1 / p + 4 = -1 / (p * (1 - p)) + 4 := by
      have hp0 : p ≠ 0 := hp.1.ne'; field_simp; ring
    rw [← heq]; exact hd_tot.hasDerivWithinAt
  · intro p hp; rw [interior_Icc] at hp
    have hprod_pos : 0 < p * (1 - p) := mul_pos hp.1 (sub_pos.mpr hp.2)
    have hdiv : 4 ≤ 1 / (p * (1 - p)) :=
      (le_div_iff₀ hprod_pos).mpr (by nlinarith [sq_nonneg (2 * p - 1)])
    rw [neg_div]; linarith

private lemma two_mul_weighted_sq_le_binEntropy_deficit {n n₁ m m₁ m₂ : ℕ}
    (hn : 1 ≤ n) (hn₁_lo : 1 ≤ n₁) (hn₁_hi : n₁ < n)
    (hm₁ : m₁ ≤ n₁) (hm₂ : m₂ ≤ n - n₁) (hm : m₁ + m₂ = m) :
    ((2 : ℝ) / Real.log 2) *
        ((n₁ : ℝ) * ((m₁ : ℝ) / n₁ - (m : ℝ) / n) ^ 2 +
          ((n - n₁ : ℕ) : ℝ) * ((m₂ : ℝ) / (n - n₁ : ℕ) - (m : ℝ) / n) ^ 2) ≤
      (n : ℝ) * (Real.binEntropy ((m : ℝ) / n) / Real.log 2) -
        ((n₁ : ℝ) * (Real.binEntropy ((m₁ : ℝ) / n₁) / Real.log 2) +
          ((n - n₁ : ℕ) : ℝ) *
            (Real.binEntropy ((m₂ : ℝ) / (n - n₁ : ℕ)) / Real.log 2)) := by
  set n₂ := n - n₁
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn₁_pos : (0 : ℝ) < n₁ := Nat.cast_pos.mpr hn₁_lo
  have hn₂_pos : (0 : ℝ) < n₂ := Nat.cast_pos.mpr (by omega)
  have hn_sum : (n₁ : ℝ) + (n₂ : ℝ) = (n : ℝ) := by
    dsimp only [n₂]; exact_mod_cast Nat.add_sub_of_le hn₁_hi.le
  set w₁ : ℝ := (n₁ : ℝ) / n; set w₂ : ℝ := (n₂ : ℝ) / n
  set p₁ : ℝ := (m₁ : ℝ) / n₁; set p₂ : ℝ := (m₂ : ℝ) / n₂; set p : ℝ := (m : ℝ) / n
  have hw_sum : w₁ + w₂ = 1 := by dsimp only [w₁, w₂]; rw [← add_div, hn_sum, div_self hn_pos.ne']
  have hp₁_mem : p₁ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (Nat.cast_nonneg _) hn₁_pos.le, (div_le_one hn₁_pos).mpr (by exact_mod_cast hm₁)⟩
  have hp₂_mem : p₂ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (Nat.cast_nonneg _) hn₂_pos.le, (div_le_one hn₂_pos).mpr (by exact_mod_cast hm₂)⟩
  have hp_conv : w₁ * p₁ + w₂ * p₂ = p := by
    dsimp only [w₁, w₂, p₁, p₂, p]
    have hm_real : (m₁ : ℝ) + (m₂ : ℝ) = (m : ℝ) := by exact_mod_cast hm
    field_simp [hn_pos.ne', hn₁_pos.ne', hn₂_pos.ne']; linarith
  have hw₁_nn : 0 ≤ w₁ := div_nonneg hn₁_pos.le hn_pos.le
  have hw₂_nn : 0 ≤ w₂ := div_nonneg hn₂_pos.le hn_pos.le
  have hconc := concaveOn_binEntropy_add_two_sq.2 hp₁_mem hp₂_mem hw₁_nn hw₂_nn hw_sum
  simp only [smul_eq_mul, hp_conv] at hconc
  have hn₁_eq : (n : ℝ) * w₁ = (n₁ : ℝ) := by dsimp only [w₁]; field_simp [hn_pos.ne']
  have hn₂_eq : (n : ℝ) * w₂ = (n₂ : ℝ) := by dsimp only [w₂]; field_simp [hn_pos.ne']
  have hw₂_eq : w₂ = 1 - w₁ := by linarith
  have hsq_id : (n₁ : ℝ) * (p₁ - p) ^ 2 + (n₂ : ℝ) * (p₂ - p) ^ 2 =
      (n : ℝ) * (w₁ * p₁ ^ 2 + w₂ * p₂ ^ 2 - p ^ 2) := by
    rw [← hn₁_eq, ← hn₂_eq, hw₂_eq, show p = w₁ * p₁ + (1 - w₁) * p₂ by rw [← hp_conv, hw₂_eq]]
    ring
  have hnat_ineq : 2 * ((n₁ : ℝ) * (p₁ - p) ^ 2 + (n₂ : ℝ) * (p₂ - p) ^ 2) ≤
      (n : ℝ) * Real.binEntropy p -
        ((n₁ : ℝ) * Real.binEntropy p₁ + (n₂ : ℝ) * Real.binEntropy p₂) := by
    have hmul_n := mul_le_mul_of_nonneg_left hconc hn_pos.le
    have hexp_l : (n : ℝ) * (w₁ * (Real.binEntropy p₁ + 2 * p₁ ^ 2) +
        w₂ * (Real.binEntropy p₂ + 2 * p₂ ^ 2)) =
      (n : ℝ) * w₁ * Real.binEntropy p₁ + (n : ℝ) * w₂ * Real.binEntropy p₂ +
        2 * ((n : ℝ) * (w₁ * p₁ ^ 2 + w₂ * p₂ ^ 2 - p ^ 2)) + 2 * (n : ℝ) * p ^ 2 := by ring
    have hexp_r : (n : ℝ) * (Real.binEntropy p + 2 * p ^ 2) =
        (n : ℝ) * Real.binEntropy p + 2 * (n : ℝ) * p ^ 2 := by ring
    rw [hexp_l, hexp_r, hn₁_eq, hn₂_eq, ← hsq_id] at hmul_n; linarith
  have hdiv := div_le_div_of_nonneg_right hnat_ineq (Real.log_pos one_lt_two).le
  calc ((2 : ℝ) / Real.log 2) * ((n₁ : ℝ) * (p₁ - p) ^ 2 + (n₂ : ℝ) * (p₂ - p) ^ 2)
      = (2 * ((n₁ : ℝ) * (p₁ - p) ^ 2 + (n₂ : ℝ) * (p₂ - p) ^ 2)) / Real.log 2 := by ring
    _ ≤ ((n : ℝ) * Real.binEntropy p -
          ((n₁ : ℝ) * Real.binEntropy p₁ + (n₂ : ℝ) * Real.binEntropy p₂)) / Real.log 2 := hdiv
    _ = (n : ℝ) * (Real.binEntropy p / Real.log 2) -
          ((n₁ : ℝ) * (Real.binEntropy p₁ / Real.log 2) +
            (n₂ : ℝ) * (Real.binEntropy p₂ / Real.log 2)) := by ring

/-- Quadratic frequency stability under simple selection rules (completing the convexity argument
of Kolmogorov's October 14, 1982 seminar note): under the hypotheses of
`Papers.«arxiv-2303.13185».binEntropy_deficit_selectSubword_le`, the weighted squared deviations
of the empirical one-frequencies $m_1 / n_1$ and $m_2 / n_2$ from $m / n$ satisfy
$(2 / \ln 2)\bigl(n_1(m_1/n_1 - m/n)^2 + n_2(m_2/n_2 - m/n)^2\bigr)
\le \alpha + \beta + c_1 \log_2(n + 2) + c_0$. -/
theorem sq_freq_selectSubword_le :
    ∃ c₁ c₀ : ℕ, ∀ (n α : ℕ) (β : ℝ) (sel x : List Bool),
      1 ≤ n → x.length = n → sel.length = n →
      1 ≤ sel.count true → sel.count true < n →
      plainComplexity sel ≤ α →
      (n : ℝ) * (Real.binEntropy ((x.count true : ℝ) / n) / Real.log 2) - β ≤
        (plainComplexity x : ℝ) →
        ((2 : ℝ) / Real.log 2) *
            ((sel.count true : ℝ) *
                (((selectSubword sel x).count true : ℝ) / sel.count true -
                  (x.count true : ℝ) / n) ^ 2 +
              ((n - sel.count true : ℕ) : ℝ) *
                (((rejectSubword sel x).count true : ℝ) / (n - sel.count true : ℕ) -
                  (x.count true : ℝ) / n) ^ 2) ≤
          (α : ℝ) + β + (c₁ : ℝ) * Real.logb 2 (n + 2) + (c₀ : ℝ) := by
  obtain ⟨c₁, c₀, hdef⟩ := binEntropy_deficit_selectSubword_le
  refine ⟨c₁, c₀, fun n α β sel x hn hx hsel hn₁_lo hn₁_hi hsel_α hx_compl ↦ ?_⟩
  have hlen_eq : sel.length = x.length := hsel.trans hx.symm
  have hm₁ : (selectSubword sel x).count true ≤ sel.count true := by
    rw [← length_selectSubword hlen_eq]; exact List.count_le_length
  have hm₂ : (rejectSubword sel x).count true ≤ n - sel.count true := by
    rw [← hsel, ← length_rejectSubword hlen_eq]; exact List.count_le_length
  exact (two_mul_weighted_sq_le_binEntropy_deficit hn hn₁_lo hn₁_hi hm₁ hm₂
    (count_selectSubword_add_count_rejectSubword hlen_eq true)).trans
    (hdef n α β sel x hn hx hsel hn₁_lo hn₁_hi hsel_α hx_compl)
end SelectionRuleStability

/-! ### 5. Kolmogorov–Levin Deficiency Decomposition and Two-Element Separation -/

section DeficiencyDecompositionAndSeparation
private def parseCondFirst (p : List Bool) : Option (List Bool × List Bool) :=
  match unpairStrings p with
  | none => none
  | some (b, rest) =>
    if ofBits b ≤ rest.length then some (rest.take (ofBits b), rest.drop (ofBits b)) else none
private lemma parseCondFirst_pairStrings (qx qS : List Bool) :
    parseCondFirst (pairStrings qx.length.bits (qx ++ qS)) = some (qx, qS) := by
  simp [parseCondFirst]
private lemma primrec_parseCondFirst : Primrec parseCondFirst := by
  have hsplit : Primrec₂ (fun (k : ℕ) (z : List Bool) ↦
      if k ≤ z.length then some (z.take k, z.drop k) else none) :=
    Primrec.ite (Primrec.nat_le.comp Primrec.fst (Primrec.list_length.comp Primrec.snd))
      (Primrec.option_some.comp (Primrec.pair Primrec.list_take Primrec.list_drop))
      (Primrec.const none)
  refine ((Primrec.option_bind₁
    (hsplit.comp (primrec_ofBits.comp Primrec.fst) Primrec.snd)).comp
    primrec_unpairStrings).of_eq fun p ↦ ?_
  simp only [parseCondFirst]; rcases unpairStrings p with _ | ⟨b, r⟩ <;> rfl

/-- Model-complexity-independent upper bound relating randomness deficiency and optimality
deficiency: there exist uniform constants `c₁ c₀ : ℕ` such that for every $n$-bit string `x` and
every finite set `S` containing `x` (regardless of $C(S)$),
$d(x \mid S) \le \delta(x \mid S) + c_1 \log_2(n + 2) + c_0$. -/
theorem randDeficiency_le_optDeficiency_add_log :
    ∃ c₁ c₀ : ℕ, ∀ n : ℕ, ∀ x : List Bool, x.length = n →
      ∀ S : Finset (List Bool), x ∈ S →
        randDeficiency x S ≤
          optDeficiency x S + (c₁ : ℝ) * Real.logb 2 (n + 2) + (c₀ : ℝ) := by
  let M : List Bool → List Bool →. List Bool :=
    fun p _ ↦ (Part.ofOption (parseCondFirst p)).bind fun q ↦
      (univPlainMachine q.2 []).bind fun u ↦ univPlainMachine q.1 u
  have hU := isPlainMachine_iff.mp isPlainMachine_univPlainMachine
  have hM : IsPlainMachine M := by
    have hparse : Partrec (fun pz : List Bool × List Bool ↦ Part.ofOption (parseCondFirst pz.1)) :=
      (primrec_parseCondFirst.comp Primrec.fst).to_comp.ofOption
    have hstep₁ :
        Partrec (fun a : (List Bool × List Bool) × (List Bool × List Bool) ↦
          univPlainMachine a.2.2 []) :=
      Partrec₂.comp hU (Computable.snd.comp Computable.snd) (Computable.const [])
    have hstep₂ :
        Partrec (fun b : ((List Bool × List Bool) × (List Bool × List Bool)) × List Bool ↦
          univPlainMachine b.1.2.1 b.2) :=
      Partrec₂.comp hU (Computable.fst.comp (Computable.snd.comp Computable.fst)) Computable.snd
    exact isPlainMachine_iff.mpr (Partrec.bind hparse (Partrec.bind hstep₁ hstep₂.to₂).to₂)
  obtain ⟨cM, hcM⟩ := plainComplexity_le_of_isPlainMachine hM
  obtain ⟨c_cond, hc_cond⟩ := plainComplexityCond_le_plainComplexity
  obtain ⟨c_len, hc_len⟩ := plainComplexity_le_length
  refine ⟨2, cM + 2 * (c_cond + c_len) + 3, fun n x hx S _ ↦ ?_⟩
  let qx := minPlainProg x (encodeFinset S)
  let qS := minPlainProg (encodeFinset S) []
  let p := pairStrings qx.length.bits (qx ++ qS)
  have hmem : x ∈ M p [] := by
    simp only [M, Part.mem_bind_iff, Part.mem_ofOption]
    exact ⟨(qx, qS), parseCondFirst_pairStrings qx qS, encodeFinset S,
      mem_univPlainMachine_minPlainProg (encodeFinset S) [],
      mem_univPlainMachine_minPlainProg x (encodeFinset S)⟩
  have hle_p := hcM p x hmem
  have hqx_le : plainComplexityCond x (encodeFinset S) ≤ n + (c_cond + c_len) := by
    have := hc_cond x (encodeFinset S); have := hc_len x; omega
  have := log2_le_of_le_add hqx_le
  have := length_bits_le_log2_add_one (plainComplexityCond x (encodeFinset S))
  have hnat : plainComplexity x ≤
      plainComplexitySet S + plainComplexityCond x (encodeFinset S) +
        2 * Nat.log2 (n + 2) + (cM + 2 * (c_cond + c_len) + 3) := by
    simp only [p, qx, qS, length_pairStrings, List.length_append, length_minPlainProg,
      plainComplexityCond_nil, ← plainComplexitySet_def] at hle_p; omega
  have hreal : (plainComplexity x : ℝ) ≤
      (plainComplexitySet S : ℝ) + (plainComplexityCond x (encodeFinset S) : ℝ) +
        2 * (Nat.log2 (n + 2) : ℝ) + ((cM + 2 * (c_cond + c_len) + 3 : ℕ) : ℝ) := by
    exact_mod_cast hnat
  have hlog_n2 : (Nat.log2 (n + 2) : ℝ) ≤ Real.logb 2 ((n : ℝ) + 2) := by
    simpa [Nat.cast_add, Nat.cast_ofNat] using nat_log2_le_logb (k := n + 2) (by omega)
  rw [randDeficiency_def, optDeficiency_def]; push_cast at hreal ⊢; linarith

/-- Two-sided Kolmogorov–Levin decomposition of optimality deficiency: there exist uniform
constants `c₁ c₀ : ℕ` such that whenever `x.length ≤ n`, `x ∈ S`, and `plainComplexitySet S ≤ n`,
$|\delta(x \mid S) - (d(x \mid S) + C(S \mid x))| \le c_1 \log_2(n + 2) + c_0$. -/
theorem abs_optDeficiency_sub_randDeficiency_add_cond :
    ∃ c₁ c₀ : ℕ, ∀ n : ℕ, ∀ x : List Bool, ∀ S : Finset (List Bool),
      x.length ≤ n → x ∈ S → plainComplexitySet S ≤ n →
        |optDeficiency x S -
            (randDeficiency x S + (plainComplexityCond (encodeFinset S) x : ℝ))| ≤
          (c₁ : ℝ) * Real.logb 2 (n + 2) + (c₀ : ℝ) := by
  obtain ⟨k₁, k₀, hmut⟩ := abs_sub_plainMutualInfo_le_log2
  obtain ⟨c_pair, hc_pair⟩ := plainComplexityPair_le_add_two_log2
  obtain ⟨c_cond, hc_cond⟩ := plainComplexityCond_le_plainComplexity
  obtain ⟨c_len, hc_len⟩ := plainComplexity_le_length
  refine ⟨k₁, k₀ + k₁ * (3 * c_len + c_pair + c_cond + 4), fun n x S hxlen _ hS ↦ ?_⟩
  set u := encodeFinset S
  have hx_compl : plainComplexity x ≤ n + c_len :=
    (hc_len x).trans (Nat.add_le_add_right hxlen c_len)
  have hlog_x : Nat.log2 (plainComplexity x) ≤ n + c_len := by
    rw [Nat.log2_eq_log_two]; exact (Nat.log_le_self 2 _).trans hx_compl
  have hpair_le : plainComplexityPair x u + 2 ≤ 4 * (n + 2) + (3 * c_len + c_pair + c_cond) := by
    have hp := hc_pair x u; have hc := hc_cond u x; rw [← plainComplexitySet_def] at hc; omega
  have hlog_pair : Nat.log2 (plainComplexityPair x u + 2) ≤
      Nat.log2 (n + 2) + (3 * c_len + c_pair + c_cond + 4) := by
    have h1 : plainComplexityPair x u + 2 <
        2 ^ (Nat.log2 (n + 2) + (3 * c_len + c_pair + c_cond + 4) + 1) := by
      have hn_pow : n + 3 ≤ 2 ^ (Nat.log2 (n + 2) + 1) := Nat.lt_log2_self
      have hc_pow : 3 * c_len + c_pair + c_cond + 1 ≤
          2 ^ (3 * c_len + c_pair + c_cond + 2) := by
        have := @Nat.lt_two_pow_self (3 * c_len + c_pair + c_cond + 2); omega
      have hexp : 2 ^ (Nat.log2 (n + 2) + (3 * c_len + c_pair + c_cond + 4) + 1) =
          4 * 2 ^ (Nat.log2 (n + 2) + 1) * 2 ^ (3 * c_len + c_pair + c_cond + 2) := by
        have hsum : Nat.log2 (n + 2) + (3 * c_len + c_pair + c_cond + 4) + 1 =
            2 + (Nat.log2 (n + 2) + 1) + (3 * c_len + c_pair + c_cond + 2) := by omega
        rw [hsum, Nat.pow_add, Nat.pow_add]
      rw [hexp]; nlinarith
    exact Nat.le_of_lt_succ ((Nat.log2_lt (by omega)).mpr h1)
  have hmut_S := hmut x u
  rw [plainMutualInfo_def, plainMutualInfo_def, ← plainComplexitySet_def] at hmut_S
  have hid : optDeficiency x S - (randDeficiency x S + (plainComplexityCond u x : ℝ)) =
      (((plainComplexitySet S : ℤ) - (plainComplexityCond u x : ℤ) -
        ((plainComplexity x : ℤ) - (plainComplexityCond x u : ℤ)) : ℤ) : ℝ) := by
    rw [optDeficiency_def, randDeficiency_def]; push_cast; ring
  have habs_int : |((plainComplexitySet S : ℤ) - (plainComplexityCond u x : ℤ) -
        ((plainComplexity x : ℤ) - (plainComplexityCond x u : ℤ)))| ≤
      (k₁ : ℤ) * (Nat.log2 (n + 2) : ℤ) +
        ((k₀ + k₁ * (3 * c_len + c_pair + c_cond + 4) : ℕ) : ℤ) := by
    have hcast : (Nat.log2 (plainComplexityPair x u + 2) : ℤ) ≤
        (Nat.log2 (n + 2) : ℤ) + ((3 * c_len + c_pair + c_cond + 4 : ℕ) : ℤ) := by
      exact_mod_cast hlog_pair
    refine hmut_S.trans ?_; push_cast at hcast ⊢; nlinarith
  have hcast_real : (|((plainComplexitySet S : ℤ) - (plainComplexityCond u x : ℤ) -
        ((plainComplexity x : ℤ) - (plainComplexityCond x u : ℤ)))| : ℝ) ≤
      (((k₁ : ℤ) * (Nat.log2 (n + 2) : ℤ) +
        ((k₀ + k₁ * (3 * c_len + c_pair + c_cond + 4) : ℕ) : ℤ) : ℤ) : ℝ) := by
    exact_mod_cast habs_int
  have hlog_n2 : (Nat.log2 (n + 2) : ℝ) ≤ Real.logb 2 ((n : ℝ) + 2) := by
    simpa [Nat.cast_add, Nat.cast_ofNat] using nat_log2_le_logb (k := n + 2) (by omega)
  have hmul_k := mul_le_mul_of_nonneg_left hlog_n2 (Nat.cast_nonneg (α := ℝ) k₁)
  rw [hid, ← Int.cast_abs]; push_cast at hcast_real ⊢; linarith

/-- Gács–Tromp–Vitányi two-element separation between randomness deficiency and optimality
deficiency: there exists a uniform constant `c : ℕ` such that for every `n ≥ 1` there exist
distinct $n$-bit strings `x` and `y` whose two-element model `S = {x, y}` has bounded randomness
deficiency `|randDeficiency x {x, y}| ≤ c` yet linear optimality deficiency
`n - c ≤ optDeficiency x {x, y}`. -/
theorem exists_pair_model_deficiency_separation :
    ∃ c : ℕ, ∀ n : ℕ, 1 ≤ n →
      ∃ x y : List Bool,
        x.length = n ∧ y.length = n ∧ x ≠ y ∧
          |randDeficiency x ({x, y} : Finset (List Bool))| ≤ (c : ℝ) ∧
          (n : ℝ) - (c : ℝ) ≤ optDeficiency x ({x, y} : Finset (List Bool)) := by
  have hL : Primrec (fun w : List Bool ↦ (decodeSortedList w).getD []) :=
    Primrec.option_getD.comp primrec_decodeSortedList (Primrec.const ([] : List (List Bool)))
  have hf₀ : Computable (fun w : List Bool ↦
      ((decodeSortedList w).getD []).getD 0 [] ++ ((decodeSortedList w).getD []).getD 1 []) :=
    (Primrec.list_append.comp ((Primrec.list_getD ([] : List Bool)).comp hL (Primrec.const 0))
      ((Primrec.list_getD ([] : List Bool)).comp hL (Primrec.const 1))).to_comp
  have hf₁ : Computable (fun w : List Bool ↦
      ((decodeSortedList w).getD []).getD 1 [] ++ ((decodeSortedList w).getD []).getD 0 []) :=
    (Primrec.list_append.comp ((Primrec.list_getD ([] : List Bool)).comp hL (Primrec.const 1))
      ((Primrec.list_getD ([] : List Bool)).comp hL (Primrec.const 0))).to_comp
  obtain ⟨c₀, hc₀⟩ := plainComplexity_map_le hf₀
  obtain ⟨c₁, hc₁⟩ := plainComplexity_map_le hf₁
  obtain ⟨c_dup_map, hc_dup_map⟩ :=
    plainComplexity_map_le (Primrec.list_append.comp Primrec.id Primrec.id).to_comp
  obtain ⟨c_len, hc_len⟩ := plainComplexity_le_length
  obtain ⟨c_idx, hc_idx⟩ := plainComplexityCond_le_clog_card
  let c_dup := c_dup_map + c_len; let c_pair := max c₀ c₁
  let C := max c_idx (max (c_pair + c_len) (2 * c_dup + c_len))
  refine ⟨C, fun n hn ↦ ?_⟩
  have hrand_bound : ∀ {u v : List Bool}, u ≠ v →
      |randDeficiency u ({u, v} : Finset (List Bool))| ≤ (C : ℝ) := fun {u v} huv ↦ by
    have hcard : ({u, v} : Finset (List Bool)).card = 2 := Finset.card_pair huv
    have hpos := plainComplexityCond_pos u (encodeFinset ({u, v} : Finset (List Bool)))
    have hub := hc_idx ({u, v} : Finset (List Bool)) u (Finset.mem_insert_self u {v})
    rw [hcard, show Nat.clog 2 2 = 1 by decide] at hub
    have hlo_real : (1 : ℝ) ≤
        (plainComplexityCond u (encodeFinset ({u, v} : Finset (List Bool))) : ℝ) := by
      exact_mod_cast hpos
    have hhi_real : (plainComplexityCond u (encodeFinset ({u, v} : Finset (List Bool))) : ℝ) ≤
        1 + (c_idx : ℝ) := by exact_mod_cast hub
    have hc_le : (c_idx : ℝ) ≤ (C : ℝ) := by exact_mod_cast le_max_left c_idx _
    rw [randDeficiency_def, hcard, Nat.cast_ofNat, Real.logb_self_eq_one one_lt_two, abs_le]
    exact ⟨by linarith, by linarith⟩
  by_cases hn_small : n ≤ c_dup
  · let x := List.replicate n false; let y := List.replicate n true
    have hxy : x ≠ y := fun heq ↦ by
      have hpos : 0 < n := hn
      have hget := congr_arg (fun l : List Bool ↦ l[0]?) heq
      simp [x, y, hpos] at hget
    refine ⟨x, y, List.length_replicate, List.length_replicate, hxy, hrand_bound hxy, ?_⟩
    have hcard : ({x, y} : Finset (List Bool)).card = 2 := Finset.card_pair hxy
    have hx_real : (plainComplexity x : ℝ) ≤ (n : ℝ) + (c_len : ℝ) := by
      exact_mod_cast (by simpa [x] using hc_len x : plainComplexity x ≤ n + c_len)
    have hS_nn : (0 : ℝ) ≤ (plainComplexitySet ({x, y} : Finset (List Bool)) : ℝ) :=
      Nat.cast_nonneg _
    have hn_real : (n : ℝ) ≤ (c_dup : ℝ) := by exact_mod_cast hn_small
    have hc_le : (2 * (c_dup : ℝ) + (c_len : ℝ)) ≤ (C : ℝ) := by
      exact_mod_cast (le_max_right (c_pair + c_len) (2 * c_dup + c_len)).trans
        (le_max_right c_idx _)
    rw [optDeficiency_def, hcard, Nat.cast_ofNat, Real.logb_self_eq_one one_lt_two]; linarith
  · push Not at hn_small
    obtain ⟨z, hz_len, hz_compl⟩ := exists_length_eq_and_le_plainComplexity (2 * n)
    let x := z.take n; let y := z.drop n
    have hx_len : x.length = n := List.length_take_of_le (by omega)
    have hy_len : y.length = n := by simp [y, hz_len]; omega
    have hxy_app : x ++ y = z := List.take_append_drop n z
    have hxy : x ≠ y := fun heq ↦ by
      have hzz : x ++ x = z := heq ▸ hxy_app
      have h1 := hc_dup_map x; dsimp only [id_eq] at h1; rw [hzz] at h1
      have h2 := hc_len x; rw [hx_len] at h2
      dsimp only [c_dup] at hn_small; omega
    refine ⟨x, y, hx_len, hy_len, hxy, hrand_bound hxy, ?_⟩
    set S : Finset (List Bool) := {x, y}
    have hcard : S.card = 2 := Finset.card_pair hxy
    have hL_len : (finsetSortedList S).length = 2 := (length_finsetSortedList S).trans hcard
    rcases L_eq : finsetSortedList S with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
    · simp [L_eq] at hL_len
    · simp [L_eq] at hL_len
    · have hx_ab : x = a ∨ x = b := by
        have h := mem_finsetSortedList.mpr (Finset.mem_insert_self x {y})
        rwa [L_eq, List.mem_cons, List.mem_singleton] at h
      have hy_ab : y = a ∨ y = b := by
        have h : y ∈ finsetSortedList S := mem_finsetSortedList.mpr (by simp [S])
        rwa [L_eq, List.mem_cons, List.mem_singleton] at h
      have hdec : (decodeSortedList (encodeFinset S)).getD [] = [a, b] := by
        rw [encodeFinset_def, decodeSortedList_encodeSortedList (pairwise_lt_finsetSortedList S),
          Option.getD_some, L_eq]
      have hS_lb : 2 * n ≤ plainComplexitySet S + c_pair := by
        rcases hx_ab with hxa | hxb <;> rcases hy_ab with hya | hyb
        · exact absurd (hxa.trans hya.symm) hxy
        · have h := hc₀ (encodeFinset S)
          simp only [hdec, List.getD_cons_zero, List.getD_cons_succ, ← hxa, ← hyb, hxy_app,
            ← plainComplexitySet_def] at h
          have := le_max_left c₀ c₁; dsimp only [c_pair]; omega
        · have h := hc₁ (encodeFinset S)
          simp only [hdec, List.getD_cons_zero, List.getD_cons_succ, ← hxb, ← hya, hxy_app,
            ← plainComplexitySet_def] at h
          have := le_max_right c₀ c₁; dsimp only [c_pair]; omega
        · exact absurd (hxb.trans hyb.symm) hxy
      have hS_real : 2 * (n : ℝ) ≤ (plainComplexitySet S : ℝ) + (c_pair : ℝ) := by
        exact_mod_cast hS_lb
      have hx_real : (plainComplexity x : ℝ) ≤ (n : ℝ) + (c_len : ℝ) := by
        exact_mod_cast (hx_len ▸ hc_len x)
      have hc_le : (c_pair : ℝ) + (c_len : ℝ) ≤ (C : ℝ) := by
        exact_mod_cast (le_max_left (c_pair + c_len) (2 * c_dup + c_len)).trans
          (le_max_right c_idx _)
      rw [optDeficiency_def, hcard, Nat.cast_ofNat, Real.logb_self_eq_one one_lt_two]; linarith
    · simp [L_eq] at hL_len
end DeficiencyDecompositionAndSeparation

end Papers.arxiv_2303_13185

end
