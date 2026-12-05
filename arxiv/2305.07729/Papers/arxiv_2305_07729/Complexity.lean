module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Suat Evren, "Social Surplus Maximization in
   Sponsored Search Auctions Requires Communication", arXiv:2305.07729 (v1),
   https://arxiv.org/abs/2305.07729v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_07729.Model

/-!
# Communication Complexity of the Permutation Problem and OSSI

This module formalizes Section 3 of Suat Evren, "Social Surplus Maximization in Sponsored Search
Auctions Requires Communication" (`arXiv:2305.07729v1`, `main.tex`),
under standard Lean axioms:

1. **Fooling set and exact complexity of PP**: diagonal monotone fooling sets `ppFoolingSet` and
   `ppBitFoolingSet` of cardinality $\binom{2^m + n - 1}{n}$, yielding the exact deterministic
   one-party-output communication complexity
   $D(\mathrm{PP}) = \lceil \log_2 \binom{2^m + n - 1}{n} \rceil$ for both `ppFun` and `ppBitFun`.
2. **Reduction from PP to OSSI**: the sum-of-squares message `sumSq` / `ppReductionMsg` and
   reduction maps `ppReductionWebsiteInput` and `ppReductionBidderInput`, proving completeness,
   soundness via the nonnegativity of $\sum_i (a_i^* - b_i^*)^2$, and the additive protocol
   composition inequality
   $\lceil \log_2 \binom{2^m + n - 1}{n} \rceil \le D(\mathrm{OSSI}) + 2m + \lceil \log_2 n \rceil$.
3. **Main upper and lower bounds for OSSI**: the sharp upper bound
   $D(\mathrm{OSSI}) \le \lceil \log_2 \binom{2^m + n - 1}{n} \rceil$, direct bid-transmission
   bound $D(\mathrm{OSSI}) \le mn$, the formal lower bound
   $\log_2 \binom{2^m + n - 1}{n} - 2m \log_2 n \le D(\mathrm{OSSI})$ across all $m, n > 0$,
   explicit $mn - (n + 2m)\log_2 n$ bounds, and the asymptotic $\Theta(mn)$ regime
   $\frac{1}{4}mn \le D(\mathrm{OSSI}) \le mn$ for $n \ge 16$ and $2^m \ge n^4$.
4. **Non-vacuity and compiled-source discrepancy witnesses**: concrete non-vacuity check on
   $(m, n) = (2, 3)$ and Lean counterexamples for the three boundary/rounding discrepancies in
   `arXiv:2305.07729v1`.

## Main declarations

- `ppFoolingSet`, `card_ppFoolingSet`, `isFoolingSet_ppFoolingSet`, `ppBitFoolingSet`,
  `card_ppBitFoolingSet`, `isFoolingSet_ppBitFoolingSet`: fooling sets for PP.
- `privateOutputComplexity_ppFun_le`, `clog_choose_le_privateOutputComplexity_ppFun`,
  `privateOutputComplexity_ppFun_eq`, `privateOutputComplexity_ppBitFun_eq`,
  `logb_choose_le_privateOutputComplexity_ppFun`,
  `privateOutputComplexity_ppFun_eq_logb_of_eq_two_pow`: exact deterministic communication
  complexity of PP.
- `sumSq`, `sumSq_descendingSort`, `sumSq_le_n_mul_pred_sq`, `sumSq_lt_n_mul_two_pow`,
  `ppReductionMsg`, `ppReductionWebsiteInput`, `ppReductionBidderInput`, `reduction_completeness`,
  `reduction_soundness`, `ossiFun_ppReduction_eq_ppFun`,
  `privateOutputComplexity_ppFun_le_ossiFun_add_clog`, `clog_choose_le_ossiFun_add_clog`,
  `clog_choose_le_ossiFun_add_two_mul_add_clog`: PP-to-OSSI reduction and composition bound.
- `privateOutputComplexity_ossiFun_le_clog`, `privateOutputComplexity_ossiUnsortedFun_le_clog`,
  `privateOutputComplexity_ossiFun_le_mul`, `formal_main_lower_bound`,
  `formal_main_lower_bound_unsorted`, `two_pow_mul_le_pow_mul_choose`,
  `ossi_complexity_explicit_bounds`, `ossi_complexity_theta_mn`: main upper, lower, and
  $\Theta(mn)$ complexity theorems for OSSI.
- `nonVacuity_ossi_pp_two_three`, `erratum_pp_missing_ceiling`,
  `erratum_ossi_upper_bound_missing_ceiling`, `erratum_bit_length_at_one`: non-vacuity and
  source-errata witnesses.

## Source correspondence

From `main.tex` (`arXiv:2305.07729v1`):
- Section 3.1:
  `ppFoolingSet`, `card_ppFoolingSet`, `isFoolingSet_ppFoolingSet`, `ppBitFoolingSet`,
  `privateOutputComplexity_ppFun_eq`, `privateOutputComplexity_ppBitFun_eq`,
  `logb_choose_le_privateOutputComplexity_ppFun`,
  `privateOutputComplexity_ppFun_eq_logb_of_eq_two_pow`.
- Section 3.2: `sumSq`, `ppReductionMsg`,
  `ppReductionWebsiteInput`, `ppReductionBidderInput`, `reduction_completeness`,
  `reduction_soundness`, `ossiFun_ppReduction_eq_ppFun`,
  `privateOutputComplexity_ppFun_le_ossiFun_add_clog`, `clog_choose_le_ossiFun_add_clog`,
  `clog_choose_le_ossiFun_add_two_mul_add_clog`.
- Section 3 & Section 1:
  `privateOutputComplexity_ossiFun_le_clog`, `privateOutputComplexity_ossiUnsortedFun_le_clog`,
  `privateOutputComplexity_ossiFun_le_mul`, `formal_main_lower_bound`,
  `formal_main_lower_bound_unsorted`, `two_pow_mul_le_pow_mul_choose`,
  `ossi_complexity_explicit_bounds`, `ossi_complexity_theta_mn`.

## Formalization Notes

In `main.tex` (`arXiv:2305.07729v1`):
1. Missing ceiling in `C(PP) = \log_2 \binom{2^m + n - 1}{n}`: deterministic bit complexity is
an integer
   $\lceil \log_2 \binom{2^m + n - 1}{n} \rceil$; at $(m, n) = (1, 2)$, $C(\mathrm{PP}) = 2 >
   \log_2 3$ (`erratum_pp_missing_ceiling`).
2. Missing ceiling in the upper bound `C(OSSI) \le \log_2 \binom{2^m + n - 1}{n}`: at $(m, n) =
(1, 2)$, an explicit 3-element fooling set gives
   $C(\mathrm{OSSI}) = 2 > \log_2 3$ (`erratum_ossi_upper_bound_missing_ceiling`).
3. Bit-length formula $2m \log_2 n$ for `sumSq` and $mn + 2m \log_2 n$ for website inputs at
   $n = 1$: at $(m, n) = (1, 1)$, $2m \log_2 n = 0$, whereas `sumSq` takes two distinct values in
   $\{0, 1\}$ and $|\mathrm{OSSIWebsiteInput}\,1\,1| = 8 > 2^1$ (`erratum_bit_length_at_one`).
-/

@[expose] public section

namespace Papers.arxiv_2305_07729

/-! ### Fooling Sets and Exact Complexity for the Permutation Problem -/

section PPComplexity

/-- Diagonal fooling set for `ppFun m n` consisting of all `(f, f)` with `f : Fin n → Fin (2 ^ m)`
monotone. -/
def ppFoolingSet (m n : ℕ) : Finset ((Fin n → Fin (2 ^ m)) × (Fin n → Fin (2 ^ m))) :=
  Finset.univ.image fun f : { f : Fin n → Fin (2 ^ m) // Monotone f } ↦ (f.1, f.1)

/-- Definitional equality unfolding `ppFoolingSet`. -/
lemma ppFoolingSet_def (m n : ℕ) :
    ppFoolingSet m n =
      Finset.univ.image fun f : { f : Fin n → Fin (2 ^ m) // Monotone f } ↦ (f.1, f.1) :=
  rfl

/-- Membership characterization for `ppFoolingSet`. -/
@[simp, grind =] lemma mem_ppFoolingSet {m n : ℕ}
    {p : (Fin n → Fin (2 ^ m)) × (Fin n → Fin (2 ^ m))} :
    p ∈ ppFoolingSet m n ↔ p.1 = p.2 ∧ Monotone p.1 := by
  rw [ppFoolingSet_def, Finset.mem_image]
  constructor
  · rintro ⟨f, -, rfl⟩
    exact ⟨rfl, f.2⟩
  · rintro ⟨heq, hm⟩
    refine ⟨⟨p.1, hm⟩, Finset.mem_univ _, ?_⟩
    exact Prod.ext rfl heq

/-- Cardinality of `ppFoolingSet m n` is the stars-and-bars count `\binom{2^m + n - 1}{n}`. -/
theorem card_ppFoolingSet (m n : ℕ) :
    (ppFoolingSet m n).card = (2 ^ m + n - 1).choose n := by
  have hinj : Function.Injective
      (fun f : { f : Fin n → Fin (2 ^ m) // Monotone f } ↦ (f.1, f.1)) :=
    fun _ _ h ↦ Subtype.ext (Prod.mk.inj h).1
  rw [ppFoolingSet_def, Finset.card_image_of_injective _ hinj, Finset.card_univ,
    Tuple.card_monotone_fin_eq_choose]

/-- `ppFoolingSet m n` is a fooling set for `ppFun m n` with witness value `true`. -/
theorem isFoolingSet_ppFoolingSet (m n : ℕ) :
    CommunicationComplexity.IsFoolingSet (ppFun m n)
      (ppFoolingSet m n : Set ((Fin n → Fin (2 ^ m)) × (Fin n → Fin (2 ^ m)))) := by
  rw [CommunicationComplexity.isFoolingSet_iff]
  refine ⟨true, fun p hp ↦ ?_, fun p₁ hp₁ p₂ hp₂ hne ↦ ?_⟩
  · rw [Finset.mem_coe, mem_ppFoolingSet] at hp
    rw [ppFun_eq_true_iff]
    exact ⟨Equiv.refl (Fin n), hp.1⟩
  · rw [Finset.mem_coe, mem_ppFoolingSet] at hp₁ hp₂
    left
    intro htrue
    rw [← hp₂.1] at htrue
    have heq := (ppFun_monotone_eq_true_iff ⟨p₁.1, hp₁.2⟩ ⟨p₂.1, hp₂.2⟩).mp htrue
    have hp12 : p₁.1 = p₂.1 := congrArg Subtype.val heq
    exact hne (Prod.ext hp12 (hp₁.1.symm.trans (hp12.trans hp₂.1)))

/-- Bit-string version of `ppFoolingSet m n` on `(Fin (m * n) → Bool) × (Fin (m * n) → Bool)`
obtained via `(bitStringEquivTuple m n).symm`. -/
def ppBitFoolingSet (m n : ℕ) : Finset ((Fin (m * n) → Bool) × (Fin (m * n) → Bool)) :=
  (ppFoolingSet m n).image
    (Prod.map (bitStringEquivTuple m n).symm (bitStringEquivTuple m n).symm)

/-- Definitional equality unfolding `ppBitFoolingSet`. -/
lemma ppBitFoolingSet_def (m n : ℕ) :
    ppBitFoolingSet m n =
      (ppFoolingSet m n).image
        (Prod.map (bitStringEquivTuple m n).symm (bitStringEquivTuple m n).symm) :=
  rfl

/-- Membership characterization for `ppBitFoolingSet`. -/
@[simp, grind =] lemma mem_ppBitFoolingSet {m n : ℕ}
    {p : (Fin (m * n) → Bool) × (Fin (m * n) → Bool)} :
    p ∈ ppBitFoolingSet m n ↔
      (bitStringEquivTuple m n p.1, bitStringEquivTuple m n p.2) ∈ ppFoolingSet m n := by
  rw [ppBitFoolingSet_def, Finset.mem_image]
  constructor
  · rintro ⟨q, hq, rfl⟩
    simpa using hq
  · intro hp
    refine ⟨(bitStringEquivTuple m n p.1, bitStringEquivTuple m n p.2), hp, ?_⟩
    exact Prod.ext ((bitStringEquivTuple m n).symm_apply_apply p.1)
      ((bitStringEquivTuple m n).symm_apply_apply p.2)

/-- Cardinality of `ppBitFoolingSet m n` is `\binom{2^m + n - 1}{n}`. -/
theorem card_ppBitFoolingSet (m n : ℕ) :
    (ppBitFoolingSet m n).card = (2 ^ m + n - 1).choose n := by
  have hinj : Function.Injective
      (Prod.map (bitStringEquivTuple m n).symm (bitStringEquivTuple m n).symm) :=
    (bitStringEquivTuple m n).symm.injective.prodMap (bitStringEquivTuple m n).symm.injective
  rw [ppBitFoolingSet_def, Finset.card_image_of_injective _ hinj, card_ppFoolingSet]

/-- `ppBitFoolingSet m n` is a fooling set for `ppBitFun m n`. -/
theorem isFoolingSet_ppBitFoolingSet (m n : ℕ) :
    CommunicationComplexity.IsFoolingSet (ppBitFun m n)
      (ppBitFoolingSet m n : Set ((Fin (m * n) → Bool) × (Fin (m * n) → Bool))) := by
  obtain ⟨z₀, hval, hsep⟩ :=
    CommunicationComplexity.isFoolingSet_iff.mp (isFoolingSet_ppFoolingSet m n)
  rw [CommunicationComplexity.isFoolingSet_iff]
  refine ⟨z₀, fun p hp ↦ ?_, fun p₁ hp₁ p₂ hp₂ hne ↦ ?_⟩
  · rw [Finset.mem_coe, mem_ppBitFoolingSet] at hp
    rw [ppBitFun_apply]
    exact hval _ hp
  · rw [Finset.mem_coe, mem_ppBitFoolingSet] at hp₁ hp₂
    have hne' :
        (bitStringEquivTuple m n p₁.1, bitStringEquivTuple m n p₁.2) ≠
          (bitStringEquivTuple m n p₂.1, bitStringEquivTuple m n p₂.2) := by
      intro heq
      exact hne (Prod.ext ((bitStringEquivTuple m n).injective (Prod.mk.inj heq).1)
        ((bitStringEquivTuple m n).injective (Prod.mk.inj heq).2))
    simpa [ppBitFun_apply] using hsep _ hp₁ _ hp₂ hne'

/-- Upper bound on the deterministic complexity of `ppFun m n`: Bob sends the canonical descending
rearrangement `Tuple.descendingSort y`, costing `Nat.clog 2 ((2 ^ m + n - 1).choose n)` bits. -/
theorem privateOutputComplexity_ppFun_le (m n : ℕ) :
    CommunicationComplexity.privateOutputComplexity (ppFun m n) ≤
      Nat.clog 2 ((2 ^ m + n - 1).choose n) := by
  let msg : (Fin n → Fin (2 ^ m)) → { f : Fin n → Fin (2 ^ m) // Antitone f } :=
    fun y ↦ ⟨Tuple.descendingSort y, Tuple.antitone_descendingSort y⟩
  let dec : (Fin n → Fin (2 ^ m)) × { f : Fin n → Fin (2 ^ m) // Antitone f } → Bool :=
    fun p ↦ decide (Tuple.descendingSort p.1 = p.2.1)
  have hle := CommunicationComplexity.privateOutputComplexity_le_clog_of_factor_right msg dec
    fun x y ↦ ppFun_eq_decide_descendingSort_eq m n x y
  rwa [Tuple.card_antitone_fin_eq_choose] at hle

/-- Fooling-set ceiling-logarithm lower bound for `ppFun m n`. -/
theorem clog_choose_le_privateOutputComplexity_ppFun (m n : ℕ) :
    Nat.clog 2 ((2 ^ m + n - 1).choose n) ≤
      CommunicationComplexity.privateOutputComplexity (ppFun m n) := by
  rw [← card_ppFoolingSet m n]
  exact foolingSet_clog_le_complexity (isFoolingSet_ppFoolingSet m n)

/-- Exact deterministic one-party-output complexity of `ppFun m n` in ceiling-logarithm form. -/
theorem privateOutputComplexity_ppFun_eq (m n : ℕ) :
    CommunicationComplexity.privateOutputComplexity (ppFun m n) =
      Nat.clog 2 ((2 ^ m + n - 1).choose n) :=
  le_antisymm (privateOutputComplexity_ppFun_le m n)
    (clog_choose_le_privateOutputComplexity_ppFun m n)

/-- Exact deterministic one-party-output complexity of the bit-string Permutation Problem
`ppBitFun m n`. -/
theorem privateOutputComplexity_ppBitFun_eq (m n : ℕ) :
    CommunicationComplexity.privateOutputComplexity (ppBitFun m n) =
      Nat.clog 2 ((2 ^ m + n - 1).choose n) := by
  rw [privateOutputComplexity_ppBitFun_eq_ppFun, privateOutputComplexity_ppFun_eq]

/-- Fooling-set real-logarithm lower bound for `ppFun m n`. -/
theorem logb_choose_le_privateOutputComplexity_ppFun (m n : ℕ) :
    Real.logb 2 (((2 ^ m + n - 1).choose n : ℕ) : ℝ) ≤
      (CommunicationComplexity.privateOutputComplexity (ppFun m n) : ℝ) := by
  rw [← card_ppFoolingSet m n]
  exact foolingSet_logb_le_complexity (isFoolingSet_ppFoolingSet m n)

/-- When `\binom{2^m + n - 1}{n}` is an exact power of two, the deterministic complexity of
`ppFun m n` equals the unrounded real base-2 logarithm. -/
theorem privateOutputComplexity_ppFun_eq_logb_of_eq_two_pow {m n k : ℕ}
    (hpow : (2 ^ m + n - 1).choose n = 2 ^ k) :
    (CommunicationComplexity.privateOutputComplexity (ppFun m n) : ℝ) =
      Real.logb 2 (((2 ^ m + n - 1).choose n : ℕ) : ℝ) := by
  rw [privateOutputComplexity_ppFun_eq, hpow, Nat.clog_pow 2 k (by decide : 1 < 2)]
  push_cast
  rw [← Real.rpow_natCast, Real.logb_rpow (by norm_num) (by norm_num)]

end PPComplexity

/-! ### Reduction from the Permutation Problem to OSSI -/

section Reduction

/-- Sum of squares `\sum_i x_i^2` of an `n`-tuple `x : Fin n → Fin (2 ^ m)` as a natural number. -/
def sumSq {m n : ℕ} (x : Fin n → Fin (2 ^ m)) : ℕ :=
  ∑ i : Fin n, (x i : ℕ) ^ 2

/-- Function-level definitional equality unfolding `sumSq`. -/
lemma sumSq_def (m n : ℕ) :
    (sumSq : (Fin n → Fin (2 ^ m)) → ℕ) = fun x ↦ ∑ i : Fin n, (x i : ℕ) ^ 2 :=
  rfl

/-- Evaluation formula for `sumSq`. -/
@[simp, grind =] lemma sumSq_apply {m n : ℕ} (x : Fin n → Fin (2 ^ m)) :
    sumSq x = ∑ i : Fin n, (x i : ℕ) ^ 2 :=
  rfl

/-- Descending rearrangement preserves the sum of squares `sumSq`. -/
theorem sumSq_descendingSort {m n : ℕ} (x : Fin n → Fin (2 ^ m)) :
    sumSq (Tuple.descendingSort x) = sumSq x := by
  simp only [sumSq_apply]
  exact Tuple.sum_comp_descendingSort x (fun a : Fin (2 ^ m) ↦ (a : ℕ) ^ 2)

/-- Uniform upper bound `sumSq x ≤ n * (2 ^ m - 1) ^ 2` for `x : Fin n → Fin (2 ^ m)`. -/
theorem sumSq_le_n_mul_pred_sq {m n : ℕ} (x : Fin n → Fin (2 ^ m)) :
    sumSq x ≤ n * (2 ^ m - 1) ^ 2 := by
  calc
    sumSq x = ∑ i : Fin n, (x i : ℕ) ^ 2 := rfl
    _ ≤ ∑ _i : Fin n, (2 ^ m - 1) ^ 2 := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      exact Nat.pow_le_pow_left (Nat.le_pred_of_lt (x i).isLt) 2
    _ = n * (2 ^ m - 1) ^ 2 := by simp

/-- Strict upper bound `sumSq x < n * 2 ^ (2 * m)` for `n > 0`. -/
theorem sumSq_lt_n_mul_two_pow {m n : ℕ} (hn : 0 < n) (x : Fin n → Fin (2 ^ m)) :
    sumSq x < n * 2 ^ (2 * m) := by
  simpa [sumSq_apply, pow_two] using sum_mul_lt_n_mul_two_pow hn x x

/-- Strict threshold bound `n * (2 ^ m - 1) ^ 2 + 1 ≤ n * 2 ^ (2 * m)` for `0 < n`. -/
lemma n_mul_pred_sq_add_one_le {m n : ℕ} (hn : 0 < n) :
    n * (2 ^ m - 1) ^ 2 + 1 ≤ n * 2 ^ (2 * m) := by
  have hlt : (2 ^ m - 1) ^ 2 < 2 ^ (2 * m) := by
    have hsub : 2 ^ m - 1 < 2 ^ m := Nat.sub_lt (pow_pos (by decide) m) one_pos
    calc
      (2 ^ m - 1) ^ 2 = (2 ^ m - 1) * (2 ^ m - 1) := pow_two _
      _ < 2 ^ m * 2 ^ m := Nat.mul_lt_mul'' hsub hsub
      _ = 2 ^ (2 * m) := by rw [← pow_add, two_mul]
  exact Nat.succ_le_of_lt (Nat.mul_lt_mul_of_pos_left hlt hn)

/-- Reduction message sent by Bob in the PP-to-OSSI reduction: the sum of squares `sumSq y`
packaged in `Fin (n * (2 ^ m - 1) ^ 2 + 1)`. -/
def ppReductionMsg (m n : ℕ) (y : Fin n → Fin (2 ^ m)) : Fin (n * (2 ^ m - 1) ^ 2 + 1) :=
  ⟨sumSq y, Nat.lt_succ_of_le (sumSq_le_n_mul_pred_sq y)⟩

/-- Definitional equality unfolding `ppReductionMsg`. -/
lemma ppReductionMsg_def (m n : ℕ) (y : Fin n → Fin (2 ^ m)) :
    ppReductionMsg m n y = ⟨sumSq y, Nat.lt_succ_of_le (sumSq_le_n_mul_pred_sq y)⟩ :=
  rfl

/-- Underlying natural number value of `ppReductionMsg m n y`. -/
@[simp, grind =] lemma val_ppReductionMsg (m n : ℕ) (y : Fin n → Fin (2 ^ m)) :
    (ppReductionMsg m n y).1 = sumSq y :=
  rfl

/-- Website input constructed by Alice in the PP-to-OSSI reduction from her tuple `x` and Bob's
sum-of-squares message `s`. -/
def ppReductionWebsiteInput (m n : ℕ) (hn : 0 < n) (x : Fin n → Fin (2 ^ m))
    (s : Fin (n * (2 ^ m - 1) ^ 2 + 1)) : OSSIWebsiteInput m n where
  ctr := ⟨Tuple.descendingSort x, Tuple.antitone_descendingSort x⟩
  threshold :=
    ⟨max (sumSq x) s.1,
      max_lt (sumSq_lt_n_mul_two_pow hn x)
        (lt_of_lt_of_le s.isLt (n_mul_pred_sq_add_one_le hn))⟩

/-- Definitional equality unfolding `ppReductionWebsiteInput`. -/
lemma ppReductionWebsiteInput_def (m n : ℕ) (hn : 0 < n) (x : Fin n → Fin (2 ^ m))
    (s : Fin (n * (2 ^ m - 1) ^ 2 + 1)) :
    ppReductionWebsiteInput m n hn x s =
      ⟨⟨Tuple.descendingSort x, Tuple.antitone_descendingSort x⟩,
        ⟨max (sumSq x) s.1,
          max_lt (sumSq_lt_n_mul_two_pow hn x)
            (lt_of_lt_of_le s.isLt (n_mul_pred_sq_add_one_le hn))⟩⟩ :=
  rfl

/-- Click-through rate sequence of `ppReductionWebsiteInput`. -/
@[simp, grind =] lemma ctr_ppReductionWebsiteInput (m n : ℕ) (hn : 0 < n)
    (x : Fin n → Fin (2 ^ m)) (s : Fin (n * (2 ^ m - 1) ^ 2 + 1)) :
    (ppReductionWebsiteInput m n hn x s).ctr =
      ⟨Tuple.descendingSort x, Tuple.antitone_descendingSort x⟩ :=
  rfl

/-- Threshold value of `ppReductionWebsiteInput`. -/
@[simp, grind =] lemma threshold_ppReductionWebsiteInput (m n : ℕ) (hn : 0 < n)
    (x : Fin n → Fin (2 ^ m)) (s : Fin (n * (2 ^ m - 1) ^ 2 + 1)) :
    (ppReductionWebsiteInput m n hn x s).threshold.1 = max (sumSq x) s.1 :=
  rfl

/-- Bidder input constructed by Bob in the PP-to-OSSI reduction from his tuple `y`. -/
def ppReductionBidderInput (m n : ℕ) (y : Fin n → Fin (2 ^ m)) : OSSIBidderInput m n :=
  ⟨⟨Tuple.descendingSort y, Tuple.antitone_descendingSort y⟩⟩

/-- Definitional equality unfolding `ppReductionBidderInput`. -/
lemma ppReductionBidderInput_def (m n : ℕ) (y : Fin n → Fin (2 ^ m)) :
    ppReductionBidderInput m n y =
      ⟨⟨Tuple.descendingSort y, Tuple.antitone_descendingSort y⟩⟩ :=
  rfl

/-- Bid sequence of `ppReductionBidderInput`. -/
@[simp, grind =] lemma bids_ppReductionBidderInput (m n : ℕ) (y : Fin n → Fin (2 ^ m)) :
    (ppReductionBidderInput m n y).bids =
      ⟨Tuple.descendingSort y, Tuple.antitone_descendingSort y⟩ :=
  rfl

/-- Completeness of the PP-to-OSSI reduction: if `x` and `y` are permutations of each other, then
the reduced OSSI instance evaluates to `true`. -/
theorem reduction_completeness {m n : ℕ} (hn : 0 < n) (x y : Fin n → Fin (2 ^ m))
    (h : ppFun m n (x, y) = true) :
    ossiFun m n (ppReductionWebsiteInput m n hn x (ppReductionMsg m n y),
      ppReductionBidderInput m n y) = true := by
  rw [ppFun_eq_decide_descendingSort_eq, decide_eq_true_iff] at h
  rw [ossiFun_eq_decide_sum_mul, decide_eq_true_iff]
  simp only [threshold_ppReductionWebsiteInput, val_ppReductionMsg, bids_ppReductionBidderInput,
    ctr_ppReductionWebsiteInput]
  have hsum : sumSq x = sumSq y := by
    rw [← sumSq_descendingSort x, ← sumSq_descendingSort y, h]
  rw [hsum, max_self, ← sumSq_descendingSort y, sumSq_apply, ← h]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [h, pow_two]

/-- Soundness of the PP-to-OSSI reduction: if the reduced OSSI instance evaluates to `true`, then
`x` and `y` are permutations of each other. -/
theorem reduction_soundness {m n : ℕ} (hn : 0 < n) (x y : Fin n → Fin (2 ^ m))
    (h : ossiFun m n (ppReductionWebsiteInput m n hn x (ppReductionMsg m n y),
      ppReductionBidderInput m n y) = true) :
    ppFun m n (x, y) = true := by
  rw [ossiFun_eq_decide_sum_mul, decide_eq_true_iff] at h
  simp only [threshold_ppReductionWebsiteInput, val_ppReductionMsg, bids_ppReductionBidderInput,
    ctr_ppReductionWebsiteInput] at h
  let aStar : Fin n → Fin (2 ^ m) := Tuple.descendingSort x
  let bStar : Fin n → Fin (2 ^ m) := Tuple.descendingSort y
  have hx : ∑ i : Fin n, (aStar i : ℕ) ^ 2 ≤
      ∑ i : Fin n, (bStar i : ℕ) * (aStar i : ℕ) := by
    calc
      ∑ i : Fin n, (aStar i : ℕ) ^ 2 = sumSq aStar := rfl
      _ = sumSq x := sumSq_descendingSort x
      _ ≤ max (sumSq x) (sumSq y) := le_max_left _ _
      _ ≤ ∑ i : Fin n, (bStar i : ℕ) * (aStar i : ℕ) := h
  have hy : ∑ i : Fin n, (bStar i : ℕ) ^ 2 ≤
      ∑ i : Fin n, (bStar i : ℕ) * (aStar i : ℕ) := by
    calc
      ∑ i : Fin n, (bStar i : ℕ) ^ 2 = sumSq bStar := rfl
      _ = sumSq y := sumSq_descendingSort y
      _ ≤ max (sumSq x) (sumSq y) := le_max_right _ _
      _ ≤ ∑ i : Fin n, (bStar i : ℕ) * (aStar i : ℕ) := h
  have hadd : ∑ i : Fin n, (aStar i : ℕ) ^ 2 + ∑ i : Fin n, (bStar i : ℕ) ^ 2 ≤
      2 * ∑ i : Fin n, (bStar i : ℕ) * (aStar i : ℕ) := by
    omega
  have hz : ∑ i : Fin n, ((aStar i : ℤ) - (bStar i : ℤ)) ^ 2 ≤ 0 := by
    have hzadd :
        (∑ i : Fin n, (aStar i : ℤ) ^ 2 + ∑ i : Fin n, (bStar i : ℤ) ^ 2) ≤
          2 * ∑ i : Fin n, (bStar i : ℤ) * (aStar i : ℤ) := by
      exact_mod_cast hadd
    have hid : ∑ i : Fin n, ((aStar i : ℤ) - (bStar i : ℤ)) ^ 2 =
        ∑ i : Fin n, (aStar i : ℤ) ^ 2 + ∑ i : Fin n, (bStar i : ℤ) ^ 2 -
          2 * ∑ i : Fin n, (bStar i : ℤ) * (aStar i : ℤ) := by
      have hterm : ∀ i : Fin n,
          ((aStar i : ℤ) - (bStar i : ℤ)) ^ 2 =
            (aStar i : ℤ) ^ 2 + (bStar i : ℤ) ^ 2 -
              2 * ((bStar i : ℤ) * (aStar i : ℤ)) := by
        intro i
        ring
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]
    linarith
  have hzero : ∑ i : Fin n, ((aStar i : ℤ) - (bStar i : ℤ)) ^ 2 = 0 :=
    le_antisymm hz (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hterm0 : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      ((aStar i : ℤ) - (bStar i : ℤ)) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hzero
  have hsort : aStar = bStar := by
    ext i
    have hi := sq_eq_zero_iff.mp (hterm0 i (Finset.mem_univ i))
    have hzi : (aStar i : ℤ) = (bStar i : ℤ) := sub_eq_zero.mp hi
    exact Int.ofNat.inj hzi
  rw [ppFun_eq_decide_descendingSort_eq, decide_eq_true_iff]
  exact hsort

/-- Exact equivalence between the reduced OSSI query and `ppFun m n`. -/
theorem ossiFun_ppReduction_eq_ppFun {m n : ℕ} (hn : 0 < n) (x y : Fin n → Fin (2 ^ m)) :
    ossiFun m n (ppReductionWebsiteInput m n hn x (ppReductionMsg m n y),
      ppReductionBidderInput m n y) = ppFun m n (x, y) :=
  Bool.eq_iff_iff.mpr ⟨reduction_soundness hn x y, reduction_completeness hn x y⟩

/-- Protocol composition bound via the PP-to-OSSI reduction: computing `ppFun m n` requires at
most `Nat.clog 2 (n * (2 ^ m - 1) ^ 2 + 1) + D(ossiFun m n)` bits. -/
theorem privateOutputComplexity_ppFun_le_ossiFun_add_clog {m n : ℕ} (hn : 0 < n) :
    CommunicationComplexity.privateOutputComplexity (ppFun m n) ≤
      Nat.clog 2 (n * (2 ^ m - 1) ^ 2 + 1) +
        CommunicationComplexity.privateOutputComplexity (ossiFun m n) := by
  have h := CommunicationComplexity.privateOutputComplexity_le_add_of_prependBobFintype
    (ppReductionMsg m n) (ppReductionWebsiteInput m n hn) (ppReductionBidderInput m n)
    (fun x y ↦ (ossiFun_ppReduction_eq_ppFun hn x y).symm)
    ⟨Nat.clog 2 (Fintype.card (OSSIBidderInput m n)),
      CommunicationComplexity.hasPrivateOutputComplexity_clog_of_fintype_right _⟩
  simpa [Fintype.card_fin] using h

/-- Lower bound relating `\lceil \log_2 \binom{2^m + n - 1}{n} \rceil` to
`D(ossiFun m n) + \lceil \log_2 (n(2^m - 1)^2 + 1) \rceil`. -/
theorem clog_choose_le_ossiFun_add_clog {m n : ℕ} (hn : 0 < n) :
    Nat.clog 2 ((2 ^ m + n - 1).choose n) ≤
      CommunicationComplexity.privateOutputComplexity (ossiFun m n) +
        Nat.clog 2 (n * (2 ^ m - 1) ^ 2 + 1) := by
  calc
    Nat.clog 2 ((2 ^ m + n - 1).choose n)
        = CommunicationComplexity.privateOutputComplexity (ppFun m n) :=
      (privateOutputComplexity_ppFun_eq m n).symm
    _ ≤ Nat.clog 2 (n * (2 ^ m - 1) ^ 2 + 1) +
        CommunicationComplexity.privateOutputComplexity (ossiFun m n) :=
      privateOutputComplexity_ppFun_le_ossiFun_add_clog hn
    _ = CommunicationComplexity.privateOutputComplexity (ossiFun m n) +
        Nat.clog 2 (n * (2 ^ m - 1) ^ 2 + 1) :=
      Nat.add_comm _ _

/-- Bit-length bound on the reduction message:
`Nat.clog 2 (n * (2 ^ m - 1) ^ 2 + 1) ≤ 2 * m + Nat.clog 2 n`. -/
theorem clog_reduction_msg_le {m n : ℕ} (hn : 0 < n) :
    Nat.clog 2 (n * (2 ^ m - 1) ^ 2 + 1) ≤ 2 * m + Nat.clog 2 n := by
  rw [Nat.clog_le_iff_le_pow (by decide : 1 < 2)]
  calc
    n * (2 ^ m - 1) ^ 2 + 1 ≤ n * 2 ^ (2 * m) := n_mul_pred_sq_add_one_le hn
    _ ≤ 2 ^ (Nat.clog 2 n) * 2 ^ (2 * m) :=
      Nat.mul_le_mul_right _ (Nat.le_pow_clog (by decide : 1 < 2) n)
    _ = 2 ^ (2 * m + Nat.clog 2 n) := by rw [← pow_add, Nat.add_comm]

/-- Combined ceiling-logarithm lower bound:
`Nat.clog 2 ((2 ^ m + n - 1).choose n) ≤ D(ossiFun m n) + (2 * m + Nat.clog 2 n)`. -/
theorem clog_choose_le_ossiFun_add_two_mul_add_clog {m n : ℕ} (hn : 0 < n) :
    Nat.clog 2 ((2 ^ m + n - 1).choose n) ≤
      CommunicationComplexity.privateOutputComplexity (ossiFun m n) + (2 * m + Nat.clog 2 n) :=
  (clog_choose_le_ossiFun_add_clog hn).trans (Nat.add_le_add_left (clog_reduction_msg_le hn) _)

end Reduction

/-! ### Main Upper Bounds, Lower Bounds, and Asymptotic Bounds for OSSI -/

section MainTheorems

/-- Repaired sharp upper bound for sorted OSSI: Bob sends his sorted bid vector using
`Nat.clog 2 ((2 ^ m + n - 1).choose n)` bits. -/
theorem privateOutputComplexity_ossiFun_le_clog (m n : ℕ) :
    CommunicationComplexity.privateOutputComplexity (ossiFun m n) ≤
      Nat.clog 2 ((2 ^ m + n - 1).choose n) := by
  rw [← card_ossiBidderInput m n]
  exact CommunicationComplexity.privateOutputComplexity_le_clog_of_fintype_right (ossiFun m n)

/-- Repaired sharp upper bound for unsorted OSSI. -/
theorem privateOutputComplexity_ossiUnsortedFun_le_clog (m n : ℕ) :
    CommunicationComplexity.privateOutputComplexity (ossiUnsortedFun m n) ≤
      Nat.clog 2 ((2 ^ m + n - 1).choose n) := by
  rw [privateOutputComplexity_ossiUnsortedFun_eq_ossiFun]
  exact privateOutputComplexity_ossiFun_le_clog m n

/-- Direct bid-transmission upper bound: Bob sends all `n` bids of `m` bits each, costing at
most `m * n` bits. -/
theorem privateOutputComplexity_ossiFun_le_mul (m n : ℕ) :
    CommunicationComplexity.privateOutputComplexity (ossiFun m n) ≤ m * n := by
  let msg : OSSIBidderInput m n → (Fin n → Fin (2 ^ m)) := fun b ↦ b.bids.1
  let dec : OSSIWebsiteInput m n × (Fin n → Fin (2 ^ m)) → Bool :=
    fun p ↦ decide (p.1.threshold.1 ≤ ∑ i : Fin n, (p.2 i : ℕ) * (p.1.ctr.1 i : ℕ))
  have hle := CommunicationComplexity.privateOutputComplexity_le_clog_of_factor_right msg dec
    fun w b ↦ ossiFun_eq_decide_sum_mul m n (w, b)
  have hcard : Fintype.card (Fin n → Fin (2 ^ m)) = 2 ^ (m * n) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ← pow_mul]
  rwa [hcard, Nat.clog_pow 2 (m * n) (by decide : 1 < 2)] at hle

private lemma logb_natCast_le_clog (k : ℕ) :
    Real.logb 2 (k : ℝ) ≤ (Nat.clog 2 k : ℝ) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · rw [Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2) (Nat.cast_pos.mpr hk),
      Real.rpow_natCast]
    exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) k

private lemma pow_two_mul_add_clog_le_pow {m n : ℕ} (hm : 2 ≤ m) (hn : 3 ≤ n) :
    2 ^ (2 * m + Nat.clog 2 n) ≤ n ^ (2 * m) := by
  rcases eq_or_lt_of_le hn with rfl | hn4
  · have hclog3 : Nat.clog 2 3 = 2 := by decide
    rw [hclog3]
    have h4 : ∀ k : ℕ, 2 ≤ k → 4 * 4 ^ k ≤ 9 ^ k := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base => decide
      | succ k _ ih =>
        calc
          4 * 4 ^ (k + 1) = 4 * (4 * 4 ^ k) := by ring
          _ ≤ 4 * 9 ^ k := Nat.mul_le_mul_left 4 ih
          _ ≤ 9 * 9 ^ k := Nat.mul_le_mul_right _ (by decide)
          _ = 9 ^ (k + 1) := by ring
    calc
      2 ^ (2 * m + 2) = 4 * (2 ^ 2) ^ m := by rw [pow_add, pow_mul]; ring
      _ = 4 * 4 ^ m := by norm_num
      _ ≤ 9 ^ m := h4 m hm
      _ = (3 ^ 2) ^ m := by norm_num
      _ = 3 ^ (2 * m) := by rw [← pow_mul]
  · have hclog_lt : 2 ^ Nat.clog 2 n < 2 * n := by
      rcases hEq : Nat.clog 2 n with _ | c
      · omega
      · have hnot : ¬ (Nat.clog 2 n ≤ c) := by omega
        rw [Nat.clog_le_iff_le_pow (by decide : 1 < 2), not_le] at hnot
        calc
          2 ^ (c + 1) = 2 * 2 ^ c := by ring
          _ < 2 * n := Nat.mul_lt_mul_of_pos_left hnot (by decide)
    have hexp : 2 * m + 1 ≤ 2 * (2 * m - 1) := by omega
    have h4n : 4 ≤ n := hn4
    calc
      2 ^ (2 * m + Nat.clog 2 n) = 2 ^ (2 * m) * 2 ^ Nat.clog 2 n := pow_add _ _ _
      _ ≤ 2 ^ (2 * m) * (2 * n) := Nat.mul_le_mul_left _ hclog_lt.le
      _ = 2 ^ (2 * m + 1) * n := by ring
      _ ≤ 2 ^ (2 * (2 * m - 1)) * n :=
        Nat.mul_le_mul_right n (Nat.pow_le_pow_right (by decide) hexp)
      _ = 4 ^ (2 * m - 1) * n := by rw [pow_mul]; norm_num
      _ ≤ n ^ (2 * m - 1) * n := Nat.mul_le_mul_right n (Nat.pow_le_pow_left h4n _)
      _ = n ^ (2 * m) := by
        have hpos : 1 ≤ 2 * m := by omega
        calc
          n ^ (2 * m - 1) * n = n ^ (2 * m - 1 + 1) := (pow_succ n (2 * m - 1)).symm
          _ = n ^ (2 * m) := by rw [Nat.sub_add_cancel hpos]

private lemma m_le_privateOutputComplexity_ossiFun_one {m : ℕ} (hm : 0 < m) :
    m ≤ CommunicationComplexity.privateOutputComplexity (ossiFun m 1) := by
  have h1lt : 1 < 2 ^ m := Nat.one_lt_two_pow hm.ne'
  let ctrOne : { a : Fin 1 → Fin (2 ^ m) // Antitone a } :=
    ⟨fun _ ↦ ⟨1, h1lt⟩, antitone_const⟩
  let wFun : Fin (2 ^ m) → OSSIWebsiteInput m 1 := fun k ↦
    ⟨ctrOne, ⟨k.1, lt_of_lt_of_le k.isLt (by
      rw [one_mul]
      exact Nat.pow_le_pow_right (by decide) (by omega))⟩⟩
  let bFun : Fin (2 ^ m) → OSSIBidderInput m 1 := fun k ↦
    ⟨⟨fun _ ↦ k, antitone_const⟩⟩
  let F : Finset (OSSIWebsiteInput m 1 × OSSIBidderInput m 1) :=
    Finset.univ.image fun k : Fin (2 ^ m) ↦ (wFun k, bFun k)
  have hinj : Function.Injective (fun k : Fin (2 ^ m) ↦ (wFun k, bFun k)) := by
    intro k₁ k₂ heq
    have hb := congrArg (fun p : OSSIWebsiteInput m 1 × OSSIBidderInput m 1 ↦ p.2.bids.1 0) heq
    exact hb
  have hcard : F.card = 2 ^ m := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hF : CommunicationComplexity.IsFoolingSet (ossiFun m 1)
      (F : Set (OSSIWebsiteInput m 1 × OSSIBidderInput m 1)) := by
    rw [CommunicationComplexity.isFoolingSet_iff]
    refine ⟨true, fun p hp ↦ ?_, fun p₁ hp₁ p₂ hp₂ hne ↦ ?_⟩
    · rw [Finset.mem_coe, Finset.mem_image] at hp
      rcases hp with ⟨k, -, rfl⟩
      rw [ossiFun_eq_decide_sum_mul, decide_eq_true_iff]
      simp [wFun, bFun, ctrOne]
    · rw [Finset.mem_coe, Finset.mem_image] at hp₁ hp₂
      rcases hp₁ with ⟨k₁, -, rfl⟩
      rcases hp₂ with ⟨k₂, -, rfl⟩
      have hk : k₁ ≠ k₂ := fun heq ↦ hne (heq ▸ rfl)
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hk) with hlt | hlt
      · right
        rw [ossiFun_eq_decide_sum_mul, ne_eq, decide_eq_true_eq]
        simp [wFun, bFun, ctrOne]
        omega
      · left
        rw [ossiFun_eq_decide_sum_mul, ne_eq, decide_eq_true_eq]
        simp [wFun, bFun, ctrOne]
        omega
  have hclog := foolingSet_clog_le_complexity hF
  rwa [hcard, Nat.clog_pow 2 m (by decide : 1 < 2)] at hclog

/-- **Formal Main Lower Bound for OSSI**: for all `m, n > 0`,
`\log_2 \binom{2^m + n - 1}{n} - 2m \log_2 n ≤ D(ossiFun m n)`. -/
theorem formal_main_lower_bound {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    Real.logb 2 (((2 ^ m + n - 1).choose n : ℕ) : ℝ) -
        2 * (m : ℝ) * Real.logb 2 (n : ℝ) ≤
      (CommunicationComplexity.privateOutputComplexity (ossiFun m n) : ℝ) := by
  by_cases hn1 : n = 1
  · subst hn1
    have hchoose : (2 ^ m + 1 - 1).choose 1 = 2 ^ m := by
      simp [Nat.choose_one_right]
    rw [hchoose, Nat.cast_one, Real.logb_one, mul_zero, sub_zero]
    push_cast
    rw [← Real.rpow_natCast, Real.logb_rpow (by norm_num) (by norm_num)]
    exact_mod_cast m_le_privateOutputComplexity_ossiFun_one hm
  · by_cases hn2 : n = 2
    · subst hn2
      have h2m_pos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      have h1 : 2 ^ m + 2 - 1 = 2 ^ m + 1 := by omega
      have hchoose_le : (2 ^ m + 2 - 1).choose 2 ≤ 2 ^ (2 * m) := by
        rw [h1, Nat.choose_two_right, Nat.add_sub_cancel]
        calc
          (2 ^ m + 1) * 2 ^ m / 2 ≤ (2 * 2 ^ m) * 2 ^ m / 2 :=
            Nat.div_le_div_right (Nat.mul_le_mul_right _ (by omega))
          _ = 2 ^ (2 * m) := by
            rw [mul_assoc, Nat.mul_div_cancel_left _ (by decide), ← pow_add, two_mul]
      have hpos : 0 < ((2 ^ m + 2 - 1).choose 2 : ℕ) := by
        rw [h1]
        exact Nat.choose_pos (by omega)
      have hlog : Real.logb 2 (((2 ^ m + 2 - 1).choose 2 : ℕ) : ℝ) ≤ 2 * (m : ℝ) := by
        rw [Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2) (Nat.cast_pos.mpr hpos)]
        have hr : (2 : ℝ) ^ (2 * (m : ℝ)) = ((2 ^ (2 * m) : ℕ) : ℝ) := by
          have hexp : 2 * (m : ℝ) = ((2 * m : ℕ) : ℝ) := by push_cast; rfl
          rw [hexp, Real.rpow_natCast]
          push_cast
          rfl
        rw [hr]
        exact_mod_cast hchoose_le
      have hlog2 : Real.logb 2 ((2 : ℕ) : ℝ) = 1 := by
        rw [Nat.cast_ofNat]
        exact Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)
      have hrhs : (0 : ℝ) ≤ (CommunicationComplexity.privateOutputComplexity (ossiFun m 2) : ℝ) :=
        Nat.cast_nonneg _
      rw [hlog2, mul_one]
      linarith
    · have hn3 : 3 ≤ n := by omega
      by_cases hm1 : m = 1
      · subst hm1
        have hchoose : (2 ^ 1 + n - 1).choose n = n + 1 := by
          have h1 : 2 ^ 1 + n - 1 = n + 1 := by omega
          rw [h1, Nat.choose_succ_self_right]
        have hle : (n + 1 : ℕ) ≤ n ^ 2 := by nlinarith
        have hlog : Real.logb 2 ((n + 1 : ℕ) : ℝ) ≤ 2 * Real.logb 2 (n : ℝ) := by
          have hlog_le : Real.logb 2 ((n + 1 : ℕ) : ℝ) ≤ Real.logb 2 ((n : ℝ) ^ (2 : ℕ)) := by
            apply Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
              (by positivity) (by exact_mod_cast hle)
          have hpow : Real.logb 2 ((n : ℝ) ^ (2 : ℕ)) = 2 * Real.logb 2 (n : ℝ) := by
            rw [Real.logb_pow]
            norm_num
          linarith
        have hrhs :
            (0 : ℝ) ≤ (CommunicationComplexity.privateOutputComplexity (ossiFun 1 n) : ℝ) :=
          Nat.cast_nonneg _
        rw [hchoose]
        push_cast at hlog ⊢
        linarith
      · have hm2 : 2 ≤ m := by omega
        have hpow_nat : 2 ^ (2 * m + Nat.clog 2 n) ≤ n ^ (2 * m) :=
          pow_two_mul_add_clog_le_pow hm2 hn3
        have hlog_msg :
            ((2 * m + Nat.clog 2 n : ℕ) : ℝ) ≤ 2 * (m : ℝ) * Real.logb 2 (n : ℝ) := by
          have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
          have hr_pow :
              Real.logb 2 ((2 : ℝ) ^ (2 * m + Nat.clog 2 n)) ≤
                Real.logb 2 ((n : ℝ) ^ (2 * m)) := by
            apply Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity)
            exact_mod_cast hpow_nat
          rw [← Real.rpow_natCast, Real.logb_rpow (by norm_num) (by norm_num),
            Real.logb_pow] at hr_pow
          push_cast at hr_pow ⊢
          linarith
        have hclog_real :
            ((Nat.clog 2 ((2 ^ m + n - 1).choose n) : ℕ) : ℝ) ≤
              (CommunicationComplexity.privateOutputComplexity (ossiFun m n) : ℝ) +
                ((2 * m + Nat.clog 2 n : ℕ) : ℝ) := by
          exact_mod_cast clog_choose_le_ossiFun_add_two_mul_add_clog hn
        have hchoose_log := logb_natCast_le_clog ((2 ^ m + n - 1).choose n)
        linarith

/-- **Formal Main Lower Bound for Unsorted OSSI**. -/
theorem formal_main_lower_bound_unsorted {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    Real.logb 2 (((2 ^ m + n - 1).choose n : ℕ) : ℝ) -
        2 * (m : ℝ) * Real.logb 2 (n : ℝ) ≤
      (CommunicationComplexity.privateOutputComplexity (ossiUnsortedFun m n) : ℝ) := by
  rw [privateOutputComplexity_ossiUnsortedFun_eq_ossiFun]
  exact formal_main_lower_bound hm hn

private lemma factorial_le_pow_self (n : ℕ) : n.factorial ≤ n ^ n := by
  induction n with
  | zero => decide
  | succ k ih =>
    rw [Nat.factorial_succ]
    calc
      (k + 1) * k.factorial ≤ (k + 1) * k ^ k := Nat.mul_le_mul_left _ ih
      _ ≤ (k + 1) * (k + 1) ^ k :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ k) k)
      _ = (k + 1) ^ (k + 1) := by rw [pow_succ']

/-- Combinatorial lower bound relating `2 ^ (m * n)` and `\binom{2^m + n - 1}{n}`:
`2 ^ (m * n) ≤ n ^ n * (2 ^ m + n - 1).choose n`. -/
theorem two_pow_mul_le_pow_mul_choose (m n : ℕ) :
    2 ^ (m * n) ≤ n ^ n * (2 ^ m + n - 1).choose n := by
  let φ : (Fin n → Fin (2 ^ m)) → { g : Fin n → Fin (2 ^ m) // Antitone g } × Equiv.Perm (Fin n) :=
    fun f ↦ (⟨Tuple.descendingSort f, Tuple.antitone_descendingSort f⟩, Tuple.sortDesc f)
  have hinj : Function.Injective φ := by
    intro f₁ f₂ heq
    have h1 : Tuple.descendingSort f₁ = Tuple.descendingSort f₂ :=
      congrArg (fun p ↦ p.1.1) heq
    have h2 : Tuple.sortDesc f₁ = Tuple.sortDesc f₂ := congrArg Prod.snd heq
    funext i
    rw [← Tuple.descendingSort_symm_apply f₁ i, h1, h2, Tuple.descendingSort_symm_apply]
  have hcard := Fintype.card_le_of_injective φ hinj
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ← pow_mul,
    Fintype.card_prod, Tuple.card_antitone_fin_eq_choose, Fintype.card_perm, Fintype.card_fin]
    at hcard
  calc
    2 ^ (m * n) ≤ (2 ^ m + n - 1).choose n * n.factorial := hcard
    _ ≤ (2 ^ m + n - 1).choose n * n ^ n :=
      Nat.mul_le_mul_left _ (factorial_le_pow_self n)
    _ = n ^ n * (2 ^ m + n - 1).choose n := Nat.mul_comm _ _

/-- Explicit complexity bounds for sorted OSSI in terms of `m`, `n`, and `\log_2 n`. -/
theorem ossi_complexity_explicit_bounds {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    (m : ℝ) * n - ((n : ℝ) + 2 * m) * Real.logb 2 (n : ℝ) ≤
        (CommunicationComplexity.privateOutputComplexity (ossiFun m n) : ℝ) ∧
      CommunicationComplexity.privateOutputComplexity (ossiFun m n) ≤ m * n := by
  refine ⟨?_, privateOutputComplexity_ossiFun_le_mul m n⟩
  have hcomb : (2 : ℝ) ^ (m * n) ≤ (n : ℝ) ^ n * (((2 ^ m + n - 1).choose n : ℕ) : ℝ) := by
    exact_mod_cast two_pow_mul_le_pow_mul_choose m n
  have hchoose_pos : 0 < (2 ^ m + n - 1).choose n := by
    apply Nat.choose_pos
    have h2m : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    omega
  have hlog :
      (m : ℝ) * n ≤
        (n : ℝ) * Real.logb 2 (n : ℝ) + Real.logb 2 (((2 ^ m + n - 1).choose n : ℕ) : ℝ) := by
    have hlog_le :
        Real.logb 2 ((2 : ℝ) ^ (m * n)) ≤
          Real.logb 2 ((n : ℝ) ^ n * (((2 ^ m + n - 1).choose n : ℕ) : ℝ)) := by
      apply Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hcomb
    rw [Real.logb_mul (by positivity) (by positivity), Real.logb_pow,
      Real.logb_pow] at hlog_le
    have hlog2 : Real.logb 2 (2 : ℝ) = 1 :=
      Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)
    rw [hlog2, mul_one] at hlog_le
    push_cast at hlog_le ⊢
    exact hlog_le
  have hmain := formal_main_lower_bound hm hn
  linarith

private lemma pow_four_le_two_pow {n : ℕ} (hn : 16 ≤ n) : n ^ 4 ≤ 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have hk1 : k ^ 2 ≤ k ^ 3 := by nlinarith
    have hk2 : k ≤ k ^ 3 := by nlinarith
    have hk3 : 1 ≤ k ^ 3 := by nlinarith
    have hk4 : 16 * k ^ 3 ≤ k ^ 4 := by nlinarith
    have h1 : 4 * k ^ 3 + 6 * k ^ 2 + 4 * k + 1 ≤ k ^ 4 := by linarith
    calc
      (k + 1) ^ 4 = k ^ 4 + (4 * k ^ 3 + 6 * k ^ 2 + 4 * k + 1) := by ring
      _ ≤ k ^ 4 + k ^ 4 := Nat.add_le_add_left h1 _
      _ = 2 * k ^ 4 := by ring
      _ ≤ 2 * 2 ^ k := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (k + 1) := by ring

/-- Asymptotic `\Theta(mn)` complexity theorem for OSSI: whenever `n ≥ 16` and `2^m ≥ n^4`,
`\frac{1}{4}mn ≤ D(ossiFun m n) ≤ mn`. -/
theorem ossi_complexity_theta_mn {m n : ℕ} (hn : 16 ≤ n) (hmn : n ^ 4 ≤ 2 ^ m) :
    (1 / 4 : ℝ) * ((m : ℝ) * n) ≤
        (CommunicationComplexity.privateOutputComplexity (ossiFun m n) : ℝ) ∧
      CommunicationComplexity.privateOutputComplexity (ossiFun m n) ≤ m * n := by
  have hn_pos : 0 < n := by omega
  have hm_pos : 0 < m := by
    by_contra hm0
    have hm_eq : m = 0 := by omega
    subst hm_eq
    have h16 : 16 ^ 4 ≤ n ^ 4 := Nat.pow_le_pow_left hn 4
    omega
  have hlog_m : 4 * Real.logb 2 (n : ℝ) ≤ (m : ℝ) := by
    have hr : (n : ℝ) ^ (4 : ℕ) ≤ (2 : ℝ) ^ m := by exact_mod_cast hmn
    have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hr
    rw [Real.logb_pow, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one] at hlog
    simpa using hlog
  have hlog_n : 4 * Real.logb 2 (n : ℝ) ≤ (n : ℝ) := by
    have hr : (n : ℝ) ^ (4 : ℕ) ≤ (2 : ℝ) ^ n := by exact_mod_cast pow_four_le_two_pow hn
    have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hr
    rw [Real.logb_pow, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one] at hlog
    simpa using hlog
  have h1 : (n : ℝ) * Real.logb 2 (n : ℝ) ≤ (1 / 4 : ℝ) * ((m : ℝ) * n) := by
    nlinarith
  have h2 : 2 * (m : ℝ) * Real.logb 2 (n : ℝ) ≤ (1 / 2 : ℝ) * ((m : ℝ) * n) := by
    nlinarith
  obtain ⟨hlow, hup⟩ := ossi_complexity_explicit_bounds hm_pos hn_pos
  refine ⟨?_, hup⟩
  nlinarith

/-- Direct bid-transmission upper bound for unsorted OSSI:
`D(ossiUnsortedFun m n) ≤ m * n`. -/
theorem privateOutputComplexity_ossiUnsortedFun_le_mul (m n : ℕ) :
    CommunicationComplexity.privateOutputComplexity (ossiUnsortedFun m n) ≤ m * n := by
  rw [privateOutputComplexity_ossiUnsortedFun_eq_ossiFun]
  exact privateOutputComplexity_ossiFun_le_mul m n

/-- Explicit complexity bounds for unsorted OSSI in terms of `m`, `n`, and `\log_2 n`. -/
theorem ossiUnsorted_complexity_explicit_bounds {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    (m : ℝ) * n - ((n : ℝ) + 2 * m) * Real.logb 2 (n : ℝ) ≤
        (CommunicationComplexity.privateOutputComplexity (ossiUnsortedFun m n) : ℝ) ∧
      CommunicationComplexity.privateOutputComplexity (ossiUnsortedFun m n) ≤ m * n := by
  rw [privateOutputComplexity_ossiUnsortedFun_eq_ossiFun]
  exact ossi_complexity_explicit_bounds hm hn

/-- Asymptotic `\Theta(mn)` complexity theorem for unsorted OSSI: whenever `n ≥ 16` and
`2^m ≥ n^4`, `\frac{1}{4}mn ≤ D(ossiUnsortedFun m n) ≤ mn`. -/
theorem ossiUnsorted_complexity_theta_mn {m n : ℕ} (hn : 16 ≤ n) (hmn : n ^ 4 ≤ 2 ^ m) :
    (1 / 4 : ℝ) * ((m : ℝ) * n) ≤
        (CommunicationComplexity.privateOutputComplexity (ossiUnsortedFun m n) : ℝ) ∧
      CommunicationComplexity.privateOutputComplexity (ossiUnsortedFun m n) ≤ m * n := by
  rw [privateOutputComplexity_ossiUnsortedFun_eq_ossiFun]
  exact ossi_complexity_theta_mn hn hmn

end MainTheorems

/-! ### Non-Vacuity Witness and Source-Errata Counterexamples -/

section WitnessesAndErrata

/-- Non-vacuity witness on `(m, n) = (2, 3)`: `OSSIBidderInput 2 3` has cardinality `20`,
`D(ppFun 2 3) = 5`, and `D(ossiFun 2 3) ≥ 1` via an explicit 2-element fooling set. -/
theorem nonVacuity_ossi_pp_two_three :
    Fintype.card (OSSIBidderInput 2 3) = 20 ∧
      CommunicationComplexity.privateOutputComplexity (ppFun 2 3) = 5 ∧
      1 ≤ CommunicationComplexity.privateOutputComplexity (ossiFun 2 3) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [card_ossiBidderInput]
    decide
  · rw [privateOutputComplexity_ppFun_eq]
    decide
  · let a : { a : Fin 3 → Fin 4 // Antitone a } := ⟨![1, 0, 0], by decide⟩
    let b₀ : { b : Fin 3 → Fin 4 // Antitone b } := ⟨![0, 0, 0], by decide⟩
    let b₁ : { b : Fin 3 → Fin 4 // Antitone b } := ⟨![1, 0, 0], by decide⟩
    let p₀ : OSSIWebsiteInput 2 3 × OSSIBidderInput 2 3 := (⟨a, ⟨0, by decide⟩⟩, ⟨b₀⟩)
    let p₁ : OSSIWebsiteInput 2 3 × OSSIBidderInput 2 3 := (⟨a, ⟨1, by decide⟩⟩, ⟨b₁⟩)
    let F : Finset (OSSIWebsiteInput 2 3 × OSSIBidderInput 2 3) := {p₀, p₁}
    have hpne : p₀ ≠ p₁ := by
      intro heq
      have hthr := congrArg (fun p : OSSIWebsiteInput 2 3 × OSSIBidderInput 2 3 ↦ p.1.threshold.1)
        heq
      simp [p₀, p₁] at hthr
    have hcard : F.card = 2 := Finset.card_pair hpne
    have hF : CommunicationComplexity.IsFoolingSet (ossiFun 2 3)
        (F : Set (OSSIWebsiteInput 2 3 × OSSIBidderInput 2 3)) := by
      rw [CommunicationComplexity.isFoolingSet_iff]
      refine ⟨true, fun p hp ↦ ?_, fun q₁ hq₁ q₂ hq₂ hqne ↦ ?_⟩
      · rw [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl <;> rw [ossiFun_eq_decide_sum_mul] <;> decide
      · rw [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hq₁ hq₂
        rcases hq₁ with rfl | rfl <;> rcases hq₂ with rfl | rfl
        · exact False.elim (hqne rfl)
        · right
          rw [ossiFun_eq_decide_sum_mul]
          decide
        · left
          rw [ossiFun_eq_decide_sum_mul]
          decide
        · exact False.elim (hqne rfl)
    have hclog := foolingSet_clog_le_complexity hF
    rw [hcard] at hclog
    exact (by decide : 1 ≤ Nat.clog 2 2).trans hclog

/-- Non-vacuity witness for the `\Theta(mn)` complexity regime at `(m, n) = (16, 16)`:
jointly inhabits `16 ≤ n`, `n ^ 4 ≤ 2 ^ m`, and the two-sided bound of
`ossi_complexity_theta_mn`. -/
theorem nonVacuity_theta_mn_sixteen :
    16 ≤ (16 : ℕ) ∧ (16 : ℕ) ^ 4 ≤ 2 ^ 16 ∧
      (1 / 4 : ℝ) * ((16 : ℝ) * 16) ≤
        (CommunicationComplexity.privateOutputComplexity (ossiFun 16 16) : ℝ) ∧
      CommunicationComplexity.privateOutputComplexity (ossiFun 16 16) ≤ 16 * 16 := by
  have hn : 16 ≤ (16 : ℕ) := by decide
  have hmn : (16 : ℕ) ^ 4 ≤ 2 ^ 16 := by decide
  exact ⟨hn, hmn, ossi_complexity_theta_mn hn hmn⟩

/-- Source erratum witness at `(m, n) = (1, 2)`: the exact deterministic complexity of `ppFun 1 2`
and `ppBitFun 1 2` is `2`, strictly exceeding `Real.logb 2 3`. -/
theorem erratum_pp_missing_ceiling :
    (0 < (1 : ℕ) ∧ 0 < (2 : ℕ)) ∧
      CommunicationComplexity.privateOutputComplexity (ppFun 1 2) = 2 ∧
      CommunicationComplexity.privateOutputComplexity (ppBitFun 1 2) = 2 ∧
      Real.logb 2 (((2 ^ 1 + 2 - 1).choose 2 : ℕ) : ℝ) <
        (CommunicationComplexity.privateOutputComplexity (ppFun 1 2) : ℝ) ∧
      (CommunicationComplexity.privateOutputComplexity (ppFun 1 2) : ℝ) ≠
        Real.logb 2 (((2 ^ 1 + 2 - 1).choose 2 : ℕ) : ℝ) := by
  have hpp : CommunicationComplexity.privateOutputComplexity (ppFun 1 2) = 2 := by
    rw [privateOutputComplexity_ppFun_eq]
    decide
  have hbit : CommunicationComplexity.privateOutputComplexity (ppBitFun 1 2) = 2 := by
    rw [privateOutputComplexity_ppBitFun_eq]
    decide
  have hlt : Real.logb 2 (((2 ^ 1 + 2 - 1).choose 2 : ℕ) : ℝ) <
      (CommunicationComplexity.privateOutputComplexity (ppFun 1 2) : ℝ) := by
    rw [hpp]
    have hch : (2 ^ 1 + 2 - 1).choose 2 = 3 := by decide
    rw [hch, Real.logb_lt_iff_lt_rpow (by norm_num : (1 : ℝ) < 2) (by norm_num)]
    norm_num
  exact ⟨⟨by decide, by decide⟩, hpp, hbit, hlt, hlt.ne'⟩

/-- Source erratum witness at `(m, n) = (1, 2)`: an explicit 3-element fooling set gives
`D(ossiFun 1 2) = D(ossiUnsortedFun 1 2) = 2`, strictly exceeding the unrounded upper bound
`Real.logb 2 3`. -/
theorem erratum_ossi_upper_bound_missing_ceiling :
    (0 < (1 : ℕ) ∧ 0 < (2 : ℕ)) ∧
      CommunicationComplexity.privateOutputComplexity (ossiFun 1 2) = 2 ∧
      CommunicationComplexity.privateOutputComplexity (ossiUnsortedFun 1 2) = 2 ∧
      Real.logb 2 (((2 ^ 1 + 2 - 1).choose 2 : ℕ) : ℝ) <
        (CommunicationComplexity.privateOutputComplexity (ossiFun 1 2) : ℝ) := by
  let a₁₀ : { a : Fin 2 → Fin 2 // Antitone a } := ⟨![1, 0], by decide⟩
  let a₁₁ : { a : Fin 2 → Fin 2 // Antitone a } := ⟨![1, 1], by decide⟩
  let b₀₀ : { b : Fin 2 → Fin 2 // Antitone b } := ⟨![0, 0], by decide⟩
  let b₁₀ : { b : Fin 2 → Fin 2 // Antitone b } := ⟨![1, 0], by decide⟩
  let b₁₁ : { b : Fin 2 → Fin 2 // Antitone b } := ⟨![1, 1], by decide⟩
  let q₀ : OSSIWebsiteInput 1 2 × OSSIBidderInput 1 2 := (⟨a₁₀, ⟨0, by decide⟩⟩, ⟨b₀₀⟩)
  let q₁ : OSSIWebsiteInput 1 2 × OSSIBidderInput 1 2 := (⟨a₁₀, ⟨1, by decide⟩⟩, ⟨b₁₀⟩)
  let q₂ : OSSIWebsiteInput 1 2 × OSSIBidderInput 1 2 := (⟨a₁₁, ⟨2, by decide⟩⟩, ⟨b₁₁⟩)
  let F : Finset (OSSIWebsiteInput 1 2 × OSSIBidderInput 1 2) := {q₀, q₁, q₂}
  have h01 : q₀ ≠ q₁ := by
    intro h
    have ht := congrArg (fun p : OSSIWebsiteInput 1 2 × OSSIBidderInput 1 2 ↦ p.1.threshold.1) h
    simp [q₀, q₁] at ht
  have h02 : q₀ ≠ q₂ := by
    intro h
    have ht := congrArg (fun p : OSSIWebsiteInput 1 2 × OSSIBidderInput 1 2 ↦ p.1.threshold.1) h
    simp [q₀, q₂] at ht
  have h12 : q₁ ≠ q₂ := by
    intro h
    have ht := congrArg (fun p : OSSIWebsiteInput 1 2 × OSSIBidderInput 1 2 ↦ p.1.threshold.1) h
    simp [q₁, q₂] at ht
  have hcard : F.card = 3 := by
    have h0notin : q₀ ∉ ({q₁, q₂} : Finset _) := by
      simp [h01, h02]
    rw [Finset.card_insert_of_notMem h0notin, Finset.card_pair h12]
  have hF : CommunicationComplexity.IsFoolingSet (ossiFun 1 2)
      (F : Set (OSSIWebsiteInput 1 2 × OSSIBidderInput 1 2)) := by
    rw [CommunicationComplexity.isFoolingSet_iff]
    refine ⟨true, fun p hp ↦ ?_, fun p₁ hp₁ p₂ hp₂ hne ↦ ?_⟩
    · rw [Finset.mem_coe, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> rw [ossiFun_eq_decide_sum_mul] <;> decide
    · rw [Finset.mem_coe, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hp₁ hp₂
      rcases hp₁ with rfl | rfl | rfl <;> rcases hp₂ with rfl | rfl | rfl
      · exact False.elim (hne rfl)
      · right; rw [ossiFun_eq_decide_sum_mul]; decide
      · right; rw [ossiFun_eq_decide_sum_mul]; decide
      · left; rw [ossiFun_eq_decide_sum_mul]; decide
      · exact False.elim (hne rfl)
      · right; rw [ossiFun_eq_decide_sum_mul]; decide
      · left; rw [ossiFun_eq_decide_sum_mul]; decide
      · left; rw [ossiFun_eq_decide_sum_mul]; decide
      · exact False.elim (hne rfl)
  have hlow : 2 ≤ CommunicationComplexity.privateOutputComplexity (ossiFun 1 2) := by
    have hclog := foolingSet_clog_le_complexity hF
    rw [hcard] at hclog
    exact (by decide : 2 ≤ Nat.clog 2 3).trans hclog
  have hup : CommunicationComplexity.privateOutputComplexity (ossiFun 1 2) ≤ 2 := by
    calc
      CommunicationComplexity.privateOutputComplexity (ossiFun 1 2)
          ≤ Nat.clog 2 ((2 ^ 1 + 2 - 1).choose 2) := privateOutputComplexity_ossiFun_le_clog 1 2
      _ = 2 := by decide
  have hossi : CommunicationComplexity.privateOutputComplexity (ossiFun 1 2) = 2 :=
    le_antisymm hup hlow
  have hunsort : CommunicationComplexity.privateOutputComplexity (ossiUnsortedFun 1 2) = 2 := by
    rw [privateOutputComplexity_ossiUnsortedFun_eq_ossiFun, hossi]
  have hlt : Real.logb 2 (((2 ^ 1 + 2 - 1).choose 2 : ℕ) : ℝ) <
      (CommunicationComplexity.privateOutputComplexity (ossiFun 1 2) : ℝ) := by
    rw [hossi]
    have hch : (2 ^ 1 + 2 - 1).choose 2 = 3 := by decide
    rw [hch, Real.logb_lt_iff_lt_rpow (by norm_num : (1 : ℝ) < 2) (by norm_num)]
    norm_num
  exact ⟨⟨by decide, by decide⟩, hossi, hunsort, hlt⟩

/-- Source erratum witness at `(m, n) = (1, 1)`: `2 * 1 * log₂ 1 = 0`, so `k = 0` bits cannot
injectively encode `Set.range (sumSq (m := 1) (n := 1))`, and
`2 ^ (1 * 1 + 0) < |OSSIWebsiteInput 1 1|`. -/
theorem erratum_bit_length_at_one :
    let k := Int.toNat ⌊2 * (1 : ℝ) * Real.logb 2 (1 : ℝ)⌋
    (0 < (1 : ℕ) ∧ 0 < (1 : ℕ)) ∧
      2 * (1 : ℝ) * Real.logb 2 (1 : ℝ) = 0 ∧
      k = 0 ∧
      (∀ enc : ℕ → (Fin k → Bool), ¬ Set.InjOn enc (Set.range (sumSq (m := 1) (n := 1)))) ∧
      2 ^ (1 * 1 + k) < Fintype.card (OSSIWebsiteInput 1 1) := by
  have hzero : 2 * (1 : ℝ) * Real.logb 2 (1 : ℝ) = 0 := by simp
  have hk0 : Int.toNat ⌊2 * (1 : ℝ) * Real.logb 2 (1 : ℝ)⌋ = 0 := by
    rw [hzero, Int.floor_zero]
    rfl
  refine ⟨⟨by decide, by decide⟩, hzero, hk0, ?_, ?_⟩
  · intro enc hinj
    have h0mem : 0 ∈ Set.range (sumSq (m := 1) (n := 1)) :=
      ⟨fun _ ↦ 0, by simp [sumSq_apply]⟩
    have h1mem : 1 ∈ Set.range (sumSq (m := 1) (n := 1)) :=
      ⟨fun _ ↦ 1, by simp [sumSq_apply]⟩
    have heq : enc 0 = enc 1 := by
      ext i
      exact Fin.elim0 (Fin.cast hk0 i)
    have h01 := hinj h0mem h1mem heq
    omega
  · rw [hk0, card_ossiWebsiteInput]
    decide

end WitnessesAndErrata

end Papers.arxiv_2305_07729
