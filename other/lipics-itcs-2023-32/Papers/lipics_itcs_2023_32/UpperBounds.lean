module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sourav Chakraborty, Anna Gál, Sophie
   Laplante, Rajat Mittal, and Anupa Sunny, "Certificate Games", lipics-itcs-2023-32, DOI:
   https://doi.org/10.4230/LIPIcs.ITCS.2023.32. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_itcs_2023_32.Duality
public import Papers.lipics_itcs_2023_32.Measures
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Public-Coin Certificate Game Upper Bounds

This module formalizes the public-coin upper bounds and hashing framework from Sections 4 and 6.2
of *Certificate Games* (Chakraborty, Gál, Laplante, Mittal, Sunny, ITCS 2023):

- **General pushforward helper**: `publicCG_le_of_prob_strategy` and the hashing-isolation lemma
  `hash_unique_prob`.
- **Theorem 17**: `CG^pub(f) ≤ e² · C(f)` for every nonconstant total Boolean function `f`
  (`publicCG_le_exp_sq_mul_certificateComplexity`).
- **Theorem 18**: `CG^pub(f) ≤ 8 · EC(f)` for every nonconstant (possibly partial) Boolean
  function `f` (`publicCG_le_eight_mul_expectationalCertificate`).
- **Theorem 19**: `CG^pub(f) ≤ 3 · R(f)` for every nonconstant (possibly partial) Boolean
  function `f` (`publicCG_le_three_mul_partialRandomizedComplexity`, and the total specialization
  `publicCG_le_three_mul_randomizedComplexity`).
- **Proposition 20**: `CG^pub(f) ≤ (9 / 2) · RS(f)` for every nonconstant (possibly partial)
  Boolean function `f` (`publicCG_le_nine_halves_mul_sabotageComplexity`).
- **Lemma 32**: Common-intersection hashing lemma (`publicCG_le_eight_mul_of_common_intersection`,
  and the quadratic corollary `publicCG_le_eight_mul_sq_of_common_intersection`).
-/

public section

namespace Papers.lipics_itcs_2023_32

open Cslib Cslib.BitString Cslib.QueryComplexity Convexity Finset Function
open scoped BigOperators NNReal

/-! ## Pushforward of finite randomized strategies to public-coin strategies -/

/-- Any finite probability distribution `prob` over a parameter type `R` paired with deterministic
strategies `strat : R → DetStrategy f` yields a public-coin strategy whose winning probability on
`(x, y)` is `∑ r, if IsCorrect (strat r) x y then prob r else 0`. -/
theorem publicWinProb_ge_of_prob_strategy {n : ℕ} {f : PartialBooleanFunction n}
    (hf : IsNonconstant f) {R : Type*} [Fintype R]
    (prob : R → ℝ) (hnn : ∀ r, 0 ≤ prob r) (hsum : ∑ r, prob r = 1)
    (strat : R → DetStrategy f) {ω : ℝ}
    (hω : ∀ (x : ZeroInputs f) (y : OneInputs f),
      ω ≤ ∑ r : R, if IsCorrect (strat r) x y then prob r else 0) :
    ω ≤ publicWinProb f := by
  classical
  obtain ⟨x₀⟩ := nonempty_zeroInputs hf
  obtain ⟨y₀⟩ := nonempty_oneInputs hf
  let p : DetStrategy f → ℝ := fun S => ∑ r : R, if strat r = S then prob r else 0
  have hp_nn : ∀ S, 0 ≤ p S := fun S =>
    Finset.sum_nonneg fun r _ => by split_ifs <;> [exact hnn r; exact le_rfl]
  have hp_sum : ∑ S : DetStrategy f, p S = 1 := by
    simp only [p]
    rw [Finset.sum_comm]
    have hinner : ∀ r : R, (∑ S : DetStrategy f, if strat r = S then prob r else 0) = prob r := by
      intro r
      rw [Finset.sum_eq_single (strat r)]
      · simp
      · intro S _ hne; simp [hne.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hinner]
    exact hsum
  have hwin : ∀ x y, publicPairWin p x y =
      ∑ r : R, if IsCorrect (strat r) x y then prob r else 0 := by
    intro x y
    simp only [publicPairWin_eq_sum, p]
    have h1 : (∑ S : DetStrategy f, if IsCorrect S x y then
        ∑ r : R, if strat r = S then prob r else 0 else 0) =
        ∑ S : DetStrategy f, ∑ r : R,
          if IsCorrect S x y ∧ strat r = S then prob r else 0 := by
      refine Finset.sum_congr rfl fun S _ => ?_
      by_cases h : IsCorrect S x y <;> simp [h]
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_eq_single (strat r)]
    · by_cases h : IsCorrect (strat r) x y <;> simp [h]
    · intro S _ hne; simp [hne.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hbdd : BddAbove
      {v : ℝ | ∃ q, IsPublicStrategy f q ∧ ∀ x y, v ≤ publicPairWin q x y} := by
    refine ⟨1, ?_⟩
    rintro v ⟨q, hq, hle⟩
    calc v ≤ publicPairWin q x₀ y₀ := hle x₀ y₀
      _ ≤ ∑ S : DetStrategy f, q S :=
          Finset.sum_le_sum fun S _ => by split_ifs <;> [exact le_rfl; exact hq.1 S]
      _ = 1 := hq.2
  exact le_csSup hbdd ⟨p, ⟨hp_nn, hp_sum⟩, fun x y => (hω x y).trans_eq (hwin x y).symm⟩

theorem publicCG_le_of_prob_strategy {n : ℕ} {f : PartialBooleanFunction n}
    (hf : IsNonconstant f) {R : Type*} [Fintype R]
    (prob : R → ℝ) (hnn : ∀ r, 0 ≤ prob r) (hsum : ∑ r, prob r = 1)
    (strat : R → DetStrategy f) {ω : ℝ} (hω_pos : 0 < ω)
    (hω : ∀ (x : ZeroInputs f) (y : OneInputs f),
      ω ≤ ∑ r : R, if IsCorrect (strat r) x y then prob r else 0) :
    publicCG f ≤ ω⁻¹ :=
  inv_anti₀ hω_pos (publicWinProb_ge_of_prob_strategy hf prob hnn hsum strat hω)

/-! ## Hashing framework lemmas -/

/-- Exact isolation probability for a uniform hash function `h : Fin n → Fin c`: the probability
that `h i₀ = z₀` and no other `j ∈ U \ {i₀}` maps to `z₀` is `c⁻¹ * (1 - c⁻¹) ^ (|U| - 1)`. -/
theorem hash_unique_prob {n c : ℕ} (hc : 0 < c) (z₀ : Fin c)
    (U : Finset (Fin n)) {i₀ : Fin n} (hi₀ : i₀ ∈ U) :
    (∑ h : Fin n → Fin c,
      if h i₀ = z₀ ∧ ∀ j ∈ U.erase i₀, h j ≠ z₀ then ((c : ℝ) ^ n)⁻¹ else 0) =
      (c : ℝ)⁻¹ * (1 - (c : ℝ)⁻¹) ^ (U.card - 1) := by
  have hc_pos : (0 : ℝ) < c := Nat.cast_pos.2 hc
  let w : Fin n → Fin c → ℝ := fun j a =>
    if j = i₀ then (if a = z₀ then (c : ℝ)⁻¹ else 0)
    else if j ∈ U then (if a ≠ z₀ then (c : ℝ)⁻¹ else 0)
    else (c : ℝ)⁻¹
  have hprod := Fintype.prod_sum w
  have hL : ∏ j : Fin n, ∑ a : Fin c, w j a =
      (c : ℝ)⁻¹ * (1 - (c : ℝ)⁻¹) ^ (U.card - 1) := by
    have hfactor : ∀ j : Fin n, ∑ a : Fin c, w j a =
        if j = i₀ then (c : ℝ)⁻¹ else if j ∈ U.erase i₀ then (1 - (c : ℝ)⁻¹) else 1 := by
      intro j
      by_cases hj : j = i₀
      · subst hj; simp [w]
      · by_cases hjU : j ∈ U
        · have hmem : j ∈ U.erase i₀ := Finset.mem_erase.2 ⟨hj, hjU⟩
          simp only [w, hj, hjU, hmem, ↓reduceIte]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z₀)]
          simp only [ne_eq, not_true_eq_false, ↓reduceIte, zero_add]
          have hrest : ∑ a ∈ Finset.univ.erase z₀, (if a ≠ z₀ then (c : ℝ)⁻¹ else 0) =
              ((Finset.univ.erase z₀).card : ℝ) * (c : ℝ)⁻¹ := by
            rw [← nsmul_eq_mul, ← Finset.sum_const]
            refine Finset.sum_congr rfl fun a ha => ?_
            simp [Finset.ne_of_mem_erase ha]
          rw [hrest, Finset.card_erase_of_mem (Finset.mem_univ z₀), Finset.card_univ,
            Fintype.card_fin]
          have hc1 : 1 ≤ c := hc
          rw [Nat.cast_sub hc1, Nat.cast_one]
          field_simp [hc_pos.ne']
        · have hmem : j ∉ U.erase i₀ := fun h => hjU (Finset.mem_of_mem_erase h)
          simp [w, hj, hjU, hmem, hc_pos.ne']
    simp_rw [hfactor]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀)]
    simp only [↓reduceIte]
    congr 1
    have hprod_er : ∏ j ∈ Finset.univ.erase i₀,
        (if j = i₀ then (c : ℝ)⁻¹ else if j ∈ U.erase i₀ then 1 - (c : ℝ)⁻¹ else 1) =
        ∏ j ∈ U.erase i₀, (1 - (c : ℝ)⁻¹) := by
      have hsub : U.erase i₀ ⊆ Finset.univ.erase i₀ := fun j hj =>
        Finset.mem_erase.2 ⟨Finset.ne_of_mem_erase hj, Finset.mem_univ j⟩
      rw [← Finset.prod_subset hsub]
      · refine Finset.prod_congr rfl fun j hj => ?_
        simp [Finset.ne_of_mem_erase hj, hj]
      · intro j hj hjnot
        simp [Finset.ne_of_mem_erase hj, hjnot]
    rw [hprod_er, Finset.prod_const, Finset.card_erase_of_mem hi₀]
  have hR : ∑ h : Fin n → Fin c, ∏ j : Fin n, w j (h j) =
      ∑ h : Fin n → Fin c,
        if h i₀ = z₀ ∧ ∀ j ∈ U.erase i₀, h j ≠ z₀ then ((c : ℝ) ^ n)⁻¹ else 0 := by
    refine Finset.sum_congr rfl fun h _ => ?_
    by_cases hcond : h i₀ = z₀ ∧ ∀ j ∈ U.erase i₀, h j ≠ z₀
    · rw [ite_eq_left hcond]
      have hall : ∀ j : Fin n, w j (h j) = (c : ℝ)⁻¹ := by
        intro j
        by_cases hj : j = i₀
        · subst hj; simp [w, hcond.1]
        · by_cases hjU : j ∈ U
          · simp [w, hj, hjU, hcond.2 j (Finset.mem_erase.2 ⟨hj, hjU⟩)]
          · simp [w, hj, hjU]
      simp_rw [hall]
      simp
    · rw [ite_eq_right hcond]
      push Not at hcond
      by_cases h1 : h i₀ = z₀
      · obtain ⟨j, hj, hjz⟩ := hcond h1
        exact Finset.prod_eq_zero (Finset.mem_univ j) (by
          simp [w, Finset.ne_of_mem_erase hj, Finset.mem_of_mem_erase hj, hjz])
      · exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [w, h1])
  linarith

/-- Elementary inequality: `exp (-2) ≤ (1 - 1 / c) ^ (2 * (c - 1))` for every `c ≥ 1`. -/
theorem exp_neg_two_le_one_sub_inv_pow {c : ℕ} (hc : 1 ≤ c) :
    Real.exp (-2) ≤ (1 - (c : ℝ)⁻¹) ^ (2 * (c - 1)) := by
  rcases eq_or_lt_of_le hc with rfl | hc2
  · simp [Real.exp_le_one_iff]
  · have hm_pos : (0 : ℝ) < (c - 1 : ℕ) := Nat.cast_pos.2 (by omega)
    have hc_pos : (0 : ℝ) < c := Nat.cast_pos.2 (by omega)
    have hcm : (c : ℝ) = ((c - 1 : ℕ) : ℝ) + 1 := by
      have : c = (c - 1) + 1 := by omega
      exact_mod_cast this
    -- `(1 + 1/(c-1)) ^ (c-1) ≤ exp 1`.
    have hbase : 1 + ((c - 1 : ℕ) : ℝ)⁻¹ ≤ Real.exp (((c - 1 : ℕ) : ℝ)⁻¹) := by
      linarith [Real.add_one_le_exp (((c - 1 : ℕ) : ℝ)⁻¹)]
    have hpow : (1 + ((c - 1 : ℕ) : ℝ)⁻¹) ^ (c - 1) ≤ Real.exp 1 := by
      calc (1 + ((c - 1 : ℕ) : ℝ)⁻¹) ^ (c - 1)
          ≤ (Real.exp (((c - 1 : ℕ) : ℝ)⁻¹)) ^ (c - 1) :=
            pow_le_pow_left₀ (by positivity) hbase _
        _ = Real.exp ((c - 1 : ℕ) * ((c - 1 : ℕ) : ℝ)⁻¹) := (Real.exp_nat_mul _ _).symm
        _ = Real.exp 1 := by rw [mul_inv_cancel₀ hm_pos.ne']
    have hinv_eq : (1 - (c : ℝ)⁻¹) = (1 + ((c - 1 : ℕ) : ℝ)⁻¹)⁻¹ := by
      rw [hcm]; field_simp [hm_pos.ne']; ring
    have hhalf : Real.exp (-1) ≤ (1 - (c : ℝ)⁻¹) ^ (c - 1) := by
      rw [hinv_eq, inv_pow, Real.exp_neg]
      exact inv_anti₀ (by positivity) hpow
    calc Real.exp (-2) = Real.exp (-1) * Real.exp (-1) := by
          rw [← Real.exp_add]; norm_num
      _ ≤ (1 - (c : ℝ)⁻¹) ^ (c - 1) * (1 - (c : ℝ)⁻¹) ^ (c - 1) :=
          mul_le_mul hhalf hhalf (Real.exp_pos _).le
            (pow_nonneg (by rw [sub_nonneg]; exact inv_le_one_of_one_le₀ (by exact_mod_cast hc)) _)
      _ = (1 - (c : ℝ)⁻¹) ^ (2 * (c - 1)) := by rw [← pow_add, two_mul]

/-- Weierstrass product inequality: `1 - ∑_{i ∈ s} a i ≤ ∏_{i ∈ s} (1 - a i)` whenever
`0 ≤ a i ≤ 1` for all `i ∈ s`. -/
theorem one_sub_sum_le_prod_one_sub {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ a i) (h1 : ∀ i ∈ s, a i ≤ 1) :
    1 - ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 - a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x t hx ih =>
    rw [Finset.sum_insert hx, Finset.prod_insert hx]
    have hx0 : 0 ≤ a x := h0 x (Finset.mem_insert_self x t)
    have hx1 : a x ≤ 1 := h1 x (Finset.mem_insert_self x t)
    have ht0 : ∀ i ∈ t, 0 ≤ a i := fun i hi => h0 i (Finset.mem_insert_of_mem hi)
    have ht1 : ∀ i ∈ t, a i ≤ 1 := fun i hi => h1 i (Finset.mem_insert_of_mem hi)
    have hih := ih ht0 ht1
    have hsum_nn : 0 ≤ ∑ i ∈ t, a i := Finset.sum_nonneg ht0
    nlinarith [mul_nonneg hx0 hsum_nn]

/-! ## Theorem 17: `CG^pub(f) ≤ e² · C(f)` for total Boolean functions -/

/-- **Theorem 17**: for every nonconstant total Boolean function `f`,
`CG^pub(f) ≤ e² · C(f)`. -/
theorem publicCG_le_exp_sq_mul_certificateComplexity {n : ℕ} (f : BooleanFunction n)
    (hf : ∃ x y, f x ≠ f y) :
    publicCG (ofTotal f) ≤ Real.exp 2 * (certificateComplexity f : ℝ) := by
  classical
  have hnc := isNonconstant_ofTotal hf
  have hn : 0 < n := pos_of_isNonconstant hnc
  have hc_pos : 1 ≤ certificateComplexity f := by
    obtain ⟨x₀⟩ := nonempty_zeroInputs hnc
    obtain ⟨y₀⟩ := nonempty_oneInputs hnc
    obtain ⟨S, hS, hSc⟩ := exists_isCertificate_card_eq f x₀.1
    have hSne : S.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty.1 hempty] at hS
      have heq := hS y₀.1 (fun i hi => absurd hi (Finset.notMem_empty i))
      have h0 : f x₀.1 = false := Option.some.inj x₀.2
      have h1 : f y₀.1 = true := Option.some.inj y₀.2
      rw [h0, h1] at heq; cases heq
    exact (Finset.one_le_card.2 hSne).trans
      (hSc.le.trans (certificateComplexityAt_le_certificateComplexity f x₀.1))
  set c : ℕ := certificateComplexity f
  have hc_rpos : (0 : ℝ) < c := Nat.cast_pos.2 (by omega)
  let z₀ : Fin c := ⟨0, by omega⟩
  -- Pick optimal certificates `Ax` for 0-inputs and `By` for 1-inputs.
  have hcertA : ∀ x : ZeroInputs (ofTotal f),
      ∃ S : Finset (Fin n), IsCertificate f x.1 S ∧ S.card ≤ c := fun x => by
    obtain ⟨S, hS, hSc⟩ := exists_isCertificate_card_eq f x.1
    exact ⟨S, hS, hSc.le.trans (certificateComplexityAt_le_certificateComplexity f x.1)⟩
  have hcertB : ∀ y : OneInputs (ofTotal f),
      ∃ S : Finset (Fin n), IsCertificate f y.1 S ∧ S.card ≤ c := fun y => by
    obtain ⟨S, hS, hSc⟩ := exists_isCertificate_card_eq f y.1
    exact ⟨S, hS, hSc.le.trans (certificateComplexityAt_le_certificateComplexity f y.1)⟩
  choose A hAcert hAcard using hcertA
  choose B hBcert hBcard using hcertB
  -- Define deterministic strategy pair for each hash function `h : Fin n → Fin c`.
  let d₀ : Fin n := ⟨0, hn⟩
  let strat : (Fin n → Fin c) → DetStrategy (ofTotal f) := fun h =>
    (fun x => if hne : ((A x).filter fun i => h i = z₀).Nonempty then
        ((A x).filter fun i => h i = z₀).min' hne else d₀,
     fun y => if hne : ((B y).filter fun i => h i = z₀).Nonempty then
        ((B y).filter fun i => h i = z₀).min' hne else d₀)
  let prob : (Fin n → Fin c) → ℝ := fun _ => ((c : ℝ) ^ n)⁻¹
  have hprob_nn : ∀ h, 0 ≤ prob h := fun _ => by positivity
  have hprob_sum : ∑ h : Fin n → Fin c, prob h = 1 := by
    simp [prob, Fintype.card_fin, hc_rpos.ne']
  have hwin : ∀ (x : ZeroInputs (ofTotal f)) (y : OneInputs (ofTotal f)),
      Real.exp (-2) * (c : ℝ)⁻¹ ≤
        ∑ h : Fin n → Fin c, if IsCorrect (strat h) x y then prob h else 0 := by
    intro x y
    -- Certificates `A x` and `B y` must share a coordinate `i*` where `x` and `y` differ.
    have hinter : ∃ i ∈ A x ∩ B y, x.1 i ≠ y.1 i := by
      by_contra h
      push Not at h
      let z : BitString n := fun i => if i ∈ A x then x.1 i else y.1 i
      have hzx : f z = f x.1 := hAcert x z (fun i hi => by simp [z, hi])
      have hzy : f z = f y.1 := hBcert y z (fun i hi => by
        by_cases hiA : i ∈ A x
        · simp [z, hiA, h i (Finset.mem_inter.2 ⟨hiA, hi⟩)]
        · simp [z, hiA])
      have h0 : f x.1 = false := Option.some.inj x.2
      have h1 : f y.1 = true := Option.some.inj y.2
      rw [h0] at hzx; rw [h1] at hzy
      exact Bool.false_ne_true (hzx.symm.trans hzy)
    obtain ⟨i₀, hi₀, hdiff⟩ := hinter
    have hi₀A : i₀ ∈ A x := (Finset.mem_inter.1 hi₀).1
    have hi₀B : i₀ ∈ B y := (Finset.mem_inter.1 hi₀).2
    have hi₀U : i₀ ∈ A x ∪ B y := Finset.mem_union_left _ hi₀A
    -- Whenever `h i₀ = z₀` and no other `j ∈ (A x ∪ B y) \ {i₀}` hits `z₀`, `(strat h)` wins!
    have hgood : ∀ h : Fin n → Fin c,
        (h i₀ = z₀ ∧ ∀ j ∈ (A x ∪ B y).erase i₀, h j ≠ z₀) → IsCorrect (strat h) x y := by
      intro h ⟨h1, h2⟩
      have hFA : (A x).filter (fun i => h i = z₀) = {i₀} := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨hjA, hjz⟩
          by_contra hne
          exact h2 j (Finset.mem_erase.2 ⟨hne, Finset.mem_union_left _ hjA⟩) hjz
        · rintro rfl; exact ⟨hi₀A, h1⟩
      have hFB : (B y).filter (fun i => h i = z₀) = {i₀} := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨hjB, hjz⟩
          by_contra hne
          exact h2 j (Finset.mem_erase.2 ⟨hne, Finset.mem_union_right _ hjB⟩) hjz
        · rintro rfl; exact ⟨hi₀B, h1⟩
      have hAout : (strat h).1 x = i₀ := by
        simp only [strat, hFA, Finset.singleton_nonempty, ↓reduceDIte, Finset.min'_singleton]
      have hBout : (strat h).2 y = i₀ := by
        simp only [strat, hFB, Finset.singleton_nonempty, ↓reduceDIte, Finset.min'_singleton]
      exact ⟨hAout.trans hBout.symm, hAout ▸ hdiff⟩
    -- Compare `(A x ∪ B y).card - 1 ≤ 2 * (c - 1)`.
    have hcard_le : (A x ∪ B y).card - 1 ≤ 2 * (c - 1) := by
      have h1 := Finset.card_union_add_card_inter (A x) (B y)
      have h2 : 1 ≤ (A x ∩ B y).card := Finset.one_le_card.2 ⟨i₀, hi₀⟩
      have h3 := hAcard x
      have h4 := hBcard y
      omega
    have hbase0 : 0 ≤ 1 - (c : ℝ)⁻¹ := by
      rw [sub_nonneg]; exact inv_le_one_of_one_le₀ (by exact_mod_cast hc_pos)
    have hbase1 : 1 - (c : ℝ)⁻¹ ≤ 1 := by linarith [inv_nonneg.2 hc_rpos.le]
    calc Real.exp (-2) * (c : ℝ)⁻¹
        = (c : ℝ)⁻¹ * Real.exp (-2) := mul_comm _ _
      _ ≤ (c : ℝ)⁻¹ * (1 - (c : ℝ)⁻¹) ^ (2 * (c - 1)) :=
          mul_le_mul_of_nonneg_left (exp_neg_two_le_one_sub_inv_pow hc_pos) (by positivity)
      _ ≤ (c : ℝ)⁻¹ * (1 - (c : ℝ)⁻¹) ^ ((A x ∪ B y).card - 1) :=
          mul_le_mul_of_nonneg_left
            (pow_le_pow_of_le_one hbase0 hbase1 hcard_le) (by positivity)
      _ = ∑ h : Fin n → Fin c,
            if h i₀ = z₀ ∧ ∀ j ∈ (A x ∪ B y).erase i₀, h j ≠ z₀ then prob h else 0 :=
          (hash_unique_prob (by omega) z₀ (A x ∪ B y) hi₀U).symm
      _ ≤ ∑ h : Fin n → Fin c, if IsCorrect (strat h) x y then prob h else 0 :=
          Finset.sum_le_sum fun h _ => by
            split_ifs with h1 h2
            · exact le_rfl
            · exact absurd (hgood h h1) h2
            · exact hprob_nn h
            · exact le_rfl
  have hbound := publicCG_le_of_prob_strategy hnc prob hprob_nn hprob_sum strat
    (by positivity) hwin
  refine hbound.trans_eq ?_
  rw [mul_inv, inv_inv, Real.exp_neg, inv_inv]

/-! ## Theorem 18: `CG^pub(f) ≤ 8 · EC(f)` for (possibly partial) Boolean functions -/

private theorem sum_bool_prod {α : Type} [Fintype α] [DecidableEq α] (g : α → ℝ) :
    (∑ v : α → Bool, ∏ a : α, if v a then g a else 1 - g a) = 1 := by
  have h := Fintype.prod_sum (fun (a : α) (b : Bool) => if b then g a else 1 - g a)
  simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, add_sub_cancel,
    Finset.prod_const_one] at h
  exact h.symm

private theorem sum_bool_prod_at {α : Type} [Fintype α] [DecidableEq α] (g : α → ℝ)
    (a₀ : α) (b₀ : Bool) :
    (∑ v : α → Bool, if v a₀ = b₀ then ∏ a : α, if v a then g a else 1 - g a else 0) =
      if b₀ then g a₀ else 1 - g a₀ := by
  have h := Fintype.prod_sum (fun (a : α) (b : Bool) =>
    if a = a₀ then (if b = b₀ then (if b then g a else 1 - g a) else 0)
    else (if b then g a else 1 - g a))
  have hL : (∏ a : α, ∑ b : Bool,
      if a = a₀ then (if b = b₀ then (if b then g a else 1 - g a) else 0)
      else (if b then g a else 1 - g a)) = if b₀ then g a₀ else 1 - g a₀ := by
    rw [Finset.prod_eq_single a₀]
    · cases b₀ <;> simp
    · intro a _ ha; simp [ha]
    · intro h'; exact absurd (Finset.mem_univ _) h'
  have hR : (∑ v : α → Bool, ∏ a : α,
      if a = a₀ then (if v a = b₀ then (if v a then g a else 1 - g a) else 0)
      else (if v a then g a else 1 - g a)) =
      ∑ v : α → Bool, if v a₀ = b₀ then ∏ a : α, if v a then g a else 1 - g a else 0 := by
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases hv : v a₀ = b₀
    · rw [ite_eq_left hv]
      refine Finset.prod_congr rfl fun a _ => ?_
      by_cases ha : a = a₀
      · subst ha; simp [hv]
      · simp [ha]
    · rw [ite_eq_right hv]
      exact Finset.prod_eq_zero (Finset.mem_univ a₀) (by simp [hv])
  linarith

/-- **Theorem 18**: for every nonconstant (possibly partial) Boolean function `f`,
`CG^pub(f) ≤ 8 · EC(f)`. -/
theorem publicCG_le_eight_mul_expectationalCertificate {n : ℕ} {f : PartialBooleanFunction n}
    (hf : IsNonconstant f) :
    publicCG f ≤ 8 * expectationalCertificate f := by
  classical
  have hn : 0 < n := pos_of_isNonconstant hf
  let d₀ : Fin n := ⟨0, hn⟩
  -- Prove `publicCG f ≤ 8 * M` for any feasible expectational certificate `w` with sums `≤ M`.
  have hstep : ∀ (w : DefinedInputs f → Fin n → ℝ) (M : ℝ),
      IsExpectationalCert f w → (∀ z, ∑ i : Fin n, w z i ≤ M) →
      publicCG f ≤ 8 * M := by
    intro w M hw hM
    obtain ⟨x₀⟩ := nonempty_zeroInputs hf
    obtain ⟨y₀⟩ := nonempty_oneInputs hf
    have hM1 : 1 ≤ M := by
      have h1 := hw.2 x₀ y₀
      have h2 : ∑ i : Fin n,
          (if x₀.1 i ≠ y₀.1 i then w (zeroToDefined x₀) i * w (oneToDefined y₀) i else 0) ≤
          ∑ i : Fin n, w (zeroToDefined x₀) i :=
        Finset.sum_le_sum fun i _ => by
          split_ifs
          · calc w (zeroToDefined x₀) i * w (oneToDefined y₀) i
                ≤ w (zeroToDefined x₀) i * 1 :=
                  mul_le_mul_of_nonneg_left (hw.1 _ i).2 (hw.1 _ i).1
              _ = w (zeroToDefined x₀) i := mul_one _
          · exact (hw.1 _ i).1
      linarith [hM (zeroToDefined x₀)]
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM1
    set p : ℝ := (4 * M)⁻¹
    have hp_pos : 0 < p := by positivity
    have hp_le : p ≤ 1 / 4 := by
      rw [show (1 : ℝ) / 4 = (4 * 1)⁻¹ by norm_num]
      exact inv_anti₀ (by norm_num) (by linarith)
    -- Product probability space `R := Fin n → Bool × (ZeroInputs f → Bool) × (OneInputs f → Bool)`.
    let Coord := Bool × (ZeroInputs f → Bool) × (OneInputs f → Bool)
    let coordProb : Fin n → Coord → ℝ := fun i c =>
      (if c.1 then p else 1 - p) *
      (∏ x : ZeroInputs f, if c.2.1 x then w (zeroToDefined x) i else 1 - w (zeroToDefined x) i) *
      (∏ y : OneInputs f, if c.2.2 y then w (oneToDefined y) i else 1 - w (oneToDefined y) i)
    have hcoord_nn : ∀ i c, 0 ≤ coordProb i c := fun i c => by
      refine mul_nonneg (mul_nonneg ?_ ?_) ?_
      · split_ifs <;> linarith
      · exact Finset.prod_nonneg fun x _ => by split_ifs <;> linarith [hw.1 (zeroToDefined x) i]
      · exact Finset.prod_nonneg fun y _ => by split_ifs <;> linarith [hw.1 (oneToDefined y) i]
    have hinner_sum : ∀ (i : Fin n) (c₁ : ℝ),
        (∑ α : ZeroInputs f → Bool, ∑ β : OneInputs f → Bool,
          c₁ * (∏ x', if α x' then w (zeroToDefined x') i else 1 - w (zeroToDefined x') i) *
            (∏ y', if β y' then w (oneToDefined y') i else 1 - w (oneToDefined y') i)) = c₁ := by
      intro i c₁
      calc ∑ α : ZeroInputs f → Bool, ∑ β : OneInputs f → Bool,
              c₁ * (∏ x', if α x' then w (zeroToDefined x') i else 1 - w (zeroToDefined x') i) *
                (∏ y', if β y' then w (oneToDefined y') i else 1 - w (oneToDefined y') i)
          = ∑ α : ZeroInputs f → Bool,
              c₁ * (∏ x', if α x' then w (zeroToDefined x') i else 1 - w (zeroToDefined x') i) *
                (∑ β : OneInputs f → Bool,
                  ∏ y', if β y' then w (oneToDefined y') i else 1 - w (oneToDefined y') i) := by
            simp_rw [← Finset.mul_sum]
        _ = ∑ α : ZeroInputs f → Bool,
              c₁ * (∏ x', if α x' then w (zeroToDefined x') i else 1 - w (zeroToDefined x') i) := by
            simp_rw [sum_bool_prod (fun y' => w (oneToDefined y') i), mul_one]
        _ = c₁ * (∑ α : ZeroInputs f → Bool,
              ∏ x', if α x' then w (zeroToDefined x') i else 1 - w (zeroToDefined x') i) := by
            rw [← Finset.mul_sum]
        _ = c₁ := by rw [sum_bool_prod (fun x' => w (zeroToDefined x') i), mul_one]
    have hcoord_sum : ∀ i : Fin n, ∑ c : Coord, coordProb i c = 1 := by
      intro i
      change ∑ c : Bool × (ZeroInputs f → Bool) × (OneInputs f → Bool), coordProb i c = 1
      rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      rw [Fintype.sum_bool]
      simp only [coordProb, ↓reduceIte, Bool.false_eq_true]
      rw [hinner_sum i p, hinner_sum i (1 - p)]
      ring
    let prob : (Fin n → Coord) → ℝ := fun r => ∏ i : Fin n, coordProb i (r i)
    have hprob_nn : ∀ r, 0 ≤ prob r := fun r => Finset.prod_nonneg fun i _ => hcoord_nn i (r i)
    have hprob_sum : ∑ r : Fin n → Coord, prob r = 1 := by
      have h := Fintype.prod_sum coordProb
      simp_rw [hcoord_sum, Finset.prod_const_one] at h
      exact h.symm
    -- Deterministic strategy pair for `r : Fin n → Coord`.
    let strat : (Fin n → Coord) → DetStrategy f := fun r =>
      (fun x =>
          let s := Finset.univ.filter fun i : Fin n => (r i).1 = true ∧ (r i).2.1 x = true
          if hne : s.Nonempty then s.min' hne else d₀,
       fun y =>
          let s := Finset.univ.filter fun i : Fin n => (r i).1 = true ∧ (r i).2.2 y = true
          if hne : s.Nonempty then s.min' hne else d₀)
    -- Analyze winning probability on a fixed pair `(x, y)`.
    have hwin : ∀ (x : ZeroInputs f) (y : OneInputs f),
        (8 * M)⁻¹ ≤ ∑ r : Fin n → Coord, if IsCorrect (strat r) x y then prob r else 0 := by
      intro x y
      -- Coordinate-level hit and avoid probabilities.
      have hhit : ∀ i : Fin n,
          (∑ c : Coord, if c.1 = true ∧ c.2.1 x = true ∧ c.2.2 y = true then coordProb i c else 0) =
            p * w (zeroToDefined x) i * w (oneToDefined y) i := by
        intro i
        simp only [coordProb, Coord, Fintype.sum_prod_type]
        rw [Fintype.sum_bool]
        simp only [Bool.false_eq_true, false_and, ↓reduceIte, Finset.sum_const_zero, true_and,
          add_zero]
        calc ∑ α : ZeroInputs f → Bool, ∑ β : OneInputs f → Bool,
                (if α x = true ∧ β y = true then
                  p * (∏ x', if α x' then w (zeroToDefined x') i else 1 - w (zeroToDefined x') i) *
                    (∏ y', if β y' then w (oneToDefined y') i else 1 - w (oneToDefined y') i)
                else 0)
            = ∑ α : ZeroInputs f → Bool, ∑ β : OneInputs f → Bool,
                p * (if α x = true then
                    ∏ x', if α x' then w (zeroToDefined x') i else 1 - w (zeroToDefined x') i
                  else 0) *
                  (if β y = true then
                    ∏ y', if β y' then w (oneToDefined y') i else 1 - w (oneToDefined y') i
                  else 0) :=
              Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by
                cases hα : α x <;> cases hβ : β y <;> simp
          _ = ∑ α : ZeroInputs f → Bool,
                p * (if α x = true then
                    ∏ x', if α x' then w (zeroToDefined x') i else 1 - w (zeroToDefined x') i
                  else 0) *
                  (∑ β : OneInputs f → Bool, if β y = true then
                    ∏ y', if β y' then w (oneToDefined y') i else 1 - w (oneToDefined y') i
                  else 0) := by simp_rw [← Finset.mul_sum]
          _ = (∑ α : ZeroInputs f → Bool, p * (if α x = true then
                  ∏ x', if α x' then w (zeroToDefined x') i else 1 - w (zeroToDefined x') i
                else 0)) *
                (∑ β : OneInputs f → Bool, if β y = true then
                  ∏ y', if β y' then w (oneToDefined y') i else 1 - w (oneToDefined y') i
                else 0) := by rw [← Finset.sum_mul]
          _ = p * (∑ α : ZeroInputs f → Bool, if α x = true then
                  ∏ x', if α x' then w (zeroToDefined x') i else 1 - w (zeroToDefined x') i
                else 0) *
                (∑ β : OneInputs f → Bool, if β y = true then
                  ∏ y', if β y' then w (oneToDefined y') i else 1 - w (oneToDefined y') i
                else 0) := by rw [← Finset.mul_sum]
          _ = p * w (zeroToDefined x) i * w (oneToDefined y) i := by
              rw [sum_bool_prod_at (fun x' => w (zeroToDefined x') i) x true,
                sum_bool_prod_at (fun y' => w (oneToDefined y') i) y true]
              simp
      have havoid : ∀ i : Fin n,
          (∑ c : Coord,
            if ¬(c.1 = true ∧ c.2.1 x = true) ∧ ¬(c.1 = true ∧ c.2.2 y = true)
            then coordProb i c else 0) =
            1 - p * (w (zeroToDefined x) i + w (oneToDefined y) i -
              w (zeroToDefined x) i * w (oneToDefined y) i) := by
        intro i
        simp only [coordProb, Coord, Fintype.sum_prod_type]
        rw [Fintype.sum_bool]
        have hfalse : (∑ α : ZeroInputs f → Bool, ∑ β : OneInputs f → Bool,
            if ¬(false = true ∧ α x = true) ∧ ¬(false = true ∧ β y = true) then
              (if false then p else 1 - p) *
                (∏ x', if α x' then w (zeroToDefined x') i else 1 - w (zeroToDefined x') i) *
                (∏ y', if β y' then w (oneToDefined y') i else 1 - w (oneToDefined y') i)
            else 0) = 1 - p := by
          simp only [Bool.false_eq_true, false_and, not_false_eq_true, and_self, ↓reduceIte]
          exact hinner_sum i (1 - p)
        have htrue : (∑ α : ZeroInputs f → Bool, ∑ β : OneInputs f → Bool,
            if ¬(true = true ∧ α x = true) ∧ ¬(true = true ∧ β y = true) then
              (if true then p else 1 - p) *
                (∏ x', if α x' then w (zeroToDefined x') i else 1 - w (zeroToDefined x') i) *
                (∏ y', if β y' then w (oneToDefined y') i else 1 - w (oneToDefined y') i)
            else 0) = p * (1 - w (zeroToDefined x) i) * (1 - w (oneToDefined y) i) := by
          calc ∑ α : ZeroInputs f → Bool, ∑ β : OneInputs f → Bool,
                  (if ¬(true = true ∧ α x = true) ∧ ¬(true = true ∧ β y = true) then
                    (if true then p else 1 - p) *
                      (∏ x', if α x' then w (zeroToDefined x') i else 1 - w (zeroToDefined x') i) *
                      (∏ y', if β y' then w (oneToDefined y') i else 1 - w (oneToDefined y') i)
                  else 0)
              = ∑ α : ZeroInputs f → Bool, ∑ β : OneInputs f → Bool,
                  p * (if α x = false then
                      ∏ x', if α x' then w (zeroToDefined x') i else 1 - w (zeroToDefined x') i
                    else 0) *
                    (if β y = false then
                      ∏ y', if β y' then w (oneToDefined y') i else 1 - w (oneToDefined y') i
                    else 0) :=
                Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by
                  cases hα : α x <;> cases hβ : β y <;> simp
            _ = ∑ α : ZeroInputs f → Bool,
                  p * (if α x = false then
                      ∏ x', if α x' then w (zeroToDefined x') i else 1 - w (zeroToDefined x') i
                    else 0) *
                    (∑ β : OneInputs f → Bool, if β y = false then
                      ∏ y', if β y' then w (oneToDefined y') i else 1 - w (oneToDefined y') i
                    else 0) := by simp_rw [← Finset.mul_sum]
            _ = (∑ α : ZeroInputs f → Bool, p * (if α x = false then
                    ∏ x', if α x' then w (zeroToDefined x') i else 1 - w (zeroToDefined x') i
                  else 0)) *
                  (∑ β : OneInputs f → Bool, if β y = false then
                    ∏ y', if β y' then w (oneToDefined y') i else 1 - w (oneToDefined y') i
                  else 0) := by rw [← Finset.sum_mul]
            _ = p * (∑ α : ZeroInputs f → Bool, if α x = false then
                    ∏ x', if α x' then w (zeroToDefined x') i else 1 - w (zeroToDefined x') i
                  else 0) *
                  (∑ β : OneInputs f → Bool, if β y = false then
                    ∏ y', if β y' then w (oneToDefined y') i else 1 - w (oneToDefined y') i
                  else 0) := by rw [← Finset.mul_sum]
            _ = p * (1 - w (zeroToDefined x) i) * (1 - w (oneToDefined y) i) := by
                rw [sum_bool_prod_at (fun x' => w (zeroToDefined x') i) x false,
                  sum_bool_prod_at (fun y' => w (oneToDefined y') i) y false]
                simp
        rw [hfalse, htrue]; ring
      -- Define pairwise-disjoint winning events `E i₀ r`.
      let E : Fin n → (Fin n → Coord) → Prop := fun i₀ r =>
        ((r i₀).1 = true ∧ (r i₀).2.1 x = true ∧ (r i₀).2.2 y = true) ∧
        ∀ j : Fin n, j ≠ i₀ →
          ¬((r j).1 = true ∧ (r j).2.1 x = true) ∧ ¬((r j).1 = true ∧ (r j).2.2 y = true)
      have hE_win : ∀ i₀ r, x.1 i₀ ≠ y.1 i₀ → E i₀ r → IsCorrect (strat r) x y := by
        intro i₀ r hdiff ⟨h1, h2⟩
        have hFA : (Finset.univ.filter fun j : Fin n => (r j).1 = true ∧ (r j).2.1 x = true) =
            {i₀} := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · intro hj
            by_contra hne
            exact (h2 j hne).1 hj
          · rintro rfl; exact ⟨h1.1, h1.2.1⟩
        have hFB : (Finset.univ.filter fun j : Fin n => (r j).1 = true ∧ (r j).2.2 y = true) =
            {i₀} := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · intro hj
            by_contra hne
            exact (h2 j hne).2 hj
          · rintro rfl; exact ⟨h1.1, h1.2.2⟩
        have hAout : (strat r).1 x = i₀ := by
          simp only [strat, hFA, Finset.singleton_nonempty, ↓reduceDIte, Finset.min'_singleton]
        have hBout : (strat r).2 y = i₀ := by
          simp only [strat, hFB, Finset.singleton_nonempty, ↓reduceDIte, Finset.min'_singleton]
        exact ⟨hAout.trans hBout.symm, hAout ▸ hdiff⟩
      have hE_disj : ∀ i₁ i₂ r, E i₁ r → E i₂ r → i₁ = i₂ := by
        intro i₁ i₂ r h1 h2
        by_contra hne
        exact (h1.2 i₂ (Ne.symm hne)).1 ⟨h2.1.1, h2.1.2.1⟩
      -- Exact probability of `E i₀`.
      have hE_prob : ∀ i₀ : Fin n,
          (∑ r : Fin n → Coord, if E i₀ r then prob r else 0) =
            p * w (zeroToDefined x) i₀ * w (oneToDefined y) i₀ *
              ∏ j ∈ Finset.univ.erase i₀,
                (1 - p * (w (zeroToDefined x) j + w (oneToDefined y) j -
                  w (zeroToDefined x) j * w (oneToDefined y) j)) := by
        intro i₀
        let g : Fin n → Coord → ℝ := fun j c =>
          if j = i₀ then
            (if c.1 = true ∧ c.2.1 x = true ∧ c.2.2 y = true then coordProb j c else 0)
          else
            (if ¬(c.1 = true ∧ c.2.1 x = true) ∧ ¬(c.1 = true ∧ c.2.2 y = true)
             then coordProb j c else 0)
        have hps := Fintype.prod_sum g
        have hL : (∏ j : Fin n, ∑ c : Coord, g j c) =
            p * w (zeroToDefined x) i₀ * w (oneToDefined y) i₀ *
              ∏ j ∈ Finset.univ.erase i₀,
                (1 - p * (w (zeroToDefined x) j + w (oneToDefined y) j -
                  w (zeroToDefined x) j * w (oneToDefined y) j)) := by
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀)]
          congr 1
          · simpa [g] using hhit i₀
          · refine Finset.prod_congr rfl fun j hj => ?_
            have hne := Finset.ne_of_mem_erase hj
            simpa [g, hne] using havoid j
        have hR : (∑ r : Fin n → Coord, ∏ j : Fin n, g j (r j)) =
            ∑ r : Fin n → Coord, if E i₀ r then prob r else 0 := by
          refine Finset.sum_congr rfl fun r _ => ?_
          by_cases hE : E i₀ r
          · rw [ite_eq_left hE]
            refine Finset.prod_congr rfl fun j _ => ?_
            by_cases hj : j = i₀
            · subst hj; simp [g, hE.1]
            · simp [g, hj, hE.2 j hj]
          · rw [ite_eq_right hE]
            simp only [E, not_and, not_forall] at hE
            by_cases h1 : (r i₀).1 = true ∧ (r i₀).2.1 x = true ∧ (r i₀).2.2 y = true
            · obtain ⟨j, hj⟩ := hE h1
              push Not at hj
              obtain ⟨hne, hfail⟩ := hj
              refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
              simp only [g, hne, ↓reduceIte]
              rw [ite_eq_right]
              rintro ⟨hfa, hfb⟩
              obtain ⟨h1', h2'⟩ := hfail (fun h1 => fun h2 => hfa ⟨h1, h2⟩)
              exact hfb ⟨h1', h2'⟩
            · exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [g, h1])
        linarith
      -- Lower bound the product factor by `1 / 2` using Weierstrass's inequality.
      have hE_lb : ∀ i₀ : Fin n,
          (8 * M)⁻¹ * (w (zeroToDefined x) i₀ * w (oneToDefined y) i₀) ≤
            ∑ r : Fin n → Coord, if E i₀ r then prob r else 0 := by
        intro i₀
        rw [hE_prob i₀]
        let a : Fin n → ℝ := fun j =>
          p * (w (zeroToDefined x) j + w (oneToDefined y) j -
            w (zeroToDefined x) j * w (oneToDefined y) j)
        have ha0 : ∀ j ∈ Finset.univ.erase i₀, 0 ≤ a j := fun j _ => by
          have hx := hw.1 (zeroToDefined x) j
          have hy := hw.1 (oneToDefined y) j
          refine mul_nonneg hp_pos.le ?_
          nlinarith
        have ha1 : ∀ j ∈ Finset.univ.erase i₀, a j ≤ 1 := fun j _ => by
          have hx := hw.1 (zeroToDefined x) j
          have hy := hw.1 (oneToDefined y) j
          have h1 : w (zeroToDefined x) j + w (oneToDefined y) j -
              w (zeroToDefined x) j * w (oneToDefined y) j ≤ 1 := by nlinarith
          nlinarith
        have hprod_ge : 1 / 2 ≤ ∏ j ∈ Finset.univ.erase i₀, (1 - a j) := by
          have hW := one_sub_sum_le_prod_one_sub (Finset.univ.erase i₀) a ha0 ha1
          have hsum_a : ∑ j ∈ Finset.univ.erase i₀, a j ≤ 1 / 2 := by
            calc ∑ j ∈ Finset.univ.erase i₀, a j
                ≤ ∑ j ∈ Finset.univ.erase i₀,
                    p * (w (zeroToDefined x) j + w (oneToDefined y) j) :=
                  Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (by
                    nlinarith [(hw.1 (zeroToDefined x) j).1, (hw.1 (oneToDefined y) j).1])
                    hp_pos.le
              _ ≤ ∑ j : Fin n, p * (w (zeroToDefined x) j + w (oneToDefined y) j) :=
                  Finset.sum_le_univ_sum_of_nonneg fun j =>
                    mul_nonneg hp_pos.le (add_nonneg (hw.1 _ j).1 (hw.1 _ j).1)
              _ = p * ((∑ j : Fin n, w (zeroToDefined x) j) +
                    (∑ j : Fin n, w (oneToDefined y) j)) := by
                  rw [← Finset.mul_sum, Finset.sum_add_distrib]
              _ ≤ p * (M + M) := mul_le_mul_of_nonneg_left
                    (add_le_add (hM (zeroToDefined x)) (hM (oneToDefined y))) hp_pos.le
              _ = 1 / 2 := by simp only [p]; field_simp [hM_pos.ne']; ring
          linarith
        have hcoeff : (8 * M)⁻¹ * (w (zeroToDefined x) i₀ * w (oneToDefined y) i₀) =
            p * w (zeroToDefined x) i₀ * w (oneToDefined y) i₀ * (1 / 2) := by
          simp only [p]; field_simp [hM_pos.ne']; ring
        rw [hcoeff]
        exact mul_le_mul_of_nonneg_left hprod_ge
          (mul_nonneg (mul_nonneg hp_pos.le (hw.1 _ i₀).1) (hw.1 _ i₀).1)
      -- Sum over all differing coordinates `i₀` (disjoint events!).
      calc (8 * M)⁻¹
          ≤ (8 * M)⁻¹ * ∑ i₀ : Fin n,
              if x.1 i₀ ≠ y.1 i₀ then w (zeroToDefined x) i₀ * w (oneToDefined y) i₀ else 0 := by
            calc (8 * M)⁻¹ = (8 * M)⁻¹ * 1 := (mul_one _).symm
              _ ≤ _ := mul_le_mul_of_nonneg_left (hw.2 x y) (by positivity)
        _ = ∑ i₀ : Fin n, if x.1 i₀ ≠ y.1 i₀ then
              (8 * M)⁻¹ * (w (zeroToDefined x) i₀ * w (oneToDefined y) i₀) else 0 := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i₀ _ => by split_ifs <;> ring
        _ ≤ ∑ i₀ : Fin n, if x.1 i₀ ≠ y.1 i₀ then
              (∑ r : Fin n → Coord, if E i₀ r then prob r else 0) else 0 :=
            Finset.sum_le_sum fun i₀ _ => by split_ifs <;> [exact hE_lb i₀; exact le_rfl]
        _ = ∑ r : Fin n → Coord, ∑ i₀ : Fin n,
              if x.1 i₀ ≠ y.1 i₀ ∧ E i₀ r then prob r else 0 := by
            have h1 : ∀ i₀ : Fin n,
                (if x.1 i₀ ≠ y.1 i₀ then ∑ r : Fin n → Coord, if E i₀ r then prob r else 0 else 0) =
                ∑ r : Fin n → Coord, if x.1 i₀ ≠ y.1 i₀ ∧ E i₀ r then prob r else 0 := fun i₀ => by
              by_cases h : x.1 i₀ ≠ y.1 i₀ <;> simp [h]
            simp_rw [h1]; exact Finset.sum_comm
        _ ≤ ∑ r : Fin n → Coord, if IsCorrect (strat r) x y then prob r else 0 := by
            refine Finset.sum_le_sum fun r _ => ?_
            by_cases hex : ∃ i₀ : Fin n, x.1 i₀ ≠ y.1 i₀ ∧ E i₀ r
            · obtain ⟨i₀, hi₀_diff, hi₀_E⟩ := hex
              rw [ite_eq_left (hE_win i₀ r hi₀_diff hi₀_E)]
              rw [Finset.sum_eq_single i₀]
              · simp [hi₀_diff, hi₀_E]
              · intro i₁ _ hi₁
                have hnotE : ¬ E i₁ r := fun h1 => hi₁ (hE_disj i₁ i₀ r h1 hi₀_E)
                simp [hnotE]
              · intro h'; exact absurd (Finset.mem_univ _) h'
            · push Not at hex
              have hz : (∑ i₀ : Fin n, if x.1 i₀ ≠ y.1 i₀ ∧ E i₀ r then prob r else 0) = 0 :=
                Finset.sum_eq_zero fun i₀ _ => by
                  have : ¬ (x.1 i₀ ≠ y.1 i₀ ∧ E i₀ r) := fun h => hex i₀ h.1 h.2
                  simp [this]
              rw [hz]
              split_ifs <;> [exact hprob_nn r; exact le_rfl]
    have hbound := publicCG_le_of_prob_strategy hf prob hprob_nn hprob_sum strat
      (by positivity) hwin
    exact hbound.trans_eq (inv_inv (8 * M))
  -- Pass to infimum over `M`.
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hε' : 0 < ε / 8 := by linarith
  have hne : {M : ℝ | ∃ w, IsExpectationalCert f w ∧ ∀ z, ∑ i : Fin n, w z i ≤ M}.Nonempty :=
    ⟨n, fun _ _ => 1, ⟨fun _ _ => ⟨zero_le_one, le_rfl⟩, fun x y => by
      obtain ⟨i, hi⟩ := exists_ne_of_zero_one x y
      calc (1 : ℝ) = if x.1 i ≠ y.1 i then 1 * 1 else 0 := by simp [hi]
        _ ≤ _ := Finset.single_le_sum
            (f := fun j => if x.1 j ≠ y.1 j then (1 : ℝ) * 1 else 0)
            (fun j _ => by split_ifs <;> positivity) (Finset.mem_univ i)⟩,
     fun _ => by simp⟩
  obtain ⟨M, ⟨w, hw, hM⟩, hMlt⟩ :=
    exists_lt_of_csInf_lt hne (lt_add_of_pos_right (expectationalCertificate f) hε')
  linarith [hstep w M hw hM]

/-! ## Theorem 19 (`CG^pub ≤ 3 · R`) and Proposition 20 (`CG^pub ≤ (9/2) · RS`) -/

/-- The `k`-th coordinate queried by decision tree `t` on input `x` (returning `d₀` if `t` stops
at a leaf before step `k`). -/
@[expose] def nthQuery {n : ℕ} {β : Type*} :
    DecisionTree (Fin n) β → BitString n → ℕ → Fin n → Fin n
  | .leaf _, _, _, d₀ => d₀
  | .node i _ _, _, 0, _ => i
  | .node i t₀ t₁, x, k + 1, d₀ =>
      cond (x i) (nthQuery t₁ x k d₀) (nthQuery t₀ x k d₀)

/-- If a deterministic decision tree `t` outputs different values on `x` and `y`, then there is a
step `k < t.depth` where both runs query the same coordinate `i` with `x i ≠ y i`. -/
theorem exists_nthQuery_eq_ne_of_eval_ne {n : ℕ} {β : Type*} (t : DecisionTree (Fin n) β)
    {x y : BitString n} (h : t.eval x ≠ t.eval y) (d₀ : Fin n) :
    ∃ k < t.depth, nthQuery t x k d₀ = nthQuery t y k d₀ ∧
      x (nthQuery t x k d₀) ≠ y (nthQuery t x k d₀) := by
  induction t with
  | leaf b => exact absurd rfl h
  | node i t₀ t₁ ih₀ ih₁ =>
    by_cases hxy : x i ≠ y i
    · exact ⟨0, by simp, rfl, hxy⟩
    · push Not at hxy
      cases hx : x i
      · have hy : y i = false := hxy.symm.trans hx
        have hsub : t₀.eval x ≠ t₀.eval y := by simpa [hx, hy] using h
        obtain ⟨k, hk, heq, hne⟩ := ih₀ hsub
        exact ⟨k + 1, by simp only [DecisionTree.depth_node]; omega,
          by simp [nthQuery, hx, hy, heq], by simp [nthQuery, hx, hne]⟩
      · have hy : y i = true := hxy.symm.trans hx
        have hsub : t₁.eval x ≠ t₁.eval y := by simpa [hx, hy] using h
        obtain ⟨k, hk, heq, hne⟩ := ih₁ hsub
        exact ⟨k + 1, by simp only [DecisionTree.depth_node]; omega,
          by simp [nthQuery, hx, hy, heq], by simp [nthQuery, hx, hne]⟩

/-- If a sabotage tree `t` hits a differing bit on `(x, y)`, then at step
`k = sabotageCost t x y - 1`, both runs query the same coordinate `i` with `x i ≠ y i`. -/
theorem nthQuery_sabotageCost_sub_one {n : ℕ} (t : DecisionTree (Fin n) Unit)
    {x y : BitString n} (h : SabotageHits t x y) (d₀ : Fin n) :
    nthQuery t x (sabotageCost t x y - 1) d₀ = nthQuery t y (sabotageCost t x y - 1) d₀ ∧
      x (nthQuery t x (sabotageCost t x y - 1) d₀) ≠
        y (nthQuery t x (sabotageCost t x y - 1) d₀) := by
  induction t with
  | leaf u => cases u; exact False.elim h
  | node i t₀ t₁ ih₀ ih₁ =>
    by_cases hxy : x i ≠ y i
    · simp [sabotageCost_node, hxy, nthQuery]
    · push Not at hxy
      have hcost : sabotageCost (.node i t₀ t₁) x y =
          1 + cond (x i) (sabotageCost t₁ x y) (sabotageCost t₀ x y) := by
        simp [sabotageCost_node, hxy]
      cases hx : x i
      · have hy : y i = false := hxy.symm.trans hx
        have hsub : SabotageHits t₀ x y := by
          rw [sabotageHits_node] at h
          rcases h with h' | h'
          · exact absurd hxy h'
          · rwa [hx, Bool.cond_false] at h'
        have hpos := sabotageHits_pos_cost hsub
        have hstep : sabotageCost (.node i t₀ t₁) x y - 1 = (sabotageCost t₀ x y - 1) + 1 := by
          rw [hcost, hx]; simp only [Bool.cond_false]; omega
        rw [hstep]
        simpa [nthQuery, hx, hy] using ih₀ hsub
      · have hy : y i = true := hxy.symm.trans hx
        have hsub : SabotageHits t₁ x y := by
          rw [sabotageHits_node] at h
          rcases h with h' | h'
          · exact absurd hxy h'
          · rwa [hx, Bool.cond_true] at h'
        have hpos := sabotageHits_pos_cost hsub
        have hstep : sabotageCost (.node i t₀ t₁) x y - 1 = (sabotageCost t₁ x y - 1) + 1 := by
          rw [hcost, hx]; simp only [Bool.cond_true]; omega
        rw [hstep]
        simpa [nthQuery, hx, hy] using ih₁ hsub

/-- **Theorem 19 (partial functions)**: for every nonconstant (possibly partial) Boolean function
`f`, `CG^pub(f) ≤ 3 · R_{1/3}(f)`. -/
theorem publicCG_le_three_mul_partialRandomizedComplexity {n : ℕ}
    {f : PartialBooleanFunction n} (hf : IsNonconstant f) :
    publicCG f ≤ 3 * (partialRandomizedComplexity (1 / 3 : ℝ≥0) f : ℝ) := by
  classical
  have hn : 0 < n := pos_of_isNonconstant hf
  let d₀ : Fin n := ⟨0, hn⟩
  -- Nonemptiness of the feasible depth set for `partialRandomizedComplexity`.
  have hfeas : {d : ℕ | ∃ μ : RandomizedDecisionTree (Fin n) Bool,
      PartialRandomizedComputes f μ (1 / 3 : ℝ≥0) ∧ μ.depth ≤ d}.Nonempty := by
    let fTotal : BooleanFunction n := fun x => (f x).getD false
    obtain ⟨t, ht, hd⟩ := DecisionTree.exists_computes_depth_eq_complexity fTotal
    refine ⟨t.depth, StdSimplex.single t, fun x b hb => ?_, by simp⟩
    have hev : t.eval x = b := by
      have := ht x
      simpa [fTotal, hb] using this
    have hz : StdSimplex.errorProb (fun t' : DecisionTree (Fin n) Bool => t'.eval x = b)
        (StdSimplex.single t) = 0 := by
      simp only [StdSimplex.errorProb, StdSimplex.weights_single]
      rw [Finsupp.sum_single_index (by simp)]
      simp [hev]
    rw [hz]
    exact NNReal.coe_nonneg _
  obtain ⟨μ, hμ, hdepth⟩ := Nat.sInf_mem hfeas
  set d : ℕ := partialRandomizedComplexity (1 / 3 : ℝ≥0) f
  -- First check `1 ≤ d`: a depth-0 randomized tree cannot distinguish `x₀` and `y₀`.
  have hd_pos : 1 ≤ d := by
    by_contra h0
    have hd0 : d = 0 := by omega
    have hμ0 : μ.depth = 0 := Nat.le_zero.1 (hd0 ▸ hdepth)
    obtain ⟨x₀⟩ := nonempty_zeroInputs hf
    obtain ⟨y₀⟩ := nonempty_oneInputs hf
    have heval_eq : ∀ t ∈ μ.weights.support, t.eval x₀.1 = t.eval y₀.1 := by
      intro t ht
      have htd : t.depth = 0 :=
        Nat.le_zero.1 ((RandomizedDecisionTree.depth_le_depth ht).trans_eq hμ0)
      cases t with
      | leaf b => rfl
      | node i t₀ t₁ => simp [DecisionTree.depth] at htd
    have herr_x := hμ x₀.1 false x₀.2
    have herr_y := hμ y₀.1 true y₀.2
    have hsum_err : 1 ≤
        StdSimplex.errorProb (fun t : DecisionTree (Fin n) Bool => t.eval x₀.1 = false) μ +
        StdSimplex.errorProb (fun t : DecisionTree (Fin n) Bool => t.eval y₀.1 = true) μ := by
      have hx_eq :
          StdSimplex.errorProb (fun t : DecisionTree (Fin n) Bool => t.eval x₀.1 = false) μ =
          ∑ t ∈ μ.weights.support, μ.weights t * if t.eval x₀.1 = false then 0 else 1 := by
        simp only [StdSimplex.errorProb, Finsupp.sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        by_cases h : t.eval x₀.1 = false <;> simp [h]
      have hy_eq :
          StdSimplex.errorProb (fun t : DecisionTree (Fin n) Bool => t.eval y₀.1 = true) μ =
          ∑ t ∈ μ.weights.support, μ.weights t * if t.eval y₀.1 = true then 0 else 1 := by
        simp only [StdSimplex.errorProb, Finsupp.sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        by_cases h : t.eval y₀.1 = true <;> simp [h]
      rw [hx_eq, hy_eq, ← Finset.sum_add_distrib]
      calc (1 : ℝ) = ∑ t ∈ μ.weights.support, μ.weights t := μ.total.symm
        _ ≤ _ := Finset.sum_le_sum fun t ht => by
            have heq := heval_eq t ht
            cases hx : t.eval x₀.1
            · have hy : t.eval y₀.1 = false := heq.symm.trans hx
              simp [hy]
            · have hy : t.eval y₀.1 = true := heq.symm.trans hx
              simp [hy]
    have h13 : ((1 / 3 : ℝ≥0) : ℝ) = 1 / 3 := by norm_num
    linarith
  have hd_rpos : (0 : ℝ) < d := Nat.cast_pos.2 hd_pos
  -- Finite probability space: `(t, k) ∈ μ.weights.support × Fin d`.
  let R := {t : DecisionTree (Fin n) Bool // t ∈ μ.weights.support} × Fin d
  let prob : R → ℝ := fun r => μ.weights r.1.1 * (d : ℝ)⁻¹
  have hprob_nn : ∀ r, 0 ≤ prob r := fun r =>
    mul_nonneg (μ.weights_nonneg r.1.1) (inv_nonneg.2 hd_rpos.le)
  have hprob_sum : ∑ r : R, prob r = 1 := by
    rw [Fintype.sum_prod_type]
    simp only [prob, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_inv_cancel₀ hd_rpos.ne', mul_one]
    rw [Finset.sum_coe_sort μ.weights.support (fun t => μ.weights t)]
    exact μ.total
  let strat : R → DetStrategy f := fun r =>
    (fun x => nthQuery r.1.1 x.1 r.2.1 d₀,
     fun y => nthQuery r.1.1 y.1 r.2.1 d₀)
  have hwin : ∀ (x : ZeroInputs f) (y : OneInputs f),
      (3 * (d : ℝ))⁻¹ ≤ ∑ r : R, if IsCorrect (strat r) x y then prob r else 0 := by
    intro x y
    -- Union bound: probability that `t.eval x = false ∧ t.eval y = true` is at least `1/3`.
    have hgood_prob : (1 / 3 : ℝ) ≤
        ∑ t ∈ μ.weights.support, if t.eval x.1 ≠ t.eval y.1 then μ.weights t else 0 := by
      have herr_x := hμ x.1 false x.2
      have herr_y := hμ y.1 true y.2
      have h13 : ((1 / 3 : ℝ≥0) : ℝ) = 1 / 3 := by norm_num
      rw [h13] at herr_x herr_y
      have hx_eq :
          StdSimplex.errorProb (fun t : DecisionTree (Fin n) Bool => t.eval x.1 = false) μ =
          ∑ t ∈ μ.weights.support, μ.weights t * if t.eval x.1 = false then 0 else 1 := by
        simp only [StdSimplex.errorProb, Finsupp.sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        by_cases h : t.eval x.1 = false <;> simp [h]
      have hy_eq :
          StdSimplex.errorProb (fun t : DecisionTree (Fin n) Bool => t.eval y.1 = true) μ =
          ∑ t ∈ μ.weights.support, μ.weights t * if t.eval y.1 = true then 0 else 1 := by
        simp only [StdSimplex.errorProb, Finsupp.sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        by_cases h : t.eval y.1 = true <;> simp [h]
      rw [hx_eq] at herr_x
      rw [hy_eq] at herr_y
      have hpoint : ∑ t ∈ μ.weights.support, μ.weights t ≤
          (∑ t ∈ μ.weights.support, if t.eval x.1 ≠ t.eval y.1 then μ.weights t else 0) +
          (∑ t ∈ μ.weights.support, μ.weights t * if t.eval x.1 = false then 0 else 1) +
          (∑ t ∈ μ.weights.support, μ.weights t * if t.eval y.1 = true then 0 else 1) := by
        simp only [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun t _ => ?_
        cases hx : t.eval x.1 <;> cases hy : t.eval y.1 <;> simp
      have htot : ∑ t ∈ μ.weights.support, μ.weights t = 1 := μ.total
      linarith
    rw [Fintype.sum_prod_type]
    calc (3 * (d : ℝ))⁻¹ = (1 / 3 : ℝ) * (d : ℝ)⁻¹ := by ring
      _ ≤ (∑ t ∈ μ.weights.support, if t.eval x.1 ≠ t.eval y.1 then μ.weights t else 0) *
            (d : ℝ)⁻¹ := mul_le_mul_of_nonneg_right hgood_prob (inv_nonneg.2 hd_rpos.le)
      _ = ∑ t ∈ μ.weights.support,
            if t.eval x.1 ≠ t.eval y.1 then μ.weights t * (d : ℝ)⁻¹ else 0 := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun t _ => by split_ifs <;> ring
      _ = ∑ t : {t : DecisionTree (Fin n) Bool // t ∈ μ.weights.support},
            if t.1.eval x.1 ≠ t.1.eval y.1 then μ.weights t.1 * (d : ℝ)⁻¹ else 0 :=
          (Finset.sum_coe_sort μ.weights.support _).symm
      _ ≤ ∑ t : {t : DecisionTree (Fin n) Bool // t ∈ μ.weights.support},
            ∑ k : Fin d, if IsCorrect (strat (t, k)) x y then prob (t, k) else 0 := by
          refine Finset.sum_le_sum fun t _ => ?_
          split_ifs with hne
          · obtain ⟨k, hk_lt, heq, hdiff⟩ := exists_nthQuery_eq_ne_of_eval_ne t.1 hne d₀
            have hk_d : k < d := lt_of_lt_of_le hk_lt
              ((RandomizedDecisionTree.depth_le_depth t.2).trans hdepth)
            let k' : Fin d := ⟨k, hk_d⟩
            have hcorr : IsCorrect (strat (t, k')) x y := ⟨heq, hdiff⟩
            calc μ.weights t.1 * (d : ℝ)⁻¹
                = if IsCorrect (strat (t, k')) x y then prob (t, k') else 0 := by
                  simp [hcorr, prob]
              _ ≤ ∑ j : Fin d, if IsCorrect (strat (t, j)) x y then prob (t, j) else 0 :=
                  Finset.single_le_sum
                    (f := fun j => if IsCorrect (strat (t, j)) x y then prob (t, j) else 0)
                    (fun j _ => by split_ifs <;> [exact hprob_nn (t, j); exact le_rfl])
                    (Finset.mem_univ k')
          · exact Finset.sum_nonneg fun j _ => by
              split_ifs <;> [exact hprob_nn (t, j); exact le_rfl]
  have hbound := publicCG_le_of_prob_strategy hf prob hprob_nn hprob_sum strat
    (by positivity) hwin
  exact hbound.trans_eq (inv_inv (3 * (d : ℝ)))

/-- **Theorem 19 (total functions)**: `CG^pub(f) ≤ 3 · R_{1/3}(f)` using
`Cslib.QueryComplexity.randomizedComplexity`. -/
theorem publicCG_le_three_mul_randomizedComplexity {n : ℕ} (f : BooleanFunction n)
    (hf : ∃ x y, f x ≠ f y) :
    publicCG (ofTotal f) ≤ 3 * (QueryComplexity.randomizedComplexity (1 / 3 : ℝ≥0) f : ℝ) := by
  rw [← partialRandomizedComplexity_ofTotal]
  exact publicCG_le_three_mul_partialRandomizedComplexity (isNonconstant_ofTotal hf)

/-- **Proposition 20**: for every nonconstant (possibly partial) Boolean function `f`,
`CG^pub(f) ≤ (9 / 2) · RS(f)`. -/
theorem publicCG_le_nine_halves_mul_sabotageComplexity {n : ℕ} {f : PartialBooleanFunction n}
    (hf : IsNonconstant f) :
    publicCG f ≤ (9 / 2 : ℝ) * sabotageComplexity f := by
  classical
  have hn : 0 < n := pos_of_isNonconstant hf
  let d₀ : Fin n := ⟨0, hn⟩
  -- Prove `publicCG f ≤ (9 / 2) * c` for any feasible randomized sabotage tree with cost `≤ c`.
  have hstep : ∀ (μ : StdSimplex ℝ (DecisionTree (Fin n) Unit)) (c : ℝ),
      (∀ t ∈ μ.weights.support, SabotageSolves f t) →
      (∀ (x : ZeroInputs f) (y : OneInputs f), sabotageExpectedCost μ x.1 y.1 ≤ c) →
      publicCG f ≤ (9 / 2 : ℝ) * c := by
    intro μ c hsol hc
    obtain ⟨x₀⟩ := nonempty_zeroInputs hf
    obtain ⟨y₀⟩ := nonempty_oneInputs hf
    have hc1 : 1 ≤ c := by
      have h1 : (1 : ℝ) ≤ sabotageExpectedCost μ x₀.1 y₀.1 := by
        calc (1 : ℝ) = μ.weights.sum fun _ w => w * 1 := by
              simp only [Finsupp.sum, mul_one]; exact μ.total.symm
          _ ≤ μ.weights.sum fun t w => w * (sabotageCost t x₀.1 y₀.1 : ℝ) :=
              Finset.sum_le_sum fun t ht => mul_le_mul_of_nonneg_left
                (by exact_mod_cast sabotageHits_pos_cost (hsol t ht x₀ y₀)) (μ.weights_nonneg t)
      linarith [hc x₀ y₀]
    have hc_pos : 0 < c := lt_of_lt_of_le zero_lt_one hc1
    set T : ℕ := Nat.floor (3 * c)
    have hT_ge3 : 3 ≤ T := Nat.le_floor (by norm_num; linarith)
    have hT_le : (T : ℝ) ≤ 3 * c := Nat.floor_le (by positivity)
    have h3c_lt : 3 * c < (T : ℝ) + 1 := Nat.lt_floor_add_one (3 * c)
    have hT_rpos : (0 : ℝ) < T := Nat.cast_pos.2 (by omega)
    let R := {t : DecisionTree (Fin n) Unit // t ∈ μ.weights.support} × Fin T
    let prob : R → ℝ := fun r => μ.weights r.1.1 * (T : ℝ)⁻¹
    have hprob_nn : ∀ r, 0 ≤ prob r := fun r =>
      mul_nonneg (μ.weights_nonneg r.1.1) (inv_nonneg.2 hT_rpos.le)
    have hprob_sum : ∑ r : R, prob r = 1 := by
      rw [Fintype.sum_prod_type]
      simp only [prob, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_inv_cancel₀ hT_rpos.ne', mul_one]
      rw [Finset.sum_coe_sort μ.weights.support (fun t => μ.weights t)]
      exact μ.total
    let strat : R → DetStrategy f := fun r =>
      (fun x => nthQuery r.1.1 x.1 r.2.1 d₀,
       fun y => nthQuery r.1.1 y.1 r.2.1 d₀)
    have hwin : ∀ (x : ZeroInputs f) (y : OneInputs f),
        ((9 / 2 : ℝ) * c)⁻¹ ≤ ∑ r : R, if IsCorrect (strat r) x y then prob r else 0 := by
      intro x y
      -- By Markov's inequality on `sabotageCost t x.1 y.1 ≥ T + 1`,
      -- `Pr[sabotageCost ≤ T] ≥ 2 / 3`.
      have hmarkov : (2 / 3 : ℝ) ≤
          ∑ t ∈ μ.weights.support, if sabotageCost t x.1 y.1 ≤ T then μ.weights t else 0 := by
        have htail : ((T : ℝ) + 1) *
            (∑ t ∈ μ.weights.support,
              if T < sabotageCost t x.1 y.1 then μ.weights t else 0) ≤ c := by
          rw [Finset.mul_sum]
          calc ∑ t ∈ μ.weights.support, ((T : ℝ) + 1) *
                  (if T < sabotageCost t x.1 y.1 then μ.weights t else 0)
              ≤ ∑ t ∈ μ.weights.support, μ.weights t * (sabotageCost t x.1 y.1 : ℝ) := by
                refine Finset.sum_le_sum fun t _ => ?_
                split_ifs with hlt
                · have hge : (T : ℝ) + 1 ≤ (sabotageCost t x.1 y.1 : ℝ) := by exact_mod_cast hlt
                  nlinarith [μ.weights_nonneg t]
                · rw [mul_zero]
                  exact mul_nonneg (μ.weights_nonneg t) (Nat.cast_nonneg _)
            _ = sabotageExpectedCost μ x.1 y.1 := rfl
            _ ≤ c := hc x y
        have htail_le : (∑ t ∈ μ.weights.support,
            if T < sabotageCost t x.1 y.1 then μ.weights t else 0) ≤ 1 / 3 := by
          have hnn : 0 ≤ ∑ t ∈ μ.weights.support,
              if T < sabotageCost t x.1 y.1 then μ.weights t else 0 :=
            Finset.sum_nonneg fun t _ => by split_ifs <;> [exact μ.weights_nonneg t; exact le_rfl]
          nlinarith
        have hsplit : (∑ t ∈ μ.weights.support,
              if sabotageCost t x.1 y.1 ≤ T then μ.weights t else 0) +
            (∑ t ∈ μ.weights.support,
              if T < sabotageCost t x.1 y.1 then μ.weights t else 0) = 1 := by
          rw [← Finset.sum_add_distrib]
          calc ∑ t ∈ μ.weights.support,
                  ((if sabotageCost t x.1 y.1 ≤ T then μ.weights t else 0) +
                   (if T < sabotageCost t x.1 y.1 then μ.weights t else 0))
              = ∑ t ∈ μ.weights.support, μ.weights t :=
                Finset.sum_congr rfl fun t _ => by
                  by_cases hle : sabotageCost t x.1 y.1 ≤ T
                  · have hnot : ¬ T < sabotageCost t x.1 y.1 := not_lt.2 hle
                    simp [hle, hnot]
                  · have hgt : T < sabotageCost t x.1 y.1 := lt_of_not_ge hle
                    simp [hle, hgt]
            _ = 1 := μ.total
        linarith
      rw [Fintype.sum_prod_type]
      calc ((9 / 2 : ℝ) * c)⁻¹ = (2 / 3 : ℝ) * (3 * c)⁻¹ := by field_simp [hc_pos.ne']; ring
        _ ≤ (2 / 3 : ℝ) * (T : ℝ)⁻¹ :=
            mul_le_mul_of_nonneg_left (inv_anti₀ hT_rpos hT_le) (by norm_num)
        _ ≤ (∑ t ∈ μ.weights.support, if sabotageCost t x.1 y.1 ≤ T then μ.weights t else 0) *
              (T : ℝ)⁻¹ := mul_le_mul_of_nonneg_right hmarkov (inv_nonneg.2 hT_rpos.le)
        _ = ∑ t ∈ μ.weights.support,
              if sabotageCost t x.1 y.1 ≤ T then μ.weights t * (T : ℝ)⁻¹ else 0 := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun t _ => by split_ifs <;> ring
        _ = ∑ t : {t : DecisionTree (Fin n) Unit // t ∈ μ.weights.support},
              if sabotageCost t.1 x.1 y.1 ≤ T then μ.weights t.1 * (T : ℝ)⁻¹ else 0 :=
            (Finset.sum_coe_sort μ.weights.support _).symm
        _ ≤ ∑ t : {t : DecisionTree (Fin n) Unit // t ∈ μ.weights.support},
              ∑ k : Fin T, if IsCorrect (strat (t, k)) x y then prob (t, k) else 0 := by
            refine Finset.sum_le_sum fun t _ => ?_
            split_ifs with hle
            · have hhit := hsol t.1 t.2 x y
              have hpos := sabotageHits_pos_cost hhit
              have hlt : sabotageCost t.1 x.1 y.1 - 1 < T := by omega
              let k' : Fin T := ⟨sabotageCost t.1 x.1 y.1 - 1, hlt⟩
              have hcorr : IsCorrect (strat (t, k')) x y :=
                nthQuery_sabotageCost_sub_one t.1 hhit d₀
              calc μ.weights t.1 * (T : ℝ)⁻¹
                  = if IsCorrect (strat (t, k')) x y then prob (t, k') else 0 := by
                    simp [hcorr, prob]
                _ ≤ ∑ j : Fin T, if IsCorrect (strat (t, j)) x y then prob (t, j) else 0 :=
                    Finset.single_le_sum
                      (f := fun j => if IsCorrect (strat (t, j)) x y then prob (t, j) else 0)
                      (fun j _ => by split_ifs <;> [exact hprob_nn (t, j); exact le_rfl])
                      (Finset.mem_univ k')
            · exact Finset.sum_nonneg fun j _ => by
                split_ifs <;> [exact hprob_nn (t, j); exact le_rfl]
    have hbound := publicCG_le_of_prob_strategy hf prob hprob_nn hprob_sum strat
      (by positivity) hwin
    exact hbound.trans_eq (inv_inv ((9 / 2 : ℝ) * c))
  -- Pass to infimum over `c`.
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hε' : 0 < ε / (9 / 2 : ℝ) := by linarith
  have hne : {c : ℝ | ∃ μ : StdSimplex ℝ (DecisionTree (Fin n) Unit),
      (∀ t ∈ μ.weights.support, SabotageSolves f t) ∧
      ∀ (x : ZeroInputs f) (y : OneInputs f), sabotageExpectedCost μ x.1 y.1 ≤ c}.Nonempty := by
    have h1 := one_le_sabotageComplexity hf
    rw [sabotageComplexity_eq_sInf] at h1
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty.1 hempty, Real.sInf_empty] at h1
    linarith
  obtain ⟨c, ⟨μ, hsol, hc⟩, hclt⟩ :=
    exists_lt_of_csInf_lt hne (lt_add_of_pos_right (sabotageComplexity f) hε')
  linarith [hstep μ c hsol hc]

/-! ## Lemma 32: Common-intersection hashing lemma -/

/-- **Lemma 32 (sharper linear form)**: if every `x ∈ f⁻¹(0)` has `A x` of size `L` and every
`y ∈ f⁻¹(1)` has `B y` of size `L` such that every `i ∈ A x ∩ B y` satisfies `x i ≠ y i` and
`L ≤ t * |A x ∩ B y|`, then `CG^pub(f) ≤ 8 * t`. -/
theorem publicCG_le_eight_mul_of_common_intersection {n : ℕ} {f : PartialBooleanFunction n}
    (hf : IsNonconstant f) {L : ℕ} (hL : 0 < L) {t : ℝ} (ht : 1 ≤ t)
    (A : ZeroInputs f → Finset (Fin n)) (B : OneInputs f → Finset (Fin n))
    (hA : ∀ x, (A x).card = L) (hB : ∀ y, (B y).card = L)
    (hcorr : ∀ x y, ∀ i ∈ A x ∩ B y, x.1 i ≠ y.1 i)
    (hinter : ∀ x y, (L : ℝ) ≤ t * ((A x ∩ B y).card : ℝ)) :
    publicCG f ≤ 8 * t := by
  classical
  have hn : 0 < n := pos_of_isNonconstant hf
  let d₀ : Fin n := ⟨0, hn⟩
  have hL_rpos : (0 : ℝ) < L := Nat.cast_pos.2 hL
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht
  set p : ℝ := (4 * (L : ℝ))⁻¹
  have hp_pos : 0 < p := by positivity
  have hp_le : p ≤ 1 / 4 := by
    have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
    rw [show (1 : ℝ) / 4 = (4 * 1)⁻¹ by norm_num]
    exact inv_anti₀ (by norm_num) (by linarith)
  -- Product distribution of independent Bernoulli(`p`) coins on `Fin n`.
  let prob : (Fin n → Bool) → ℝ := fun H => ∏ i : Fin n, if H i then p else 1 - p
  have hprob_nn : ∀ H, 0 ≤ prob H := fun H =>
    Finset.prod_nonneg fun i _ => by split_ifs <;> linarith
  have hprob_sum : ∑ H : Fin n → Bool, prob H = 1 := by
    have h := Fintype.prod_sum (fun (_ : Fin n) (b : Bool) => if b then p else 1 - p)
    simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, add_sub_cancel,
      Finset.prod_const_one] at h
    exact h.symm
  let strat : (Fin n → Bool) → DetStrategy f := fun H =>
    (fun x => if hne : ((A x).filter fun i => H i = true).Nonempty then
        ((A x).filter fun i => H i = true).min' hne else d₀,
     fun y => if hne : ((B y).filter fun i => H i = true).Nonempty then
        ((B y).filter fun i => H i = true).min' hne else d₀)
  have hwin : ∀ (x : ZeroInputs f) (y : OneInputs f),
      (8 * t)⁻¹ ≤ ∑ H : Fin n → Bool, if IsCorrect (strat H) x y then prob H else 0 := by
    intro x y
    let U := A x ∪ B y
    let E : Fin n → (Fin n → Bool) → Prop := fun i₀ H =>
      H i₀ = true ∧ ∀ j ∈ U.erase i₀, H j = false
    have hE_win : ∀ i₀ ∈ A x ∩ B y, ∀ H, E i₀ H → IsCorrect (strat H) x y := by
      intro i₀ hi₀ H ⟨h1, h2⟩
      have hi₀A : i₀ ∈ A x := (Finset.mem_inter.1 hi₀).1
      have hi₀B : i₀ ∈ B y := (Finset.mem_inter.1 hi₀).2
      have hFA : (A x).filter (fun i => H i = true) = {i₀} := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨hjA, hjT⟩
          by_contra hne
          have := h2 j (Finset.mem_erase.2 ⟨hne, Finset.mem_union_left _ hjA⟩)
          rw [this] at hjT; cases hjT
        · rintro rfl; exact ⟨hi₀A, h1⟩
      have hFB : (B y).filter (fun i => H i = true) = {i₀} := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨hjB, hjT⟩
          by_contra hne
          have := h2 j (Finset.mem_erase.2 ⟨hne, Finset.mem_union_right _ hjB⟩)
          rw [this] at hjT; cases hjT
        · rintro rfl; exact ⟨hi₀B, h1⟩
      have hAout : (strat H).1 x = i₀ := by
        simp only [strat, hFA, Finset.singleton_nonempty, ↓reduceDIte, Finset.min'_singleton]
      have hBout : (strat H).2 y = i₀ := by
        simp only [strat, hFB, Finset.singleton_nonempty, ↓reduceDIte, Finset.min'_singleton]
      exact ⟨hAout.trans hBout.symm, hAout ▸ hcorr x y i₀ hi₀⟩
    have hE_disj : ∀ i₁ ∈ A x ∩ B y, ∀ i₂ ∈ A x ∩ B y, ∀ H, E i₁ H → E i₂ H → i₁ = i₂ := by
      intro i₁ _ i₂ hi₂ H h1 h2
      by_contra hne
      have hi₂U : i₂ ∈ U := Finset.mem_union_left _ (Finset.mem_inter.1 hi₂).1
      have hf2 := h1.2 i₂ (Finset.mem_erase.2 ⟨Ne.symm hne, hi₂U⟩)
      rw [h2.1] at hf2; cases hf2
    have hE_prob : ∀ i₀ ∈ A x ∩ B y,
        (∑ H : Fin n → Bool, if E i₀ H then prob H else 0) =
          p * (1 - p) ^ (U.card - 1) := by
      intro i₀ hi₀
      have hi₀U : i₀ ∈ U := Finset.mem_union_left _ (Finset.mem_inter.1 hi₀).1
      let g : Fin n → Bool → ℝ := fun j b =>
        if j = i₀ then (if b then p else 0)
        else if j ∈ U then (if b then 0 else 1 - p)
        else (if b then p else 1 - p)
      have hps := Fintype.prod_sum g
      have hL : (∏ j : Fin n, ∑ b : Bool, g j b) = p * (1 - p) ^ (U.card - 1) := by
        have hfac : ∀ j : Fin n, ∑ b : Bool, g j b =
            if j = i₀ then p else if j ∈ U.erase i₀ then 1 - p else 1 := by
          intro j
          by_cases hj : j = i₀
          · subst hj; simp [g]
          · by_cases hjU : j ∈ U
            · have hm : j ∈ U.erase i₀ := Finset.mem_erase.2 ⟨hj, hjU⟩
              simp [g, hj, hjU, hm]
            · have hm : j ∉ U.erase i₀ := fun h => hjU (Finset.mem_of_mem_erase h)
              simp [g, hj, hjU, hm]
        simp_rw [hfac]
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀)]
        simp only [↓reduceIte]
        congr 1
        have hsub : U.erase i₀ ⊆ Finset.univ.erase i₀ := fun j hj =>
          Finset.mem_erase.2 ⟨Finset.ne_of_mem_erase hj, Finset.mem_univ j⟩
        rw [← Finset.prod_subset hsub]
        · calc ∏ j ∈ U.erase i₀, (if j = i₀ then p else if j ∈ U.erase i₀ then 1 - p else 1)
              = ∏ _j ∈ U.erase i₀, (1 - p) := Finset.prod_congr rfl fun j hj => by
                  simp [Finset.ne_of_mem_erase hj, hj]
            _ = (1 - p) ^ (U.card - 1) := by rw [Finset.prod_const, Finset.card_erase_of_mem hi₀U]
        · intro j hj hjnot; simp [Finset.ne_of_mem_erase hj, hjnot]
      have hR : (∑ H : Fin n → Bool, ∏ j : Fin n, g j (H j)) =
          ∑ H : Fin n → Bool, if E i₀ H then prob H else 0 := by
        refine Finset.sum_congr rfl fun H _ => ?_
        by_cases hE : E i₀ H
        · rw [ite_eq_left hE]
          refine Finset.prod_congr rfl fun j _ => ?_
          by_cases hj : j = i₀
          · subst hj; simp [g, hE.1]
          · by_cases hjU : j ∈ U
            · simp [g, hj, hjU, hE.2 j (Finset.mem_erase.2 ⟨hj, hjU⟩)]
            · simp [g, hj, hjU]
        · rw [ite_eq_right hE]
          simp only [E, not_and, not_forall] at hE
          by_cases h1 : H i₀ = true
          · obtain ⟨j, hj⟩ := hE h1
            push Not at hj
            obtain ⟨hjU, hjT⟩ := hj
            have hH : H j = true := by cases h : H j <;> simp_all
            exact Finset.prod_eq_zero (Finset.mem_univ j) (by
              simp [g, Finset.ne_of_mem_erase hjU, Finset.mem_of_mem_erase hjU, hH])
          · have hH : H i₀ = false := by cases h : H i₀ <;> simp_all
            exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [g, hH])
      linarith
    have hU_card : U.card - 1 ≤ 2 * L := by
      have h1 : U.card ≤ (A x).card + (B y).card := Finset.card_union_le (A x) (B y)
      rw [hA x, hB y] at h1
      omega
    have hpow_ge : 1 / 2 ≤ (1 - p) ^ (U.card - 1) := by
      have hW := one_sub_sum_le_prod_one_sub (Finset.range (U.card - 1)) (fun _ => p)
        (fun _ _ => hp_pos.le) (fun _ _ => by linarith)
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Finset.prod_const] at hW
      have h2L : ((U.card - 1 : ℕ) : ℝ) * p ≤ 1 / 2 := by
        calc ((U.card - 1 : ℕ) : ℝ) * p ≤ (2 * (L : ℝ)) * p := by
              gcongr; exact_mod_cast hU_card
          _ = 1 / 2 := by simp only [p]; field_simp [hL_rpos.ne']; ring
      linarith
    have hE_lb : ∀ i₀ ∈ A x ∩ B y, (8 * (L : ℝ))⁻¹ ≤
        ∑ H : Fin n → Bool, if E i₀ H then prob H else 0 := by
      intro i₀ hi₀
      rw [hE_prob i₀ hi₀]
      calc (8 * (L : ℝ))⁻¹ = p * (1 / 2) := by simp only [p]; field_simp [hL_rpos.ne']; ring
        _ ≤ p * (1 - p) ^ (U.card - 1) := mul_le_mul_of_nonneg_left hpow_ge hp_pos.le
    calc (8 * t)⁻¹
        ≤ ((A x ∩ B y).card : ℝ) * (8 * (L : ℝ))⁻¹ := by
          have := hinter x y
          rw [inv_le_iff_one_le_mul₀ (by positivity)]
          have h1 : (8 * (L : ℝ))⁻¹ * (8 * t) = t / L := by field_simp [hL_rpos.ne']
          calc (1 : ℝ) = (L : ℝ) / L := (div_self hL_rpos.ne').symm
            _ ≤ (t * ((A x ∩ B y).card : ℝ)) / L := div_le_div_of_nonneg_right this hL_rpos.le
            _ = ((A x ∩ B y).card : ℝ) * (8 * (L : ℝ))⁻¹ * (8 * t) := by
                field_simp [hL_rpos.ne']
      _ = ∑ _i₀ ∈ A x ∩ B y, (8 * (L : ℝ))⁻¹ := by simp
      _ ≤ ∑ i₀ ∈ A x ∩ B y, ∑ H : Fin n → Bool, if E i₀ H then prob H else 0 :=
          Finset.sum_le_sum hE_lb
      _ = ∑ H : Fin n → Bool, ∑ i₀ ∈ A x ∩ B y, if E i₀ H then prob H else 0 := Finset.sum_comm
      _ ≤ ∑ H : Fin n → Bool, if IsCorrect (strat H) x y then prob H else 0 := by
          refine Finset.sum_le_sum fun H _ => ?_
          by_cases hex : ∃ i₀ ∈ A x ∩ B y, E i₀ H
          · obtain ⟨i₀, hi₀, hE₀⟩ := hex
            rw [ite_eq_left (hE_win i₀ hi₀ H hE₀)]
            rw [Finset.sum_eq_single i₀]
            · simp [hE₀]
            · intro i₁ hi₁ hne
              have hnotE : ¬ E i₁ H := fun h1 => hne (hE_disj i₁ hi₁ i₀ hi₀ H h1 hE₀)
              simp [hnotE]
            · intro h'; exact absurd hi₀ h'
          · push Not at hex
            have hz : (∑ i₀ ∈ A x ∩ B y, if E i₀ H then prob H else 0) = 0 :=
              Finset.sum_eq_zero fun i₀ hi₀ => by simp [hex i₀ hi₀]
            rw [hz]
            split_ifs <;> [exact hprob_nn H; exact le_rfl]
  have hbound := publicCG_le_of_prob_strategy hf prob hprob_nn hprob_sum strat
    (by positivity) hwin
  exact hbound.trans_eq (inv_inv (8 * t))

/-- **Lemma 32 (quadratic form as stated in Section 6.2)**: `CG^pub(f) ≤ 8 * t^2`. -/
theorem publicCG_le_eight_mul_sq_of_common_intersection {n : ℕ} {f : PartialBooleanFunction n}
    (hf : IsNonconstant f) {L : ℕ} (hL : 0 < L) {t : ℝ} (ht : 1 ≤ t)
    (A : ZeroInputs f → Finset (Fin n)) (B : OneInputs f → Finset (Fin n))
    (hA : ∀ x, (A x).card = L) (hB : ∀ y, (B y).card = L)
    (hcorr : ∀ x y, ∀ i ∈ A x ∩ B y, x.1 i ≠ y.1 i)
    (hinter : ∀ x y, (L : ℝ) ≤ t * ((A x ∩ B y).card : ℝ)) :
    publicCG f ≤ 8 * t ^ 2 := by
  have h1 := publicCG_le_eight_mul_of_common_intersection hf hL ht A B hA hB hcorr hinter
  have h2 : t ≤ t ^ 2 := by nlinarith
  linarith

end Papers.lipics_itcs_2023_32
