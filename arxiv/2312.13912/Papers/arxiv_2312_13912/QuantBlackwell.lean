module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krishnendu Chatterjee, Ehsan Kafshdar
   Goharshady, Mehrdad Karrabi, Petr Novotný, Đorđe Žikelić, "Solving Long-run Average Reward
   Robust MDPs via Stochastic Games", arXiv:2312.13912, https://arxiv.org/abs/2312.13912.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_13912.RatEncoding
import Mathlib.Data.List.GetD
import Mathlib.Topology.Algebra.Polynomial

/-!
# Quantitative Rational Blackwell Threshold and Rational Separation

This module establishes explicit, quantitative polynomial-bit-length Blackwell bounds for the
induced TBSG `inducedTBSG (M.toPolytopicRMDP hM)` of any valid rational polytopic RMDP `M`:

1. **Integer polynomial `ℓ¹`-norm (`polyL1Norm`)**: subadditivity, submultiplicativity,
   determinant and adjugate coefficient bounds, and an explicit root-free interval `(0, 1 / ‖p‖₁)`
   around `0` for every nonzero `p ∈ ℤ[X]`.
2. **Cleared Cramer rationality**: clearing per-row transition and reward denominators gives
   integer polynomials `P(ε), Q(ε) ∈ ℤ[ε]` (in `ε = 1 - γ`) representing `tbsgValDiscFrom` with
   `‖P‖₁, ‖Q‖₁ ≤ K`, where `K = (N + 1)! * (3 * H)^(N + 1)`.
3. **Quantitative Blackwell threshold and rational value separation**:
   - Every pure positional long-run average value (and hence `rmdpOptValLimAvg`) is a rational
     number `p / q` with `1 ≤ q ≤ K`.
   - For all `γ ∈ [1 - 1 / (2 * K), 1)`,
     `|(1 - γ) * tbsgDiscValue G γ u - tbsgLimAvgValue G u| ≤ 4 * K^2 * (1 - γ)`.
   - For all `γ ∈ (1 - 1 / (2 * K^2), 1)`, every `γ`-optimal pure positional policy pair is
     Blackwell-optimal and long-run average optimal for `G` and `M`.
   - Setting `γ* = 1 - 1 / (16 * K^4)` (so `log₂(1 / (1 - γ*)) = O(N log(N H))`), any
     approximation to `tbsgDiscValue G γ*` within additive error `1` uniquely determines the
     exact rational value `rmdpOptValLimAvg M` and decides `rmdpOptValLimAvg M ≥ v`.
-/

public section

open Filter Polynomial Matrix Finset
open scoped Nat Topology

namespace Papers.arxiv_2312_13912

section PolyL1Norm

/-- Coefficient `ℓ¹`-norm `∑_k |p.coeff k|` of an integer polynomial `p ∈ ℤ[X]`. -/
def polyL1Norm (p : ℤ[X]) : ℕ :=
  p.support.sum fun k ↦ (p.coeff k).natAbs

/-- Evaluation of an integer polynomial `p ∈ ℤ[X]` at a real point `x ∈ ℝ`. -/
noncomputable def evalR (p : ℤ[X]) (x : ℝ) : ℝ :=
  (p.map (Int.castRingHom ℝ)).eval x

private lemma evalR_zero (x : ℝ) : evalR 0 x = 0 := by simp [evalR]
private lemma evalR_one (x : ℝ) : evalR 1 x = 1 := by simp [evalR]
private lemma evalR_C (c : ℤ) (x : ℝ) : evalR (Polynomial.C c) x = (c : ℝ) := by simp [evalR]
private lemma evalR_X (x : ℝ) : evalR Polynomial.X x = x := by simp [evalR]
private lemma evalR_add (p q : ℤ[X]) (x : ℝ) : evalR (p + q) x = evalR p x + evalR q x := by
  simp [evalR]
private lemma evalR_sub (p q : ℤ[X]) (x : ℝ) : evalR (p - q) x = evalR p x - evalR q x := by
  simp [evalR]
private lemma evalR_mul (p q : ℤ[X]) (x : ℝ) : evalR (p * q) x = evalR p x * evalR q x := by
  simp [evalR]
private lemma evalR_pow (p : ℤ[X]) (n : ℕ) (x : ℝ) : evalR (p ^ n) x = (evalR p x) ^ n := by
  simp [evalR]
private lemma evalR_monomial (k : ℕ) (c : ℤ) (x : ℝ) :
    evalR (Polynomial.monomial k c) x = (c : ℝ) * x ^ k := by
  simp [evalR, Polynomial.map_monomial, Polynomial.eval_monomial]

private lemma evalR_sum {ι : Type*} (s : Finset ι) (f : ι → ℤ[X]) (x : ℝ) :
    evalR (∑ i ∈ s, f i) x = ∑ i ∈ s, evalR (f i) x := by
  simp only [evalR, ← Polynomial.coe_evalRingHom, Polynomial.map_sum, map_sum]

private lemma evalR_continuous (p : ℤ[X]) : Continuous (evalR p) :=
  (p.map (Int.castRingHom ℝ)).continuous

private lemma evalR_zero_point (p : ℤ[X]) : evalR p 0 = (p.coeff 0 : ℝ) := by
  simp [evalR, Polynomial.coeff_zero_eq_eval_zero]

lemma polyL1Norm_zero : polyL1Norm 0 = 0 := by simp [polyL1Norm]

lemma polyL1Norm_C (c : ℤ) : polyL1Norm (Polynomial.C c) = c.natAbs := by
  by_cases h : c = 0
  · simp [polyL1Norm, h]
  · rw [polyL1Norm, Polynomial.support_C h]; simp

lemma polyL1Norm_one : polyL1Norm 1 = 1 := by
  simpa using polyL1Norm_C 1

lemma polyL1Norm_monomial (k : ℕ) (c : ℤ) : polyL1Norm (Polynomial.monomial k c) = c.natAbs := by
  by_cases h : c = 0
  · simp [polyL1Norm, h]
  · simp [polyL1Norm, Polynomial.support_monomial k h]

lemma polyL1Norm_X : polyL1Norm Polynomial.X = 1 := by
  rw [← pow_one (Polynomial.X : ℤ[X]), Polynomial.X_pow_eq_monomial, polyL1Norm_monomial]; rfl

lemma polyL1Norm_neg (p : ℤ[X]) : polyL1Norm (-p) = polyL1Norm p := by
  simp [polyL1Norm]

lemma polyL1Norm_eq_sum_of_subset {p : ℤ[X]} {s : Finset ℕ} (hs : p.support ⊆ s) :
    polyL1Norm p = s.sum fun k ↦ (p.coeff k).natAbs := by
  unfold polyL1Norm
  refine Finset.sum_subset hs fun k _ hk ↦ ?_
  rw [Polynomial.notMem_support_iff.mp hk, Int.natAbs_zero]

lemma coeff_natAbs_le_polyL1Norm (p : ℤ[X]) (k : ℕ) : (p.coeff k).natAbs ≤ polyL1Norm p := by
  by_cases hk : k ∈ p.support
  · exact Finset.single_le_sum (f := fun i ↦ (p.coeff i).natAbs) (fun _ _ ↦ Nat.zero_le _) hk
  · rw [Polynomial.notMem_support_iff.mp hk, Int.natAbs_zero]; exact Nat.zero_le _

lemma polyL1Norm_add_le (p q : ℤ[X]) : polyL1Norm (p + q) ≤ polyL1Norm p + polyL1Norm q := by
  let s := p.support ∪ q.support
  have h1 : (p + q).support ⊆ s := Polynomial.support_add
  rw [polyL1Norm_eq_sum_of_subset h1,
    polyL1Norm_eq_sum_of_subset Finset.subset_union_left,
    polyL1Norm_eq_sum_of_subset Finset.subset_union_right, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  rw [Polynomial.coeff_add]
  exact Int.natAbs_add_le _ _

lemma polyL1Norm_sub_le (p q : ℤ[X]) : polyL1Norm (p - q) ≤ polyL1Norm p + polyL1Norm q := by
  rw [sub_eq_add_neg, ← polyL1Norm_neg q]
  exact polyL1Norm_add_le p (-q)

lemma polyL1Norm_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℤ[X]) :
    polyL1Norm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, polyL1Norm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [polyL1Norm_zero]
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (polyL1Norm_add_le _ _).trans (Nat.add_le_add_left ih _)

private lemma polyL1Norm_monomial_mul (k : ℕ) (a : ℤ) (q : ℤ[X]) :
    polyL1Norm (Polynomial.monomial k a * q) ≤ a.natAbs * polyL1Norm q := by
  have hsub : (Polynomial.monomial k a * q).support ⊆ q.support.image (k + ·) := by
    intro j hj
    rw [Polynomial.mem_support_iff] at hj
    by_cases hkj : k ≤ j
    · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hkj
      rw [add_comm k r, Polynomial.coeff_monomial_mul] at hj
      have hqr : q.coeff r ≠ 0 := fun h0 ↦ hj (by simp [h0])
      exact Finset.mem_image.mpr ⟨r, Polynomial.mem_support_iff.mpr hqr, rfl⟩
    · exfalso
      apply hj
      rw [Polynomial.coeff_mul]
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      rw [Finset.mem_antidiagonal] at hx
      have hne : k ≠ x.1 := by omega
      simp [Polynomial.coeff_monomial, hne]
  rw [polyL1Norm_eq_sum_of_subset hsub,
    Finset.sum_image (fun _ _ _ _ h ↦ Nat.add_left_cancel h)]
  unfold polyL1Norm
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun r _ ↦ ?_
  rw [add_comm k r, Polynomial.coeff_monomial_mul, Int.natAbs_mul]

lemma polyL1Norm_mul_le (p q : ℤ[X]) : polyL1Norm (p * q) ≤ polyL1Norm p * polyL1Norm q := by
  conv_lhs => rw [p.as_sum_support, Finset.sum_mul]
  refine (polyL1Norm_sum_le _ _).trans ?_
  unfold polyL1Norm
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun k _ ↦ polyL1Norm_monomial_mul k (p.coeff k) q

lemma polyL1Norm_prod_le {ι : Type*} (s : Finset ι) (f : ι → ℤ[X]) :
    polyL1Norm (∏ i ∈ s, f i) ≤ ∏ i ∈ s, polyL1Norm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [polyL1Norm_one]
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (polyL1Norm_mul_le _ _).trans (Nat.mul_le_mul_left _ ih)

lemma polyL1Norm_units_smul (u : ℤˣ) (p : ℤ[X]) : polyL1Norm (u • p) = polyL1Norm p := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simp
  · simpa [Units.smul_def] using polyL1Norm_neg p

/-- Determinant `ℓ¹`-norm bound for integer polynomial matrices. -/
theorem polyL1Norm_det_le {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℤ[X])
    {B : ℕ} (hB : ∀ i j, polyL1Norm (M i j) ≤ B) :
    polyL1Norm M.det ≤ (Fintype.card ι)! * B ^ Fintype.card ι := by
  rw [Matrix.det_apply]
  refine (polyL1Norm_sum_le _ _).trans ?_
  calc ∑ σ : Equiv.Perm ι, polyL1Norm (Equiv.Perm.sign σ • ∏ i : ι, M (σ i) i)
      ≤ ∑ _σ : Equiv.Perm ι, B ^ Fintype.card ι := by
        refine Finset.sum_le_sum fun σ _ ↦ ?_
        rw [polyL1Norm_units_smul]
        refine (polyL1Norm_prod_le _ _).trans ?_
        calc ∏ i : ι, polyL1Norm (M (σ i) i)
            ≤ ∏ _i : ι, B := by gcongr with i; exact hB (σ i) i
          _ = B ^ Fintype.card ι := by simp
    _ = (Fintype.card ι)! * B ^ Fintype.card ι := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, smul_eq_mul]

/-- Adjugate entry `ℓ¹`-norm bound for integer polynomial matrices with `1 ≤ B`. -/
theorem polyL1Norm_adjugate_le {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℤ[X])
    {B : ℕ} (hB1 : 1 ≤ B) (hB : ∀ i j, polyL1Norm (M i j) ≤ B) (i j : ι) :
    polyL1Norm (M.adjugate i j) ≤ (Fintype.card ι)! * B ^ Fintype.card ι := by
  rw [Matrix.adjugate_apply]
  refine polyL1Norm_det_le _ fun r c ↦ ?_
  by_cases h : r = j
  · subst h
    simp only [Matrix.updateRow_self]
    by_cases hc : c = i
    · subst hc; simpa [Pi.single_eq_same, polyL1Norm_one] using hB1
    · simp [Pi.single_eq_of_ne hc, polyL1Norm_zero]
  · simp [Matrix.updateRow_ne h, hB r c]

lemma abs_evalR_le (p : ℤ[X]) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    |evalR p x| ≤ (polyL1Norm p : ℝ) := by
  conv_lhs => rw [p.as_sum_support, evalR_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  unfold polyL1Norm
  rw [Nat.cast_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  rw [evalR_monomial, abs_mul, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast,
    abs_of_nonneg (pow_nonneg hx0 k)]
  exact mul_le_of_le_one_right (Nat.cast_nonneg _) (pow_le_one₀ hx0 hx1)

lemma abs_evalR_sub_const_le (p : ℤ[X]) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    |evalR p x - (p.coeff 0 : ℝ)| ≤ x * (polyL1Norm p : ℝ) := by
  have hsub : evalR p x - (p.coeff 0 : ℝ) =
      ∑ k ∈ p.support.erase 0, (p.coeff k : ℝ) * x ^ k := by
    have h1 : evalR p x = ∑ k ∈ p.support, (p.coeff k : ℝ) * x ^ k := by
      conv_lhs => rw [p.as_sum_support]
      rw [evalR_sum]
      simp_rw [evalR_monomial]
    rw [h1]
    by_cases h0 : (0 : ℕ) ∈ p.support
    · rw [← Finset.add_sum_erase _ _ h0]; simp
    · rw [Polynomial.notMem_support_iff.mp h0, Finset.erase_eq_of_notMem h0]; simp
  rw [hsub]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ k ∈ p.support.erase 0, |(p.coeff k : ℝ) * x ^ k|
      ≤ ∑ k ∈ p.support.erase 0, x * ((p.coeff k).natAbs : ℝ) := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        have hk0 : 1 ≤ k := Nat.pos_of_ne_zero (Finset.ne_of_mem_erase hk)
        rw [abs_mul, abs_of_nonneg (pow_nonneg hx0 k), ← Int.cast_abs, Int.abs_eq_natAbs,
          Int.cast_natCast, mul_comm x]
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        calc x ^ k = x * x ^ (k - 1) := by
              rw [← pow_succ', Nat.sub_add_cancel hk0]
          _ ≤ x * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hx0 hx1) hx0
          _ = x := mul_one x
    _ = x * ∑ k ∈ p.support.erase 0, ((p.coeff k).natAbs : ℝ) := (Finset.mul_sum ..).symm
    _ ≤ x * (polyL1Norm p : ℝ) := by
        refine mul_le_mul_of_nonneg_left ?_ hx0
        unfold polyL1Norm
        rw [Nat.cast_sum]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
          (fun _ _ _ ↦ Nat.cast_nonneg _)

/-- Factor out `X^m` from `p ∈ ℤ[X]` when every support index is `≥ m`. -/
noncomputable def divPowX (p : ℤ[X]) (m : ℕ) : ℤ[X] :=
  ∑ k ∈ p.support, Polynomial.monomial (k - m) (p.coeff k)

private lemma mul_divPowX_eq {p : ℤ[X]} {m : ℕ} (hm : ∀ k ∈ p.support, m ≤ k) :
    Polynomial.X ^ m * divPowX p m = p := by
  unfold divPowX
  rw [Finset.mul_sum]
  conv_rhs => rw [p.as_sum_support]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Polynomial.X_pow_eq_monomial, Polynomial.monomial_mul_monomial, one_mul,
    Nat.add_sub_of_le (hm k hk)]

private lemma divPowX_coeff_zero {p : ℤ[X]} {m : ℕ} (hm : ∀ k ∈ p.support, m ≤ k) :
    (divPowX p m).coeff 0 = p.coeff m := by
  unfold divPowX
  change Polynomial.lcoeff ℤ 0 (∑ k ∈ p.support, Polynomial.monomial (k - m) (p.coeff k)) =
    p.coeff m
  rw [map_sum]
  simp only [Polynomial.lcoeff_apply]
  by_cases hm_mem : m ∈ p.support
  · rw [Finset.sum_eq_single m]
    · simp
    · intro k hk hne
      have hgt : 0 < k - m := Nat.sub_pos_of_lt (lt_of_le_of_ne (hm k hk) (Ne.symm hne))
      simp [Polynomial.coeff_monomial, hgt.ne']
    · intro h; exact absurd hm_mem h
  · rw [Polynomial.notMem_support_iff.mp hm_mem]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hne : k ≠ m := fun heq ↦ hm_mem (heq ▸ hk)
    have hgt : 0 < k - m := Nat.sub_pos_of_lt (lt_of_le_of_ne (hm k hk) (Ne.symm hne))
    simp [Polynomial.coeff_monomial, hgt.ne']

private lemma polyL1Norm_divPowX_le (p : ℤ[X]) (m : ℕ) :
    polyL1Norm (divPowX p m) ≤ polyL1Norm p := by
  unfold divPowX
  refine (polyL1Norm_sum_le _ _).trans ?_
  rw [polyL1Norm]
  exact Finset.sum_le_sum fun k _ ↦ by rw [polyL1Norm_monomial]

/-- **Explicit root-free interval for integer polynomials**: if `p ∈ ℤ[X]` is nonzero and
`0 < x < 1 / ‖p‖₁`, then `p(x) ≠ 0`. -/
theorem evalR_ne_zero_of_lt_inv_polyL1Norm {p : ℤ[X]} (hp : p ≠ 0) {x : ℝ}
    (hx0 : 0 < x) (hx : x * (polyL1Norm p : ℝ) < 1) :
    evalR p x ≠ 0 := by
  have hsupp : p.support.Nonempty := Polynomial.support_nonempty.mpr hp
  let m := p.support.min' hsupp
  have hm_mem : m ∈ p.support := Finset.min'_mem _ hsupp
  have hm_le : ∀ k ∈ p.support, m ≤ k := fun k hk ↦ Finset.min'_le _ k hk
  have hp_pos : 1 ≤ polyL1Norm p :=
    (Int.natAbs_pos.mpr (Polynomial.mem_support_iff.mp hm_mem)).trans_le
      (coeff_natAbs_le_polyL1Norm p m)
  have hx1 : x ≤ 1 := by
    have : (1 : ℝ) ≤ (polyL1Norm p : ℝ) := by exact_mod_cast hp_pos
    nlinarith
  let q := divPowX p m
  have hfac : evalR p x = x ^ m * evalR q x := by
    rw [← mul_divPowX_eq hm_le, evalR_mul, evalR_pow, evalR_X]
  have hq0 : q.coeff 0 ≠ 0 := by
    rw [divPowX_coeff_zero hm_le]; exact Polynomial.mem_support_iff.mp hm_mem
  have hq0_abs : (1 : ℝ) ≤ |(q.coeff 0 : ℝ)| := by
    have h1 : (1 : ℤ) ≤ |q.coeff 0| := Int.one_le_abs hq0
    exact_mod_cast h1
  have hdiff : |evalR q x - (q.coeff 0 : ℝ)| < 1 := by
    calc |evalR q x - (q.coeff 0 : ℝ)|
        ≤ x * (polyL1Norm q : ℝ) := abs_evalR_sub_const_le q hx0.le hx1
      _ ≤ x * (polyL1Norm p : ℝ) := by
          gcongr; exact_mod_cast polyL1Norm_divPowX_le p m
      _ < 1 := hx
  have hq_ne : evalR q x ≠ 0 := by
    intro hzero
    rw [hzero, zero_sub, abs_neg] at hdiff
    linarith
  rw [hfac]
  exact mul_ne_zero (pow_ne_zero m hx0.ne') hq_ne

/-- Quantitative rational limit and error bound for `ε * P(ε) / Q(ε)` as `ε ↘ 0` where
`P, Q ∈ ℤ[X]`, `‖P‖₁, ‖Q‖₁ ≤ K`, `Q(ε) > 0` on `(0, 1]`, and `|ε * P(ε) / Q(ε)| ≤ R`. -/
theorem rat_limit_of_poly_ratio {P Q : ℤ[X]} {K : ℕ} {g : ℝ}
    (hK : 1 ≤ K) (hPK : polyL1Norm P ≤ K) (hQK : polyL1Norm Q ≤ K)
    (hQpos : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → 0 < evalR Q ε)
    (htend : Tendsto (fun ε : ℝ ↦ ε * evalR P ε / evalR Q ε) (𝓝[>] 0) (𝓝 g)) :
    (∃ (num : ℤ) (den : ℕ), 1 ≤ den ∧ den ≤ K ∧ |num| ≤ (K : ℤ) ∧ g = (num : ℝ) / (den : ℝ)) ∧
    (∀ ε : ℝ, 0 < ε → ε ≤ 1 / (2 * (K : ℝ)) →
      |ε * evalR P ε / evalR Q ε - g| ≤ 4 * (K : ℝ) ^ 2 * ε) := by
  have hKR : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hQne : Q ≠ 0 := fun h0 ↦ by
    have := hQpos 1 zero_lt_one le_rfl; simp [h0, evalR_zero] at this
  have hQsupp : Q.support.Nonempty := Polynomial.support_nonempty.mpr hQne
  let mQ := Q.support.min' hQsupp
  have hmQ_mem : mQ ∈ Q.support := Finset.min'_mem _ hQsupp
  have hmQ_le : ∀ k ∈ Q.support, mQ ≤ k := fun k hk ↦ Finset.min'_le _ k hk
  let Q' := divPowX Q mQ
  have hQfac : ∀ ε, evalR Q ε = ε ^ mQ * evalR Q' ε := fun ε ↦ by
    rw [← mul_divPowX_eq hmQ_le, evalR_mul, evalR_pow, evalR_X]
  have hQ'0_ne : Q'.coeff 0 ≠ 0 := by
    rw [divPowX_coeff_zero hmQ_le]; exact Polynomial.mem_support_iff.mp hmQ_mem
  have hQ'0_pos : 0 < Q'.coeff 0 := by
    have hlim : Tendsto (evalR Q') (𝓝[>] 0) (𝓝 (Q'.coeff 0 : ℝ)) := by
      rw [← evalR_zero_point Q']
      exact (evalR_continuous Q').continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hnonneg : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 ≤ evalR Q' ε := by
      filter_upwards [Filter.inter_mem self_mem_nhdsWithin
        (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one))] with ε ⟨hε0, hε1⟩
      have h1 := hQpos ε hε0 hε1.le
      rw [hQfac ε] at h1
      exact (pos_of_mul_pos_right h1 (pow_pos hε0 mQ).le).le
    have hge : (0 : ℝ) ≤ (Q'.coeff 0 : ℝ) := ge_of_tendsto hlim hnonneg
    have hgeZ : 0 ≤ Q'.coeff 0 := by exact_mod_cast hge
    omega
  have hQ'K : polyL1Norm Q' ≤ K := (polyL1Norm_divPowX_le Q mQ).trans hQK
  have hQ'0_le : (Q'.coeff 0).natAbs ≤ K := (coeff_natAbs_le_polyL1Norm Q' 0).trans hQ'K
  have hQ'0_ge1 : (1 : ℝ) ≤ (Q'.coeff 0 : ℝ) := by exact_mod_cast hQ'0_pos
  have hQ'0_leK : (Q'.coeff 0 : ℝ) ≤ (K : ℝ) := by
    have h1 : Q'.coeff 0 ≤ (K : ℤ) := by
      have : (Q'.coeff 0).natAbs ≤ K := hQ'0_le
      omega
    exact_mod_cast h1
  have hQ'_lb : ∀ ε : ℝ, 0 < ε → ε ≤ 1 / (2 * (K : ℝ)) → (1 / 2 : ℝ) ≤ evalR Q' ε := by
    intro ε hε0 hεK
    have hε1 : ε ≤ 1 := hεK.trans (by rw [div_le_one (by positivity)]; linarith)
    have hdiff : |evalR Q' ε - (Q'.coeff 0 : ℝ)| ≤ 1 / 2 := by
      calc |evalR Q' ε - (Q'.coeff 0 : ℝ)|
          ≤ ε * (polyL1Norm Q' : ℝ) := abs_evalR_sub_const_le Q' hε0.le hε1
        _ ≤ ε * (K : ℝ) := by gcongr
        _ ≤ 1 / (2 * (K : ℝ)) * (K : ℝ) := by gcongr
        _ = 1 / 2 := by field_simp
    linarith [(abs_sub_le_iff.mp hdiff).2]
  by_cases hP0 : P = 0
  · have hg0 : g = 0 := by
      have ht0 : Tendsto (fun ε : ℝ ↦ ε * evalR P ε / evalR Q ε) (𝓝[>] 0) (𝓝 0) := by
        simp only [hP0, evalR_zero, mul_zero, zero_div]; exact tendsto_const_nhds
      exact tendsto_nhds_unique htend ht0
    refine ⟨⟨0, 1, le_rfl, hK, by simp, by simp [hg0]⟩, fun ε hε0 _ ↦ ?_⟩
    simp only [hP0, evalR_zero, mul_zero, zero_div, hg0, sub_zero, abs_zero]
    positivity
  · have hPsupp : P.support.Nonempty := Polynomial.support_nonempty.mpr hP0
    let mP := P.support.min' hPsupp
    have hmP_mem : mP ∈ P.support := Finset.min'_mem _ hPsupp
    have hmP_le : ∀ k ∈ P.support, mP ≤ k := fun k hk ↦ Finset.min'_le _ k hk
    let P' := divPowX P mP
    have hPfac : ∀ ε, evalR P ε = ε ^ mP * evalR P' ε := fun ε ↦ by
      rw [← mul_divPowX_eq hmP_le, evalR_mul, evalR_pow, evalR_X]
    have hP'0_ne : P'.coeff 0 ≠ 0 := by
      rw [divPowX_coeff_zero hmP_le]; exact Polynomial.mem_support_iff.mp hmP_mem
    have hP'K : polyL1Norm P' ≤ K := (polyL1Norm_divPowX_le P mP).trans hPK
    have hm_le : mQ ≤ mP + 1 := by
      by_contra hgt
      push Not at hgt
      let d := mQ - (mP + 1)
      have hd1 : 1 ≤ d := by omega
      have hlim_num : Tendsto (evalR P') (𝓝[>] 0) (𝓝 (P'.coeff 0 : ℝ)) := by
        rw [← evalR_zero_point P']
        exact (evalR_continuous P').continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have hlim_den : Tendsto (evalR Q') (𝓝[>] 0) (𝓝 (Q'.coeff 0 : ℝ)) := by
        rw [← evalR_zero_point Q']
        exact (evalR_continuous Q').continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have hlim_ratio : Tendsto (fun ε : ℝ ↦ evalR P' ε / evalR Q' ε) (𝓝[>] 0)
          (𝓝 ((P'.coeff 0 : ℝ) / (Q'.coeff 0 : ℝ))) :=
        hlim_num.div hlim_den (by exact_mod_cast hQ'0_pos.ne')
      have hlim_zero : Tendsto (fun ε : ℝ ↦ ε ^ d * (ε * evalR P ε / evalR Q ε)) (𝓝[>] 0)
          (𝓝 0) := by
        have h1 : Tendsto (fun ε : ℝ ↦ ε ^ d) (𝓝[>] 0) (𝓝 (0 ^ d)) :=
          ((continuous_pow d).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        rw [zero_pow (by omega)] at h1
        simpa using h1.mul htend
      have heq_ev : (fun ε : ℝ ↦ ε ^ d * (ε * evalR P ε / evalR Q ε)) =ᶠ[𝓝[>] 0]
          (fun ε : ℝ ↦ evalR P' ε / evalR Q' ε) := by
        filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
        rw [hPfac ε, hQfac ε]
        have hpow : mQ = d + (mP + 1) := by omega
        have hpow_eq : ε ^ mQ = ε ^ d * (ε * ε ^ mP) := by
          rw [hpow, pow_add, pow_succ']
        rw [hpow_eq]
        have h1 : ε ^ d ≠ 0 := pow_ne_zero _ hε.ne'
        have h2 : ε ≠ 0 := hε.ne'
        have h3 : ε ^ mP ≠ 0 := pow_ne_zero _ hε.ne'
        field_simp
      have hEq0 : (P'.coeff 0 : ℝ) / (Q'.coeff 0 : ℝ) = 0 :=
        tendsto_nhds_unique (hlim_ratio.congr' heq_ev.symm) hlim_zero
      have : (P'.coeff 0 : ℝ) = 0 := (div_eq_zero_iff.mp hEq0).resolve_right (by positivity)
      exact hP'0_ne (by exact_mod_cast this)
    by_cases hmeq : mQ = mP + 1
    · have hratio : ∀ ε : ℝ, 0 < ε → ε * evalR P ε / evalR Q ε = evalR P' ε / evalR Q' ε := by
        intro ε hε
        rw [hPfac ε, hQfac ε, hmeq, pow_succ']
        have h1 : ε ≠ 0 := hε.ne'
        have h2 : ε ^ mP ≠ 0 := pow_ne_zero _ hε.ne'
        field_simp
      have hlim_ratio : Tendsto (fun ε : ℝ ↦ evalR P' ε / evalR Q' ε) (𝓝[>] 0)
          (𝓝 ((P'.coeff 0 : ℝ) / (Q'.coeff 0 : ℝ))) := by
        have h1 : Tendsto (evalR P') (𝓝[>] 0) (𝓝 (P'.coeff 0 : ℝ)) := by
          rw [← evalR_zero_point P']
          exact (evalR_continuous P').continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        have h2 : Tendsto (evalR Q') (𝓝[>] 0) (𝓝 (Q'.coeff 0 : ℝ)) := by
          rw [← evalR_zero_point Q']
          exact (evalR_continuous Q').continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        exact h1.div h2 (by exact_mod_cast hQ'0_pos.ne')
      have hg_eq : g = (P'.coeff 0 : ℝ) / (Q'.coeff 0 : ℝ) := by
        refine tendsto_nhds_unique htend (hlim_ratio.congr' ?_)
        filter_upwards [self_mem_nhdsWithin] with ε hε
        exact (hratio ε hε).symm
      have hP'0_le : |P'.coeff 0| ≤ (K : ℤ) := by
        have h1 : (P'.coeff 0).natAbs ≤ K := (coeff_natAbs_le_polyL1Norm P' 0).trans hP'K
        rw [Int.abs_eq_natAbs]; exact_mod_cast h1
      have hQtoNat1 : 1 ≤ (Q'.coeff 0).toNat := by omega
      have hQtoNatK : (Q'.coeff 0).toNat ≤ K := by
        have h1 : (Q'.coeff 0).natAbs ≤ K := hQ'0_le
        have h2 : (Q'.coeff 0).toNat = (Q'.coeff 0).natAbs := by omega
        omega
      refine ⟨⟨P'.coeff 0, (Q'.coeff 0).toNat, hQtoNat1, hQtoNatK, hP'0_le, ?_⟩,
        fun ε hε0 hεK ↦ ?_⟩
      · rw [hg_eq]; congr 1; exact_mod_cast (Int.toNat_of_nonneg hQ'0_pos.le).symm
      · have hε1 : ε ≤ 1 := hεK.trans (by rw [div_le_one (by positivity)]; linarith)
        have hQlb := hQ'_lb ε hε0 hεK
        have hQpos' : 0 < evalR Q' ε := by linarith
        rw [hratio ε hε0, hg_eq]
        have hid : evalR P' ε / evalR Q' ε - (P'.coeff 0 : ℝ) / (Q'.coeff 0 : ℝ) =
            ((evalR P' ε - (P'.coeff 0 : ℝ)) * (Q'.coeff 0 : ℝ) -
              (P'.coeff 0 : ℝ) * (evalR Q' ε - (Q'.coeff 0 : ℝ))) /
              (evalR Q' ε * (Q'.coeff 0 : ℝ)) := by
          have h1 : evalR Q' ε ≠ 0 := hQpos'.ne'
          have h2 : (Q'.coeff 0 : ℝ) ≠ 0 := by positivity
          field_simp; ring
        rw [hid, abs_div, abs_of_pos (mul_pos hQpos' (by positivity))]
        have hnum : |(evalR P' ε - (P'.coeff 0 : ℝ)) * (Q'.coeff 0 : ℝ) -
            (P'.coeff 0 : ℝ) * (evalR Q' ε - (Q'.coeff 0 : ℝ))| ≤ 2 * (K : ℝ) ^ 2 * ε := by
          have h1 : |evalR P' ε - (P'.coeff 0 : ℝ)| ≤ ε * (K : ℝ) :=
            (abs_evalR_sub_const_le P' hε0.le hε1).trans
              (mul_le_mul_of_nonneg_left (by exact_mod_cast hP'K) hε0.le)
          have h2 : |evalR Q' ε - (Q'.coeff 0 : ℝ)| ≤ ε * (K : ℝ) :=
            (abs_evalR_sub_const_le Q' hε0.le hε1).trans
              (mul_le_mul_of_nonneg_left (by exact_mod_cast hQ'K) hε0.le)
          have hP0R : |(P'.coeff 0 : ℝ)| ≤ (K : ℝ) := by exact_mod_cast hP'0_le
          have hQ0R : |(Q'.coeff 0 : ℝ)| ≤ (K : ℝ) := by
            rw [abs_of_pos (by positivity)]; exact hQ'0_leK
          calc _ ≤ |evalR P' ε - (P'.coeff 0 : ℝ)| * |(Q'.coeff 0 : ℝ)| +
                |(P'.coeff 0 : ℝ)| * |evalR Q' ε - (Q'.coeff 0 : ℝ)| := by
                simpa only [abs_mul] using
                  abs_sub ((evalR P' ε - (P'.coeff 0 : ℝ)) * (Q'.coeff 0 : ℝ))
                    ((P'.coeff 0 : ℝ) * (evalR Q' ε - (Q'.coeff 0 : ℝ)))
            _ ≤ (ε * (K : ℝ)) * (K : ℝ) + (K : ℝ) * (ε * (K : ℝ)) :=
                add_le_add (mul_le_mul h1 hQ0R (abs_nonneg _) (by positivity))
                  (mul_le_mul hP0R h2 (abs_nonneg _) (by positivity))
            _ = 2 * (K : ℝ) ^ 2 * ε := by ring
        have hden : (1 / 2 : ℝ) ≤ evalR Q' ε * (Q'.coeff 0 : ℝ) := by nlinarith
        calc _ ≤ (2 * (K : ℝ) ^ 2 * ε) / (1 / 2) :=
              div_le_div₀ (by positivity) hnum (by positivity) hden
          _ = 4 * (K : ℝ) ^ 2 * ε := by ring
    · have hmlt : mQ < mP + 1 := lt_of_le_of_ne hm_le hmeq
      let d := (mP + 1) - mQ
      have hd1 : 1 ≤ d := by omega
      have hratio : ∀ ε : ℝ, 0 < ε →
          ε * evalR P ε / evalR Q ε = ε ^ d * (evalR P' ε / evalR Q' ε) := by
        intro ε hε
        rw [hPfac ε, hQfac ε]
        have hpow : mP + 1 = d + mQ := by omega
        have hpow_eq : ε * ε ^ mP = ε ^ d * ε ^ mQ := by
          rw [← pow_succ', hpow, pow_add]
        have h1 : ε ^ mQ ≠ 0 := pow_ne_zero _ hε.ne'
        calc ε * (ε ^ mP * evalR P' ε) / (ε ^ mQ * evalR Q' ε)
            = (ε * ε ^ mP) * evalR P' ε / (ε ^ mQ * evalR Q' ε) := by ring
          _ = (ε ^ d * ε ^ mQ) * evalR P' ε / (ε ^ mQ * evalR Q' ε) := by rw [hpow_eq]
          _ = ε ^ d * (evalR P' ε / evalR Q' ε) := by field_simp
      have hg_eq : g = 0 := by
        have h1 : Tendsto (fun ε : ℝ ↦ ε ^ d) (𝓝[>] 0) (𝓝 0) := by
          have hc : Tendsto (fun ε : ℝ ↦ ε ^ d) (𝓝[>] 0) (𝓝 ((0 : ℝ) ^ d)) :=
            ((continuous_pow d).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
          rwa [zero_pow (by omega : d ≠ 0)] at hc
        have h2 : Tendsto (fun ε : ℝ ↦ evalR P' ε / evalR Q' ε) (𝓝[>] 0)
            (𝓝 ((P'.coeff 0 : ℝ) / (Q'.coeff 0 : ℝ))) := by
          have ha : Tendsto (evalR P') (𝓝[>] 0) (𝓝 (P'.coeff 0 : ℝ)) := by
            rw [← evalR_zero_point P']
            exact (evalR_continuous P').continuousAt.tendsto.mono_left nhdsWithin_le_nhds
          have hb : Tendsto (evalR Q') (𝓝[>] 0) (𝓝 (Q'.coeff 0 : ℝ)) := by
            rw [← evalR_zero_point Q']
            exact (evalR_continuous Q').continuousAt.tendsto.mono_left nhdsWithin_le_nhds
          exact ha.div hb (by exact_mod_cast hQ'0_pos.ne')
        have hmul0 : Tendsto (fun ε : ℝ ↦ ε ^ d * (evalR P' ε / evalR Q' ε)) (𝓝[>] 0) (𝓝 0) := by
          simpa using h1.mul h2
        refine tendsto_nhds_unique htend (hmul0.congr' ?_)
        filter_upwards [self_mem_nhdsWithin] with ε hε
        exact (hratio ε hε).symm
      refine ⟨⟨0, 1, le_rfl, hK, by simp, by simp [hg_eq]⟩, fun ε hε0 hεK ↦ ?_⟩
      have hε1 : ε ≤ 1 := hεK.trans (by rw [div_le_one (by positivity)]; linarith)
      have hQlb := hQ'_lb ε hε0 hεK
      rw [hratio ε hε0, hg_eq, sub_zero, abs_mul, abs_div,
        abs_of_pos (pow_pos hε0 d), abs_of_pos (by linarith : 0 < evalR Q' ε)]
      have hεd : ε ^ d ≤ ε := by
        calc ε ^ d = ε * ε ^ (d - 1) := by rw [← pow_succ', Nat.sub_add_cancel hd1]
          _ ≤ ε * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hε0.le hε1) hε0.le
          _ = ε := mul_one ε
      have hPb : |evalR P' ε| ≤ (K : ℝ) :=
        (abs_evalR_le P' hε0.le hε1).trans (by exact_mod_cast hP'K)
      calc ε ^ d * (|evalR P' ε| / evalR Q' ε)
          ≤ ε * ((K : ℝ) / (1 / 2)) :=
            mul_le_mul hεd (div_le_div₀ (by positivity) hPb (by positivity) hQlb)
              (by positivity) hε0.le
        _ = 2 * (K : ℝ) * ε := by ring
        _ ≤ 4 * (K : ℝ) ^ 2 * ε := by
            have hK2 : (K : ℝ) ≤ (K : ℝ) ^ 2 := by nlinarith
            nlinarith

end PolyL1Norm

section QuantitativeBlackwell

/-- Maximum magnitude bound `H ≥ 1` across all reward numerators, reward denominators, and
polytope vertex weight sums of a `RatPolytopicRMDP`. -/
def RatPolytopicRMDP.coeffBound (M : RatPolytopicRMDP) : ℕ :=
  let rewMax :=
    ((List.range M.nStates).flatMap fun s ↦
      (List.range M.nActions).map fun a ↦
        max (M.rewardAt s a).1.natAbs (M.rewardAt s a).2.natAbs).foldl max 1
  let vertMax :=
    ((List.range M.nStates).flatMap fun s ↦
      (List.range M.nActions).flatMap fun a ↦
        (M.vertsAt s a).map fun w ↦ w.sum.natAbs).foldl max 1
  max rewMax vertMax

private lemma le_foldl_max_init (l : List ℕ) (a : ℕ) : a ≤ l.foldl max a := by
  induction l generalizing a with
  | nil => exact le_rfl
  | cons x xs ih => exact (le_max_left a x).trans (ih _)

private lemma mem_le_foldl_max {l : List ℕ} {x a : ℕ} (hx : x ∈ l) : x ≤ l.foldl max a := by
  induction l generalizing a with
  | nil => cases hx
  | cons y ys ih =>
    rcases List.mem_cons.mp hx with rfl | hys
    · exact (le_max_right a x).trans (le_foldl_max_init ys _)
    · exact ih hys

lemma RatPolytopicRMDP.one_le_coeffBound (M : RatPolytopicRMDP) : 1 ≤ M.coeffBound :=
  (le_foldl_max_init _ 1).trans (le_max_left _ _)

lemma RatPolytopicRMDP.rewardAt_le_coeffBound (M : RatPolytopicRMDP)
    {s a : ℕ} (hs : s < M.nStates) (ha : a < M.nActions) :
    (M.rewardAt s a).1.natAbs ≤ M.coeffBound ∧ (M.rewardAt s a).2.natAbs ≤ M.coeffBound := by
  have hmem : max (M.rewardAt s a).1.natAbs (M.rewardAt s a).2.natAbs ∈
      (List.range M.nStates).flatMap fun s' ↦
        (List.range M.nActions).map fun a' ↦
          max (M.rewardAt s' a').1.natAbs (M.rewardAt s' a').2.natAbs :=
    List.mem_flatMap.mpr ⟨s, List.mem_range.mpr hs,
      List.mem_map.mpr ⟨a, List.mem_range.mpr ha, rfl⟩⟩
  have hle : max (M.rewardAt s a).1.natAbs (M.rewardAt s a).2.natAbs ≤ M.coeffBound :=
    (mem_le_foldl_max (a := 1) hmem).trans (le_max_left _ _)
  exact ⟨(le_max_left _ _).trans hle, (le_max_right _ _).trans hle⟩

lemma RatPolytopicRMDP.vertSum_le_coeffBound (M : RatPolytopicRMDP)
    {s a : ℕ} (hs : s < M.nStates) (ha : a < M.nActions) {w : List ℤ} (hw : w ∈ M.vertsAt s a) :
    w.sum.natAbs ≤ M.coeffBound := by
  have hmem : w.sum.natAbs ∈
      (List.range M.nStates).flatMap fun s' ↦
        (List.range M.nActions).flatMap fun a' ↦
          (M.vertsAt s' a').map fun w' ↦ w'.sum.natAbs :=
    List.mem_flatMap.mpr ⟨s, List.mem_range.mpr hs,
      List.mem_flatMap.mpr ⟨a, List.mem_range.mpr ha, List.mem_map.mpr ⟨w, hw, rfl⟩⟩⟩
  exact (mem_le_foldl_max hmem).trans (le_max_right _ _)

/-- Number of states `N = n * (1 + m)` in the induced TBSG `inducedTBSG (M.toPolytopicRMDP hM)`. -/
def RatPolytopicRMDP.inducedStateCount (M : RatPolytopicRMDP) : ℕ :=
  M.nStates + M.nStates * M.nActions

/-- Explicit polynomial `ℓ¹`-norm bound `K = (N + 1)! * (3 * H)^(N + 1)` for cleared Cramer
determinant and adjugate polynomials of `inducedTBSG (M.toPolytopicRMDP hM)`. -/
def RatPolytopicRMDP.blackwellPolyBound (M : RatPolytopicRMDP) : ℕ :=
  (M.inducedStateCount + 1)! * (3 * M.coeffBound) ^ (M.inducedStateCount + 1)

/-- Explicit quantitative Blackwell discount gap `ε* = 1 / (16 * K^4)` (`γ* = 1 - ε*`). -/
noncomputable def RatPolytopicRMDP.quantBlackwellEps (M : RatPolytopicRMDP) : ℝ :=
  1 / (16 * (M.blackwellPolyBound : ℝ) ^ 4)

/-- Explicit quantitative Blackwell discount factor `γ* = 1 - 1 / (16 * K^4) ∈ (0, 1)`. -/
noncomputable def RatPolytopicRMDP.quantBlackwellGamma (M : RatPolytopicRMDP) : ℝ :=
  1 - M.quantBlackwellEps

lemma RatPolytopicRMDP.inducedStateCount_eq (M : RatPolytopicRMDP) :
    M.inducedStateCount = M.nStates + M.nStates * M.nActions := by rfl

lemma RatPolytopicRMDP.blackwellPolyBound_le_pow (M : RatPolytopicRMDP) :
    M.blackwellPolyBound ≤
      (3 * (M.inducedStateCount + 1) * M.coeffBound) ^ (M.inducedStateCount + 1) := by
  unfold blackwellPolyBound
  have hfac : (M.inducedStateCount + 1)! ≤ (M.inducedStateCount + 1) ^ (M.inducedStateCount + 1) :=
    Nat.factorial_le_pow (M.inducedStateCount + 1)
  calc (M.inducedStateCount + 1)! * (3 * M.coeffBound) ^ (M.inducedStateCount + 1)
      ≤ (M.inducedStateCount + 1) ^ (M.inducedStateCount + 1) *
          (3 * M.coeffBound) ^ (M.inducedStateCount + 1) := Nat.mul_le_mul_right _ hfac
    _ = ((M.inducedStateCount + 1) * (3 * M.coeffBound)) ^ (M.inducedStateCount + 1) :=
        (mul_pow _ _ _).symm
    _ = (3 * (M.inducedStateCount + 1) * M.coeffBound) ^ (M.inducedStateCount + 1) := by ring

lemma RatPolytopicRMDP.one_sub_quantBlackwellGamma (M : RatPolytopicRMDP) :
    1 - M.quantBlackwellGamma = 1 / (16 * (M.blackwellPolyBound : ℝ) ^ 4) := by
  unfold quantBlackwellGamma quantBlackwellEps; ring

lemma RatPolytopicRMDP.one_le_blackwellPolyBound (M : RatPolytopicRMDP) :
    1 ≤ M.blackwellPolyBound := by
  unfold blackwellPolyBound
  have h1 : 1 ≤ (M.inducedStateCount + 1)! := Nat.factorial_pos _
  have h2 : 1 ≤ (3 * M.coeffBound) ^ (M.inducedStateCount + 1) :=
    Nat.one_le_pow _ _ (by have := M.one_le_coeffBound; omega)
  exact Nat.mul_pos h1 h2

lemma RatPolytopicRMDP.quantBlackwellEps_pos (M : RatPolytopicRMDP) :
    0 < M.quantBlackwellEps := by
  unfold quantBlackwellEps
  have hK : (1 : ℝ) ≤ (M.blackwellPolyBound : ℝ) := by exact_mod_cast M.one_le_blackwellPolyBound
  positivity

lemma RatPolytopicRMDP.quantBlackwellGamma_mem (M : RatPolytopicRMDP) :
    0 ≤ M.quantBlackwellGamma ∧ M.quantBlackwellGamma < 1 := by
  have hK : (1 : ℝ) ≤ (M.blackwellPolyBound : ℝ) := by exact_mod_cast M.one_le_blackwellPolyBound
  have hε0 : 0 < M.quantBlackwellEps := M.quantBlackwellEps_pos
  have hε1 : M.quantBlackwellEps ≤ 1 / 16 := by
    unfold quantBlackwellEps
    have hK4 : (1 : ℝ) ≤ (M.blackwellPolyBound : ℝ) ^ 4 := one_le_pow₀ hK
    have : (16 : ℝ) ≤ 16 * (M.blackwellPolyBound : ℝ) ^ 4 := by linarith
    exact one_div_le_one_div_of_le (by norm_num) this
  unfold quantBlackwellGamma
  constructor <;> linarith

/-- Cleared integer polynomial representation in `ε = 1 - γ` of `tbsgValDiscFrom` for any pure
positional policy pair `(σ, π)` in `inducedTBSG (M.toPolytopicRMDP hM)`. -/
theorem exists_int_poly_rep_inducedTBSG (M : RatPolytopicRMDP) (hM : M.isValid = true)
    [Nonempty (Fin M.nActions)]
    (σ : PurePosMaxPolicy (inducedTBSG (M.toPolytopicRMDP hM)))
    (π : PurePosMinPolicy (inducedTBSG (M.toPolytopicRMDP hM))) :
    let _ : Nonempty (Fin M.nActions) := ⟨⟨0, M.nActions_pos hM⟩⟩
    let G := inducedTBSG (M.toPolytopicRMDP hM)
    ∃ (P : InducedState (Fin M.nStates) (Fin M.nActions) → ℤ[X]) (Q : ℤ[X]),
      polyL1Norm Q ≤ M.blackwellPolyBound ∧
      (∀ u, polyL1Norm (P u) ≤ M.blackwellPolyBound) ∧
      (∀ ε : ℝ, 0 < ε → ε ≤ 1 → 0 < evalR Q ε) ∧
      (∀ (γ : ℝ), 0 ≤ γ → γ < 1 → ∀ (u),
        tbsgValDiscFrom G γ u σ.toMaxPolicy π.toMinPolicy =
          evalR (P u) (1 - γ) / evalR Q (1 - γ)) := by
  classical
  let _ : Nonempty (Fin M.nActions) := ⟨⟨0, M.nActions_pos hM⟩⟩
  let Mr := M.toPolytopicRMDP hM
  let G := inducedTBSG Mr
  let _ : DecidableEq (InducedState (Fin M.nStates) (Fin M.nActions)) := Classical.decEq _
  -- Extract concrete integer weight list for each Min state `(s, a)`.
  have hex_w : ∀ (sa : Fin M.nStates × Fin M.nActions),
      ∃ w ∈ M.vertsAt sa.1.1 sa.2.1,
        ∀ s' : Fin M.nStates,
          pmfToReal (G.trans (Sum.inr sa) (tbsgPureAction G σ π (Sum.inr sa))) (Sum.inl s') =
            (w.getD s'.1 0 : ℝ) / (w.sum : ℝ) := by
    intro sa
    have hact := tbsgPureAction_mem_avail G σ π (Sum.inr sa)
    rw [inducedTBSG_avail_inr] at hact
    obtain ⟨v, hv_eq⟩ := hact
    obtain ⟨w, hw_mem, hw_eq⟩ := (M.mem_vertices_toPolytopicRMDP hM sa.1 sa.2 v.1).mp v.2
    refine ⟨w, hw_mem, fun s' ↦ ?_⟩
    rw [hv_eq, inducedTBSG_trans_inr]
    have hmap : pmfToReal (v.1.map (Sum.inl : Fin M.nStates →
        InducedState (Fin M.nStates) (Fin M.nActions))) (Sum.inl s') = pmfToReal v.1 s' := by
      rw [pmfToReal_eq, pmfToReal_eq]; simp [PMF.map_apply]
    rw [hmap, hw_eq, pmfToReal_ratWeightsToPMF]
  let wMin : Fin M.nStates × Fin M.nActions → List ℤ := fun sa ↦ (hex_w sa).choose
  have hwMin_mem : ∀ sa, wMin sa ∈ M.vertsAt sa.1.1 sa.2.1 := fun sa ↦ (hex_w sa).choose_spec.1
  have hwMin_eq : ∀ sa s',
      pmfToReal (G.trans (Sum.inr sa) (tbsgPureAction G σ π (Sum.inr sa))) (Sum.inl s') =
        ((wMin sa).getD s'.1 0 : ℝ) / ((wMin sa).sum : ℝ) := fun sa ↦ (hex_w sa).choose_spec.2
  -- Extract concrete action `aMax s : Fin M.nActions` at each Max state `Sum.inl s`.
  have hex_a : ∀ s : Fin M.nStates,
      ∃ a : Fin M.nActions, tbsgPureAction G σ π (Sum.inl s) = Sum.inl a := by
    intro s
    have hact := tbsgPureAction_mem_avail G σ π (Sum.inl s)
    rw [inducedTBSG_avail_inl, Finset.mem_map] at hact
    obtain ⟨a, _, ha⟩ := hact
    exact ⟨a, ha.symm⟩
  let aMax : Fin M.nStates → Fin M.nActions := fun s ↦ (hex_a s).choose
  have haMax_eq : ∀ s, tbsgPureAction G σ π (Sum.inl s) = Sum.inl (aMax s) :=
    fun s ↦ (hex_a s).choose_spec
  -- Positive integer row scaling `cRow u` (`1 ≤ cRow u ≤ H`): `rDen` at Max, `w.sum` at Min.
  let cRow : InducedState (Fin M.nStates) (Fin M.nActions) → ℤ
    | Sum.inl s => (M.rewardAt s.1 (aMax s).1).2
    | Sum.inr sa => (wMin sa).sum
  have hcRow_pos : ∀ u, 0 < cRow u := by
    rintro (s | sa)
    · exact M.rewardAt_den_pos hM s (aMax s)
    · exact (M.vertsAt_valid hM sa.1 sa.2 (hwMin_mem sa)).2.2
  have hcRow_le : ∀ u, (cRow u).natAbs ≤ M.coeffBound := by
    rintro (s | sa)
    · exact (M.rewardAt_le_coeffBound s.2 (aMax s).2).2
    · exact M.vertSum_le_coeffBound sa.1.2 sa.2.2 (hwMin_mem sa)
  -- Integer transition numerator `pNum u v` with `0 ≤ pNum u v ≤ cRow u` and `P(u,v) = pNum/cRow`.
  let pNum : InducedState (Fin M.nStates) (Fin M.nActions) →
      InducedState (Fin M.nStates) (Fin M.nActions) → ℤ
    | Sum.inl s, Sum.inr sa => if sa = (s, aMax s) then cRow (Sum.inl s) else 0
    | Sum.inl _, Sum.inl _ => 0
    | Sum.inr sa, Sum.inl s' => (wMin sa).getD s'.1 0
    | Sum.inr _, Sum.inr _ => 0
  have hpNum_le : ∀ u v, (pNum u v).natAbs ≤ M.coeffBound := by
    rintro (s | sa) (s' | sb)
    · simp [pNum]
    · simp only [pNum]
      split_ifs
      · exact hcRow_le (Sum.inl s)
      · simp
    · simp only [pNum]
      have hval := M.vertsAt_valid hM sa.1 sa.2 (hwMin_mem sa)
      have hnonneg : 0 ≤ (wMin sa).getD s'.1 0 := by
        by_cases hj : s'.1 < (wMin sa).length
        · rw [List.getD_eq_getElem _ _ hj]; exact hval.2.1 _ (List.getElem_mem hj)
        · rw [List.getD_eq_default _ _ (not_lt.mp hj)]
      have hle_sum : (wMin sa).getD s'.1 0 ≤ (wMin sa).sum := by
        have hlt : s'.1 < (wMin sa).length := by rw [hval.1]; exact s'.2
        rw [List.getD_eq_getElem _ _ hlt]
        have hmem := List.getElem_mem hlt
        have hle_list : ∀ l : List ℤ, (∀ x ∈ l, 0 ≤ x) → ∀ y ∈ l, y ≤ l.sum := by
          intro l hl; induction l with
          | nil => intro _ hy; cases hy
          | cons z zs ih =>
            intro y hy
            have hz : 0 ≤ z := hl z (List.mem_cons_self ..)
            have hzs : 0 ≤ zs.sum := List.sum_nonneg fun t ht ↦ hl t (List.mem_cons_of_mem _ ht)
            rcases List.mem_cons.mp hy with rfl | hmem'
            · simp only [List.sum_cons]; linarith
            · have := ih (fun t ht ↦ hl t (List.mem_cons_of_mem _ ht)) y hmem'
              simp only [List.sum_cons]; linarith
        exact hle_list _ hval.2.1 _ hmem
      have hnat : ((wMin sa).getD s'.1 0).natAbs ≤ (wMin sa).sum.natAbs := by omega
      exact hnat.trans (M.vertSum_le_coeffBound sa.1.2 sa.2.2 (hwMin_mem sa))
    · simp [pNum]
  have hpNum_eq : ∀ u v, (pNum u v : ℝ) =
      (cRow u : ℝ) * purePosTransMatrix G σ π u v := by
    rintro (s | sa) (s' | sb)
    · simp only [pNum, Int.cast_zero, purePosTransMatrix_apply, haMax_eq s, G,
        inducedTBSG_trans_inl, pmfToReal_eq]
      simp [PMF.pure_apply]
    · simp only [pNum, purePosTransMatrix_apply, haMax_eq s, G, inducedTBSG_trans_inl,
        pmfToReal_eq]
      by_cases h : sb = (s, aMax s)
      · subst h; simp
      · have hne : (Sum.inr sb : InducedState (Fin M.nStates) (Fin M.nActions)) ≠
            Sum.inr (s, aMax s) := fun heq ↦ h (Sum.inr.inj heq)
        simp [h, PMF.pure_apply_of_ne _ _ hne]
    · simp only [pNum, cRow, purePosTransMatrix_apply, hwMin_eq sa s']
      have hpos : (0 : ℝ) < ((wMin sa).sum : ℝ) := by exact_mod_cast hcRow_pos (Sum.inr sa)
      field_simp
    · simp only [pNum, Int.cast_zero, purePosTransMatrix_apply]
      have hact := tbsgPureAction_mem_avail G σ π (Sum.inr sa)
      rw [inducedTBSG_avail_inr] at hact
      obtain ⟨v, hv_eq⟩ := hact
      rw [hv_eq, inducedTBSG_trans_inr]
      rw [pmfToReal_eq]; simp [PMF.map_apply]
  -- Integer cleared reward vector `bInt u` with `|bInt u| ≤ 2 * H` and `bInt u = cRow u * r u`.
  let bInt : InducedState (Fin M.nStates) (Fin M.nActions) → ℤ
    | Sum.inl s => 2 * (M.rewardAt s.1 (aMax s).1).1
    | Sum.inr _ => 0
  have hbInt_le : ∀ u, (bInt u).natAbs ≤ 2 * M.coeffBound := by
    rintro (s | sa)
    · simp only [bInt, Int.natAbs_mul]
      exact Nat.mul_le_mul_left 2 (M.rewardAt_le_coeffBound s.2 (aMax s).2).1
    · simp [bInt]
  have hbInt_eq : ∀ u, (bInt u : ℝ) = (cRow u : ℝ) * purePosRewardVec G σ π u := by
    rintro (s | sa)
    · simp only [bInt, cRow, purePosRewardVec_apply, haMax_eq s, G, Mr, inducedTBSG_reward_inl,
        RatPolytopicRMDP.reward_toPolytopicRMDP]
      have hpos : (0 : ℝ) < ((M.rewardAt s.1 (aMax s).1).2 : ℝ) := by
        exact_mod_cast M.rewardAt_den_pos hM s (aMax s)
      push_cast; field_simp
    · simp only [bInt, Int.cast_zero, purePosRewardVec_apply]
      have hact := tbsgPureAction_mem_avail G σ π (Sum.inr sa)
      rw [inducedTBSG_avail_inr] at hact
      obtain ⟨v, hv_eq⟩ := hact
      rw [hv_eq, inducedTBSG_reward_inr, mul_zero]
  -- Shifted integer polynomial matrix `M_shift(ε) = diag(cRow) * (I - (1 - ε) * P)` in `ℤ[X]`.
  let Mshift : Matrix (InducedState (Fin M.nStates) (Fin M.nActions))
      (InducedState (Fin M.nStates) (Fin M.nActions)) ℤ[X] :=
    Matrix.of fun u v ↦
      Polynomial.C ((if u = v then cRow u else 0) - pNum u v) +
        Polynomial.monomial 1 (pNum u v)
  have hMshift_norm : ∀ u v, polyL1Norm (Mshift u v) ≤ 3 * M.coeffBound := by
    intro u v
    simp only [Mshift, Matrix.of_apply]
    refine (polyL1Norm_add_le _ _).trans ?_
    rw [polyL1Norm_C, polyL1Norm_monomial]
    have h1 : ((if u = v then cRow u else 0) - pNum u v).natAbs ≤ 2 * M.coeffBound := by
      refine (Int.natAbs_sub_le _ _).trans ?_
      have hdiag : (if u = v then cRow u else 0).natAbs ≤ M.coeffBound := by
        split_ifs
        · exact hcRow_le u
        · simp
      have hp := hpNum_le u v
      omega
    have hp := hpNum_le u v
    omega
  have hMshift_eval : ∀ ε : ℝ,
      (Polynomial.evalRingHom ε).mapMatrix
        (Mshift.map (Polynomial.mapRingHom (Int.castRingHom ℝ))) =
        Matrix.diagonal (fun u ↦ (cRow u : ℝ)) * (1 - (1 - ε) • purePosTransMatrix G σ π) := by
    intro ε
    ext u v
    simp only [Mshift, Matrix.map_apply, RingHom.mapMatrix_apply, Matrix.of_apply,
      Polynomial.coe_evalRingHom, Polynomial.coe_mapRingHom, Polynomial.map_add,
      Polynomial.map_C, Polynomial.map_monomial, Polynomial.eval_add, Polynomial.eval_C,
      Polynomial.eval_monomial, pow_one, Matrix.diagonal_mul, Matrix.sub_apply, Matrix.one_apply,
      Matrix.smul_apply, smul_eq_mul, Int.coe_castRingHom]
    rw [Int.cast_sub, apply_ite Int.cast, Int.cast_zero, hpNum_eq u v]
    split_ifs <;> ring
  let Q : ℤ[X] := Mshift.det
  let P : InducedState (Fin M.nStates) (Fin M.nActions) → ℤ[X] :=
    Mshift.adjugate *ᵥ (fun u ↦ Polynomial.C (bInt u))
  have hcard : Fintype.card (InducedState (Fin M.nStates) (Fin M.nActions)) =
      M.inducedStateCount := by
    change Fintype.card (Fin M.nStates ⊕ (Fin M.nStates × Fin M.nActions)) = _
    simp [RatPolytopicRMDP.inducedStateCount, Fintype.card_sum, Fintype.card_prod]
  have h3H1 : 1 ≤ 3 * M.coeffBound := by have := M.one_le_coeffBound; omega
  have hQ_norm : polyL1Norm Q ≤ M.blackwellPolyBound := by
    unfold Q RatPolytopicRMDP.blackwellPolyBound
    refine (polyL1Norm_det_le Mshift hMshift_norm).trans ?_
    rw [hcard]
    exact Nat.mul_le_mul (Nat.factorial_le (Nat.le_succ _))
      (Nat.pow_le_pow_right h3H1 (Nat.le_succ _))
  have hP_norm : ∀ u, polyL1Norm (P u) ≤ M.blackwellPolyBound := by
    intro u
    unfold P RatPolytopicRMDP.blackwellPolyBound
    simp only [Matrix.mulVec, dotProduct]
    refine (polyL1Norm_sum_le _ _).trans ?_
    calc ∑ v, polyL1Norm (Mshift.adjugate u v * Polynomial.C (bInt v))
        ≤ ∑ _v : InducedState (Fin M.nStates) (Fin M.nActions),
            (M.inducedStateCount ! * (3 * M.coeffBound) ^ M.inducedStateCount) *
              (2 * M.coeffBound) := by
          refine Finset.sum_le_sum fun v _ ↦ ?_
          refine (polyL1Norm_mul_le _ _).trans ?_
          rw [polyL1Norm_C]
          refine Nat.mul_le_mul ?_ (hbInt_le v)
          simpa only [hcard] using polyL1Norm_adjugate_le Mshift h3H1 hMshift_norm u v
      _ = M.inducedStateCount *
            (M.inducedStateCount ! * (3 * M.coeffBound) ^ M.inducedStateCount *
              (2 * M.coeffBound)) := by
          rw [Finset.sum_const, Finset.card_univ, hcard, smul_eq_mul]
      _ ≤ (M.inducedStateCount + 1)! * (3 * M.coeffBound) ^ (M.inducedStateCount + 1) := by
          rw [Nat.factorial_succ, pow_succ]
          have h1 : M.inducedStateCount ≤ M.inducedStateCount + 1 := Nat.le_succ _
          have h2 : 2 * M.coeffBound ≤ 3 * M.coeffBound := by omega
          calc M.inducedStateCount *
                (M.inducedStateCount ! * (3 * M.coeffBound) ^ M.inducedStateCount *
                  (2 * M.coeffBound))
              = (M.inducedStateCount * M.inducedStateCount !) *
                  ((3 * M.coeffBound) ^ M.inducedStateCount * (2 * M.coeffBound)) := by ring
            _ ≤ ((M.inducedStateCount + 1) * M.inducedStateCount !) *
                  ((3 * M.coeffBound) ^ M.inducedStateCount * (3 * M.coeffBound)) :=
                Nat.mul_le_mul (Nat.mul_le_mul_right _ h1) (Nat.mul_le_mul_left _ h2)
  have hQ_eval : ∀ ε : ℝ, evalR Q ε =
      (∏ u, (cRow u : ℝ)) * (1 - (1 - ε) • purePosTransMatrix G σ π).det := by
    intro ε
    have h1 : evalR Q ε =
        ((Polynomial.evalRingHom ε).mapMatrix
          (Mshift.map (Polynomial.mapRingHom (Int.castRingHom ℝ)))).det := by
      unfold Q evalR
      rw [← Polynomial.coe_evalRingHom, ← Polynomial.coe_mapRingHom,
        RingHom.map_det, RingHom.map_det]
      rfl
    rw [h1, hMshift_eval ε, Matrix.det_mul, Matrix.det_diagonal]
  have hQ_pos : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → 0 < evalR Q ε := by
    intro ε hε0 hε1
    rw [hQ_eval ε]
    refine mul_pos (Finset.prod_pos fun u _ ↦ by exact_mod_cast hcRow_pos u) ?_
    have hγ0 : 0 ≤ 1 - ε := by linarith
    have hγ1 : 1 - ε < 1 := by linarith
    have hne_all : ∀ t : ℝ, 0 ≤ t → t < 1 → (1 - t • purePosTransMatrix G σ π).det ≠ 0 := by
      intro t ht0 ht1 hzero
      obtain ⟨w, hw0, hw⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hzero
      let _ : Nonempty (InducedState (Fin M.nStates) (Fin M.nActions)) :=
        ⟨Sum.inl ⟨0, M.nStates_pos hM⟩⟩
      let Mmax := Finset.univ.sup' Finset.univ_nonempty (fun s ↦ |w s|)
      have hMpos : 0 < Mmax := by
        obtain ⟨s, hs⟩ : ∃ s, w s ≠ 0 := Function.ne_iff.mp hw0
        exact lt_of_lt_of_le (abs_pos.mpr hs)
          (Finset.le_sup' (f := fun s ↦ |w s|) (Finset.mem_univ s))
      have hMle : Mmax ≤ t * Mmax := by
        refine Finset.sup'_le _ _ fun s _ ↦ ?_
        rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec] at hw
        have hws := congrFun hw s
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Matrix.mulVec,
          dotProduct, purePosTransMatrix_apply] at hws
        have hweq : w s = t * ∑ s', pmfToReal (G.trans s (tbsgPureAction G σ π s)) s' * w s' := by
          linarith
        rw [hweq, abs_mul, abs_of_nonneg ht0]
        gcongr
        calc |∑ s', pmfToReal (G.trans s (tbsgPureAction G σ π s)) s' * w s'|
            ≤ ∑ s', pmfToReal (G.trans s (tbsgPureAction G σ π s)) s' * Mmax := by
              refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
              gcongr with s'
              rw [abs_mul, abs_of_nonneg (pmfToReal_nonneg _ _)]
              gcongr
              · exact pmfToReal_nonneg _ _
              · exact Finset.le_sup' (f := fun s ↦ |w s|) (Finset.mem_univ s')
          _ = Mmax := by rw [← Finset.sum_mul, sum_pmfToReal, one_mul]
      nlinarith
    have hcont : Continuous (fun t : ℝ ↦ (1 - t • purePosTransMatrix G σ π).det) := by
      have h1 : ∀ t : ℝ, (1 - t • purePosTransMatrix G σ π).det =
          evalR Q (1 - t) / ∏ u, (cRow u : ℝ) := by
        intro t
        have hprod_ne : (∏ u, (cRow u : ℝ)) ≠ 0 :=
          (Finset.prod_pos fun u _ ↦ by exact_mod_cast hcRow_pos u).ne'
        rw [hQ_eval (1 - t), sub_sub_cancel, mul_div_cancel_left₀ _ hprod_ne]
      simp_rw [h1]
      exact ((evalR_continuous Q).comp (continuous_const.sub continuous_id)).div_const _
    by_contra hle
    push Not at hle
    have h0 : (1 - (0 : ℝ) • purePosTransMatrix G σ π).det = 1 := by simp
    obtain ⟨c, hc, hce⟩ := intermediate_value_Icc' hγ0 hcont.continuousOn
      ⟨hle, by rw [h0]; exact zero_le_one⟩
    exact hne_all c hc.1 (lt_of_le_of_lt hc.2 hγ1) hce
  refine ⟨P, Q, hQ_norm, hP_norm, hQ_pos, fun γ hγ0 hγ1 u ↦ ?_⟩
  let Aγ := 1 - γ • purePosTransMatrix G σ π
  let D := Matrix.diagonal (fun s ↦ (cRow s : ℝ))
  let v := fun s ↦ tbsgValDiscFrom G γ s σ.toMaxPolicy π.toMinPolicy
  have hlin : (D * Aγ) *ᵥ v = (fun s ↦ (bInt s : ℝ)) := by
    rw [← Matrix.mulVec_mulVec, purePos_discValue_linear_eq G hγ0 hγ1 σ π]
    ext s
    simp [D, Matrix.mulVec_diagonal, hbInt_eq s]
  have hmul : (D * Aγ).adjugate *ᵥ ((D * Aγ) *ᵥ v) = (D * Aγ).det • v := by
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
  rw [hlin] at hmul
  have hMev : (Polynomial.evalRingHom (1 - γ)).mapMatrix
      (Mshift.map (Polynomial.mapRingHom (Int.castRingHom ℝ))) = D * Aγ := by
    simpa [Aγ, D, sub_sub_cancel] using hMshift_eval (1 - γ)
  have hPev : evalR (P u) (1 - γ) = ((D * Aγ).adjugate *ᵥ (fun s ↦ (bInt s : ℝ))) u := by
    unfold P
    rw [Matrix.mulVec, dotProduct, evalR_sum]
    simp only [evalR]
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Polynomial.map_mul, Polynomial.eval_mul, Polynomial.map_C, Polynomial.eval_C]
    congr 1
    have hadj : (Mshift.map (Polynomial.mapRingHom (Int.castRingHom ℝ))).adjugate =
        Mshift.adjugate.map (Polynomial.mapRingHom (Int.castRingHom ℝ)) :=
      (RingHom.map_adjugate (Polynomial.mapRingHom (Int.castRingHom ℝ)) Mshift).symm
    have h2 : ((Polynomial.evalRingHom (1 - γ)).mapMatrix
        (Mshift.map (Polynomial.mapRingHom (Int.castRingHom ℝ)))).adjugate u s =
        ((Mshift.adjugate u s).map (Int.castRingHom ℝ)).eval (1 - γ) := by
      rw [← RingHom.map_adjugate, hadj]
      simp [RingHom.mapMatrix_apply, Matrix.map_apply]
    rw [← h2, hMev]
  have hQev : evalR Q (1 - γ) = (D * Aγ).det := by
    simpa [Aγ, D, sub_sub_cancel, Matrix.det_mul, Matrix.det_diagonal] using hQ_eval (1 - γ)
  have hQne : (D * Aγ).det ≠ 0 :=
    hQev ▸ (hQ_pos (1 - γ) (by linarith) (by linarith)).ne'
  have hu := congrFun hmul u
  simp only [Pi.smul_apply, smul_eq_mul] at hu
  rw [hPev, hQev, hu, mul_div_cancel_left₀ _ hQne]

/-- Rational denominator bound and quantitative `(1 - γ) v_γ` proximity for every pure positional
policy pair `(σ, π)` in `inducedTBSG (M.toPolytopicRMDP hM)`. -/
theorem tbsgValLimAvgFrom_rat_and_disc_approx (M : RatPolytopicRMDP) (hM : M.isValid = true)
    [Nonempty (Fin M.nActions)]
    (σ : PurePosMaxPolicy (inducedTBSG (M.toPolytopicRMDP hM)))
    (π : PurePosMinPolicy (inducedTBSG (M.toPolytopicRMDP hM)))
    (u : InducedState (Fin M.nStates) (Fin M.nActions)) :
    let _ : Nonempty (Fin M.nActions) := ⟨⟨0, M.nActions_pos hM⟩⟩
    let G := inducedTBSG (M.toPolytopicRMDP hM)
    let K := M.blackwellPolyBound
    (∃ (num : ℤ) (den : ℕ), 1 ≤ den ∧ den ≤ K ∧ |num| ≤ (K : ℤ) ∧
      tbsgValLimAvgFrom G u σ.toMaxPolicy π.toMinPolicy = (num : ℝ) / (den : ℝ)) ∧
    (∀ (γ : ℝ), 0 ≤ γ → γ < 1 →
      1 - 1 / (2 * (K : ℝ)) ≤ γ →
      |(1 - γ) * tbsgValDiscFrom G γ u σ.toMaxPolicy π.toMinPolicy -
        tbsgValLimAvgFrom G u σ.toMaxPolicy π.toMinPolicy| ≤ 4 * (K : ℝ) ^ 2 * (1 - γ)) := by
  let _ : Nonempty (Fin M.nActions) := ⟨⟨0, M.nActions_pos hM⟩⟩
  let G := inducedTBSG (M.toPolytopicRMDP hM)
  let K := M.blackwellPolyBound
  obtain ⟨P, Q, hQK, hPK, hQpos, hrep⟩ := exists_int_poly_rep_inducedTBSG M hM σ π
  -- Build the 1-action restriction `G1` where both players are fixed to `(σ, π)`.
  let G1 : TBSG (InducedState (Fin M.nStates) (Fin M.nActions))
      (InducedAction (M.toPolytopicRMDP hM)) :=
    { isMax := G.isMax
      avail := fun s ↦ {tbsgPureAction G σ π s}
      avail_nonempty := fun _ ↦ Finset.singleton_nonempty _
      trans := G.trans
      reward := G.reward
      init := G.init }
  let σ1 : PurePosMaxPolicy G1 :=
    ⟨fun s _ ↦ tbsgPureAction G σ π s, fun _ _ ↦ Finset.mem_singleton_self _⟩
  let π1 : PurePosMinPolicy G1 :=
    ⟨fun s _ ↦ tbsgPureAction G σ π s, fun _ _ ↦ Finset.mem_singleton_self _⟩
  have hact1 : ∀ s, tbsgPureAction G1 σ1 π1 s = tbsgPureAction G σ π s := by
    intro s
    by_cases hm : G.isMax s = true
    · exact tbsgPureAction_of_isMax G1 σ1 π1 s hm
    · exact tbsgPureAction_of_isMin G1 σ1 π1 s (Bool.eq_false_iff.mpr hm)
  have hdisc1 : ∀ (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (s),
      tbsgDiscValue G1 hγ0 hγ1 s = tbsgValDiscFrom G γ s σ.toMaxPolicy π.toMinPolicy := by
    intro γ hγ0 hγ1 s
    have huniq : ∀ s', bellmanStep G1 γ (fun t ↦ tbsgValDiscFrom G γ t σ.toMaxPolicy π.toMinPolicy)
        s' (tbsgPureAction G σ π s') = tbsgValDiscFrom G γ s' σ.toMaxPolicy π.toMinPolicy := by
      intro s'
      have hlin := congrFun (purePos_discValue_linear_eq G hγ0 hγ1 σ π) s'
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec] at hlin
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
        purePosTransMatrix_apply, purePosRewardVec_apply] at hlin
      rw [bellmanStep_eq]
      change G.reward s' (tbsgPureAction G σ π s') + γ *
          ∑ t, pmfToReal (G.trans s' (tbsgPureAction G σ π s')) t *
            tbsgValDiscFrom G γ t σ.toMaxPolicy π.toMinPolicy = _
      linarith
    have hfp : Function.IsFixedPt (shapleyOp G1 γ)
        (fun t ↦ tbsgValDiscFrom G γ t σ.toMaxPolicy π.toMinPolicy) := by
      ext s'
      by_cases hm : G1.isMax s' = true
      · rw [shapleyOp_of_isMax G1 γ _ s' hm]; simp [G1, huniq s']
      · rw [shapleyOp_of_isMin G1 γ _ s' (Bool.eq_false_iff.mpr hm)]; simp [G1, huniq s']
    let v := fun t ↦ tbsgValDiscFrom G γ t σ.toMaxPolicy π.toMinPolicy
    have hd : dist (tbsgDiscValue G1 hγ0 hγ1) v ≤ γ * dist (tbsgDiscValue G1 hγ0 hγ1) v := by
      calc dist (tbsgDiscValue G1 hγ0 hγ1) v
          = dist (shapleyOp G1 γ (tbsgDiscValue G1 hγ0 hγ1)) (shapleyOp G1 γ v) := by
            rw [shapleyOp_tbsgDiscValue G1 hγ0 hγ1, hfp]
        _ ≤ γ * dist (tbsgDiscValue G1 hγ0 hγ1) v :=
            (shapleyOp_contracting G1 hγ0 hγ1).2.dist_le_mul _ _
    have h0 : dist (tbsgDiscValue G1 hγ0 hγ1) v = 0 := by
      nlinarith [dist_nonneg (x := tbsgDiscValue G1 hγ0 hγ1) (y := v)]
    exact congrFun (dist_eq_zero.mp h0) s
  have hdisc1_val : ∀ (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (s),
      tbsgValDiscFrom G1 γ s σ1.toMaxPolicy π1.toMinPolicy =
        tbsgDiscValue G1 hγ0 hγ1 s := by
    intro γ hγ0 hγ1 s
    refine tbsgValDiscFrom_eq_of_bellman G1 hγ0 hγ1 s σ1.toMaxPolicy π1.toMinPolicy
      (tbsgDiscValue G1 hγ0 hγ1) fun _ s' a ha ↦ ?_
    rw [tbsgActionDist_purePos, PMF.support_pure, Set.mem_singleton_iff] at ha
    have hfun : tbsgDiscValue G1 hγ0 hγ1 =
        fun t ↦ tbsgValDiscFrom G γ t σ.toMaxPolicy π.toMinPolicy :=
      funext (hdisc1 γ hγ0 hγ1)
    rw [ha, hact1 s', hfun]
    have hlin := congrFun (purePos_discValue_linear_eq G hγ0 hγ1 σ π) s'
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec] at hlin
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
      purePosTransMatrix_apply, purePosRewardVec_apply] at hlin
    rw [bellmanStep_eq]
    change G.reward s' (tbsgPureAction G σ π s') + γ *
        ∑ t, pmfToReal (G.trans s' (tbsgPureAction G σ π s')) t *
          tbsgValDiscFrom G γ t σ.toMaxPolicy π.toMinPolicy =
        tbsgValDiscFrom G γ s' σ.toMaxPolicy π.toMinPolicy
    linarith
  obtain ⟨g, h, htend_g, _, hmax_eq, _, hmin_eq⟩ :=
    exists_multichain_bellman_tbsg G1 le_rfl zero_lt_one σ1 π1
      (fun γ hγ0 hγ1 _ s ↦ hdisc1_val γ hγ0 hγ1 s)
  have hbell_eq : ∀ s',
      (∑ t, pmfToReal (G.trans s' (tbsgPureAction G σ π s')) t * g t) = g s' ∧
      G.reward s' (tbsgPureAction G σ π s') +
        ∑ t, pmfToReal (G.trans s' (tbsgPureAction G σ π s')) t * h t = g s' + h s' := by
    intro s'
    by_cases hm : G.isMax s' = true
    · exact hmax_eq s' hm
    · exact hmin_eq s' (Bool.eq_false_iff.mpr hm)
  have hg_eq : g u = tbsgValLimAvgFrom G u σ.toMaxPolicy π.toMinPolicy := by
    have hge : g u ≤ tbsgValLimAvgFrom G u σ.toMaxPolicy π.toMinPolicy :=
      tbsgValLimAvgFrom_ge_of_bellman G u σ.toMaxPolicy π.toMinPolicy g h
        (fun _ s' a ha ↦ by
          rw [tbsgActionDist_purePos, PMF.support_pure, Set.mem_singleton_iff] at ha
          subst ha; exact (hbell_eq s').1.ge)
        (fun _ s' a ha ↦ by
          rw [tbsgActionDist_purePos, PMF.support_pure, Set.mem_singleton_iff] at ha
          subst ha; exact (hbell_eq s').2.ge)
    have hle : tbsgValLimAvgFrom G u σ.toMaxPolicy π.toMinPolicy ≤ g u :=
      tbsgValLimAvgFrom_le_of_bellman G u σ.toMaxPolicy π.toMinPolicy g h
        (fun _ s' a ha ↦ by
          rw [tbsgActionDist_purePos, PMF.support_pure, Set.mem_singleton_iff] at ha
          subst ha; exact (hbell_eq s').1.le)
        (fun _ s' a ha ↦ by
          rw [tbsgActionDist_purePos, PMF.support_pure, Set.mem_singleton_iff] at ha
          subst ha; exact (hbell_eq s').2.le)
    linarith
  have hsub_tend : Tendsto (fun ε : ℝ ↦ 1 - ε) (𝓝[>] 0) (𝓝[<] 1) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hc : Tendsto (fun ε : ℝ ↦ 1 - ε) (𝓝 0) (𝓝 (1 - 0)) :=
        (continuous_const.sub continuous_id).continuousAt.tendsto
      simpa using hc.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      change 1 - ε < 1; linarith
  have htend_ε : Tendsto (fun ε : ℝ ↦ ε * evalR (P u) ε / evalR Q ε) (𝓝[>] 0) (𝓝 (g u)) := by
    have h1 := (htend_g u).comp hsub_tend
    refine h1.congr' ?_
    filter_upwards [Filter.inter_mem self_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one))] with ε ⟨hε0, hε1⟩
    have h0 : 0 < ε := hε0
    have h1' : ε < 1 := hε1
    simp only [Function.comp_apply, sub_sub_cancel]
    rw [hdisc1_val (1 - ε) (by linarith) (by linarith) u,
      hdisc1 (1 - ε) (by linarith) (by linarith) u,
      hrep (1 - ε) (by linarith) (by linarith) u, sub_sub_cancel, mul_div_assoc]
  obtain ⟨hrat, happrox⟩ := rat_limit_of_poly_ratio M.one_le_blackwellPolyBound (hPK u) hQK
    hQpos htend_ε
  change (∃ (num : ℤ) (den : ℕ), 1 ≤ den ∧ den ≤ K ∧ |num| ≤ (K : ℤ) ∧
      tbsgValLimAvgFrom G u σ.toMaxPolicy π.toMinPolicy = (num : ℝ) / (den : ℝ)) ∧ _
  rw [← hg_eq]
  refine ⟨hrat, fun γ hγ0 hγ1 hγlo ↦ ?_⟩
  have hε0 : 0 < 1 - γ := sub_pos.mpr hγ1
  have hεK : 1 - γ ≤ 1 / (2 * (K : ℝ)) := by linarith
  have h2 := happrox (1 - γ) hε0 hεK
  rw [hrep γ hγ0 hγ1 u, ← mul_div_assoc]
  exact h2

/-- **Quantitative optimal value rationality & discount proximity**: for any valid
`RatPolytopicRMDP` `M`, every state value `tbsgLimAvgValue G u` (and `rmdpOptValLimAvg`) is a
rational number `num / den` with `1 ≤ den ≤ K`, and for all `γ ∈ [1 - 1 / (2 * K), 1)`,
`|(1 - γ) * tbsgDiscValue G γ u - tbsgLimAvgValue G u| ≤ 4 * K^2 * (1 - γ)`. -/
theorem tbsgLimAvgValue_rat_and_disc_approx (M : RatPolytopicRMDP) (hM : M.isValid = true)
    (u : InducedState (Fin M.nStates) (Fin M.nActions)) :
    let _ : Nonempty (Fin M.nActions) := ⟨⟨0, M.nActions_pos hM⟩⟩
    let G := inducedTBSG (M.toPolytopicRMDP hM)
    let K := M.blackwellPolyBound
    (∃ (num : ℤ) (den : ℕ), 1 ≤ den ∧ den ≤ K ∧ |num| ≤ (K : ℤ) ∧
      tbsgLimAvgValue G u = (num : ℝ) / (den : ℝ)) ∧
    (∀ (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1),
      1 - 1 / (2 * (K : ℝ)) ≤ γ →
      |(1 - γ) * tbsgDiscValue G hγ0 hγ1 u - tbsgLimAvgValue G u| ≤
        4 * (K : ℝ) ^ 2 * (1 - γ)) := by
  let _ : Nonempty (Fin M.nActions) := ⟨⟨0, M.nActions_pos hM⟩⟩
  let G := inducedTBSG (M.toPolytopicRMDP hM)
  let K := M.blackwellPolyBound
  obtain ⟨σL, πL, hσL_opt, hπL_opt, _, _, _⟩ := tbsg_limAvg_pure_positional_determinacy G
  have hvalL : tbsgLimAvgValue G u = tbsgValLimAvgFrom G u σL.toMaxPolicy πL.toMinPolicy :=
    (le_antisymm (hπL_opt u σL.toMaxPolicy) (hσL_opt u πL.toMinPolicy)).symm
  refine ⟨?_, fun γ hγ0 hγ1 hγlo ↦ ?_⟩
  · rw [hvalL]
    exact (tbsgValLimAvgFrom_rat_and_disc_approx M hM σL πL u).1
  · obtain ⟨σD, πD, hσD_opt, hπD_opt, _, _, _, _⟩ := tbsg_disc_pure_positional_determinacy G hγ0 hγ1
    have hvalD : tbsgDiscValue G hγ0 hγ1 u =
        tbsgValDiscFrom G γ u σD.toMaxPolicy πD.toMinPolicy :=
      (le_antisymm (hπD_opt u σD.toMaxPolicy) (hσD_opt u πD.toMinPolicy)).symm
    have hε0 : 0 ≤ 1 - γ := sub_nonneg.mpr hγ1.le
    have h1 := (tbsgValLimAvgFrom_rat_and_disc_approx M hM σL πD u).2 γ hγ0 hγ1 hγlo
    have h2 := (tbsgValLimAvgFrom_rat_and_disc_approx M hM σD πL u).2 γ hγ0 hγ1 hγlo
    have hlo : tbsgLimAvgValue G u - (1 - γ) * tbsgDiscValue G hγ0 hγ1 u ≤
        4 * (K : ℝ) ^ 2 * (1 - γ) := by
      have ha : tbsgLimAvgValue G u ≤ tbsgValLimAvgFrom G u σL.toMaxPolicy πD.toMinPolicy :=
        hσL_opt u πD.toMinPolicy
      have hb : tbsgValDiscFrom G γ u σL.toMaxPolicy πD.toMinPolicy ≤
          tbsgDiscValue G hγ0 hγ1 u := hπD_opt u σL.toMaxPolicy
      have hc : (1 - γ) * tbsgValDiscFrom G γ u σL.toMaxPolicy πD.toMinPolicy ≤
          (1 - γ) * tbsgDiscValue G hγ0 hγ1 u := mul_le_mul_of_nonneg_left hb hε0
      linarith [(abs_sub_le_iff.mp h1).2]
    have hhi : (1 - γ) * tbsgDiscValue G hγ0 hγ1 u - tbsgLimAvgValue G u ≤
        4 * (K : ℝ) ^ 2 * (1 - γ) := by
      have ha : tbsgValLimAvgFrom G u σD.toMaxPolicy πL.toMinPolicy ≤ tbsgLimAvgValue G u :=
        hπL_opt u σD.toMaxPolicy
      have hb : tbsgDiscValue G hγ0 hγ1 u ≤
          tbsgValDiscFrom G γ u σD.toMaxPolicy πL.toMinPolicy := hσD_opt u πL.toMinPolicy
      have hc : (1 - γ) * tbsgDiscValue G hγ0 hγ1 u ≤
          (1 - γ) * tbsgValDiscFrom G γ u σD.toMaxPolicy πL.toMinPolicy :=
        mul_le_mul_of_nonneg_left hb hε0
      linarith [(abs_sub_le_iff.mp h2).1]
    exact abs_sub_le_iff.mpr ⟨hhi, hlo⟩

/-- **Explicit Quantitative Blackwell Optimality**: for any valid `RatPolytopicRMDP` `M`, every
discount factor `γ₁ ∈ (1 - 1 / (2 * K^2), 1)` (in particular `γ* = M.quantBlackwellGamma`) is
above the Blackwell threshold: any pure positional Max policy `σ` that is `γ₁`-optimal for
`inducedTBSG (M.toPolytopicRMDP hM)` (equivalently `∀ u π', tbsgDiscValue G γ₁ u ≤
tbsgValDiscFrom G γ₁ u σ π'`) is long-run average optimal for `inducedTBSG`, and
`unphiPureMax _ σ` is long-run average optimal for `M.toPolytopicRMDP hM`. -/
theorem tbsg_quant_blackwell_optimality (M : RatPolytopicRMDP) (hM : M.isValid = true)
    [Nonempty (Fin M.nActions)]
    {γ₁ : ℝ} (hγ₁0 : 0 ≤ γ₁) (hγ₁1 : γ₁ < 1)
    (hγ₁lo : 1 - 1 / (2 * (M.blackwellPolyBound : ℝ) ^ 2) < γ₁)
    (σ : PurePosMaxPolicy (inducedTBSG (M.toPolytopicRMDP hM)))
    (hσ_opt : ∀ u (π' : PurePosMinPolicy (inducedTBSG (M.toPolytopicRMDP hM))),
      tbsgDiscValue (inducedTBSG (M.toPolytopicRMDP hM)) hγ₁0 hγ₁1 u ≤
        tbsgValDiscFrom (inducedTBSG (M.toPolytopicRMDP hM)) γ₁ u σ.toMaxPolicy π'.toMinPolicy) :
    let _ : Nonempty (Fin M.nActions) := ⟨⟨0, M.nActions_pos hM⟩⟩
    let Mr := M.toPolytopicRMDP hM
    let G := inducedTBSG Mr
    (∀ u (π' : MinPolicy G), tbsgLimAvgValue G u ≤ tbsgValLimAvgFrom G u σ.toMaxPolicy π') ∧
    (∀ π' : EnvPolicy Mr,
      rmdpOptValLimAvg Mr ≤ rmdpValLimAvg Mr (purePosAgentPolicy (unphiPureMax Mr σ)) π') := by
  let _ : Nonempty (Fin M.nActions) := ⟨⟨0, M.nActions_pos hM⟩⟩
  let Mr := M.toPolytopicRMDP hM
  let G := inducedTBSG Mr
  set K := M.blackwellPolyBound
  have hKR : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast M.one_le_blackwellPolyBound
  let γ₀ : ℝ := 1 - 1 / (2 * (K : ℝ) ^ 2)
  have hγ₀0 : 0 ≤ γ₀ := by
    have : 1 / (2 * (K : ℝ) ^ 2) ≤ 1 := by
      rw [div_le_one (by positivity)]; nlinarith
    linarith
  have hγ₀1 : γ₀ < 1 := by
    have : (0 : ℝ) < 1 / (2 * (K : ℝ) ^ 2) := by positivity
    linarith
  -- Key lemma: sign of `v_γ(σ₁, π₁)(u) - v_γ(σ₂, π₂)(u)` is constant on `(γ₀, 1)`.
  have hsign : ∀ (σ₁ σ₂ : PurePosMaxPolicy G) (π₁ π₂ : PurePosMinPolicy G) (u),
      tbsgValDiscFrom G γ₁ u σ₁.toMaxPolicy π₁.toMinPolicy ≤
        tbsgValDiscFrom G γ₁ u σ₂.toMaxPolicy π₂.toMinPolicy →
      ∀ (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1), γ₀ < γ →
        tbsgValDiscFrom G γ u σ₁.toMaxPolicy π₁.toMinPolicy ≤
          tbsgValDiscFrom G γ u σ₂.toMaxPolicy π₂.toMinPolicy := by
    intro σ₁ σ₂ π₁ π₂ u hle₁ γ hγ0 hγ1 hγlo
    obtain ⟨P₁, Q₁, hQ₁K, hP₁K, hQ₁pos, hrep₁⟩ := exists_int_poly_rep_inducedTBSG M hM σ₁ π₁
    obtain ⟨P₂, Q₂, hQ₂K, hP₂K, hQ₂pos, hrep₂⟩ := exists_int_poly_rep_inducedTBSG M hM σ₂ π₂
    let D : ℤ[X] := P₂ u * Q₁ - P₁ u * Q₂
    have hDK : polyL1Norm D ≤ 2 * K ^ 2 := by
      refine (polyL1Norm_sub_le _ _).trans ?_
      have ha : polyL1Norm (P₂ u * Q₁) ≤ K * K :=
        (polyL1Norm_mul_le _ _).trans (Nat.mul_le_mul (hP₂K u) hQ₁K)
      have hb : polyL1Norm (P₁ u * Q₂) ≤ K * K :=
        (polyL1Norm_mul_le _ _).trans (Nat.mul_le_mul (hP₁K u) hQ₂K)
      have hsq : K * K = K ^ 2 := (sq K).symm
      omega
    have hD_no_root : D ≠ 0 → ∀ ε : ℝ, 0 < ε → ε < 1 / (2 * (K : ℝ) ^ 2) → evalR D ε ≠ 0 := by
      intro hD0 ε hε0 hεlt
      refine evalR_ne_zero_of_lt_inv_polyL1Norm hD0 hε0 ?_
      have hDKR : (polyL1Norm D : ℝ) ≤ 2 * (K : ℝ) ^ 2 := by exact_mod_cast hDK
      have hlt : ε * (2 * (K : ℝ) ^ 2) < 1 := (lt_div_iff₀ (by positivity)).mp hεlt
      nlinarith
    have hD_eval : ∀ (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t < 1),
        (0 ≤ evalR D (1 - t)) ↔
          tbsgValDiscFrom G t u σ₁.toMaxPolicy π₁.toMinPolicy ≤
            tbsgValDiscFrom G t u σ₂.toMaxPolicy π₂.toMinPolicy := by
      intro t ht0 ht1
      rw [hrep₁ t ht0 ht1 u, hrep₂ t ht0 ht1 u]
      have hq1 : 0 < evalR Q₁ (1 - t) := hQ₁pos (1 - t) (by linarith) (by linarith)
      have hq2 : 0 < evalR Q₂ (1 - t) := hQ₂pos (1 - t) (by linarith) (by linarith)
      rw [div_le_div_iff₀ hq1 hq2]
      simp only [D, evalR_sub, evalR_mul, sub_nonneg]
    have hD_ge₁ : 0 ≤ evalR D (1 - γ₁) := (hD_eval γ₁ hγ₁0 hγ₁1).mpr hle₁
    rw [← hD_eval γ hγ0 hγ1]
    by_cases hD0 : D = 0
    · simp [hD0, evalR_zero]
    · by_contra hlt
      push Not at hlt
      have hpos₁ : 0 < evalR D (1 - γ₁) :=
        lt_of_le_of_ne hD_ge₁ (Ne.symm (hD_no_root hD0 (1 - γ₁) (by linarith) (by linarith)))
      rcases le_total (1 - γ) (1 - γ₁) with hle | hle
      · obtain ⟨c, hc, hce⟩ := intermediate_value_Icc hle (evalR_continuous D).continuousOn
          ⟨hlt.le, hpos₁.le⟩
        exact hD_no_root hD0 c (lt_of_lt_of_le (by linarith) hc.1)
          (lt_of_le_of_lt hc.2 (by linarith)) hce
      · obtain ⟨c, hc, hce⟩ := intermediate_value_Icc' hle (evalR_continuous D).continuousOn
          ⟨hlt.le, hpos₁.le⟩
        exact hD_no_root hD0 c (lt_of_lt_of_le (by linarith) hc.1)
          (lt_of_le_of_lt hc.2 (by linarith)) hce
  -- Pick a `γ₁`-optimal pure positional Min policy `π`; then `(σ, π)` is a saddle point on `(γ₀,
  -- 1)`.
  obtain ⟨_, π, _, hπ_opt₁, _, _, _, _⟩ := tbsg_disc_pure_positional_determinacy G hγ₁0 hγ₁1
  have hsaddle_γ₁ : ∀ u, tbsgValDiscFrom G γ₁ u σ.toMaxPolicy π.toMinPolicy =
      tbsgDiscValue G hγ₁0 hγ₁1 u := fun u ↦
    le_antisymm (hπ_opt₁ u σ.toMaxPolicy) (hσ_opt u π)
  have hopt_all : ∀ (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1), γ₀ < γ →
      ∀ u, tbsgValDiscFrom G γ u σ.toMaxPolicy π.toMinPolicy = tbsgDiscValue G hγ0 hγ1 u := by
    intro γ hγ0 hγ1 hγlo u
    obtain ⟨σD, πD, hσD_opt, hπD_opt, _, _, _, _⟩ := tbsg_disc_pure_positional_determinacy G hγ0 hγ1
    have hle_γ₁ : tbsgValDiscFrom G γ₁ u σD.toMaxPolicy π.toMinPolicy ≤
        tbsgValDiscFrom G γ₁ u σ.toMaxPolicy π.toMinPolicy := by
      rw [hsaddle_γ₁ u]; exact hπ_opt₁ u σD.toMaxPolicy
    have hge_γ₁ : tbsgValDiscFrom G γ₁ u σ.toMaxPolicy π.toMinPolicy ≤
        tbsgValDiscFrom G γ₁ u σ.toMaxPolicy πD.toMinPolicy := by
      rw [hsaddle_γ₁ u]; exact hσ_opt u πD
    have hle_γ := hsign σD σ π π u hle_γ₁ γ hγ0 hγ1 hγlo
    have hge_γ := hsign σ σ π πD u hge_γ₁ γ hγ0 hγ1 hγlo
    exact le_antisymm (hge_γ.trans (hπD_opt u σ.toMaxPolicy))
      ((hσD_opt u π.toMinPolicy).trans hle_γ)
  have hG_opt : ∀ u (π' : MinPolicy G),
      tbsgLimAvgValue G u ≤ tbsgValLimAvgFrom G u σ.toMaxPolicy π' := by
    have h1 := (tbsg_limAvg_saddle_of_blackwell G hγ₀0 hγ₀1 σ π hopt_all).2.1
    exact h1
  refine ⟨hG_opt, fun π' ↦ ?_⟩
  rw [rmdp_optValLimAvg_eq_inducedTBSG Mr, ← tbsgLimAvgValue_init G]
  have hmap := tbsgValLimAvgFrom_inducedTBSG_eq Mr Mr.init
    (purePosAgentPolicy (unphiPureMax Mr σ)) π'
  rw [phiAgentPolicy_purePosAgentPolicy, phiPureMax_unphiPureMax] at hmap
  have hinit : G.init = Sum.inl Mr.init := inducedTBSG_init Mr
  rw [rmdpValLimAvg_eq_from, hinit, ← hmap]
  exact hG_opt (Sum.inl Mr.init) (psiEnvPolicy Mr π')

/-- **Unique rational recovery from approximate discounted value at `γ* = M.quantBlackwellGamma`**:
any real approximation `vHat` within additive error `1` of `tbsgDiscValue G γ* G.init` yields a
scaled value `(1 - γ*) * vHat` within strictly less than `1 / (2 * K^2)` of the exact rational
long-run average value `rmdpOptValLimAvg M`, uniquely identifying its numerator and denominator
`(num, den)` (`1 ≤ den ≤ K`). -/
theorem rat_approx_recovers_exact_limAvg (M : RatPolytopicRMDP) (hM : M.isValid = true)
    [Nonempty (Fin M.nActions)]
    (vHat : ℝ)
    (hvHat : |vHat - tbsgDiscValue (inducedTBSG (M.toPolytopicRMDP hM))
        M.quantBlackwellGamma_mem.1 M.quantBlackwellGamma_mem.2
        (inducedTBSG (M.toPolytopicRMDP hM)).init| ≤ 1) :
    let _ : Nonempty (Fin M.nActions) := ⟨⟨0, M.nActions_pos hM⟩⟩
    let K := M.blackwellPolyBound
    let Mr := M.toPolytopicRMDP hM
    |(1 - M.quantBlackwellGamma) * vHat - rmdpOptValLimAvg Mr| < 1 / (2 * (K : ℝ) ^ 2) ∧
    (∃ (num : ℤ) (den : ℕ), 1 ≤ den ∧ den ≤ K ∧ |num| ≤ (K : ℤ) ∧
      rmdpOptValLimAvg Mr = (num : ℝ) / (den : ℝ) ∧
      ∀ (num' : ℤ) (den' : ℕ), 1 ≤ den' → den' ≤ K →
        |(1 - M.quantBlackwellGamma) * vHat - (num' : ℝ) / (den' : ℝ)| <
          1 / (2 * (K : ℝ) ^ 2) →
        (num' : ℝ) / (den' : ℝ) = rmdpOptValLimAvg Mr) := by
  let _ : Nonempty (Fin M.nActions) := ⟨⟨0, M.nActions_pos hM⟩⟩
  let Mr := M.toPolytopicRMDP hM
  let G := inducedTBSG Mr
  set K := M.blackwellPolyBound
  have hKR : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast M.one_le_blackwellPolyBound
  have hε_eq : 1 - M.quantBlackwellGamma = 1 / (16 * (K : ℝ) ^ 4) := by
    unfold RatPolytopicRMDP.quantBlackwellGamma RatPolytopicRMDP.quantBlackwellEps; ring
  have hγlo : 1 - 1 / (2 * (K : ℝ)) ≤ M.quantBlackwellGamma := by
    rw [show M.quantBlackwellGamma = 1 - 1 / (16 * (K : ℝ) ^ 4) by linarith]
    have hK3 : (1 : ℝ) ≤ (K : ℝ) ^ 3 := one_le_pow₀ hKR
    have h1 : 2 * (K : ℝ) ≤ 16 * (K : ℝ) ^ 4 := by
      have : (K : ℝ) ≤ (K : ℝ) ^ 4 := by
        calc (K : ℝ) = (K : ℝ) * 1 := (mul_one _).symm
          _ ≤ (K : ℝ) * (K : ℝ) ^ 3 := mul_le_mul_of_nonneg_left hK3 (by positivity)
          _ = (K : ℝ) ^ 4 := by ring
      linarith
    have h2 : 1 / (16 * (K : ℝ) ^ 4) ≤ 1 / (2 * (K : ℝ)) :=
      one_div_le_one_div_of_le (by positivity) h1
    linarith
  obtain ⟨⟨num, den, hden1, hdenK, hnumK, hval_eq⟩, happrox⟩ :=
    tbsgLimAvgValue_rat_and_disc_approx M hM G.init
  have hopt_eq : rmdpOptValLimAvg Mr = tbsgLimAvgValue G G.init := by
    rw [rmdp_optValLimAvg_eq_inducedTBSG Mr, tbsgLimAvgValue_init G]
  have hprox : |(1 - M.quantBlackwellGamma) * vHat - rmdpOptValLimAvg Mr| <
      1 / (2 * (K : ℝ) ^ 2) := by
    rw [hopt_eq]
    have hdisc := happrox M.quantBlackwellGamma M.quantBlackwellGamma_mem.1
      M.quantBlackwellGamma_mem.2 hγlo
    have h1 : |(1 - M.quantBlackwellGamma) * vHat -
        (1 - M.quantBlackwellGamma) * tbsgDiscValue G M.quantBlackwellGamma_mem.1
          M.quantBlackwellGamma_mem.2 G.init| ≤ 1 - M.quantBlackwellGamma := by
      rw [← mul_sub, abs_mul, abs_of_pos (sub_pos.mpr M.quantBlackwellGamma_mem.2)]
      exact mul_le_of_le_one_right (sub_nonneg.mpr M.quantBlackwellGamma_mem.2.le) hvHat
    have htri : |(1 - M.quantBlackwellGamma) * vHat - tbsgLimAvgValue G G.init| ≤
        (1 - M.quantBlackwellGamma) + 4 * (K : ℝ) ^ 2 * (1 - M.quantBlackwellGamma) :=
      (abs_sub_le _ ((1 - M.quantBlackwellGamma) * tbsgDiscValue G M.quantBlackwellGamma_mem.1
        M.quantBlackwellGamma_mem.2 G.init) _).trans (add_le_add h1 hdisc)
    have hlt : (1 - M.quantBlackwellGamma) + 4 * (K : ℝ) ^ 2 * (1 - M.quantBlackwellGamma) <
        1 / (2 * (K : ℝ) ^ 2) := by
      rw [hε_eq]
      have hK2 : (1 : ℝ) ≤ (K : ℝ) ^ 2 := one_le_pow₀ hKR
      have hlhs : 1 / (16 * (K : ℝ) ^ 4) + 4 * (K : ℝ) ^ 2 * (1 / (16 * (K : ℝ) ^ 4)) =
          (1 + 4 * (K : ℝ) ^ 2) / (16 * (K : ℝ) ^ 4) := by field_simp
      rw [hlhs, div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    exact lt_of_le_of_lt htri hlt
  refine ⟨hprox, num, den, hden1, hdenK, hnumK, hopt_eq.trans hval_eq,
    fun num' den' hden'1 hden'K hnear ↦ ?_⟩
  rw [hopt_eq, hval_eq]
  by_contra hne
  have hden_pos : (0 : ℝ) < (den : ℝ) := by exact_mod_cast hden1
  have hden'_pos : (0 : ℝ) < (den' : ℝ) := by exact_mod_cast hden'1
  have hdiff_ne : (num' : ℤ) * (den : ℤ) - (num : ℤ) * (den' : ℤ) ≠ 0 := by
    intro h0
    apply hne
    rw [div_eq_div_iff hden'_pos.ne' hden_pos.ne']
    have h0R : ((num' : ℤ) * (den : ℤ) - (num : ℤ) * (den' : ℤ) : ℝ) = 0 := by exact_mod_cast h0
    push_cast at h0R; linarith
  have h1 : (1 : ℝ) ≤ |((num' : ℤ) * (den : ℤ) - (num : ℤ) * (den' : ℤ) : ℝ)| := by
    exact_mod_cast Int.one_le_abs hdiff_ne
  have hsep : 1 / ((K : ℝ) ^ 2) ≤ |(num' : ℝ) / (den' : ℝ) - (num : ℝ) / (den : ℝ)| := by
    have hid : (num' : ℝ) / (den' : ℝ) - (num : ℝ) / (den : ℝ) =
        (((num' : ℤ) * (den : ℤ) - (num : ℤ) * (den' : ℤ) : ℝ)) / ((den' : ℝ) * (den : ℝ)) := by
      push_cast; field_simp
    rw [hid, abs_div, abs_of_pos (mul_pos hden'_pos hden_pos)]
    have hprod : (den' : ℝ) * (den : ℝ) ≤ (K : ℝ) ^ 2 := by
      rw [sq]
      exact mul_le_mul (by exact_mod_cast hden'K) (by exact_mod_cast hdenK)
        (by positivity) (by positivity)
    exact div_le_div₀ (abs_nonneg _) h1 (mul_pos hden'_pos hden_pos) hprod
  have htri : |(num' : ℝ) / (den' : ℝ) - (num : ℝ) / (den : ℝ)| < 1 / ((K : ℝ) ^ 2) := by
    have h2 : |(num' : ℝ) / (den' : ℝ) - (num : ℝ) / (den : ℝ)| ≤
        |(1 - M.quantBlackwellGamma) * vHat - (num' : ℝ) / (den' : ℝ)| +
        |(1 - M.quantBlackwellGamma) * vHat - (num : ℝ) / (den : ℝ)| := by
      rw [abs_sub_comm ((1 - M.quantBlackwellGamma) * vHat) ((num' : ℝ) / (den' : ℝ))]
      exact abs_sub_le _ ((1 - M.quantBlackwellGamma) * vHat) _
    rw [hopt_eq, hval_eq] at hprox
    have h2K : 1 / (2 * (K : ℝ) ^ 2) + 1 / (2 * (K : ℝ) ^ 2) = 1 / ((K : ℝ) ^ 2) := by ring
    linarith
  linarith

end QuantitativeBlackwell

end Papers.arxiv_2312_13912
