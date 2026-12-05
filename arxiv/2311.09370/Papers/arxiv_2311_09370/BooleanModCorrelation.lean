module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Ivanov, Liam Pavlovic, Emanuele
   Viola, "On correlation bounds against polynomials", arXiv:2311.09370,
   https://arxiv.org/abs/2311.09370. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_09370.QuadraticOptimality
import CslibFrontier.Foundations.Data.BitString.Weight
import CslibFrontier.Foundations.Data.Finset.Expect
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Basic.Complex.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Character Expansion of Boolean `BMod_m` Correlation (`arXiv:2311.09370`, §6.1)

Formalizes Proposition 32 and its `m = 3, n = 1` constant-mode
witness, Claim 33, Claim 34,
and Lemma 35 (`\label{lem:b-bounds-easy}`, both general odd `m ≥ 3` and `O(2^{-n})` for `m = 3`).
-/

public section

namespace Papers.arxiv_2311_09370

open Cslib.BitString Finset PaperLib PaperLib.BooleanFunction
open scoped BigOperators

/-! ### Section 6 carriers: `modFraction`, `closestQuarter`, `psiBound`, and `maxQuadBModCorr` -/

/-- Fraction `b := ℙ_{x ∈ {0, 1}^n}[weight x ≡ 0 (mod m)]` (`corr_may17.tex:1697`). -/
noncomputable def modFraction (n m : ℕ) : ℝ :=
  𝔼 x : Cslib.BitString n, if weight x % m = 0 then (1 : ℝ) else 0

/-- The integer `ℓ₁ ∈ {(m - 1) / 4, (m + 1) / 4}` closest to `m / 4` for odd `m ≥ 3`
(`corr_may17.tex:463, 1736`). -/
def closestQuarter (m : ℕ) : ℕ :=
  (m + 1) / 4

/-- Specification of `closestQuarter m` for odd `m ≥ 3`. -/
theorem closestQuarter_spec {m : ℕ} (hm_odd : Odd m) (hm3 : 3 ≤ m) :
    1 ≤ closestQuarter m ∧ closestQuarter m ≤ (m - 1) / 2 ∧
      ((m % 4 = 3 ∧ 4 * closestQuarter m = m + 1) ∨
        (m % 4 = 1 ∧ 4 * closestQuarter m = m - 1)) := by
  unfold closestQuarter
  rcases hm_odd with ⟨k, rfl⟩
  omega

/-- Dominant angle `ℓ₁ * (2π / m)` in Section 6. -/
noncomputable def domAngle (m : ℕ) : ℝ :=
  (closestQuarter m : ℝ) * (2 * Real.pi / m)

/-- Explicit formula for `domAngle`. -/
theorem domAngle_eq (m : ℕ) :
    domAngle m = (closestQuarter m : ℝ) * (2 * Real.pi / m) := by
  rfl

/-- Asymptotic scale `Ψ := (2m / (m - 1)) * √(v_{ℓ₁ φ})` of Theorem 6 (`corr_may17.tex:464`). -/
noncomputable def psiBound (n m : ℕ) : ℝ :=
  (2 * (m : ℝ) / ((m : ℝ) - 1)) * Real.sqrt (vPhi n (domAngle m))

/-- Explicit formula for `psiBound`. -/
theorem psiBound_eq (n m : ℕ) :
    psiBound n m = (2 * (m : ℝ) / ((m : ℝ) - 1)) * Real.sqrt (vPhi n (domAngle m)) := by
  rfl

/-- Maximum Boolean `BMod_m` correlation `B_m^* := max_{p quadratic} B_m(p)` (`corr_may17.tex:465`).
-/
noncomputable def maxQuadBModCorr (n m : ℕ) : ℝ := by
  classical
  have hne : ((univ : Finset (BoolPoly n)).filter (IsQuadraticPoly n)).Nonempty :=
    ⟨0, mem_filter.mpr ⟨mem_univ 0, Submodule.zero_mem _⟩⟩
  exact (((univ : Finset (BoolPoly n)).filter (IsQuadraticPoly n)).image (bmodCorr n m)).max'
    (hne.image _)

theorem bmodCorr_le_maxQuadBModCorr {n m : ℕ} {p : BoolPoly n} (hp : IsQuadraticPoly n p) :
    bmodCorr n m p ≤ maxQuadBModCorr n m := by
  classical
  unfold maxQuadBModCorr
  convert le_max' _ _ (mem_image.mpr ⟨p, mem_filter.mpr ⟨mem_univ p, hp⟩, rfl⟩)

theorem exists_isQuadraticPoly_bmodCorr_eq_maxQuadBModCorr (n m : ℕ) :
    ∃ p : BoolPoly n, IsQuadraticPoly n p ∧ bmodCorr n m p = maxQuadBModCorr n m := by
  classical
  unfold maxQuadBModCorr
  set S := ((univ : Finset (BoolPoly n)).filter (IsQuadraticPoly n)).image (bmodCorr n m)
  have hne : S.Nonempty := by
    dsimp only [S]
    exact ⟨bmodCorr n m 0, mem_image.mpr ⟨0, mem_filter.mpr ⟨mem_univ 0, Submodule.zero_mem _⟩,
      rfl⟩⟩
  obtain ⟨p, hp, heq⟩ := mem_image.mp (max'_mem S hne)
  refine ⟨p, (mem_filter.mp hp).2, heq.trans ?_⟩
  congr 1

/-! ### Proposition 32 (`\label{prop:B-expr-general}`, `corr_may17.tex:1696-1726`) -/

theorem modFraction_pos (n m : ℕ) : 0 < modFraction n m := by
  unfold modFraction
  rw [Fintype.expect_eq_sum_div_card]
  refine div_pos ?_ (by positivity)
  have h0_mem : (0 : Cslib.BitString n) ∈ (univ : Finset (Cslib.BitString n)) := mem_univ 0
  have hw0 : weight (0 : Cslib.BitString n) = 0 := by simp [weight]
  have hle := single_le_sum (f := fun x : Cslib.BitString n ↦
    if weight x % m = 0 then (1 : ℝ) else 0) (fun _ _ ↦ by split_ifs <;> norm_num) h0_mem
  rw [hw0, Nat.zero_mod, ite_eq_left rfl] at hle
  linarith

theorem modFraction_lt_one {n m : ℕ} (hn : 1 ≤ n) (hm : 2 ≤ m) : modFraction n m < 1 := by
  unfold modFraction
  rw [Fintype.expect_eq_sum_div_card, div_lt_one (by positivity)]
  let x₁ : Cslib.BitString n := singleBit ⟨0, hn⟩
  have hw1 : weight x₁ = 1 := weight_singleBit ⟨0, hn⟩
  have hmod1 : weight x₁ % m ≠ 0 := by
    rw [hw1, Nat.mod_eq_of_lt hm]; exact one_ne_zero
  have hsum_lt : (∑ x : Cslib.BitString n, if weight x % m = 0 then (1 : ℝ) else 0) ≤
      ∑ x ∈ (univ : Finset (Cslib.BitString n)).erase x₁, (1 : ℝ) := by
    rw [← sum_erase_add univ _ (mem_univ x₁), ite_eq_right hmod1, add_zero]
    exact sum_le_sum fun _ _ ↦ by split_ifs <;> norm_num
  rw [sum_const, card_erase_of_mem (mem_univ x₁), nsmul_eq_mul, mul_one] at hsum_lt
  have hpos_card : 1 ≤ Fintype.card (Cslib.BitString n) := Fintype.card_pos
  have hcast : ((#(univ : Finset (Cslib.BitString n)) - 1 : ℕ) : ℝ) <
      (Fintype.card (Cslib.BitString n) : ℝ) := by
    rw [card_univ, Nat.cast_sub hpos_card, Nat.cast_one]
    linarith
  exact hsum_lt.trans_lt hcast

/-- **Proposition 32** (`corr_may17.tex:1696-1726`, with the exact
`(1 / m - b) * (modExp n 0 p).re` constant-mode factor from line 1718): for any odd `m ≥ 3`,
`n ≥ 1`, and `p : BoolPoly n`, setting `b := modFraction n m` and `φ := 2π / m`,
`B_m(p) = (1 / (b * (1 - b))) *`
`|(2 / m) * ∑_{k=1}^{(m-1)/2} Real(E_{k φ}(p)) + (1 / m - b) * Real(E_0(p))|`.
-/
theorem bmodCorr_eq_sum_re_modExp {n m : ℕ} (hn : 1 ≤ n) (hm_odd : Odd m) (hm3 : 3 ≤ m)
    (p : BoolPoly n) :
    let b := modFraction n m
    let φ := 2 * Real.pi / m
    bmodCorr n m p =
      (1 / (b * (1 - b))) *
        |(2 / (m : ℝ)) * (∑ k ∈ Icc 1 ((m - 1) / 2), (modExp n (k * φ) p).re) +
          (1 / (m : ℝ) - b) * (modExp n 0 p).re| := by
  classical
  intro b φ
  have hb_pos : 0 < b := modFraction_pos n m
  have hb_lt1 : b < 1 := modFraction_lt_one hn (by omega)
  have h1b_pos : 0 < 1 - b := by linarith
  have hm_pos : (0 : ℝ) < m := by positivity
  -- Express conditional expectations over `S₀` and `S₁` via `b` and `1 - b`.
  let S₀ := (univ : Finset (Cslib.BitString n)).filter (fun x ↦ bmodFunc n m x = 0)
  let S₁ := (univ : Finset (Cslib.BitString n)).filter (fun x ↦ bmodFunc n m x = 1)
  let ind₀ (x : Cslib.BitString n) : ℝ := if weight x % m = 0 then 1 else 0
  have hb_card : (#S₀ : ℝ) = b * (Fintype.card (Cslib.BitString n) : ℝ) := by
    dsimp only [b, modFraction, S₀]
    rw [Fintype.expect_eq_sum_div_card, div_mul_cancel₀ _ (by positivity)]
    rw [← sum_filter]
    have hflt : (univ.filter fun x : Cslib.BitString n ↦ weight x % m = 0) =
        univ.filter (fun x ↦ bmodFunc n m x = 0) := by
      ext x; simp [bmodFunc_apply]
    rw [hflt, sum_const, nsmul_eq_mul, mul_one]
  have h1b_card : (#S₁ : ℝ) = (1 - b) * (Fintype.card (Cslib.BitString n) : ℝ) := by
    have hpart : (univ : Finset (Cslib.BitString n)) = S₀ ∪ S₁ := by
      ext x
      simp only [S₀, S₁, mem_univ, mem_union, mem_filter, true_and, bmodFunc_apply]
      by_cases h : weight x % m = 0 <;> simp [h]
    have hdisj : Disjoint S₀ S₁ := by
      rw [disjoint_left]; intro x h0 h1
      have e0 := (mem_filter.mp h0).2; have e1 := (mem_filter.mp h1).2
      rw [e0] at e1; exact zero_ne_one e1
    have hcard := card_union_of_disjoint hdisj
    rw [← hpart, card_univ] at hcard
    have hcast : (Fintype.card (Cslib.BitString n) : ℝ) = (#S₀ : ℝ) + (#S₁ : ℝ) := by
      exact_mod_cast hcard
    linarith [hb_card]
  have hS₀_nonempty : S₀.Nonempty := by
    refine card_pos.mp ?_
    by_contra h0; push Not at h0
    have hz : #S₀ = 0 := Nat.le_zero.mp h0
    rw [hz, Nat.cast_zero] at hb_card
    have : (0 : ℝ) < b * Fintype.card (Cslib.BitString n) := by positivity
    linarith
  have hS₁_nonempty : S₁.Nonempty := by
    refine card_pos.mp ?_
    by_contra h0; push Not at h0
    have hz : #S₁ = 0 := Nat.le_zero.mp h0
    rw [hz, Nat.cast_zero] at h1b_card
    have : (0 : ℝ) < (1 - b) * Fintype.card (Cslib.BitString n) := by positivity
    linarith
  have hexp_S₀ : (𝔼 x ∈ S₀, polySign p x) =
    (𝔼 x : Cslib.BitString n, polySign p x * ind₀ x) / b := by
    rw [Finset.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card, hb_card]
    have hsum : (∑ x ∈ S₀, polySign p x) = ∑ x : Cslib.BitString n, polySign p x * ind₀ x := by
      dsimp only [S₀, ind₀]
      rw [sum_filter]
      refine sum_congr rfl fun x _ ↦ ?_
      rw [bmodFunc_apply]; by_cases h : weight x % m = 0 <;> simp [h]
    rw [hsum]
    field_simp [hb_pos.ne']
  have hexp_S₁ : (𝔼 x ∈ S₁, polySign p x) =
      (𝔼 x : Cslib.BitString n, polySign p x * (1 - ind₀ x)) / (1 - b) := by
    rw [Finset.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card, h1b_card]
    have hsum : (∑ x ∈ S₁, polySign p x) =
        ∑ x : Cslib.BitString n, polySign p x * (1 - ind₀ x) := by
      dsimp only [S₁, ind₀]
      rw [sum_filter]
      refine sum_congr rfl fun x _ ↦ ?_
      rw [bmodFunc_apply]; by_cases h : weight x % m = 0 <;> simp [h]
    rw [hsum]
    field_simp [h1b_pos.ne']
  have hbmod_eq : bmodCorr n m p =
      (1 / (b * (1 - b))) * |𝔼 x : Cslib.BitString n, polySign p x * (ind₀ x - b)| := by
    rw [bmodCorr_eq_abs]
    change |(𝔼 x ∈ S₀, polySign p x) - (𝔼 x ∈ S₁, polySign p x)| = _
    rw [hexp_S₀, hexp_S₁]
    have hcomb : (𝔼 x : Cslib.BitString n, polySign p x * ind₀ x) / b -
        (𝔼 x : Cslib.BitString n, polySign p x * (1 - ind₀ x)) / (1 - b) =
        (1 / (b * (1 - b))) * (𝔼 x : Cslib.BitString n, polySign p x * (ind₀ x - b)) := by
      rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card,
        Fintype.expect_eq_sum_div_card]
      have hsum_eq : (1 - b) * (∑ x : Cslib.BitString n, polySign p x * ind₀ x) -
          b * (∑ x : Cslib.BitString n, polySign p x * (1 - ind₀ x)) =
          ∑ x : Cslib.BitString n, polySign p x * (ind₀ x - b) := by
        rw [mul_sum, mul_sum, ← sum_sub_distrib]
        exact sum_congr rfl fun x _ ↦ by ring
      field_simp [hb_pos.ne', h1b_pos.ne']
      linarith [hsum_eq]
    rw [hcomb, abs_mul, abs_of_pos (by positivity)]
  rw [hbmod_eq]
  congr 1
  congr 1
  -- Expand `ind₀ x` via `m`-th roots of unity and pair `k` with `m - k`!
  have hind₀_roots : ∀ x : Cslib.BitString n,
      ind₀ x = 1 / (m : ℝ) +
        (2 / (m : ℝ)) * ∑ k ∈ Icc 1 ((m - 1) / 2), (modPhase (k * φ) x).re := by
    intro x
    have hmC_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    -- Take `.re` of `(m : ℂ)⁻¹ * ∑ j ∈ range m, exp(2π i j w(x) / m) = ind₀ x`.
    have hroots : ((ind₀ x : ℝ) : ℂ) =
        (m : ℂ)⁻¹ * ∑ j ∈ range m,
          Complex.exp ((2 * Real.pi * j * (weight x : ℤ) / m : ℝ) * Complex.I) := by
      -- Prove geometric-series sum directly for `weight x`.
      by_cases hmod : weight x % m = 0
      · dsimp only [ind₀]; rw [ite_eq_left hmod, Complex.ofReal_one]
        obtain ⟨q, hwx⟩ := Nat.dvd_of_mod_eq_zero hmod
        have h1 : ∀ j ∈ range m,
            Complex.exp ((2 * Real.pi * j * (weight x : ℤ) / m : ℝ) * Complex.I) = 1 := by
          intro j _
          rw [hwx]
          have : ((2 * Real.pi * j * ((m * q : ℕ) : ℤ) / m : ℝ) : ℂ) * Complex.I =
              ((j * q : ℕ) : ℂ) * (2 * Real.pi * Complex.I) := by
            push_cast; field_simp [hmC_ne]
          rw [this, Complex.exp_nat_mul_two_pi_mul_I]
        rw [sum_congr rfl h1, sum_const, card_range, nsmul_eq_mul, mul_one,
          inv_mul_cancel₀ hmC_ne]
      · dsimp only [ind₀]; rw [ite_eq_right hmod, Complex.ofReal_zero]
        let ζ : ℂ := Complex.exp ((2 * Real.pi * (weight x) / m : ℝ) * Complex.I)
        have hζ_pow : ∀ j : ℕ,
            Complex.exp ((2 * Real.pi * j * (weight x : ℤ) / m : ℝ) * Complex.I) = ζ ^ j := by
          intro j; dsimp only [ζ]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
        simp_rw [hζ_pow]
        have hζ_ne1 : ζ ≠ 1 := by
          intro heq
          rw [Complex.exp_eq_one_iff] at heq
          obtain ⟨q, hq⟩ := heq
          have hwx_eq : (weight x : ℝ) = q * m := by
            have hre_eq := congrArg (fun z : ℂ ↦ (z * (-Complex.I)).re) hq
            have hI : Complex.I * -Complex.I = 1 := by simp [Complex.I_mul_I]
            simp only [mul_assoc, hI, mul_one] at hre_eq
            simp only [Complex.ofReal_re, Complex.mul_re, Complex.intCast_re, Complex.re_ofNat,
              Complex.im_ofNat, Complex.ofReal_im, Complex.intCast_im, zero_mul,
              sub_zero] at hre_eq
            have hpi_ne : (Real.pi : ℝ) ≠ 0 := Real.pi_ne_zero
            field_simp [hm_pos.ne', hpi_ne] at hre_eq
            linarith
          have hqr_nn : (0 : ℝ) ≤ (q : ℝ) := by
            nlinarith [hm_pos, (Nat.cast_nonneg (weight x) : (0 : ℝ) ≤ weight x)]
          have hq_nn : 0 ≤ q := by exact_mod_cast hqr_nn
          lift q to ℕ using hq_nn
          have hnat : weight x = m * q := by exact_mod_cast hwx_eq.trans (mul_comm _ _)
          exact hmod (by rw [hnat, Nat.mul_mod_right])
        have hζm : ζ ^ m = 1 := by
          dsimp only [ζ]
          rw [← Complex.exp_nat_mul]
          have : (m : ℂ) * (((2 * Real.pi * weight x / m : ℝ) : ℂ) * Complex.I) =
              (weight x : ℂ) * (2 * Real.pi * Complex.I) := by
            push_cast; field_simp [hmC_ne]
          rw [this, Complex.exp_nat_mul_two_pi_mul_I]
        rw [geom_sum_eq hζ_ne1, hζm, sub_self, zero_div, mul_zero]
    have hre := congrArg Complex.re hroots
    rw [Complex.ofReal_re, ← Complex.ofReal_natCast, ← Complex.ofReal_inv,
      Complex.re_ofReal_mul, Complex.re_sum] at hre
    -- Split `range m = {0} ∪ Icc 1 ((m - 1) / 2) ∪ (Icc 1 ((m - 1) / 2)).image (m - ·)`.
    have hpart_range : range m =
        {0} ∪ (Icc 1 ((m - 1) / 2) ∪ (Icc 1 ((m - 1) / 2)).image (fun k ↦ m - k)) := by
      ext j
      simp only [mem_range, mem_union, mem_singleton, mem_Icc, mem_image]
      rcases hm_odd with ⟨q, rfl⟩
      constructor
      · intro hj
        by_cases hj0 : j = 0
        · left; exact hj0
        · right
          by_cases hjle : j ≤ q
          · left; omega
          · right; refine ⟨2 * q + 1 - j, by omega, by omega⟩
      · rintro (rfl | ⟨_, _⟩ | ⟨k, ⟨_, _⟩, rfl⟩) <;> omega
    have hd_0 : Disjoint ({0} : Finset ℕ)
        (Icc 1 ((m - 1) / 2) ∪ (Icc 1 ((m - 1) / 2)).image (fun k ↦ m - k)) := by
      rw [disjoint_singleton_left, mem_union, mem_Icc, mem_image]
      rcases hm_odd with ⟨q, rfl⟩
      rintro (⟨h1, _⟩ | ⟨k, hk, hsub⟩)
      · omega
      · rw [mem_Icc] at hk; omega
    have hd_half : Disjoint (Icc 1 ((m - 1) / 2))
        ((Icc 1 ((m - 1) / 2)).image (fun k ↦ m - k)) := by
      rw [disjoint_left]
      intro j hj1 hj2
      obtain ⟨k, hk, rfl⟩ := mem_image.mp hj2
      rw [mem_Icc] at hj1 hk
      rcases hm_odd with ⟨q, rfl⟩
      omega
    rw [hpart_range, sum_union hd_0, sum_union hd_half, sum_singleton,
      sum_image (fun a ha b hb hab ↦ by simp only [mem_coe, mem_Icc] at ha hb; omega)] at hre
    have h0_term : (Complex.exp ((2 * Real.pi * (0 : ℕ) * (weight x : ℤ) / m : ℝ) *
        Complex.I)).re = 1 := by simp
    have hsym_term : ∀ k ∈ Icc 1 ((m - 1) / 2),
        (Complex.exp ((2 * Real.pi * (m - k : ℕ) * (weight x : ℤ) / m : ℝ) * Complex.I)).re =
          (modPhase (k * φ) x).re := by
      intro k hk
      have hkm : k ≤ m := by rw [mem_Icc] at hk; omega
      rw [modPhase_eq_exp]
      have hexp : ((2 * Real.pi * (m - k : ℕ) * (weight x : ℤ) / m : ℝ) : ℂ) * Complex.I =
          -((k * φ : ℝ) : ℂ) * Complex.I * (weight x : ℂ) +
            (weight x : ℂ) * (2 * Real.pi * Complex.I) := by
        dsimp only [φ]
        rw [Nat.cast_sub hkm]
        push_cast
        field_simp [hmC_ne]
        ring
      rw [hexp, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]
      have hconj : Complex.exp (-((k * φ : ℝ) : ℂ) * Complex.I * (weight x : ℂ)) =
          (starRingEnd ℂ) (Complex.exp (((k * φ : ℝ) : ℂ) * Complex.I * (weight x : ℂ))) := by
        rw [← Complex.exp_conj]
        congr 1; simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_natCast]; ring
      rw [hconj, Complex.conj_re]
    have hpos_term : ∀ k ∈ Icc 1 ((m - 1) / 2),
        (Complex.exp ((2 * Real.pi * k * (weight x : ℤ) / m : ℝ) * Complex.I)).re =
          (modPhase (k * φ) x).re := by
      intro k _
      rw [modPhase_eq_exp]; dsimp only [φ]
      congr 2; push_cast; field_simp [hm_pos.ne']
    rw [h0_term, sum_congr rfl hpos_term, sum_congr rfl hsym_term] at hre
    rw [hre]; ring
  -- Substitute `hind₀_roots` into `𝔼 x, polySign p x * (ind₀ x - b)`.
  have hterm_eq : ∀ x : Cslib.BitString n,
      polySign p x * (ind₀ x - b) =
        (2 / (m : ℝ)) * (∑ k ∈ Icc 1 ((m - 1) / 2), polySign p x * (modPhase (k * φ) x).re) +
          (1 / (m : ℝ) - b) * polySign p x := fun x ↦ by
    calc
      polySign p x * (ind₀ x - b)
          = (2 / (m : ℝ)) * (polySign p x * ∑ k ∈ Icc 1 ((m - 1) / 2), (modPhase (k * φ) x).re) +
              (1 / (m : ℝ) - b) * polySign p x := by rw [hind₀_roots x]; ring
      _ = (2 / (m : ℝ)) * (∑ k ∈ Icc 1 ((m - 1) / 2), polySign p x * (modPhase (k * φ) x).re) +
            (1 / (m : ℝ) - b) * polySign p x := by rw [mul_sum]
  simp_rw [hterm_eq]
  rw [expect_add_distrib, ← mul_expect, expect_sum_comm, ← mul_expect]
  have hmodExp_re : ∀ θ : ℝ,
      (𝔼 x : Cslib.BitString n, polySign p x * (modPhase θ x).re) = (modExp n θ p).re := by
    intro θ
    rw [modExp_eq_expect, Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card,
      div_eq_mul_inv, div_eq_mul_inv,
      ← Complex.ofReal_natCast, ← Complex.ofReal_inv,
      mul_comm _ (((Fintype.card (Cslib.BitString n) : ℝ)⁻¹ : ℝ) : ℂ), Complex.re_ofReal_mul,
      Complex.re_sum, mul_comm]
    congr 1
    refine sum_congr rfl fun x _ ↦ ?_
    rw [← polySignC_apply, polySignC_eq_ofReal, Complex.re_ofReal_mul]
  simp_rw [hmodExp_re]
  have hmodExp0 : (𝔼 x : Cslib.BitString n, polySign p x) = (modExp n 0 p).re := by
    rw [← hmodExp_re 0]
    refine expect_congr rfl fun x _ ↦ ?_
    rw [modPhase_zero, Complex.one_re, mul_one]
  rw [hmodExp0]

/-- **Formalization-note witness for Proposition 32 (`\label{prop:B-expr-general}`,
`corr_may17.tex:1700`)**: at `m = 3`, `n = 1`, and `p = e1 1` (`p(x) = x_1`), `b = 1 / 2`,
`B_3(e1 1) = 2`, whereas omitting the `Real(E_0(p))` factor on `(1 / m - b)` gives `4 / 3 ≠ 2`. -/
theorem bmodCorr_three_one_ne_literal_prop32 :
    let b := modFraction 1 3
    let φ := 2 * Real.pi / 3
    bmodCorr 1 3 (e1 1) = 2 ∧
      (1 / (b * (1 - b))) *
        |(2 / (3 : ℝ)) * (∑ k ∈ Icc (1 : ℕ) ((3 - 1) / 2), (modExp 1 ((k : ℝ) * φ) (e1 1)).re) +
          (1 / (3 : ℝ) - b)| = 4 / 3 ∧
      bmodCorr 1 3 (e1 1) ≠
        (1 / (b * (1 - b))) *
          |(2 / (3 : ℝ)) * (∑ k ∈ Icc (1 : ℕ) ((3 - 1) / 2), (modExp 1 ((k : ℝ) * φ) (e1 1)).re) +
            (1 / (3 : ℝ) - b)| := by
  intro b φ
  have hb : b = 1 / 2 := by
    dsimp only [b, modFraction]
    rw [Fintype.expect_eq_sum_div_card]
    have hcard : Fintype.card (Cslib.BitString 1) = 2 := by decide
    rw [hcard]
    have huniv : (univ : Finset (Cslib.BitString 1)) = {fun _ ↦ false, fun _ ↦ true} := by
      ext x
      simp only [mem_univ, mem_insert, mem_singleton, true_iff]
      by_cases hx : x 0 = true
      · right; funext i; fin_cases i; exact hx
      · left; funext i; fin_cases i; exact Bool.eq_false_iff.mpr hx
    rw [huniv, sum_pair (by intro h; have := congrFun h 0; simp at this)]
    have hw0 : weight (fun _ : Fin 1 ↦ false) = 0 := by simp [weight]
    have hw1 : weight (fun _ : Fin 1 ↦ true) = 1 := by simp [weight]
    rw [hw0, hw1]; norm_num
  have he1_0 : (modExp 1 0 (e1 1)).re = 0 := by
    rw [modExp_e1, Complex.ofReal_zero, zero_mul, Complex.exp_zero, sub_self, zero_div, pow_one,
      Complex.zero_re]
  have he1_1 : (modExp 1 ((1 : ℕ) * φ) (e1 1)).re = 3 / 4 := by
    rw [Nat.cast_one, one_mul, modExp_e1, pow_one, Complex.exp_mul_I, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin]
    dsimp only [φ]
    have hcos : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
      have : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
      rw [this, Real.cos_pi_sub, Real.cos_pi_div_three]; ring
    simp only [sub_div, Complex.sub_re, Complex.div_ofNat_re, Complex.one_re, Complex.add_re,
      Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im, Complex.I_im, hcos]
    norm_num
  have hprop := bmodCorr_eq_sum_re_modExp (n := 1) (m := 3) le_rfl ⟨1, by ring⟩ le_rfl (e1 1)
  dsimp only at hprop
  have hicc : Icc (1 : ℕ) ((3 - 1) / 2) = {1} := rfl
  rw [hicc, sum_singleton] at hprop ⊢
  dsimp only [b, φ] at hb he1_1 ⊢
  norm_num at hprop he1_1 ⊢
  rw [hb, he1_1, he1_0] at hprop
  rw [hb, he1_1]
  norm_num at hprop ⊢
  rw [hprop]; norm_num

/-! ### Claim 33, Claim 34,
  & Lemma 35 -/

/-- **Claim 33** (`corr_may17.tex:1732-1734`):
for every `m ≥ 3` and `n : ℕ`, `|modFraction n m - 1 / m| < cos(π / m) ^ n`. -/
theorem abs_modFraction_sub_inv_lt {n m : ℕ} (hm : 3 ≤ m) :
    |modFraction n m - 1 / (m : ℝ)| < Real.cos (Real.pi / m) ^ n := by
  unfold modFraction
  have h := abs_expect_weight_mod_sub_inv_lt_cos_pow (ι := Fin n) hm 0
  rw [Nat.zero_mod, Fintype.card_fin, ← one_div] at h
  exact h

/-- Footnote 1 (`corr_may17.tex:1730`): when `m = 3`, `|modFraction n 3 - 1 / 3| ≤ (2/3) * 2^{-n}`.
-/
theorem abs_modFraction_three_sub_inv_le (n : ℕ) :
    |modFraction n 3 - 1 / 3| ≤ (2 / 3 : ℝ) * (1 / 2 : ℝ) ^ n := by
  have h := abs_expect_weight_mod_sub_inv_le (ι := Fin n) (m := 3) (by decide) 0
  simp only [Nat.zero_mod, Fintype.card_fin] at h
  norm_num [Real.cos_pi_div_three] at h
  simpa [modFraction] using h

/-- Trigonometric identity for `domAngle m`: for odd `m ≥ 3`,
`sin (domAngle m) = cos (π / (2 * m))` and `|cos (domAngle m)| = sin (π / (2 * m))`. -/
theorem sin_domAngle {m : ℕ} (hm_odd : Odd m) (hm3 : 3 ≤ m) :
    Real.sin (domAngle m) = Real.cos (Real.pi / (2 * m)) := by
  have hm_pos : (0 : ℝ) < m := by positivity
  obtain ⟨_, _, hcases⟩ := closestQuarter_spec hm_odd hm3
  unfold domAngle
  rcases hcases with ⟨_, h4⟩ | ⟨_, h4⟩
  · have hℓ : (closestQuarter m : ℝ) = ((m : ℝ) + 1) / 4 := by
      have : 4 * (closestQuarter m : ℝ) = (m : ℝ) + 1 := by exact_mod_cast h4
      linarith
    have hang : (closestQuarter m : ℝ) * (2 * Real.pi / m) =
        Real.pi / 2 + Real.pi / (2 * m) := by
      rw [hℓ]; field_simp [hm_pos.ne']; ring
    rw [hang, Real.sin_add, Real.sin_pi_div_two, Real.cos_pi_div_two]
    ring
  · have hℓ : (closestQuarter m : ℝ) = ((m : ℝ) - 1) / 4 := by
      have : 4 * (closestQuarter m : ℝ) = (m : ℝ) - 1 := by
        have hm1 : 1 ≤ m := by omega
        have hc : 4 * (closestQuarter m : ℝ) = ((m - 1 : ℕ) : ℝ) := by exact_mod_cast h4
        rw [Nat.cast_sub hm1, Nat.cast_one] at hc; exact hc
      linarith
    have hang : (closestQuarter m : ℝ) * (2 * Real.pi / m) =
        Real.pi / 2 - Real.pi / (2 * m) := by
      rw [hℓ]; field_simp [hm_pos.ne']; ring
    rw [hang, Real.sin_pi_div_two_sub]

/-- **Claim 34** (`corr_may17.tex:1739-1763`):
for any odd `m ≥ 3`, `k ∈ Icc 1 ((m - 1) / 2)` with `k ≠ closestQuarter m`, and `ε > 0`, for all
sufficiently large `n` and every quadratic `p`,
`|(modExp n (k * (2π / m)) p).re| ≤ ε * √(v_{ℓ₁ φ})`. -/
theorem abs_re_modExp_other_angle_le {m k : ℕ} (hm_odd : Odd m) (hm3 : 3 ≤ m)
    (hk : k ∈ Icc 1 ((m - 1) / 2)) (hk_ne : k ≠ closestQuarter m) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ p : BoolPoly n, IsQuadraticPoly n p →
      |(modExp n (k * (2 * Real.pi / m)) p).re| ≤
        ε * Real.sqrt (vPhi n (domAngle m)) := by
  have hm_pos : (0 : ℝ) < m := by positivity
  rw [mem_Icc] at hk
  set θ := (k : ℝ) * (2 * Real.pi / m)
  set M := max |Real.sin θ| |Real.cos θ|
  -- Show `M < Real.sin (domAngle m) = Real.cos (Real.pi / (2 * m))`!
  have hM_lt : M < Real.sin (domAngle m) := by
    rw [sin_domAngle hm_odd hm3]
    refine max_lt ?_ ?_
    · -- `|sin θ| = sin θ = cos |π / 2 - θ| ≤ cos (3π / (2m)) < cos (π / (2m))`.
      have hθ_pos : 0 < θ := by
        dsimp only [θ]
        have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk.1
        positivity
      have hθ_lt_pi : θ < Real.pi := by
        dsimp only [θ]
        rw [← mul_div_assoc, div_lt_iff₀ hm_pos]
        have hk2 : 2 * k ≤ m - 1 := by omega
        have hk2_r : 2 * (k : ℝ) ≤ (m : ℝ) - 1 := by
          have : (2 * k : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by exact_mod_cast hk2
          rw [Nat.cast_sub (by omega), Nat.cast_one] at this; linarith
        nlinarith [Real.pi_pos]
      rw [abs_of_pos (Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt_pi)]
      -- Note `|m - 4k| ≥ 3` because `m` is odd and `k ≠ closestQuarter m`!
      have hdiff_ge3 : (3 : ℝ) ≤ |(m : ℝ) - 4 * (k : ℝ)| := by
        have hint : (3 : ℤ) ≤ |(m : ℤ) - 4 * (k : ℤ)| := by
          rw [le_abs]
          obtain ⟨_, _, hcases⟩ := closestQuarter_spec hm_odd hm3
          rcases hcases with ⟨_, h4⟩ | ⟨_, h4⟩ <;> omega
        have hc : ((3 : ℤ) : ℝ) ≤ (|(m : ℤ) - 4 * (k : ℤ)| : ℝ) := by exact_mod_cast hint
        simpa [Int.cast_abs] using hc
      have hsin_eq_cos : Real.sin θ = Real.cos |Real.pi / 2 - θ| := by
        rw [Real.cos_abs, Real.cos_pi_div_two_sub]
      rw [hsin_eq_cos]
      have habs_eq : |Real.pi / 2 - θ| = |(m : ℝ) - 4 * (k : ℝ)| * Real.pi / (2 * m) := by
        dsimp only [θ]
        have h1 : Real.pi / 2 - (k : ℝ) * (2 * Real.pi / m) =
            ((m : ℝ) - 4 * (k : ℝ)) * (Real.pi / (2 * m)) := by
          field_simp [hm_pos.ne']; ring
        rw [h1, abs_mul, abs_of_pos (div_pos Real.pi_pos (by linarith)), mul_div_assoc]
      have habs_lt : |Real.pi / 2 - θ| < Real.pi / 2 := by
        rw [abs_lt]; constructor <;> linarith
      refine Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity)
        (habs_lt.le.trans (by linarith [Real.pi_pos])) ?_
      rw [habs_eq]
      calc
        Real.pi / (2 * m) < 3 * Real.pi / (2 * m) := by
          rw [div_lt_div_iff₀ (by linarith) (by linarith)]
          nlinarith [Real.pi_pos, hm_pos]
        _ ≤ |(m : ℝ) - 4 * (k : ℝ)| * Real.pi / (2 * m) :=
          div_le_div_of_nonneg_right (by nlinarith [Real.pi_pos]) (by linarith)
    · -- `|cos θ| ≤ cos (π / m) < cos (π / (2m))`.
      have hcos_ub : |Real.cos θ| ≤ Real.cos (Real.pi / m) := by
        by_cases hle_half : 4 * k ≤ m
        · have h1 : Real.pi / m ≤ θ := by
            dsimp only [θ]
            have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk.1
            rw [← mul_div_assoc]
            exact div_le_div_of_nonneg_right (by nlinarith [Real.pi_pos]) hm_pos.le
          have h2 : θ ≤ Real.pi / 2 := by
            dsimp only [θ]
            have h4 : 4 * (k : ℝ) ≤ m := by exact_mod_cast hle_half
            rw [← mul_div_assoc, div_le_div_iff₀ hm_pos two_pos]
            nlinarith [Real.pi_pos]
          have hθ_nn : 0 ≤ θ := by
            have : 0 ≤ Real.pi / m := div_nonneg Real.pi_pos.le hm_pos.le
            linarith
          rw [abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], h2⟩)]
          exact Real.cos_le_cos_of_nonneg_of_le_pi (div_nonneg Real.pi_pos.le hm_pos.le)
            (h2.trans (by linarith [Real.pi_pos])) h1
        · have h1 : θ ≤ Real.pi - Real.pi / m := by
            dsimp only [θ]
            have hk2 : 2 * k ≤ m - 1 := by omega
            have hk2_r : 2 * (k : ℝ) ≤ (m : ℝ) - 1 := by
              have : (2 * k : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by exact_mod_cast hk2
              rw [Nat.cast_sub (by omega), Nat.cast_one] at this; linarith
            have hpi_sub : Real.pi - Real.pi / m = ((m : ℝ) - 1) * Real.pi / m := by
              field_simp [hm_pos.ne']
            rw [hpi_sub, ← mul_div_assoc]
            exact div_le_div_of_nonneg_right (by nlinarith [Real.pi_pos]) hm_pos.le
          have hgt : Real.pi / 2 < θ := by
            dsimp only [θ]
            have h4 : (m : ℝ) < 4 * (k : ℝ) := by exact_mod_cast not_le.mp hle_half
            rw [← mul_div_assoc, div_lt_div_iff₀ two_pos hm_pos]
            nlinarith [Real.pi_pos]
          have hpi_m_nn : 0 ≤ Real.pi / m := div_nonneg Real.pi_pos.le hm_pos.le
          have hcos_neg : Real.cos θ ≤ 0 :=
            Real.cos_nonpos_of_pi_div_two_le_of_le hgt.le (by linarith [Real.pi_pos])
          rw [abs_of_nonpos hcos_neg, ← Real.cos_pi_sub]
          exact Real.cos_le_cos_of_nonneg_of_le_pi hpi_m_nn (by linarith [Real.pi_pos])
            (by linarith)
      refine hcos_ub.trans_lt ?_
      refine Real.cos_lt_cos_of_nonneg_of_le_pi (div_nonneg Real.pi_pos.le (by linarith)) ?_ ?_
      · rw [div_le_iff₀ hm_pos]
        have hm3r : (3 : ℝ) ≤ m := by exact_mod_cast hm3
        nlinarith [Real.pi_pos]
      · rw [div_lt_div_iff₀ (by linarith) hm_pos]
        nlinarith [Real.pi_pos, hm_pos]
  -- Now `((1 + M) / (1 + sin (domAngle m))) < 1`!
  have hM_nn : 0 ≤ M := le_max_of_le_left (abs_nonneg _)
  have hsin_dom_pos : 0 < Real.sin (domAngle m) := hM_nn.trans_lt hM_lt
  let r : ℝ := (1 + M) / (1 + Real.sin (domAngle m))
  have hr_nn : 0 ≤ r := div_nonneg (by linarith) (by linarith)
  have hr_lt1 : r < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < ε ^ 2 / 2) hr_lt1
  refine ⟨N, fun n hn p hp ↦ ?_⟩
  -- For EVERY quadratic `p`, `|(modExp n θ p).re|^2 ≤ modCorr n θ p ^ 2 ≤ ((1 + M) / 2) ^ n`!
  have hre_le : |(modExp n θ p).re| ≤ modCorr n θ p :=
    (Complex.abs_re_le_norm _).trans_eq (norm_modExp_eq_modCorr n θ p)
  have hcorr_sq : modCorr n θ p ^ 2 ≤ ((1 + M) / 2) ^ n := by
    refine (modCorr_sq_le_expect_norm_contrib n θ p).trans ?_
    rw [expect_eq_sum_div_card, card_univ, card_bitString, Nat.cast_pow, Nat.cast_ofNat,
      div_pow, div_le_div_iff_of_pos_right (by positivity)]
    calc
      (∑ y : Cslib.BitString n, ‖contrib n θ p y‖)
          ≤ ∑ y : Cslib.BitString n, M ^ weight y :=
            sum_le_sum fun y _ ↦ norm_contrib_le_max_abs_pow_weight θ hp y
      _ = (1 + M) ^ n := by simpa using sum_pow_weight (ι := Fin n) M
  have hv_lb : ((1 + Real.sin (domAngle m)) / 2) ^ n / 2 ≤ vPhi n (domAngle m) := by
    rw [vPhi_eq_div, div_pow, pow_succ]
    have hnn : 0 ≤ (1 - Real.sin (domAngle m)) ^ n :=
      pow_nonneg (by linarith [Real.sin_le_one (domAngle m)]) n
    field_simp
    linarith
  have hr_pow : r ^ n ≤ ε ^ 2 / 2 := (pow_le_pow_of_le_one hr_nn hr_lt1.le hn).trans hN.le
  have hsq_bound : modCorr n θ p ^ 2 ≤ (ε * Real.sqrt (vPhi n (domAngle m))) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (vPhi_pos n (domAngle m)).le]
    dsimp only [r] at hr_pow
    have hratio : ((1 + M) / 2) ^ n / (((1 + Real.sin (domAngle m)) / 2) ^ n) =
        ((1 + M) / (1 + Real.sin (domAngle m))) ^ n := by
      rw [← div_pow]
      congr 1; field_simp
    rw [← hratio, div_le_iff₀ (pow_pos (by linarith) n)] at hr_pow
    calc
      modCorr n θ p ^ 2 ≤ ((1 + M) / 2) ^ n := hcorr_sq
      _ ≤ ε ^ 2 * (((1 + Real.sin (domAngle m)) / 2) ^ n / 2) := by linarith
      _ ≤ ε ^ 2 * vPhi n (domAngle m) := mul_le_mul_of_nonneg_left hv_lb (sq_nonneg ε)
  refine hre_le.trans ?_
  rw [← Real.sqrt_sq (show 0 ≤ modCorr n θ p from modCorrelation_nonneg _ _),
    ← Real.sqrt_sq (mul_nonneg hε.le (Real.sqrt_nonneg _))]
  exact Real.sqrt_le_sqrt hsq_bound

/-- **Lemma 35, Part 1 (`\label{lem:b-bounds-easy}`, general odd `m ≥ 3`)**
(`corr_may17.tex:1767-1772`): for any odd `m ≥ 3` and `ε > 0`, for all sufficiently large `n` and
every quadratic `p`,
`|B_m(p) - (2m / (m - 1)) * |(modExp n (domAngle m) p).re| | ≤ ε * √(v_{domAngle m})`. -/
theorem abs_bmodCorr_sub_re_domAngle_le {m : ℕ} (hm_odd : Odd m) (hm3 : 3 ≤ m) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ p : BoolPoly n, IsQuadraticPoly n p →
      |bmodCorr n m p -
          (2 * (m : ℝ) / ((m : ℝ) - 1)) * (|(modExp n (domAngle m) p).re|)| ≤
        ε * Real.sqrt (vPhi n (domAngle m)) := by
  classical
  have hm_pos : (0 : ℝ) < m := by positivity
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (3 : ℝ) ≤ m := by exact_mod_cast hm3
    linarith
  obtain ⟨hℓ_lo, hℓ_hi, _⟩ := closestQuarter_spec hm_odd hm3
  have hℓ_mem : closestQuarter m ∈ Icc 1 ((m - 1) / 2) := mem_Icc.mpr ⟨hℓ_lo, hℓ_hi⟩
  -- Step 1: Bound the sum of non-dominant angles `(Icc 1 ((m - 1) / 2)).erase (closestQuarter m)`.
  let others := (Icc 1 ((m - 1) / 2)).erase (closestQuarter m)
  let δ := ε / (4 * (2 * (m : ℝ) / ((m : ℝ) - 1) + 1) * (m : ℝ))
  have hδ_pos : 0 < δ := by positivity
  -- Choose uniform `N₁` across `k ∈ others` by finite induction on `others`!
  have hex_others : ∃ N₁ : ℕ, ∀ n ≥ N₁, ∀ p : BoolPoly n, IsQuadraticPoly n p →
      ∀ k ∈ others,
        |(modExp n (k * (2 * Real.pi / m)) p).re| ≤
          δ * Real.sqrt (vPhi n (domAngle m)) := by
    suffices hfin : ∀ S : Finset ℕ, S ⊆ others →
        ∃ N₁ : ℕ, ∀ n ≥ N₁, ∀ p : BoolPoly n, IsQuadraticPoly n p →
          ∀ k ∈ S, |(modExp n (k * (2 * Real.pi / m)) p).re| ≤
            δ * Real.sqrt (vPhi n (domAngle m)) from hfin others Subset.rfl
    intro S
    induction S using Finset.induction_on with
    | empty => exact fun _ ↦ ⟨0, fun _ _ _ _ _ hk ↦ absurd hk (notMem_empty _)⟩
    | insert k S hkS ih =>
      intro hsub
      have hk_oth : k ∈ others := hsub (mem_insert_self k S)
      obtain ⟨Nk, hNk⟩ := abs_re_modExp_other_angle_le hm_odd hm3 (mem_of_mem_erase hk_oth)
        (ne_of_mem_erase hk_oth) hδ_pos
      obtain ⟨NS, hNS⟩ := ih ((subset_insert k S).trans hsub)
      refine ⟨max Nk NS, fun n hn p hp j hj ↦ ?_⟩
      rcases mem_insert.mp hj with rfl | hjS
      · exact hNk n ((le_max_left _ _).trans hn) p hp
      · exact hNS n ((le_max_right _ _).trans hn) p hp j hjS
  obtain ⟨N₁, hN₁⟩ := hex_others
  -- Step 2: Bound `cos(π / m) ^ n = o(√(v_{domAngle m}))`!
  have hcos_pos : 0 < Real.cos (Real.pi / m) := by
    have hdiv_pos : 0 < Real.pi / (m : ℝ) := div_pos Real.pi_pos hm_pos
    refine Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], ?_⟩
    rw [div_lt_div_iff₀ hm_pos two_pos]
    have : (3 : ℝ) ≤ m := by exact_mod_cast hm3
    nlinarith [Real.pi_pos]
  have hcos_lt_sin : Real.cos (Real.pi / m) < Real.sin (domAngle m) := by
    rw [sin_domAngle hm_odd hm3]
    refine Real.cos_lt_cos_of_nonneg_of_le_pi (div_nonneg Real.pi_pos.le (by linarith)) ?_ ?_
    · rw [div_le_iff₀ hm_pos]
      have : (3 : ℝ) ≤ m := by exact_mod_cast hm3
      nlinarith [Real.pi_pos]
    · rw [div_lt_div_iff₀ (by linarith) hm_pos]
      nlinarith [Real.pi_pos, hm_pos]
  have hsin_le1 : Real.sin (domAngle m) ≤ 1 := Real.sin_le_one _
  -- Note `cos(π / m) ^ 2 < (1 + sin(domAngle m)) / 2` because `s^2 ≤ s < (1 + s) / 2` for `s < 1`,
  -- or
  -- `cos(π / m) < 1 ⟹ cos(π / m)^2 < (1 + cos(π/m))/2 < (1 + sin(domAngle m))/2`!
  have hcos_lt1 : Real.cos (Real.pi / m) < 1 := hcos_lt_sin.trans_le hsin_le1
  let r_b : ℝ := Real.cos (Real.pi / m) ^ 2 / ((1 + Real.sin (domAngle m)) / 2)
  have hrb_nn : 0 ≤ r_b := div_nonneg (sq_nonneg _) (by linarith)
  have hrb_lt1 : r_b < 1 := by
    dsimp only [r_b]
    rw [div_lt_one (by linarith)]
    have hsq : Real.cos (Real.pi / m) ^ 2 < (1 + Real.cos (Real.pi / m)) / 2 := by
      nlinarith [hcos_lt1, hcos_pos]
    linarith
  let η : ℝ := min (1 / (6 * (m : ℝ) ^ 2))
    (ε / (32 * (m : ℝ) ^ 3 + 1))
  have hη_pos : 0 < η := lt_min (by positivity) (by positivity)
  obtain ⟨N₂, hN₂⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < η ^ 2 / 2) hrb_lt1
  refine ⟨max (max N₁ N₂) 1, fun n hn p hp ↦ ?_⟩
  have hn1 : N₁ ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hn)
  have hn2 : N₂ ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hn)
  have hn_pos : 1 ≤ n := (le_max_right _ _).trans hn
  set v := Real.sqrt (vPhi n (domAngle m))
  have hv_pos : 0 < v := Real.sqrt_pos.mpr (vPhi_pos n _)
  -- Show `cos(π / m) ^ n ≤ η * v` and `cos(π / m) ^ n ≤ η` (`v ≤ 1`).
  have hv_le1 : v ≤ 1 := by
    dsimp only [v]
    rw [Real.sqrt_le_one, vPhi_eq_div, div_le_one (by positivity), pow_succ]
    have h1 : (1 + Real.sin (domAngle m)) ^ n ≤ (2 : ℝ) ^ n :=
      pow_le_pow_left₀ (by linarith) (by linarith) n
    have h2 : (1 - Real.sin (domAngle m)) ^ n ≤ (2 : ℝ) ^ n :=
      pow_le_pow_left₀ (by linarith) (by linarith) n
    linarith
  have hcos_le_ηv : Real.cos (Real.pi / m) ^ n ≤ η * v := by
    have hrb_pow : r_b ^ n ≤ η ^ 2 / 2 :=
      (pow_le_pow_of_le_one hrb_nn hrb_lt1.le hn2).trans hN₂.le
    dsimp only [r_b] at hrb_pow
    rw [div_pow, ← pow_mul, mul_comm 2 n, pow_mul,
      div_le_iff₀ (pow_pos (by linarith) n)] at hrb_pow
    have hv_lb : ((1 + Real.sin (domAngle m)) / 2) ^ n / 2 ≤ v ^ 2 := by
      dsimp only [v]
      rw [Real.sq_sqrt (vPhi_pos n _).le, vPhi_eq_div, div_pow, pow_succ]
      have hnn : 0 ≤ (1 - Real.sin (domAngle m)) ^ n := pow_nonneg (by linarith) n
      field_simp; linarith
    have hsq : (Real.cos (Real.pi / m) ^ n) ^ 2 ≤ (η * v) ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left hv_lb (sq_nonneg η)
      rw [mul_pow]
      linarith
    rw [← Real.sqrt_sq (pow_nonneg hcos_pos.le n),
      ← Real.sqrt_sq (mul_nonneg hη_pos.le hv_pos.le)]
    exact Real.sqrt_le_sqrt hsq
  set b := modFraction n m
  set φ := 2 * Real.pi / m
  have hb_diff : |b - 1 / (m : ℝ)| ≤ η * v :=
    (abs_modFraction_sub_inv_lt hm3).le.trans hcos_le_ηv
  have hb_diff_small : |b - 1 / (m : ℝ)| ≤ 1 / (6 * (m : ℝ) ^ 2) := by
    calc |b - 1 / (m : ℝ)| ≤ η * v := hb_diff
    _ ≤ η * 1 := mul_le_mul_of_nonneg_left hv_le1 hη_pos.le
    _ ≤ 1 / (6 * (m : ℝ) ^ 2) := by rw [mul_one]; exact min_le_left _ _
  -- Hence `b ≥ 1 / (2m)` and `1 - b ≥ 1 / 2`, so `b * (1 - b) ≥ 1 / (4m)`.
  have hm_ge3 : (3 : ℝ) ≤ m := by exact_mod_cast hm3
  have hm_le_sq : (m : ℝ) ≤ (m : ℝ) ^ 2 := by
    have : (1 : ℝ) * m ≤ (m : ℝ) * m := mul_le_mul_of_nonneg_right (by linarith) hm_pos.le
    linarith [sq (m : ℝ)]
  have hm2_ge9 : (9 : ℝ) ≤ (m : ℝ) ^ 2 := by
    have : (3 : ℝ) * 3 ≤ (m : ℝ) * m := mul_le_mul hm_ge3 hm_ge3 (by norm_num) hm_pos.le
    linarith [sq (m : ℝ)]
  have hb_ge : 1 / (2 * (m : ℝ)) ≤ b := by
    have h1 := (abs_le.mp hb_diff_small).1
    have hsub1 : 1 / (6 * (m : ℝ) ^ 2) ≤ 1 / (2 * (m : ℝ)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
    have hsub2 : 1 / (2 * (m : ℝ)) + 1 / (2 * (m : ℝ)) = 1 / (m : ℝ) := by field_simp; ring
    linarith
  have h1b_ge : (1 / 2 : ℝ) ≤ 1 - b := by
    have h2 := (abs_le.mp hb_diff_small).2
    have hsub1 : 1 / (m : ℝ) ≤ 1 / 3 := by rw [div_le_div_iff₀ hm_pos (by positivity)]; linarith
    have hsub2 : 1 / (6 * (m : ℝ) ^ 2) ≤ 1 / 54 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
    linarith
  have hb_nn : 0 ≤ b := le_trans (by positivity) hb_ge
  have hbb_ge : 1 / (4 * (m : ℝ)) ≤ b * (1 - b) := by
    calc 1 / (4 * (m : ℝ)) = (1 / (2 * (m : ℝ))) * (1 / 2) := by ring
    _ ≤ b * (1 - b) := mul_le_mul hb_ge h1b_ge (by norm_num) hb_nn
  have hbb_pos : 0 < b * (1 - b) := lt_of_lt_of_le (by positivity) hbb_ge
  -- Bound `|1 / (b * (1 - b)) - m^2 / (m - 1)| ≤ 8 * m^3 * |b - 1 / m|`.
  have hm3_nn : 0 ≤ (m : ℝ) ^ 3 := by positivity
  have hinv_diff : |1 / (b * (1 - b)) - (m : ℝ) ^ 2 / ((m : ℝ) - 1)| ≤
      8 * (m : ℝ) ^ 3 * |b - 1 / (m : ℝ)| := by
    have hb_ne : b ≠ 0 := by linarith [div_pos one_pos (mul_pos two_pos hm_pos)]
    have h1b_ne : 1 - b ≠ 0 := by linarith
    have hident : 1 / (b * (1 - b)) - (m : ℝ) ^ 2 / ((m : ℝ) - 1) =
        ((m : ℝ) ^ 2 * (b - 1 / (m : ℝ)) * (b - 1 + 1 / (m : ℝ))) /
          (b * (1 - b) * ((m : ℝ) - 1)) := by
      field_simp [hb_ne, h1b_ne, hm1_pos.ne', hm_pos.ne']
      ring
    rw [hident, abs_div, abs_mul, abs_mul, abs_sq, abs_of_pos (mul_pos hbb_pos hm1_pos)]
    have hb_le1 : b ≤ 1 := by linarith
    have h1m_pos : 0 ≤ 1 / (m : ℝ) := by positivity
    have h1m_le1 : 1 / (m : ℝ) ≤ 1 := by rw [div_le_one hm_pos]; linarith
    have hmid_le : |b - 1 + 1 / (m : ℝ)| ≤ 2 := by
      rw [abs_le]; constructor <;> linarith
    have hden_ge : (1 / (4 * (m : ℝ))) * ((m : ℝ) - 1) ≤ b * (1 - b) * ((m : ℝ) - 1) :=
      mul_le_mul_of_nonneg_right hbb_ge hm1_pos.le
    have h1_le_m1 : (2 : ℝ) ≤ (m : ℝ) - 1 := by linarith
    calc
      (m : ℝ) ^ 2 * |b - 1 / (m : ℝ)| * |b - 1 + 1 / (m : ℝ)| /
          (b * (1 - b) * ((m : ℝ) - 1))
          ≤ ((m : ℝ) ^ 2 * |b - 1 / (m : ℝ)| * 2) /
              ((1 / (4 * (m : ℝ))) * 2) := by
            refine div_le_div₀ (by positivity) ?_ (by positivity) ?_
            · exact mul_le_mul_of_nonneg_left hmid_le (by positivity)
            · exact le_trans (mul_le_mul_of_nonneg_left h1_le_m1 (by positivity)) hden_ge
      _ = 4 * (m : ℝ) ^ 3 * |b - 1 / (m : ℝ)| := by field_simp
      _ ≤ 8 * (m : ℝ) ^ 3 * |b - 1 / (m : ℝ)| := by
        have hnn : 0 ≤ (m : ℝ) ^ 3 * |b - 1 / (m : ℝ)| := mul_nonneg hm3_nn (abs_nonneg _)
        linarith
  -- Apply Proposition 32!
  rw [bmodCorr_eq_sum_re_modExp hn_pos hm_odd hm3 p]
  set S_all := (2 / (m : ℝ)) * (∑ k ∈ Icc 1 ((m - 1) / 2), (modExp n (k * φ) p).re) +
    (1 / (m : ℝ) - b) * (modExp n 0 p).re
  set E_dom := (modExp n (domAngle m) p).re
  -- Note `|S_all| ≤ 2`: `∑_{k} |(modExp).re| ≤ (m - 1)/2`, so `(2/m) * (m-1)/2 + |1/m - b| ≤ 1 + 1
  -- = 2`.
  have hmodExp_le1 : ∀ θ : ℝ, |(modExp n θ p).re| ≤ 1 := fun θ ↦ by
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_modExp_eq_modCorr]
    exact modCorrelation_le_one _ _
  have hS_all_le2 : |S_all| ≤ 2 := by
    dsimp only [S_all]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos (div_pos two_pos hm_pos), abs_mul]
    have hsum_le : |∑ k ∈ Icc 1 ((m - 1) / 2), (modExp n (k * φ) p).re| ≤ (m : ℝ) / 2 := by
      refine (abs_sum_le_sum_abs _ _).trans ?_
      calc
        (∑ k ∈ Icc 1 ((m - 1) / 2), |(modExp n (k * φ) p).re|)
            ≤ ∑ _k ∈ Icc 1 ((m - 1) / 2), (1 : ℝ) := sum_le_sum fun k _ ↦ hmodExp_le1 _
        _ = #(Icc 1 ((m - 1) / 2)) := by simp
        _ ≤ (m : ℝ) / 2 := by
              rw [Nat.card_Icc]
              have h2 : 2 * ((m - 1) / 2 + 1 - 1) ≤ m := by omega
              have h2r : 2 * (((m - 1) / 2 + 1 - 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast h2
              linarith
    have hb_le1 : |1 / (m : ℝ) - b| ≤ 1 := by
      rw [abs_sub_comm]
      have h6m2 : 1 / (6 * (m : ℝ) ^ 2) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
      linarith [hb_diff_small]
    have h0_le1 : |(modExp n 0 p).re| ≤ 1 := hmodExp_le1 0
    calc
      (2 / (m : ℝ)) * |∑ k ∈ Icc 1 ((m - 1) / 2), (modExp n (k * φ) p).re| +
          |1 / (m : ℝ) - b| * |(modExp n 0 p).re|
          ≤ (2 / (m : ℝ)) * ((m : ℝ) / 2) + 1 * 1 :=
            add_le_add (mul_le_mul_of_nonneg_left hsum_le (div_nonneg zero_le_two hm_pos.le))
              (mul_le_mul hb_le1 h0_le1 (abs_nonneg _) zero_le_one)
      _ = 2 := by field_simp [hm_pos.ne']; ring
  -- Bound `|(|S_all|) - (2 / m) * (|E_dom|)|` via reverse triangle inequality!
  have hS_diff : |(|S_all|) - (2 / (m : ℝ)) * (|E_dom|)| ≤
      (2 / (m : ℝ)) * (#others : ℝ) * (δ * v) + η * v := by
    have hrev : |(|S_all|) - (|(2 / (m : ℝ)) * E_dom|)| ≤ |S_all - (2 / (m : ℝ)) * E_dom| :=
      abs_abs_sub_abs_le_abs_sub _ _
    rw [abs_mul, abs_of_pos (div_pos two_pos hm_pos)] at hrev
    refine hrev.trans ?_
    have hsplit : S_all - (2 / (m : ℝ)) * E_dom =
        (2 / (m : ℝ)) * (∑ k ∈ others, (modExp n (k * φ) p).re) +
          (1 / (m : ℝ) - b) * (modExp n 0 p).re := by
      dsimp only [S_all, others, E_dom, domAngle, φ]
      rw [← sum_erase_add (Icc 1 ((m - 1) / 2)) _ hℓ_mem]
      ring
    rw [hsplit]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_pos (div_pos two_pos hm_pos), mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (div_nonneg zero_le_two hm_pos.le)
      refine (abs_sum_le_sum_abs _ _).trans ?_
      calc
        (∑ k ∈ others, |(modExp n (k * φ) p).re|)
            ≤ ∑ _k ∈ others, δ * v := sum_le_sum fun k hk ↦ hN₁ n hn1 p hp k hk
        _ = (#others : ℝ) * (δ * v) := by rw [sum_const, nsmul_eq_mul]
    · rw [abs_mul, abs_sub_comm]
      calc |b - 1 / (m : ℝ)| * |(modExp n 0 p).re|
          ≤ (η * v) * 1 :=
            mul_le_mul hb_diff (hmodExp_le1 0) (abs_nonneg _) (mul_nonneg hη_pos.le hv_pos.le)
        _ = η * v := mul_one _
  -- Combine `1 / (b * (1 - b)) * |S_all| - (m^2 / (m - 1)) * ((2 / m) * |E_dom|)`!
  have hmain_split : (1 / (b * (1 - b))) * |S_all| -
      (2 * (m : ℝ) / ((m : ℝ) - 1)) * |E_dom| =
      (1 / (b * (1 - b)) - (m : ℝ) ^ 2 / ((m : ℝ) - 1)) * |S_all| +
        ((m : ℝ) ^ 2 / ((m : ℝ) - 1)) * (|S_all| - (2 / (m : ℝ)) * |E_dom|) := by
    field_simp [hm_pos.ne', hm1_pos.ne']; ring
  rw [hmain_split]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_pos (div_pos (pow_pos hm_pos 2) hm1_pos), abs_abs]
  have hterm1 : |1 / (b * (1 - b)) - (m : ℝ) ^ 2 / ((m : ℝ) - 1)| * |S_all| ≤ (ε / 2) * v := by
    calc
      |1 / (b * (1 - b)) - (m : ℝ) ^ 2 / ((m : ℝ) - 1)| * |S_all|
          ≤ (8 * (m : ℝ) ^ 3 * (η * v)) * 2 :=
            mul_le_mul (hinv_diff.trans (mul_le_mul_of_nonneg_left hb_diff (by positivity)))
              hS_all_le2 (abs_nonneg _) (by positivity)
      _ = (16 * (m : ℝ) ^ 3 * η) * v := by ring
      _ ≤ (ε / 2) * v := by
            refine mul_le_mul_of_nonneg_right ?_ hv_pos.le
            have hη2 : η ≤ ε / (32 * (m : ℝ) ^ 3 + 1) := min_le_right _ _
            calc
              16 * (m : ℝ) ^ 3 * η
                  ≤ 16 * (m : ℝ) ^ 3 * (ε / (32 * (m : ℝ) ^ 3 + 1)) :=
                    mul_le_mul_of_nonneg_left hη2 (by positivity)
              _ ≤ ε / 2 := by
                    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]
                    have hm3_ε : 0 ≤ (m : ℝ) ^ 3 * ε := mul_nonneg hm3_nn hε.le
                    linarith
  have hterm2 : ((m : ℝ) ^ 2 / ((m : ℝ) - 1)) * |(|S_all|) - (2 / (m : ℝ)) * (|E_dom|)| ≤
      (ε / 2) * v := by
    have hcard_oth : (#others : ℝ) ≤ m := by
      have : #others ≤ m := (card_erase_le).trans
        (by rw [Nat.card_Icc]; omega)
      exact_mod_cast this
    have hm2_le : (m : ℝ) ^ 2 / ((m : ℝ) - 1) ≤ 2 * (m : ℝ) ^ 2 := by
      rw [div_le_iff₀ hm1_pos]
      have hmul := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ 2 * ((m : ℝ) - 1) by linarith)
        (sq_nonneg (m : ℝ))
      linarith
    calc
      ((m : ℝ) ^ 2 / ((m : ℝ) - 1)) * |(|S_all|) - (2 / (m : ℝ)) * (|E_dom|)|
          ≤ ((m : ℝ) ^ 2 / ((m : ℝ) - 1)) *
              ((2 / (m : ℝ)) * (m : ℝ) * (δ * v) + η * v) := by
            refine mul_le_mul_of_nonneg_left (hS_diff.trans ?_)
              (div_nonneg (sq_nonneg _) hm1_pos.le)
            exact add_le_add
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hcard_oth (div_nonneg zero_le_two hm_pos.le))
                (mul_nonneg hδ_pos.le hv_pos.le))
              le_rfl
      _ = (2 * (m : ℝ) / ((m : ℝ) - 1)) * (m : ℝ) * δ * v +
            ((m : ℝ) ^ 2 / ((m : ℝ) - 1)) * η * v := by
            field_simp [hm_pos.ne', hm1_pos.ne']
      _ ≤ (ε / 4) * v + (ε / 4) * v := by
            refine add_le_add ?_ ?_
            · dsimp only [δ]
              refine mul_le_mul_of_nonneg_right ?_ hv_pos.le
              have : (2 * (m : ℝ) / ((m : ℝ) - 1)) * (m : ℝ) *
                  (ε / (4 * (2 * (m : ℝ) / ((m : ℝ) - 1) + 1) * (m : ℝ))) =
                  (ε / 4) * ((2 * (m : ℝ) / ((m : ℝ) - 1)) /
                    (2 * (m : ℝ) / ((m : ℝ) - 1) + 1)) := by
                field_simp [hm_pos.ne']
              rw [this]
              exact mul_le_of_le_one_right (by positivity)
                ((div_le_one (by positivity)).mpr (by linarith))
            · refine mul_le_mul_of_nonneg_right ?_ hv_pos.le
              have hη2 : η ≤ ε / (32 * (m : ℝ) ^ 3 + 1) := min_le_right _ _
              calc
                ((m : ℝ) ^ 2 / ((m : ℝ) - 1)) * η
                    ≤ (2 * (m : ℝ) ^ 2) * (ε / (32 * (m : ℝ) ^ 3 + 1)) :=
                      mul_le_mul hm2_le hη2 hη_pos.le (by positivity)
                _ ≤ ε / 4 := by
                      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
                      have hm2_le_m3 : (m : ℝ) ^ 2 ≤ (m : ℝ) ^ 3 :=
                        pow_le_pow_right₀ (by linarith) (by decide)
                      have hmul := mul_le_mul_of_nonneg_right hm2_le_m3 hε.le
                      have hm3_ε : 0 ≤ (m : ℝ) ^ 3 * ε := mul_nonneg hm3_nn hε.le
                      linarith
      _ = (ε / 2) * v := by ring
  exact (add_le_add hterm1 hterm2).trans_eq (by ring)

/-- **Lemma 35, Part 2 (`\label{lem:b-bounds-easy}`, `m = 3` `O(2^{-n})` refinement)**
(`corr_may17.tex:1774-1776`): for all `n ≥ 1` and every `p : BoolPoly n`,
`|B_3(p) - 3 * |(modExp n (2π / 3) p).re| | ≤ 32 * (1 / 2) ^ n`. -/
theorem abs_bmodCorr_three_sub_le {n : ℕ} (hn : 1 ≤ n) (p : BoolPoly n) :
    |bmodCorr n 3 p - 3 * (|(modExp n (2 * Real.pi / 3) p).re|)| ≤ 32 * (1 / 2 : ℝ) ^ n := by
  have hmodExp_le1 : ∀ θ : ℝ, |(modExp n θ p).re| ≤ 1 := fun θ ↦ by
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_modExp_eq_modCorr]
    exact modCorrelation_le_one _ _
  have hprop := bmodCorr_eq_sum_re_modExp hn ⟨1, by ring⟩ le_rfl p
  dsimp only at hprop
  have hicc : Icc 1 ((3 - 1) / 2) = {1} := rfl
  rw [hicc, sum_singleton, Nat.cast_one, one_mul, show ((3 : ℕ) : ℝ) = 3 by norm_num] at hprop
  set b := modFraction n 3
  have hb_bound := abs_modFraction_three_sub_inv_le n
  by_cases hn2 : 2 ≤ n
  · -- For `n ≥ 2`, `|b - 1/3| ≤ 1/6`, so `b ∈ [1/6, 1/2]` and `b * (1 - b) ≥ 5/36`.
    have hb_small : |b - 1 / 3| ≤ 1 / 6 := by
      refine hb_bound.trans ?_
      have : (1 / 2 : ℝ) ^ n ≤ (1 / 2 : ℝ) ^ 2 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hn2
      linarith
    have hb_lo : 1 / 6 ≤ b := by linarith [(abs_le.mp hb_small).1]
    have hb_hi : b ≤ 1 / 2 := by linarith [(abs_le.mp hb_small).2]
    have hbb_ge : 5 / 36 ≤ b * (1 - b) := by nlinarith
    have hbb_pos : 0 < b * (1 - b) := by linarith
    have hinv_diff : |1 / (b * (1 - b)) - 9 / 2| ≤ 26 * |b - 1 / 3| := by
      have hb_ne : b ≠ 0 := by linarith
      have h1b_ne : 1 - b ≠ 0 := by linarith
      have hid : 1 / (b * (1 - b)) - 9 / 2 =
          (9 * (b - 1 / 3) * (b - 2 / 3)) / (2 * b * (1 - b)) := by
        field_simp [hb_ne, h1b_ne]; ring
      have h9 : |(9 : ℝ)| = 9 := by norm_num
      have hden_abs : |2 * b * (1 - b)| = 2 * b * (1 - b) := abs_of_pos (by linarith)
      rw [hid, abs_div, abs_mul, abs_mul, h9, hden_abs]
      have hmid : |b - 2 / 3| ≤ 1 / 2 := by rw [abs_le]; constructor <;> linarith
      calc
        9 * |b - 1 / 3| * |b - 2 / 3| / (2 * b * (1 - b))
            ≤ (9 * |b - 1 / 3| * (1 / 2)) / (5 / 18) := by
              refine div_le_div₀ (by positivity)
                (mul_le_mul_of_nonneg_left hmid (by positivity))
                (by norm_num) (by linarith [hbb_ge])
        _ = (81 / 5 : ℝ) * |b - 1 / 3| := by ring
        _ ≤ 26 * |b - 1 / 3| := by linarith [abs_nonneg (b - 1 / 3)]
    rw [hprop]
    set S := (2 / (3 : ℝ)) * (modExp n (2 * Real.pi / 3) p).re +
      (1 / (3 : ℝ) - b) * (modExp n 0 p).re
    set E := (modExp n (2 * Real.pi / 3) p).re
    have hS_le1 : |S| ≤ 1 := by
      dsimp only [S]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num), abs_sub_comm]
      have hterm0 : |b - 1 / 3| * |(modExp n 0 p).re| ≤ (1 / 6) * 1 :=
        mul_le_mul hb_small (hmodExp_le1 0) (abs_nonneg _) (by norm_num)
      linarith [hmodExp_le1 (2 * Real.pi / 3), hterm0]
    have hS_diff : |(|S|) - (2 / (3 : ℝ)) * (|E|)| ≤ |b - 1 / 3| := by
      have hrev : |(|S|) - (2 / (3 : ℝ)) * (|E|)| ≤ |S - (2 / (3 : ℝ)) * E| := by
        have h := abs_abs_sub_abs_le_abs_sub S ((2 / (3 : ℝ)) * E)
        rw [abs_mul] at h
        have h23 : |(2 / (3 : ℝ))| = 2 / 3 := by norm_num
        rwa [h23] at h
      refine hrev.trans ?_
      have : S - (2 / (3 : ℝ)) * E = (1 / (3 : ℝ) - b) * (modExp n 0 p).re := by
        dsimp only [S]; ring
      rw [this, abs_mul, abs_sub_comm]
      exact mul_le_of_le_one_right (abs_nonneg _) (hmodExp_le1 0)
    have hrew : (1 / (b * (1 - b))) * |S| - 3 * |E| =
        (1 / (b * (1 - b)) - 9 / 2) * |S| + (9 / 2) * (|S| - (2 / (3 : ℝ)) * |E|) := by ring
    rw [hrew]
    refine (abs_add_le _ _).trans ?_
    have h92 : |(9 / (2 : ℝ))| = 9 / 2 := by norm_num
    rw [abs_mul, abs_mul, h92]
    have hprod1 : |1 / (b * (1 - b)) - 9 / 2| * |(|S|)| ≤ (26 * |b - 1 / 3|) * 1 :=
      mul_le_mul hinv_diff (by rw [abs_abs]; exact hS_le1) (abs_nonneg _)
        (mul_nonneg (by norm_num) (abs_nonneg _))
    have hpow_nn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n := pow_nonneg (by norm_num) n
    linarith [hprod1, hS_diff, hb_bound, hpow_nn]
  · -- `n = 1`: `32 * (1 / 2)^1 = 16`, while `|B_3(p)| ≤ 2` and `3 * |E| ≤ 3`, so `|...| ≤ 5 ≤ 16`.
    have hn1 : n = 1 := by omega
    subst hn1
    have hb1 : b = 1 / 2 := by
      dsimp only [b, modFraction]
      rw [Fintype.expect_eq_sum_div_card]
      have hcard : Fintype.card (Cslib.BitString 1) = 2 := by decide
      rw [hcard]
      have huniv : (univ : Finset (Cslib.BitString 1)) = {fun _ ↦ false, fun _ ↦ true} := by
        ext x
        simp only [mem_univ, mem_insert, mem_singleton, true_iff]
        by_cases hx : x 0 = true
        · right; funext i; fin_cases i; exact hx
        · left; funext i; fin_cases i; exact Bool.eq_false_iff.mpr hx
      rw [huniv, sum_pair (by intro h; have := congrFun h 0; simp at this)]
      have hw0 : weight (fun _ : Fin 1 ↦ false) = 0 := by simp [weight]
      have hw1 : weight (fun _ : Fin 1 ↦ true) = 1 := by simp [weight]
      rw [hw0, hw1]; norm_num
    rw [hprop, hb1]
    have hE1 := hmodExp_le1 (2 * Real.pi / 3)
    have hE0 := hmodExp_le1 0
    have htri : |(2 / (3 : ℝ)) * (modExp 1 (2 * Real.pi / 3) p).re +
        (1 / (3 : ℝ) - 1 / 2) * (modExp 1 0 p).re| ≤ 5 / 6 := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      have h23 : |(2 / (3 : ℝ))| = 2 / 3 := by norm_num
      have h16 : |(1 / (3 : ℝ) - 1 / 2)| = 1 / 6 := by norm_num
      rw [h23, h16]; linarith
    calc
      |1 / (1 / 2 * (1 - 1 / 2 : ℝ)) *
          (|(2 / (3 : ℝ)) * (modExp 1 (2 * Real.pi / 3) p).re +
            (1 / (3 : ℝ) - 1 / 2) * (modExp 1 0 p).re|) -
          3 * (|(modExp 1 (2 * Real.pi / 3) p).re|)|
          ≤ |1 / (1 / 2 * (1 - 1 / 2 : ℝ)) *
              (|(2 / (3 : ℝ)) * (modExp 1 (2 * Real.pi / 3) p).re +
                (1 / (3 : ℝ) - 1 / 2) * (modExp 1 0 p).re|)| +
              |3 * (|(modExp 1 (2 * Real.pi / 3) p).re|)| := abs_sub _ _
      _ ≤ 4 * (5 / 6) + 3 * 1 := by
            rw [abs_mul, abs_abs, abs_mul, abs_abs]
            have h4 : |1 / (1 / 2 * (1 - 1 / 2 : ℝ))| = 4 := by norm_num
            have h3 : |(3 : ℝ)| = 3 := by norm_num
            rw [h4, h3]
            linarith [htri, hE1]
      _ ≤ 32 * (1 / 2 : ℝ) ^ 1 := by norm_num

end Papers.arxiv_2311_09370
