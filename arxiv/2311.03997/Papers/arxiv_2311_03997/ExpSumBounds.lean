module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuchen Ding, Takao Komatsu, "On a
   conjecture of Ram\'{\i}rez Alfons\'{\i}n and Ska{\l}ba III", arXiv:2311.03997v1,
   https://arxiv.org/abs/2311.03997v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Analytic.FareyArcs.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Exponential Sum Estimates for Two-Generator Frobenius Forms

This module formalizes the bilinear lattice exponential sum `hSum` and the unweighted major-arc
geometric sum `tSum` used in the Hardy--Littlewood circle-method analysis of primes represented by
$c x + d y$:

- Factorization, periodicity, continuity, conjugation symmetry, and guarded reciprocal-cap bounds
  for `hSum` (`hSum_eq_mul`, `norm_hSum_le_expSumCap_mul`) and `tSum`
  (`norm_tSum_le_inv_distInt`).
- The mean-value $L^1$ bound $\int_0^1 |h(-\alpha)|\,\mathrm{d}\alpha \le 96 (\log g)^2$ for
  coprime $3 \le c < d$ with $g = c d - c - d$ (`integral_norm_hSum_neg_le`).
- The principal-arc tail integral estimate on $[-1/2, -Q/g] \cup [Q/g, 1/2]$
  (`integral_tSum_mul_hSum_neg_tail_le`).
- The pointwise major-arc bound $|h(-a/q - \theta)| \le 4 q d$ for $2 \le q \le Q < c^{1/3}$ and
  $\gcd(a, q) = 1$ (`norm_hSum_neg_majorArc_le`).

## Main declarations

- `hSum`, `hSum_eq_mul`, `hSum_periodic`, `continuous_hSum`, `norm_hSum_neg`, `norm_hSum_le_mul`,
  `norm_hSum_le_expSumCap_mul`: bilinear exponential sum $h(\alpha)$ and its basic algebraic and
  analytic properties.
- `tSum`, `tSum_periodic`, `continuous_tSum`, `norm_tSum_le_inv_distInt`: unweighted geometric
  exponential sum and its nearest-integer reciprocal bound.
- `integral_norm_hSum_neg_le`: unit-period $L^1$ bound for $h(-\alpha)$.
- `integral_tSum_mul_hSum_neg_tail_le`: principal major-arc tail integral bound.
- `norm_hSum_neg_majorArc_le`: non-principal major-arc pointwise bound on $h(-a/q - \theta)$.

## Source correspondence

- `main.tex`: definition and
  factorization of $h(\alpha)$.
- `main.tex`: unit-interval $L^1$ estimate for
  $|h(-\alpha)|$.
- `main.tex`: principal major-arc tail integral
  estimate for $\sum_{0 < n \le g} e(\theta n) h(-\theta)$.
- `main.tex`: pointwise major-arc estimate for
  $h(-a/q - \theta)$ with $2 \le q \le Q < c^{1/3}$.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2311_03997

@[expose] public section

/-! ### Bilinear exponential sum `hSum` -/

/-- Bilinear exponential sum $h(\alpha) = \sum_{x = 0}^{d} \sum_{y = 0}^{c} e(\alpha(c x + d y))$
over the box $[0, d] \times [0, c]$. -/
noncomputable def hSum (c d : ℕ) (α : ℝ) : ℂ :=
  ∑ x ∈ Finset.Icc 0 d, ∑ y ∈ Finset.Icc 0 c,
    CircleMethod.stdExp (α * ((c * x + d * y : ℕ) : ℝ))

/-- Definitional equality for `hSum`. -/
theorem hSum_def (c d : ℕ) (α : ℝ) :
    hSum c d α =
      ∑ x ∈ Finset.Icc 0 d, ∑ y ∈ Finset.Icc 0 c,
        CircleMethod.stdExp (α * ((c * x + d * y : ℕ) : ℝ)) := by rfl

/-- Factorization of `hSum` into the product of two one-dimensional geometric exponential sums. -/
theorem hSum_eq_mul (c d : ℕ) (α : ℝ) :
    hSum c d α =
      (∑ x ∈ Finset.Icc 0 d, CircleMethod.stdExp ((x : ℝ) * (c * α))) *
        (∑ y ∈ Finset.Icc 0 c, CircleMethod.stdExp ((y : ℝ) * (d * α))) := by
  rw [hSum_def, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  rw [← CircleMethod.stdExp_add]
  congr 1
  push_cast
  ring

/-- The bilinear exponential sum `hSum c d` is $1$-periodic. -/
theorem hSum_periodic (c d : ℕ) : Function.Periodic (hSum c d) 1 := by
  intro α
  simp only [hSum_def]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  rw [show (α + 1) * ((c * x + d * y : ℕ) : ℝ) =
      α * ((c * x + d * y : ℕ) : ℝ) + (((c * x + d * y : ℕ) : ℤ) : ℝ) by push_cast; ring,
    CircleMethod.stdExp_add_intCast]

/-- Continuity of `hSum c d` on $\mathbb{R}$. -/
@[fun_prop]
theorem continuous_hSum (c d : ℕ) : Continuous (hSum c d) := by
  rw [show hSum c d = fun α : ℝ ↦ ∑ x ∈ Finset.Icc 0 d, ∑ y ∈ Finset.Icc 0 c,
    CircleMethod.stdExp (α * ((c * x + d * y : ℕ) : ℝ)) from funext (hSum_def c d)]
  fun_prop

/-- Evenness $\|h(-\alpha)\| = \|h(\alpha)\|$ of the modulus of `hSum`. -/
theorem norm_hSum_neg (c d : ℕ) (α : ℝ) : ‖hSum c d (-α)‖ = ‖hSum c d α‖ := by
  have hstar : hSum c d (-α) = star (hSum c d α) := by
    simp only [hSum_def, star_sum, CircleMethod.star_stdExp, neg_mul]
  rw [hstar, norm_star]

private lemma norm_sum_Icc_zero_stdExp_le_expSumCap (N : ℕ) (β : ℝ) :
    ‖∑ k ∈ Finset.Icc 0 N, CircleMethod.stdExp ((k : ℝ) * β)‖ ≤
      Real.expSumCap ((N : ℝ) + 1) β := by
  have hbij : ∑ k ∈ Finset.Icc 0 N, CircleMethod.stdExp ((k : ℝ) * β) =
      ∑ z ∈ Finset.Ioc (-1 : ℤ) (N : ℤ), CircleMethod.stdExp ((z : ℝ) * β) := by
    refine Finset.sum_nbij (Nat.cast : ℕ → ℤ) ?_ ?_ ?_ ?_
    · intro k hk; rw [Finset.mem_Icc] at hk; rw [Finset.mem_Ioc]; omega
    · exact fun _ _ _ _ h ↦ Int.ofNat.inj h
    · intro z hz
      rw [Set.mem_image]
      rw [Finset.mem_coe, Finset.mem_Ioc] at hz
      exact ⟨z.toNat, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩),
        Int.toNat_of_nonneg (by omega)⟩
    · intro k _; simp
  rw [hbij]
  simpa [sub_neg_eq_add] using
    CircleMethod.norm_sum_Ioc_stdExp_le_expSumCap (A := -1) (B := N) (by omega) β

/-- Trivial triangle-inequality bound $\|h(\alpha)\| \le (d + 1)(c + 1)$. -/
theorem norm_hSum_le_mul (c d : ℕ) (α : ℝ) :
    ‖hSum c d α‖ ≤ ((d : ℝ) + 1) * ((c : ℝ) + 1) := by
  rw [hSum_eq_mul, norm_mul]
  exact mul_le_mul
    ((norm_sum_Icc_zero_stdExp_le_expSumCap d (c * α)).trans (Real.expSumCap_le_left _ _))
    ((norm_sum_Icc_zero_stdExp_le_expSumCap c (d * α)).trans (Real.expSumCap_le_left _ _))
    (norm_nonneg _) (by positivity)

/-- Pointwise bound $\|h(\alpha)\| \le \kappa(d + 1, c\alpha)\,\kappa(c + 1, d\alpha)$ in terms of
the guarded reciprocal geometric-sum cap `Real.expSumCap`. -/
theorem norm_hSum_le_expSumCap_mul (c d : ℕ) (α : ℝ) :
    ‖hSum c d α‖ ≤
      Real.expSumCap ((d : ℝ) + 1) (c * α) * Real.expSumCap ((c : ℝ) + 1) (d * α) := by
  rw [hSum_eq_mul, norm_mul]
  exact mul_le_mul (norm_sum_Icc_zero_stdExp_le_expSumCap d (c * α))
    (norm_sum_Icc_zero_stdExp_le_expSumCap c (d * α)) (norm_nonneg _)
    (Real.expSumCap_nonneg (by positivity) _)

/-! ### Unweighted geometric exponential sum `tSum` -/

/-- Unweighted geometric exponential sum $\sum_{0 < n \le g} e(\alpha n)$. -/
noncomputable def tSum (g : ℕ) (α : ℝ) : ℂ :=
  ∑ n ∈ Finset.Ioc 0 g, CircleMethod.stdExp (α * (n : ℝ))

/-- Definitional equality for `tSum`. -/
theorem tSum_def (g : ℕ) (α : ℝ) :
    tSum g α = ∑ n ∈ Finset.Ioc 0 g, CircleMethod.stdExp (α * (n : ℝ)) := by rfl

/-- The geometric exponential sum `tSum g` is $1$-periodic. -/
theorem tSum_periodic (g : ℕ) : Function.Periodic (tSum g) 1 := by
  intro α
  simp only [tSum_def]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [show (α + 1) * (n : ℝ) = α * (n : ℝ) + ((n : ℤ) : ℝ) by push_cast; ring,
    CircleMethod.stdExp_add_intCast]

/-- Continuity of `tSum g` on $\mathbb{R}$. -/
@[fun_prop]
theorem continuous_tSum (g : ℕ) : Continuous (tSum g) := by
  rw [show tSum g = fun α : ℝ ↦ ∑ n ∈ Finset.Ioc 0 g, CircleMethod.stdExp (α * (n : ℝ)) from
    funext (tSum_def g)]
  fun_prop

/-- Reciprocal nearest-integer bound $\bigl|\sum_{0 < n \le g} e(\alpha n)\bigr| \le
\|\alpha\|^{-1}$ whenever $\|\alpha\| > 0$. -/
theorem norm_tSum_le_inv_distInt {g : ℕ} {α : ℝ} (hpos : 0 < Real.distInt α) :
    ‖tSum g α‖ ≤ (Real.distInt α)⁻¹ := by
  have hbij : tSum g α =
      ∑ z ∈ Finset.Ioc (0 : ℤ) (g : ℤ), CircleMethod.stdExp ((z : ℝ) * α) := by
    rw [tSum_def]
    refine Finset.sum_nbij (Nat.cast : ℕ → ℤ) ?_ ?_ ?_ ?_
    · intro k hk; rw [Finset.mem_Ioc] at hk ⊢; omega
    · exact fun _ _ _ _ h ↦ Int.ofNat.inj h
    · intro z hz
      rw [Set.mem_image]
      rw [Finset.mem_coe, Finset.mem_Ioc] at hz
      exact ⟨z.toNat, Finset.mem_coe.mpr (Finset.mem_Ioc.mpr ⟨by omega, by omega⟩),
        Int.toNat_of_nonneg (by omega)⟩
    · intro k _; simp [mul_comm α]
  rw [hbij]
  exact (CircleMethod.norm_sum_Ioc_stdExp_le_expSumCap (Nat.cast_nonneg g) α).trans
    (Real.expSumCap_le_inv_distInt hpos)

/-! ### Auxiliary lemmas for `Real.distInt` and `Real.expSumCap` -/

private lemma continuous_expSumCap (Y : ℝ) : Continuous (Real.expSumCap Y) := by
  rcases le_or_gt Y 0 with hY | hY
  · have hconst : Real.expSumCap Y = fun _ ↦ Y := by
      ext β
      by_cases h0 : Real.distInt β = 0
      · exact Real.expSumCap_of_distInt_eq_zero h0
      · have hpos : 0 < Real.distInt β := lt_of_le_of_ne (Real.distInt_nonneg β) (Ne.symm h0)
        rw [Real.expSumCap_of_distInt_pos hpos]
        exact min_eq_left (hY.trans (inv_nonneg.mpr hpos.le))
    rw [hconst]
    exact continuous_const
  · refine continuous_iff_continuousAt.mpr fun β₀ ↦ ?_
    by_cases h0 : Real.distInt β₀ = 0
    · have hopen : IsOpen {β : ℝ | Real.distInt β < Y⁻¹} :=
        isOpen_lt Real.continuous_distInt continuous_const
      have hmem : β₀ ∈ {β : ℝ | Real.distInt β < Y⁻¹} := by
        simp only [Set.mem_ofPred_eq, h0, inv_pos.mpr hY]
      refine (continuousAt_const : ContinuousAt (fun _ : ℝ ↦ Y) β₀).congr_of_eventuallyEq
        (Filter.eventually_of_mem (hopen.mem_nhds hmem) fun β hβ ↦ ?_)
      by_cases hβ0 : Real.distInt β = 0
      · exact Real.expSumCap_of_distInt_eq_zero hβ0
      · have hpos : 0 < Real.distInt β := lt_of_le_of_ne (Real.distInt_nonneg β) (Ne.symm hβ0)
        rw [Real.expSumCap_of_distInt_pos hpos]
        exact min_eq_left ((le_inv_comm₀ hY hpos).mpr hβ.le)
    · have hpos₀ : 0 < Real.distInt β₀ := lt_of_le_of_ne (Real.distInt_nonneg β₀) (Ne.symm h0)
      have hopen : IsOpen {β : ℝ | 0 < Real.distInt β} :=
        isOpen_lt continuous_const Real.continuous_distInt
      have hcont_min : ContinuousAt (fun β : ℝ ↦ min Y (Real.distInt β)⁻¹) β₀ :=
        continuousAt_const.min (Real.continuous_distInt.continuousAt.inv₀ h0)
      exact hcont_min.congr_of_eventuallyEq
        (Filter.eventually_of_mem (hopen.mem_nhds hpos₀) fun β hβ ↦
          Real.expSumCap_of_distInt_pos hβ)

private lemma distInt_eq_min_of_mem_Icc {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.distInt x = min x (1 - x) := by
  refine le_antisymm (le_min ?_ ?_) ?_
  · simpa [abs_of_nonneg hx0] using Real.distInt_le_abs_sub_int x 0
  · have h1 := Real.distInt_le_abs_sub_int x 1
    rw [Int.cast_one, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hx1)] at h1
    exact h1
  · obtain ⟨m, hm⟩ := Real.exists_int_distInt_eq x
    have hhalf := hm ▸ Real.distInt_le_half x
    rw [abs_le] at hhalf
    have hm0 : (0 : ℤ) ≤ m := by
      by_contra! hc
      linarith [show (m : ℝ) ≤ -1 by exact_mod_cast Int.le_sub_one_of_lt hc]
    have hm1 : m ≤ 1 := by
      by_contra! hc
      linarith [show (2 : ℝ) ≤ m by exact_mod_cast hc]
    obtain rfl | rfl : m = 0 ∨ m = 1 := by omega
    · rw [hm, Int.cast_zero, sub_zero, abs_of_nonneg hx0]
      exact min_le_left _ _
    · rw [hm, Int.cast_one, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hx1)]
      exact min_le_right _ _

private lemma distInt_eq_abs_of_abs_le_half {x : ℝ} (hx : |x| ≤ 1 / 2) :
    Real.distInt x = |x| := by
  have habs : Real.distInt |x| = |x| := by
    rw [distInt_eq_min_of_mem_Icc (abs_nonneg x) (by linarith)]
    exact min_eq_left (by linarith)
  rcases le_or_gt 0 x with h0 | h0
  · rw [abs_of_nonneg h0] at habs ⊢
    exact habs
  · rw [abs_of_neg h0, Real.distInt_neg] at habs
    rw [abs_of_neg h0]
    exact habs

/-! ### Mean-value $L^1$ bound for `hSum` -/

private lemma sum_Icc_inv_le_one_add_log {n : ℕ} (m : ℕ) (hmn : m ≤ n) :
    ∑ k ∈ Finset.Icc 1 m, (k : ℝ)⁻¹ ≤ 1 + Real.log n := by
  calc ∑ k ∈ Finset.Icc 1 m, (k : ℝ)⁻¹
      ≤ ∑ k ∈ Finset.Icc 1 n, (k : ℝ)⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hmn)
          fun _ _ _ ↦ by positivity
    _ = (harmonic n : ℝ) := by
        simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
    _ ≤ 1 + Real.log n := harmonic_le_one_add_log n

private lemma sum_range_expSumCap_div_add_le {c : ℕ} (hc : 3 ≤ c) (β : ℝ) :
    ∑ k ∈ Finset.range c, Real.expSumCap ((c : ℝ) + 1) ((k : ℝ) / c + β) ≤
      6 * (c : ℝ) * (1 + Real.log c) := by
  have hc_pos : (0 : ℝ) < c := by positivity
  let u : ℕ → ℝ := fun k ↦ ((k : ℝ) / c + β) - (⌊(k : ℝ) / c + β⌋ : ℝ)
  have hu_nonneg : ∀ k : ℕ, 0 ≤ u k := fun k ↦ sub_nonneg.mpr (Int.floor_le _)
  have hu_lt_one : ∀ k : ℕ, u k < 1 := fun k ↦ by
    dsimp only [u]
    linarith [Int.floor_le_iff.mp (le_refl ⌊(k : ℝ) / c + β⌋)]
  let b : ℕ → ℕ := fun k ↦ ⌊u k * (c : ℝ)⌋₊
  let B : ℕ → ℝ := fun m ↦
    if m = 0 ∨ m = c - 1 then (c : ℝ) + 1
    else (c : ℝ) * ((m : ℝ)⁻¹ + ((c - 1 - m : ℕ) : ℝ)⁻¹)
  have hB_nonneg : ∀ m : ℕ, 0 ≤ B m := fun m ↦ by
    dsimp [B]
    split_ifs <;> positivity
  have hb_mem : ∀ k ∈ Finset.range c, b k ∈ Finset.range c := by
    intro k _
    rw [Finset.mem_range]
    exact (Nat.floor_lt (mul_nonneg (hu_nonneg k) hc_pos.le)).mpr (by nlinarith [hu_lt_one k])
  have hb_inj : Set.InjOn b (Finset.range c) := by
    intro k₁ hk₁ k₂ hk₂ hbeq
    rw [Finset.mem_coe, Finset.mem_range] at hk₁ hk₂
    by_contra hne
    have hu1_lo : (b k₁ : ℝ) ≤ u k₁ * c := Nat.floor_le (mul_nonneg (hu_nonneg k₁) hc_pos.le)
    have hu1_hi : u k₁ * c < (b k₁ : ℝ) + 1 := Nat.lt_floor_add_one _
    have hu2_lo : (b k₁ : ℝ) ≤ u k₂ * c :=
      hbeq ▸ Nat.floor_le (mul_nonneg (hu_nonneg k₂) hc_pos.le)
    have hu2_hi : u k₂ * c < (b k₁ : ℝ) + 1 := hbeq ▸ Nat.lt_floor_add_one _
    have hdiff_lt : |u k₁ - u k₂| < 1 / (c : ℝ) := by
      rw [abs_lt, show -(1 / (c : ℝ)) = (-1 : ℝ) / c by ring,
        div_lt_iff₀ hc_pos, lt_div_iff₀ hc_pos]
      exact ⟨by linarith, by linarith⟩
    have hd0 : Real.distInt (u k₁ - u k₂) ≤ |u k₁ - u k₂| := by
      simpa using Real.distInt_le_abs_sub_int (u k₁ - u k₂) 0
    have hdist_lt : Real.distInt (u k₁ - u k₂) < 1 / (c : ℝ) := hd0.trans_lt hdiff_lt
    have hdist_eq : Real.distInt (u k₁ - u k₂) = Real.distInt (((k₁ : ℝ) - k₂) / c) := by
      have hexpr : u k₁ - u k₂ = ((k₁ : ℝ) - k₂) / c -
          ((⌊(k₁ : ℝ) / c + β⌋ - ⌊(k₂ : ℝ) / c + β⌋ : ℤ) : ℝ) := by
        dsimp only [u]
        rw [Int.cast_sub]
        ring
      rw [hexpr, Real.distInt_sub_intCast]
    obtain ⟨n, hn⟩ := Real.exists_int_distInt_eq (((k₁ : ℝ) - k₂) / c)
    set N : ℤ := (k₁ : ℤ) - k₂ - n * c
    have hN_ne : N ≠ 0 := by
      intro hN0
      have hdiv : (k₁ : ℤ) - k₂ = n * c := by dsimp [N] at hN0; omega
      have hn0 : n = 0 := by
        by_contra hn_ne
        have hn1 : (1 : ℤ) ≤ |n| := Int.one_le_abs hn_ne
        have habs : |(k₁ : ℤ) - k₂| < c := by
          rw [abs_lt]; omega
        have hge : (c : ℤ) ≤ |(k₁ : ℤ) - k₂| := by
          rw [hdiv, abs_mul, abs_of_nonneg (Int.natCast_nonneg c)]
          nlinarith
        omega
      rw [hn0, zero_mul] at hdiv
      exact hne (Int.ofNat.inj (sub_eq_zero.mp hdiv))
    have hge : 1 / (c : ℝ) ≤ Real.distInt (((k₁ : ℝ) - k₂) / c) := by
      rw [hn, show ((k₁ : ℝ) - k₂) / c - n = (N : ℝ) / c by
        dsimp [N]; field_simp [hc_pos.ne']; push_cast; ring, abs_div, abs_of_pos hc_pos]
      exact div_le_div_of_nonneg_right (by exact_mod_cast Int.one_le_abs hN_ne) hc_pos.le
    linarith
  have hterm_le : ∀ k ∈ Finset.range c,
      Real.expSumCap ((c : ℝ) + 1) ((k : ℝ) / c + β) ≤ B (b k) := by
    intro k hk
    have hu_cap : Real.expSumCap ((c : ℝ) + 1) ((k : ℝ) / c + β) =
        Real.expSumCap ((c : ℝ) + 1) (u k) := by
      dsimp only [u]
      rw [Real.expSumCap_sub_intCast_right]
    rw [hu_cap]
    set m := b k
    have hm_lt : m < c := Finset.mem_range.mp (hb_mem k hk)
    dsimp [B]
    split_ifs with hbd
    · exact Real.expSumCap_le_left _ _
    · push Not at hbd
      have hm1 : 1 ≤ m := by omega
      have hmc : 1 ≤ c - 1 - m := by omega
      have hu_lo : (m : ℝ) / c ≤ u k := by
        rw [div_le_iff₀ hc_pos]
        exact Nat.floor_le (mul_nonneg (hu_nonneg k) hc_pos.le)
      have hu_hi : ((c - 1 - m : ℕ) : ℝ) / c < 1 - u k := by
        have hlt : u k * c < (m : ℝ) + 1 := Nat.lt_floor_add_one _
        have hnat : (c - 1 - m : ℕ) + (m + 1) = c := by omega
        have hcast : ((c - 1 - m : ℕ) : ℝ) + ((m : ℝ) + 1) = c := by exact_mod_cast hnat
        rw [div_lt_iff₀ hc_pos]
        linarith
      have hu_pos : 0 < u k := lt_of_lt_of_le (div_pos (Nat.cast_pos.mpr hm1) hc_pos) hu_lo
      have h1u_pos : 0 < 1 - u k := (div_pos (Nat.cast_pos.mpr hmc) hc_pos).trans hu_hi
      have hdist_eq : Real.distInt (u k) = min (u k) (1 - u k) :=
        distInt_eq_min_of_mem_Icc hu_pos.le (by linarith)
      have hdist_pos : 0 < Real.distInt (u k) := hdist_eq ▸ lt_min hu_pos h1u_pos
      calc Real.expSumCap ((c : ℝ) + 1) (u k)
          ≤ (Real.distInt (u k))⁻¹ := Real.expSumCap_le_inv_distInt hdist_pos
        _ = (min (u k) (1 - u k))⁻¹ := by rw [hdist_eq]
        _ ≤ (u k)⁻¹ + (1 - u k)⁻¹ := by
            rcases min_cases (u k) (1 - u k) with ⟨heq, _⟩ | ⟨heq, _⟩
            · rw [heq]; linarith [inv_pos.mpr h1u_pos]
            · rw [heq]; linarith [inv_pos.mpr hu_pos]
        _ ≤ ((m : ℝ) / c)⁻¹ + (((c - 1 - m : ℕ) : ℝ) / c)⁻¹ :=
            add_le_add (inv_anti₀ (div_pos (Nat.cast_pos.mpr hm1) hc_pos) hu_lo)
              (inv_anti₀ (div_pos (Nat.cast_pos.mpr hmc) hc_pos) hu_hi.le)
        _ = (c : ℝ) * ((m : ℝ)⁻¹ + ((c - 1 - m : ℕ) : ℝ)⁻¹) := by field_simp
  have hsum_img : ∑ k ∈ Finset.range c, Real.expSumCap ((c : ℝ) + 1) ((k : ℝ) / c + β) ≤
      ∑ m ∈ Finset.range c, B m := by
    calc ∑ k ∈ Finset.range c, Real.expSumCap ((c : ℝ) + 1) ((k : ℝ) / c + β)
        ≤ ∑ k ∈ Finset.range c, B (b k) := Finset.sum_le_sum hterm_le
      _ = ∑ m ∈ (Finset.range c).image b, B m := (Finset.sum_image hb_inj).symm
      _ ≤ ∑ m ∈ Finset.range c, B m :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.image_subset_iff.mpr hb_mem) fun m _ _ ↦ hB_nonneg m
  have hpart : Finset.range c = insert 0 (insert (c - 1) (Finset.Icc 1 (c - 2))) := by
    ext m
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  have h0_not : (0 : ℕ) ∉ insert (c - 1) (Finset.Icc 1 (c - 2)) := by
    simp only [Finset.mem_insert, Finset.mem_Icc]; omega
  have hc1_not : c - 1 ∉ Finset.Icc 1 (c - 2) := by
    simp only [Finset.mem_Icc]; omega
  have hB0 : B 0 = (c : ℝ) + 1 := by simp [B]
  have hBc1 : B (c - 1) = (c : ℝ) + 1 := by simp [B]
  have hmid : ∑ m ∈ Finset.Icc 1 (c - 2), B m =
      (c : ℝ) * (∑ m ∈ Finset.Icc 1 (c - 2), (m : ℝ)⁻¹ +
        ∑ m ∈ Finset.Icc 1 (c - 2), ((c - 1 - m : ℕ) : ℝ)⁻¹) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [Finset.mem_Icc] at hm
    have hne0 : m ≠ 0 := by omega
    have hnec : m ≠ c - 1 := by omega
    simp [B, hne0, hnec]
  have hrev : ∑ m ∈ Finset.Icc 1 (c - 2), ((c - 1 - m : ℕ) : ℝ)⁻¹ =
      ∑ j ∈ Finset.Icc 1 (c - 2), (j : ℝ)⁻¹ := by
    refine Finset.sum_nbij (fun m ↦ c - 1 - m) ?_ ?_ ?_ ?_
    · intro m hm; rw [Finset.mem_Icc] at hm ⊢; omega
    · intro m₁ hm₁ m₂ hm₂ heq
      rw [Finset.mem_coe, Finset.mem_Icc] at hm₁ hm₂
      dsimp only at heq
      omega
    · intro j hj
      rw [Set.mem_image]
      rw [Finset.mem_coe, Finset.mem_Icc] at hj
      exact ⟨c - 1 - j, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), by omega⟩
    · intro _ _; rfl
  have hharm := sum_Icc_inv_le_one_add_log (c - 2) (Nat.sub_le c 2)
  have hlog_nonneg : 0 ≤ Real.log c := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ c))
  have hc_ge3 : (3 : ℝ) ≤ c := by exact_mod_cast hc
  have hsum_B : ∑ m ∈ Finset.range c, B m =
      ((c : ℝ) + 1) + (((c : ℝ) + 1) +
        (c : ℝ) * (∑ j ∈ Finset.Icc 1 (c - 2), (j : ℝ)⁻¹ +
          ∑ j ∈ Finset.Icc 1 (c - 2), (j : ℝ)⁻¹)) := by
    rw [hpart, Finset.sum_insert h0_not, Finset.sum_insert hc1_not, hB0, hBc1, hmid, hrev]
  rw [hsum_B] at hsum_img
  nlinarith

private lemma sum_range_expSumCap_coprime_le {c d : ℕ} (hc : 3 ≤ c) (hcop : Nat.Coprime c d)
    (θ : ℝ) :
    ∑ r ∈ Finset.range c, Real.expSumCap ((c : ℝ) + 1) ((d : ℝ) * (θ + (r : ℝ) / c)) ≤
      6 * (c : ℝ) * (1 + Real.log c) := by
  have hc_pos : 0 < c := by omega
  have hcR_ne : (c : ℝ) ≠ 0 := by positivity
  let φ : ℕ → ℕ := fun r ↦ (d * r) % c
  have hφ_mem : ∀ r ∈ Finset.range c, φ r ∈ Finset.range c := fun r _ ↦
    Finset.mem_range.mpr (Nat.mod_lt _ hc_pos)
  have hφ_inj : Set.InjOn φ (Finset.range c) := by
    intro r₁ hr₁ r₂ hr₂ heq
    rw [Finset.mem_coe, Finset.mem_range] at hr₁ hr₂
    have hmod : r₁ ≡ r₂ [MOD c] := Nat.ModEq.cancel_left_of_coprime hcop heq
    rwa [Nat.ModEq, Nat.mod_eq_of_lt hr₁, Nat.mod_eq_of_lt hr₂] at hmod
  have hshift : ∀ r : ℕ,
      Real.expSumCap ((c : ℝ) + 1) ((d : ℝ) * (θ + (r : ℝ) / c)) =
        Real.expSumCap ((c : ℝ) + 1) ((φ r : ℝ) / c + (d : ℝ) * θ) := by
    intro r
    have hdiv := Nat.div_add_mod (d * r) c
    have hcast : ((d : ℝ) * r) = (c : ℝ) * (((d * r) / c : ℕ) : ℝ) + (φ r : ℝ) := by
      dsimp [φ]
      exact_mod_cast hdiv.symm
    have hrew : (d : ℝ) * (θ + (r : ℝ) / c) =
        ((φ r : ℝ) / c + (d : ℝ) * θ) + ((((d * r) / c : ℕ) : ℤ) : ℝ) := by
      have hr : (d : ℝ) * (θ + (r : ℝ) / c) = (d : ℝ) * θ + ((d : ℝ) * r) / c := by ring
      rw [hr, hcast, Int.cast_natCast]
      field_simp
      ring
    rw [hrew, Real.expSumCap_add_intCast_right]
  calc ∑ r ∈ Finset.range c, Real.expSumCap ((c : ℝ) + 1) ((d : ℝ) * (θ + (r : ℝ) / c))
      = ∑ r ∈ Finset.range c, Real.expSumCap ((c : ℝ) + 1) ((φ r : ℝ) / c + (d : ℝ) * θ) :=
        Finset.sum_congr rfl fun r _ ↦ hshift r
    _ = ∑ k ∈ (Finset.range c).image φ,
          Real.expSumCap ((c : ℝ) + 1) ((k : ℝ) / c + (d : ℝ) * θ) :=
        (Finset.sum_image
          (f := fun k : ℕ ↦ Real.expSumCap ((c : ℝ) + 1) ((k : ℝ) / c + (d : ℝ) * θ))
          hφ_inj).symm
    _ ≤ ∑ k ∈ Finset.range c, Real.expSumCap ((c : ℝ) + 1) ((k : ℝ) / c + (d : ℝ) * θ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hφ_mem)
          fun _ _ _ ↦ Real.expSumCap_nonneg (by positivity) _
    _ ≤ 6 * (c : ℝ) * (1 + Real.log c) := sum_range_expSumCap_div_add_le hc ((d : ℝ) * θ)

private lemma integral_expSumCap_mul_le {c d : ℕ} (hc : 3 ≤ c) (hcd : c < d) :
    ∫ θ in (-1 / (2 * (c : ℝ)))..(1 / (2 * (c : ℝ))),
        Real.expSumCap ((d : ℝ) + 1) ((c : ℝ) * θ) ≤
      2 * (1 + Real.log ((d : ℝ) + 1)) / c := by
  have hc_pos : (0 : ℝ) < c := by positivity
  set Y : ℝ := (d : ℝ) + 1
  have hY_gt2 : 2 < Y := by
    dsimp [Y]
    have hd4 : (4 : ℝ) ≤ d := by exact_mod_cast (show 4 ≤ d by omega)
    linarith
  have hY_pos : 0 < Y := by linarith
  set R : ℝ := 1 / (2 * (c : ℝ))
  set a₀ : ℝ := 1 / ((c : ℝ) * Y)
  have ha₀_pos : 0 < a₀ := by positivity
  have hR_pos : 0 < R := by positivity
  have ha₀_lt_R : a₀ < R :=
    (one_div_lt_one_div (mul_pos hc_pos hY_pos) (mul_pos two_pos hc_pos)).mpr (by nlinarith)
  let G : ℝ → ℝ := fun θ ↦ Real.expSumCap Y ((c : ℝ) * θ)
  have hG_cont : Continuous G := (continuous_expSumCap Y).comp (continuous_const.mul continuous_id)
  have hsymm : ∫ θ in (-R)..R, G θ = 2 * ∫ θ in 0..R, G θ := by
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hG_cont.intervalIntegrable (μ := MeasureTheory.volume) (-R) 0)
      (hG_cont.intervalIntegrable (μ := MeasureTheory.volume) 0 R)
    have hneg : ∫ θ in (-R)..0, G θ = ∫ θ in 0..R, G θ := by
      have hcomp := intervalIntegral.integral_comp_neg G (a := 0) (b := R)
      rw [neg_zero] at hcomp
      rw [← hcomp]
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      dsimp [G]
      rw [mul_neg, Real.expSumCap_neg_right]
    linarith
  have hsplit_pos := intervalIntegral.integral_add_adjacent_intervals
    (hG_cont.intervalIntegrable (μ := MeasureTheory.volume) 0 a₀)
    (hG_cont.intervalIntegrable (μ := MeasureTheory.volume) a₀ R)
  have hint1 : ∫ θ in 0..a₀, G θ ≤ 1 / (c : ℝ) := by
    calc ∫ θ in 0..a₀, G θ
        ≤ ∫ _ in 0..a₀, Y :=
          intervalIntegral.integral_mono_on ha₀_pos.le (hG_cont.intervalIntegrable 0 a₀)
            (continuous_const.intervalIntegrable 0 a₀) fun θ _ ↦ Real.expSumCap_le_left Y _
      _ = a₀ * Y := by simp
      _ = 1 / (c : ℝ) := by dsimp [a₀]; field_simp
  have hint2 : ∫ θ in a₀..R, G θ ≤ Real.log Y / c := by
    have hdom_cont : ContinuousOn (fun θ : ℝ ↦ (c : ℝ)⁻¹ * θ⁻¹) (Set.uIcc a₀ R) := by
      rw [Set.uIcc_of_le ha₀_lt_R.le]
      exact continuousOn_const.mul (continuousOn_inv₀.mono fun θ hθ h0 ↦ by
        rw [Set.mem_singleton_iff] at h0
        linarith [hθ.1])
    calc ∫ θ in a₀..R, G θ
        ≤ ∫ θ in a₀..R, (c : ℝ)⁻¹ * θ⁻¹ := by
          refine intervalIntegral.integral_mono_on ha₀_lt_R.le (hG_cont.intervalIntegrable a₀ R)
            hdom_cont.intervalIntegrable fun θ hθ ↦ ?_
          rw [Set.mem_Icc] at hθ
          have hcθ_pos : 0 < (c : ℝ) * θ := mul_pos hc_pos (ha₀_pos.trans_le hθ.1)
          have hcθ_half : (c : ℝ) * θ ≤ 1 / 2 := by
            calc (c : ℝ) * θ ≤ (c : ℝ) * R := mul_le_mul_of_nonneg_left hθ.2 hc_pos.le
              _ = 1 / 2 := by dsimp [R]; field_simp
          have hdist_eq : Real.distInt ((c : ℝ) * θ) = (c : ℝ) * θ := by
            rw [distInt_eq_abs_of_abs_le_half (by rw [abs_of_pos hcθ_pos]; exact hcθ_half),
              abs_of_pos hcθ_pos]
          have hdist_pos : 0 < Real.distInt ((c : ℝ) * θ) := hdist_eq.symm ▸ hcθ_pos
          calc G θ ≤ (Real.distInt ((c : ℝ) * θ))⁻¹ := Real.expSumCap_le_inv_distInt hdist_pos
            _ = (c : ℝ)⁻¹ * θ⁻¹ := by rw [hdist_eq, mul_inv]
      _ = (c : ℝ)⁻¹ * Real.log (R / a₀) := by
          rw [intervalIntegral.integral_const_mul, integral_inv_of_pos ha₀_pos hR_pos]
      _ = (c : ℝ)⁻¹ * Real.log (Y / 2) := by
          congr 2
          dsimp [R, a₀]
          field_simp
      _ ≤ Real.log Y / c := by
          rw [show Real.log Y / (c : ℝ) = (c : ℝ)⁻¹ * Real.log Y from div_eq_inv_mul _ _]
          exact mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) (by linarith))
            (inv_nonneg.mpr hc_pos.le)
  change ∫ θ in (-1 / (2 * (c : ℝ)))..R, G θ ≤ 2 * (1 + Real.log Y) / c
  rw [show (-1 / (2 * (c : ℝ))) = -R by dsimp [R]; ring, hsymm, ← hsplit_pos]
  calc 2 * ((∫ θ in 0..a₀, G θ) + ∫ θ in a₀..R, G θ)
      ≤ 2 * (1 / (c : ℝ) + Real.log Y / c) := by linarith
    _ = 2 * (1 + Real.log Y) / c := by ring

/-- Unit-period $L^1$ bound $\int_0^1 |h(-\alpha)|\,\mathrm{d}\alpha \le 96 (\log g)^2$ for
coprime integers $3 \le c < d$, where $g = c d - c - d$. -/
theorem integral_norm_hSum_neg_le {c d : ℕ} (hc : 3 ≤ c) (hcd : c < d)
    (hcop : Nat.Coprime c d) :
    ∫ α in (0 : ℝ)..1, ‖hSum c d (-α)‖ ≤ 96 * (Real.log ((c * d - c - d : ℕ) : ℝ)) ^ 2 := by
  have hc_pos : (0 : ℝ) < c := by positivity
  let F : ℝ → ℝ := fun α ↦ ‖hSum c d α‖
  have hF_cont : Continuous F := (continuous_hSum c d).norm
  have hF_per : Function.Periodic F 1 := fun α ↦ by dsimp [F]; rw [hSum_periodic c d α]
  have hneg_eq : ∫ α in (0 : ℝ)..1, ‖hSum c d (-α)‖ = ∫ α in (0 : ℝ)..1, F α :=
    intervalIntegral.integral_congr fun α _ ↦ norm_hSum_neg c d α
  set R : ℝ := 1 / (2 * (c : ℝ))
  have hR_pos : 0 < R := by positivity
  have hper_shift : ∫ α in (0 : ℝ)..1, F α = ∫ α in (-R)..(-R + 1), F α := by
    simpa using hF_per.intervalIntegral_add_eq 0 (-R)
  let a : ℕ → ℝ := fun r ↦ (r : ℝ) / c - R
  have ha0 : a 0 = -R := by simp [a]
  have hac : a c = -R + 1 := by dsimp [a]; field_simp [hc_pos.ne']; ring
  have hadj : ∫ α in (-R)..(-R + 1), F α = ∑ r ∈ Finset.range c, ∫ α in a r..a (r + 1), F α := by
    rw [← hac, ← ha0]
    exact (intervalIntegral.sum_integral_adjacent_intervals fun r _ ↦
      hF_cont.intervalIntegrable _ _).symm
  have hsub_shift : ∀ r : ℕ,
      ∫ α in a r..a (r + 1), F α = ∫ θ in (-R)..R, F (θ + (r : ℝ) / c) := by
    intro r
    have hlo : a r = -R + (r : ℝ) / c := by dsimp [a]; ring
    have hhi : a (r + 1) = R + (r : ℝ) / c := by
      dsimp [a, R]
      field_simp [hc_pos.ne']
      push_cast
      ring
    rw [hlo, hhi, ← intervalIntegral.integral_comp_add_right F ((r : ℝ) / c)]
  have hswap : ∑ r ∈ Finset.range c, ∫ θ in (-R)..R, F (θ + (r : ℝ) / c) =
      ∫ θ in (-R)..R, ∑ r ∈ Finset.range c, F (θ + (r : ℝ) / c) := by
    refine (intervalIntegral.integral_finsetSum fun r _ ↦ ?_).symm
    exact (hF_cont.comp (continuous_id.add continuous_const)).intervalIntegrable (-R) R
  have hptwise : ∀ θ : ℝ,
      ∑ r ∈ Finset.range c, F (θ + (r : ℝ) / c) ≤
        Real.expSumCap ((d : ℝ) + 1) ((c : ℝ) * θ) * (6 * (c : ℝ) * (1 + Real.log c)) := by
    intro θ
    calc ∑ r ∈ Finset.range c, F (θ + (r : ℝ) / c)
        ≤ ∑ r ∈ Finset.range c,
            Real.expSumCap ((d : ℝ) + 1) ((c : ℝ) * θ) *
              Real.expSumCap ((c : ℝ) + 1) ((d : ℝ) * (θ + (r : ℝ) / c)) := by
          refine Finset.sum_le_sum fun r _ ↦ ?_
          have hmul := norm_hSum_le_expSumCap_mul c d (θ + (r : ℝ) / c)
          have hc_shift : Real.expSumCap ((d : ℝ) + 1) ((c : ℝ) * (θ + (r : ℝ) / c)) =
              Real.expSumCap ((d : ℝ) + 1) ((c : ℝ) * θ) := by
            rw [show (c : ℝ) * (θ + (r : ℝ) / c) = (c : ℝ) * θ + ((r : ℤ) : ℝ) by
              field_simp [hc_pos.ne']; push_cast; ring, Real.expSumCap_add_intCast_right]
          rwa [hc_shift] at hmul
      _ = Real.expSumCap ((d : ℝ) + 1) ((c : ℝ) * θ) *
            ∑ r ∈ Finset.range c,
              Real.expSumCap ((c : ℝ) + 1) ((d : ℝ) * (θ + (r : ℝ) / c)) := by
          rw [← Finset.mul_sum]
      _ ≤ Real.expSumCap ((d : ℝ) + 1) ((c : ℝ) * θ) * (6 * (c : ℝ) * (1 + Real.log c)) :=
          mul_le_mul_of_nonneg_left (sum_range_expSumCap_coprime_le hc hcop θ)
            (Real.expSumCap_nonneg (by positivity) _)
  let G : ℝ → ℝ := fun θ ↦ Real.expSumCap ((d : ℝ) + 1) ((c : ℝ) * θ)
  have hG_cont : Continuous G :=
    (continuous_expSumCap ((d : ℝ) + 1)).comp (continuous_const.mul continuous_id)
  have hint_le : ∫ α in (0 : ℝ)..1, ‖hSum c d (-α)‖ ≤
      12 * (1 + Real.log ((d : ℝ) + 1)) * (1 + Real.log c) := by
    rw [hneg_eq, hper_shift, hadj, Finset.sum_congr rfl fun r _ ↦ hsub_shift r, hswap]
    have hsum_cont : Continuous (fun θ : ℝ ↦ ∑ r ∈ Finset.range c, F (θ + (r : ℝ) / c)) := by
      fun_prop
    calc ∫ θ in (-R)..R, ∑ r ∈ Finset.range c, F (θ + (r : ℝ) / c)
        ≤ ∫ θ in (-R)..R, G θ * (6 * (c : ℝ) * (1 + Real.log c)) :=
          intervalIntegral.integral_mono_on (by linarith) (hsum_cont.intervalIntegrable (-R) R)
            ((hG_cont.mul continuous_const).intervalIntegrable (-R) R) fun θ _ ↦ hptwise θ
      _ = (∫ θ in (-R)..R, G θ) * (6 * (c : ℝ) * (1 + Real.log c)) := by
          rw [intervalIntegral.integral_mul_const]
      _ ≤ (2 * (1 + Real.log ((d : ℝ) + 1)) / c) * (6 * (c : ℝ) * (1 + Real.log c)) := by
          have hlog_nonneg : 0 ≤ Real.log c :=
            Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ c))
          have hint := integral_expSumCap_mul_le hc hcd
          change ∫ θ in (-1 / (2 * (c : ℝ)))..R, G θ ≤ 2 * (1 + Real.log ((d : ℝ) + 1)) / c at hint
          rw [show (-1 / (2 * (c : ℝ))) = -R by dsimp [R]; ring] at hint
          exact mul_le_mul_of_nonneg_right hint (by positivity)
      _ = 12 * (1 + Real.log ((d : ℝ) + 1)) * (1 + Real.log c) := by
          field_simp [hc_pos.ne']
          ring
  set g : ℕ := c * d - c - d
  have h3d : 3 * d ≤ c * d := Nat.mul_le_mul_right d hc
  have hd1_le_g : d + 1 ≤ g := by dsimp [g]; omega
  have hg5 : 5 ≤ g := by omega
  have hlog_g_ge1 : 1 ≤ Real.log g := by
    have hexp : Real.exp 1 ≤ (g : ℝ) := by
      have hg5R : (5 : ℝ) ≤ g := by exact_mod_cast hg5
      linarith [Real.exp_one_lt_three]
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hexp
  have hlog_d1 : Real.log ((d : ℝ) + 1) ≤ Real.log g :=
    Real.log_le_log (by positivity) (by exact_mod_cast hd1_le_g)
  have hlog_c : Real.log c ≤ Real.log g :=
    Real.log_le_log hc_pos (by exact_mod_cast (show c ≤ g by omega))
  calc ∫ α in (0 : ℝ)..1, ‖hSum c d (-α)‖
      ≤ 12 * (1 + Real.log ((d : ℝ) + 1)) * (1 + Real.log c) := hint_le
    _ ≤ 12 * (2 * Real.log g) * (2 * Real.log g) := by
        have h1 : 1 + Real.log ((d : ℝ) + 1) ≤ 2 * Real.log g := by linarith
        have h2 : 1 + Real.log c ≤ 2 * Real.log g := by linarith
        have hc0 : 0 ≤ 1 + Real.log c :=
          by linarith [Real.log_nonneg (show (1 : ℝ) ≤ c by exact_mod_cast (by omega : 1 ≤ c))]
        nlinarith
    _ ≤ 96 * (Real.log g) ^ 2 := by nlinarith [sq_nonneg (Real.log g)]

/-! ### Principal-arc tail integral estimate (`q = 1`) -/

/-- Principal major-arc tail estimate bounding
$\bigl|\int_{-1/2}^{-Q/g} t(\theta)\,h(-\theta)\,\mathrm{d}\theta\bigr| +
\bigl|\int_{Q/g}^{1/2} t(\theta)\,h(-\theta)\,\mathrm{d}\theta\bigr|$ by
$96 (g / Q) (\log g)^2$ for coprime $3 \le c < d$, $g = c d - c - d$, $Q \ge 1$, and
$Q / g < 1 / 2$. -/
theorem integral_tSum_mul_hSum_neg_tail_le {c d : ℕ} (hc : 3 ≤ c) (hcd : c < d)
    (hcop : Nat.Coprime c d) {Q : ℝ} (hQ : 1 ≤ Q)
    (hQg : Q / ((c * d - c - d : ℕ) : ℝ) < 1 / 2) :
    ‖∫ θ in (-1 / 2 : ℝ)..(-Q / ((c * d - c - d : ℕ) : ℝ)),
        tSum (c * d - c - d) θ * hSum c d (-θ)‖ +
      ‖∫ θ in (Q / ((c * d - c - d : ℕ) : ℝ))..(1 / 2 : ℝ),
        tSum (c * d - c - d) θ * hSum c d (-θ)‖ ≤
      96 * (((c * d - c - d : ℕ) : ℝ) / Q) *
        (Real.log ((c * d - c - d : ℕ) : ℝ)) ^ 2 := by
  set g : ℕ := c * d - c - d
  have h3d : 3 * d ≤ c * d := Nat.mul_le_mul_right d hc
  have hg_pos : (0 : ℝ) < g := Nat.cast_pos.mpr (by dsimp [g]; omega)
  have hQ_pos : 0 < Q := by linarith
  set δ : ℝ := Q / (g : ℝ)
  have hδ_pos : 0 < δ := div_pos hQ_pos hg_pos
  let H : ℝ → ℝ := fun θ ↦ ‖hSum c d (-θ)‖
  have hH_cont : Continuous H := ((continuous_hSum c d).comp continuous_neg).norm
  have hH_per : Function.Periodic H 1 := fun θ ↦ by
    dsimp [H]
    rw [norm_hSum_neg, norm_hSum_neg, hSum_periodic c d θ]
  let P : ℝ → ℂ := fun θ ↦ tSum g θ * hSum c d (-θ)
  have hP_cont : Continuous P :=
    (continuous_tSum g).mul ((continuous_hSum c d).comp continuous_neg)
  have hpt : ∀ θ : ℝ, δ ≤ |θ| → |θ| ≤ 1 / 2 → ‖P θ‖ ≤ ((g : ℝ) / Q) * H θ := by
    intro θ hlo hhi
    have hdist : Real.distInt θ = |θ| := distInt_eq_abs_of_abs_le_half hhi
    have hdist_pos : 0 < Real.distInt θ := hdist ▸ (hδ_pos.trans_le hlo)
    have ht : ‖tSum g θ‖ ≤ (g : ℝ) / Q := by
      calc ‖tSum g θ‖ ≤ (Real.distInt θ)⁻¹ := norm_tSum_le_inv_distInt hdist_pos
        _ = |θ|⁻¹ := by rw [hdist]
        _ ≤ δ⁻¹ := inv_anti₀ hδ_pos hlo
        _ = (g : ℝ) / Q := inv_div Q (g : ℝ)
    dsimp [P, H]
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right ht (norm_nonneg _)
  have hleft : ‖∫ θ in (-1 / 2 : ℝ)..(-Q / (g : ℝ)), P θ‖ ≤
      ((g : ℝ) / Q) * ∫ θ in (-1 / 2 : ℝ)..(-δ), H θ := by
    rw [show -Q / (g : ℝ) = -δ by dsimp [δ]; ring]
    calc ‖∫ θ in (-1 / 2 : ℝ)..(-δ), P θ‖
        ≤ ∫ θ in (-1 / 2 : ℝ)..(-δ), ‖P θ‖ :=
          intervalIntegral.norm_integral_le_integral_norm (by linarith)
      _ ≤ ∫ θ in (-1 / 2 : ℝ)..(-δ), ((g : ℝ) / Q) * H θ :=
          intervalIntegral.integral_mono_on (by linarith) (hP_cont.norm.intervalIntegrable _ _)
            ((continuous_const.mul hH_cont).intervalIntegrable _ _) fun θ hθ ↦ by
              rw [Set.mem_Icc] at hθ
              have hneg : θ < 0 := by linarith
              exact hpt θ (by rw [abs_of_neg hneg]; linarith) (by rw [abs_of_neg hneg]; linarith)
      _ = ((g : ℝ) / Q) * ∫ θ in (-1 / 2 : ℝ)..(-δ), H θ := intervalIntegral.integral_const_mul _ _
  have hright : ‖∫ θ in δ..(1 / 2 : ℝ), P θ‖ ≤
      ((g : ℝ) / Q) * ∫ θ in δ..(1 / 2 : ℝ), H θ := by
    calc ‖∫ θ in δ..(1 / 2 : ℝ), P θ‖
        ≤ ∫ θ in δ..(1 / 2 : ℝ), ‖P θ‖ :=
          intervalIntegral.norm_integral_le_integral_norm hQg.le
      _ ≤ ∫ θ in δ..(1 / 2 : ℝ), ((g : ℝ) / Q) * H θ :=
          intervalIntegral.integral_mono_on hQg.le (hP_cont.norm.intervalIntegrable _ _)
            ((continuous_const.mul hH_cont).intervalIntegrable _ _) fun θ hθ ↦ by
              rw [Set.mem_Icc] at hθ
              have hpos : 0 < θ := hδ_pos.trans_le hθ.1
              exact hpt θ (by rw [abs_of_pos hpos]; exact hθ.1)
                (by rw [abs_of_pos hpos]; exact hθ.2)
      _ = ((g : ℝ) / Q) * ∫ θ in δ..(1 / 2 : ℝ), H θ := intervalIntegral.integral_const_mul _ _
  have hmid_nonneg : 0 ≤ ∫ θ in (-δ)..δ, H θ :=
    intervalIntegral.integral_nonneg (by linarith) fun θ _ ↦ norm_nonneg _
  have hcomb : (∫ θ in (-1 / 2 : ℝ)..(-δ), H θ) + (∫ θ in δ..(1 / 2 : ℝ), H θ) ≤
      ∫ α in (0 : ℝ)..1, H α := by
    have hadj1 := intervalIntegral.integral_add_adjacent_intervals
      (hH_cont.intervalIntegrable (μ := MeasureTheory.volume) (-1 / 2) (-δ))
      (hH_cont.intervalIntegrable (μ := MeasureTheory.volume) (-δ) δ)
    have hadj2 := intervalIntegral.integral_add_adjacent_intervals
      (hH_cont.intervalIntegrable (μ := MeasureTheory.volume) (-1 / 2) δ)
      (hH_cont.intervalIntegrable (μ := MeasureTheory.volume) δ (1 / 2))
    have hper := hH_per.intervalIntegral_add_eq (-1 / 2) 0
    rw [show (-1 / 2 : ℝ) + 1 = 1 / 2 by ring, zero_add] at hper
    linarith
  calc ‖∫ θ in (-1 / 2 : ℝ)..(-Q / (g : ℝ)), P θ‖ + ‖∫ θ in δ..(1 / 2 : ℝ), P θ‖
      ≤ ((g : ℝ) / Q) * ((∫ θ in (-1 / 2 : ℝ)..(-δ), H θ) + ∫ θ in δ..(1 / 2 : ℝ), H θ) := by
        linarith
    _ ≤ ((g : ℝ) / Q) * ∫ α in (0 : ℝ)..1, H α :=
        mul_le_mul_of_nonneg_left hcomb (div_nonneg hg_pos.le hQ_pos.le)
    _ ≤ ((g : ℝ) / Q) * (96 * (Real.log g) ^ 2) :=
        mul_le_mul_of_nonneg_left (integral_norm_hSum_neg_le hc hcd hcop)
          (div_nonneg hg_pos.le hQ_pos.le)
    _ = 96 * ((g : ℝ) / Q) * (Real.log g) ^ 2 := by ring

/-! ### Non-principal major-arc pointwise bound (`2 ≤ q ≤ Q`) -/

private lemma expSumCap_mul_majorArc_le_two_mul {m q : ℕ} {a : ℤ} {Y θ : ℝ}
    (hq : 1 ≤ q) (hcop_aq : IsCoprime a (q : ℤ)) (hndvd : ¬ q ∣ m)
    (hθ : |(m : ℝ) * θ| ≤ 1 / (2 * (q : ℝ))) :
    Real.expSumCap Y ((m : ℝ) * ((a : ℝ) / q + θ)) ≤ 2 * (q : ℝ) := by
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  obtain ⟨k, hk⟩ := Real.exists_int_distInt_eq (((m : ℤ) * a : ℝ) / q)
  set N : ℤ := (m : ℤ) * a - k * q
  have hN_ne : N ≠ 0 := by
    intro hN0
    have heq : a * (m : ℤ) = (q : ℤ) * k := by dsimp [N] at hN0; linarith
    have hdvdZ : (q : ℤ) ∣ a * (m : ℤ) := ⟨k, heq⟩
    exact hndvd (Int.ofNat_dvd.mp (hcop_aq.symm.dvd_of_dvd_mul_left hdvdZ))
  have hrat_lb : 1 / (q : ℝ) ≤ Real.distInt (((m : ℤ) * a : ℝ) / q) := by
    rw [hk, show (((m : ℤ) * a : ℝ) / q) - k = (N : ℝ) / q by
      dsimp [N]; field_simp [hq_pos.ne']; push_cast; ring, abs_div, abs_of_pos hq_pos]
    exact div_le_div_of_nonneg_right (by exact_mod_cast Int.one_le_abs hN_ne) hq_pos.le
  have htri : Real.distInt (((m : ℤ) * a : ℝ) / q) ≤
      Real.distInt ((m : ℝ) * ((a : ℝ) / q + θ)) + Real.distInt ((m : ℝ) * θ) := by
    calc Real.distInt (((m : ℤ) * a : ℝ) / q)
        = Real.distInt ((m : ℝ) * ((a : ℝ) / q + θ) + (-((m : ℝ) * θ))) := by
          congr 1; push_cast; ring
      _ ≤ Real.distInt ((m : ℝ) * ((a : ℝ) / q + θ)) + Real.distInt (-((m : ℝ) * θ)) :=
          Real.distInt_add_le _ _
      _ = Real.distInt ((m : ℝ) * ((a : ℝ) / q + θ)) + Real.distInt ((m : ℝ) * θ) := by
          rw [Real.distInt_neg]
  have hd0 : Real.distInt ((m : ℝ) * θ) ≤ |(m : ℝ) * θ| := by
    simpa using Real.distInt_le_abs_sub_int ((m : ℝ) * θ) 0
  have hpert : Real.distInt ((m : ℝ) * θ) ≤ 1 / (2 * (q : ℝ)) := hd0.trans hθ
  have hlb : 1 / (2 * (q : ℝ)) ≤ Real.distInt ((m : ℝ) * ((a : ℝ) / q + θ)) := by
    have hdiff : 1 / (q : ℝ) - 1 / (2 * (q : ℝ)) = 1 / (2 * (q : ℝ)) := by field_simp; ring
    linarith
  have hpos : 0 < Real.distInt ((m : ℝ) * ((a : ℝ) / q + θ)) :=
    lt_of_lt_of_le (by positivity) hlb
  calc Real.expSumCap Y ((m : ℝ) * ((a : ℝ) / q + θ))
      ≤ (Real.distInt ((m : ℝ) * ((a : ℝ) / q + θ)))⁻¹ := Real.expSumCap_le_inv_distInt hpos
    _ ≤ (1 / (2 * (q : ℝ)))⁻¹ := inv_anti₀ (by positivity) hlb
    _ = 2 * (q : ℝ) := by field_simp

/-- Pointwise major-arc bound $|h(-a/q - \theta)| \le 4 q d$ for coprime integers $27 \le c < d$,
denominator $2 \le q \le Q < c^{1/3}$ with $\gcd(a, q) = 1$, and $|\theta| \le Q / (q g)$ where
$g = c d - c - d$. -/
theorem norm_hSum_neg_majorArc_le {c d q : ℕ} {a : ℤ} {Q θ : ℝ}
    (hc : 27 ≤ c) (hcd : c < d) (hcop : Nat.Coprime c d)
    (hq : 2 ≤ q) (hqQ : (q : ℝ) ≤ Q) (hQc : Q < (c : ℝ) ^ (1 / 3 : ℝ))
    (hcop_aq : IsCoprime a (q : ℤ))
    (hθ : |θ| ≤ Q / ((q : ℝ) * ((c * d - c - d : ℕ) : ℝ))) :
    ‖hSum c d (-(a : ℝ) / q - θ)‖ ≤ 4 * (q : ℝ) * (d : ℝ) := by
  have hq1 : 1 ≤ q := by omega
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq1
  have hQ_pos : 0 < Q := lt_of_lt_of_le hq_pos hqQ
  have hc27 : (27 : ℝ) ≤ c := by exact_mod_cast hc
  have hc_div9 : (c : ℝ) ^ (1 / 3 : ℝ) ≤ (c : ℝ) / 9 := by
    have hc_le_cube : (c : ℝ) ≤ ((c : ℝ) / 9) ^ (3 : ℕ) := by
      have hsq : 729 ≤ (c : ℝ) * (c : ℝ) := by nlinarith
      have hcube : 729 * (c : ℝ) ≤ (c : ℝ) ^ (3 : ℕ) := by nlinarith
      linarith [show ((c : ℝ) / 9) ^ (3 : ℕ) = (c : ℝ) ^ (3 : ℕ) / 729 by ring]
    calc (c : ℝ) ^ (1 / 3 : ℝ)
        ≤ (((c : ℝ) / 9) ^ (3 : ℕ)) ^ (1 / 3 : ℝ) :=
          Real.rpow_le_rpow (by positivity) hc_le_cube (by positivity)
      _ = (c : ℝ) / 9 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
          norm_num
  set g : ℕ := c * d - c - d
  have hg_lb_nat : (c - 2) * d ≤ g := by
    have hmul : (c - 2) * d + 2 * d = c * d := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
    dsimp [g]
    omega
  have hg_pos : (0 : ℝ) < g := Nat.cast_pos.mpr (by
    have : 25 * 28 ≤ (c - 2) * d := Nat.mul_le_mul (by omega) (by omega)
    omega)
  have h2dQ_le_g : 2 * (d : ℝ) * Q ≤ (g : ℝ) := by
    have h2Q_le : 2 * Q ≤ (c : ℝ) - 2 := by linarith
    have hg_lbR : ((c : ℝ) - 2) * (d : ℝ) ≤ (g : ℝ) := by
      have hsub : ((c - 2 : ℕ) : ℝ) = (c : ℝ) - 2 := Nat.cast_sub (by omega)
      rw [← hsub]
      exact_mod_cast hg_lb_nat
    calc 2 * (d : ℝ) * Q = (2 * Q) * (d : ℝ) := by ring
      _ ≤ ((c : ℝ) - 2) * (d : ℝ) := mul_le_mul_of_nonneg_right h2Q_le (by positivity)
      _ ≤ (g : ℝ) := hg_lbR
  have hdθ : |(d : ℝ) * θ| ≤ 1 / (2 * (q : ℝ)) := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg d)]
    calc (d : ℝ) * |θ|
        ≤ (d : ℝ) * (Q / ((q : ℝ) * (g : ℝ))) :=
          mul_le_mul_of_nonneg_left hθ (Nat.cast_nonneg d)
      _ = ((d : ℝ) * Q) / ((q : ℝ) * (g : ℝ)) := by ring
      _ ≤ ((g : ℝ) / 2) / ((q : ℝ) * (g : ℝ)) :=
          div_le_div_of_nonneg_right (by linarith) (by positivity)
      _ = 1 / (2 * (q : ℝ)) := by field_simp [hg_pos.ne', hq_pos.ne']
  have hcθ : |(c : ℝ) * θ| ≤ 1 / (2 * (q : ℝ)) := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg c)]
    have hcdR : (c : ℝ) ≤ d := by exact_mod_cast hcd.le
    calc (c : ℝ) * |θ| ≤ (d : ℝ) * |θ| := mul_le_mul_of_nonneg_right hcdR (abs_nonneg θ)
      _ = |(d : ℝ) * θ| := by rw [eq_comm, abs_mul, abs_of_nonneg (Nat.cast_nonneg d)]
      _ ≤ 1 / (2 * (q : ℝ)) := hdθ
  set α : ℝ := (a : ℝ) / q + θ
  rw [show -(a : ℝ) / q - θ = -α by dsimp [α]; ring, norm_hSum_neg]
  have hnot_both : ¬ q ∣ c ∨ ¬ q ∣ d := by
    by_contra! hboth
    have hdvd1 : q ∣ 1 := hcop.gcd_eq_one ▸ Nat.dvd_gcd hboth.1 hboth.2
    have hle1 : q ≤ 1 := Nat.le_of_dvd zero_lt_one hdvd1
    omega
  rcases hnot_both with hnc | hnd
  · have hcap_c := expSumCap_mul_majorArc_le_two_mul (Y := (d : ℝ) + 1) hq1 hcop_aq hnc hcθ
    have hcap_d := Real.expSumCap_le_left ((c : ℝ) + 1) ((d : ℝ) * α)
    have hc1_le_d : (c : ℝ) + 1 ≤ d := by exact_mod_cast (show c + 1 ≤ d from hcd)
    calc ‖hSum c d α‖
        ≤ Real.expSumCap ((d : ℝ) + 1) ((c : ℝ) * α) *
            Real.expSumCap ((c : ℝ) + 1) ((d : ℝ) * α) := norm_hSum_le_expSumCap_mul c d α
      _ ≤ (2 * (q : ℝ)) * ((c : ℝ) + 1) :=
          mul_le_mul hcap_c hcap_d (Real.expSumCap_nonneg (by positivity) _) (by positivity)
      _ ≤ (2 * (q : ℝ)) * (d : ℝ) := mul_le_mul_of_nonneg_left hc1_le_d (by positivity)
      _ ≤ 4 * (q : ℝ) * (d : ℝ) := by
          have hd_nn : (0 : ℝ) ≤ d := Nat.cast_nonneg d
          nlinarith
  · have hcap_c := Real.expSumCap_le_left ((d : ℝ) + 1) ((c : ℝ) * α)
    have hcap_d := expSumCap_mul_majorArc_le_two_mul (Y := (c : ℝ) + 1) hq1 hcop_aq hnd hdθ
    have hd1_le_2d : (d : ℝ) + 1 ≤ 2 * (d : ℝ) := by
      have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
      linarith
    calc ‖hSum c d α‖
        ≤ Real.expSumCap ((d : ℝ) + 1) ((c : ℝ) * α) *
            Real.expSumCap ((c : ℝ) + 1) ((d : ℝ) * α) := norm_hSum_le_expSumCap_mul c d α
      _ ≤ ((d : ℝ) + 1) * (2 * (q : ℝ)) :=
          mul_le_mul hcap_c hcap_d (Real.expSumCap_nonneg (by positivity) _) (by positivity)
      _ ≤ (2 * (d : ℝ)) * (2 * (q : ℝ)) := mul_le_mul_of_nonneg_right hd1_le_2d (by positivity)
      _ = 4 * (q : ℝ) * (d : ℝ) := by ring

end

end Papers.arxiv_2311_03997
