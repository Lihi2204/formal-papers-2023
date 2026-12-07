module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiaxin Geng, Heping Wang, "On the power of
   standard information for tractability for $L_\infty$ approximation of periodic functions in
   the worst case setting", arXiv:2304.14748, https://arxiv.org/abs/2304.14748. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_14748.Defs
public import Papers.arxiv_2304_14748.TractabilityDefs
public import Papers.arxiv_2304_14748.PeriodicApprox

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Exponential-Weight Korobov Spaces and Complexity Estimates

Formalizes the space definitions, trace formulas, product reproducing kernel identity, and
upper/lower information-complexity estimates for Korobov spaces $H(K_{d, \mathbf{a}, \mathbf{b}})$
with exponential weights $\omega_{\mathbf{h}} = \omega^{\sum_{k=1}^d a_k |h_k|^{b_k}}$ from
Subsection 5.2 of Geng and Wang (`arXiv:2304.14748`).

## Main declarations

* `Papers.arxiv_2304_14748.IsExpKorobovParams`: standing parameter predicate.
* `Papers.arxiv_2304_14748.expKorobovUnivariateWeight`, `expKorobovWeight`,
  `ExpKorobovUnivariateSpace`, `ExpKorobovSpace`: exponential-weight Korobov spaces.
* `Papers.arxiv_2304_14748.summable_expKorobovWeight_inv_sq`, `tsum_expKorobovWeight_inv_sq`,
  `expKorobovKernel_eq_prod`: summability, trace identity, and product reproducing kernel.
* `Papers.arxiv_2304_14748.expKorobovWorstAll` and upper/lower information-complexity bounds.

## Source correspondence

From `main.tex` (`arXiv:2304.14748v1`, Section 5, Subsection 5.2):
* Eq. (5.4) (`main.tex:1536-1573`): `IsExpKorobovParams`, `expKorobovUnivariateWeight`,
  `expKorobovWeight`, `ExpKorobovUnivariateSpace`, `ExpKorobovSpace`,
  `summable_expKorobovWeight_inv_sq`, `tsum_expKorobovWeight_inv_sq`, `expKorobovKernel_eq_prod`.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2304_14748

/-! ### 1. Korobov Spaces with Exponential Weight (`main.tex:1533-1573`) -/

section ExpKorobovSpaceDef

/-- Standing assumptions for exponential-weight Korobov parameters
`ω₀ ∈ (0, 1)`, `0 < a 0 ≤ a 1 ≤ ...`, and `b_star := inf_i b i > 0`. -/
def IsExpKorobovParams (ω₀ : ℝ) (a b : ℕ → ℝ) : Prop :=
  0 < ω₀ ∧ ω₀ < 1 ∧ 0 < a 0 ∧ Monotone a ∧ ∃ b_star : ℝ, 0 < b_star ∧ ∀ i : ℕ, b_star ≤ b i

/-- Definitional characterization of `IsExpKorobovParams`. -/
theorem isExpKorobovParams_iff (ω₀ : ℝ) (a b : ℕ → ℝ) :
    IsExpKorobovParams ω₀ a b ↔
      0 < ω₀ ∧ ω₀ < 1 ∧ 0 < a 0 ∧ Monotone a ∧
        ∃ b_star : ℝ, 0 < b_star ∧ ∀ i : ℕ, b_star ≤ b i := by
  rfl

theorem IsExpKorobovParams.ω₀_pos {ω₀ : ℝ} {a b : ℕ → ℝ} (h : IsExpKorobovParams ω₀ a b) :
    0 < ω₀ := h.1

theorem IsExpKorobovParams.ω₀_lt_one {ω₀ : ℝ} {a b : ℕ → ℝ} (h : IsExpKorobovParams ω₀ a b) :
    ω₀ < 1 := h.2.1

theorem IsExpKorobovParams.a_zero_pos {ω₀ : ℝ} {a b : ℕ → ℝ} (h : IsExpKorobovParams ω₀ a b) :
    0 < a 0 := h.2.2.1

theorem IsExpKorobovParams.a_mono {ω₀ : ℝ} {a b : ℕ → ℝ} (h : IsExpKorobovParams ω₀ a b) :
    Monotone a := h.2.2.2.1

theorem IsExpKorobovParams.a_pos {ω₀ : ℝ} {a b : ℕ → ℝ} (h : IsExpKorobovParams ω₀ a b) (i : ℕ) :
    0 < a i :=
  lt_of_lt_of_le h.a_zero_pos (h.a_mono (Nat.zero_le i))

theorem IsExpKorobovParams.b_pos_inf {ω₀ : ℝ} {a b : ℕ → ℝ} (h : IsExpKorobovParams ω₀ a b) :
    ∃ b_star : ℝ, 0 < b_star ∧ ∀ i : ℕ, b_star ≤ b i := h.2.2.2.2

theorem IsExpKorobovParams.b_pos {ω₀ : ℝ} {a b : ℕ → ℝ} (h : IsExpKorobovParams ω₀ a b) (i : ℕ) :
    0 < b i := by
  obtain ⟨b_star, hb_star, hbi⟩ := h.b_pos_inf
  exact lt_of_lt_of_le hb_star (hbi i)

theorem IsExpKorobovParams.shift {ω₀ : ℝ} {a b : ℕ → ℝ} (h : IsExpKorobovParams ω₀ a b) :
    IsExpKorobovParams ω₀ (fun k ↦ a (k + 1)) (fun k ↦ b (k + 1)) := by
  obtain ⟨b_star, hb_star, hbi⟩ := h.b_pos_inf
  exact ⟨h.ω₀_pos, h.ω₀_lt_one, h.a_pos 1, fun _ _ hmn ↦ h.a_mono (Nat.add_le_add_right hmn 1),
    b_star, hb_star, fun i ↦ hbi (i + 1)⟩

/-- Univariate exponential-weight Korobov Fourier weight
`ω_{1, α, β}(h) = ω₀^{-(α |h|^β) / 2}` so `(ω_{1, α, β}(h) ^ 2)⁻¹ = ω₀^{α |h|^β}`. -/
noncomputable def expKorobovUnivariateWeight (ω₀ α β : ℝ) (h : ℤ) : ℝ :=
  ω₀ ^ (-(α * |(h : ℝ)| ^ β) / 2)

/-- Definitional unfolding of `expKorobovUnivariateWeight`. -/
theorem expKorobovUnivariateWeight_def (ω₀ α β : ℝ) (h : ℤ) :
    expKorobovUnivariateWeight ω₀ α β h = ω₀ ^ (-(α * |(h : ℝ)| ^ β) / 2) := by rfl

/-- Positivity of `expKorobovUnivariateWeight` for `0 < ω₀`. -/
theorem expKorobovUnivariateWeight_pos {ω₀ : ℝ} (hω₀ : 0 < ω₀) (α β : ℝ) (h : ℤ) :
    0 < expKorobovUnivariateWeight ω₀ α β h :=
  Real.rpow_pos_of_pos hω₀ _

/-- Value of `expKorobovUnivariateWeight` at `h = 0` for `0 < β`. -/
@[simp] theorem expKorobovUnivariateWeight_zero {ω₀ α β : ℝ} (hβ : 0 < β) :
    expKorobovUnivariateWeight ω₀ α β 0 = 1 := by
  simp [expKorobovUnivariateWeight, Real.zero_rpow hβ.ne']

/-- Exact reciprocal-square identity
`(expKorobovUnivariateWeight ω₀ α β h ^ 2)⁻¹ = ω₀^{α |h|^β}`. -/
theorem expKorobovUnivariateWeight_inv_sq {ω₀ : ℝ} (hω₀ : 0 < ω₀) (α β : ℝ) (h : ℤ) :
    (expKorobovUnivariateWeight ω₀ α β h ^ 2)⁻¹ = ω₀ ^ (α * |(h : ℝ)| ^ β) := by
  rw [expKorobovUnivariateWeight, ← Real.rpow_natCast, ← Real.rpow_mul hω₀.le]
  norm_num
  rw [Real.rpow_neg hω₀.le, inv_inv]

/-- Multivariate exponential-weight Korobov Fourier weight
`ω_{d, a, b}(h) = ∏_{k < d} ω_{1, a_k, b_k}(h_k)`. -/
noncomputable def expKorobovWeight (d : ℕ) (ω₀ : ℝ) (a b : ℕ → ℝ) (h : Fin d → ℤ) : ℝ :=
  ∏ k : Fin d, expKorobovUnivariateWeight ω₀ (a k.1) (b k.1) (h k)

/-- Definitional unfolding of `expKorobovWeight`. -/
theorem expKorobovWeight_def (d : ℕ) (ω₀ : ℝ) (a b : ℕ → ℝ) (h : Fin d → ℤ) :
    expKorobovWeight d ω₀ a b h =
      ∏ k : Fin d, expKorobovUnivariateWeight ω₀ (a k.1) (b k.1) (h k) := by rfl

/-- Positivity of `expKorobovWeight` for `0 < ω₀`. -/
theorem expKorobovWeight_pos {ω₀ : ℝ} (hω₀ : 0 < ω₀) (d : ℕ) (a b : ℕ → ℝ) (h : Fin d → ℤ) :
    0 < expKorobovWeight d ω₀ a b h :=
  Finset.prod_pos fun k _ ↦ expKorobovUnivariateWeight_pos hω₀ (a k.1) (b k.1) (h k)

/-- Positivity of `expKorobovWeight ^ 2` for `0 < ω₀`. -/
theorem expKorobovWeight_sq_pos {ω₀ : ℝ} (hω₀ : 0 < ω₀) (d : ℕ) (a b : ℕ → ℝ) (h : Fin d → ℤ) :
    0 < expKorobovWeight d ω₀ a b h ^ 2 :=
  sq_pos_of_pos (expKorobovWeight_pos hω₀ d a b h)

/-- Reciprocal-square product identity for `expKorobovWeight`. -/
theorem expKorobovWeight_inv_sq_eq_prod {ω₀ : ℝ} (hω₀ : 0 < ω₀) (d : ℕ) (a b : ℕ → ℝ)
    (h : Fin d → ℤ) :
    (expKorobovWeight d ω₀ a b h ^ 2)⁻¹ =
      ∏ k : Fin d, ω₀ ^ (a k.1 * |(h k : ℝ)| ^ (b k.1)) := by
  have hsq : (∏ k : Fin d, expKorobovUnivariateWeight ω₀ (a k.1) (b k.1) (h k)) ^ 2 =
      ∏ k : Fin d, expKorobovUnivariateWeight ω₀ (a k.1) (b k.1) (h k) ^ 2 := by
    induction (Finset.univ : Finset (Fin d)) using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => simp [Finset.prod_insert ha, mul_pow, ih]
  rw [expKorobovWeight, hsq, ← Finset.prod_inv_distrib]
  exact Finset.prod_congr rfl fun k _ ↦ expKorobovUnivariateWeight_inv_sq hω₀ (a k.1) (b k.1) (h k)

/-- Reciprocal-square exponential-sum identity
`(expKorobovWeight d ω₀ a b h ^ 2)⁻¹ = ω₀ ^ (∑_{k < d} a_k |h_k|^{b_k})`. -/
theorem expKorobovWeight_inv_sq {ω₀ : ℝ} (hω₀ : 0 < ω₀) (d : ℕ) (a b : ℕ → ℝ) (h : Fin d → ℤ) :
    (expKorobovWeight d ω₀ a b h ^ 2)⁻¹ =
      ω₀ ^ (∑ k : Fin d, a k.1 * |(h k : ℝ)| ^ (b k.1)) := by
  rw [expKorobovWeight_inv_sq_eq_prod hω₀, Real.rpow_sum_of_pos hω₀]

/-- Univariate Korobov space with exponential weight $H(K_{1, \alpha, \beta})$. -/
abbrev ExpKorobovUnivariateSpace (ω₀ α β : ℝ) : Type :=
  PeriodicSobolevSpace 1 (fun h : Fin 1 → ℤ ↦ expKorobovUnivariateWeight ω₀ α β (h 0))

/-- Multivariate Korobov space with exponential weight $H(K_{d, \mathbf{a}, \mathbf{b}})$. -/
abbrev ExpKorobovSpace (d : ℕ) (ω₀ : ℝ) (a b : ℕ → ℝ) : Type :=
  PeriodicSobolevSpace d (expKorobovWeight d ω₀ a b)

/-- Monotonicity of `x ^ ·` when `0 < x ≤ 1`. -/
lemma rpow_le_rpow_of_le_one_of_le {x y z : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) (hyz : y ≤ z) :
    x ^ z ≤ x ^ y := by
  rw [← inv_inv x, Real.inv_rpow (inv_nonneg.mpr hx0.le), Real.inv_rpow (inv_nonneg.mpr hx0.le)]
  exact inv_anti₀ (Real.rpow_pos_of_pos (inv_pos.mpr hx0) y)
    (Real.rpow_le_rpow_of_exponent_le ((one_le_inv₀ hx0).mpr hx1) hyz)

/-- Summability of `ω₀ ^ (α * (n + 1)^β)` for `0 < ω₀ < 1`, `α > 0`, `β > 0`. -/
lemma summable_rpow_nat_add_rpow {ω₀ α β : ℝ} (hω₀ : 0 < ω₀) (hω₁ : ω₀ < 1)
    (hα : 0 < α) (hβ : 0 < β) :
    Summable fun n : ℕ ↦ ω₀ ^ (α * (n + 1 : ℝ) ^ β) := by
  set c : ℝ := α * Real.log ω₀⁻¹
  have hc : 0 < c := mul_pos hα (Real.log_pos ((one_lt_inv₀ hω₀).mpr hω₁))
  set k : ℕ := Nat.ceil (2 / β)
  have hk_ge : (2 : ℝ) ≤ β * (k : ℝ) := by
    have h1 : 2 / β ≤ (k : ℝ) := Nat.le_ceil (2 / β)
    linarith [(div_le_iff₀ hβ).mp h1, mul_comm (k : ℝ) β]
  set C : ℝ := (k.factorial : ℝ) / c ^ k
  have hsum2 : Summable fun n : ℕ ↦ C * ((n + 1 : ℝ) ^ 2)⁻¹ := by
    have hbase : Summable fun n : ℕ ↦ 1 / |(n : ℝ) + 1| ^ (2 : ℝ) :=
      (Real.summable_one_div_nat_add_rpow 1 (2 : ℝ)).mpr (by norm_num)
    refine (hbase.congr fun n ↦ ?_).mul_left C
    have hpos : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
    rw [abs_of_nonneg hpos]
    norm_num
  refine hsum2.of_nonneg_of_le (fun _ ↦ (Real.rpow_pos_of_pos hω₀ _).le) fun n ↦ ?_
  have hn1 : (1 : ℝ) ≤ (n + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
  set u : ℝ := c * (n + 1 : ℝ) ^ β
  have hu : 0 ≤ u := by positivity
  have hexp_ge : u ^ k / (k.factorial : ℝ) ≤ Real.exp u := by
    have hsum_le := Real.sum_le_exp_of_nonneg hu (k + 1)
    have hterm : u ^ k / (k.factorial : ℝ) ≤
        ∑ i ∈ Finset.range (k + 1), u ^ i / (i.factorial : ℝ) :=
      Finset.single_le_sum (f := fun i ↦ u ^ i / (i.factorial : ℝ))
        (fun i _ ↦ by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self k))
    exact hterm.trans hsum_le
  have hpow_ge : (n + 1 : ℝ) ^ 2 ≤ ((n + 1 : ℝ) ^ β) ^ k := by
    rw [← Real.rpow_natCast ((n + 1 : ℝ) ^ β) k, ← Real.rpow_mul (by positivity),
      ← Real.rpow_natCast (n + 1 : ℝ) 2]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num; exact hk_ge)
  have hterm_le : ω₀ ^ (α * (n + 1 : ℝ) ^ β) = (Real.exp u)⁻¹ := by
    have hω_eq : ω₀ = Real.exp (-Real.log ω₀⁻¹) := by
      rw [Real.exp_neg, Real.exp_log (inv_pos.mpr hω₀), inv_inv]
    conv_lhs => rw [hω_eq, ← Real.exp_mul]
    rw [← Real.exp_neg]
    congr 1
    dsimp [u, c]
    ring
  rw [hterm_le]
  have hpos_term : 0 < c ^ k * (n + 1 : ℝ) ^ 2 / (k.factorial : ℝ) := by positivity
  calc (Real.exp u)⁻¹
      ≤ (u ^ k / (k.factorial : ℝ))⁻¹ := inv_anti₀ (by positivity) hexp_ge
    _ ≤ (c ^ k * (n + 1 : ℝ) ^ 2 / (k.factorial : ℝ))⁻¹ := by
        refine inv_anti₀ hpos_term ?_
        rw [show u ^ k = c ^ k * ((n + 1 : ℝ) ^ β) ^ k from mul_pow _ _ _]
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hpow_ge (pow_nonneg hc.le k)) (Nat.cast_nonneg _)
    _ = C * ((n + 1 : ℝ) ^ 2)⁻¹ := by
        dsimp [C]
        field_simp [pow_ne_zero k hc.ne', (by positivity : (n + 1 : ℝ) ^ 2 ≠ 0)]

/-- Summability of `ω₀ ^ (α |h|^β)` over `h : ℤ` for `0 < ω₀ < 1`, `α > 0`, `β > 0`. -/
theorem summable_expKorobovUnivariateWeight_inv_sq {ω₀ α β : ℝ} (hω₀ : 0 < ω₀) (hω₁ : ω₀ < 1)
    (hα : 0 < α) (hβ : 0 < β) :
    Summable fun h : ℤ ↦ (expKorobovUnivariateWeight ω₀ α β h ^ 2)⁻¹ := by
  simp_rw [expKorobovUnivariateWeight_inv_sq hω₀]
  rw [summable_int_iff_summable_nat_and_neg]
  refine ⟨?_, ?_⟩
  · rw [← summable_nat_add_iff 1]
    exact (summable_rpow_nat_add_rpow hω₀ hω₁ hα hβ).congr fun n ↦ by
      have hpos : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
      simp [abs_of_nonneg hpos]
  · rw [← summable_nat_add_iff 1]
    exact (summable_rpow_nat_add_rpow hω₀ hω₁ hα hβ).congr fun n ↦ by
      have hpos : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
      have habs : |((-(n + 1 : ℕ) : ℤ) : ℝ)| = (n : ℝ) + 1 := by
        push_cast
        rw [abs_neg, abs_of_nonneg hpos]
      rw [habs]

/-- Summability of `(expKorobovWeight d ω₀ a b h ^ 2)⁻¹` over `h : Fin d → ℤ` and product trace
formula `∑' h, (ω(h)^2)⁻¹ = ∏_{k < d} ∑' m : ℤ, ω₀ ^ (a_k |m|^{b_k})`. -/
theorem summable_and_tsum_expKorobovWeight_inv_sq {ω₀ : ℝ} {a b : ℕ → ℝ}
    (hp : IsExpKorobovParams ω₀ a b) (d : ℕ) :
    (Summable fun h : Fin d → ℤ ↦ (expKorobovWeight d ω₀ a b h ^ 2)⁻¹) ∧
      ∑' h : Fin d → ℤ, (expKorobovWeight d ω₀ a b h ^ 2)⁻¹ =
        ∏ k : Fin d, ∑' m : ℤ, ω₀ ^ (a k.1 * |(m : ℝ)| ^ (b k.1)) := by
  induction d generalizing a b with
  | zero =>
    refine ⟨Summable.of_finite, ?_⟩
    rw [tsum_fintype]
    simp [expKorobovWeight]
  | succ d ih =>
    obtain ⟨ih_sum, ih_tsum⟩ := ih hp.shift
    have h0_sum : Summable fun m : ℤ ↦ ω₀ ^ (a 0 * |(m : ℝ)| ^ (b 0)) := by
      simpa only [expKorobovUnivariateWeight_inv_sq hp.ω₀_pos] using
        summable_expKorobovUnivariateWeight_inv_sq hp.ω₀_pos hp.ω₀_lt_one (hp.a_pos 0) (hp.b_pos 0)
    let e : (ℤ × (Fin d → ℤ)) ≃ (Fin (d + 1) → ℤ) :=
      Fin.consEquiv fun _ : Fin (d + 1) ↦ ℤ
    have hfactor : ∀ p : ℤ × (Fin d → ℤ),
        (expKorobovWeight (d + 1) ω₀ a b (e p) ^ 2)⁻¹ =
          (ω₀ ^ (a 0 * |(p.1 : ℝ)| ^ (b 0))) *
            (expKorobovWeight d ω₀ (fun k ↦ a (k + 1)) (fun k ↦ b (k + 1)) p.2 ^ 2)⁻¹ := by
      intro ⟨m, h'⟩
      rw [expKorobovWeight_inv_sq_eq_prod hp.ω₀_pos, expKorobovWeight_inv_sq_eq_prod hp.ω₀_pos,
        Fin.prod_univ_succ]
      simp [e]
    have hprod_sum : Summable fun p : ℤ × (Fin d → ℤ) ↦
        (ω₀ ^ (a 0 * |(p.1 : ℝ)| ^ (b 0))) *
          (expKorobovWeight d ω₀ (fun k ↦ a (k + 1)) (fun k ↦ b (k + 1)) p.2 ^ 2)⁻¹ :=
      Summable.mul_of_nonneg h0_sum ih_sum
        (fun _ ↦ (Real.rpow_pos_of_pos hp.ω₀_pos _).le)
        (fun _ ↦ inv_nonneg.mpr (sq_nonneg _))
    have hsum_succ : Summable fun h : Fin (d + 1) → ℤ ↦ (expKorobovWeight (d + 1) ω₀ a b h ^ 2)⁻¹ :=
      e.summable_iff.mp (hprod_sum.congr fun p ↦ (hfactor p).symm)
    refine ⟨hsum_succ, ?_⟩
    rw [← e.tsum_eq, tsum_congr hfactor, ← h0_sum.tsum_mul_tsum ih_sum hprod_sum, ih_tsum,
      Fin.prod_univ_succ]
    rfl

/-- Summability of `(expKorobovWeight d ω₀ a b h ^ 2)⁻¹` over `Fin d → ℤ`. -/
theorem summable_expKorobovWeight_inv_sq {ω₀ : ℝ} {a b : ℕ → ℝ}
    (hp : IsExpKorobovParams ω₀ a b) (d : ℕ) :
    Summable fun h : Fin d → ℤ ↦ (expKorobovWeight d ω₀ a b h ^ 2)⁻¹ :=
  (summable_and_tsum_expKorobovWeight_inv_sq hp d).1

/-- Product trace formula
`∑' h, (expKorobovWeight d ω₀ a b h ^ 2)⁻¹ = ∏_{k < d} ∑' m : ℤ, ω₀ ^ (a_k |m|^{b_k})`. -/
theorem tsum_expKorobovWeight_inv_sq {ω₀ : ℝ} {a b : ℕ → ℝ}
    (hp : IsExpKorobovParams ω₀ a b) (d : ℕ) :
    ∑' h : Fin d → ℤ, (expKorobovWeight d ω₀ a b h ^ 2)⁻¹ =
      ∏ k : Fin d, ∑' m : ℤ, ω₀ ^ (a k.1 * |(m : ℝ)| ^ (b k.1)) :=
  (summable_and_tsum_expKorobovWeight_inv_sq hp d).2

private lemma tsum_expKorobov_mFourier_eq_prod {ω₀ : ℝ} {a b : ℕ → ℝ}
    (hp : IsExpKorobovParams ω₀ a b) (d : ℕ) (x y : UnitAddTorus (Fin d)) :
    ∑' h : Fin d → ℤ,
        (((expKorobovWeight d ω₀ a b h ^ 2)⁻¹ : ℝ) : ℂ) * UnitAddTorus.mFourier h (x - y) =
      ∏ k : Fin d,
        ∑' m : ℤ, ((ω₀ ^ (a k.1 * |(m : ℝ)| ^ (b k.1)) : ℝ) : ℂ) * fourier m (x k - y k) := by
  induction d generalizing a b with
  | zero =>
    rw [tsum_fintype]
    simp [expKorobovWeight, UnitAddTorus.mFourier]
  | succ d ih =>
    have h0_sum : Summable fun m : ℤ ↦
        ((ω₀ ^ (a 0 * |(m : ℝ)| ^ (b 0)) : ℝ) : ℂ) * fourier m (x 0 - y 0) := by
      refine Summable.of_norm ?_
      have hnorm : ∀ m : ℤ, ‖((ω₀ ^ (a 0 * |(m : ℝ)| ^ (b 0)) : ℝ) : ℂ) * fourier m (x 0 - y 0)‖ =
          ω₀ ^ (a 0 * |(m : ℝ)| ^ (b 0)) := fun m ↦ by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (Real.rpow_pos_of_pos hp.ω₀_pos _)]
        have hf1 : ‖fourier m (x 0 - y 0)‖ = 1 := by simp
        rw [hf1, mul_one]
      simp_rw [hnorm]
      simpa only [expKorobovUnivariateWeight_inv_sq hp.ω₀_pos] using
        summable_expKorobovUnivariateWeight_inv_sq hp.ω₀_pos hp.ω₀_lt_one (hp.a_pos 0) (hp.b_pos 0)
    have htail_sum : Summable fun h' : Fin d → ℤ ↦
        (((expKorobovWeight d ω₀ (fun k ↦ a (k + 1)) (fun k ↦ b (k + 1)) h' ^ 2)⁻¹ : ℝ) : ℂ) *
          UnitAddTorus.mFourier h' (Fin.tail x - Fin.tail y) := by
      refine Summable.of_norm ?_
      have hnorm : ∀ h' : Fin d → ℤ,
          ‖(((expKorobovWeight d ω₀ (fun k ↦ a (k + 1)) (fun k ↦ b (k + 1)) h' ^ 2)⁻¹ : ℝ) : ℂ) *
            UnitAddTorus.mFourier h' (Fin.tail x - Fin.tail y)‖ =
          (expKorobovWeight d ω₀ (fun k ↦ a (k + 1)) (fun k ↦ b (k + 1)) h' ^ 2)⁻¹ := fun h' ↦ by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (inv_nonneg.mpr (sq_nonneg _)), norm_mFourier_apply, mul_one]
      simp_rw [hnorm]
      exact summable_expKorobovWeight_inv_sq hp.shift d
    let e : (ℤ × (Fin d → ℤ)) ≃ (Fin (d + 1) → ℤ) :=
      Fin.consEquiv fun _ : Fin (d + 1) ↦ ℤ
    have hfactor : ∀ p : ℤ × (Fin d → ℤ),
        (((expKorobovWeight (d + 1) ω₀ a b (e p) ^ 2)⁻¹ : ℝ) : ℂ) *
          UnitAddTorus.mFourier (e p) (x - y) =
          (((ω₀ ^ (a 0 * |(p.1 : ℝ)| ^ (b 0)) : ℝ) : ℂ) * fourier p.1 (x 0 - y 0)) *
            ((((expKorobovWeight d ω₀ (fun k ↦ a (k + 1)) (fun k ↦ b (k + 1)) p.2 ^ 2)⁻¹ : ℝ) : ℂ) *
              UnitAddTorus.mFourier p.2 (Fin.tail x - Fin.tail y)) := by
      intro ⟨m, h'⟩
      rw [expKorobovWeight_inv_sq_eq_prod hp.ω₀_pos, expKorobovWeight_inv_sq_eq_prod hp.ω₀_pos,
        Fin.prod_univ_succ]
      have hmf : UnitAddTorus.mFourier (e (m, h')) (x - y) =
          fourier m (x 0 - y 0) * UnitAddTorus.mFourier h' (Fin.tail x - Fin.tail y) := by
        change ∏ k : Fin (d + 1), fourier (e (m, h') k) ((x - y) k) =
          fourier m (x 0 - y 0) * ∏ k : Fin d, fourier (h' k) ((Fin.tail x - Fin.tail y) k)
        rw [Fin.prod_univ_succ]
        rfl
      rw [hmf]
      simp only [e, Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ, Fin.val_zero, Fin.val_succ,
        Complex.ofReal_mul]
      ring
    rw [← e.tsum_eq, tsum_congr hfactor,
      ← tsum_mul_tsum_of_summable_norm h0_sum.norm htail_sum.norm,
      ih hp.shift (Fin.tail x) (Fin.tail y), Fin.prod_univ_succ]
    rfl

/-- Product reproducing kernel identity (`main.tex:1557-1561`):
`K_{d, a, b}(x, y) = ∏_{k < d} K_{1, a_k, b_k}(x_k, y_k)`. -/
theorem expKorobovKernel_eq_prod {ω₀ : ℝ} {a b : ℕ → ℝ} (hp : IsExpKorobovParams ω₀ a b) (d : ℕ)
    [Fact (∀ h : Fin d → ℤ, 0 < expKorobovWeight d ω₀ a b h ^ 2)]
    [Fact (Summable fun h : Fin d → ℤ ↦ (expKorobovWeight d ω₀ a b h ^ 2)⁻¹)]
    [∀ k : Fin d, Fact (∀ m : Fin 1 → ℤ,
      0 < expKorobovUnivariateWeight ω₀ (a k.1) (b k.1) (m 0) ^ 2)]
    [∀ k : Fin d, Fact (Summable fun m : Fin 1 → ℤ ↦
      (expKorobovUnivariateWeight ω₀ (a k.1) (b k.1) (m 0) ^ 2)⁻¹)]
    (x y : UnitAddTorus (Fin d)) :
    RKHS.kernel (ExpKorobovSpace d ω₀ a b) x y 1 =
      ∏ k : Fin d,
        RKHS.kernel (ExpKorobovUnivariateSpace ω₀ (a k.1) (b k.1))
          (fun _ : Fin 1 ↦ x k) (fun _ : Fin 1 ↦ y k) 1 := by
  rw [UnitAddTorus.WeightedFourierSpace.kernel_eq_tsum]
  have h1d : ∀ k : Fin d,
      RKHS.kernel (ExpKorobovUnivariateSpace ω₀ (a k.1) (b k.1))
        (fun _ : Fin 1 ↦ x k) (fun _ : Fin 1 ↦ y k) 1 =
      ∑' m : ℤ, ((ω₀ ^ (a k.1 * |(m : ℝ)| ^ (b k.1)) : ℝ) : ℂ) * fourier m (x k - y k) := by
    intro k
    rw [UnitAddTorus.WeightedFourierSpace.kernel_eq_tsum,
      ← (Equiv.funUnique (Fin 1) ℤ).symm.tsum_eq]
    refine tsum_congr fun m ↦ ?_
    congr 1
    · exact_mod_cast expKorobovUnivariateWeight_inv_sq hp.ω₀_pos (a k.1) (b k.1) m
    · change ∏ _ : Fin 1, fourier m (x k - y k) = fourier m (x k - y k)
      exact Fintype.prod_unique _
  simp_rw [h1d]
  rw [← tsum_expKorobov_mFourier_eq_prod hp d x y]
  exact tsum_congr fun h ↦ by simp [Complex.ofReal_inv]

/-- Symmetry of `expKorobovWeight`:
`expKorobovWeight d ω₀ a b (-h) = expKorobovWeight d ω₀ a b h`. -/
theorem expKorobovWeight_symm (d : ℕ) (ω₀ : ℝ) (a b : ℕ → ℝ) (h : Fin d → ℤ) :
    expKorobovWeight d ω₀ a b (-h) = expKorobovWeight d ω₀ a b h := by
  simp [expKorobovWeight_def, expKorobovUnivariateWeight_def]

private lemma summable_nat_add_one_mul_rpow {ω₀ α β : ℝ} (hω₀ : 0 < ω₀) (hω₁ : ω₀ < 1)
    (hα : 0 < α) (hβ : 0 < β) :
    Summable fun n : ℕ ↦ (n + 1 : ℝ) * ω₀ ^ (α * (n + 1 : ℝ) ^ β) := by
  set c : ℝ := α * Real.log ω₀⁻¹
  have hc : 0 < c := mul_pos hα (Real.log_pos ((one_lt_inv₀ hω₀).mpr hω₁))
  set k : ℕ := Nat.ceil (3 / β)
  have hk_ge : (3 : ℝ) ≤ β * (k : ℝ) := by
    have h1 : 3 / β ≤ (k : ℝ) := Nat.le_ceil (3 / β)
    linarith [(div_le_iff₀ hβ).mp h1, mul_comm (k : ℝ) β]
  set C : ℝ := (k.factorial : ℝ) / c ^ k
  have hsum2 : Summable fun n : ℕ ↦ C * ((n + 1 : ℝ) ^ 2)⁻¹ := by
    have hbase : Summable fun n : ℕ ↦ 1 / |(n : ℝ) + 1| ^ (2 : ℝ) :=
      (Real.summable_one_div_nat_add_rpow 1 (2 : ℝ)).mpr (by norm_num)
    refine (hbase.congr fun n ↦ ?_).mul_left C
    have hpos : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
    rw [abs_of_nonneg hpos]
    norm_num
  refine hsum2.of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ ?_
  have hn1 : (1 : ℝ) ≤ (n + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
  set u : ℝ := c * (n + 1 : ℝ) ^ β
  have hu : 0 ≤ u := by positivity
  have hexp_ge : u ^ k / (k.factorial : ℝ) ≤ Real.exp u := by
    have hsum_le := Real.sum_le_exp_of_nonneg hu (k + 1)
    have hterm : u ^ k / (k.factorial : ℝ) ≤
        ∑ i ∈ Finset.range (k + 1), u ^ i / (i.factorial : ℝ) :=
      Finset.single_le_sum (f := fun i ↦ u ^ i / (i.factorial : ℝ))
        (fun i _ ↦ by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self k))
    exact hterm.trans hsum_le
  have hpow_ge : (n + 1 : ℝ) ^ 3 ≤ ((n + 1 : ℝ) ^ β) ^ k := by
    rw [← Real.rpow_natCast ((n + 1 : ℝ) ^ β) k, ← Real.rpow_mul (by positivity),
      ← Real.rpow_natCast (n + 1 : ℝ) 3]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num; exact hk_ge)
  have hterm_le : ω₀ ^ (α * (n + 1 : ℝ) ^ β) = (Real.exp u)⁻¹ := by
    have hω_eq : ω₀ = Real.exp (-Real.log ω₀⁻¹) := by
      rw [Real.exp_neg, Real.exp_log (inv_pos.mpr hω₀), inv_inv]
    conv_lhs => rw [hω_eq, ← Real.exp_mul]
    rw [← Real.exp_neg]
    congr 1; dsimp [u, c]; ring
  rw [hterm_le]
  have hpos_term : 0 < c ^ k * (n + 1 : ℝ) ^ 3 / (k.factorial : ℝ) := by positivity
  have hle3 : (Real.exp u)⁻¹ ≤ C * ((n + 1 : ℝ) ^ 3)⁻¹ := by
    calc (Real.exp u)⁻¹
        ≤ (u ^ k / (k.factorial : ℝ))⁻¹ := inv_anti₀ (by positivity) hexp_ge
      _ ≤ (c ^ k * (n + 1 : ℝ) ^ 3 / (k.factorial : ℝ))⁻¹ := by
          refine inv_anti₀ hpos_term ?_
          rw [show u ^ k = c ^ k * ((n + 1 : ℝ) ^ β) ^ k from mul_pow _ _ _]
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hpow_ge (pow_nonneg hc.le k)) (Nat.cast_nonneg _)
      _ = C * ((n + 1 : ℝ) ^ 3)⁻¹ := by
          dsimp [C]
          field_simp [pow_ne_zero k hc.ne', (by positivity : (n + 1 : ℝ) ^ 3 ≠ 0)]
  calc (n + 1 : ℝ) * (Real.exp u)⁻¹
      ≤ (n + 1 : ℝ) * (C * ((n + 1 : ℝ) ^ 3)⁻¹) := mul_le_mul_of_nonneg_left hle3 (by positivity)
    _ = C * ((n + 1 : ℝ) ^ 2)⁻¹ := by
        field_simp [(by positivity : (n + 1 : ℝ) ≠ 0)]

private lemma summable_expKorobovUnivariate_mul_abs {ω₀ α β : ℝ} (hω₀ : 0 < ω₀) (hω₁ : ω₀ < 1)
    (hα : 0 < α) (hβ : 0 < β) :
    Summable fun m : ℤ ↦ ω₀ ^ (α * |(m : ℝ)| ^ β) * |(m : ℝ)| := by
  rw [summable_int_iff_summable_nat_and_neg]
  refine ⟨?_, ?_⟩
  · rw [← summable_nat_add_iff 1]
    exact (summable_nat_add_one_mul_rpow hω₀ hω₁ hα hβ).congr fun n ↦ by
      have hpos : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
      simp [abs_of_nonneg hpos, mul_comm]
  · rw [← summable_nat_add_iff 1]
    exact (summable_nat_add_one_mul_rpow hω₀ hω₁ hα hβ).congr fun n ↦ by
      have hpos : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
      have habs : |((-(n + 1 : ℕ) : ℤ) : ℝ)| = (n : ℝ) + 1 := by
        push_cast; rw [abs_neg, abs_of_nonneg hpos]
      rw [habs, mul_comm]

private lemma summable_prod_nonneg_of :
    ∀ (d : ℕ) (f : Fin d → ℤ → ℝ),
      (∀ k m, 0 ≤ f k m) →
      (∀ k, Summable (f k)) →
      Summable fun h : Fin d → ℤ ↦ ∏ k : Fin d, f k (h k)
  | 0, _, _, _ => Summable.of_finite
  | d + 1, f, hnn, hf => by
    have htail : Summable fun h' : Fin d → ℤ ↦ ∏ k : Fin d, f k.succ (h' k) :=
      summable_prod_nonneg_of d (fun k ↦ f k.succ) (fun k m ↦ hnn k.succ m) (fun k ↦ hf k.succ)
    let e : (ℤ × (Fin d → ℤ)) ≃ (Fin (d + 1) → ℤ) :=
      Fin.consEquiv fun _ : Fin (d + 1) ↦ ℤ
    have hprod_sum : Summable fun p : ℤ × (Fin d → ℤ) ↦
        f 0 p.1 * ∏ k : Fin d, f k.succ (p.2 k) :=
      Summable.mul_of_nonneg (hf 0) htail (hnn 0)
        (fun _ ↦ Finset.prod_nonneg fun k _ ↦ hnn k.succ _)
    refine e.summable_iff.mp (hprod_sum.congr fun ⟨m, h'⟩ ↦ ?_)
    dsimp only [Function.comp_def]
    rw [Fin.prod_univ_succ]
    simp [e]

/-- Hölder increment summability for `expKorobovWeight` (with $\gamma = 1/2$) under
`IsExpKorobovParams ω₀ a b`, ensuring continuous sample paths for the centered periodic Gaussian
process on $C([0,1]^d, \mathbb{R})$. -/
theorem expKorobovWeight_holder_summable {ω₀ : ℝ} {a b : ℕ → ℝ}
    (hp : IsExpKorobovParams ω₀ a b) (d : ℕ) :
    ∃ γ : ℝ, 0 < γ ∧ γ ≤ 1 ∧
      Summable fun h : Fin d → ℤ ↦
        (expKorobovWeight d ω₀ a b h ^ 2)⁻¹ * ∑ j : Fin d, |(h j : ℝ)| ^ (2 * γ) := by
  refine ⟨1 / 2, by norm_num, by norm_num, ?_⟩
  simp_rw [show (2 * (1 / 2 : ℝ)) = 1 by norm_num, Real.rpow_one, Finset.mul_sum]
  refine summable_sum fun j _ ↦ ?_
  let f : Fin d → ℤ → ℝ := fun k m ↦
    if k = j then ω₀ ^ (a k.1 * |(m : ℝ)| ^ (b k.1)) * |(m : ℝ)|
    else ω₀ ^ (a k.1 * |(m : ℝ)| ^ (b k.1))
  have hf_nn : ∀ k m, 0 ≤ f k m := fun k m ↦ by
    dsimp only [f]
    split_ifs
    · exact mul_nonneg (Real.rpow_pos_of_pos hp.ω₀_pos _).le (abs_nonneg _)
    · exact (Real.rpow_pos_of_pos hp.ω₀_pos _).le
  have hf_sum : ∀ k, Summable (f k) := fun k ↦ by
    dsimp only [f]
    split_ifs
    · exact summable_expKorobovUnivariate_mul_abs hp.ω₀_pos hp.ω₀_lt_one
        (hp.a_pos k.1) (hp.b_pos k.1)
    · simpa only [expKorobovUnivariateWeight_inv_sq hp.ω₀_pos] using
        summable_expKorobovUnivariateWeight_inv_sq hp.ω₀_pos hp.ω₀_lt_one
          (hp.a_pos k.1) (hp.b_pos k.1)
  refine (summable_prod_nonneg_of d f hf_nn hf_sum).congr fun h ↦ ?_
  rw [expKorobovWeight_inv_sq_eq_prod hp.ω₀_pos]
  have hsplit := (Finset.mul_prod_erase (Finset.univ : Finset (Fin d))
    (fun k : Fin d ↦ ω₀ ^ (a k.1 * |(h k : ℝ)| ^ (b k.1))) (Finset.mem_univ j)).symm
  have hsplitR := (Finset.mul_prod_erase (Finset.univ : Finset (Fin d))
    (fun k : Fin d ↦ f k (h k)) (Finset.mem_univ j)).symm
  rw [hsplit, hsplitR, mul_assoc, mul_comm _ (|(h j : ℝ)|), ← mul_assoc]
  have hrest :
      ∏ k ∈ Finset.univ.erase j, f k (h k) =
      ∏ k ∈ Finset.univ.erase j, ω₀ ^ (a k.1 * |(h k : ℝ)| ^ (b k.1)) := by
    refine Finset.prod_congr rfl fun k hk ↦ ?_
    have hne : k ≠ j := Finset.ne_of_mem_erase hk
    simp [f, hne]
  have hj_eq : f j (h j) = ω₀ ^ (a j.1 * |(h j : ℝ)| ^ (b j.1)) * |(h j : ℝ)| := by
    simp [f]
  rw [hrest, hj_eq]

end ExpKorobovSpaceDef

/-! ### 2. Eigenvalue, Trace, and Upper Complexity Bounds -/

section ComplexityBounds

/-- Worst-case information complexity $n^\star(\varepsilon, \mathrm{APP}_{\infty, d};
\Lambda^{\mathrm{all}})$ for `ExpKorobovSpace d ω₀ a b`. -/
noncomputable abbrev expKorobovWorstAll (ω₀ : ℝ) (a b : ℕ → ℝ) (star : ErrorCriterion)
    (d : ℕ) [Fact (∀ h, 0 < expKorobovWeight d ω₀ a b h ^ 2)]
    [Fact (Summable fun h ↦ (expKorobovWeight d ω₀ a b h ^ 2)⁻¹)] (ε : ℝ) : ℕ :=
  infoComplexity
    (fun n ↦ minWorstCaseErr ℂ (ExpKorobovSpace d ω₀ a b) (UnitAddTorus (Fin d))
      (periodicEmbeddingInfty d (expKorobovWeight d ω₀ a b)) n InfoClass.all)
    star (initialErr ℂ (periodicEmbeddingInfty d (expKorobovWeight d ω₀ a b))) ε

/-- `Fact` wrapper providing positivity of `expKorobovWeight d ω₀ a b h ^ 2`. -/
lemma factExpKorobovPos {ω₀ : ℝ} {a b : ℕ → ℝ}
    (hp : IsExpKorobovParams ω₀ a b) (d : ℕ) :
    Fact (∀ h : Fin d → ℤ, 0 < expKorobovWeight d ω₀ a b h ^ 2) :=
  ⟨fun h ↦ expKorobovWeight_sq_pos hp.ω₀_pos d a b h⟩

/-- `Fact` wrapper providing summability of `(expKorobovWeight d ω₀ a b h ^ 2)⁻¹`. -/
lemma factExpKorobovSum {ω₀ : ℝ} {a b : ℕ → ℝ}
    (hp : IsExpKorobovParams ω₀ a b) (d : ℕ) :
    Fact (Summable fun h : Fin d → ℤ ↦ (expKorobovWeight d ω₀ a b h ^ 2)⁻¹) :=
  ⟨summable_expKorobovWeight_inv_sq hp d⟩

/-- Rescaling the exponential-weight sequence `a` by `τ > 0` preserves `IsExpKorobovParams`. -/
lemma IsExpKorobovParams.scale_a {ω₀ τ : ℝ} {a b : ℕ → ℝ}
    (hτ : 0 < τ) (hp : IsExpKorobovParams ω₀ a b) :
    IsExpKorobovParams ω₀ (fun k ↦ τ * a k) b := by
  obtain ⟨b_star, hb_star, hbi⟩ := hp.b_pos_inf
  exact ⟨hp.ω₀_pos, hp.ω₀_lt_one, mul_pos hτ hp.a_zero_pos,
    fun _ _ hmn ↦ mul_le_mul_of_nonneg_left (hp.a_mono hmn) hτ.le, b_star, hb_star, hbi⟩

/-- Univariate lower trace bound `1 + 2 * ω₀^α ≤ ∑' m : ℤ, ω₀^(α |m|^β)`. -/
lemma one_add_two_rpow_le_tsum {ω₀ α β : ℝ} (hω₀ : 0 < ω₀) (hω₁ : ω₀ < 1)
    (hα : 0 < α) (hβ : 0 < β) :
    1 + 2 * ω₀ ^ α ≤ ∑' m : ℤ, ω₀ ^ (α * |(m : ℝ)| ^ β) := by
  have hsum : Summable fun m : ℤ ↦ ω₀ ^ (α * |(m : ℝ)| ^ β) := by
    simpa only [expKorobovUnivariateWeight_inv_sq hω₀] using
      summable_expKorobovUnivariateWeight_inv_sq hω₀ hω₁ hα hβ
  let s : Finset ℤ := {0, 1, -1}
  have hs_sum : ∑ m ∈ s, ω₀ ^ (α * |(m : ℝ)| ^ β) = 1 + 2 * ω₀ ^ α := by
    have h01 : (0 : ℤ) ∉ ({1, -1} : Finset ℤ) := by decide
    have h1m : (1 : ℤ) ∉ ({-1} : Finset ℤ) := by decide
    simp only [s, Finset.sum_insert h01, Finset.sum_insert h1m, Finset.sum_singleton]
    simp [Real.zero_rpow hβ.ne']
    ring
  rw [← hs_sum]
  exact hsum.sum_le_tsum s fun m _ ↦ (Real.rpow_pos_of_pos hω₀ _).le

/-- Uniform tail constant bounding higher univariate exponential modes `|m| ≥ 2`. -/
noncomputable def tailGeomConst (ω₀ α₀ b_star : ℝ) : ℝ :=
  let η_star : ℝ := 1 - (2 : ℝ) ^ (-b_star)
  ∑' n : ℕ, ω₀ ^ (α₀ * η_star * (n + 2 : ℝ) ^ b_star)

/-- Nonnegativity of `tailGeomConst`. -/
lemma tailGeomConst_nonneg {ω₀ : ℝ} (hω₀ : 0 < ω₀) (α₀ b_star : ℝ) :
    0 ≤ tailGeomConst ω₀ α₀ b_star :=
  tsum_nonneg fun _ ↦ (Real.rpow_pos_of_pos hω₀ _).le

/-- Univariate upper trace bound `∑' m : ℤ, ω₀^(α |m|^β) ≤ 1 + 2(1 + C) ω₀^α`. -/
lemma tsum_univariate_le_one_add_const {ω₀ α₀ b_star α β : ℝ}
    (hω₀ : 0 < ω₀) (hω₁ : ω₀ < 1) (hα₀ : 0 < α₀) (hb_star : 0 < b_star)
    (hα : α₀ ≤ α) (hβ : b_star ≤ β) :
    ∑' m : ℤ, ω₀ ^ (α * |(m : ℝ)| ^ β) ≤ 1 + 2 * (1 + tailGeomConst ω₀ α₀ b_star) * ω₀ ^ α := by
  have hαpos : 0 < α := lt_of_lt_of_le hα₀ hα
  have hβpos : 0 < β := lt_of_lt_of_le hb_star hβ
  have hsum_int : Summable fun m : ℤ ↦ ω₀ ^ (α * |(m : ℝ)| ^ β) := by
    simpa only [expKorobovUnivariateWeight_inv_sq hω₀] using
      summable_expKorobovUnivariateWeight_inv_sq hω₀ hω₁ hαpos hβpos
  have hpos_sum : Summable fun n : ℕ ↦ ω₀ ^ (α * (n + 1 : ℝ) ^ β) :=
    summable_rpow_nat_add_rpow hω₀ hω₁ hαpos hβpos
  have hnonneg_sum : Summable fun n : ℕ ↦ ω₀ ^ (α * |(n : ℝ)| ^ β) :=
    hsum_int.comp_injective Nat.cast_injective
  have hneg_sum : Summable fun n : ℕ ↦ ω₀ ^ (α * |((-(n + 1 : ℕ) : ℤ) : ℝ)| ^ β) :=
    hsum_int.comp_injective fun _ _ h ↦ by omega
  have htsum_eq : ∑' m : ℤ, ω₀ ^ (α * |(m : ℝ)| ^ β) =
      1 + 2 * ∑' n : ℕ, ω₀ ^ (α * (n + 1 : ℝ) ^ β) := by
    rw [tsum_of_nat_of_neg_add_one hnonneg_sum hneg_sum]
    simp only [Int.cast_natCast]
    rw [hnonneg_sum.tsum_eq_zero_add]
    have h0' : ω₀ ^ (α * |((0 : ℕ) : ℝ)| ^ β) = 1 := by simp [Real.zero_rpow hβpos.ne']
    rw [h0', add_assoc, two_mul]
    congr 1
    refine congrArg₂ (· + ·) (tsum_congr fun n ↦ ?_) (tsum_congr fun n ↦ ?_)
    · have hpos : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
      have habs_pos : |((n + 1 : ℕ) : ℝ)| = (n : ℝ) + 1 := by push_cast; exact abs_of_nonneg hpos
      rw [habs_pos]
    · have hpos : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
      push_cast
      rw [abs_neg, abs_of_nonneg hpos]
  rw [htsum_eq]
  have hnat_split := hpos_sum.sum_add_tsum_nat_add 1
  rw [Finset.sum_range_one] at hnat_split
  have hn0 : ω₀ ^ (α * ((0 : ℕ) + 1 : ℝ) ^ β) = ω₀ ^ α := by norm_num
  rw [hn0] at hnat_split
  set η_star : ℝ := 1 - (2 : ℝ) ^ (-b_star)
  have hη_pos : 0 < η_star := by
    have h2lt : (2 : ℝ) ^ (-b_star) < 1 := by
      rw [Real.rpow_neg (by norm_num)]
      exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) hb_star)
    linarith
  have htail_sum : Summable fun n : ℕ ↦ ω₀ ^ (α₀ * η_star * (n + 2 : ℝ) ^ b_star) := by
    have h := (summable_nat_add_iff 1).mpr
      (summable_rpow_nat_add_rpow hω₀ hω₁ (mul_pos hα₀ hη_pos) hb_star)
    exact h.congr fun n ↦ by push_cast; ring_nf
  have htail_le : ∑' n : ℕ, ω₀ ^ (α * ((n + 1 : ℕ) + 1 : ℝ) ^ β) ≤
      ω₀ ^ α * tailGeomConst ω₀ α₀ b_star := by
    dsimp [tailGeomConst]
    rw [← tsum_mul_left]
    refine (hpos_sum.comp_injective (add_left_injective 1)).tsum_le_tsum (fun n ↦ ?_)
      (htail_sum.mul_left _)
    have hω_mul : ω₀ ^ α * ω₀ ^ (α₀ * η_star * (n + 2 : ℝ) ^ b_star) =
        ω₀ ^ (α + α₀ * η_star * (n + 2 : ℝ) ^ b_star) :=
      (Real.rpow_add hω₀ _ _).symm
    rw [hω_mul]
    refine rpow_le_rpow_of_le_one_of_le hω₀ hω₁.le ?_
    have hn2 : (2 : ℝ) ≤ (n + 2 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have h1le : (1 : ℝ) ≤ (n + 2 : ℝ) := by linarith
    have hpow_beta : (n + 2 : ℝ) ^ b_star ≤ (n + 2 : ℝ) ^ β :=
      Real.rpow_le_rpow_of_exponent_le h1le hβ
    have h2_le_nb : (2 : ℝ) ^ b_star ≤ (n + 2 : ℝ) ^ b_star :=
      Real.rpow_le_rpow (by norm_num) hn2 hb_star.le
    have hsub : 1 + η_star * (n + 2 : ℝ) ^ b_star ≤ (n + 2 : ℝ) ^ b_star := by
      have hmul : (2 : ℝ) ^ (-b_star) * (n + 2 : ℝ) ^ b_star ≥ 1 := by
        calc (2 : ℝ) ^ (-b_star) * (n + 2 : ℝ) ^ b_star
            ≥ (2 : ℝ) ^ (-b_star) * (2 : ℝ) ^ b_star :=
              mul_le_mul_of_nonneg_left h2_le_nb (Real.rpow_pos_of_pos (by norm_num) _).le
          _ = (2 : ℝ) ^ (-b_star + b_star) := (Real.rpow_add (by norm_num) _ _).symm
          _ = 1 := by simp
      dsimp [η_star]
      nlinarith
    have hcast : ((n + 1 : ℕ) + 1 : ℝ) = (n + 2 : ℝ) := by push_cast; ring
    rw [hcast]
    calc α + α₀ * η_star * (n + 2 : ℝ) ^ b_star
        ≤ α + α * (η_star * (n + 2 : ℝ) ^ b_star) := by
          rw [mul_assoc]
          exact add_le_add_right (mul_le_mul_of_nonneg_right hα (by positivity)) α
      _ = α * (1 + η_star * (n + 2 : ℝ) ^ b_star) := by ring
      _ ≤ α * (n + 2 : ℝ) ^ b_star := mul_le_mul_of_nonneg_left hsub hαpos.le
      _ ≤ α * (n + 2 : ℝ) ^ β := mul_le_mul_of_nonneg_left hpow_beta hαpos.le
  linarith

private lemma finset_prod_le_prod_of_nonneg {ι : Type*} (s : Finset ι)
    {f g : ι → ℝ} (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      ((hf a (Finset.mem_insert_self a s)).trans (hfg a (Finset.mem_insert_self a s)))

/-- Multivariate lower trace bound `∏_{k < d} (1 + 2 ω₀^{a_k}) ≤ ∑_h ω(h)^{-2}`. -/
lemma tsum_expKorobovWeight_inv_sq_ge_prod {ω₀ : ℝ} {a b : ℕ → ℝ}
    (hp : IsExpKorobovParams ω₀ a b) (d : ℕ) :
    ∏ k : Fin d, (1 + 2 * ω₀ ^ (a k.1)) ≤
      ∑' h : Fin d → ℤ, (expKorobovWeight d ω₀ a b h ^ 2)⁻¹ := by
  rw [tsum_expKorobovWeight_inv_sq hp d]
  exact finset_prod_le_prod_of_nonneg Finset.univ
    (fun k _ ↦
      add_nonneg zero_le_one (mul_nonneg zero_le_two (Real.rpow_pos_of_pos hp.ω₀_pos _).le))
    (fun k _ ↦ one_add_two_rpow_le_tsum hp.ω₀_pos hp.ω₀_lt_one (hp.a_pos _) (hp.b_pos _))

/-- Multivariate exponential trace bound `∑_h ω(h)^{-2} ≤ exp(2(1+C₀) ∑_{k < d} ω₀^{a_k})`. -/
lemma tsum_expKorobovWeight_inv_sq_le_exp_sum {ω₀ : ℝ} {a b : ℕ → ℝ}
    (hp : IsExpKorobovParams ω₀ a b) (d : ℕ) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧
      ∑' h : Fin d → ℤ, (expKorobovWeight d ω₀ a b h ^ 2)⁻¹ ≤
        Real.exp (2 * (1 + C₀) * ∑ k : Fin d, ω₀ ^ (a k.1)) := by
  obtain ⟨b_star, hb_star, hbi⟩ := hp.b_pos_inf
  refine ⟨tailGeomConst ω₀ (a 0) b_star, tailGeomConst_nonneg hp.ω₀_pos _ _, ?_⟩
  rw [tsum_expKorobovWeight_inv_sq hp d]
  have hfactor : ∀ k : Fin d,
      ∑' m : ℤ, ω₀ ^ (a k.1 * |(m : ℝ)| ^ (b k.1)) ≤
        Real.exp (2 * (1 + tailGeomConst ω₀ (a 0) b_star) * ω₀ ^ (a k.1)) := fun k ↦
    (tsum_univariate_le_one_add_const hp.ω₀_pos hp.ω₀_lt_one hp.a_zero_pos hb_star
      (hp.a_mono (Nat.zero_le k.1)) (hbi k.1)).trans
      (by simpa [add_comm] using
        Real.add_one_le_exp (2 * (1 + tailGeomConst ω₀ (a 0) b_star) * ω₀ ^ (a k.1)))
  calc ∏ k : Fin d, ∑' m : ℤ, ω₀ ^ (a k.1 * |(m : ℝ)| ^ (b k.1))
      ≤ ∏ k : Fin d,
          Real.exp (2 * (1 + tailGeomConst ω₀ (a 0) b_star) * ω₀ ^ (a k.1)) :=
        finset_prod_le_prod_of_nonneg Finset.univ
          (fun k _ ↦ tsum_nonneg fun _ ↦ (Real.rpow_pos_of_pos hp.ω₀_pos _).le)
          (fun k _ ↦ hfactor k)
    _ = Real.exp (∑ k : Fin d,
          2 * (1 + tailGeomConst ω₀ (a 0) b_star) * ω₀ ^ (a k.1)) :=
        (Real.exp_sum Finset.univ _).symm
    _ = Real.exp (2 * (1 + tailGeomConst ω₀ (a 0) b_star) * ∑ k : Fin d, ω₀ ^ (a k.1)) := by
        rw [← Finset.mul_sum]

/-- Initial error lower bound $1 \le e(0, \mathrm{APP}_{\infty, d})$ for `ExpKorobovSpace`. -/
lemma initialErr_expKorobov_ge_one {ω₀ : ℝ} {a b : ℕ → ℝ}
    (hp : IsExpKorobovParams ω₀ a b) (d : ℕ) (hd : 1 ≤ d) :
    let _ := factExpKorobovPos hp d
    let _ := factExpKorobovSum hp d
    1 ≤ initialErr ℂ (periodicEmbeddingInfty d (expKorobovWeight d ω₀ a b)) := by
  intro _ _
  rw [initialErr_periodicEmbeddingInfty d hd]
  refine Real.one_le_sqrt.mpr ?_
  have hprod : (1 : ℝ) ≤ ∏ k : Fin d, (1 + 2 * ω₀ ^ (a k.1)) := by
    induction (Finset.univ : Finset (Fin d)) using Finset.induction_on with
    | empty => simp
    | insert k s hk ih =>
      rw [Finset.prod_insert hk]
      have hk1 : (1 : ℝ) ≤ 1 + 2 * ω₀ ^ (a k.1) := by
        linarith [(Real.rpow_pos_of_pos hp.ω₀_pos (a k.1)).le]
      exact one_le_mul_of_one_le_of_one_le hk1 ih
  exact hprod.trans (tsum_expKorobovWeight_inv_sq_ge_prod hp d)

end ComplexityBounds

end Papers.arxiv_2304_14748
