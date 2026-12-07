module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fattah Sakuldee, Behnam Tonekaboni, "Noise
   Decoupling for State Transfer in Continuous Variable Systems", arXiv:2307.02059 (v4),
   https://arxiv.org/abs/2307.02059v4. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.SpecialFunctions.Exponential

import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import TauCeti.Analysis.Normed.Algebra.Exponential

/-!
# Ordered Banach-Algebra Propagator Products and Cesàro Decoupling Limit

Time-ordered products of step propagators in a Banach algebra for `arXiv:2307.02059v4`:

* `orderedProd n f` (`f (n - 1) * ... * f 1 * f 0`), telescoping difference bounds, periodicity,
  and unitary closure (`orderedProd_mem_unitary`).
* Exponential remainder bounds `norm_exp_sub_one_le` and `norm_exp_sub_one_sub_le`.
* Summation-by-parts convergence theorem `tendsto_orderedProd_exp_of_cesaro_zero`: if generators
  are uniformly bounded and have zero Cesàro mean, the time-ordered product of step exponentials
  converges in norm to `1`.

## Main declarations

* `Papers.arxiv_2307_02059.orderedProd`
* `Papers.arxiv_2307_02059.norm_orderedProd_sub_orderedProd_le`
* `Papers.arxiv_2307_02059.norm_exp_sub_one_le`, `norm_exp_sub_one_sub_le`
* `Papers.arxiv_2307_02059.tendsto_orderedProd_exp_of_cesaro_zero`

## Source correspondence

* `sec:intervention`: `orderedProd`, `orderedProd_add`.
* `sec:DD` & `sec:DD-picture-for-D` (`main.tex:185, 420–443`, Eqs. `(20)`, `(56)–(60)`):
  `tendsto_orderedProd_exp_of_cesaro_zero`.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2307_02059

open Filter Topology

section OrderedProd

variable {ℬ : Type*}

/-- Ordered left-acting product `f (n - 1) * ... * f 1 * f 0` in a ring `ℬ`, matching
physical time ordering of propagators. -/
def orderedProd [Ring ℬ] (n : ℕ) (f : ℕ → ℬ) : ℬ :=
  Nat.rec 1 (fun k acc ↦ f k * acc) n

theorem orderedProd_def [Ring ℬ] (n : ℕ) (f : ℕ → ℬ) :
    orderedProd n f = Nat.rec 1 (fun k acc ↦ f k * acc) n :=
  orderedProd.eq_1 n f

@[simp]
theorem orderedProd_zero [Ring ℬ] (f : ℕ → ℬ) : orderedProd 0 f = 1 := by
  rw [orderedProd_def]
  rfl

@[simp]
theorem orderedProd_succ [Ring ℬ] (n : ℕ) (f : ℕ → ℬ) :
    orderedProd (n + 1) f = f n * orderedProd n f := by
  rw [orderedProd_def, orderedProd_def]

theorem orderedProd_congr [Ring ℬ] {n : ℕ} {f g : ℕ → ℬ} (h : ∀ k < n, f k = g k) :
    orderedProd n f = orderedProd n g := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [orderedProd_succ, orderedProd_succ, h m (Nat.lt_succ_self m),
      ih fun k hk ↦ h k (Nat.lt_succ_of_lt hk)]

@[simp]
theorem orderedProd_const [Ring ℬ] (n : ℕ) (a : ℬ) : orderedProd n (fun _ ↦ a) = a ^ n := by
  induction n with
  | zero => simp
  | succ m ih => rw [orderedProd_succ, ih, pow_succ']

theorem orderedProd_add [Ring ℬ] (a b : ℕ) (f : ℕ → ℬ) :
    orderedProd (a + b) f = orderedProd b (fun k ↦ f (a + k)) * orderedProd a f := by
  induction b with
  | zero => simp
  | succ m ih =>
    rw [← add_assoc, orderedProd_succ, orderedProd_succ, ih, mul_assoc]

theorem orderedProd_mul_periodic [Ring ℬ] (N M : ℕ) (f : ℕ → ℬ)
    (hf : ∀ k, f (k + M) = f k) :
    orderedProd (N * M) f = (orderedProd M f) ^ N := by
  have hshift : ∀ a k, f (a * M + k) = f k := fun a k ↦ by
    induction a with
    | zero => simp
    | succ m ih =>
      rw [Nat.succ_mul, add_assoc, add_comm M k, ← add_assoc, hf, ih]
  induction N with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul, orderedProd_add, ih, pow_succ']
    congr 1
    exact orderedProd_congr fun k _ ↦ hshift m k

theorem orderedProd_sub_one_eq_sum [Ring ℬ] (n : ℕ) (f : ℕ → ℬ) :
    orderedProd n f - 1 = ∑ k ∈ Finset.range n, (f k - 1) * orderedProd k f := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ← ih, orderedProd_succ]
    noncomm_ring

theorem orderedProd_mem_unitary [Ring ℬ] [StarRing ℬ] (n : ℕ) (f : ℕ → ℬ)
    (hf : ∀ k < n, f k ∈ unitary ℬ) : orderedProd n f ∈ unitary ℬ := by
  induction n with
  | zero =>
    rw [orderedProd_zero]
    exact one_mem (unitary ℬ)
  | succ m ih =>
    rw [orderedProd_succ]
    exact Submonoid.mul_mem (unitary ℬ) (hf m (Nat.lt_succ_self m))
      (ih fun k hk ↦ hf k (Nat.lt_succ_of_lt hk))

theorem norm_orderedProd_le_of_norm_one_le [NormedRing ℬ] (h1 : ‖(1 : ℬ)‖ ≤ 1)
    (n : ℕ) (f : ℕ → ℬ) : ‖orderedProd n f‖ ≤ ∏ k ∈ Finset.range n, ‖f k‖ := by
  induction n with
  | zero => simpa using h1
  | succ m ih =>
    rw [orderedProd_succ, Finset.prod_range_succ, mul_comm (∏ k ∈ Finset.range m, ‖f k‖)]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left ih (norm_nonneg _))

theorem norm_orderedProd_le [NormedRing ℬ] [NormOneClass ℬ] (n : ℕ) (f : ℕ → ℬ) :
    ‖orderedProd n f‖ ≤ ∏ k ∈ Finset.range n, ‖f k‖ :=
  norm_orderedProd_le_of_norm_one_le norm_one.le n f

theorem norm_orderedProd_le_pow_of_norm_one_le [NormedRing ℬ] (h1 : ‖(1 : ℬ)‖ ≤ 1)
    {n : ℕ} {f : ℕ → ℬ} {C : ℝ} (hf : ∀ k < n, ‖f k‖ ≤ C) :
    ‖orderedProd n f‖ ≤ C ^ n := by
  calc
    ‖orderedProd n f‖ ≤ ∏ k ∈ Finset.range n, ‖f k‖ :=
      norm_orderedProd_le_of_norm_one_le h1 n f
    _ ≤ ∏ _k ∈ Finset.range n, C :=
      Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
        (fun k hk ↦ hf k (Finset.mem_range.mp hk))
    _ = C ^ n := by simp

theorem norm_orderedProd_le_pow [NormedRing ℬ] [NormOneClass ℬ]
    {n : ℕ} {f : ℕ → ℬ} {C : ℝ} (hf : ∀ k < n, ‖f k‖ ≤ C) :
    ‖orderedProd n f‖ ≤ C ^ n :=
  norm_orderedProd_le_pow_of_norm_one_le norm_one.le hf

theorem norm_orderedProd_sub_orderedProd_le_of_norm_one_le [NormedRing ℬ] (h1 : ‖(1 : ℬ)‖ ≤ 1)
    (n : ℕ) (f g : ℕ → ℬ) {C : ℝ} (hf : ∀ k < n, ‖f k‖ ≤ C) (hg : ∀ k < n, ‖g k‖ ≤ C) :
    ‖orderedProd n f - orderedProd n g‖ ≤ C ^ (n - 1) * ∑ k ∈ Finset.range n, ‖f k - g k‖ := by
  induction n with
  | zero => simp
  | succ m ih =>
    cases m with
    | zero =>
      simp only [Nat.zero_add, orderedProd_succ, orderedProd_zero, mul_one, tsub_self, pow_zero,
        Finset.range_one, Finset.sum_singleton, one_mul, le_refl]
    | succ k =>
      have hf_m : ∀ j < k + 1, ‖f j‖ ≤ C := fun j hj ↦ hf j (Nat.lt_succ_of_lt hj)
      have hg_m : ∀ j < k + 1, ‖g j‖ ≤ C := fun j hj ↦ hg j (Nat.lt_succ_of_lt hj)
      have ih' := ih hf_m hg_m
      have hC_nn : 0 ≤ C := (norm_nonneg (f 0)).trans (hf 0 (Nat.zero_lt_succ _))
      have hpf : ‖orderedProd (k + 1) f‖ ≤ C ^ (k + 1) :=
        norm_orderedProd_le_pow_of_norm_one_le h1 hf_m
      have hg_last : ‖g (k + 1)‖ ≤ C := hg (k + 1) (Nat.lt_succ_self _)
      have hsplit : orderedProd (k + 2) f - orderedProd (k + 2) g =
          (f (k + 1) - g (k + 1)) * orderedProd (k + 1) f +
            g (k + 1) * (orderedProd (k + 1) f - orderedProd (k + 1) g) := by
        rw [orderedProd_succ, orderedProd_succ]
        noncomm_ring
      rw [hsplit]
      have h_rhs : C ^ ((k + 2) - 1) * ∑ j ∈ Finset.range (k + 2), ‖f j - g j‖ =
          ‖f (k + 1) - g (k + 1)‖ * C ^ (k + 1) +
            C * (C ^ ((k + 1) - 1) * ∑ j ∈ Finset.range (k + 1), ‖f j - g j‖) := by
        rw [Finset.sum_range_succ, show (k + 2) - 1 = k + 1 from rfl,
          show (k + 1) - 1 = k from rfl, pow_succ']
        ring
      rw [h_rhs]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left hpf (norm_nonneg _))
      · exact (norm_mul_le _ _).trans
          (mul_le_mul hg_last ih' (norm_nonneg _) hC_nn)

theorem norm_orderedProd_sub_orderedProd_le [NormedRing ℬ] [NormOneClass ℬ]
    (n : ℕ) (f g : ℕ → ℬ) {C : ℝ} (hf : ∀ k < n, ‖f k‖ ≤ C) (hg : ∀ k < n, ‖g k‖ ≤ C) :
    ‖orderedProd n f - orderedProd n g‖ ≤ C ^ (n - 1) * ∑ k ∈ Finset.range n, ‖f k - g k‖ :=
  norm_orderedProd_sub_orderedProd_le_of_norm_one_le norm_one.le n f g hf hg

private lemma real_exp_eq_tsum (r : ℝ) :
    Real.exp r = ∑' n : ℕ, (n.factorial : ℝ)⁻¹ * r ^ n := by
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum (𝕂 := ℝ)]
  refine tsum_congr fun n ↦ ?_
  rw [smul_eq_mul]

theorem norm_exp_sub_one_le [NormedRing ℬ] [NormedAlgebra ℂ ℬ] [CompleteSpace ℬ] (x : ℬ) :
    ‖NormedSpace.exp x - 1‖ ≤ ‖x‖ * Real.exp ‖x‖ := by
  have hsum : Summable (fun n : ℕ ↦ ((n.factorial : ℂ)⁻¹) • x ^ n) :=
    NormedSpace.expSeries_summable' x
  have hhas : HasSum (fun n : ℕ ↦ ((n.factorial : ℂ)⁻¹) • x ^ n) (NormedSpace.exp x) :=
    NormedSpace.exp_series_hasSum_exp' x
  have hsplit := hsum.sum_add_tsum_nat_add 1
  rw [hhas.tsum_eq, Finset.sum_range_one, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul,
    pow_zero] at hsplit
  have hsub : NormedSpace.exp x - 1 = ∑' n : ℕ, (((n + 1).factorial : ℂ)⁻¹) • x ^ (n + 1) := by
    rw [← hsplit, add_sub_cancel_left]
  have hnorm_sum : Summable (fun n : ℕ ↦ ‖(((n + 1).factorial : ℂ)⁻¹) • x ^ (n + 1)‖) :=
    (NormedSpace.norm_expSeries_summable' (𝕂 := ℂ) x).comp_injective (add_left_injective 1)
  rw [hsub]
  calc
    ‖∑' n : ℕ, (((n + 1).factorial : ℂ)⁻¹) • x ^ (n + 1)‖
        ≤ ∑' n : ℕ, ‖(((n + 1).factorial : ℂ)⁻¹) • x ^ (n + 1)‖ := norm_tsum_le_tsum_norm hnorm_sum
    _ ≤ ∑' n : ℕ, ‖x‖ * ((n.factorial : ℝ)⁻¹ * ‖x‖ ^ n) := by
      refine Summable.tsum_le_tsum (fun n ↦ ?_) hnorm_sum ?_
      · rw [norm_smul, norm_inv, Complex.norm_natCast]
        have hpow : ‖x ^ (n + 1)‖ ≤ ‖x‖ * ‖x‖ ^ n := by
          by_cases hn : n = 0
          · subst hn; simp
          · calc
              ‖x ^ (n + 1)‖ = ‖x * x ^ n‖ := by rw [pow_succ']
              _ ≤ ‖x‖ * ‖x ^ n‖ := norm_mul_le _ _
              _ ≤ ‖x‖ * ‖x‖ ^ n :=
                mul_le_mul_of_nonneg_left (norm_pow_le' _ (Nat.pos_of_ne_zero hn)) (norm_nonneg _)
        have hfac : ((n + 1).factorial : ℝ)⁻¹ ≤ (n.factorial : ℝ)⁻¹ := by
          refine inv_anti₀ (Nat.cast_pos.mpr (Nat.factorial_pos n)) ?_
          exact_mod_cast Nat.factorial_le (Nat.le_succ n)
        calc
          ((n + 1).factorial : ℝ)⁻¹ * ‖x ^ (n + 1)‖
              ≤ (n.factorial : ℝ)⁻¹ * (‖x‖ * ‖x‖ ^ n) :=
                mul_le_mul hfac hpow (norm_nonneg _) (by positivity)
          _ = ‖x‖ * ((n.factorial : ℝ)⁻¹ * ‖x‖ ^ n) := by ring
      · have hsr := (NormedSpace.norm_expSeries_summable' (𝕂 := ℝ) ‖x‖).const_smul ‖x‖
        simpa [Real.norm_of_nonneg (norm_nonneg x), smul_eq_mul] using hsr
    _ = ‖x‖ * ∑' n : ℕ, (n.factorial : ℝ)⁻¹ * ‖x‖ ^ n := tsum_mul_left
    _ = ‖x‖ * Real.exp ‖x‖ := by rw [real_exp_eq_tsum]

theorem norm_exp_sub_one_sub_le [NormedRing ℬ] [NormedAlgebra ℂ ℬ] [CompleteSpace ℬ] (x : ℬ) :
    ‖NormedSpace.exp x - 1 - x‖ ≤ ‖x‖ ^ 2 * Real.exp ‖x‖ := by
  have hsum : Summable (fun n : ℕ ↦ ((n.factorial : ℂ)⁻¹) • x ^ n) :=
    NormedSpace.expSeries_summable' x
  have hhas : HasSum (fun n : ℕ ↦ ((n.factorial : ℂ)⁻¹) • x ^ n) (NormedSpace.exp x) :=
    NormedSpace.exp_series_hasSum_exp' x
  have hsplit := hsum.sum_add_tsum_nat_add 2
  simp only [hhas.tsum_eq, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, inv_one, one_smul, pow_zero,
    pow_one] at hsplit
  have hsub : NormedSpace.exp x - 1 - x = ∑' n : ℕ, (((n + 2).factorial : ℂ)⁻¹) • x ^ (n + 2) := by
    rw [← hsplit]
    abel
  have hnorm_sum : Summable (fun n : ℕ ↦ ‖(((n + 2).factorial : ℂ)⁻¹) • x ^ (n + 2)‖) :=
    (NormedSpace.norm_expSeries_summable' (𝕂 := ℂ) x).comp_injective (add_left_injective 2)
  rw [hsub]
  calc
    ‖∑' n : ℕ, (((n + 2).factorial : ℂ)⁻¹) • x ^ (n + 2)‖
        ≤ ∑' n : ℕ, ‖(((n + 2).factorial : ℂ)⁻¹) • x ^ (n + 2)‖ := norm_tsum_le_tsum_norm hnorm_sum
    _ ≤ ∑' n : ℕ, ‖x‖ ^ 2 * ((n.factorial : ℝ)⁻¹ * ‖x‖ ^ n) := by
      refine Summable.tsum_le_tsum (fun n ↦ ?_) hnorm_sum ?_
      · rw [norm_smul, norm_inv, Complex.norm_natCast]
        have hpow : ‖x ^ (n + 2)‖ ≤ ‖x‖ ^ 2 * ‖x‖ ^ n := by
          calc
            ‖x ^ (n + 2)‖ ≤ ‖x‖ ^ (n + 2) := norm_pow_le' _ (Nat.succ_pos _)
            _ = ‖x‖ ^ 2 * ‖x‖ ^ n := by rw [pow_add, mul_comm]
        have hfac : ((n + 2).factorial : ℝ)⁻¹ ≤ (n.factorial : ℝ)⁻¹ := by
          refine inv_anti₀ (Nat.cast_pos.mpr (Nat.factorial_pos n)) ?_
          exact_mod_cast Nat.factorial_le (Nat.le_add_right n 2)
        calc
          ((n + 2).factorial : ℝ)⁻¹ * ‖x ^ (n + 2)‖
              ≤ (n.factorial : ℝ)⁻¹ * (‖x‖ ^ 2 * ‖x‖ ^ n) :=
                mul_le_mul hfac hpow (norm_nonneg _) (by positivity)
          _ = ‖x‖ ^ 2 * ((n.factorial : ℝ)⁻¹ * ‖x‖ ^ n) := by ring
      · have hsr := (NormedSpace.norm_expSeries_summable' (𝕂 := ℝ) ‖x‖).const_smul (‖x‖ ^ 2)
        simpa [Real.norm_of_nonneg (norm_nonneg x), smul_eq_mul] using hsr
    _ = ‖x‖ ^ 2 * ∑' n : ℕ, (n.factorial : ℝ)⁻¹ * ‖x‖ ^ n := tsum_mul_left
    _ = ‖x‖ ^ 2 * Real.exp ‖x‖ := by rw [real_exp_eq_tsum]

theorem tendsto_orderedProd_exp_of_cesaro_zero_of_norm_one_le [NormedRing ℬ]
    [NormedAlgebra ℂ ℬ] [CompleteSpace ℬ] (h1 : ‖(1 : ℬ)‖ ≤ 1)
    (M : ℝ) (X : ℕ → ℬ) (hX_bound : ∀ k, ‖X k‖ ≤ M)
    (hX_cesaro :
      Tendsto (fun n : ℕ ↦ ((n : ℂ)⁻¹) • ∑ k ∈ Finset.range n, X k) atTop (𝓝 0))
    (τ : ℂ) :
    Tendsto (fun N : ℕ ↦ orderedProd N (fun k ↦ NormedSpace.exp ((τ / (N : ℂ)) • X k)))
      atTop (𝓝 1) := by
  let _ := NormedAlgebra.restrictScalars ℚ ℂ ℬ
  let S : ℕ → ℬ := fun k ↦ ∑ j ∈ Finset.range k, X j
  let a : ℕ → ℝ := fun n ↦ ‖((n : ℂ)⁻¹) • S n‖
  have hM_nn : 0 ≤ M := (norm_nonneg (X 0)).trans (hX_bound 0)
  have ha_tendsto : Tendsto a atTop (𝓝 0) := by
    simpa [a, S] using hX_cesaro.norm
  have ha_cesaro : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, a (k + 1))
      atTop (𝓝 0) := by
    have hshift : Tendsto (fun k : ℕ ↦ a (k + 1)) atTop (𝓝 0) :=
      ha_tendsto.comp (tendsto_add_atTop_nat 1)
    exact Filter.Tendsto.cesaro hshift
  let K : ℝ := Real.exp (‖τ‖ * M)
  have hK_ge : 1 ≤ K := Real.one_le_exp (mul_nonneg (norm_nonneg τ) hM_nn)
  have hK_pos : 0 < K := Real.exp_pos _
  have hbound_fn : ∀ N : ℕ, 1 ≤ N →
      ‖orderedProd N (fun k ↦ NormedSpace.exp ((τ / (N : ℂ)) • X k)) - 1‖ ≤
        ‖τ‖ * K * a N + (‖τ‖ ^ 2 * M * K ^ 2) *
          ((N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, a (k + 1)) +
          ((‖τ‖ * M) ^ 2 * K ^ 2) * (N : ℝ)⁻¹ := by
    intro N hN1
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
    let h : ℂ := τ / (N : ℂ)
    let U : ℕ → ℬ := fun k ↦ NormedSpace.exp (h • X k)
    let P : ℕ → ℬ := fun k ↦ orderedProd k U
    have hA_bound : ∀ k : ℕ, ‖h • X k‖ ≤ ‖τ‖ * M / N := fun k ↦ by
      rw [norm_smul, norm_div, Complex.norm_natCast]
      calc
        ‖τ‖ / (N : ℝ) * ‖X k‖ ≤ (‖τ‖ / (N : ℝ)) * M :=
          mul_le_mul_of_nonneg_left (hX_bound k) (by positivity)
        _ = ‖τ‖ * M / N := by ring
    have hA_le_tauM : ∀ k : ℕ, ‖h • X k‖ ≤ ‖τ‖ * M := fun k ↦
      (hA_bound k).trans (div_le_self (mul_nonneg (norm_nonneg τ) hM_nn)
        (by exact_mod_cast hN1))
    have hU_bound : ∀ k : ℕ, ‖U k‖ ≤ Real.exp (‖τ‖ * M / N) := fun k ↦
      (TauCeti.norm_exp_le_exp_norm h1 (h • X k)).trans (Real.exp_le_exp.mpr (hA_bound k))
    have hP_bound : ∀ k ≤ N, ‖P k‖ ≤ K := fun k hk ↦ by
      have hk1 : ‖P k‖ ≤ (Real.exp (‖τ‖ * M / N)) ^ k :=
        norm_orderedProd_le_pow_of_norm_one_le h1 fun j _ ↦ hU_bound j
      have hpow_le : (Real.exp (‖τ‖ * M / N)) ^ k ≤ (Real.exp (‖τ‖ * M / N)) ^ N :=
        pow_le_pow_right₀ (Real.one_le_exp (by positivity)) hk
      have hpow_N : (Real.exp (‖τ‖ * M / N)) ^ N = K := by
        rw [← Real.exp_nat_mul]
        congr 1
        field_simp [hN_pos.ne']
      exact hk1.trans (hpow_le.trans_eq hpow_N)
    have hU_sub_bound : ∀ k : ℕ, ‖U k - 1‖ ≤ (‖τ‖ * M / N) * K := fun k ↦ by
      calc
        ‖U k - 1‖ ≤ ‖h • X k‖ * Real.exp ‖h • X k‖ := norm_exp_sub_one_le _
        _ ≤ (‖τ‖ * M / N) * Real.exp (‖τ‖ * M) :=
          mul_le_mul (hA_bound k) (Real.exp_le_exp.mpr (hA_le_tauM k))
            (Real.exp_pos _).le (by positivity)
    have hR_bound : ∀ k : ℕ, ‖U k - 1 - h • X k‖ ≤ (‖τ‖ * M / N) ^ 2 * K := fun k ↦ by
      calc
        ‖U k - 1 - h • X k‖ ≤ ‖h • X k‖ ^ 2 * Real.exp ‖h • X k‖ :=
          norm_exp_sub_one_sub_le _
        _ ≤ (‖τ‖ * M / N) ^ 2 * Real.exp (‖τ‖ * M) :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hA_bound k) 2)
            (Real.exp_le_exp.mpr (hA_le_tauM k)) (Real.exp_pos _).le (by positivity)
    have hP_sub : P N - 1 = (∑ k ∈ Finset.range N, (h • X k) * P k) +
        (∑ k ∈ Finset.range N, (U k - 1 - h • X k) * P k) := by
      rw [orderedProd_sub_one_eq_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      noncomm_ring
    have hS_step : ∀ k : ℕ, X k = S (k + 1) - S k := fun k ↦ by
      dsimp only [S]
      rw [Finset.sum_range_succ, add_sub_cancel_left]
    have hS0 : S 0 = 0 := by simp [S]
    have hparts : ∑ k ∈ Finset.range N, (h • X k) * P k =
        (h • S N) * P N - ∑ k ∈ Finset.range N, (h • S (k + 1)) * ((U k - 1) * P k) := by
      have hterm : ∀ k : ℕ, (h • X k) * P k =
          (h • (S (k + 1) * P (k + 1)) - h • (S k * P k)) -
            (h • S (k + 1)) * ((U k - 1) * P k) := fun k ↦ by
        have hP_step : P (k + 1) - P k = (U k - 1) * P k := by
          change U k * P k - P k = (U k - 1) * P k
          noncomm_ring
        rw [hS_step k, ← hP_step]
        simp only [smul_mul_assoc, ← smul_sub]
        congr 1
        noncomm_ring
      calc
        ∑ k ∈ Finset.range N, (h • X k) * P k
            = ∑ k ∈ Finset.range N,
                ((h • (S (k + 1) * P (k + 1)) - h • (S k * P k)) -
                  (h • S (k + 1)) * ((U k - 1) * P k)) :=
              Finset.sum_congr rfl fun k _ ↦ hterm k
        _ = (∑ k ∈ Finset.range N, (h • (S (k + 1) * P (k + 1)) - h • (S k * P k))) -
              ∑ k ∈ Finset.range N, (h • S (k + 1)) * ((U k - 1) * P k) := by
              rw [Finset.sum_sub_distrib]
        _ = (h • (S N * P N) - h • (S 0 * P 0)) -
              ∑ k ∈ Finset.range N, (h • S (k + 1)) * ((U k - 1) * P k) := by
              rw [Finset.sum_range_sub (fun k ↦ h • (S k * P k)) N]
        _ = (h • S N) * P N - ∑ k ∈ Finset.range N, (h • S (k + 1)) * ((U k - 1) * P k) := by
              rw [hS0, zero_mul, smul_zero, sub_zero, smul_mul_assoc]
    have h_head : ‖(h • S N) * P N‖ ≤ ‖τ‖ * K * a N := by
      have hhS : h • S N = τ • (((N : ℂ)⁻¹) • S N) := by
        rw [smul_smul]
        congr 1
      rw [hhS, smul_mul_assoc]
      calc
        ‖τ • ((((N : ℂ)⁻¹) • S N) * P N)‖
            = ‖τ‖ * ‖(((N : ℂ)⁻¹) • S N) * P N‖ := norm_smul _ _
        _ ≤ ‖τ‖ * (a N * ‖P N‖) :=
            mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg _)
        _ ≤ ‖τ‖ * (a N * K) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hP_bound N le_rfl)
              (norm_nonneg _)) (norm_nonneg _)
        _ = ‖τ‖ * K * a N := by ring
    have h_mid : ‖∑ k ∈ Finset.range N, (h • S (k + 1)) * ((U k - 1) * P k)‖ ≤
        (‖τ‖ ^ 2 * M * K ^ 2) * ((N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, a (k + 1)) := by
      have h_each : ∀ k ∈ Finset.range N,
          ‖(h • S (k + 1)) * ((U k - 1) * P k)‖ ≤
            (‖τ‖ ^ 2 * M * K ^ 2) * (N : ℝ)⁻¹ * a (k + 1) := by
        intro k hk
        have hkN : k < N := Finset.mem_range.mp hk
        have hk1N : k + 1 ≤ N := Nat.succ_le_of_lt hkN
        have hS_rew : h • S (k + 1) =
            (τ * (((k + 1 : ℕ) : ℂ) / (N : ℂ))) • ((((k + 1 : ℕ) : ℂ)⁻¹) • S (k + 1)) := by
          rw [smul_smul]
          have hne : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
          congr 1
          dsimp only [h]
          field_simp [hne]
        have hfac : ‖τ * (((k + 1 : ℕ) : ℂ) / (N : ℂ))‖ ≤ ‖τ‖ := by
          rw [norm_mul, norm_div, Complex.norm_natCast, Complex.norm_natCast]
          have hle1 : ((k + 1 : ℕ) : ℝ) / (N : ℝ) ≤ 1 :=
            (div_le_one hN_pos).mpr (by exact_mod_cast hk1N)
          calc
            ‖τ‖ * (((k + 1 : ℕ) : ℝ) / (N : ℝ)) ≤ ‖τ‖ * 1 :=
              mul_le_mul_of_nonneg_left hle1 (norm_nonneg _)
            _ = ‖τ‖ := mul_one _
        have h1_bound : ‖h • S (k + 1)‖ ≤ ‖τ‖ * a (k + 1) := by
          rw [hS_rew, norm_smul]
          exact mul_le_mul_of_nonneg_right hfac (norm_nonneg _)
        have h2_bound : ‖(U k - 1) * P k‖ ≤ (‖τ‖ * M / N) * K ^ 2 := by
          calc
            ‖(U k - 1) * P k‖ ≤ ‖U k - 1‖ * ‖P k‖ := norm_mul_le _ _
            _ ≤ ((‖τ‖ * M / N) * K) * K :=
                mul_le_mul (hU_sub_bound k) (hP_bound k hkN.le) (norm_nonneg _) (by positivity)
            _ = (‖τ‖ * M / N) * K ^ 2 := by ring
        calc
          ‖(h • S (k + 1)) * ((U k - 1) * P k)‖
              ≤ ‖h • S (k + 1)‖ * ‖(U k - 1) * P k‖ := norm_mul_le _ _
          _ ≤ (‖τ‖ * a (k + 1)) * ((‖τ‖ * M / N) * K ^ 2) :=
              mul_le_mul h1_bound h2_bound (norm_nonneg _) (by positivity)
          _ = (‖τ‖ ^ 2 * M * K ^ 2) * (N : ℝ)⁻¹ * a (k + 1) := by ring
      calc
        ‖∑ k ∈ Finset.range N, (h • S (k + 1)) * ((U k - 1) * P k)‖
            ≤ ∑ k ∈ Finset.range N, ‖(h • S (k + 1)) * ((U k - 1) * P k)‖ :=
              norm_sum_le _ _
        _ ≤ ∑ k ∈ Finset.range N, (‖τ‖ ^ 2 * M * K ^ 2) * (N : ℝ)⁻¹ * a (k + 1) :=
              Finset.sum_le_sum h_each
        _ = (‖τ‖ ^ 2 * M * K ^ 2) * ((N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, a (k + 1)) := by
              rw [← Finset.mul_sum]
              ring
    have h_quad : ‖∑ k ∈ Finset.range N, (U k - 1 - h • X k) * P k‖ ≤
        ((‖τ‖ * M) ^ 2 * K ^ 2) * (N : ℝ)⁻¹ := by
      have h_each : ∀ k ∈ Finset.range N,
          ‖(U k - 1 - h • X k) * P k‖ ≤ ((‖τ‖ * M / N) ^ 2 * K) * K := by
        intro k hk
        exact (norm_mul_le _ _).trans (mul_le_mul (hR_bound k)
          (hP_bound k (Finset.mem_range.mp hk).le) (norm_nonneg _) (by positivity))
      calc
        ‖∑ k ∈ Finset.range N, (U k - 1 - h • X k) * P k‖
            ≤ ∑ k ∈ Finset.range N, ‖(U k - 1 - h • X k) * P k‖ := norm_sum_le _ _
        _ ≤ ∑ _k ∈ Finset.range N, ((‖τ‖ * M / N) ^ 2 * K) * K := Finset.sum_le_sum h_each
        _ = (N : ℝ) * (((‖τ‖ * M / N) ^ 2 * K) * K) := by simp
        _ = ((‖τ‖ * M) ^ 2 * K ^ 2) * (N : ℝ)⁻¹ := by
              field_simp [hN_pos.ne']
    change ‖P N - 1‖ ≤ _
    rw [hP_sub, hparts]
    calc
      ‖((h • S N) * P N - ∑ k ∈ Finset.range N, (h • S (k + 1)) * ((U k - 1) * P k)) +
          ∑ k ∈ Finset.range N, (U k - 1 - h • X k) * P k‖
          ≤ ‖(h • S N) * P N - ∑ k ∈ Finset.range N, (h • S (k + 1)) * ((U k - 1) * P k)‖ +
            ‖∑ k ∈ Finset.range N, (U k - 1 - h • X k) * P k‖ := norm_add_le _ _
      _ ≤ (‖(h • S N) * P N‖ +
            ‖∑ k ∈ Finset.range N, (h • S (k + 1)) * ((U k - 1) * P k)‖) +
            ‖∑ k ∈ Finset.range N, (U k - 1 - h • X k) * P k‖ :=
            add_le_add (norm_sub_le _ _) le_rfl
      _ ≤ (‖τ‖ * K * a N + (‖τ‖ ^ 2 * M * K ^ 2) *
            ((N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, a (k + 1))) +
            ((‖τ‖ * M) ^ 2 * K ^ 2) * (N : ℝ)⁻¹ := by linarith
      _ = ‖τ‖ * K * a N + (‖τ‖ ^ 2 * M * K ^ 2) *
            ((N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, a (k + 1)) +
            ((‖τ‖ * M) ^ 2 * K ^ 2) * (N : ℝ)⁻¹ := by ring
  have hrhs : Tendsto (fun N : ℕ ↦ ‖τ‖ * K * a N + (‖τ‖ ^ 2 * M * K ^ 2) *
      ((N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, a (k + 1)) +
      ((‖τ‖ * M) ^ 2 * K ^ 2) * (N : ℝ)⁻¹) atTop (𝓝 0) := by
    have h1' := ha_tendsto.const_mul (‖τ‖ * K)
    have h2' := ha_cesaro.const_mul (‖τ‖ ^ 2 * M * K ^ 2)
    have h3' := tendsto_inv_atTop_nhds_zero_nat.const_mul ((‖τ‖ * M) ^ 2 * K ^ 2)
    simpa using (h1'.add h2').add h3'
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hrhs
  filter_upwards [eventually_ge_atTop 1] with N hN1
  exact hbound_fn N hN1

/-- If generators `X k` are uniformly bounded and Cesàro-average to zero, the time-ordered product
`orderedProd N (fun k ↦ exp ((τ / N) • X k))` converges in norm to `1` as `N → ∞`. -/
theorem tendsto_orderedProd_exp_of_cesaro_zero [NormedRing ℬ] [NormedAlgebra ℂ ℬ]
    [CompleteSpace ℬ] [NormOneClass ℬ] (M : ℝ) (X : ℕ → ℬ) (hX_bound : ∀ k, ‖X k‖ ≤ M)
    (hX_cesaro :
      Tendsto (fun n : ℕ ↦ ((n : ℂ)⁻¹) • ∑ k ∈ Finset.range n, X k) atTop (𝓝 0))
    (τ : ℂ) :
    Tendsto (fun N : ℕ ↦ orderedProd N (fun k ↦ NormedSpace.exp ((τ / (N : ℂ)) • X k)))
      atTop (𝓝 1) :=
  tendsto_orderedProd_exp_of_cesaro_zero_of_norm_one_le norm_one.le M X hX_bound hX_cesaro τ

end OrderedProd

end Papers.arxiv_2307_02059
