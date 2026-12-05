module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: M. M. Chernyavskij, A. V. Lebedev, and
Yu. V. Trubnikov, "Hadamard and Vandermonde determinants and
Bernoulli-Euler-Lagrange-Aitken-Nikiporets type numerical method for roots of polynomials",
arXiv:2303.13142 (v1), https://arxiv.org/abs/2303.13142v1. Original paper copyright (c) 2023 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv_2303_13142/README.md.
-/

public import Papers.arxiv_2303_13142.LogDerivSeries
public import Papers.arxiv_2303_13142.Vandermonde

/-!
# Multi-Frequency Unit-Circle Non-Convergence and Exact Hadamard Ratio Criteria

This module develops the exponential-sum ratio non-convergence engine and exact grouped-weight
convergence criteria for consecutive Taylor and Laurent Hadamard determinant ratios:
1. **Multi-frequency unit-circle ratio non-convergence**: bounded sequences of the form
   `k ↦ (∑ i, c i * u i ^ k) + E k` with `2 ≤ Fintype.card ι`, distinct unit-modulus frequencies
   `u i`, nonzero weights `c i`, and `E k → 0` admit no guarded consecutive ratio limit.
2. **Euler's benchmark polynomial `X ^ 2 - 1`**: explicit Taylor coefficients and order-`1` Taylor
   Hadamard determinants `(-1) ^ k - 1`, together with ratio non-convergence.
3. **Grouped root-product weights and exact ratio-convergence criteria**: `rootProductWeight`,
   `survivingRootProducts`, grouped exponential-sum expansions for `laurentHadamardDet` and
   `taylorHadamardDet`, and sharp `↔` criteria characterizing when consecutive ratios converge.
4. **Duality and order-embedding bounds**: reciprocal-reversal transformation of
   `rootProductWeight` and coordinate gap inequalities for order embeddings `Fin r ↪o Fin p`.

## Main declarations

* Unit-circle non-convergence:
  `Papers.arxiv_2303_13142.not_exists_hasRatioTendsto_succ_sum_unitCircle`,
  `Papers.arxiv_2303_13142.not_exists_hasRatioTendsto_sum_unitCircle`.
* Euler's benchmark `X ^ 2 - 1`:
  `Papers.arxiv_2303_13142.logDerivTaylorCoeff_X_sq_sub_one`,
  `Papers.arxiv_2303_13142.taylorHadamardDet_X_sq_sub_one_one`,
  `Papers.arxiv_2303_13142.not_exists_hasRatioTendsto_X_sq_sub_one`.
* Grouped weights and surviving products:
  `Papers.arxiv_2303_13142.rootProductWeight`,
  `Papers.arxiv_2303_13142.rootProductWeight_def`,
  `Papers.arxiv_2303_13142.survivingRootProducts`,
  `Papers.arxiv_2303_13142.survivingRootProducts_def`,
  `Papers.arxiv_2303_13142.mem_survivingRootProducts_iff`,
  `Papers.arxiv_2303_13142.exists_emb_of_mem_survivingRootProducts`,
  `Papers.arxiv_2303_13142.ne_zero_of_mem_survivingRootProducts`.
* Grouped Hadamard expansions and exact `↔` criteria:
  `HasDistinctRootFactorization.laurentHadamardDet_eq_sum_survivingRootProducts`,
  `HasDistinctRootFactorization.taylorHadamardDet_eq_sum_survivingRootProducts`,
  `Papers.arxiv_2303_13142.hasRatioTendsto_laurentHadamardDet_of_unique_max`,
  `Papers.arxiv_2303_13142.exists_hasRatioTendsto_laurentHadamardDet_iff`,
  `Papers.arxiv_2303_13142.hasRatioTendsto_taylorHadamardDet_of_unique_min`,
  `Papers.arxiv_2303_13142.exists_hasRatioTendsto_taylorHadamardDet_iff`.
* Duality and order-embedding bounds:
  `Papers.arxiv_2303_13142.rootProductWeight_inv_comp_revPerm`,
  `Papers.arxiv_2303_13142.dual_norm_monotone`,
  `Papers.arxiv_2303_13142.orderEmb_val_sub_le`,
  `Papers.arxiv_2303_13142.orderEmb_val_ge`,
  `Papers.arxiv_2303_13142.orderEmb_val_le_sub_add`.

## Source correspondence (`arXiv:2303.13142v1`, `main.tex`)

* `\ref{t-3}` & `\eqref{e-t3-1}`–`\eqref{e-t3-5}` (`main.tex:522-600`):
  `not_exists_hasRatioTendsto_sum_unitCircle`,
  `exists_hasRatioTendsto_taylorHadamardDet_iff`.
* `P(z) = z^2 - 1` (`main.tex:603-607`):
  `logDerivTaylorCoeff_X_sq_sub_one`,
  `taylorHadamardDet_X_sq_sub_one_one`,
  `not_exists_hasRatioTendsto_X_sq_sub_one`.
* `\ref{t-3'}` (`main.tex:855-860`):
  `not_exists_hasRatioTendsto_succ_sum_unitCircle`,
  `exists_hasRatioTendsto_laurentHadamardDet_iff`.

## Formalization notes

None in this module; see `Papers/arxiv_2303_13142/TiedModuli.lean` and
`Papers/arxiv_2303_13142/TiedModuliCounterexamples.lean` for the sharp tied-moduli regimes and
degree-`9` counterexamples to `\ref{t-3}` and `\ref{t-3'}`.
-/

public section

namespace Papers.arxiv_2303_13142

open Filter Polynomial
open scoped Topology

/-! ### 1. Multi-frequency unit-circle ratio non-convergence engine -/

private theorem tendsto_finset_sum_zero {α : Type*} (s : Finset α) {f : α → ℕ → ℂ}
    (hf : ∀ x ∈ s, Tendsto (f x) atTop (𝓝 0)) :
    Tendsto (fun k : ℕ ↦ ∑ x ∈ s, f x k) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with | empty => simp | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    simpa using (hf a (Finset.mem_insert_self a s)).add
      (ih fun x hx ↦ hf x (Finset.mem_insert_of_mem hx))

private theorem eventually_norm_sum_unitCircle_le {ι : Type*} [Fintype ι] {u : ι → ℂ}
    (hu_norm : ∀ i, ‖u i‖ = 1) (c : ι → ℂ) {E : ℕ → ℂ} (hE : Tendsto E atTop (𝓝 0)) :
    ∀ᶠ k : ℕ in atTop, ‖(∑ i : ι, c i * u i ^ k) + E k‖ ≤ (∑ i : ι, ‖c i‖) + 1 := by
  filter_upwards [(tendsto_order.mp (by simpa using hE.norm :
      Tendsto (fun k ↦ ‖E k‖) atTop (𝓝 0))).2 1 zero_lt_one] with k hk
  calc ‖(∑ i : ι, c i * u i ^ k) + E k‖ ≤ (∑ i : ι, ‖c i * u i ^ k‖) + 1 :=
        (norm_add_le _ _).trans (add_le_add (norm_sum_le _ _) hk.le)
    _ = (∑ i : ι, ‖c i‖) + 1 := by
        congr 1; exact Finset.sum_congr rfl fun i _ ↦ by simp [hu_norm i]

private theorem eq_zero_of_tendsto_sum_mul_pow_unitCircle {ι : Type*} [Fintype ι]
    {u : ι → ℂ} (hu_inj : Function.Injective u) (hu_norm : ∀ i, ‖u i‖ = 1)
    {c : ι → ℂ} (hlim : Tendsto (fun k : ℕ ↦ ∑ i : ι, c i * u i ^ k) atTop (𝓝 0)) :
    ∀ i : ι, c i = 0 := by
  classical
  intro i₀
  let Q : Polynomial ℂ := ∏ j ∈ Finset.univ.erase i₀, (X - C (u j))
  have hQ0 : ∀ i ≠ i₀, Q.eval (u i) = 0 := fun i hi ↦ by
    rw [Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩) (by simp)
  have hQne : Q.eval (u i₀) ≠ 0 := by
    rw [Polynomial.eval_prod]; refine Finset.prod_ne_zero_iff.mpr fun j hj ↦ ?_
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    exact sub_ne_zero.mpr fun heq ↦ (Finset.mem_erase.mp hj).1 (hu_inj heq).symm
  have hident : ∀ k : ℕ, (∑ t ∈ Finset.range (Q.natDegree + 1),
      Q.coeff t * ∑ i : ι, c i * u i ^ (k + t)) = c i₀ * u i₀ ^ k * Q.eval (u i₀) := fun k ↦ by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    calc (∑ i : ι, ∑ t ∈ Finset.range (Q.natDegree + 1), Q.coeff t * (c i * u i ^ (k + t)))
        = ∑ i : ι, c i * u i ^ k * Q.eval (u i) := Finset.sum_congr rfl fun i _ ↦ by
            rw [Polynomial.eval_eq_sum_range, Finset.mul_sum]
            exact Finset.sum_congr rfl fun t _ ↦ by rw [pow_add]; ring
      _ = c i₀ * u i₀ ^ k * Q.eval (u i₀) := Finset.sum_eq_single i₀
            (fun i _ hi ↦ by rw [hQ0 i hi, mul_zero]) (fun h ↦ (h (Finset.mem_univ i₀)).elim)
  have hcomb := tendsto_finset_sum_zero (Finset.range (Q.natDegree + 1)) fun t _ ↦ by
    simpa using (hlim.comp (tendsto_add_atTop_nat t)).const_mul (Q.coeff t)
  have hnorm_lim : Tendsto (fun _ : ℕ ↦ ‖c i₀‖ * ‖Q.eval (u i₀)‖) atTop (𝓝 0) := by
    have h1 := hcomb.norm; rw [norm_zero] at h1; exact h1.congr fun k ↦ by
      rw [hident k, norm_mul, norm_mul, norm_pow, hu_norm i₀, one_pow, mul_one]
  exact norm_eq_zero.mp ((mul_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds
    hnorm_lim)).resolve_right (norm_ne_zero_iff.mpr hQne))

/-- A sequence `k ↦ (∑ i, c i * u i ^ k) + E k` with `2 ≤ Fintype.card ι`, distinct unit
frequencies `u i`, nonzero `c i`, and `E k → 0` has no guarded forward-ratio limit. -/
theorem not_exists_hasRatioTendsto_succ_sum_unitCircle {ι : Type*} [Fintype ι]
    (hcard : 2 ≤ Fintype.card ι) {u : ι → ℂ} (hu_inj : Function.Injective u)
    (hu_norm : ∀ i, ‖u i‖ = 1) {c : ι → ℂ} (hc : ∀ i, c i ≠ 0) {E : ℕ → ℂ}
    (hE : Tendsto E atTop (𝓝 0)) :
    ¬ ∃ L : ℂ, HasRatioTendsto (fun k ↦ (∑ i : ι, c i * u i ^ (k + 1)) + E (k + 1))
      (fun k ↦ (∑ i : ι, c i * u i ^ k) + E k) L := by
  rintro ⟨L, hL⟩
  let F : ℕ → ℂ := fun k ↦ (∑ i : ι, c i * u i ^ k) + E k
  let M : ℝ := (∑ i : ι, ‖c i‖) + 1
  have hdiff_F : Tendsto (fun k ↦ F (k + 1) - L * F k) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      (by simpa using ((tendsto_sub_nhds_zero_iff.mpr hL.tendsto).norm).const_mul M)
    filter_upwards [hL.eventually_ne_zero, eventually_norm_sum_unitCircle_le hu_norm c hE]
      with k hk_ne hk_le
    rw [show F (k + 1) - L * F k = F k * (F (k + 1) / F k - L) by dsimp [F]; field_simp [hk_ne],
      norm_mul]
    exact mul_le_mul_of_nonneg_right hk_le (norm_nonneg _)
  have hsum_lim : Tendsto (fun k : ℕ ↦ ∑ i : ι, (c i * (u i - L)) * u i ^ k) atTop (𝓝 0) := by
    have hsub := hdiff_F.sub (by simpa using
      (hE.comp (tendsto_add_atTop_nat 1)).sub (hE.const_mul L))
    rw [sub_zero] at hsub; refine hsub.congr fun k ↦ ?_; dsimp only [F]
    have h1 : (∑ i : ι, c i * u i ^ (k + 1)) - L * (∑ i : ι, c i * u i ^ k) =
        ∑ i : ι, (c i * (u i - L)) * u i ^ k := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [pow_succ]; ring
    linear_combination h1
  have hcoeff := eq_zero_of_tendsto_sum_mul_pow_unitCircle hu_inj hu_norm hsum_lim
  obtain ⟨i₁, i₂, hne⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card ι)
  have hu_eq : ∀ i : ι, u i = L := fun i ↦
    sub_eq_zero.mp ((mul_eq_zero.mp (hcoeff i)).resolve_left (hc i))
  exact hne (hu_inj (by rw [hu_eq i₁, hu_eq i₂]))

/-- A sequence `k ↦ (∑ i, c i * u i ^ k) + E k` with `2 ≤ Fintype.card ι`, distinct unit
frequencies `u i`, nonzero `c i`, and `E k → 0` has no guarded backward-ratio limit. -/
theorem not_exists_hasRatioTendsto_sum_unitCircle {ι : Type*} [Fintype ι]
    (hcard : 2 ≤ Fintype.card ι) {u : ι → ℂ} (hu_inj : Function.Injective u)
    (hu_norm : ∀ i, ‖u i‖ = 1) {c : ι → ℂ} (hc : ∀ i, c i ≠ 0) {E : ℕ → ℂ}
    (hE : Tendsto E atTop (𝓝 0)) :
    ¬ ∃ L : ℂ, HasRatioTendsto (fun k ↦ (∑ i : ι, c i * u i ^ k) + E k)
      (fun k ↦ (∑ i : ι, c i * u i ^ (k + 1)) + E (k + 1)) L := by
  rintro ⟨L, hL⟩
  let F : ℕ → ℂ := fun k ↦ (∑ i : ι, c i * u i ^ k) + E k
  let M : ℝ := (∑ i : ι, ‖c i‖) + 1
  have hL_ne : L ≠ 0 := fun hL0 ↦ by
    have hhalf : ∀ᶠ k in atTop, ‖F k / F (k + 1)‖ ≤ 1 / 2 :=
      (tendsto_order.mp (by simpa [hL0] using hL.tendsto.norm)).2 (1 / 2) (by norm_num) |>.mono
        fun _ hk ↦ hk.le
    obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp
      (hL.eventually_ne_zero.and (hhalf.and (eventually_norm_sum_unitCircle_le hu_norm c hE)))
    have hstep : ∀ k ≥ K₀, 2 * ‖F k‖ ≤ ‖F (k + 1)‖ := fun k hk ↦ by
      obtain ⟨hne, hle, _⟩ := hK₀ k hk
      rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr hne)] at hle; linarith
    have hpow : ∀ n : ℕ, (2 : ℝ) ^ n * ‖F (K₀ + 1)‖ ≤ ‖F (K₀ + 1 + n)‖ := fun n ↦ by
      induction n with | zero => simp | succ n ih =>
        have hs := hstep (K₀ + 1 + n) (by omega)
        linarith [show (2 : ℝ) ^ (n + 1) * ‖F (K₀ + 1)‖ = 2 * ((2 : ℝ) ^ n * ‖F (K₀ + 1)‖) by ring,
          show ‖F (K₀ + 1 + n + 1)‖ = ‖F (K₀ + 1 + (n + 1))‖ by simp [Nat.add_assoc]]
    have hunb := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).atTop_mul_const
      (norm_pos_iff.mpr (hK₀ K₀ le_rfl).1)
    obtain ⟨n, hn⟩ := (hunb.eventually_gt_atTop M).exists
    linarith [hpow n, (hK₀ (K₀ + 1 + n) (by omega)).2.2]
  have hFk_ne : ∀ᶠ k in atTop, F k ≠ 0 := by
    filter_upwards [hL.tendsto.eventually_ne hL_ne] with k hk h0
    dsimp only [F] at h0; exact hk (by rw [h0, zero_div])
  refine not_exists_hasRatioTendsto_succ_sum_unitCircle hcard hu_inj hu_norm hc hE ⟨L⁻¹, ?_⟩
  rw [hasRatioTendsto_iff]; refine ⟨hFk_ne, (hL.tendsto.inv₀ hL_ne).congr' ?_⟩
  filter_upwards [hFk_ne, hL.eventually_ne_zero] with k _ _; rw [inv_div]

/-! ### 2. Euler's benchmark example `P(X) = X ^ 2 - 1` -/

private theorem hasDistinctRootFactorization_X_sq_sub_one :
    HasDistinctRootFactorization (X ^ 2 - 1 : ℂ[X]) (![1, -1]) (![1, 1]) := by
  have hpoly : (X ^ 2 - 1 : ℂ[X]) = (X - C 1) * (X - C (-1)) := by simp; ring
  have hmonic : (X ^ 2 - 1 : ℂ[X]).Monic := hpoly ▸ (monic_X_sub_C 1).mul (monic_X_sub_C (-1))
  rw [hasDistinctRootFactorization_iff]
  refine ⟨by rw [hmonic.leadingCoeff]; exact one_ne_zero, fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all <;> norm_num at hij,
    fun j ↦ by fin_cases j <;> norm_num, fun j ↦ by fin_cases j <;> decide,
    by rw [hmonic.leadingCoeff, map_one, one_mul, Fin.prod_univ_two]; simpa using hpoly⟩

/-- The `k`-th Taylor coefficient at `0` of the log derivative of `X ^ 2 - 1` is `(-1)^k - 1`. -/
theorem logDerivTaylorCoeff_X_sq_sub_one (k : ℕ) :
    logDerivTaylorCoeff (X ^ 2 - 1 : ℂ[X]) k = (-1 : ℂ) ^ k - 1 := by
  rw [hasDistinctRootFactorization_X_sq_sub_one.logDerivTaylorCoeff_eq k, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Nat.cast_one,
    one_pow, div_one]
  have hsq : ((-1 : ℂ) ^ k) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  rw [show (1 : ℂ) / (-1 : ℂ) ^ (k + 1) = -((-1 : ℂ) ^ k) by
    rw [pow_succ, div_eq_iff (mul_ne_zero (pow_ne_zero k (by norm_num)) (by norm_num))]
    linear_combination -hsq]; ring

/-- Order-`1` Taylor Hadamard determinant of `X ^ 2 - 1 : ℂ[X]`: `H_{k,1} = (-1) ^ k - 1`. -/
theorem taylorHadamardDet_X_sq_sub_one_one (k : ℕ) :
    taylorHadamardDet (X ^ 2 - 1 : ℂ[X]) k 1 = (-1 : ℂ) ^ k - 1 :=
  (taylorHadamardDet_one _ k).trans (logDerivTaylorCoeff_X_sq_sub_one k)

/-- For `X ^ 2 - 1 : ℂ[X]`, `H_{k,1} / H_{k+1,1}` has no guarded limit as `k → ∞`. -/
theorem not_exists_hasRatioTendsto_X_sq_sub_one :
    ¬ ∃ L : ℂ, HasRatioTendsto (fun k ↦ taylorHadamardDet (X ^ 2 - 1 : ℂ[X]) k 1)
      (fun k ↦ taylorHadamardDet (X ^ 2 - 1 : ℂ[X]) (k + 1) 1) L := by
  rintro ⟨L, hL⟩; obtain ⟨N, hN⟩ := eventually_atTop.mp hL.eventually_ne_zero
  exact hN (2 * N + 1) (by omega) <| by
    rw [taylorHadamardDet_X_sq_sub_one_one, show (2 * N + 1) + 1 = 2 * (N + 1) by omega,
      pow_mul, neg_one_sq, one_pow, sub_self]

/-! ### 3. Grouped root-product weights and exact ratio-convergence criteria -/

/-- Grouped Sylvester–Vandermonde weight of `W : ℂ` for root tuple `z : Fin p → ℂ` and
multiplicity tuple `m : Fin p → ℕ`, summing `(∏ i, m (J i)) * vandermondeDet (z ∘ J) ^ 2` over
`J : Fin r ↪o Fin p` with `∏ i, z (J i) = W`. -/
noncomputable def rootProductWeight {p : ℕ} (z : Fin p → ℂ) (m : Fin p → ℕ) (r : ℕ) (W : ℂ) : ℂ :=
  ∑ J : Fin r ↪o Fin p with (∏ i : Fin r, z (J i)) = W,
    (∏ i : Fin r, (m (J i) : ℂ)) * vandermondeDet (z ∘ J) ^ 2

/-- Definitional equation for `Papers.arxiv_2303_13142.rootProductWeight`. -/
theorem rootProductWeight_def {p : ℕ} (z : Fin p → ℂ) (m : Fin p → ℕ) (r : ℕ) (W : ℂ) :
    rootProductWeight z m r W = ∑ J : Fin r ↪o Fin p with (∏ i : Fin r, z (J i)) = W,
        (∏ i : Fin r, (m (J i) : ℂ)) * vandermondeDet (z ∘ J) ^ 2 := by rfl

/-- The finite set of `r`-fold root products `W = ∏ i, z (J i)` whose `rootProductWeight` is
nonzero. -/
noncomputable def survivingRootProducts {p : ℕ} (z : Fin p → ℂ) (m : Fin p → ℕ) (r : ℕ) :
    Finset ℂ := ((Finset.univ : Finset (Fin r ↪o Fin p)).image
      fun J ↦ ∏ i : Fin r, z (J i)).filter fun W ↦ rootProductWeight z m r W ≠ 0

/-- Definitional equation for `Papers.arxiv_2303_13142.survivingRootProducts`. -/
theorem survivingRootProducts_def {p : ℕ} (z : Fin p → ℂ) (m : Fin p → ℕ) (r : ℕ) :
    survivingRootProducts z m r = ((Finset.univ : Finset (Fin r ↪o Fin p)).image
      fun J ↦ ∏ i : Fin r, z (J i)).filter fun W ↦ rootProductWeight z m r W ≠ 0 := by rfl

/-- A complex number `W` belongs to `survivingRootProducts z m r` if and only if its grouped
Sylvester–Vandermonde weight `rootProductWeight z m r W` is nonzero. -/
@[simp, grind =]
theorem mem_survivingRootProducts_iff {p : ℕ} {z : Fin p → ℂ} {m : Fin p → ℕ} {r : ℕ}
    {W : ℂ} : W ∈ survivingRootProducts z m r ↔ rootProductWeight z m r W ≠ 0 := by
  rw [survivingRootProducts_def, Finset.mem_filter]; refine ⟨fun h ↦ h.2, fun hne ↦ ⟨?_, hne⟩⟩
  obtain ⟨J, hJ⟩ := Finset.nonempty_of_sum_ne_zero (by rwa [rootProductWeight_def] at hne)
  exact Finset.mem_image.mpr ⟨J, Finset.mem_univ J, (Finset.mem_filter.mp hJ).2⟩

/-- Every element `W ∈ survivingRootProducts z m r` is realized as `∏ i, z (J i)` for some
strictly increasing `r`-tuple `J : Fin r ↪o Fin p`. -/
theorem exists_emb_of_mem_survivingRootProducts {p : ℕ} {z : Fin p → ℂ} {m : Fin p → ℕ}
    {r : ℕ} {W : ℂ} (hW : W ∈ survivingRootProducts z m r) :
    ∃ J : Fin r ↪o Fin p, (∏ i : Fin r, z (J i)) = W := by
  rw [survivingRootProducts_def, Finset.mem_filter, Finset.mem_image] at hW
  exact ⟨hW.1.choose, hW.1.choose_spec.2⟩

/-- When all entries `z j` are nonzero, every element of `survivingRootProducts z m r` is
nonzero. -/
theorem ne_zero_of_mem_survivingRootProducts {p : ℕ} {z : Fin p → ℂ} (hz : ∀ j, z j ≠ 0)
    {m : Fin p → ℕ} {r : ℕ} {W : ℂ} (hW : W ∈ survivingRootProducts z m r) : W ≠ 0 :=
  (exists_emb_of_mem_survivingRootProducts hW).elim fun J hJ ↦
    hJ ▸ Finset.prod_ne_zero_iff.mpr fun i _ ↦ hz (J i)

/-- Grouped exponential-sum formula for `laurentHadamardDet P k r` over
`survivingRootProducts`. -/
theorem HasDistinctRootFactorization.laurentHadamardDet_eq_sum_survivingRootProducts
    {P : ℂ[X]} {p : ℕ} {z : Fin p → ℂ} {m : Fin p → ℕ}
    (h : HasDistinctRootFactorization P z m) (k r : ℕ) :
    laurentHadamardDet P k r =
      ∑ W ∈ survivingRootProducts z m r, rootProductWeight z m r W * W ^ k := by
  have hseq : logDerivLaurentCoeff P = fun n ↦ ∑ j : Fin p, (m j : ℂ) * (z j) ^ n := by
    ext n; exact h.logDerivLaurentCoeff_eq n
  rw [laurentHadamardDet_def, hseq, hankelDet_sum_mul_pow]
  let img := (Finset.univ : Finset (Fin r ↪o Fin p)).image fun J ↦ ∏ i : Fin r, z (J i)
  rw [← Finset.sum_fiberwise_of_maps_to (t := img)
    (g := fun J : Fin r ↪o Fin p ↦ ∏ i : Fin r, z (J i))
    (fun J _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ J))]
  have hfib : ∀ W ∈ img, (∑ J ∈ Finset.univ.filter
      (fun J : Fin r ↪o Fin p ↦ (∏ i : Fin r, z (J i)) = W), (∏ i : Fin r, (m (J i) : ℂ)) *
        (∏ i : Fin r, z (J i)) ^ k * vandermondeDet (z ∘ J) ^ 2) =
      rootProductWeight z m r W * W ^ k := fun W _ ↦ by
    rw [rootProductWeight_def, Finset.sum_mul]
    exact Finset.sum_congr rfl fun J hJ ↦ by rw [(Finset.mem_filter.mp hJ).2]; ring
  rw [Finset.sum_congr rfl hfib, survivingRootProducts_def,
    ← Finset.sum_filter_of_ne (p := fun W ↦ rootProductWeight z m r W ≠ 0)
      (fun W _ hne hw0 ↦ hne (by rw [hw0, zero_mul]))]

/-- Grouped exponential-sum formula for `taylorHadamardDet P k r` over
`survivingRootProducts`. -/
theorem HasDistinctRootFactorization.taylorHadamardDet_eq_sum_survivingRootProducts
    {P : ℂ[X]} {p : ℕ} {z : Fin p → ℂ} {m : Fin p → ℕ}
    (h : HasDistinctRootFactorization P z m) (k r : ℕ) :
    taylorHadamardDet P k r = (-1 : ℂ) ^ r * ∑ W ∈ survivingRootProducts z m r,
        (rootProductWeight z m r W / W ^ (2 * r - 1)) * (W⁻¹) ^ k := by
  have hseq : logDerivTaylorCoeff P =
      fun n ↦ ∑ j : Fin p, (-(m j : ℂ) / z j) * ((z j)⁻¹) ^ n := by
    ext n; rw [h.logDerivTaylorCoeff_eq n, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [inv_pow, pow_succ']; ring
  rw [taylorHadamardDet_def, hseq, hankelDet_sum_mul_pow]
  let img := (Finset.univ : Finset (Fin r ↪o Fin p)).image fun J ↦ ∏ i : Fin r, z (J i)
  have hterm : ∀ J : Fin r ↪o Fin p, (∏ i : Fin r, -(m (J i) : ℂ) / z (J i)) *
      (∏ i : Fin r, (z (J i))⁻¹) ^ k * vandermondeDet ((fun j ↦ (z j)⁻¹) ∘ J) ^ 2 =
      (-1 : ℂ) ^ r * (((∏ i : Fin r, (m (J i) : ℂ)) * vandermondeDet (z ∘ J) ^ 2 /
        (∏ i : Fin r, z (J i)) ^ (2 * r - 1)) * ((∏ i : Fin r, z (J i))⁻¹) ^ k) := fun J ↦ by
    have hvand := vandermondeDet_inv_sq (z ∘ J) (fun i ↦ h.root_ne_zero (J i))
    have hwprod : (∏ i : Fin r, -(m (J i) : ℂ) / z (J i)) =
        (-1 : ℂ) ^ r * (∏ i : Fin r, (m (J i) : ℂ)) * (∏ i : Fin r, z (J i))⁻¹ := by
      rw [Finset.prod_congr rfl (fun _ _ ↦ by ring : ∀ i ∈ Finset.univ,
        -(m (J i) : ℂ) / z (J i) = (-1 : ℂ) * (m (J i) : ℂ) * (z (J i))⁻¹), Finset.prod_mul_distrib,
        Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin, Finset.prod_inv_distrib]
    have hpow : (∏ i : Fin r, z (J i))⁻¹ * ((∏ i : Fin r, z (J i)) ^ (2 * (r - 1)))⁻¹ =
        ((∏ i : Fin r, z (J i)) ^ (2 * r - 1))⁻¹ := by
      rcases Nat.eq_zero_or_pos r with rfl | hr0; · simp
      · rw [← mul_inv, ← pow_succ', show 2 * (r - 1) + 1 = 2 * r - 1 by omega]
    rw [show vandermondeDet ((fun j ↦ (z j)⁻¹) ∘ J) ^ 2 = ((∏ i : Fin r, z (J i)) ^
      (2 * (r - 1)))⁻¹ * vandermondeDet (z ∘ J) ^ 2 from hvand, hwprod,
      Finset.prod_inv_distrib, div_eq_mul_inv]
    linear_combination (-1 : ℂ) ^ r * (∏ i : Fin r, (m (J i) : ℂ)) *
      vandermondeDet (z ∘ J) ^ 2 * ((∏ i : Fin r, z (J i))⁻¹) ^ k * hpow
  simp_rw [hterm, ← Finset.mul_sum]; congr 1; rw [← Finset.sum_fiberwise_of_maps_to (t := img)
    (g := fun J : Fin r ↪o Fin p ↦ ∏ i : Fin r, z (J i))
    (fun J _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ J))]
  have hfib : ∀ W ∈ img, (∑ J ∈ Finset.univ.filter
      (fun J : Fin r ↪o Fin p ↦ (∏ i : Fin r, z (J i)) = W), ((∏ i : Fin r, (m (J i) : ℂ)) *
        vandermondeDet (z ∘ J) ^ 2 / (∏ i : Fin r, z (J i)) ^ (2 * r - 1)) *
        ((∏ i : Fin r, z (J i))⁻¹) ^ k) =
      (rootProductWeight z m r W / W ^ (2 * r - 1)) * (W⁻¹) ^ k := fun W _ ↦ by
    rw [rootProductWeight_def, Finset.sum_div, Finset.sum_mul]
    exact Finset.sum_congr rfl fun J hJ ↦ by rw [(Finset.mem_filter.mp hJ).2]
  rw [Finset.sum_congr rfl hfib, survivingRootProducts_def,
    ← Finset.sum_filter_of_ne (p := fun W ↦ rootProductWeight z m r W ≠ 0)
      (fun W _ hne hw0 ↦ hne (by rw [hw0, zero_div, zero_mul]))]

section ExponentialSumRatio

private theorem tendsto_pow_zero_of_norm_lt_one {w : ℂ} (hw : ‖w‖ < 1) :
    Tendsto (fun k : ℕ ↦ w ^ k) atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr
  (by simpa only [norm_pow] using tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg w) hw)

private theorem hasRatioTendsto_sum_mul_pow_of_unique_max {S : Finset ℂ} {a : ℂ → ℂ}
    (hξ0 : ∀ ξ ∈ S, ξ ≠ 0) (ha : ∀ ξ ∈ S, a ξ ≠ 0) {ξ₀ : ℂ} (hξ₀ : ξ₀ ∈ S)
    (hmax : ∀ ξ ∈ S, ξ ≠ ξ₀ → ‖ξ‖ < ‖ξ₀‖) :
    HasRatioTendsto (fun k ↦ ∑ ξ ∈ S, a ξ * ξ ^ (k + 1))
        (fun k ↦ ∑ ξ ∈ S, a ξ * ξ ^ k) ξ₀ ∧
      HasRatioTendsto (fun k ↦ ∑ ξ ∈ S, a ξ * ξ ^ k)
        (fun k ↦ ∑ ξ ∈ S, a ξ * ξ ^ (k + 1)) ξ₀⁻¹ := by
  classical
  have hξ₀_ne := hξ0 ξ₀ hξ₀; have ha₀_ne := ha ξ₀ hξ₀
  let R : ℕ → ℂ := fun k ↦ 1 + ∑ ξ ∈ S.erase ξ₀, (a ξ / a ξ₀) * (ξ / ξ₀) ^ k
  have hsum_eq : ∀ k : ℕ, (∑ ξ ∈ S, a ξ * ξ ^ k) = a ξ₀ * ξ₀ ^ k * R k := fun k ↦ by
    rw [← Finset.add_sum_erase S (fun ξ ↦ a ξ * ξ ^ k) hξ₀]
    dsimp only [R]; rw [mul_add, mul_one, Finset.mul_sum]; congr 1
    exact Finset.sum_congr rfl fun ξ _ ↦ by
      rw [div_pow]; have hpow_ne := pow_ne_zero k hξ₀_ne; field_simp [ha₀_ne, hpow_ne]
  have hR_lim : Tendsto R atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add (tendsto_finset_sum_zero (S.erase ξ₀) fun ξ hξ ↦ by
      have hlt : ‖ξ / ξ₀‖ < 1 := by
        rw [norm_div, div_lt_one (norm_pos_iff.mpr hξ₀_ne)]
        exact hmax ξ (Finset.mem_erase.mp hξ).2 (Finset.mem_erase.mp hξ).1
      simpa using (tendsto_pow_zero_of_norm_lt_one hlt).const_mul (a ξ / a ξ₀))
  have hR_ne := hR_lim.eventually_ne one_ne_zero
  have hf_ne : ∀ᶠ k in atTop, (∑ ξ ∈ S, a ξ * ξ ^ k) ≠ 0 := hR_ne.mono fun k hk ↦ by
    rw [hsum_eq k]; exact mul_ne_zero (mul_ne_zero ha₀_ne (pow_ne_zero k hξ₀_ne)) hk
  have hR_succ := hR_lim.comp (tendsto_add_atTop_nat 1)
  refine ⟨(hasRatioTendsto_iff _ _ _).mpr ⟨hf_ne, ?_⟩,
    (hasRatioTendsto_iff _ _ _).mpr ⟨(tendsto_add_atTop_nat 1).eventually hf_ne, ?_⟩⟩
  · have hlim : Tendsto (fun k ↦ ξ₀ * (R (k + 1) / R k)) atTop (𝓝 ξ₀) := by
      simpa using (tendsto_const_nhds (x := ξ₀)).mul (hR_succ.div hR_lim one_ne_zero)
    refine hlim.congr' ?_; filter_upwards [hR_ne] with k hk
    rw [hsum_eq (k + 1), hsum_eq k, pow_succ]
    have hpow_ne := pow_ne_zero k hξ₀_ne; field_simp [ha₀_ne, hpow_ne, hk]
  · have hlim : Tendsto (fun k ↦ ξ₀⁻¹ * (R k / R (k + 1))) atTop (𝓝 ξ₀⁻¹) := by
      simpa using (tendsto_const_nhds (x := ξ₀⁻¹)).mul (hR_lim.div hR_succ one_ne_zero)
    refine hlim.congr' ?_
    filter_upwards [(tendsto_add_atTop_nat 1).eventually hR_ne] with k hk
    rw [hsum_eq k, hsum_eq (k + 1), pow_succ]
    have hpow_ne := pow_ne_zero k hξ₀_ne; field_simp [ha₀_ne, hξ₀_ne, hpow_ne, hk]

private theorem exists_unique_max_of_exists_hasRatioTendsto_sum_mul_pow {S : Finset ℂ}
    {a : ℂ → ℂ} (hξ0 : ∀ ξ ∈ S, ξ ≠ 0) (ha : ∀ ξ ∈ S, a ξ ≠ 0)
    (hor : (∃ L : ℂ, HasRatioTendsto (fun k ↦ ∑ ξ ∈ S, a ξ * ξ ^ (k + 1))
              (fun k ↦ ∑ ξ ∈ S, a ξ * ξ ^ k) L) ∨
            (∃ L : ℂ, HasRatioTendsto (fun k ↦ ∑ ξ ∈ S, a ξ * ξ ^ k)
              (fun k ↦ ∑ ξ ∈ S, a ξ * ξ ^ (k + 1)) L)) :
    ∃ ξ₀ ∈ S, ∀ ξ ∈ S, ξ ≠ ξ₀ → ‖ξ‖ < ‖ξ₀‖ := by
  classical
  have hS_ne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun he ↦ by
    subst he; rcases hor with ⟨L, hL⟩ | ⟨L, hL⟩ <;>
      exact (hL.eventually_ne_zero.exists.elim fun _ hk ↦ hk (by simp))
  obtain ⟨ξ_max, hξ_max_mem, hξ_max_le⟩ := S.exists_max_image (fun ξ ↦ ‖ξ‖) hS_ne
  let ρ : ℝ := ‖ξ_max‖; have hρ_pos : 0 < ρ := norm_pos_iff.mpr (hξ0 ξ_max hξ_max_mem)
  have hρ_ne : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ_pos.ne'
  let S_top := S.filter fun ξ ↦ ‖ξ‖ = ρ; let S_rem := S.filter fun ξ ↦ ‖ξ‖ ≠ ρ
  have hξ_max_top : ξ_max ∈ S_top := Finset.mem_filter.mpr ⟨hξ_max_mem, rfl⟩
  rcases eq_or_lt_of_le (Finset.one_le_card.mpr ⟨ξ_max, hξ_max_top⟩) with hcard1 | hcard2
  · refine ⟨ξ_max, hξ_max_mem, fun ξ hξ hne ↦ lt_of_le_of_ne (hξ_max_le ξ hξ) fun heq ↦ hne ?_⟩
    obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hcard1.symm
    have h1 : ξ ∈ S_top := Finset.mem_filter.mpr ⟨hξ, heq⟩; have h2 := hξ_max_top
    rw [hy] at h1 h2; exact (Finset.mem_singleton.mp h1).trans (Finset.mem_singleton.mp h2).symm
  · exfalso
    let u : S_top → ℂ := fun x ↦ x.1 / (ρ : ℂ); let c : S_top → ℂ := fun x ↦ a x.1
    let E : ℕ → ℂ := fun k ↦ ∑ ξ ∈ S_rem, a ξ * (ξ / (ρ : ℂ)) ^ k
    have hu_inj : Function.Injective u := fun _ _ h12 ↦ Subtype.ext (div_left_inj₀ hρ_ne |>.mp h12)
    have hu_norm : ∀ x : S_top, ‖u x‖ = 1 := fun x ↦ by
      simp only [u, norm_div, Complex.norm_real, Real.norm_of_nonneg hρ_pos.le,
        (Finset.mem_filter.mp x.2).2, div_self hρ_pos.ne']
    have hc_ne : ∀ x : S_top, c x ≠ 0 := fun x ↦ ha x.1 (Finset.mem_filter.mp x.2).1
    have hE_lim : Tendsto E atTop (𝓝 0) :=
      tendsto_finset_sum_zero S_rem fun ξ hξ ↦ by
        have hmem := Finset.mem_filter.mp hξ; have hlt : ‖ξ / (ρ : ℂ)‖ < 1 := by
          rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hρ_pos.le, div_lt_one hρ_pos]
          exact lt_of_le_of_ne (hξ_max_le ξ hmem.1) hmem.2
        simpa using (tendsto_pow_zero_of_norm_lt_one hlt).const_mul (a ξ)
    have hscale : ∀ k : ℕ, (∑ ξ ∈ S, a ξ * ξ ^ k) =
        (ρ : ℂ) ^ k * ((∑ x : S_top, c x * u x ^ k) + E k) := fun k ↦ by
      have hpow_ne := pow_ne_zero k hρ_ne
      rw [(Finset.sum_filter_add_sum_filter_not S (fun ξ ↦ ‖ξ‖ = ρ) _).symm, mul_add]
      congr 1
      · simp only [c, u]; rw [Finset.mul_sum, ← Finset.sum_coe_sort S_top]
        exact Finset.sum_congr rfl fun x _ ↦ by rw [div_pow]; field_simp [hpow_ne]
      · change _ = (ρ : ℂ) ^ k * ∑ ξ ∈ S_rem, a ξ * (ξ / (ρ : ℂ)) ^ k; rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun ξ _ ↦ by rw [div_pow]; field_simp [hpow_ne]
    have hcard_coe : 2 ≤ Fintype.card S_top := by simpa using Nat.succ_le_of_lt hcard2
    rcases hor with ⟨L, hL⟩ | ⟨L, hL⟩
    · refine not_exists_hasRatioTendsto_succ_sum_unitCircle hcard_coe hu_inj hu_norm
        hc_ne hE_lim ⟨L / (ρ : ℂ), (hasRatioTendsto_iff _ _ _).mpr
          ⟨?_, (hL.tendsto.div_const (ρ : ℂ)).congr fun k ↦ ?_⟩⟩
      · filter_upwards [hL.eventually_ne_zero] with k hk h0
        exact hk (by rw [hscale k, h0, mul_zero])
      · have hpow_ne := pow_ne_zero k hρ_ne; rw [hscale (k + 1), hscale k, pow_succ]
        field_simp [hρ_ne, hpow_ne]
    · refine not_exists_hasRatioTendsto_sum_unitCircle hcard_coe hu_inj hu_norm
        hc_ne hE_lim ⟨L * (ρ : ℂ), (hasRatioTendsto_iff _ _ _).mpr
          ⟨?_, (hL.tendsto.mul_const (ρ : ℂ)).congr fun k ↦ ?_⟩⟩
      · filter_upwards [hL.eventually_ne_zero] with k hk h0
        exact hk (by rw [hscale (k + 1), h0, mul_zero])
      · have hpow_ne := pow_ne_zero k hρ_ne; rw [hscale k, hscale (k + 1), pow_succ]
        field_simp [hρ_ne, hpow_ne]

private theorem taylorHadamardDet_inv_sum_props {P : ℂ[X]} {p : ℕ} {z : Fin p → ℂ}
    {m : Fin p → ℕ} (h : HasDistinctRootFactorization P z m) (r : ℕ) :
    let S_inv := (survivingRootProducts z m r).image Inv.inv
    let a_inv : ℂ → ℂ := fun ξ ↦ (-1 : ℂ) ^ r * (rootProductWeight z m r ξ⁻¹ / (ξ⁻¹) ^ (2 * r - 1))
    (∀ k : ℕ, taylorHadamardDet P k r = ∑ ξ ∈ S_inv, a_inv ξ * ξ ^ k) ∧
      (∀ ξ ∈ S_inv, ξ ≠ 0) ∧ (∀ ξ ∈ S_inv, a_inv ξ ≠ 0) := by
  classical
  intro S_inv a_inv; refine ⟨fun k ↦ ?_, fun ξ hξ ↦ ?_, fun ξ hξ ↦ ?_⟩
  · rw [h.taylorHadamardDet_eq_sum_survivingRootProducts, Finset.mul_sum]
    dsimp only [S_inv, a_inv]; rw [Finset.sum_image (fun _ _ _ _ hxy ↦ inv_inj.mp hxy)]
    exact Finset.sum_congr rfl fun W _ ↦ by rw [inv_inv, mul_assoc]
  · obtain ⟨W, hW, rfl⟩ := Finset.mem_image.mp hξ
    exact inv_ne_zero (ne_zero_of_mem_survivingRootProducts h.root_ne_zero hW)
  · obtain ⟨W, hW, rfl⟩ := Finset.mem_image.mp hξ; dsimp only [a_inv]; rw [inv_inv]
    exact mul_ne_zero (pow_ne_zero r (by norm_num)) (div_ne_zero
      (mem_survivingRootProducts_iff.mp hW)
      (pow_ne_zero _ (ne_zero_of_mem_survivingRootProducts h.root_ne_zero hW)))

end ExponentialSumRatio

/-- If `W₀` is the unique strictly largest-modulus element of `survivingRootProducts z m r`,
`laurentHadamardDet P (k + 1) r / laurentHadamardDet P k r` converges (with eventually nonzero
denominators) to `W₀`. -/
theorem hasRatioTendsto_laurentHadamardDet_of_unique_max {P : ℂ[X]} {p : ℕ} {z : Fin p → ℂ}
    {m : Fin p → ℕ} (h : HasDistinctRootFactorization P z m) {r : ℕ} {W₀ : ℂ}
    (hW₀ : W₀ ∈ survivingRootProducts z m r)
    (hmax : ∀ W ∈ survivingRootProducts z m r, W ≠ W₀ → ‖W‖ < ‖W₀‖) :
    HasRatioTendsto (fun k ↦ laurentHadamardDet P (k + 1) r)
      (fun k ↦ laurentHadamardDet P k r) W₀ := by
  simpa only [← h.laurentHadamardDet_eq_sum_survivingRootProducts] using
    (hasRatioTendsto_sum_mul_pow_of_unique_max
      (fun W hW ↦ ne_zero_of_mem_survivingRootProducts h.root_ne_zero hW)
      (fun W hW ↦ mem_survivingRootProducts_iff.mp hW) hW₀ hmax).1

/-- Guarded convergence criterion for `laurentHadamardDet P (k + 1) r / laurentHadamardDet P k r`:
a limit exists iff `survivingRootProducts z m r` has a unique element `W₀` of strictly largest
modulus. -/
theorem exists_hasRatioTendsto_laurentHadamardDet_iff {P : ℂ[X]} {p : ℕ} {z : Fin p → ℂ}
    {m : Fin p → ℕ} (h : HasDistinctRootFactorization P z m) (r : ℕ) :
    (∃ L : ℂ, HasRatioTendsto (fun k ↦ laurentHadamardDet P (k + 1) r)
      (fun k ↦ laurentHadamardDet P k r) L) ↔
      ∃ W₀ ∈ survivingRootProducts z m r, ∀ W ∈ survivingRootProducts z m r, W ≠ W₀ → ‖W‖ < ‖W₀‖ :=
  ⟨fun ⟨L, hL⟩ ↦ exists_unique_max_of_exists_hasRatioTendsto_sum_mul_pow
      (fun W hW ↦ ne_zero_of_mem_survivingRootProducts h.root_ne_zero hW)
      (fun W hW ↦ mem_survivingRootProducts_iff.mp hW)
      (Or.inl ⟨L, by simpa only [h.laurentHadamardDet_eq_sum_survivingRootProducts] using hL⟩),
   fun ⟨W₀, hW₀, hmax⟩ ↦ ⟨W₀, hasRatioTendsto_laurentHadamardDet_of_unique_max h hW₀ hmax⟩⟩

/-- If `W₀` is the unique strictly smallest-modulus element of `survivingRootProducts z m r`,
`taylorHadamardDet P k r / taylorHadamardDet P (k + 1) r` converges (with eventually nonzero
denominators) to `W₀`. -/
theorem hasRatioTendsto_taylorHadamardDet_of_unique_min {P : ℂ[X]} {p : ℕ} {z : Fin p → ℂ}
    {m : Fin p → ℕ} (h : HasDistinctRootFactorization P z m) {r : ℕ} {W₀ : ℂ}
    (hW₀ : W₀ ∈ survivingRootProducts z m r)
    (hmin : ∀ W ∈ survivingRootProducts z m r, W ≠ W₀ → ‖W₀‖ < ‖W‖) :
    HasRatioTendsto (fun k ↦ taylorHadamardDet P k r)
      (fun k ↦ taylorHadamardDet P (k + 1) r) W₀ := by
  classical
  obtain ⟨hdet_eq, hξ0, ha_ne⟩ := taylorHadamardDet_inv_sum_props h r
  have hW₀_pos := norm_pos_iff.mpr (ne_zero_of_mem_survivingRootProducts h.root_ne_zero hW₀)
  simpa only [← hdet_eq, inv_inv] using (hasRatioTendsto_sum_mul_pow_of_unique_max hξ0 ha_ne
    (Finset.mem_image_of_mem Inv.inv hW₀) fun ξ hξ hne ↦ by
      obtain ⟨W, hW, rfl⟩ := Finset.mem_image.mp hξ; rw [norm_inv, norm_inv]
      exact inv_strictAnti₀ hW₀_pos (hmin W hW fun heq ↦ hne (congrArg Inv.inv heq))).2

/-- Guarded convergence criterion for `taylorHadamardDet P k r / taylorHadamardDet P (k + 1) r`:
a limit exists iff `survivingRootProducts z m r` has a unique element `W₀` of strictly smallest
modulus. -/
theorem exists_hasRatioTendsto_taylorHadamardDet_iff {P : ℂ[X]} {p : ℕ} {z : Fin p → ℂ}
    {m : Fin p → ℕ} (h : HasDistinctRootFactorization P z m) (r : ℕ) :
    (∃ L : ℂ, HasRatioTendsto (fun k ↦ taylorHadamardDet P k r)
      (fun k ↦ taylorHadamardDet P (k + 1) r) L) ↔
      ∃ W₀ ∈ survivingRootProducts z m r,
        ∀ W ∈ survivingRootProducts z m r, W ≠ W₀ → ‖W₀‖ < ‖W‖ := by
  classical
  refine ⟨fun ⟨L, hL⟩ ↦ ?_, fun ⟨W₀, hW₀, hmin⟩ ↦
    ⟨W₀, hasRatioTendsto_taylorHadamardDet_of_unique_min h hW₀ hmin⟩⟩
  obtain ⟨hdet_eq, hξ0, ha_ne⟩ := taylorHadamardDet_inv_sum_props h r; simp_rw [hdet_eq] at hL
  obtain ⟨ξ₀, hξ₀_mem, hξ₀_max⟩ :=
    exists_unique_max_of_exists_hasRatioTendsto_sum_mul_pow hξ0 ha_ne (Or.inr ⟨L, hL⟩)
  obtain ⟨W₀, hW₀_mem, rfl⟩ := Finset.mem_image.mp hξ₀_mem; refine ⟨W₀, hW₀_mem, fun W hW hne ↦ ?_⟩
  have hlt := hξ₀_max W⁻¹ (Finset.mem_image_of_mem Inv.inv hW) fun heq ↦ hne (inv_inj.mp heq)
  rw [norm_inv, norm_inv] at hlt; exact (inv_lt_inv₀ (norm_pos_iff.mpr
    (ne_zero_of_mem_survivingRootProducts h.root_ne_zero hW)) (norm_pos_iff.mpr
    (ne_zero_of_mem_survivingRootProducts h.root_ne_zero hW₀_mem))).mp hlt

/-! ### 4. Shared duality and order-embedding helpers -/

private def revOrderEmb {r p : ℕ} : (Fin r ↪o Fin p) ≃ (Fin r ↪o Fin p) := by
  let f : (Fin r ↪o Fin p) → (Fin r ↪o Fin p) := fun J ↦
    OrderEmbedding.ofStrictMono (fun i ↦ Fin.revPerm (J (Fin.revPerm i))) fun a b hab ↦ by
      simp only [Fin.lt_def, Fin.revPerm_apply, Fin.val_rev]
      have hJa := (J (Fin.rev a)).isLt; have hJb := (J (Fin.rev b)).isLt
      have hrev : Fin.rev b < Fin.rev a := by
        simp only [Fin.lt_def, Fin.val_rev]; have := Fin.lt_def.mp hab; omega
      have hJlt := Fin.lt_def.mp (J.strictMono hrev); omega
  exact { toFun := f, invFun := f, left_inv := fun J ↦ by ext i; simp [f],
          right_inv := fun J ↦ by ext i; simp [f] }

/-- Reciprocal-reversal transformation of `rootProductWeight`: replacing `z` by
`j ↦ (z (Fin.revPerm j))⁻¹` and `m` by `m ∘ Fin.revPerm` scales the weight at `W⁻¹` by
`(W ^ (2 * (r - 1)))⁻¹`. -/
theorem rootProductWeight_inv_comp_revPerm {p : ℕ} {z : Fin p → ℂ}
    (hz : ∀ j, z j ≠ 0) (m : Fin p → ℕ) (r : ℕ) (W : ℂ) :
    rootProductWeight (fun j ↦ (z (Fin.revPerm j))⁻¹) (m ∘ Fin.revPerm) r W⁻¹ =
      (W ^ (2 * (r - 1)))⁻¹ * rootProductWeight z m r W := by
  classical
  rw [rootProductWeight_def, rootProductWeight_def, Finset.sum_filter, Finset.sum_filter,
    Finset.mul_sum]
  refine (Fintype.sum_equiv revOrderEmb _ _ fun J ↦ ?_).symm
  have hfun : ((fun j ↦ (z (Fin.revPerm j))⁻¹) ∘ (revOrderEmb J : Fin r → Fin p)) =
      fun i ↦ (z (J (Fin.revPerm i)))⁻¹ := by ext i; simp [revOrderEmb]
  have hprod : (∏ i : Fin r, (z (Fin.revPerm (revOrderEmb J i)))⁻¹) = (∏ i : Fin r, z (J i))⁻¹ := by
    rw [Finset.prod_congr rfl (fun i _ ↦ by simp [revOrderEmb] : ∀ i ∈ Finset.univ,
      (z (Fin.revPerm (revOrderEmb J i)))⁻¹ = (z (J (Fin.revPerm i)))⁻¹),
      Finset.prod_inv_distrib, Equiv.prod_comp Fin.revPerm (fun i ↦ z (J i))]
  have hmprod : (∏ i : Fin r, ((m ∘ Fin.revPerm) (revOrderEmb J i) : ℂ)) =
      ∏ i : Fin r, (m (J i) : ℂ) := by
    rw [Finset.prod_congr rfl (fun i _ ↦ by simp [revOrderEmb] : ∀ i ∈ Finset.univ,
      ((m ∘ Fin.revPerm) (revOrderEmb J i) : ℂ) = (m (J (Fin.revPerm i)) : ℂ)),
      Equiv.prod_comp Fin.revPerm (fun i ↦ (m (J i) : ℂ))]
  simp only [hprod, inv_inj, hfun, hmprod]; split_ifs with hW
  · rw [vandermondeDet_inv_sq (fun i ↦ z (J (Fin.revPerm i)))
      (fun i ↦ hz (J (Fin.revPerm i))), Equiv.prod_comp Fin.revPerm (fun i ↦ z (J i)), hW,
      show (fun i ↦ z (J (Fin.revPerm i))) = (z ∘ J) ∘ Fin.revPerm from rfl,
      vandermondeDet_comp_revPerm_sq]; ring
  · rw [mul_zero]

/-- Reversing and inverting a nonvanishing tuple `z : Fin p → ℂ` with nondecreasing norms
produces a tuple whose norms are again monotonically nondecreasing. -/
theorem dual_norm_monotone {p : ℕ} {z : Fin p → ℂ} (hz : ∀ j, z j ≠ 0)
    (hmono : Monotone fun j ↦ ‖z j‖) :
    Monotone fun j : Fin p ↦ ‖(z (Fin.revPerm j))⁻¹‖ := by
  intro a b hab; dsimp only; rw [norm_inv, norm_inv]
  have hrev : Fin.revPerm b ≤ Fin.revPerm a := by
    simp only [Fin.revPerm_apply, Fin.le_iff_val_le_val, Fin.val_rev]
    have := Fin.le_iff_val_le_val.mp hab; omega
  exact inv_anti₀ (norm_pos_iff.mpr (hz _)) (hmono hrev)

/-- An order embedding `J : Fin r ↪o Fin p` expands coordinate differences:
`(b : ℕ) - (a : ℕ) ≤ (J b : ℕ) - (J a : ℕ)` for `a ≤ b`. -/
theorem orderEmb_val_sub_le {r p : ℕ} (J : Fin r ↪o Fin p) {a b : Fin r}
    (hab : a ≤ b) : (b : ℕ) - (a : ℕ) ≤ (J b : ℕ) - (J a : ℕ) := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Fin.le_iff_val_le_val.mp hab)
  induction k generalizing b with
  | zero => have hab_eq : a = b := Fin.ext (by omega); subst hab_eq; simp
  | succ k ih =>
    let b' : Fin r := ⟨(a : ℕ) + k, by omega⟩
    have hb'_le : a ≤ b' := Fin.le_iff_val_le_val.mpr (Nat.le_add_right _ _)
    have hih := ih hb'_le rfl
    have hlt_val : (J b' : ℕ) < (J b : ℕ) :=
      Fin.lt_def.mp (J.strictMono (Fin.lt_def.mpr (by simp only [b']; omega)))
    have hJa_le : (J a : ℕ) ≤ (J b' : ℕ) := Fin.le_iff_val_le_val.mp (J.monotone hb'_le)
    simp only [b'] at hih hlt_val hJa_le; omega

/-- Lower bound `(i : ℕ) ≤ (J i : ℕ)` for any order embedding `J : Fin r ↪o Fin p`. -/
theorem orderEmb_val_ge {r p : ℕ} (J : Fin r ↪o Fin p) (i : Fin r) :
    (i : ℕ) ≤ (J i : ℕ) := by
  have hi := i.isLt; have h0 := orderEmb_val_sub_le J (a := ⟨0, by omega⟩) (b := i)
    (Fin.le_iff_val_le_val.mpr (Nat.zero_le _)); simp only [Nat.sub_zero] at h0; omega

/-- Upper bound `(J i : ℕ) ≤ p - r + (i : ℕ)` for any order embedding `J : Fin r ↪o Fin p`
when `r ≤ p`. -/
theorem orderEmb_val_le_sub_add {r p : ℕ} (hr : r ≤ p) (J : Fin r ↪o Fin p)
    (i : Fin r) : (J i : ℕ) ≤ p - r + (i : ℕ) := by
  have hi := i.isLt; let top : Fin r := ⟨r - 1, by omega⟩
  have hle : i ≤ top := Fin.le_iff_val_le_val.mpr (by simp only [top]; omega)
  have hdiff := orderEmb_val_sub_le J hle; have hJle := Fin.le_iff_val_le_val.mp (J.monotone hle)
  have hJtop := (J top).isLt; simp only [top] at hdiff; omega

end Papers.arxiv_2303_13142
