module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Radford M. Neal, Jeffrey S. Rosenthal,
   "Efficiency of reversible MCMC methods: elementary derivations and applications to composite
   methods", arXiv:2305.18268, https://arxiv.org/abs/2305.18268, DOI:
   https://doi.org/10.1017/jpr.2024.48. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Papers.arxiv_2305_18268.AsymptoticVariance

/-!
# Spectral and Autocovariance Formulas for Asymptotic Variance (`arXiv:2305.18268`, Section 3)

Formalization of Propositions 1 and 2 from Section 3 of Neal and Rosenthal (`arXiv:2305.18268`):

- `Papers.arxiv_2305_18268.vevalform` and
  `Papers.arxiv_2305_18268.asymptoticVariance_eq_sum_l2Zero`: Proposition 1, proving existence of
  $v(f, P)$ for any irreducible reversible chain (including periodic chains with $\lambda_n = -1$)
  and establishing
  $v(f, P) = \sum_{i=2}^n a_i^2 + 2 \sum_{i=2}^n a_i^2 \frac{\lambda_i}{1 - \lambda_i} =
  \sum_{i=2}^n a_i^2 \frac{1 + \lambda_i}{1 - \lambda_i}$.
- `Papers.arxiv_2305_18268.asymptoticVariance_eq_zero_of_neg_one_eigenvector`: zero asymptotic
  variance on period-2 alternating eigenvectors $P f = -f$.
- `Papers.arxiv_2305_18268.asymptoticVariance_iidMatrix`: $v(f, \Pi) = \langle f, f \rangle_\pi$
  for i.i.d. sampling $\Pi(x, y) = \pi(y)$.
- `Papers.arxiv_2305_18268.onelagproposition`: Proposition 2, establishing
  $v(f, P) = \gamma_0 + 2 \sum_{k=1}^\infty \gamma_k$ in the irreducible aperiodic reversible case.

## Main declarations

- `Papers.arxiv_2305_18268.tendsto_finiteSampleVar_l2Zero`,
  `Papers.arxiv_2305_18268.asymptoticVariance_eq_sum_l2Zero`,
  `Papers.arxiv_2305_18268.asymptoticVariance_eq_add_two_mul_sum_l2Zero`,
  `Papers.arxiv_2305_18268.exists_sorted_eigenbasis_weightedL2`,
  `Papers.arxiv_2305_18268.vevalform`,
  `Papers.arxiv_2305_18268.asymptoticVariance_eq_zero_of_neg_one_eigenvector`,
  `Papers.arxiv_2305_18268.asymptoticVariance_iidMatrix`,
  `Papers.arxiv_2305_18268.summable_lagAutocov`,
  `Papers.arxiv_2305_18268.onelagproposition`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2305.18268`), Section 3
(`sec-varform`, lines 431–632):
- Proposition 1 (`\label{vevalform}`, lines 431–447): `vevalform`,
  `asymptoticVariance_eq_sum_l2Zero`, `asymptoticVariance_eq_add_two_mul_sum_l2Zero`.
- Period-2 alternating eigenvector remark (lines 584–589):
  `asymptoticVariance_eq_zero_of_neg_one_eigenvector`.
- I.i.d. sampler asymptotic variance (lines 414–419, 1252): `asymptoticVariance_iidMatrix`.
- Proposition 2 (`\label{onelagproposition}`, lines 598–612): `summable_lagAutocov`,
  `onelagproposition`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Topology
open scoped BigOperators InnerProductSpace Matrix

namespace Papers.arxiv_2305_18268

open WeightedL2 (l2ZeroSubspace)

section SpectralAsymptoticVariance

variable {S : Type*} [Fintype S]

private theorem cesaro_geometric_tendsto {r : ℝ} (hr : |r| < 1) :
    Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.Icc 1 (N - 1), ((N - k : ℝ) / (N : ℝ)) * r ^ k)
      atTop (𝓝 (r / (1 - r))) := by
  have h1r : 1 - r ≠ 0 := sub_ne_zero.mpr (abs_lt.mp hr).2.ne'
  have hsum : Summable (fun k : ℕ ↦ r ^ (k + 1)) := by
    simpa [pow_succ'] using (summable_geometric_of_abs_lt_one hr).mul_left r
  have htsum : (∑' k : ℕ, r ^ (k + 1)) = r / (1 - r) := by
    have hmul : (∑' k : ℕ, r * r ^ k) = r * ∑' k : ℕ, r ^ k := tsum_mul_left
    simp_rw [pow_succ', hmul, tsum_geometric_of_abs_lt_one hr, div_eq_mul_inv]
  have htail_tendsto :
      Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range (N - 1), r ^ (k + 1)) atTop (𝓝 (r / (1 - r))) := by
    rw [← htsum]
    exact (hsum.hasSum.tendsto_sum_nat).comp (tendsto_sub_atTop_nat 1)
  have htail_eq (N : ℕ) :
      (∑ k ∈ Finset.range (N - 1), r ^ (k + 1)) = ∑ k ∈ Finset.Icc 1 (N - 1), r ^ k := by
    induction N with
    | zero => simp
    | succ N ih =>
      rcases N with _ | N
      · simp
      · have hIcc : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        simp only [Nat.add_sub_cancel] at ih ⊢
        rw [Finset.sum_range_succ, hIcc, Finset.sum_insert (by simp), ih, add_comm]
  have hdiff_bound (N : ℕ) (hN : 1 ≤ N) :
      ‖(∑ k ∈ Finset.Icc 1 (N - 1), ((N - k : ℝ) / (N : ℝ)) * r ^ k) -
        (∑ k ∈ Finset.range (N - 1), r ^ (k + 1))‖ ≤
        (1 / (1 - |r|) ^ 2) * (1 / (N : ℝ)) := by
    rw [htail_eq N, ← Finset.sum_sub_distrib, Real.norm_eq_abs]
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
    have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
    calc |∑ k ∈ Finset.Icc 1 (N - 1), (((N - k : ℝ) / (N : ℝ)) * r ^ k - r ^ k)|
        ≤ ∑ k ∈ Finset.Icc 1 (N - 1), |((N - k : ℝ) / (N : ℝ)) * r ^ k - r ^ k| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ k ∈ Finset.Icc 1 (N - 1), ((k : ℝ) / (N : ℝ)) * |r| ^ k := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          have h1 : ((N - k : ℝ) / (N : ℝ)) * r ^ k - r ^ k = -(((k : ℝ) / (N : ℝ)) * r ^ k) := by
            field_simp [hN_ne]; ring
          rw [h1, abs_neg, abs_mul, abs_of_nonneg (by positivity), abs_pow]
      _ = (1 / (N : ℝ)) * ∑ k ∈ Finset.Icc 1 (N - 1), (k : ℝ) * |r| ^ k := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
      _ ≤ (1 / (N : ℝ)) * (1 / (1 - |r|) ^ 2) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have h1mr : 0 < 1 - |r| := sub_pos.mpr hr
          have htel (M : ℕ) : (1 - |r|) * ∑ j ∈ Finset.range M, |r| ^ j = 1 - |r| ^ M := by
            induction M with
            | zero => simp
            | succ M ih => rw [Finset.sum_range_succ, mul_add, ih]; ring
          have hid (M : ℕ) : (1 - |r|) * ∑ j ∈ Finset.range M, ((j + 1 : ℝ)) * |r| ^ j =
              (∑ j ∈ Finset.range M, |r| ^ j) - (M : ℝ) * |r| ^ M := by
            induction M with
            | zero => simp
            | succ M ih =>
              rw [Finset.sum_range_succ, mul_add, ih, Finset.sum_range_succ]; push_cast; ring
          have hgeom_sq (M : ℕ) :
              (1 - |r|) ^ 2 * ∑ j ∈ Finset.range M, ((j + 1 : ℝ)) * |r| ^ j ≤ 1 := by
            have hle1 : (1 - |r|) * ∑ j ∈ Finset.range M, ((j + 1 : ℝ)) * |r| ^ j ≤
                ∑ j ∈ Finset.range M, |r| ^ j := by
              rw [hid]; linarith [show (0 : ℝ) ≤ (M : ℝ) * |r| ^ M by positivity]
            have hle2 : (1 - |r|) * ∑ j ∈ Finset.range M, |r| ^ j ≤ 1 := by
              rw [htel]; linarith [pow_nonneg (abs_nonneg r) M]
            calc (1 - |r|) ^ 2 * ∑ j ∈ Finset.range M, ((j + 1 : ℝ)) * |r| ^ j
                = (1 - |r|) * ((1 - |r|) * ∑ j ∈ Finset.range M, ((j + 1 : ℝ)) * |r| ^ j) := by
                  ring
              _ ≤ (1 - |r|) * ∑ j ∈ Finset.range M, |r| ^ j :=
                  mul_le_mul_of_nonneg_left hle1 h1mr.le
              _ ≤ 1 := hle2
          have hshift : (∑ k ∈ Finset.Icc 1 (N - 1), (k : ℝ) * |r| ^ k) =
              ∑ j ∈ Finset.range (N - 1), ((j + 1 : ℝ)) * |r| ^ (j + 1) :=
            Finset.sum_bij (fun k _ ↦ k - 1)
              (fun k hk ↦ Finset.mem_range.mpr (by rcases Finset.mem_Icc.mp hk; omega))
              (fun _ hk₁ _ hk₂ h ↦ by
                rcases Finset.mem_Icc.mp hk₁; rcases Finset.mem_Icc.mp hk₂; omega)
              (fun j hj ↦ ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega,
                by have := Finset.mem_range.mp hj; omega⟩, by omega⟩)
              (fun k hk ↦ by
                rcases Finset.mem_Icc.mp hk with ⟨hk1, _⟩
                have hk_eq : k - 1 + 1 = k := by omega
                rw [hk_eq, Nat.cast_sub hk1]; push_cast; ring)
          calc ∑ k ∈ Finset.Icc 1 (N - 1), (k : ℝ) * |r| ^ k
              = ∑ j ∈ Finset.range (N - 1), ((j + 1 : ℝ)) * |r| ^ (j + 1) := hshift
            _ ≤ ∑ j ∈ Finset.range (N - 1), ((j + 1 : ℝ)) * |r| ^ j := by
                refine Finset.sum_le_sum fun j _ ↦ ?_
                rw [pow_succ]
                have h1 : |r| ^ j * |r| ≤ |r| ^ j * 1 :=
                  mul_le_mul_of_nonneg_left hr.le (pow_nonneg (abs_nonneg r) j)
                rw [mul_one] at h1
                exact mul_le_mul_of_nonneg_left h1 (by positivity)
            _ ≤ ∑ j ∈ Finset.range N, ((j + 1 : ℝ)) * |r| ^ j :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
                  fun _ _ _ ↦ by positivity
            _ ≤ 1 / (1 - |r|) ^ 2 := by
                rw [le_div_iff₀ (sq_pos_of_pos h1mr)]; linarith [hgeom_sq N]
      _ = (1 / (1 - |r|) ^ 2) * (1 / (N : ℝ)) := by ring
  have hzero : Tendsto (fun N : ℕ ↦ (1 / (1 - |r|) ^ 2) * (1 / (N : ℝ))) atTop (𝓝 0) := by
    have hmul := tendsto_one_div_atTop_nhds_zero_nat.const_mul (1 / (1 - |r|) ^ 2)
    simpa [mul_zero] using hmul
  have hdiff_zero :
      Tendsto (fun N : ℕ ↦
        (∑ k ∈ Finset.Icc 1 (N - 1), ((N - k : ℝ) / (N : ℝ)) * r ^ k) -
        (∑ k ∈ Finset.range (N - 1), r ^ (k + 1))) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hzero
    filter_upwards [eventually_ge_atTop 1] with N hN
    exact hdiff_bound N hN
  simpa using hdiff_zero.add htail_tendsto

private theorem cesaro_neg_one_tendsto :
    Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.Icc 1 (N - 1), ((N - k : ℝ) / (N : ℝ)) * (-1 : ℝ) ^ k)
      atTop (𝓝 ((-1 : ℝ) / (1 - (-1)))) := by
  let B : ℕ → ℝ := fun N ↦ ∑ k ∈ Finset.range N, ((N - k : ℝ)) * (-1 : ℝ) ^ k
  have hB_rec (N : ℕ) : B (N + 1) + B N = (N + 1 : ℝ) := by
    dsimp [B]
    rw [Finset.sum_range_succ' _ N]
    simp only [Nat.cast_zero, sub_zero, pow_zero, mul_one]
    have hsum0 : (∑ k ∈ Finset.range N, (N - k : ℝ) * (-1 : ℝ) ^ k) +
        ∑ k ∈ Finset.range N, ((N + 1 : ℕ) - (k + 1) : ℝ) * (-1 : ℝ) ^ (k + 1) = 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      push_cast; rw [pow_succ']; ring
    push_cast at hsum0 ⊢
    linarith
  have hB_step2 (N : ℕ) : B (N + 2) = B N + 1 := by
    have h1 := hB_rec (N + 1); have h2 := hB_rec N
    push_cast at h1 h2; linarith
  have hB_bound (N : ℕ) : |B N - (N : ℝ) / 2| ≤ 1 / 2 := by
    have h2 : ∀ m : ℕ, |B (2 * m) - ((2 * m : ℕ) : ℝ) / 2| ≤ 1 / 2 ∧
        |B (2 * m + 1) - ((2 * m + 1 : ℕ) : ℝ) / 2| ≤ 1 / 2 := by
      intro m
      induction m with
      | zero =>
        have hB0 : B 0 = 0 := by simp [B]
        have hB1 : B 1 = 1 := by simp [B]
        simp only [Nat.mul_zero, Nat.cast_zero, zero_div, sub_zero, zero_add, Nat.cast_one,
          hB0, hB1]
        norm_num
      | succ m ih =>
        have h2m : 2 * (m + 1) = 2 * m + 2 := by omega
        rw [h2m, hB_step2, hB_step2]
        push_cast at ih ⊢
        exact ⟨by convert ih.1 using 2; ring, by convert ih.2 using 2; ring⟩
    rcases Nat.even_or_odd' N with ⟨m, rfl | rfl⟩
    · exact (h2 m).1
    · exact (h2 m).2
  have hA_eq (N : ℕ) (hN : 1 ≤ N) :
      (∑ k ∈ Finset.Icc 1 (N - 1), ((N - k : ℝ) / (N : ℝ)) * (-1 : ℝ) ^ k) =
        (B N - (N : ℝ)) / (N : ℝ) := by
    have hB_split : B N = (N : ℝ) + ∑ k ∈ Finset.Icc 1 (N - 1), ((N - k : ℝ)) * (-1 : ℝ) ^ k := by
      dsimp [B]
      have hrange : Finset.range N = insert 0 (Finset.Icc 1 (N - 1)) := by
        ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hrange, Finset.sum_insert (by simp)]; simp
    rw [hB_split, add_sub_cancel_left, div_eq_mul_inv, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hlim_eq : (-1 : ℝ) / (1 - (-1)) = -1 / 2 := by norm_num
  rw [hlim_eq]
  have hzero : Tendsto (fun N : ℕ ↦ (1 / 2 : ℝ) * (1 / (N : ℝ))) atTop (𝓝 0) := by
    simpa [one_div, mul_zero] using tendsto_one_div_atTop_nhds_zero_nat.const_mul (1 / 2 : ℝ)
  have hdiff_zero :
      Tendsto (fun N : ℕ ↦
        (∑ k ∈ Finset.Icc 1 (N - 1), ((N - k : ℝ) / (N : ℝ)) * (-1 : ℝ) ^ k) - (-1 / 2 : ℝ))
        atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hzero
    filter_upwards [eventually_ge_atTop 1] with N hN
    rw [hA_eq N hN, Real.norm_eq_abs]
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
    have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
    have hrew : (B N - (N : ℝ)) / (N : ℝ) - (-1 / 2 : ℝ) = (B N - (N : ℝ) / 2) / (N : ℝ) := by
      field_simp [hN_ne]; ring
    rw [hrew, abs_div, abs_of_pos hN_pos, div_eq_mul_inv]
    simpa [one_div] using mul_le_mul_of_nonneg_right (hB_bound N) (inv_nonneg.mpr hN_pos.le)
  simpa using hdiff_zero.add (tendsto_const_nhds (x := (-1 / 2 : ℝ)))

private lemma cesaro_eigenvalue_tendsto (r : ℝ) (hge : -1 ≤ r) (hlt : r < 1) :
    Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.Icc 1 (N - 1), ((N - k : ℝ) / (N : ℝ)) * r ^ k)
      atTop (𝓝 (r / (1 - r))) := by
  by_cases hneg1 : r = -1
  · rw [hneg1]; exact cesaro_neg_one_tendsto
  · exact cesaro_geometric_tendsto (abs_lt.mpr ⟨lt_of_le_of_ne hge (Ne.symm hneg1), hlt⟩)

/-- **Proposition 1 (eigenbasis form on $L^2_0(\pi)$)** (`\label{vevalform}`, lines 431–447):
For an irreducible reversible chain on a finite state space, the limiting variance $v(f, P)$ exists
for every $f \in L^2_0(\pi)$ and equals
$$\sum_{i} a_i^2 + 2 \sum_{i} a_i^2 \frac{\lambda_i}{1 - \lambda_i}
  = \sum_{i} a_i^2 \frac{1 + \lambda_i}{1 - \lambda_i}.$$ -/
theorem tendsto_finiteSampleVar_l2Zero {π : S → ℝ} (hπ : IsPosProbDist π)
    {P : Matrix S S ℝ} (hP : IsTransitionMatrix P) (hstat : IsStationary π P)
    (hrev : IsReversible π P) (hirr : P.IsIrreducible) {m : ℕ}
    (hm : Module.finrank ℝ (l2ZeroSubspace π hπ.pos) = m)
    (f : l2ZeroSubspace π hπ.pos) :
    let hT := WeightedL2.isSymmetric_matrixOpZero (hπ := hπ.pos) hstat hrev
    let b := hT.eigenvectorBasis hm
    let ev := hT.eigenvalues hm
    Tendsto (fun N : ℕ ↦
      (1 / (N : ℝ)) * finiteSampleVar π hπ P hP (f : WeightedL2 π hπ.pos).toFun N) atTop
      (𝓝 (∑ i : Fin m, (b.repr f i) ^ 2 * ((1 + ev i) / (1 - ev i)))) := by
  classical
  intro hT b ev
  let fn : S → ℝ := (f : WeightedL2 π hπ.pos).toFun
  have hev_lt : ∀ i : Fin m, ev i < 1 := fun i ↦
    eigenvalue_lt_one_on_l2Zero hπ.pos hstat hP hirr (hT.hasEigenvalue_eigenvalues hm i)
  have hev_ge : ∀ i : Fin m, -1 ≤ ev i := fun i ↦
    (eigenvalue_mem_Icc_on_l2Zero hπ.pos hstat hP (hT.hasEigenvalue_eigenvalues hm i)).1
  have hsum_tendsto :
      Tendsto (fun N : ℕ ↦
        lagAutocov π P fn 0 +
          2 * ∑ i : Fin m, (b.repr f i) ^ 2 *
            ∑ k ∈ Finset.Icc 1 (N - 1), ((N - k : ℝ) / (N : ℝ)) * (ev i) ^ k)
        atTop
        (𝓝 (lagAutocov π P fn 0 +
          2 * ∑ i : Fin m, (b.repr f i) ^ 2 * (ev i / (1 - ev i)))) := by
    refine tendsto_const_nhds.add (tendsto_const_nhds.mul ?_)
    exact tendsto_finsetSum Finset.univ fun i _ ↦
      tendsto_const_nhds.mul (cesaro_eigenvalue_tendsto (ev i) (hev_ge i) (hev_lt i))
  have hlim_eq :
      lagAutocov π P fn 0 + 2 * ∑ i : Fin m, (b.repr f i) ^ 2 * (ev i / (1 - ev i)) =
        ∑ i : Fin m, (b.repr f i) ^ 2 * ((1 + ev i) / (1 - ev i)) := by
    have h0 : lagAutocov π P fn 0 = ∑ i : Fin m, (b.repr f i) ^ 2 := by
      simpa [fn] using lagAutocov_eq_sum_eigenbasis hπ hstat hrev hm f 0
    rw [h0, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hne : 1 - ev i ≠ 0 := sub_ne_zero.mpr (hev_lt i).ne'
    field_simp [hne]; ring
  rw [← hlim_eq]
  refine hsum_tendsto.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  rw [finiteSampleVar_eq_sum_lagAutocov hπ hP hstat f hN]
  congr 2
  have hlag_sum :
      (∑ k ∈ Finset.Icc 1 (N - 1), ((N - k : ℝ) / (N : ℝ)) * lagAutocov π P fn k) =
        ∑ k ∈ Finset.Icc 1 (N - 1), ((N - k : ℝ) / (N : ℝ)) *
          ∑ i : Fin m, (b.repr f i) ^ 2 * (ev i) ^ k :=
    Finset.sum_congr rfl fun k _ ↦ by
      rw [lagAutocov_eq_sum_eigenbasis hπ hstat hrev hm f k]
  rw [hlag_sum]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  ring

theorem asymptoticVariance_eq_sum_l2Zero {π : S → ℝ} (hπ : IsPosProbDist π) {P : Matrix S S ℝ}
    (hP : IsTransitionMatrix P) (hstat : IsStationary π P) (hrev : IsReversible π P)
    (hirr : P.IsIrreducible) {m : ℕ}
    (hm : Module.finrank ℝ (l2ZeroSubspace π hπ.pos) = m)
    (f : l2ZeroSubspace π hπ.pos) :
    let hT := WeightedL2.isSymmetric_matrixOpZero (hπ := hπ.pos) hstat hrev
    let b := hT.eigenvectorBasis hm
    let ev := hT.eigenvalues hm
    asymptoticVariance π hπ P hP (f : WeightedL2 π hπ.pos).toFun =
      ∑ i : Fin m, (b.repr f i) ^ 2 * ((1 + ev i) / (1 - ev i)) :=
  asymptoticVariance_eq_of_tendsto hπ hP (f : WeightedL2 π hπ.pos).toFun
    (tendsto_finiteSampleVar_l2Zero hπ hP hstat hrev hirr hm f)

theorem asymptoticVariance_eq_add_two_mul_sum_l2Zero {π : S → ℝ} (hπ : IsPosProbDist π)
    {P : Matrix S S ℝ} (hP : IsTransitionMatrix P) (hstat : IsStationary π P)
    (hrev : IsReversible π P) (hirr : P.IsIrreducible) {m : ℕ}
    (hm : Module.finrank ℝ (l2ZeroSubspace π hπ.pos) = m)
    (f : l2ZeroSubspace π hπ.pos) :
    let hT := WeightedL2.isSymmetric_matrixOpZero (hπ := hπ.pos) hstat hrev
    let b := hT.eigenvectorBasis hm
    let ev := hT.eigenvalues hm
    asymptoticVariance π hπ P hP (f : WeightedL2 π hπ.pos).toFun =
      ∑ i : Fin m, (b.repr f i) ^ 2 +
        2 * ∑ i : Fin m, (b.repr f i) ^ 2 * (ev i / (1 - ev i)) := by
  intro hT b ev
  rw [asymptoticVariance_eq_sum_l2Zero hπ hP hstat hrev hirr hm f]
  dsimp only [hT, b, ev]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hev_lt : hT.eigenvalues hm i < 1 :=
    eigenvalue_lt_one_on_l2Zero hπ.pos hstat hP hirr (hT.hasEigenvalue_eigenvalues hm i)
  have hne : 1 - hT.eigenvalues hm i ≠ 0 := sub_ne_zero.mpr hev_lt.ne'
  change ((hT.eigenvectorBasis hm).repr f).ofLp i ^ 2 *
      ((1 + hT.eigenvalues hm i) / (1 - hT.eigenvalues hm i)) =
    ((hT.eigenvectorBasis hm).repr f).ofLp i ^ 2 +
      2 * (((hT.eigenvectorBasis hm).repr f).ofLp i ^ 2 *
        (hT.eigenvalues hm i / (1 - hT.eigenvalues hm i)))
  field_simp [hne]; ring

private noncomputable def orthonormalBasisOfOrthonormal {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {n : ℕ} (v : Fin n → E)
    (hv : Orthonormal ℝ v) (hn : Module.finrank ℝ E = n) : OrthonormalBasis (Fin n) ℝ E :=
  (basisOfLinearIndependentOfCardEqFinrank' v hv.linearIndependent
    (by rw [Fintype.card_fin, hn])).toOrthonormalBasis
    (by rw [coe_basisOfLinearIndependentOfCardEqFinrank']; exact hv)

private theorem coe_orthonormalBasisOfOrthonormal {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {n : ℕ} (v : Fin n → E)
    (hv : Orthonormal ℝ v) (hn : Module.finrank ℝ E = n) (i : Fin n) :
    orthonormalBasisOfOrthonormal v hv hn i = v i := by
  simp [orthonormalBasisOfOrthonormal, Module.Basis.coe_toOrthonormalBasis]

/-- Existence of a sorted orthonormal eigenbasis `(v, ev)` of `WeightedL2 π hπ.pos` for a
reversible transition matrix `P`, with $v_0 = \mathbf{1}$ and $\lambda_0 = 1$
(Section 2, lines 295–307). -/
theorem exists_sorted_eigenbasis_weightedL2 {π : S → ℝ} (hπ : IsPosProbDist π)
    {P : Matrix S S ℝ} (hP : IsTransitionMatrix P) (hrev : IsReversible π P) :
    let m := Fintype.card S - 1
    ∃ (v : OrthonormalBasis (Fin (m + 1)) ℝ (WeightedL2 π hπ.pos))
      (ev : Fin (m + 1) → ℝ),
      v 0 = WeightedL2.constOne π hπ.pos ∧
      ev 0 = 1 ∧
      Antitone ev ∧
      ∀ i : Fin (m + 1), WeightedL2.matrixOp π hπ.pos P (v i) = ev i • v i := by
  classical
  have hstat : IsStationary π P := isStationary_of_isReversible hP hrev
  let m := Fintype.card S - 1
  have hm : Module.finrank ℝ (l2ZeroSubspace π hπ.pos) = m :=
    WeightedL2.finrank_l2ZeroSubspace hπ
  have hcard : Module.finrank ℝ (WeightedL2 π hπ.pos) = m + 1 := by
    have hpos : 1 ≤ Fintype.card S := Fintype.card_pos_iff.mpr hπ.nonempty
    rw [WeightedL2.finrank_eq]; omega
  let hT₀ := WeightedL2.isSymmetric_matrixOpZero (hπ := hπ.pos) hstat hrev
  let b₀ := hT₀.eigenvectorBasis hm
  let ev₀ := hT₀.eigenvalues hm
  let vecs : Fin (m + 1) → WeightedL2 π hπ.pos :=
    Fin.cases (WeightedL2.constOne π hπ.pos) (fun i ↦ (b₀ i : WeightedL2 π hπ.pos))
  let ev : Fin (m + 1) → ℝ := Fin.cases 1 ev₀
  have horth : Orthonormal ℝ vecs := by
    rw [orthonormal_iff_ite]
    intro i j
    refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
    · simp [vecs, WeightedL2.norm_constOne hπ.sum_eq_one]
    · have hj_mem := (b₀ j').2
      rw [WeightedL2.mem_l2ZeroSubspace_iff, ← WeightedL2.inner_constOne, real_inner_comm] at hj_mem
      simp [vecs, hj_mem, (Fin.succ_ne_zero j').symm]
    · have hi_mem := (b₀ i').2
      rw [WeightedL2.mem_l2ZeroSubspace_iff, ← WeightedL2.inner_constOne] at hi_mem
      simp [vecs, hi_mem]
    · simpa [vecs] using orthonormal_iff_ite.mp b₀.orthonormal i' j'
  let v := orthonormalBasisOfOrthonormal vecs horth hcard
  have hv_apply (i : Fin (m + 1)) : v i = vecs i :=
    coe_orthonormalBasisOfOrthonormal vecs horth hcard i
  refine ⟨v, ev, ?_, rfl, ?_, ?_⟩
  · rw [hv_apply 0]; rfl
  · intro i j
    refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j <;> intro hij
    · exact le_rfl
    · simp only [ev, Fin.cases_zero, Fin.cases_succ]
      exact (eigenvalue_mem_Icc_on_l2Zero hπ.pos hstat hP
        (hT₀.hasEigenvalue_eigenvalues hm j')).2
    · exact absurd hij (not_le_of_gt (Fin.succ_pos i'))
    · simp only [ev, Fin.cases_succ]
      exact hT₀.eigenvalues_antitone hm (Fin.succ_le_succ_iff.mp hij)
  · intro i
    rw [hv_apply i]
    refine Fin.cases ?_ (fun i' ↦ ?_) i
    · simp only [vecs, ev, Fin.cases_zero, one_smul]
      exact WeightedL2.matrixOp_constOne hP
    · simp only [vecs, ev, Fin.cases_succ]
      exact congrArg Subtype.val (hT₀.apply_eigenvectorBasis hm i')

/-- **Proposition 1** (`\label{vevalform}`, lines 431–447):
For an irreducible reversible Markov chain $P$ on a finite state space $S$ with stationary
distribution $\pi$, given any sorted orthonormal eigenbasis $v_0, \ldots, v_m$ of $L^2(\pi)$ with
eigenvalues $\lambda_0 \ge \lambda_1 \ge \cdots \ge \lambda_m$ and any $f \in L^2_0(\pi)$, the
limit $v(f, P)$ exists and equals
$$\sum_{i=1}^m \langle v_i, f \rangle_\pi^2
  + 2 \sum_{i=1}^m \langle v_i, f \rangle_\pi^2 \frac{\lambda_i}{1 - \lambda_i}
  = \sum_{i=1}^m \langle v_i, f \rangle_\pi^2 \frac{1 + \lambda_i}{1 - \lambda_i}.$$ -/
theorem vevalform {π : S → ℝ} (hπ : IsPosProbDist π) {P : Matrix S S ℝ}
    (hP : IsTransitionMatrix P) (hrev : IsReversible π P) (hirr : P.IsIrreducible)
    {m : ℕ} (v : OrthonormalBasis (Fin (m + 1)) ℝ (WeightedL2 π hπ.pos))
    (ev : Fin (m + 1) → ℝ) (hev_anti : Antitone ev)
    (heig : ∀ i : Fin (m + 1), WeightedL2.matrixOp π hπ.pos P (v i) = ev i • v i)
    (f : l2ZeroSubspace π hπ.pos) :
    let fn := (f : WeightedL2 π hπ.pos).toFun
    let a : Fin (m + 1) → ℝ := fun i ↦ ⟪v i, (f : WeightedL2 π hπ.pos)⟫_ℝ
    Tendsto (fun N : ℕ ↦ (1 / (N : ℝ)) * finiteSampleVar π hπ P hP fn N) atTop
      (𝓝 (∑ i : Fin m, (a i.succ) ^ 2 * ((1 + ev i.succ) / (1 - ev i.succ)))) ∧
    asymptoticVariance π hπ P hP fn =
      ∑ i : Fin m, (a i.succ) ^ 2 +
        2 * ∑ i : Fin m, (a i.succ) ^ 2 * (ev i.succ / (1 - ev i.succ)) ∧
    asymptoticVariance π hπ P hP fn =
      ∑ i : Fin m, (a i.succ) ^ 2 * ((1 + ev i.succ) / (1 - ev i.succ)) := by
  classical
  have hstat : IsStationary π P := isStationary_of_isReversible hP hrev
  have hm : Module.finrank ℝ (l2ZeroSubspace π hπ.pos) = m := by
    have h := Module.finrank_eq_card_basis v.toBasis
    rw [WeightedL2.finrank_eq, Fintype.card_fin] at h
    rw [WeightedL2.finrank_l2ZeroSubspace hπ]; omega
  have hv_const_of_one (i : Fin (m + 1)) (h1 : ev i = 1) :
      ∃ c : ℝ, v i = c • WeightedL2.constOne π hπ.pos := by
    have hmul : P *ᵥ (v i).toFun = (v i).toFun := by
      simpa [h1] using congrArg WeightedL2.toFun (heig i)
    have hconst := eq_const_of_mulVec_eq_self hπ.pos hstat hP hirr hmul
    obtain ⟨x₀⟩ := hπ.nonempty
    refine ⟨(v i).toFun x₀, ?_⟩
    ext x; simp [hconst x x₀]
  have hev_full (i : Fin (m + 1)) : Module.End.HasEigenvalue (Matrix.toLin' P) (ev i) := by
    refine Module.End.hasEigenvalue_of_hasEigenvector (x := (v i).toFun) ⟨?_, fun h0 ↦ ?_⟩
    · rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply]
      simpa using congrArg WeightedL2.toFun (heig i)
    · have hv0 : v i = 0 := by ext x; exact congrFun h0 x
      have hnorm := v.orthonormal.1 i; rw [hv0, norm_zero] at hnorm; norm_num at hnorm
  have hev_le_one (i : Fin (m + 1)) : ev i ≤ 1 := (reversible_eigenvalue_mem_Icc hP (hev_full i)).2
  have hev0 : ev 0 = 1 := by
    refine le_antisymm (hev_le_one 0) ?_
    have h1_sum : ∑ i : Fin (m + 1), ⟪v i, WeightedL2.constOne π hπ.pos⟫_ℝ ^ 2 = 1 := by
      have hnorm := v.repr.norm_map (WeightedL2.constOne π hπ.pos)
      rw [WeightedL2.norm_constOne hπ.sum_eq_one, EuclideanSpace.norm_eq] at hnorm
      have hsq : Real.sqrt (∑ i, ‖v.repr (WeightedL2.constOne π hπ.pos) i‖ ^ 2) ^ 2 = 1 ^ 2 := by
        rw [hnorm]
      rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), one_pow] at hsq
      simpa [Real.norm_eq_abs, sq_abs, OrthonormalBasis.repr_apply_apply] using hsq
    obtain ⟨i₀, _, hi₀⟩ : ∃ i ∈ Finset.univ, ⟪v i, WeightedL2.constOne π hπ.pos⟫_ℝ ≠ 0 := by
      by_contra hall; push Not at hall
      have h0 : ∑ i : Fin (m + 1), ⟪v i, WeightedL2.constOne π hπ.pos⟫_ℝ ^ 2 = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by simp [hall i (Finset.mem_univ i)]
      linarith
    have hevi₀ : ev i₀ = 1 := by
      have hsym := WeightedL2.isSymmetric_matrixOp_of_isReversible (hπ := hπ.pos) hrev
      have h1 := hsym (v i₀) (WeightedL2.constOne π hπ.pos)
      rw [heig i₀, WeightedL2.matrixOp_constOne hP, inner_smul_left] at h1
      simp only [RCLike.conj_to_real] at h1
      exact sub_eq_zero.mp ((mul_eq_zero.mp (by linarith :
        (ev i₀ - 1) * ⟪v i₀, WeightedL2.constOne π hπ.pos⟫_ℝ = 0)).resolve_right hi₀)
    exact hevi₀ ▸ hev_anti (Fin.zero_le i₀)
  have hev_succ_lt (i : Fin m) : ev i.succ < 1 := by
    refine lt_of_le_of_ne (hev_le_one i.succ) fun h1 ↦ ?_
    obtain ⟨c₀, hc₀⟩ := hv_const_of_one 0 hev0
    obtain ⟨c₁, hc₁⟩ := hv_const_of_one i.succ h1
    have horth := orthonormal_iff_ite.mp v.orthonormal 0 i.succ
    simp only [(Fin.succ_ne_zero i).symm, ↓reduceIte] at horth
    rw [hc₀, hc₁, inner_smul_left, inner_smul_right,
      WeightedL2.inner_constOne_self hπ.sum_eq_one] at horth
    simp only [RCLike.conj_to_real, mul_one] at horth
    rcases mul_eq_zero.mp horth with hc₀_zero | hc₁_zero
    · have hv0 : v 0 = 0 := by rw [hc₀, hc₀_zero, zero_smul]
      have hnorm := v.orthonormal.1 0; rw [hv0, norm_zero] at hnorm; norm_num at hnorm
    · have hv1 : v i.succ = 0 := by rw [hc₁, hc₁_zero, zero_smul]
      have hnorm := v.orthonormal.1 i.succ; rw [hv1, norm_zero] at hnorm; norm_num at hnorm
  have hv_succ_mem (i : Fin m) : v i.succ ∈ l2ZeroSubspace π hπ.pos := by
    rw [WeightedL2.mem_l2ZeroSubspace_iff, ← WeightedL2.inner_constOne]
    have hsym := WeightedL2.isSymmetric_matrixOp_of_isReversible (hπ := hπ.pos) hrev
    have h1 := hsym (v i.succ) (WeightedL2.constOne π hπ.pos)
    rw [heig i.succ, WeightedL2.matrixOp_constOne hP, inner_smul_left] at h1
    simp only [RCLike.conj_to_real] at h1
    exact (mul_eq_zero.mp (by linarith :
      (ev i.succ - 1) * ⟪v i.succ, WeightedL2.constOne π hπ.pos⟫_ℝ = 0)).resolve_left
      (sub_ne_zero.mpr (hev_succ_lt i).ne)
  let w : Fin m → l2ZeroSubspace π hπ.pos := fun i ↦ ⟨v i.succ, hv_succ_mem i⟩
  have hw_orth : Orthonormal ℝ w := by
    rw [orthonormal_iff_ite]
    intro i j
    simpa [w, Fin.succ_inj] using orthonormal_iff_ite.mp v.orthonormal i.succ j.succ
  let bw := orthonormalBasisOfOrthonormal w hw_orth hm
  have hbw_apply (i : Fin m) : (bw i : WeightedL2 π hπ.pos) = v i.succ :=
    congrArg Subtype.val (coe_orthonormalBasisOfOrthonormal w hw_orth hm i)
  have hsum_eq (N : ℕ) (hN : 1 ≤ N) :
      (1 / (N : ℝ)) * finiteSampleVar π hπ P hP (f : WeightedL2 π hπ.pos).toFun N =
        ∑ i : Fin m, (⟪v i.succ, (f : WeightedL2 π hπ.pos)⟫_ℝ) ^ 2 +
          2 * ∑ i : Fin m, (⟪v i.succ, (f : WeightedL2 π hπ.pos)⟫_ℝ) ^ 2 *
            ∑ k ∈ Finset.Icc 1 (N - 1), ((N - k : ℝ) / (N : ℝ)) * (ev i.succ) ^ k := by
    rw [finiteSampleVar_eq_sum_lagAutocov hπ hP hstat f hN]
    have hlag (k : ℕ) :
        lagAutocov π P (f : WeightedL2 π hπ.pos).toFun k =
          ∑ i : Fin m, ⟪v i.succ, (f : WeightedL2 π hπ.pos)⟫_ℝ ^ 2 * (ev i.succ) ^ k := by
      let T₀ := WeightedL2.matrixOpZero π hπ.pos P hstat
      have hT₀_w (i : Fin m) : T₀ (bw i) = ev i.succ • bw i := by
        ext x; simpa [T₀, hbw_apply i] using congrFun (congrArg WeightedL2.toFun (heig i.succ)) x
      have hT₀_pow_w (k : ℕ) (i : Fin m) : (T₀ ^ k) (bw i) = (ev i.succ) ^ k • bw i := by
        induction k with
        | zero => simp
        | succ k ih =>
          rw [pow_succ', Module.End.mul_eq_comp, LinearMap.comp_apply,
            ih, map_smul, hT₀_w, smul_smul, pow_succ]
      have hf_exp : f = ∑ i : Fin m, bw.repr f i • bw i := (bw.sum_repr f).symm
      have hpow_f : (T₀ ^ k) f = ∑ i : Fin m, (bw.repr f i * (ev i.succ) ^ k) • bw i := by
        conv_lhs => rw [hf_exp]
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_smul, hT₀_pow_w, smul_smul]
      rw [lagAutocov_eq_inner_pow hπ hstat f k]
      change ⟪f, (T₀ ^ k) f⟫_ℝ = _
      nth_rw 1 [hf_exp]
      rw [hpow_f]
      simp_rw [inner_sum, sum_inner, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have horth_i : ∀ j ∈ Finset.univ, j ≠ i →
          bw.repr f j * (bw.repr f i * (ev i.succ) ^ k * ⟪bw j, bw i⟫_ℝ) = 0 := by
        intro j _ hji
        have h0 := orthonormal_iff_ite.mp bw.orthonormal j i
        simp only [hji, ↓reduceIte] at h0; simp [h0]
      rw [Finset.sum_eq_single i horth_i (fun h ↦ absurd (Finset.mem_univ i) h)]
      have h1 := orthonormal_iff_ite.mp bw.orthonormal i i
      simp only [↓reduceIte] at h1
      have hrepr_i : bw.repr f i = ⟪v i.succ, (f : WeightedL2 π hπ.pos)⟫_ℝ := by
        rw [bw.repr_apply_apply]
        exact congrArg (⟪·, (f : WeightedL2 π hπ.pos)⟫_ℝ) (hbw_apply i)
      rw [h1, hrepr_i]; ring
    rw [hlag 0]
    simp_rw [pow_zero, mul_one, hlag, Finset.mul_sum]
    rw [Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  have hev_succ_ge (i : Fin m) : -1 ≤ ev i.succ :=
    (reversible_eigenvalue_mem_Icc hP (hev_full i.succ)).1
  have htendsto_add :
      Tendsto (fun N : ℕ ↦
        (1 / (N : ℝ)) * finiteSampleVar π hπ P hP (f : WeightedL2 π hπ.pos).toFun N) atTop
        (𝓝 (∑ i : Fin m, ⟪v i.succ, (f : WeightedL2 π hπ.pos)⟫_ℝ ^ 2 +
          2 * ∑ i : Fin m, ⟪v i.succ, (f : WeightedL2 π hπ.pos)⟫_ℝ ^ 2 *
            (ev i.succ / (1 - ev i.succ)))) := by
    refine Tendsto.congr' ?_ (tendsto_const_nhds.add (tendsto_const_nhds.mul
      (tendsto_finsetSum Finset.univ fun i _ ↦
        tendsto_const_nhds.mul (cesaro_eigenvalue_tendsto (ev i.succ)
          (hev_succ_ge i) (hev_succ_lt i)))))
    filter_upwards [eventually_ge_atTop 1] with N hN
    exact (hsum_eq N hN).symm
  have halg :
      (∑ i : Fin m, ⟪v i.succ, (f : WeightedL2 π hπ.pos)⟫_ℝ ^ 2 +
        2 * ∑ i : Fin m, ⟪v i.succ, (f : WeightedL2 π hπ.pos)⟫_ℝ ^ 2 *
          (ev i.succ / (1 - ev i.succ))) =
      ∑ i : Fin m, ⟪v i.succ, (f : WeightedL2 π hπ.pos)⟫_ℝ ^ 2 *
        ((1 + ev i.succ) / (1 - ev i.succ)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hne : 1 - ev i.succ ≠ 0 := sub_ne_zero.mpr (hev_succ_lt i).ne'
    field_simp [hne]; ring
  have htendsto_comb := halg ▸ htendsto_add
  exact ⟨htendsto_comb,
    asymptoticVariance_eq_of_tendsto hπ hP (f : WeightedL2 π hπ.pos).toFun htendsto_add,
    asymptoticVariance_eq_of_tendsto hπ hP (f : WeightedL2 π hπ.pos).toFun htendsto_comb⟩

/-- **Zero asymptotic variance on period-2 alternating eigenvectors** (Section 3, lines 584–589):
If $P f = -f$ for an irreducible reversible transition matrix $P$, then $v(f, P) = 0$. -/
theorem asymptoticVariance_eq_zero_of_neg_one_eigenvector {π : S → ℝ} (hπ : IsPosProbDist π)
    {P : Matrix S S ℝ} (hP : IsTransitionMatrix P) (hrev : IsReversible π P)
    (hirr : P.IsIrreducible) {f : S → ℝ} (hf : P *ᵥ f = (-1 : ℝ) • f) :
    asymptoticVariance π hπ P hP f = 0 := by
  classical
  have hstat : IsStationary π P := isStationary_of_isReversible hP hrev
  have hf_zero : (⟨f⟩ : WeightedL2 π hπ.pos) ∈ l2ZeroSubspace π hπ.pos := by
    rw [WeightedL2.mem_l2ZeroSubspace_iff, ← WeightedL2.inner_constOne]
    have hsym := WeightedL2.isSymmetric_matrixOp_of_isReversible (hπ := hπ.pos) hrev
    have h1 := hsym ⟨f⟩ (WeightedL2.constOne π hπ.pos)
    have hPf : WeightedL2.matrixOp π hπ.pos P ⟨f⟩ = (-1 : ℝ) • (⟨f⟩ : WeightedL2 π hπ.pos) := by
      ext x; exact congrFun hf x
    rw [hPf, WeightedL2.matrixOp_constOne hP, inner_smul_left] at h1
    simp only [RCLike.conj_to_real] at h1
    linarith
  let f₀ : l2ZeroSubspace π hπ.pos := ⟨⟨f⟩, hf_zero⟩
  have hm := WeightedL2.finrank_l2ZeroSubspace hπ
  let hT := WeightedL2.isSymmetric_matrixOpZero (hπ := hπ.pos) hstat hrev
  let b := hT.eigenvectorBasis hm
  let ev := hT.eigenvalues hm
  have hT₀f : WeightedL2.matrixOpZero π hπ.pos P hstat f₀ = (-1 : ℝ) • f₀ := by
    ext x; exact congrFun hf x
  have hsum := asymptoticVariance_eq_sum_l2Zero hπ hP hstat hrev hirr hm f₀
  change asymptoticVariance π hπ P hP (f₀ : WeightedL2 π hπ.pos).toFun = 0
  rw [hsum]
  dsimp only
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  by_cases hev : ev i = -1
  · have h1p : 1 + ev i = 0 := by linarith
    dsimp [ev] at h1p
    simp [h1p]
  · have hinner : b.repr f₀ i = 0 := by
      rw [b.repr_apply_apply]
      have h1 := hT (b i) f₀
      rw [hT.apply_eigenvectorBasis hm i, hT₀f, inner_smul_left, inner_smul_right] at h1
      simp only [RCLike.conj_to_real] at h1
      have hmul : (ev i + 1) * ⟪b i, f₀⟫_ℝ = 0 := by
        change ev i * ⟪b i, f₀⟫_ℝ = (-1) * ⟪b i, f₀⟫_ℝ at h1; linarith
      exact (mul_eq_zero.mp hmul).resolve_left (by intro h0; apply hev; linarith)
    dsimp [b] at hinner
    simp [hinner]

/-- **Asymptotic variance for i.i.d. sampling** (Section 2, lines 414–419; Section 5, line 1252):
For $\Pi(x, y) = \pi(y)$ and $f \in L^2_0(\pi)$, $v(f, \Pi) = \langle f, f \rangle_\pi$. -/
theorem asymptoticVariance_iidMatrix {π : S → ℝ} (hπ : IsPosProbDist π)
    (f : l2ZeroSubspace π hπ.pos) :
    asymptoticVariance π hπ (iidMatrix π) (iidMatrix_isTransitionMatrix hπ)
      (f : WeightedL2 π hπ.pos).toFun =
      ⟪(f : WeightedL2 π hπ.pos), (f : WeightedL2 π hπ.pos)⟫_ℝ := by
  classical
  let Q := iidMatrix π
  have hQ := iidMatrix_isTransitionMatrix hπ
  have hrev := iidMatrix_isReversible π
  have hstat := isStationary_of_isReversible hQ hrev
  have hirr := iidMatrix_isIrreducible hπ.pos
  have hm := WeightedL2.finrank_l2ZeroSubspace hπ
  let hT := WeightedL2.isSymmetric_matrixOpZero (hπ := hπ.pos) hstat hrev
  let b := hT.eigenvectorBasis hm
  let ev := hT.eigenvalues hm
  have hev0 (i : Fin (Fintype.card S - 1)) : hT.eigenvalues hm i = 0 := by
    have hmul : WeightedL2.matrixOpZero π hπ.pos Q hstat (b i) = (hT.eigenvalues hm i) • b i :=
      hT.apply_eigenvectorBasis hm i
    have h0 : WeightedL2.matrixOpZero π hπ.pos Q hstat (b i) = 0 := by
      rw [WeightedL2.matrixOpZero_iidMatrix_eq_zero hπ, LinearMap.zero_apply]
    rw [h0] at hmul
    have hnorm : ‖(hT.eigenvalues hm i) • b i‖ = ‖(0 : l2ZeroSubspace π hπ.pos)‖ := by rw [← hmul]
    rw [norm_smul, b.orthonormal.1 i, mul_one, norm_zero, norm_eq_zero] at hnorm
    exact hnorm
  rw [asymptoticVariance_eq_sum_l2Zero hπ hQ hstat hrev hirr hm f]
  dsimp only [hT, b, ev]
  simp_rw [hev0, add_zero, sub_zero, div_one, mul_one]
  have hparseval := b.repr.norm_map f
  rw [EuclideanSpace.norm_eq] at hparseval
  have hsq : ‖f‖ ^ 2 = Real.sqrt (∑ i, ‖b.repr f i‖ ^ 2) ^ 2 := by rw [← hparseval]
  rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), ← real_inner_self_eq_norm_sq] at hsq
  simpa [Real.norm_eq_abs, sq_abs] using hsq.symm

private lemma summable_eigenbasis_term {π : S → ℝ} (hπ : IsPosProbDist π)
    {P : Matrix S S ℝ} (hP : IsTransitionMatrix P) (hstat : IsStationary π P)
    (hrev : IsReversible π P) (hirr : P.IsIrreducible) (haper : IsAperiodicMatrix P)
    (f : l2ZeroSubspace π hπ.pos) (i : Fin (Fintype.card S - 1)) :
    let hm := WeightedL2.finrank_l2ZeroSubspace hπ
    let hT := WeightedL2.isSymmetric_matrixOpZero (hπ := hπ.pos) hstat hrev
    let b := hT.eigenvectorBasis hm
    let ev := hT.eigenvalues hm
    Summable (fun k : ℕ ↦ (b.repr f i) ^ 2 * (ev i) ^ (k + 1)) := by
  intro hm hT b ev
  have habs : |ev i| < 1 :=
    abs_eigenvalue_lt_one_on_l2Zero hπ.pos hstat hP hrev hirr haper
      (hT.hasEigenvalue_eigenvalues hm i)
  have hgeom : Summable (fun k : ℕ ↦ (ev i) ^ k * ev i) :=
    (summable_geometric_of_abs_lt_one habs).mul_right (ev i)
  have hmul : Summable (fun k : ℕ ↦ (b.repr f i) ^ 2 * ((ev i) ^ k * ev i)) :=
    hgeom.mul_left ((b.repr f i) ^ 2)
  simpa [pow_succ] using hmul

/-- **Proposition 2** (`\label{onelagproposition}`, lines 598–612):
For a reversible, irreducible, aperiodic Markov chain $P$ on a finite state space $S$ with
stationary distribution $\pi$, and any $f \in L^2_0(\pi)$, the lag-$k$ autocovariances are
summable and
$$v(f, P) = \gamma_0 + 2 \sum_{k=1}^\infty \gamma_k.$$ -/
theorem summable_lagAutocov [DecidableEq S] {π : S → ℝ} (hπ : IsPosProbDist π)
    {P : Matrix S S ℝ} (hP : IsTransitionMatrix P) (hstat : IsStationary π P)
    (hrev : IsReversible π P) (hirr : P.IsIrreducible) (haper : IsAperiodicMatrix P)
    (f : l2ZeroSubspace π hπ.pos) :
    Summable (fun k : ℕ ↦ lagAutocov π P (f : WeightedL2 π hπ.pos).toFun (k + 1)) := by
  classical
  have hm := WeightedL2.finrank_l2ZeroSubspace hπ
  simp_rw [lagAutocov_eq_sum_eigenbasis hπ hstat hrev hm f]
  exact summable_sum fun i _ ↦ summable_eigenbasis_term hπ hP hstat hrev hirr haper f i

theorem onelagproposition [DecidableEq S] {π : S → ℝ} (hπ : IsPosProbDist π) {P : Matrix S S ℝ}
    (hP : IsTransitionMatrix P) (hstat : IsStationary π P) (hrev : IsReversible π P)
    (hirr : P.IsIrreducible) (haper : IsAperiodicMatrix P)
    (f : l2ZeroSubspace π hπ.pos) :
    asymptoticVariance π hπ P hP (f : WeightedL2 π hπ.pos).toFun =
      lagAutocov π P (f : WeightedL2 π hπ.pos).toFun 0 +
        2 * ∑' k : ℕ, lagAutocov π P (f : WeightedL2 π hπ.pos).toFun (k + 1) := by
  classical
  have hm := WeightedL2.finrank_l2ZeroSubspace hπ
  let hT := WeightedL2.isSymmetric_matrixOpZero (hπ := hπ.pos) hstat hrev
  let b := hT.eigenvectorBasis hm
  let ev := hT.eigenvalues hm
  have htsum_eq :
      (∑' k : ℕ, lagAutocov π P (f : WeightedL2 π hπ.pos).toFun (k + 1)) =
        ∑ i, (b.repr f i) ^ 2 * (ev i / (1 - ev i)) := by
    simp_rw [lagAutocov_eq_sum_eigenbasis hπ hstat hrev hm f]
    rw [Summable.tsum_finsetSum fun i _ ↦ summable_eigenbasis_term hπ hP hstat hrev hirr haper f i]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have habs : |ev i| < 1 :=
      abs_eigenvalue_lt_one_on_l2Zero hπ.pos hstat hP hrev hirr haper
        (hT.hasEigenvalue_eigenvalues hm i)
    have hgeom : (∑' k : ℕ, (ev i) ^ (k + 1)) = ev i / (1 - ev i) := by
      have hmul : (∑' k : ℕ, ev i * (ev i) ^ k) = ev i * ∑' k : ℕ, (ev i) ^ k := tsum_mul_left
      simp_rw [pow_succ', hmul, tsum_geometric_of_abs_lt_one habs, div_eq_mul_inv]
    rw [tsum_mul_left, hgeom]
  have h0 : lagAutocov π P (f : WeightedL2 π hπ.pos).toFun 0 = ∑ i, (b.repr f i) ^ 2 := by
    simpa using lagAutocov_eq_sum_eigenbasis hπ hstat hrev hm f 0
  rw [asymptoticVariance_eq_add_two_mul_sum_l2Zero hπ hP hstat hrev hirr hm f, h0, htsum_eq]

end SpectralAsymptoticVariance

end Papers.arxiv_2305_18268
