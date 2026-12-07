module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xi Chen, Cassandra Marcussen, "Uniformity
   Testing over Hypergrids with Subcube Conditioning", arXiv:2302.09013 (v2),
   https://arxiv.org/abs/2302.09013. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_09013.SubcubeCombinators

/-!
# Unconditional Base-Case Uniformity Tester over Hypergrids

Unconditional subcube-conditioning uniformity tester for `SubCondUni` when `(n, ε)` violates
Equation `(\ref{equation11})` (or when `n = 1`), avoiding external reliance on `\cite{BCSV}`
and keeping the main theorem under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

- **1D collision uniformity tester** (`collisionTest1DAlg`, `collisionTest1D_performance`): an
  $O(\sqrt{L}/\delta^2)$-sample U-statistic tester distinguishing the uniform distribution on
  $\mathbb{Z}_L$ from $\delta$-far distributions in total variation distance.
- **Unconditional base-case hypergrid tester** (`baseUniformityAlg`,
  `baseUniformityAlg_performance`, `baseUniformityAlg_queryCost_of_not_eq11`,
  `baseUniformityAlg_queryCost_of_not_eq11_polylog`): dyadic-bucketed prefix-conditioning tester
  with query complexity $O(n^2 \sqrt{m} \log^2(4n/\varepsilon) / \varepsilon^2)$, which specializes
  to $\widetilde{O}(\sqrt{m}/\varepsilon^2)$ whenever `(\ref{equation11})` fails.

## Main declarations

- `Papers.arxiv_2302_09013.collisionTest1DSampleCount`,
  `Papers.arxiv_2302_09013.collisionTest1DAlg`,
  `Papers.arxiv_2302_09013.collisionTest1D_performance`
- `Papers.arxiv_2302_09013.baseUniformityNumScales`,
  `Papers.arxiv_2302_09013.baseUniformityStageSamples`,
  `Papers.arxiv_2302_09013.baseUniformityReps`,
  `Papers.arxiv_2302_09013.baseUniformityAlg`,
  `Papers.arxiv_2302_09013.baseUniformityAlg_performance`,
  `Papers.arxiv_2302_09013.baseUniformityAlg_queryCost_of_not_eq11`,
  `Papers.arxiv_2302_09013.baseUniformityAlg_queryCost_of_not_eq11_polylog`

## Source correspondence

- Section 2 (`main.tex:446-450, 493-506`, eqs. `\ref{equation11}`, `\ref{equation12}`) and
  Appendix A (`main.tex:1580-1582, 1608-1609`): `baseUniformityAlg`,
  `baseUniformityAlg_performance`, `baseUniformityAlg_queryCost_of_not_eq11_polylog`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2302_09013

open Finset ProbabilityTheory
open scoped BigOperators

/-! ### 1. 1D collision uniformity tester (`collisionTest1DAlg`) -/

section CollisionTest1D

/-- Sample count used by `collisionTest1DAlg` on $\mathbb{Z}_L$ at TV threshold `δ`. -/
noncomputable def collisionTest1DSampleCount (L : ℕ) (δ : ℝ) : ℕ :=
  let δ₀ := min (max δ 0) 1
  max 40 ⌈100 * √(L : ℝ) / δ₀ ^ 2⌉₊

lemma collisionTest1DSampleCount_def (L : ℕ) (δ : ℝ) :
    collisionTest1DSampleCount L δ =
      max 40 ⌈100 * √(L : ℝ) / (min (max δ 0) 1) ^ 2⌉₊ := by rfl

/-- Unconditional 1D collision-based uniformity tester on $\mathbb{Z}_L$ using `uStat`. -/
noncomputable def collisionTest1DAlg (L : ℕ) (δ : ℝ) : SampleAlg (ZMod L) :=
  let δ₀ := min (max δ 0) 1
  SampleAlg.ofBatch (collisionTest1DSampleCount L δ) fun xs ↦
    decide (uStat (fun x y : ZMod L ↦ if x = y then (1 : ℝ) else 0) xs <
      (L : ℝ)⁻¹ + 2 * δ₀ ^ 2 / (L : ℝ))

lemma collisionTest1DAlg_def (L : ℕ) (δ : ℝ) :
    collisionTest1DAlg L δ =
      SampleAlg.ofBatch (collisionTest1DSampleCount L δ) fun xs ↦
        decide (uStat (fun x y : ZMod L ↦ if x = y then (1 : ℝ) else 0) xs <
          (L : ℝ)⁻¹ + 2 * (min (max δ 0) 1) ^ 2 / (L : ℝ)) := by rfl

private def eqKernel (L : ℕ) (x y : ZMod L) : ℝ := if x = y then 1 else 0

private lemma eqKernel_comm (L : ℕ) (x y : ZMod L) : eqKernel L x y = eqKernel L y x := by
  dsimp [eqKernel]; split_ifs with h1 h2 h2 <;> first | rfl | exact absurd h1.symm h2 |
    exact absurd h2.symm h1

private lemma eqKernel_sq (L : ℕ) (x y : ZMod L) : (eqKernel L x y) ^ 2 = eqKernel L x y := by
  dsimp [eqKernel]; split_ifs <;> norm_num

private lemma expectPMF_eqKernel (L : ℕ) [NeZero L] (q : PMF (ZMod L)) (x : ZMod L) :
    expectPMF q (eqKernel L x) = q.toProbDist x := by
  rw [expectPMF_def, Finset.sum_eq_single x]
  · simp [eqKernel]
  · intro y _ hyx; simp [eqKernel, Ne.symm hyx]
  · intro hx; exact absurd (mem_univ x) hx

private lemma sum_sq_eq_inv_add_l2Sq (L : ℕ) [NeZero L] (q : PMF (ZMod L)) :
    ∑ a : ZMod L, (q.toProbDist a) ^ 2 =
      (L : ℝ)⁻¹ + ∑ a : ZMod L, (q.toProbDist a - (L : ℝ)⁻¹) ^ 2 := by
  have hL0 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
  have hpt (a : ZMod L) : (q.toProbDist a - (L : ℝ)⁻¹) ^ 2 =
      (q.toProbDist a) ^ 2 - 2 * (L : ℝ)⁻¹ * q.toProbDist a + ((L : ℝ)⁻¹) ^ 2 := by ring
  simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    q.isProbDist_toProbDist.sum_eq_one, Finset.sum_const, Finset.card_univ, ZMod.card,
    nsmul_eq_mul]
  field_simp [hL0]; ring

private lemma four_mul_sq_tvDistUniform_le (L : ℕ) [NeZero L] (q : PMF (ZMod L)) :
    4 * (tvDistUniform q) ^ 2 / (L : ℝ) ≤ ∑ a : ZMod L, (q.toProbDist a - (L : ℝ)⁻¹) ^ 2 := by
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne L))
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset (ZMod L))
    (fun _ ↦ (1 : ℝ)) (fun a ↦ |q.toProbDist a - (L : ℝ)⁻¹|)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul,
    mul_one, sq_abs] at hcs
  have htv : 2 * tvDistUniform q = ∑ a : ZMod L, |q.toProbDist a - (L : ℝ)⁻¹| := by
    rw [tvDistUniform_def, tvDistPMF_def]; simp_rw [toProbDist_uniformPMF, ZMod.card]; ring
  rw [← htv, mul_pow] at hcs; rw [div_le_iff₀ hLpos]; linarith

private lemma collision1D_var_term1_le (L : ℕ) [NeZero L] (q : PMF (ZMod L)) :
    let Δ := ∑ a : ZMod L, (q.toProbDist a - (L : ℝ)⁻¹) ^ 2
    expectPMF q (fun x ↦ (expectPMF q (eqKernel L x) - ((L : ℝ)⁻¹ + Δ)) ^ 2) ≤
      Δ / (L : ℝ) + Δ * √Δ := by
  intro Δ
  have hmean : expectPMF q (fun x ↦ q.toProbDist x - (L : ℝ)⁻¹) = Δ := by
    rw [expectPMF_sub, expectPMF_const, expectPMF_def]; simp_rw [← sq]
    rw [sum_sq_eq_inv_add_l2Sq L q]; ring
  have hvar : expectPMF q (fun x ↦ (q.toProbDist x - ((L : ℝ)⁻¹ + Δ)) ^ 2) =
      expectPMF q (fun x ↦ (q.toProbDist x - (L : ℝ)⁻¹) ^ 2) - Δ ^ 2 := by
    have hpt (x : ZMod L) : (q.toProbDist x - ((L : ℝ)⁻¹ + Δ)) ^ 2 =
        (q.toProbDist x - (L : ℝ)⁻¹) ^ 2 - 2 * Δ * (q.toProbDist x - (L : ℝ)⁻¹) + Δ ^ 2 := by ring
    rw [show (fun x ↦ (q.toProbDist x - ((L : ℝ)⁻¹ + Δ)) ^ 2) = _ from funext hpt,
      expectPMF_add, expectPMF_sub, expectPMF_const_mul, expectPMF_const, hmean]; ring
  have hexp_pt : expectPMF q (fun x ↦ (q.toProbDist x - (L : ℝ)⁻¹) ^ 2) =
      Δ / (L : ℝ) + ∑ a : ZMod L, (q.toProbDist a - (L : ℝ)⁻¹) ^ 3 := by
    rw [expectPMF_def]
    have hpt (a : ZMod L) : q.toProbDist a * (q.toProbDist a - (L : ℝ)⁻¹) ^ 2 =
        (L : ℝ)⁻¹ * (q.toProbDist a - (L : ℝ)⁻¹) ^ 2 + (q.toProbDist a - (L : ℝ)⁻¹) ^ 3 := by ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]; change (L : ℝ)⁻¹ * Δ + _ = _; ring
  have hcube : ∑ a : ZMod L, (q.toProbDist a - (L : ℝ)⁻¹) ^ 3 ≤ Δ * √Δ := by
    calc ∑ a : ZMod L, (q.toProbDist a - (L : ℝ)⁻¹) ^ 3
        ≤ ∑ a : ZMod L, √Δ * (q.toProbDist a - (L : ℝ)⁻¹) ^ 2 := by
          refine Finset.sum_le_sum fun a _ ↦ ?_
          have hsq := Finset.single_le_sum (fun b _ ↦ sq_nonneg (q.toProbDist b - (L : ℝ)⁻¹))
            (mem_univ a)
          have hle : q.toProbDist a - (L : ℝ)⁻¹ ≤ √Δ :=
            (le_abs_self _).trans (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hsq)
          rw [show (q.toProbDist a - (L : ℝ)⁻¹) ^ 3 =
              (q.toProbDist a - (L : ℝ)⁻¹) * (q.toProbDist a - (L : ℝ)⁻¹) ^ 2 by ring]
          exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)
      _ = Δ * √Δ := by rw [← Finset.mul_sum]; change √Δ * Δ = Δ * √Δ; ring
  simp_rw [expectPMF_eqKernel]; rw [hvar]; nlinarith [sq_nonneg Δ]

private lemma collision1D_var_term2_le (L : ℕ) [NeZero L] (q : PMF (ZMod L)) :
    let μ := expectPMF q (fun x ↦ expectPMF q (eqKernel L x))
    expectPMF q (fun x ↦ expectPMF q (fun y ↦
      (eqKernel L x y - expectPMF q (eqKernel L x) -
        expectPMF q (eqKernel L y) + μ) ^ 2)) ≤ 4 * μ := by
  intro μ; simp_rw [expectPMF_eqKernel]
  have hpt (x y : ZMod L) :
      (eqKernel L x y - q.toProbDist x - q.toProbDist y + μ) ^ 2 ≤
        2 * (eqKernel L x y - q.toProbDist x) ^ 2 + 2 * (q.toProbDist y - μ) ^ 2 := by
    have hs : eqKernel L x y - q.toProbDist x - q.toProbDist y + μ =
        (eqKernel L x y - q.toProbDist x) - (q.toProbDist y - μ) := by ring
    rw [hs]; nlinarith [sq_nonneg ((eqKernel L x y - q.toProbDist x) + (q.toProbDist y - μ))]
  have hrow1 (x : ZMod L) :
      expectPMF q (fun y ↦ (eqKernel L x y - q.toProbDist x) ^ 2) ≤ q.toProbDist x := by
    have hpt1 (y : ZMod L) : (eqKernel L x y - q.toProbDist x) ^ 2 =
        eqKernel L x y - 2 * q.toProbDist x * eqKernel L x y + (q.toProbDist x) ^ 2 := by
      have hsq := eqKernel_sq L x y; nlinarith [sq (eqKernel L x y)]
    rw [show (fun y ↦ (eqKernel L x y - q.toProbDist x) ^ 2) = _ from funext hpt1,
      expectPMF_add, expectPMF_sub, expectPMF_const_mul, expectPMF_const, expectPMF_eqKernel]
    nlinarith [sq_nonneg (q.toProbDist x)]
  have hmean : expectPMF q (fun y ↦ q.toProbDist y) = μ := by simp_rw [μ, expectPMF_eqKernel]
  have hrow2 : expectPMF q (fun y ↦ (q.toProbDist y - μ) ^ 2) ≤ μ := by
    have hpt2 (y : ZMod L) : (q.toProbDist y - μ) ^ 2 =
        (q.toProbDist y) ^ 2 - 2 * μ * q.toProbDist y + μ ^ 2 := by ring
    rw [show (fun y ↦ (q.toProbDist y - μ) ^ 2) = _ from funext hpt2,
      expectPMF_add, expectPMF_sub, expectPMF_const_mul, expectPMF_const, hmean]
    have hsq_le : expectPMF q (fun y ↦ (q.toProbDist y) ^ 2) ≤ μ := by
      rw [← hmean]; refine expectPMF_mono q fun y ↦ ?_
      have hy0 := q.toProbDist_nonneg y; have hy1 := q.isProbDist_toProbDist.le_one y; nlinarith
    nlinarith [sq_nonneg μ]
  calc expectPMF q (fun x ↦ expectPMF q (fun y ↦
        (eqKernel L x y - q.toProbDist x - q.toProbDist y + μ) ^ 2))
      ≤ expectPMF q (fun x ↦ 2 * expectPMF q (fun y ↦ (eqKernel L x y - q.toProbDist x) ^ 2) +
          2 * expectPMF q (fun y ↦ (q.toProbDist y - μ) ^ 2)) := by
        refine expectPMF_mono q fun x ↦ ?_
        rw [← expectPMF_const_mul, ← expectPMF_const_mul, ← expectPMF_add]
        exact expectPMF_mono q fun y ↦ hpt x y
    _ ≤ expectPMF q (fun x ↦ 2 * q.toProbDist x + 2 * μ) :=
        expectPMF_mono q fun x ↦ add_le_add (mul_le_mul_of_nonneg_left (hrow1 x) (by norm_num))
          (mul_le_mul_of_nonneg_left hrow2 (by norm_num))
    _ = 4 * μ := by rw [expectPMF_add, expectPMF_const_mul, expectPMF_const, hmean]; ring

private lemma collision1D_soundness_algebra {N_r L_r Δ δ : ℝ}
    (hL1 : 1 ≤ L_r) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hN40 : 40 ≤ N_r) (hN_lb : 100 * √L_r / δ ^ 2 ≤ N_r) (hΔ : 4 * δ ^ 2 / L_r ≤ Δ) :
    ((4 / N_r) * (Δ / L_r + Δ * √Δ) + (2 / (N_r * (N_r - 1))) * (4 * (L_r⁻¹ + Δ))) /
        (Δ / 2) ^ 2 ≤ 1 / 4 := by
  have hLpos : 0 < L_r := by linarith
  have hsqrtL1 : 1 ≤ √L_r := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hL1
  have hNpos : 0 < N_r := by linarith
  have hdenN : 0 < N_r * (N_r - 1) := by nlinarith
  have hΔpos : 0 < Δ := lt_of_lt_of_le (by positivity) hΔ
  have hNLΔ : 400 ≤ N_r * L_r * Δ := by
    have hN_inv : 100 / δ ^ 2 ≤ N_r :=
      (div_le_div_of_nonneg_right (by linarith) (sq_nonneg δ)).trans hN_lb
    have hLΔ : 4 * δ ^ 2 ≤ L_r * Δ := by linarith [(div_le_iff₀ hLpos).mp hΔ]
    have h1 := mul_le_mul hN_inv hLΔ (by positivity) (by positivity)
    have h2 : (100 / δ ^ 2) * (4 * δ ^ 2) = 400 := by field_simp [hδ0.ne']; ring
    linarith
  have hNsqrtΔ : 200 ≤ N_r * √Δ := by
    have hsqrtΔ : 2 * δ / √L_r ≤ √Δ := by
      have h1 : (2 * δ / √L_r) ^ 2 = 4 * δ ^ 2 / L_r := by
        rw [div_pow, mul_pow, Real.sq_sqrt hLpos.le]; ring
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * δ / √L_r), h1]; exact Real.sqrt_le_sqrt hΔ
    have h1 := mul_le_mul hN_lb hsqrtΔ (by positivity) (by positivity)
    have h2 : (100 * √L_r / δ ^ 2) * (2 * δ / √L_r) = 200 / δ := by
      field_simp [hδ0.ne', (by positivity : 0 < √L_r)]; ring
    have h3 : 200 ≤ 200 / δ := by rw [le_div_iff₀ hδ0]; nlinarith
    linarith
  have hNN_lb : 5000 * L_r / δ ^ 4 ≤ N_r * (N_r - 1) := by
    have hsq : 10000 * L_r / δ ^ 4 ≤ N_r ^ 2 := by
      have h1 := pow_le_pow_left₀ (by positivity) hN_lb 2
      have h2 : (100 * √L_r / δ ^ 2) ^ 2 = 10000 * L_r / δ ^ 4 := by
        rw [div_pow, mul_pow, Real.sq_sqrt hLpos.le]; ring
      linarith
    have hhalf : N_r ^ 2 ≤ 2 * (N_r * (N_r - 1)) := by
      nlinarith [mul_nonneg hNpos.le (by linarith : 0 ≤ N_r - 2)]
    linarith [show 5000 * L_r / δ ^ 4 = (10000 * L_r / δ ^ 4) / 2 by ring]
  have hNNLΔ : 80000 ≤ N_r * (N_r - 1) * L_r * Δ ^ 2 := by
    have hΔsq : 16 * δ ^ 4 / L_r ^ 2 ≤ Δ ^ 2 := by
      have h1 := pow_le_pow_left₀ (by positivity) hΔ 2
      linarith [show (4 * δ ^ 2 / L_r) ^ 2 = 16 * δ ^ 4 / L_r ^ 2 by ring]
    have hLΔsq : 16 * δ ^ 4 / L_r ≤ L_r * Δ ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_left hΔsq hLpos.le
      have h2 : L_r * (16 * δ ^ 4 / L_r ^ 2) = 16 * δ ^ 4 / L_r := by field_simp [hLpos.ne']
      linarith
    have h1 := mul_le_mul hNN_lb hLΔsq (by positivity) (by positivity)
    have h2 : (5000 * L_r / δ ^ 4) * (16 * δ ^ 4 / L_r) = 80000 := by
      field_simp [hδ0.ne', hLpos.ne']; ring
    linarith
  have hNNΔ : 20000 ≤ N_r * (N_r - 1) * Δ := by
    have h1 := mul_le_mul hNN_lb hΔ (by positivity) (by positivity)
    have h2 : (5000 * L_r / δ ^ 4) * (4 * δ ^ 2 / L_r) = 20000 / δ ^ 2 := by
      field_simp [hδ0.ne', hLpos.ne']; ring
    have h3 : 20000 ≤ 20000 / δ ^ 2 := by rw [le_div_iff₀ (sq_pos_of_pos hδ0)]; nlinarith
    linarith
  have hp1 : 16 / (N_r * L_r * Δ) ≤ 1 / 25 := by rw [div_le_iff₀ (by positivity)]; linarith
  have hp2 : 16 / (N_r * √Δ) ≤ 2 / 25 := by rw [div_le_iff₀ (by positivity)]; linarith
  have hp3 : 32 / (N_r * (N_r - 1) * L_r * Δ ^ 2) ≤ 1 / 2500 := by
    rw [div_le_iff₀ (by positivity)]; linarith
  have hp4 : 32 / (N_r * (N_r - 1) * Δ) ≤ 4 / 2500 := by
    rw [div_le_iff₀ (by positivity)]; linarith
  have hid : ((4 / N_r) * (Δ / L_r + Δ * √Δ) + (2 / (N_r * (N_r - 1))) * (4 * (L_r⁻¹ + Δ))) /
      (Δ / 2) ^ 2 = 16 / (N_r * L_r * Δ) + 16 / (N_r * √Δ) +
        32 / (N_r * (N_r - 1) * L_r * Δ ^ 2) + 32 / (N_r * (N_r - 1) * Δ) := by
    have hsqrt_ne : √Δ ≠ 0 := (Real.sqrt_pos.mpr hΔpos).ne'
    field_simp [hNpos.ne', hLpos.ne', hdenN.ne', hΔpos.ne', hsqrt_ne]
    ring_nf; rw [Real.sq_sqrt hΔpos.le]; ring
  rw [hid]; linarith

/-- Completeness and soundness guarantee for `collisionTest1DAlg`. -/
theorem collisionTest1D_performance (L : ℕ) [NeZero L] {δ : ℝ} (hδ : 0 < δ) :
    (collisionTest1DAlg L δ).sampleCost ≤
        max 40 ⌈100 * √(L : ℝ) / (min (max δ 0) 1) ^ 2⌉₊ ∧
      (2 / 3 : ℝ) ≤ (collisionTest1DAlg L δ).acceptProb (uniformPMF (ZMod L)) ∧
      ∀ q : PMF (ZMod L), δ ≤ tvDistUniform q →
        (2 / 3 : ℝ) ≤ (collisionTest1DAlg L δ).rejectProb q := by
  let δ₀ := min (max δ 0) 1
  let N := collisionTest1DSampleCount L δ
  have hδ₀_pos : 0 < δ₀ := lt_min (lt_max_of_lt_left hδ) zero_lt_one
  have hL1 : (1 : ℝ) ≤ L := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero (NeZero.ne L))
  have hLpos : (0 : ℝ) < L := by linarith
  have hN40 : 40 ≤ N := le_max_left _ _
  have hN2 : 2 ≤ N := le_trans (by norm_num) hN40
  have hN_lb : 100 * √(L : ℝ) / δ₀ ^ 2 ≤ (N : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 40 _))
  have hNpos : (0 : ℝ) < N := by positivity
  have hN40_r : (40 : ℝ) ≤ N := by exact_mod_cast hN40
  have hNm1_pos : (0 : ℝ) < (N : ℝ) - 1 := by linarith
  have hNN_pos : 0 < (N : ℝ) * ((N : ℝ) - 1) := mul_pos hNpos hNm1_pos
  have hcost : (collisionTest1DAlg L δ).sampleCost ≤ max 40 ⌈100 * √(L : ℝ) / δ₀ ^ 2⌉₊ := by
    rw [collisionTest1DAlg_def]
    exact (SampleAlg.sampleCost_ofBatch_le N _).trans_eq (collisionTest1DSampleCount_def L δ)
  refine ⟨hcost, ?_, ?_⟩
  · let u := uniformPMF (ZMod L)
    have hK₁_unif (x : ZMod L) : expectPMF u (eqKernel L x) = (L : ℝ)⁻¹ := by
      rw [expectPMF_eqKernel, toProbDist_uniformPMF, ZMod.card]
    have hμ_unif : expectPMF u (fun x ↦ expectPMF u (eqKernel L x)) = (L : ℝ)⁻¹ := by
      simp_rw [hK₁_unif, expectPMF_const]
    have hvar_unif :
        expectPMF (iidPMF N u) (fun xs ↦ (uStat (eqKernel L) xs - (L : ℝ)⁻¹) ^ 2) ≤
          2 / ((N : ℝ) * ((N : ℝ) - 1) * (L : ℝ)) := by
      have hv := variance_uStat_le hN2 u (eqKernel L) (eqKernel_comm L)
      rw [hμ_unif] at hv
      have hterm1 : expectPMF u (fun x ↦ (expectPMF u (eqKernel L x) - (L : ℝ)⁻¹) ^ 2) = 0 := by
        simp_rw [hK₁_unif, sub_self, sq, mul_zero, expectPMF_const]
      have hterm2 : expectPMF u (fun x ↦ expectPMF u (fun y ↦
          (eqKernel L x y - expectPMF u (eqKernel L x) -
            expectPMF u (eqKernel L y) + (L : ℝ)⁻¹) ^ 2)) ≤ (L : ℝ)⁻¹ := by
        refine expectPMF_le_of_le u fun x ↦ ?_
        have hpt (y : ZMod L) :
            (eqKernel L x y - expectPMF u (eqKernel L x) -
              expectPMF u (eqKernel L y) + (L : ℝ)⁻¹) ^ 2 =
              eqKernel L x y - 2 * (L : ℝ)⁻¹ * eqKernel L x y + ((L : ℝ)⁻¹) ^ 2 := by
          rw [hK₁_unif x, hK₁_unif y]
          have hsq := eqKernel_sq L x y; nlinarith [sq (eqKernel L x y)]
        rw [show (fun y ↦ _) = _ from funext hpt, expectPMF_add, expectPMF_sub,
          expectPMF_const_mul, expectPMF_const, hK₁_unif x]
        nlinarith [sq_nonneg ((L : ℝ)⁻¹)]
      rw [hterm1, mul_zero, zero_add] at hv
      refine hv.trans (le_trans (mul_le_mul_of_nonneg_left hterm2
        (div_nonneg (by norm_num) hNN_pos.le)) (le_of_eq ?_))
      field_simp [hNpos.ne', hNm1_pos.ne', hLpos.ne']
    have hsum := (collisionTest1DAlg L δ).acceptProb_add_rejectProb u
    suffices hrej : (collisionTest1DAlg L δ).rejectProb u ≤ 1 / 3 by linarith
    rw [SampleAlg.rejectProb_def, collisionTest1DAlg_def, SampleAlg.eval_ofBatch, toProbDist_map,
      ← probEvent_def]
    let t : ℝ := 2 * δ₀ ^ 2 / (L : ℝ)
    have hcheb := probEvent_chebyshev_le (iidPMF N u) (uStat (eqKernel L)) (L : ℝ)⁻¹
      (by positivity : 0 < t)
      (univ.filter fun xs : Fin N → ZMod L ↦
        decide (uStat (fun x y : ZMod L ↦ if x = y then (1 : ℝ) else 0) xs <
          (L : ℝ)⁻¹ + 2 * δ₀ ^ 2 / (L : ℝ)) = false)
      (fun xs hxs ↦ by
        have h := (Finset.mem_filter.mp hxs).2
        rw [decide_eq_false_iff_not, not_lt] at h
        change (L : ℝ)⁻¹ + 2 * δ₀ ^ 2 / (L : ℝ) ≤ uStat (eqKernel L) xs at h
        have hgap : t ≤ uStat (eqKernel L) xs - (L : ℝ)⁻¹ := by dsimp [t]; linarith
        exact hgap.trans (le_abs_self _))
    refine hcheb.trans ?_
    have hNN_lb : 5000 * (L : ℝ) / δ₀ ^ 4 ≤ (N : ℝ) * ((N : ℝ) - 1) := by
      have hsq : 10000 * (L : ℝ) / δ₀ ^ 4 ≤ (N : ℝ) ^ 2 := by
        have h1 := pow_le_pow_left₀ (by positivity) hN_lb 2
        have h2 : (100 * √(L : ℝ) / δ₀ ^ 2) ^ 2 = 10000 * (L : ℝ) / δ₀ ^ 4 := by
          rw [div_pow, mul_pow, Real.sq_sqrt hLpos.le]; ring
        linarith
      have hhalf : (N : ℝ) ^ 2 ≤ 2 * ((N : ℝ) * ((N : ℝ) - 1)) := by
        nlinarith [mul_nonneg hNpos.le (by linarith : 0 ≤ (N : ℝ) - 2)]
      linarith [show 5000 * (L : ℝ) / δ₀ ^ 4 = (10000 * (L : ℝ) / δ₀ ^ 4) / 2 by ring]
    have hdiv_le : (2 / ((N : ℝ) * ((N : ℝ) - 1) * (L : ℝ))) / t ^ 2 ≤ 1 / 10000 := by
      have h1 : 2 * (L : ℝ) * 10000 ≤ (4 * δ₀ ^ 4) * ((N : ℝ) * ((N : ℝ) - 1)) := by
        have hmul := mul_le_mul_of_nonneg_left hNN_lb (show (0 : ℝ) ≤ 4 * δ₀ ^ 4 by positivity)
        have heq : 4 * δ₀ ^ 4 * (5000 * (L : ℝ) / δ₀ ^ 4) = 20000 * (L : ℝ) := by
          field_simp [hδ₀_pos.ne']; ring
        linarith
      have hden : 0 < (N : ℝ) * ((N : ℝ) - 1) * (L : ℝ) := mul_pos hNN_pos hLpos
      rw [div_div, div_le_div_iff₀ (mul_pos hden (sq_pos_of_pos (by positivity))) (by norm_num)]
      have heq : ((N : ℝ) * ((N : ℝ) - 1) * (L : ℝ)) * t ^ 2 =
          (4 * δ₀ ^ 4) * ((N : ℝ) * ((N : ℝ) - 1)) / (L : ℝ) := by
        dsimp [t]; field_simp [hLpos.ne']; ring
      rw [heq, one_mul, le_div_iff₀ hLpos]; linarith
    exact (div_le_div_of_nonneg_right hvar_unif (sq_nonneg _)).trans (hdiv_le.trans (by norm_num))
  · intro q hq
    have hδ1 : δ ≤ 1 := hq.trans (tvDistUniform_le_one q)
    have hδ₀_eq : δ₀ = δ := by dsimp [δ₀]; rw [max_eq_left hδ.le, min_eq_left hδ1]
    let Δ := ∑ a : ZMod L, (q.toProbDist a - (L : ℝ)⁻¹) ^ 2
    have hΔ_lb : 4 * δ ^ 2 / (L : ℝ) ≤ Δ := by
      calc 4 * δ ^ 2 / (L : ℝ) ≤ 4 * (tvDistUniform q) ^ 2 / (L : ℝ) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ hδ.le hq 2) (by norm_num)) hLpos.le
        _ ≤ Δ := four_mul_sq_tvDistUniform_le L q
    have hΔ_pos : 0 < Δ := lt_of_lt_of_le (by positivity) hΔ_lb
    have hμ_eq : expectPMF q (fun x ↦ expectPMF q (eqKernel L x)) = (L : ℝ)⁻¹ + Δ := by
      simp_rw [expectPMF_eqKernel, expectPMF_def, ← sq]; exact sum_sq_eq_inv_add_l2Sq L q
    have hvar :
        expectPMF (iidPMF N q) (fun xs ↦ (uStat (eqKernel L) xs - ((L : ℝ)⁻¹ + Δ)) ^ 2) ≤
          (4 / (N : ℝ)) * (Δ / (L : ℝ) + Δ * √Δ) +
            (2 / ((N : ℝ) * ((N : ℝ) - 1))) * (4 * ((L : ℝ)⁻¹ + Δ)) := by
      have hv := variance_uStat_le hN2 q (eqKernel L) (eqKernel_comm L)
      rw [hμ_eq] at hv
      have ht1 := collision1D_var_term1_le L q
      have ht2 := collision1D_var_term2_le L q; rw [hμ_eq] at ht2
      exact hv.trans (add_le_add (mul_le_mul_of_nonneg_left ht1 (by positivity))
        (mul_le_mul_of_nonneg_left ht2 (div_nonneg (by norm_num) hNN_pos.le)))
    have hsum := (collisionTest1DAlg L δ).acceptProb_add_rejectProb q
    suffices hacc : (collisionTest1DAlg L δ).acceptProb q ≤ 1 / 3 by linarith
    rw [SampleAlg.acceptProb_def, collisionTest1DAlg_def, SampleAlg.eval_ofBatch, toProbDist_map,
      ← probEvent_def]
    have hcheb := probEvent_chebyshev_le (iidPMF N q) (uStat (eqKernel L)) ((L : ℝ)⁻¹ + Δ)
      (by positivity : 0 < Δ / 2)
      (univ.filter fun xs : Fin N → ZMod L ↦
        decide (uStat (fun x y : ZMod L ↦ if x = y then (1 : ℝ) else 0) xs <
          (L : ℝ)⁻¹ + 2 * δ₀ ^ 2 / (L : ℝ)) = true)
      (fun xs hxs ↦ by
        have h := (Finset.mem_filter.mp hxs).2
        rw [decide_eq_true_eq, hδ₀_eq] at h
        have hhalf : 2 * δ ^ 2 / (L : ℝ) ≤ Δ / 2 := by
          rw [show 2 * δ ^ 2 / (L : ℝ) = (4 * δ ^ 2 / (L : ℝ)) / 2 by ring]; linarith
        have hgap : Δ / 2 ≤ ((L : ℝ)⁻¹ + Δ) - uStat (eqKernel L) xs := by
          change Δ / 2 ≤ ((L : ℝ)⁻¹ + Δ) - uStat (fun x y ↦ if x = y then 1 else 0) xs; linarith
        exact hgap.trans (by rw [← neg_sub]; exact neg_le_abs _))
    refine hcheb.trans ?_
    have hN_lb' : 100 * √(L : ℝ) / δ ^ 2 ≤ (N : ℝ) := by rwa [← hδ₀_eq]
    exact (div_le_div_of_nonneg_right hvar (sq_nonneg _)).trans
      ((collision1D_soundness_algebra hL1 hδ hδ1 hN40_r hN_lb' hΔ_lb).trans (by norm_num))

end CollisionTest1D

/-! ### 2. Dyadic bucketing and unconditional base-case tester (`baseUniformityAlg`) -/

section BaseUniformityTester

private lemma two_le_nat_clog_of_four_le {M : ℕ} (hM : 4 ≤ M) : 2 ≤ Nat.clog 2 M := by
  by_contra hlt; push Not at hlt
  have hpow := (Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)).mp (Nat.lt_succ_iff.mp hlt); omega

private lemma pow_pred_clog_lt {M : ℕ} (hM : 2 ≤ M) : 2 ^ (Nat.clog 2 M - 1) < M := by
  have hpos : 1 ≤ Nat.clog 2 M := by
    by_contra h0
    have hpow := (Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)).mp (show Nat.clog 2 M ≤ 0 by omega)
    omega
  by_contra hle; push Not at hle
  have hc := (Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)).mpr hle; omega

private lemma sum_inv_pow_two_le_one (J : ℕ) :
    ∑ k ∈ Finset.range J, (2 : ℝ)⁻¹ ^ (k + 1) ≤ 1 := by
  have heq : ∀ K : ℕ, ∑ k ∈ Finset.range K, (2 : ℝ)⁻¹ ^ (k + 1) = 1 - (2 : ℝ)⁻¹ ^ K := by
    intro K; induction K with
    | zero => simp
    | succ K ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
  rw [heq J]; linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹) J]

private lemma sum_pow_two_succ_lt (J : ℕ) :
    ∑ k ∈ Finset.range J, (2 : ℝ) ^ (k + 1) < 2 * (2 : ℝ) ^ J := by
  have heq : ∀ K : ℕ, ∑ k ∈ Finset.range K, (2 : ℝ) ^ (k + 1) + 2 = 2 * (2 : ℝ) ^ K := by
    intro K; induction K with
    | zero => simp
    | succ K ih => rw [Finset.sum_range_succ, pow_succ]; linarith
  linarith [heq J]

private lemma two_le_exp_one : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]

private lemma log_le_of_le_pow_two {x : ℝ} (hx : 0 < x) {k : ℕ} (hk : x ≤ (2 : ℝ) ^ k) :
    Real.log x ≤ k := by
  have hpow : (2 : ℝ) ^ k ≤ Real.exp (k : ℝ) := by
    have h1 := pow_le_pow_left₀ (by norm_num) two_le_exp_one k
    rwa [← Real.exp_nat_mul, mul_one] at h1
  rw [← Real.log_exp (k : ℝ)]; exact Real.log_le_log hx (hk.trans hpow)

private lemma half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h1 : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2 : ℝ) := by linarith [Real.add_one_le_exp (-1 / 2 : ℝ)]
  have hprod : Real.exp (1 / 2 : ℝ) * Real.exp (-1 / 2 : ℝ) = 1 := by rw [← Real.exp_add]; norm_num
  have h2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  have h3 : Real.exp 1 ≤ 4 := by
    rw [show (1 : ℝ) = 1 / 2 + 1 / 2 by norm_num, Real.exp_add]
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  have hlog : 1 ≤ Real.log 4 := by rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) h3
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
  linarith

/-- Dyadic bucketing on a finite `PMF`: if `η ≤ expectPMF μ f` with `f ≤ 1` and `0 < η`,
some dyadic scale `j < ⌈log₂(4/η)⌉` has probability mass at least `η * 2^(j+1) / (4 * J)`. -/
lemma exists_dyadic_bucket_prob_ge {α : Type*} [Fintype α] (μ : PMF α) (f : α → ℝ)
    (hf1 : ∀ x, f x ≤ 1) {η : ℝ} (hη : 0 < η) (hmean : η ≤ expectPMF μ f) :
    let J := Nat.clog 2 ⌈4 / η⌉₊
    ∃ j : Fin J,
      η * (2 : ℝ) ^ (j.1 + 1) / (4 * (J : ℝ)) ≤
        probEvent μ (univ.filter fun x : α ↦ (2 : ℝ)⁻¹ ^ (j.1 + 1) ≤ f x) := by
  classical
  intro J
  have h4η : (4 : ℝ) ≤ 4 / η := by
    have hη1 : η ≤ 1 := hmean.trans (expectPMF_le_of_le μ hf1); rw [le_div_iff₀ hη]; nlinarith
  have hJ2 : 2 ≤ J := two_le_nat_clog_of_four_le (Nat.lt_ceil.mpr (by push_cast; linarith))
  have hJpos : (0 : ℝ) < J := by exact_mod_cast (by omega : 0 < J)
  have hpowJ : 4 / η ≤ (2 : ℝ) ^ J :=
    (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_pow_clog (by norm_num : 1 < 2) ⌈4 / η⌉₊)
  have hinvJ : (2 : ℝ)⁻¹ ^ J ≤ η / 4 := by
    rw [inv_pow, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    have hmul := mul_le_mul_of_nonneg_left hpowJ hη.le
    have heq : η * (4 / η) = 4 := by field_simp [hη.ne']
    linarith
  let E : Fin J → Finset α := fun j ↦ univ.filter fun x : α ↦ (2 : ℝ)⁻¹ ^ (j.1 + 1) ≤ f x
  have hpt (x : α) :
      f x ≤ (2 : ℝ)⁻¹ ^ J +
        ∑ j : Fin J, (2 * (2 : ℝ)⁻¹ ^ (j.1 + 1)) * (if x ∈ E j then (1 : ℝ) else 0) := by
    by_cases hsmall : f x < (2 : ℝ)⁻¹ ^ J
    · exact le_add_of_le_of_nonneg hsmall.le (Finset.sum_nonneg fun _ _ ↦
        mul_nonneg (by positivity) (by split_ifs <;> norm_num))
    · push Not at hsmall
      have hne : (univ.filter fun j : Fin J ↦ (2 : ℝ)⁻¹ ^ (j.1 + 1) ≤ f x).Nonempty :=
        ⟨⟨J - 1, by omega⟩, Finset.mem_filter.mpr ⟨mem_univ _,
          by rwa [Nat.sub_add_cancel (by omega : 1 ≤ J)]⟩⟩
      let j := (univ.filter fun j : Fin J ↦ (2 : ℝ)⁻¹ ^ (j.1 + 1) ≤ f x).min' hne
      have hj_lb := (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2
      have hj_ub : f x ≤ 2 * (2 : ℝ)⁻¹ ^ (j.1 + 1) := by
        by_cases hj0 : j.1 = 0
        · rw [hj0, pow_one]; norm_num; exact hf1 x
        · let j' : Fin J := ⟨j.1 - 1, by omega⟩
          have hj'_not : j' ∉ univ.filter fun t : Fin J ↦ (2 : ℝ)⁻¹ ^ (t.1 + 1) ≤ f x :=
            fun hm ↦ (Finset.min'_le _ j' hm).not_gt (by change j.1 - 1 < j.1; omega)
          rw [Finset.mem_filter] at hj'_not
          have hlt := lt_of_not_ge fun h ↦ hj'_not ⟨mem_univ _, h⟩
          have heq : (2 : ℝ)⁻¹ ^ (j'.1 + 1) = 2 * (2 : ℝ)⁻¹ ^ (j.1 + 1) := by
            rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hj0), pow_succ]; ring
          linarith
      have hterm := Finset.single_le_sum
        (f := fun t : Fin J ↦ (2 * (2 : ℝ)⁻¹ ^ (t.1 + 1)) * (if x ∈ E t then (1 : ℝ) else 0))
        (fun t _ ↦ mul_nonneg (by positivity) (by split_ifs <;> norm_num)) (mem_univ j)
      have hmem : x ∈ E j := Finset.mem_filter.mpr ⟨mem_univ x, hj_lb⟩
      simp only [hmem, ↓reduceIte, mul_one] at hterm
      linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹) J]
  have hsum_exp : expectPMF μ f ≤ (2 : ℝ)⁻¹ ^ J +
      ∑ j : Fin J, (2 * (2 : ℝ)⁻¹ ^ (j.1 + 1)) * probEvent μ (E j) := by
    refine (expectPMF_mono μ hpt).trans_eq ?_
    rw [expectPMF_add, expectPMF_const]; congr 1
    rw [expectPMF_def]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have h1 : ∑ x : α, μ.toProbDist x *
        ((2 * (2 : ℝ)⁻¹ ^ (j.1 + 1)) * (if x ∈ E j then (1 : ℝ) else 0)) =
        (2 * (2 : ℝ)⁻¹ ^ (j.1 + 1)) * expectPMF μ (fun x ↦ if x ∈ E j then (1 : ℝ) else 0) := by
      rw [expectPMF_def, Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ ↦ by ring
    rw [h1, ← probEvent_eq_expectPMF]
  have h34 : (3 / 4 : ℝ) * η ≤ ∑ j : Fin J, (2 * (2 : ℝ)⁻¹ ^ (j.1 + 1)) * probEvent μ (E j) := by
    linarith
  by_contra hnone; push Not at hnone
  have hlt_sum : ∑ j : Fin J, (2 * (2 : ℝ)⁻¹ ^ (j.1 + 1)) * probEvent μ (E j) <
      ∑ _j : Fin J, (η / (2 * (J : ℝ))) := by
    refine Finset.sum_lt_sum (fun j _ ↦ ?_) ⟨⟨0, by omega⟩, mem_univ _, ?_⟩
    · refine (mul_le_mul_of_nonneg_left (hnone j).le (by positivity)).trans_eq ?_
      rw [inv_pow]; field_simp [hJpos.ne']; ring
    · refine (mul_lt_mul_of_pos_left (hnone ⟨0, by omega⟩) (by positivity)).trans_eq ?_
      rw [inv_pow]; field_simp [hJpos.ne']; ring
  have hconst_sum : ∑ _j : Fin J, (η / (2 * (J : ℝ))) = η / 2 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp [hJpos.ne']
  linarith

/-- Number of dyadic scales used by `baseUniformityAlg`. -/
noncomputable def baseUniformityNumScales (n : ℕ) (ε : ℝ) : ℕ :=
  Nat.clog 2 ⌈4 * (n : ℝ) / min (max ε 0) 1⌉₊

lemma baseUniformityNumScales_def (n : ℕ) (ε : ℝ) :
    baseUniformityNumScales n ε = Nat.clog 2 ⌈4 * (n : ℝ) / min (max ε 0) 1⌉₊ := by rfl

/-- Number of outer `(k, x)` samples at dyadic scale `j` in `baseUniformityAlg`. -/
noncomputable def baseUniformityStageSamples (n : ℕ) (ε : ℝ) (j : ℕ) : ℕ :=
  ⌈16 * (n : ℝ) * (baseUniformityNumScales n ε : ℝ) /
    (min (max ε 0) 1 * (2 : ℝ) ^ (j + 1))⌉₊

lemma baseUniformityStageSamples_def (n : ℕ) (ε : ℝ) (j : ℕ) :
    baseUniformityStageSamples n ε j =
      ⌈16 * (n : ℝ) * (baseUniformityNumScales n ε : ℝ) /
        (min (max ε 0) 1 * (2 : ℝ) ^ (j + 1))⌉₊ := by rfl

/-- Majority amplification parameter `r` (`2r + 1` repetitions) in `baseUniformityAlg`. -/
noncomputable def baseUniformityReps (n : ℕ) (ε : ℝ) : ℕ :=
  let J := baseUniformityNumScales n ε
  let S := ∑ j : Fin J, baseUniformityStageSamples n ε j.1
  ⌈9 * Real.log (12 * ((S : ℝ) + 1))⌉₊

lemma baseUniformityReps_def (n : ℕ) (ε : ℝ) :
    baseUniformityReps n ε =
      ⌈9 * Real.log (12 * (((∑ j : Fin (baseUniformityNumScales n ε),
        baseUniformityStageSamples n ε j.1 : ℕ) : ℝ) + 1))⌉₊ := by rfl

private noncomputable def baseSingleTrial {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (m : ι → ℕ) (ε : ℝ) (j : ℕ) : SubcubeAlg m :=
  let n := Fintype.card ι
  let e := Fintype.equivFin ι
  let r := baseUniformityReps n ε
  have _ : NeZero n := ⟨Fintype.card_ne_zero⟩
  SubcubeAlg.sampleUniformFin n fun k ↦
    SubcubeAlg.sampleFullGrid fun x ↦
      SubcubeAlg.majorityVote r
        (SubcubeAlg.ofMarginalSampleAlg (prefixRestr e k x) (e.symm k)
          (mem_stars_prefixRestr e k x)
          (collisionTest1DAlg (m (e.symm k)) ((2 : ℝ)⁻¹ ^ (j + 1))))

/-- Unconditional subcube-conditioning uniformity tester over `Hypergrid m` using coordinate
prefix conditioning and 1D collision testing across dyadic scales. -/
noncomputable def baseUniformityAlg {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (m : ι → ℕ) (_hm : ValidSideLengths m) (ε : ℝ) : SubcubeAlg m :=
  SubcubeAlg.allFin (baseUniformityNumScales (Fintype.card ι) ε) fun j ↦
    SubcubeAlg.allFin (baseUniformityStageSamples (Fintype.card ι) ε j.1) fun _ ↦
      baseSingleTrial m ε j.1

lemma baseUniformityAlg_def {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (m : ι → ℕ) (hm : ValidSideLengths m) (ε : ℝ) :
    baseUniformityAlg m hm ε =
      let n := Fintype.card ι
      let e := Fintype.equivFin ι
      let r := baseUniformityReps n ε
      SubcubeAlg.allFin (baseUniformityNumScales n ε) fun j ↦
        SubcubeAlg.allFin (baseUniformityStageSamples n ε j.1) fun _ ↦
          have _ : NeZero n := ⟨Fintype.card_ne_zero⟩
          SubcubeAlg.sampleUniformFin n fun k ↦
            SubcubeAlg.sampleFullGrid fun x ↦
              SubcubeAlg.majorityVote r
                (SubcubeAlg.ofMarginalSampleAlg (prefixRestr e k x) (e.symm k)
                  (mem_stars_prefixRestr e k x)
                  (collisionTest1DAlg (m (e.symm k)) ((2 : ℝ)⁻¹ ^ (j.1 + 1)))) := by rfl

private lemma baseUniformity_param_bounds {n : ℕ} (hn1 : 1 ≤ n) {ε : ℝ} (hε0 : 0 < ε)
    (hε1 : ε ≤ 1) :
    let J := baseUniformityNumScales n ε
    let S := ∑ j : Fin J, baseUniformityStageSamples n ε j.1
    let r := baseUniformityReps n ε
    let L_log := Real.log (4 * (n : ℝ) / ε) + 1
    2 ≤ J ∧ (2 : ℝ) ^ J < 10 * (n : ℝ) / ε ∧ 1 ≤ L_log ∧ (J : ℝ) ≤ 3 * L_log ∧
      (∀ j : Fin J, (baseUniformityStageSamples n ε j.1 : ℝ) ≤
        32 * (n : ℝ) * (J : ℝ) / (ε * (2 : ℝ) ^ (j.1 + 1))) ∧
      (S : ℝ) ≤ 32 * (n : ℝ) * (J : ℝ) / ε ∧
      (2 * (r : ℝ) + 1) ≤ 165 * L_log ∧
      Real.exp (-(2 * (r : ℝ) + 1) / 18) ≤ (12 * ((S : ℝ) + 1))⁻¹ := by
  have hε₀_eq : min (max ε 0) 1 = ε := by rw [max_eq_left hε0.le, min_eq_left hε1]
  have hn_r : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn1
  have h4n_ge : (4 : ℝ) ≤ 4 * (n : ℝ) / ε := by rw [le_div_iff₀ hε0]; nlinarith
  have hceil4 : 4 ≤ ⌈4 * (n : ℝ) / ε⌉₊ := Nat.lt_ceil.mpr (by push_cast; linarith)
  let J := baseUniformityNumScales n ε
  have hJ_eq : J = Nat.clog 2 ⌈4 * (n : ℝ) / ε⌉₊ := by
    dsimp [J]; rw [baseUniformityNumScales_def, hε₀_eq]
  have hJ2 : 2 ≤ J := by rw [hJ_eq]; exact two_le_nat_clog_of_four_le hceil4
  have hpow_lt : (2 : ℝ) ^ (J - 1) < 5 * (n : ℝ) / ε := by
    have hlt_n : 2 ^ (J - 1) < ⌈4 * (n : ℝ) / ε⌉₊ := by
      rw [hJ_eq]; exact pow_pred_clog_lt (by omega : 2 ≤ ⌈4 * (n : ℝ) / ε⌉₊)
    have hlt_r : (2 : ℝ) ^ (J - 1) < (⌈4 * (n : ℝ) / ε⌉₊ : ℝ) := by exact_mod_cast hlt_n
    have hceil_lt := Nat.ceil_lt_add_one (by positivity : 0 ≤ 4 * (n : ℝ) / ε)
    have h1_le : (1 : ℝ) ≤ (n : ℝ) / ε := by rw [le_div_iff₀ hε0]; nlinarith
    linarith [show 5 * (n : ℝ) / ε = 4 * (n : ℝ) / ε + (n : ℝ) / ε by ring]
  have hpowJ_lt : (2 : ℝ) ^ J < 10 * (n : ℝ) / ε := by
    rw [show J = (J - 1) + 1 by omega, pow_succ]
    linarith [show 10 * (n : ℝ) / ε = 2 * (5 * (n : ℝ) / ε) by ring]
  let L_log := Real.log (4 * (n : ℝ) / ε) + 1
  have hL_ge1 : 1 ≤ L_log := by
    linarith [Real.log_nonneg (show (1 : ℝ) ≤ 4 * (n : ℝ) / ε by linarith)]
  have hJ_ub : (J : ℝ) ≤ 3 * L_log := by
    have hlog_lt := Real.log_lt_log (by positivity) hpow_lt; rw [Real.log_pow] at hlog_lt
    have h54 : Real.log (5 * (n : ℝ) / ε) = Real.log (4 * (n : ℝ) / ε) + Real.log (5 / 4) := by
      rw [← Real.log_mul (by positivity) (by norm_num)]; congr 1; ring
    have h54_le : Real.log (5 / 4 : ℝ) ≤ 1 :=
      (Real.log_le_log (by norm_num) (by linarith [two_le_exp_one])).trans_eq (Real.log_exp 1)
    have hJm1 := mul_le_mul_of_nonneg_left half_le_log_two (Nat.cast_nonneg (J - 1))
    have hJ_cast : (J : ℝ) = ((J - 1 : ℕ) : ℝ) + 1 := by
      exact_mod_cast (Nat.sub_add_cancel (by omega : 1 ≤ J)).symm
    linarith
  have hsj_ub (j : Fin J) : (baseUniformityStageSamples n ε j.1 : ℝ) ≤
      32 * (n : ℝ) * (J : ℝ) / (ε * (2 : ℝ) ^ (j.1 + 1)) := by
    rw [baseUniformityStageSamples_def, hε₀_eq]
    let x := 16 * (n : ℝ) * (J : ℝ) / (ε * (2 : ℝ) ^ (j.1 + 1))
    have hpow_leJ : (2 : ℝ) ^ (j.1 + 1) ≤ (2 : ℝ) ^ J := by
      exact_mod_cast Nat.pow_le_pow_right (by norm_num) j.2
    have h1_le_x : 1 ≤ x := by
      rw [show x = 16 * (n : ℝ) * (J : ℝ) / (ε * (2 : ℝ) ^ (j.1 + 1)) from rfl,
        le_div_iff₀ (by positivity)]
      have hJ_r : (2 : ℝ) ≤ J := by exact_mod_cast hJ2
      have hpow_ub : ε * (2 : ℝ) ^ (j.1 + 1) < 10 * (n : ℝ) := by
        calc ε * (2 : ℝ) ^ (j.1 + 1) ≤ ε * (2 : ℝ) ^ J := mul_le_mul_of_nonneg_left hpow_leJ hε0.le
          _ < ε * (10 * (n : ℝ) / ε) := mul_lt_mul_of_pos_left hpowJ_lt hε0
          _ = 10 * (n : ℝ) := by field_simp [hε0.ne']
      nlinarith
    have hceil_lt := Nat.ceil_lt_add_one (by positivity : 0 ≤ x)
    have h2x : (⌈x⌉₊ : ℝ) ≤ 32 * (n : ℝ) * (J : ℝ) / (ε * (2 : ℝ) ^ (j.1 + 1)) := by
      linarith [show 32 * (n : ℝ) * (J : ℝ) / (ε * (2 : ℝ) ^ (j.1 + 1)) = 2 * x by dsimp [x]; ring]
    exact h2x
  let S := ∑ j : Fin J, baseUniformityStageSamples n ε j.1
  have hS_ub : (S : ℝ) ≤ 32 * (n : ℝ) * (J : ℝ) / ε := by
    have hsum_cast : (S : ℝ) = ∑ j : Fin J, (baseUniformityStageSamples n ε j.1 : ℝ) := by
      dsimp [S]; push_cast; rfl
    have hsum1 : ∑ j : Fin J, (2 : ℝ)⁻¹ ^ (j.1 + 1) ≤ 1 := by
      rw [Fin.sum_univ_eq_sum_range (fun k ↦ (2 : ℝ)⁻¹ ^ (k + 1))]; exact sum_inv_pow_two_le_one J
    rw [hsum_cast]
    calc ∑ j : Fin J, (baseUniformityStageSamples n ε j.1 : ℝ)
        ≤ ∑ j : Fin J, (32 * (n : ℝ) * (J : ℝ) / ε) * (2 : ℝ)⁻¹ ^ (j.1 + 1) :=
          Finset.sum_le_sum fun j _ ↦ (hsj_ub j).trans_eq (by rw [inv_pow]; ring)
      _ = (32 * (n : ℝ) * (J : ℝ) / ε) * ∑ j : Fin J, (2 : ℝ)⁻¹ ^ (j.1 + 1) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ 32 * (n : ℝ) * (J : ℝ) / ε :=
          (mul_le_mul_of_nonneg_left hsum1 (by positivity)).trans_eq (mul_one _)
  let r := baseUniformityReps n ε
  have hr_eq : r = ⌈9 * Real.log (12 * ((S : ℝ) + 1))⌉₊ := baseUniformityReps_def n ε
  have hr_ub : 2 * (r : ℝ) + 1 ≤ 165 * L_log := by
    have hL_le : L_log ≤ 4 * (n : ℝ) / ε := by
      linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 4 * (n : ℝ) / ε)]
    have hS1 : (S : ℝ) + 1 ≤ 33 * (n : ℝ) * (J : ℝ) / ε := by
      have h1 : (1 : ℝ) ≤ (n : ℝ) * (J : ℝ) / ε := by
        rw [le_div_iff₀ hε0]
        have hJ_r : (2 : ℝ) ≤ J := by exact_mod_cast hJ2
        nlinarith [hε1]
      linarith [show 33 * (n : ℝ) * (J : ℝ) / ε =
        32 * (n : ℝ) * (J : ℝ) / ε + (n : ℝ) * (J : ℝ) / ε by ring]
    have h12S : 12 * ((S : ℝ) + 1) ≤ 300 * (4 * (n : ℝ) / ε) ^ 2 := by
      calc 12 * ((S : ℝ) + 1) ≤ 12 * (33 * (n : ℝ) * (J : ℝ) / ε) := by linarith
        _ ≤ 12 * (33 * (n : ℝ) * (3 * L_log) / ε) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left hJ_ub (by positivity)) hε0.le) (by norm_num)
        _ ≤ 12 * (33 * (n : ℝ) * (3 * (4 * (n : ℝ) / ε)) / ε) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hL_le (by norm_num)) (by positivity)) hε0.le) (by norm_num)
        _ = 297 * (4 * (n : ℝ) / ε) ^ 2 := by ring
        _ ≤ 300 * (4 * (n : ℝ) / ε) ^ 2 := by nlinarith [sq_nonneg (4 * (n : ℝ) / ε)]
    have hlog300 : Real.log 300 ≤ 9 := log_le_of_le_pow_two (by norm_num) (by norm_num)
    have hlog_S : Real.log (12 * ((S : ℝ) + 1)) ≤ 9 * L_log := by
      have h1 := Real.log_le_log (by positivity) h12S
      rw [Real.log_mul (by norm_num : (300 : ℝ) ≠ 0) (by positivity), Real.log_pow] at h1
      push_cast at h1; linarith
    have hr_nn : 0 ≤ 9 * Real.log (12 * ((S : ℝ) + 1)) :=
      mul_nonneg (by norm_num)
        (Real.log_nonneg (by linarith [show (0 : ℝ) ≤ S from Nat.cast_nonneg S]))
    have hr_lt : (r : ℝ) < 9 * Real.log (12 * ((S : ℝ) + 1)) + 1 := by
      rw [hr_eq]; exact Nat.ceil_lt_add_one hr_nn
    linarith
  have hexp_r : Real.exp (-(2 * (r : ℝ) + 1) / 18) ≤ (12 * ((S : ℝ) + 1))⁻¹ := by
    have hr_ge : 9 * Real.log (12 * ((S : ℝ) + 1)) ≤ (r : ℝ) := by rw [hr_eq]; exact Nat.le_ceil _
    calc Real.exp (-(2 * (r : ℝ) + 1) / 18) ≤ Real.exp (-Real.log (12 * ((S : ℝ) + 1))) :=
          Real.exp_le_exp.mpr (by linarith)
      _ = (12 * ((S : ℝ) + 1))⁻¹ := by rw [Real.exp_neg, Real.exp_log (by positivity)]
  exact ⟨hJ2, hpowJ_lt, hL_ge1, hJ_ub, hsj_ub, hS_ub, hr_ub, hexp_r⟩

/-- Performance guarantee for `baseUniformityAlg`: unconditional query bound, completeness on
`uniformPMF`, and soundness against any `ε`-far hypergrid distribution. -/
theorem baseUniformityAlg_performance {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (m : ι → ℕ) [∀ i, NeZero (m i)] (hm : ValidSideLengths m) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ((baseUniformityAlg m hm ε).queryCost : ℝ) ≤
        32313600 * (Fintype.card ι : ℝ) ^ 2 * √(maxSide m : ℝ) / ε ^ 2 *
          (Real.log (4 * (Fintype.card ι : ℝ) / ε) + 1) ^ 2 ∧
      (2 / 3 : ℝ) ≤ (baseUniformityAlg m hm ε).acceptProb (uniformPMF (Hypergrid m)) ∧
      ∀ p : PMF (Hypergrid m), ε ≤ tvDistUniform p →
        (2 / 3 : ℝ) ≤ (baseUniformityAlg m hm ε).rejectProb p := by
  let n := Fintype.card ι
  let e := Fintype.equivFin ι
  let J := baseUniformityNumScales n ε
  let r := baseUniformityReps n ε
  let S := ∑ j : Fin J, baseUniformityStageSamples n ε j.1
  let L_log := Real.log (4 * (n : ℝ) / ε) + 1
  have hn1 : 1 ≤ n := Fintype.card_pos
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  obtain ⟨hJ2, hpowJ_lt, hL_ge1, hJ_ub, hsj_ub, hS_ub, hr_ub, hexp_r⟩ :=
    baseUniformity_param_bounds hn1 hε0 hε1
  have hJ_pos : (0 : ℝ) < J := by exact_mod_cast (by omega : 0 < J)
  let _ : NeZero n := ⟨Fintype.card_ne_zero⟩
  let innerAlg : ℕ → Fin n → Hypergrid m → SubcubeAlg m := fun j k x ↦
    SubcubeAlg.majorityVote r (SubcubeAlg.ofMarginalSampleAlg (prefixRestr e k x) (e.symm k)
      (mem_stars_prefixRestr e k x) (collisionTest1DAlg (m (e.symm k)) ((2 : ℝ)⁻¹ ^ (j + 1))))
  have hcost : ((baseUniformityAlg m hm ε).queryCost : ℝ) ≤
      32313600 * (n : ℝ) ^ 2 * √(maxSide m : ℝ) / ε ^ 2 * L_log ^ 2 := by
    have hm2 : (2 : ℝ) ≤ maxSide m := by exact_mod_cast two_le_maxSide m
    have hsqrt_m1 : 1 ≤ √(maxSide m : ℝ) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
    have h1D_cost (j : Fin J) (k : Fin n) :
        ((collisionTest1DAlg (m (e.symm k)) ((2 : ℝ)⁻¹ ^ (j.1 + 1))).sampleCost : ℝ) ≤
          101 * √(maxSide m : ℝ) * (2 : ℝ) ^ (2 * (j.1 + 1)) := by
      let δ_j : ℝ := (2 : ℝ)⁻¹ ^ (j.1 + 1)
      have hδj_pos : 0 < δ_j := by positivity
      have hperf := (collisionTest1D_performance (m (e.symm k)) hδj_pos).1
      rw [max_eq_left hδj_pos.le, min_eq_left (pow_le_one₀ (by positivity) (by norm_num))] at hperf
      have hL_le : √(m (e.symm k) : ℝ) ≤ √(maxSide m : ℝ) :=
        Real.sqrt_le_sqrt (Nat.cast_le.mpr (le_maxSide m (e.symm k)))
      have hdiv_eq : 100 * √(m (e.symm k) : ℝ) / δ_j ^ 2 ≤
          100 * √(maxSide m : ℝ) * (2 : ℝ) ^ (2 * (j.1 + 1)) := by
        dsimp [δ_j]; rw [inv_pow, inv_pow, div_inv_eq_mul, ← pow_mul, mul_comm (j.1 + 1) 2]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hL_le (by norm_num)) (by positivity)
      have hpow4 : (4 : ℝ) ≤ (2 : ℝ) ^ (2 * (j.1 + 1)) := by
        exact_mod_cast (show 2 ^ 2 ≤ 2 ^ (2 * (j.1 + 1)) from
          Nat.pow_le_pow_right (by norm_num) (by omega))
      have hmax_le : ((max 40 ⌈100 * √(m (e.symm k) : ℝ) / δ_j ^ 2⌉₊ : ℕ) : ℝ) ≤
          101 * √(maxSide m : ℝ) * (2 : ℝ) ^ (2 * (j.1 + 1)) := by
        rw [Nat.cast_max]; simp only [Nat.cast_ofNat]
        have h4 : 4 ≤ √(maxSide m : ℝ) * (2 : ℝ) ^ (2 * (j.1 + 1)) := by
          nlinarith [mul_le_mul hsqrt_m1 hpow4 (by norm_num) (by positivity)]
        refine max_le (by linarith) ?_
        have hceil := Nat.ceil_lt_add_one (by positivity : 0 ≤ 100 * √(m (e.symm k) : ℝ) / δ_j ^ 2)
        have h1_le : 1 ≤ √(maxSide m : ℝ) * (2 : ℝ) ^ (2 * (j.1 + 1)) := by linarith
        linarith
      exact (Nat.cast_le.mpr hperf).trans hmax_le
    have htrial_cost (j : Fin J) :
        ((baseSingleTrial m ε j.1).queryCost : ℝ) ≤
          (2 * (r : ℝ) + 1) * 102 * √(maxSide m : ℝ) * (2 : ℝ) ^ (2 * (j.1 + 1)) := by
      have hnat : (baseSingleTrial m ε j.1).queryCost ≤
          1 + (2 * r + 1) * univ.sup fun k : Fin n ↦
            (collisionTest1DAlg (m (e.symm k)) ((2 : ℝ)⁻¹ ^ (j.1 + 1))).sampleCost := by
        dsimp only [baseSingleTrial]
        refine (SubcubeAlg.queryCost_sampleUniformFin_le n _).trans (Finset.sup_le fun k _ ↦ ?_)
        refine (SubcubeAlg.queryCost_sampleFullGrid_le _).trans (Nat.add_le_add_left ?_ 1)
        refine Finset.sup_le fun x _ ↦ ((SubcubeAlg.queryCost_majorityVote_le r _).trans_eq
          (by rw [SubcubeAlg.queryCost_ofMarginalSampleAlg])).trans ?_
        exact Nat.mul_le_mul_left _ (Finset.le_sup (f := fun k' : Fin n ↦
          (collisionTest1DAlg (m (e.symm k')) ((2 : ℝ)⁻¹ ^ (j.1 + 1))).sampleCost) (mem_univ k))
      have hnat_r : ((baseSingleTrial m ε j.1).queryCost : ℝ) ≤
          1 + (2 * (r : ℝ) + 1) * ((univ.sup fun k : Fin n ↦
            (collisionTest1DAlg (m (e.symm k)) ((2 : ℝ)⁻¹ ^ (j.1 + 1))).sampleCost : ℕ) : ℝ) := by
        exact_mod_cast hnat
      have hsup_r : ((univ.sup fun k : Fin n ↦
          (collisionTest1DAlg (m (e.symm k)) ((2 : ℝ)⁻¹ ^ (j.1 + 1))).sampleCost : ℕ) : ℝ) ≤
          101 * √(maxSide m : ℝ) * (2 : ℝ) ^ (2 * (j.1 + 1)) := by
        obtain ⟨k₀, _, hk₀⟩ := Finset.exists_mem_eq_sup (univ : Finset (Fin n))
          ⟨⟨0, hn1⟩, mem_univ _⟩
          (fun k ↦ (collisionTest1DAlg (m (e.symm k)) ((2 : ℝ)⁻¹ ^ (j.1 + 1))).sampleCost)
        rw [hk₀]; exact h1D_cost j k₀
      have h1_le : 1 ≤ (2 * (r : ℝ) + 1) * √(maxSide m : ℝ) * (2 : ℝ) ^ (2 * (j.1 + 1)) := by
        have h1r : (1 : ℝ) ≤ 2 * (r : ℝ) + 1 := by
          linarith [show (0 : ℝ) ≤ (r : ℝ) from Nat.cast_nonneg r]
        have h1p : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * (j.1 + 1)) := by
          exact_mod_cast Nat.one_le_pow _ 2 (by norm_num)
        nlinarith [hsqrt_m1]
      nlinarith [show (0 : ℝ) ≤ 2 * (r : ℝ) + 1 by positivity]
    have htotal_nat : (baseUniformityAlg m hm ε).queryCost ≤
        ∑ j : Fin J, baseUniformityStageSamples n ε j.1 * (baseSingleTrial m ε j.1).queryCost := by
      rw [baseUniformityAlg]
      refine (SubcubeAlg.queryCost_allFin_le J _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      exact (SubcubeAlg.queryCost_allFin_le _ _).trans_eq (by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul])
    have htotal_r : ((baseUniformityAlg m hm ε).queryCost : ℝ) ≤
        ∑ j : Fin J, (baseUniformityStageSamples n ε j.1 : ℝ) *
          ((baseSingleTrial m ε j.1).queryCost : ℝ) := by
      simpa using (Nat.cast_le (α := ℝ)).mpr htotal_nat
    refine htotal_r.trans ?_
    have hsum_pow : ∑ j : Fin J, (2 : ℝ) ^ (j.1 + 1) ≤ 20 * (n : ℝ) / ε := by
      calc ∑ j : Fin J, (2 : ℝ) ^ (j.1 + 1)
          = ∑ j ∈ Finset.range J, (2 : ℝ) ^ (j + 1) :=
            Fin.sum_univ_eq_sum_range (fun k ↦ (2 : ℝ) ^ (k + 1)) J
        _ ≤ 2 * (2 : ℝ) ^ J := (sum_pow_two_succ_lt J).le
        _ ≤ 20 * (n : ℝ) / ε := by
            linarith [show 20 * (n : ℝ) / ε = 2 * (10 * (n : ℝ) / ε) by ring]
    calc ∑ j : Fin J, (baseUniformityStageSamples n ε j.1 : ℝ) *
          ((baseSingleTrial m ε j.1).queryCost : ℝ)
        ≤ ∑ j : Fin J, (32 * (n : ℝ) * (J : ℝ) / (ε * (2 : ℝ) ^ (j.1 + 1))) *
            ((2 * (r : ℝ) + 1) * 102 * √(maxSide m : ℝ) * (2 : ℝ) ^ (2 * (j.1 + 1))) :=
          Finset.sum_le_sum fun j _ ↦
            mul_le_mul (hsj_ub j) (htrial_cost j) (Nat.cast_nonneg _) (by positivity)
      _ = (3264 * (2 * (r : ℝ) + 1) * (n : ℝ) * (J : ℝ) * √(maxSide m : ℝ) / ε) *
            ∑ j : Fin J, (2 : ℝ) ^ (j.1 + 1) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [show (2 : ℝ) ^ (2 * (j.1 + 1)) = (2 : ℝ) ^ (j.1 + 1) * (2 : ℝ) ^ (j.1 + 1)
            by rw [← pow_add, two_mul]]
          field_simp [hε0.ne', (by positivity : (0 : ℝ) < (2 : ℝ) ^ (j.1 + 1))]; ring
      _ ≤ (3264 * (165 * L_log) * (n : ℝ) * (3 * L_log) * √(maxSide m : ℝ) / ε) *
            (20 * (n : ℝ) / ε) :=
          mul_le_mul (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
            (by nlinarith [mul_le_mul hr_ub hJ_ub (Nat.cast_nonneg J) (by positivity)])
            (Real.sqrt_nonneg _)) hε0.le) hsum_pow
            (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)
      _ = 32313600 * (n : ℝ) ^ 2 * √(maxSide m : ℝ) / ε ^ 2 * L_log ^ 2 := by ring
  have hsingle_acc (j : Fin J) (p : PMF (Hypergrid m)) :
      (baseSingleTrial m ε j.1).acceptProb p =
        expectPMF (uniformPMF (Fin n)) fun k ↦
          expectPMF p fun x ↦ (innerAlg j.1 k x).acceptProb p := by
    rw [SubcubeAlg.acceptProb_def, baseSingleTrial, SubcubeAlg.eval_sampleUniformFin]
    simp_rw [SubcubeAlg.eval_sampleFullGrid]
    have hind (ν : PMF Bool) :
        expectPMF ν (fun b : Bool ↦ if b = true then (1 : ℝ) else 0) = ν.toProbDist true := by
      rw [expectPMF_def, Fintype.sum_bool]; simp
    rw [← hind, expectPMF_bind]
    refine congrArg (expectPMF _) (funext fun k ↦ ?_)
    rw [expectPMF_bind]
    exact congrArg (expectPMF p) (funext fun x ↦ by rw [hind, SubcubeAlg.acceptProb_def])
  have hsingle_rej (j : Fin J) (p : PMF (Hypergrid m)) :
      (baseSingleTrial m ε j.1).rejectProb p =
        expectPMF (uniformPMF (Fin n)) fun k ↦
          expectPMF p fun x ↦ (innerAlg j.1 k x).rejectProb p := by
    have h1 := (baseSingleTrial m ε j.1).acceptProb_add_rejectProb p
    have h2 : expectPMF (uniformPMF (Fin n)) (fun k ↦ expectPMF p fun x ↦
        (innerAlg j.1 k x).acceptProb p + (innerAlg j.1 k x).rejectProb p) = 1 := by
      simp_rw [SubcubeAlg.acceptProb_add_rejectProb, expectPMF_const]
    simp_rw [expectPMF_add] at h2; linarith [hsingle_acc j p]
  refine ⟨hcost, ?_, ?_⟩
  · let u := uniformPMF (Hypergrid m)
    have hinner_rej (j : Fin J) (k : Fin n) (x : Hypergrid m) :
        (innerAlg j.1 k x).rejectProb u ≤ Real.exp (-(2 * (r : ℝ) + 1) / 18) := by
      have hcomp := (collisionTest1D_performance (m (e.symm k))
        (by positivity : 0 < (2 : ℝ)⁻¹ ^ (j.1 + 1))).2.1
      have hmarg : (condPMF u (prefixRestr e k x)).map
          (fun v ↦ v ⟨e.symm k, mem_stars_prefixRestr e k x⟩) =
          uniformPMF (ZMod (m (e.symm k))) := by
        rw [condPMF_uniform]
        exact map_coord_uniformPMF_hypergrid (⟨e.symm k, mem_stars_prefixRestr e k x⟩ :
          stars (prefixRestr e k x))
      have hsub_acc : (2 / 3 : ℝ) ≤
          (SubcubeAlg.ofMarginalSampleAlg (prefixRestr e k x) (e.symm k)
            (mem_stars_prefixRestr e k x)
            (collisionTest1DAlg (m (e.symm k)) ((2 : ℝ)⁻¹ ^ (j.1 + 1)))).acceptProb u := by
        rw [SubcubeAlg.acceptProb_def, SubcubeAlg.eval_ofMarginalSampleAlg, hmarg,
          ← SampleAlg.acceptProb_def]
        exact hcomp
      have hmaj := SubcubeAlg.acceptProb_majorityVote_ge r _ u hsub_acc
      have hsum := (innerAlg j.1 k x).acceptProb_add_rejectProb u
      dsimp [innerAlg] at hsum ⊢; linarith
    have htot_rej : (baseUniformityAlg m hm ε).rejectProb u ≤ 1 / 3 := by
      rw [baseUniformityAlg]
      calc (SubcubeAlg.allFin J fun j ↦ SubcubeAlg.allFin (baseUniformityStageSamples n ε j.1)
              fun _ ↦ baseSingleTrial m ε j.1).rejectProb u
          ≤ ∑ j : Fin J, (SubcubeAlg.allFin (baseUniformityStageSamples n ε j.1)
              fun _ ↦ baseSingleTrial m ε j.1).rejectProb u :=
            SubcubeAlg.rejectProb_allFin_le u J _
        _ ≤ ∑ j : Fin J, ∑ _t : Fin (baseUniformityStageSamples n ε j.1),
              Real.exp (-(2 * (r : ℝ) + 1) / 18) :=
            Finset.sum_le_sum fun j _ ↦ (SubcubeAlg.rejectProb_allFin_le u _ _).trans
              (Finset.sum_le_sum fun _ _ ↦ by
                rw [hsingle_rej]; exact expectPMF_le_of_le _ fun k ↦
                  expectPMF_le_of_le u fun x ↦ hinner_rej j k x)
        _ = (S : ℝ) * Real.exp (-(2 * (r : ℝ) + 1) / 18) := by
            simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              ← Finset.sum_mul]
            dsimp [S]; push_cast; rfl
        _ ≤ (S : ℝ) * (12 * ((S : ℝ) + 1))⁻¹ :=
            mul_le_mul_of_nonneg_left hexp_r (Nat.cast_nonneg S)
        _ = ((S : ℝ) / ((S : ℝ) + 1)) / 12 := by rw [mul_inv]; ring
        _ ≤ 1 / 12 := div_le_div_of_nonneg_right
            (div_le_one_of_le₀ (by linarith) (by positivity)) (by norm_num)
        _ ≤ 1 / 3 := by norm_num
    linarith [(baseUniformityAlg m hm ε).acceptProb_add_rejectProb u]
  · intro p hp
    let μ_pair : PMF (Fin n × Hypergrid m) := (uniformPMF (Fin n)).bind fun k ↦ p.map fun x ↦ (k, x)
    let f_pair : Fin n × Hypergrid m → ℝ := fun kx ↦
      tvDistUniform ((condPMF p (prefixRestr e kx.1 kx.2)).map
        fun v ↦ v ⟨e.symm kx.1, mem_stars_prefixRestr e kx.1 kx.2⟩)
    have hmean_pair : ε / (n : ℝ) ≤ expectPMF μ_pair f_pair := by
      have heq : expectPMF μ_pair f_pair =
          (n : ℝ)⁻¹ * ∑ k : Fin n, expectPMF p fun x ↦ f_pair (k, x) := by
        rw [expectPMF_bind]
        simp_rw [expectPMF_map, expectPMF_def, toProbDist_uniformPMF, Fintype.card_fin,
          ← Finset.mul_sum]
      rw [heq, div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left (hp.trans (tvDistUniform_le_sum_prefix e p)) (by positivity)
    have hbuck := exists_dyadic_bucket_prob_ge μ_pair f_pair
      (fun _ ↦ tvDistUniform_le_one _) (div_pos hε0 hn_pos) hmean_pair
    have hJ_eq : Nat.clog 2 ⌈4 / (ε / (n : ℝ))⌉₊ = J := by
      dsimp [J]; rw [baseUniformityNumScales_def, max_eq_left hε0.le, min_eq_left hε1]
      congr 2; field_simp [hn_pos.ne', hε0.ne']
    obtain ⟨jstar', hjstar'⟩ := hbuck
    let jstar : Fin J := ⟨jstar'.1, hJ_eq ▸ jstar'.2⟩
    let E_j : Finset (Fin n × Hypergrid m) :=
      univ.filter fun kx ↦ (2 : ℝ)⁻¹ ^ (jstar.1 + 1) ≤ f_pair kx
    have hprob_lb : (ε / (n : ℝ)) * (2 : ℝ) ^ (jstar.1 + 1) / (4 * (J : ℝ)) ≤
        probEvent μ_pair E_j := by simpa [E_j, jstar, hJ_eq] using hjstar'
    have hhexp_le : Real.exp (-(2 * (r : ℝ) + 1) / 18) ≤ 1 / 12 := by
      refine hexp_r.trans ?_; rw [← one_div, div_le_iff₀ (by positivity)]
      linarith [show (0 : ℝ) ≤ (S : ℝ) from Nat.cast_nonneg S]
    have hpt_acc (kx : Fin n × Hypergrid m) :
        (innerAlg jstar.1 kx.1 kx.2).acceptProb p ≤
          1 - (11 / 12 : ℝ) * (if kx ∈ E_j then (1 : ℝ) else 0) := by
      by_cases hkx : kx ∈ E_j
      · rw [show (if kx ∈ E_j then (1 : ℝ) else 0) = 1 by split_ifs; rfl, mul_one]
        have hsnd := (collisionTest1D_performance (m (e.symm kx.1))
          (by positivity : 0 < (2 : ℝ)⁻¹ ^ (jstar.1 + 1))).2.2 _ (Finset.mem_filter.mp hkx).2
        have hsub_rej : (2 / 3 : ℝ) ≤
            (SubcubeAlg.ofMarginalSampleAlg (prefixRestr e kx.1 kx.2) (e.symm kx.1)
              (mem_stars_prefixRestr e kx.1 kx.2)
              (collisionTest1DAlg (m (e.symm kx.1)) ((2 : ℝ)⁻¹ ^ (jstar.1 + 1)))).rejectProb p := by
          rw [SubcubeAlg.rejectProb_def, SubcubeAlg.eval_ofMarginalSampleAlg,
            ← SampleAlg.rejectProb_def]; exact hsnd
        have hmaj := SubcubeAlg.rejectProb_majorityVote_ge r _ p hsub_rej
        have hsum := (innerAlg jstar.1 kx.1 kx.2).acceptProb_add_rejectProb p
        dsimp [innerAlg] at hsum ⊢; linarith
      · rw [show (if kx ∈ E_j then (1 : ℝ) else 0) = 0 by split_ifs; rfl, mul_zero, sub_zero]
        exact (innerAlg jstar.1 kx.1 kx.2).acceptProb_le_one p
    let p_j := (ε / (n : ℝ)) * (2 : ℝ) ^ (jstar.1 + 1) / (4 * (J : ℝ))
    have htrial_acc_ub : (baseSingleTrial m ε jstar.1).acceptProb p ≤ 1 - (11 / 12 : ℝ) * p_j := by
      have hsingle_acc_eq : (baseSingleTrial m ε jstar.1).acceptProb p =
          expectPMF μ_pair fun kx ↦ (innerAlg jstar.1 kx.1 kx.2).acceptProb p := by
        rw [hsingle_acc, expectPMF_bind]
        exact congrArg (expectPMF _) (funext fun k ↦ by rw [expectPMF_map])
      rw [hsingle_acc_eq]
      calc expectPMF μ_pair (fun kx ↦ (innerAlg jstar.1 kx.1 kx.2).acceptProb p)
          ≤ expectPMF μ_pair (fun kx ↦ 1 - (11 / 12 : ℝ) * (if kx ∈ E_j then (1 : ℝ) else 0)) :=
            expectPMF_mono μ_pair hpt_acc
        _ = 1 - (11 / 12 : ℝ) * probEvent μ_pair E_j := by
            rw [expectPMF_sub, expectPMF_const, expectPMF_const_mul, ← probEvent_eq_expectPMF]
        _ ≤ 1 - (11 / 12 : ℝ) * p_j := by linarith [hprob_lb]
    have hstage_acc_ub :
        (SubcubeAlg.allFin (baseUniformityStageSamples n ε jstar.1)
          (fun _ ↦ baseSingleTrial m ε jstar.1)).acceptProb p ≤ 1 / 3 := by
      rw [SubcubeAlg.acceptProb_allFin_const]
      have hsj_ge : 4 / p_j ≤ (baseUniformityStageSamples n ε jstar.1 : ℝ) := by
        rw [baseUniformityStageSamples_def, max_eq_left hε0.le, min_eq_left hε1]
        have heq : 4 / p_j = 16 * (n : ℝ) * (J : ℝ) / (ε * (2 : ℝ) ^ (jstar.1 + 1)) := by
          dsimp [p_j]; field_simp [hε0.ne', hn_pos.ne', hJ_pos.ne']; ring
        rw [heq]; exact Nat.le_ceil _
      have hpj_pos : 0 < p_j :=
        div_pos (mul_pos (div_pos hε0 hn_pos) (by positivity)) (mul_pos (by norm_num) hJ_pos)
      have hexp_pow : (Real.exp (-(11 / 12 : ℝ) * p_j)) ^ (baseUniformityStageSamples n ε jstar.1) ≤
          Real.exp (-3 : ℝ) := by
        rw [← Real.exp_nat_mul]; refine Real.exp_le_exp.mpr ?_
        have hmul := mul_le_mul_of_nonneg_right hsj_ge hpj_pos.le
        have h2 : (4 / p_j) * p_j = 4 := by field_simp [hpj_pos.ne']
        linarith
      have hexp_3 : Real.exp (-3 : ℝ) ≤ 1 / 8 := by
        have h23 : (8 : ℝ) ≤ Real.exp 3 := by
          have h1 := pow_le_pow_left₀ (by norm_num) two_le_exp_one 3
          rw [← Real.exp_nat_mul, mul_one] at h1; push_cast at h1; norm_num at h1; exact h1
        rw [show (-3 : ℝ) = -(3 : ℝ) by norm_num, Real.exp_neg, ← one_div,
          div_le_iff₀ (Real.exp_pos 3)]
        linarith
      calc ((baseSingleTrial m ε jstar.1).acceptProb p) ^ (baseUniformityStageSamples n ε jstar.1)
          ≤ (Real.exp (-(11 / 12 : ℝ) * p_j)) ^ (baseUniformityStageSamples n ε jstar.1) :=
            pow_le_pow_left₀ ((baseSingleTrial m ε jstar.1).acceptProb_nonneg p)
              (htrial_acc_ub.trans (by linarith [Real.add_one_le_exp (-(11 / 12 : ℝ) * p_j)])) _
        _ ≤ Real.exp (-3 : ℝ) := hexp_pow
        _ ≤ 1 / 8 := hexp_3
        _ ≤ 1 / 3 := by norm_num
    have hstage_rej_lb : (2 / 3 : ℝ) ≤
        (SubcubeAlg.allFin (baseUniformityStageSamples n ε jstar.1)
          (fun _ ↦ baseSingleTrial m ε jstar.1)).rejectProb p := by
      linarith [(SubcubeAlg.allFin (baseUniformityStageSamples n ε jstar.1)
        (fun _ ↦ baseSingleTrial m ε jstar.1)).acceptProb_add_rejectProb p]
    rw [baseUniformityAlg]
    exact hstage_rej_lb.trans (SubcubeAlg.le_rejectProb_allFin p
      (fun j : Fin J ↦ SubcubeAlg.allFin (baseUniformityStageSamples n ε j.1) fun _ ↦
        baseSingleTrial m ε j.1) jstar)

private lemma card_le_of_not_eq11 {ι : Type*} [Fintype ι] {ε σ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hσ0 : 0 < σ)
    (hnot : ¬ (Real.exp (-σ * (Fintype.card ι : ℝ) / 10) ≤ ε / 8)) :
    (Fintype.card ι : ℝ) ≤ 30 * (Real.log (1 / ε) + 1) * σ⁻¹ := by
  have hlog_lt := Real.log_lt_log (by positivity) (lt_of_not_ge hnot)
  rw [Real.log_exp] at hlog_lt
  have hlog_8ε : Real.log (ε / 8) = -Real.log (8 / ε) := by
    rw [← Real.log_inv]; congr 1; field_simp [hε0.ne']
  have hlog8 : Real.log 8 ≤ 3 := log_le_of_le_pow_two (by norm_num) (by norm_num)
  have hLε_ge1 : 1 ≤ Real.log (1 / ε) + 1 := by
    linarith [Real.log_nonneg ((one_le_div hε0).mpr hε1)]
  rw [hlog_8ε] at hlog_lt
  have h2 : Real.log (8 / ε) = Real.log 8 + Real.log (1 / ε) := by
    rw [← Real.log_mul (by norm_num) (by positivity)]; congr 1; ring
  have h3 : σ * (Fintype.card ι : ℝ) ≤ 30 * (Real.log (1 / ε) + 1) := by linarith
  rw [← div_eq_mul_inv, le_div_iff₀ hσ0]; linarith

/-- Query-complexity corollary of `baseUniformityAlg_performance` when `(n, ε)` violates
Equation `(\ref{equation11})` (`exp(-σ n / 10) ≤ ε / 8`). -/
theorem baseUniformityAlg_queryCost_of_not_eq11 {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] (m : ι → ℕ) [∀ i, NeZero (m i)] (hm : ValidSideLengths m)
    {ε σ : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hσ0 : 0 < σ) (hσ1 : σ ≤ 1)
    (hnot : ¬ (Real.exp (-σ * (Fintype.card ι : ℝ) / 10) ≤ ε / 8)) :
    ((baseUniformityAlg m hm ε).queryCost : ℝ) ≤
      1861263360000 * √(maxSide m : ℝ) / ε ^ 2 *
        (Real.log (1 / ε) + 1) ^ 4 * σ⁻¹ ^ 2 * (Real.log (σ⁻¹) + 1) ^ 2 := by
  let n := Fintype.card ι
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr Fintype.card_pos
  have hn_pos : (0 : ℝ) < n := by linarith
  let Lε := Real.log (1 / ε) + 1
  have hn_ub := card_le_of_not_eq11 hε0 hε1 hσ0 hnot
  have hn_sq : (n : ℝ) ^ 2 ≤ 900 * Lε ^ 2 * σ⁻¹ ^ 2 :=
    (pow_le_pow_left₀ hn_pos.le hn_ub 2).trans_eq (by ring)
  have hLε_ge1 : 1 ≤ Lε := by linarith [Real.log_nonneg ((one_le_div hε0).mpr hε1)]
  have hL_le_inv : Lε ≤ 1 / ε := by
    linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 / ε)]
  have hlog120 : Real.log 120 ≤ 7 := log_le_of_le_pow_two (by norm_num) (by norm_num)
  have hlog_4nε : Real.log (4 * (n : ℝ) / ε) + 1 ≤ 8 * Lε * (Real.log (σ⁻¹) + 1) := by
    have h4n_ub : 4 * (n : ℝ) / ε ≤ 120 * (1 / ε) ^ 2 * σ⁻¹ := by
      have hLσ : 30 * Lε * σ⁻¹ ≤ 30 * (1 / ε) * σ⁻¹ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hL_le_inv (by norm_num)) (by positivity)
      calc 4 * (n : ℝ) / ε ≤ 4 * (30 * Lε * σ⁻¹) / ε :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hn_ub (by norm_num)) hε0.le
        _ ≤ 4 * (30 * (1 / ε) * σ⁻¹) / ε :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hLσ (by norm_num)) hε0.le
        _ = 120 * (1 / ε) ^ 2 * σ⁻¹ := by ring
    have h1 := Real.log_le_log (by positivity) h4n_ub
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by norm_num) (by positivity), Real.log_pow] at h1
    push_cast at h1
    have hlogσ_nn : 0 ≤ Real.log (σ⁻¹) := Real.log_nonneg ((one_le_inv₀ hσ0).mpr hσ1)
    nlinarith
  have hlog_sq : (Real.log (4 * (n : ℝ) / ε) + 1) ^ 2 ≤
      64 * Lε ^ 2 * (Real.log (σ⁻¹) + 1) ^ 2 := by
    have hpos : 0 ≤ Real.log (4 * (n : ℝ) / ε) + 1 :=
      add_nonneg (Real.log_nonneg (by rw [le_div_iff₀ hε0]; nlinarith)) zero_le_one
    exact (pow_le_pow_left₀ hpos hlog_4nε 2).trans_eq (by ring)
  refine (baseUniformityAlg_performance m hm hε0 hε1).1.trans ?_
  have hmul := mul_le_mul_of_nonneg_left
    (mul_le_mul hn_sq hlog_sq (sq_nonneg _) (by positivity))
    (show (0 : ℝ) ≤ 32313600 * √(maxSide m : ℝ) / ε ^ 2 by positivity)
  calc 32313600 * (n : ℝ) ^ 2 * √(maxSide m : ℝ) / ε ^ 2 * (Real.log (4 * (n : ℝ) / ε) + 1) ^ 2
      = (32313600 * √(maxSide m : ℝ) / ε ^ 2) *
          ((n : ℝ) ^ 2 * (Real.log (4 * (n : ℝ) / ε) + 1) ^ 2) := by ring
    _ ≤ (32313600 * √(maxSide m : ℝ) / ε ^ 2) *
          ((900 * Lε ^ 2 * σ⁻¹ ^ 2) * (64 * Lε ^ 2 * (Real.log (σ⁻¹) + 1) ^ 2)) := hmul
    _ = 1861263360000 * √(maxSide m : ℝ) / ε ^ 2 * Lε ^ 4 * σ⁻¹ ^ 2 *
          (Real.log (σ⁻¹) + 1) ^ 2 := by
        dsimp [Lε]; ring

/-- Polylogarithmic specialization of `baseUniformityAlg_queryCost_of_not_eq11` for
`σ ≥ (C₀ * log⁴(16 / ε))⁻¹`. -/
theorem baseUniformityAlg_queryCost_of_not_eq11_polylog {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] (m : ι → ℕ) [∀ i, NeZero (m i)] (hm : ValidSideLengths m)
    {ε σ C₀ : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hC₀ : 1 ≤ C₀)
    (hσ_lb : (C₀ * (Real.log (16 / ε)) ^ 4)⁻¹ ≤ σ)
    (hnot : ¬ (Real.exp (-σ * (Fintype.card ι : ℝ) / 10) ≤ ε / 8)) :
    ((baseUniformityAlg m hm ε).queryCost : ℝ) ≤
      (2 ^ 60 : ℝ) * C₀ ^ 2 * (Real.log C₀ + 1) ^ 2 * √(maxSide m : ℝ) / ε ^ 2 *
        (Real.log (1 / ε) + 1) ^ 12 := by
  let n := Fintype.card ι
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr Fintype.card_pos
  have hn_pos : (0 : ℝ) < n := by linarith
  let Lε := Real.log (1 / ε) + 1
  let LC := Real.log C₀ + 1
  have hLε1 : 1 ≤ Lε := by linarith [Real.log_nonneg ((one_le_div hε0).mpr hε1)]
  have hlog16_pos : 0 < Real.log (16 / ε) := Real.log_pos (by rw [lt_div_iff₀ hε0]; linarith)
  have hσ0 : 0 < σ := lt_of_lt_of_le (inv_pos.mpr (by positivity)) hσ_lb
  have hσ_inv : σ⁻¹ ≤ C₀ * (Real.log (16 / ε)) ^ 4 := inv_le_of_inv_le₀ (by positivity) hσ_lb
  have hlog16 : Real.log (16 / ε) ≤ 4 * Lε := by
    have h16 : Real.log 16 ≤ 4 := log_le_of_le_pow_two (by norm_num) (by norm_num)
    have hmul : Real.log (16 / ε) = Real.log 16 + Real.log (1 / ε) := by
      rw [← Real.log_mul (by norm_num) (by positivity)]; congr 1; ring
    linarith [Real.log_nonneg ((one_le_div hε0).mpr hε1)]
  have hσ_inv_poly : σ⁻¹ ≤ 256 * C₀ * Lε ^ 4 :=
    hσ_inv.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog16_pos.le hlog16 4)
      (by linarith)).trans_eq (by ring))
  have hn_ub : (n : ℝ) ≤ 7680 * C₀ * Lε ^ 5 := by
    refine (card_le_of_not_eq11 hε0 hε1 hσ0 hnot).trans ?_
    exact (mul_le_mul_of_nonneg_left hσ_inv_poly (by linarith)).trans_eq (by ring)
  have hn_sq : (n : ℝ) ^ 2 ≤ 7680 ^ 2 * C₀ ^ 2 * Lε ^ 10 :=
    (pow_le_pow_left₀ hn_pos.le hn_ub 2).trans_eq (by ring)
  have hL_le_inv : Lε ≤ 1 / ε := by
    linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 / ε)]
  have h4n_ub : 4 * (n : ℝ) / ε ≤ 30720 * C₀ * (1 / ε) ^ 6 := by
    have h5 : Lε ^ 5 ≤ (1 / ε) ^ 5 := pow_le_pow_left₀ (by linarith) hL_le_inv 5
    have h5c : 7680 * C₀ * Lε ^ 5 ≤ 7680 * C₀ * (1 / ε) ^ 5 :=
      mul_le_mul_of_nonneg_left h5 (by positivity)
    calc 4 * (n : ℝ) / ε ≤ 4 * (7680 * C₀ * Lε ^ 5) / ε :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hn_ub (by norm_num)) hε0.le
      _ ≤ 4 * (7680 * C₀ * (1 / ε) ^ 5) / ε :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h5c (by norm_num)) hε0.le
      _ = 30720 * C₀ * (1 / ε) ^ 6 := by ring
  have hlog_4nε : Real.log (4 * (n : ℝ) / ε) + 1 ≤ 16 * LC * Lε := by
    have h1 := Real.log_le_log (by positivity) h4n_ub
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by norm_num) (by positivity), Real.log_pow] at h1
    push_cast at h1
    have hlog30720 : Real.log 30720 ≤ 15 := log_le_of_le_pow_two (by norm_num) (by norm_num)
    have hC_nn : 0 ≤ Real.log C₀ := Real.log_nonneg hC₀
    have hε_nn : 0 ≤ Real.log (1 / ε) := Real.log_nonneg ((one_le_div hε0).mpr hε1)
    nlinarith
  have hlog_sq : (Real.log (4 * (n : ℝ) / ε) + 1) ^ 2 ≤ 256 * LC ^ 2 * Lε ^ 2 := by
    have hpos : 0 ≤ Real.log (4 * (n : ℝ) / ε) + 1 :=
      add_nonneg (Real.log_nonneg (by rw [le_div_iff₀ hε0]; nlinarith)) zero_le_one
    exact (pow_le_pow_left₀ hpos hlog_4nε 2).trans_eq (by ring)
  have hpow12 : Lε ^ 10 * Lε ^ 2 = Lε ^ 12 := by rw [← pow_add]
  calc ((baseUniformityAlg m hm ε).queryCost : ℝ)
      ≤ 32313600 * (n : ℝ) ^ 2 * √(maxSide m : ℝ) / ε ^ 2 *
          (Real.log (4 * (n : ℝ) / ε) + 1) ^ 2 := (baseUniformityAlg_performance m hm hε0 hε1).1
    _ = (32313600 * √(maxSide m : ℝ) / ε ^ 2) *
          ((n : ℝ) ^ 2 * (Real.log (4 * (n : ℝ) / ε) + 1) ^ 2) := by ring
    _ ≤ (32313600 * √(maxSide m : ℝ) / ε ^ 2) *
          ((7680 ^ 2 * C₀ ^ 2 * Lε ^ 10) * (256 * LC ^ 2 * Lε ^ 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hn_sq hlog_sq (sq_nonneg _) (by positivity))
          (by positivity)
    _ = (32313600 * 7680 ^ 2 * 256) *
          (C₀ ^ 2 * LC ^ 2 * √(maxSide m : ℝ) / ε ^ 2 * Lε ^ 12) := by
        rw [← hpow12]; ring
    _ ≤ (2 ^ 60 : ℝ) * (C₀ ^ 2 * LC ^ 2 * √(maxSide m : ℝ) / ε ^ 2 * Lε ^ 12) :=
        mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    _ = (2 ^ 60 : ℝ) * C₀ ^ 2 * (Real.log C₀ + 1) ^ 2 * √(maxSide m : ℝ) / ε ^ 2 *
          (Real.log (1 / ε) + 1) ^ 12 := by dsimp [LC, Lε]; ring

end BaseUniformityTester

end Papers.arxiv_2302_09013
