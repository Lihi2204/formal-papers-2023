module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yukuan Hu, Mengyu Li, Xin Liu, Cheng Meng,
   "Sampling-based methods for multi-block optimization problems over transport polytopes",
   arXiv:2306.16763, https://arxiv.org/abs/2306.16763, DOI: https://doi.org/10.1090/mcom/3989.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_16763.EralmConvergence
public import Papers.arxiv_2306_16763.QuantumMMOT

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Mesh-Discretization Asymptotics of ERALM and Cascadic Multigrid Prolongation

Mesh-discretization scaling regime, quasi-uniform marginal and entropy bounds, asymptotic
vanishing of the ERALM average stationarity residual as the total problem dimension diverges,
cascadic multigrid prolongation with exact marginal preservation, and concrete multi-electron
repulsive Coulomb MMOT inhabitation witnesses.

## Main declarations

* `HasDiscretizationScaling`, `HasBalancedBlockSizes`, `marginal_quasiUniform_bounds`,
  `diamBound_le_of_quasiUniform`, `neg_negEntropy_outerProd_le_of_quasiUniform`,
  `eralm_asymptotic_average_residual_tendsto_zero`: discretization scaling conditions,
  quasi-uniform diameter and entropy bounds, and asymptotic vanishing of the average stationarity
  residual.
* `fiberCard`, `prolongateMatrix`, `prolongateBlock`, `prolongateMatrix_mem_transportPolytope`,
  `prolongateBlock_mem_multiTransportPolytope`: cascadic multigrid prolongation operator and
  exact feasibility preservation across mesh refinements.
* `mmotObj_nonneg_of_nonneg`, `mmot_eralm_nonvacuity_witness`: nonnegativity of repulsive MMOT
  energy and concrete 3-electron (`N = 2` blocks, `K = 3` elements) Coulomb MMOT witness
  inhabiting all convergence hypotheses jointly.

## Source correspondence

From `MBOTP-Sampling.tex` (`arXiv:2306.16763`):

* Section 4:
  `HasDiscretizationScaling`, `HasBalancedBlockSizes`, `marginal_quasiUniform_bounds`,
  `diamBound_le_of_quasiUniform`, `neg_negEntropy_outerProd_le_of_quasiUniform`,
  `eralm_asymptotic_average_residual_tendsto_zero`.
* Section 5.1: `mmotObj_nonneg_of_nonneg`,
  `mmot_eralm_nonvacuity_witness`.
* Section 5.5: `fiberCard`,
  `prolongateMatrix`, `prolongateBlock`, `prolongateMatrix_mem_transportPolytope`,
  `prolongateBlock_mem_multiTransportPolytope`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set Topology
open scoped BigOperators Matrix

namespace Papers.arxiv_2306_16763

/-! ### Discretization scaling and asymptotic stationarity of ERALM -/

section Asymptotics

/-- **Discretization scaling conditions** along a sequence of mesh discretizations indexed by
`k : ℕ`:
- positive block dimensions `1 ≤ m k i` and `1 ≤ n k i`;
- uniform lower bound `fLow` on `f k` across `multiTransportPolytope (a k) (b k)`;
- nonnegative unit-mass marginals with quasi-uniform entry ratio `≤ q` (`q > 0`), i.e.,
  `0 ≤ a k i j`, `0 ≤ b k i l`, `∑ j, a k i j = 1`, `∑ l, b k i l = 1`,
  `a k i j ≤ q * a k i j'`, and `b k i l ≤ q * b k i l'`;
- block Lipschitz gradient `HasBlockLipschitzGrad (a k) (b k) (L k) (f k) (grad k)` with
  `L k ≤ C_L * ∑ i, ((m k i + n k i : ℝ) ^ theta)` (`0 ≤ theta`, `0 < C_L`). -/
def HasDiscretizationScaling {N : ℕ} (m n : ℕ → Fin N → ℕ)
    (a : ∀ k i, Fin (m k i) → ℝ) (b : ∀ k i, Fin (n k i) → ℝ)
    (L : ℕ → ℝ) (f : ∀ k, BlockMatrix (m k) (n k) → ℝ)
    (grad : ∀ k i, BlockMatrix (m k) (n k) → Matrix (Fin (m k i)) (Fin (n k i)) ℝ)
    (fLow q theta C_L : ℝ) : Prop :=
  0 < q ∧ 0 ≤ theta ∧ 0 < C_L ∧
  (∀ k i, 1 ≤ m k i ∧ 1 ≤ n k i) ∧
  (∀ k, ∀ Y ∈ multiTransportPolytope (a k) (b k), fLow ≤ f k Y) ∧
  (∀ k i j, 0 ≤ a k i j) ∧ (∀ k i l, 0 ≤ b k i l) ∧
  (∀ k i, ∑ j, a k i j = 1) ∧ (∀ k i, ∑ l, b k i l = 1) ∧
  (∀ k i j j', a k i j ≤ q * a k i j') ∧
  (∀ k i l l', b k i l ≤ q * b k i l') ∧
  (∀ k, 0 < L k ∧ HasBlockLipschitzGrad (a k) (b k) (L k) (f k) (grad k) ∧
    L k ≤ C_L * ∑ i : Fin N, ((m k i + n k i : ℕ) : ℝ) ^ theta)

theorem hasDiscretizationScaling_def {N : ℕ} (m n : ℕ → Fin N → ℕ)
    (a : ∀ k i, Fin (m k i) → ℝ) (b : ∀ k i, Fin (n k i) → ℝ)
    (L : ℕ → ℝ) (f : ∀ k, BlockMatrix (m k) (n k) → ℝ)
    (grad : ∀ k i, BlockMatrix (m k) (n k) → Matrix (Fin (m k i)) (Fin (n k i)) ℝ)
    (fLow q theta C_L : ℝ) :
    HasDiscretizationScaling m n a b L f grad fLow q theta C_L =
      (0 < q ∧ 0 ≤ theta ∧ 0 < C_L ∧
      (∀ k i, 1 ≤ m k i ∧ 1 ≤ n k i) ∧
      (∀ k, ∀ Y ∈ multiTransportPolytope (a k) (b k), fLow ≤ f k Y) ∧
      (∀ k i j, 0 ≤ a k i j) ∧ (∀ k i l, 0 ≤ b k i l) ∧
      (∀ k i, ∑ j, a k i j = 1) ∧ (∀ k i, ∑ l, b k i l = 1) ∧
      (∀ k i j j', a k i j ≤ q * a k i j') ∧
      (∀ k i l l', b k i l ≤ q * b k i l') ∧
      (∀ k, 0 < L k ∧ HasBlockLipschitzGrad (a k) (b k) (L k) (f k) (grad k) ∧
        L k ≤ C_L * ∑ i : Fin N, ((m k i + n k i : ℕ) : ℝ) ^ theta)) := rfl

@[simp, grind =]
theorem hasDiscretizationScaling_iff {N : ℕ} {m n : ℕ → Fin N → ℕ}
    {a : ∀ k i, Fin (m k i) → ℝ} {b : ∀ k i, Fin (n k i) → ℝ}
    {L : ℕ → ℝ} {f : ∀ k, BlockMatrix (m k) (n k) → ℝ}
    {grad : ∀ k i, BlockMatrix (m k) (n k) → Matrix (Fin (m k i)) (Fin (n k i)) ℝ}
    {fLow q theta C_L : ℝ} :
    HasDiscretizationScaling m n a b L f grad fLow q theta C_L ↔
      0 < q ∧ 0 ≤ theta ∧ 0 < C_L ∧
      (∀ k i, 1 ≤ m k i ∧ 1 ≤ n k i) ∧
      (∀ k, ∀ Y ∈ multiTransportPolytope (a k) (b k), fLow ≤ f k Y) ∧
      (∀ k i j, 0 ≤ a k i j) ∧ (∀ k i l, 0 ≤ b k i l) ∧
      (∀ k i, ∑ j, a k i j = 1) ∧ (∀ k i, ∑ l, b k i l = 1) ∧
      (∀ k i j j', a k i j ≤ q * a k i j') ∧
      (∀ k i l l', b k i l ≤ q * b k i l') ∧
      (∀ k, 0 < L k ∧ HasBlockLipschitzGrad (a k) (b k) (L k) (f k) (grad k) ∧
        L k ≤ C_L * ∑ i : Fin N, ((m k i + n k i : ℕ) : ℝ) ^ theta) := Iff.rfl

/-- **Uniform block-size balance**: `(m k i + n k i : ℝ) ≤ xi * (m k i' + n k i' : ℝ)` for all `k`
and blocks `i, i'`. -/
def HasBalancedBlockSizes {N : ℕ} (m n : ℕ → Fin N → ℕ) (xi : ℝ) : Prop :=
  0 ≤ xi ∧ ∀ k (i i' : Fin N),
    ((m k i + n k i : ℕ) : ℝ) ≤ xi * ((m k i' + n k i' : ℕ) : ℝ)

theorem hasBalancedBlockSizes_def {N : ℕ} (m n : ℕ → Fin N → ℕ) (xi : ℝ) :
    HasBalancedBlockSizes m n xi =
      (0 ≤ xi ∧ ∀ k (i i' : Fin N),
        ((m k i + n k i : ℕ) : ℝ) ≤ xi * ((m k i' + n k i' : ℕ) : ℝ)) := rfl

@[simp, grind =]
theorem hasBalancedBlockSizes_iff {N : ℕ} {m n : ℕ → Fin N → ℕ} {xi : ℝ} :
    HasBalancedBlockSizes m n xi ↔
      0 ≤ xi ∧ ∀ k (i i' : Fin N),
        ((m k i + n k i : ℕ) : ℝ) ≤ xi * ((m k i' + n k i' : ℕ) : ℝ) := Iff.rfl

/-- Under quasi-uniform unit-mass marginals (`u j ≤ q * u j'`), every marginal entry is bounded
below by `1 / (q * d)` and above by `q / d`. -/
theorem marginal_quasiUniform_bounds {d : ℕ} (hd : 1 ≤ d) {u : Fin d → ℝ}
    (hu1 : ∑ j, u j = 1) {q : ℝ} (hq : 0 < q)
    (hqu : ∀ j j', u j ≤ q * u j') (j : Fin d) :
    1 ≤ q ∧ 1 / (q * (d : ℝ)) ≤ u j ∧ u j ≤ q / (d : ℝ) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hq1 : 1 ≤ q := by
    have hsum_le : ∑ j' : Fin d, u j' ≤ ∑ j' : Fin d, q * u j' :=
      Finset.sum_le_sum fun j' _ ↦ hqu j' j'
    rwa [← Finset.mul_sum, hu1, mul_one] at hsum_le
  have hlo : 1 / (q * (d : ℝ)) ≤ u j := by
    rw [div_le_iff₀ (mul_pos hq hd_pos)]
    have hsum_le : (1 : ℝ) ≤ ∑ _j' : Fin d, q * u j :=
      hu1 ▸ Finset.sum_le_sum fun j' _ ↦ hqu j' j
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_le
    linarith
  have hhi : u j ≤ q / (d : ℝ) := by
    rw [le_div_iff₀ hd_pos]
    have hsum_ge : ∑ _j' : Fin d, u j ≤ ∑ j' : Fin d, q * u j' :=
      Finset.sum_le_sum fun j' _ ↦ hqu j j'
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← Finset.mul_sum, hu1, mul_one] at hsum_ge
    linarith
  exact ⟨hq1, hlo, hhi⟩

/-- Under quasi-uniform unit-mass marginals (`1 ≤ m, n`), the single-block diameter bound satisfies
`diamBound a b ≤ q`. -/
theorem diamBound_le_of_quasiUniform {m' n' : ℕ} (hm : 1 ≤ m')
    {a : Fin m' → ℝ} (b : Fin n' → ℝ) (ha : ∀ j, 0 ≤ a j)
    (ha1 : ∑ j, a j = 1) {q : ℝ} (hq : 0 < q)
    (hqa : ∀ j j', a j ≤ q * a j') :
    diamBound a b ≤ q := by
  have hm_pos : (0 : ℝ) < (m' : ℝ) := by exact_mod_cast hm
  have ha_inf : ‖a‖ ≤ q / (m' : ℝ) :=
    (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (ha j)]
      exact (marginal_quasiUniform_bounds hm ha1 hq hqa j).2.2
  have hm1 : (1 : ℝ) ≤ Real.sqrt m' := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hm)
  calc diamBound a b ≤ Real.sqrt m' * ‖a‖ := min_le_left _ _
    _ ≤ Real.sqrt m' * (q / (m' : ℝ)) := mul_le_mul_of_nonneg_left ha_inf (Real.sqrt_nonneg _)
    _ = q / Real.sqrt m' := by
        have hs_ne : Real.sqrt m' ≠ 0 := (Real.sqrt_pos.2 hm_pos).ne'
        rw [eq_div_iff hs_ne, mul_right_comm, Real.mul_self_sqrt hm_pos.le,
          mul_div_cancel₀ _ hm_pos.ne']
    _ ≤ q / 1 := div_le_div_of_nonneg_left hq.le zero_lt_one hm1
    _ = q := div_one q

/-- Under quasi-uniform unit-mass marginals (`1 ≤ m, n`), `-negEntropy (outerProd a b) ≤
1 + 2 * log q + log (m * n)`. -/
theorem neg_negEntropy_outerProd_le_of_quasiUniform {m' n' : ℕ} (hm : 1 ≤ m') (hn : 1 ≤ n')
    {a : Fin m' → ℝ} {b : Fin n' → ℝ} (ha : ∀ j, 0 ≤ a j) (hb : ∀ k, 0 ≤ b k)
    (ha1 : ∑ j, a j = 1) (hb1 : ∑ k, b k = 1) {q : ℝ} (hq : 0 < q)
    (hqa : ∀ j j', a j ≤ q * a j') (hqb : ∀ k k', b k ≤ q * b k') :
    -negEntropy (outerProd a b) ≤ 1 + 2 * Real.log q + Real.log ((m' : ℝ) * (n' : ℝ)) := by
  have hm_pos : (0 : ℝ) < (m' : ℝ) := by exact_mod_cast hm
  have hn_pos : (0 : ℝ) < (n' : ℝ) := by exact_mod_cast hn
  have hterm : ∀ j k, -(outerProd a b j k * (Real.log (outerProd a b j k) - 1)) ≤
      outerProd a b j k * (1 + 2 * Real.log q + Real.log ((m' : ℝ) * (n' : ℝ))) := fun j k ↦ by
    have ha_lo := (marginal_quasiUniform_bounds hm ha1 hq hqa j).2.1
    have hb_lo := (marginal_quasiUniform_bounds hn hb1 hq hqb k).2.1
    have hprod_lo : 1 / (q ^ 2 * ((m' : ℝ) * (n' : ℝ))) ≤ outerProd a b j k := by
      rw [outerProd_apply]
      have hmul := mul_le_mul ha_lo hb_lo (by positivity) (ha j)
      rwa [show (1 / (q * (m' : ℝ))) * (1 / (q * (n' : ℝ))) =
        1 / (q ^ 2 * ((m' : ℝ) * (n' : ℝ))) by ring] at hmul
    have h1 := Real.log_le_log (by positivity) hprod_lo
    rw [one_div, Real.log_inv, Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Nat.cast_ofNat] at h1
    calc -(outerProd a b j k * (Real.log (outerProd a b j k) - 1))
        = outerProd a b j k * (1 - Real.log (outerProd a b j k)) := by ring
      _ ≤ outerProd a b j k * (1 + 2 * Real.log q + Real.log ((m' : ℝ) * (n' : ℝ))) :=
          mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (ha j) (hb k))
  have hsum_op : ∑ j, ∑ k, outerProd a b j k = 1 := by
    simp_rw [outerProd_apply, ← Finset.mul_sum, hb1, mul_one, ha1]
  rw [negEntropy_def, ← Finset.sum_neg_distrib]
  calc ∑ x : Fin m', -(∑ y : Fin n', outerProd a b x y * (Real.log (outerProd a b x y) - 1))
      = ∑ x : Fin m', ∑ y : Fin n',
          -(outerProd a b x y * (Real.log (outerProd a b x y) - 1)) :=
        Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_neg_distrib _).symm
    _ ≤ ∑ x : Fin m', ∑ y : Fin n',
          outerProd a b x y * (1 + 2 * Real.log q + Real.log ((m' : ℝ) * (n' : ℝ))) :=
        Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦ hterm x y
    _ = (∑ x : Fin m', ∑ y : Fin n', outerProd a b x y) *
          (1 + 2 * Real.log q + Real.log ((m' : ℝ) * (n' : ℝ))) := by simp_rw [← Finset.sum_mul]
    _ = 1 + 2 * Real.log q + Real.log ((m' : ℝ) * (n' : ℝ)) := by rw [hsum_op, one_mul]

/-- **Asymptotic stationarity of ERALM**: under `HasDiscretizationScaling`, suppose the total
problem dimension `∑ i, (m k i + n k i) → +∞` as `k → ∞`, initial objectives satisfy
`f k (X k 0) ≤ M`, iteration counts satisfy `tMax k > 0` and
`c_t * ∑ i, (m k i + n k i)^eta ≤ tMax k` (`c_t > 0`, `eta > theta`), and regularization parameters
satisfy `lam k * ∑ i, log (m k i * n k i) → 0` (matching `lam = o(1 / ∑ i, log (m_i n_i))`
once at least one block has `m_i * n_i ≥ 2`, which holds eventually as `∑ i, (m_i + n_i) → ∞`).
Then the ERALM average stationarity residual converges to `0` as `k → ∞`. -/
theorem eralm_asymptotic_average_residual_tendsto_zero {N : ℕ} (hN : 0 < N)
    {m n : ℕ → Fin N → ℕ}
    {a : ∀ k i, Fin (m k i) → ℝ} {b : ∀ k i, Fin (n k i) → ℝ}
    {L : ℕ → ℝ} {f : ∀ k, BlockMatrix (m k) (n k) → ℝ}
    {grad : ∀ k i, BlockMatrix (m k) (n k) → Matrix (Fin (m k i)) (Fin (n k i)) ℝ}
    {fLow q theta C_L : ℝ}
    (hdisc : HasDiscretizationScaling m n a b L f grad fLow q theta C_L)
    (hdiv : Tendsto (fun k ↦ ∑ i : Fin N, (m k i + n k i)) atTop atTop)
    {M eta c_t : ℝ} (heta : theta < eta) (hct : 0 < c_t)
    {tMax : ℕ → ℕ} {lam : ℕ → ℝ}
    {X Xtilde : ∀ k, ℕ → BlockMatrix (m k) (n k)}
    (hfM : ∀ᶠ k in atTop, f k (X k 0) ≤ M)
    (htMax_pos : ∀ᶠ k in atTop, 0 < tMax k)
    (htMax_omega : ∀ᶠ k in atTop,
      c_t * (∑ i : Fin N, ((m k i + n k i : ℕ) : ℝ) ^ eta) ≤ (tMax k : ℝ))
    (hlam_o : Tendsto (fun k ↦ lam k * ∑ i : Fin N, Real.log ((m k i : ℝ) * (n k i : ℝ)))
      atTop (nhds 0))
    (hseq : ∀ᶠ k in atTop, IsEralmSeq (a k) (b k) (grad k)
      (fun _ _ ↦ lam k)
      (fun _ _ ↦ eralmOptimalStepSize (a k) (b k) (L k) (f k (X k 0)) fLow (tMax k))
      (X k) (Xtilde k)) :
    Tendsto (fun k ↦ (1 / (tMax k : ℝ)) *
      ∑ t ∈ Finset.range (tMax k), totalResidual (a k) (b k) (grad k) (X k t))
      atTop (nhds 0) := by
  obtain ⟨hq, htheta, hCL, hmn_ge1, hfLow, ha_nn, hb_nn, ha1, hb1, hqa, hqb, hLip⟩ := hdisc
  let S : ℕ → ℝ := fun k ↦ ∑ i : Fin N, ((m k i + n k i : ℕ) : ℝ)
  have hS_atTop : Tendsto S atTop atTop := by
    rw [show S = fun k ↦ ((∑ i : Fin N, (m k i + n k i) : ℕ) : ℝ) by ext k; simp [S]]
    exact tendsto_natCast_atTop_atTop.comp hdiv
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hev_big : ∀ᶠ k in atTop, (2 * N + 1 : ℕ) ≤ ∑ i : Fin N, (m k i + n k i) :=
    hdiv.eventually_ge_atTop (2 * N + 1)
  have hlog_sum_ge : ∀ᶠ k in atTop,
      Real.log 2 ≤ ∑ i : Fin N, Real.log ((m k i : ℝ) * (n k i : ℝ)) := by
    filter_upwards [hev_big] with k hk
    have hex_ge3 : ∃ i₀ : Fin N, 3 ≤ m k i₀ + n k i₀ := by
      by_contra hno; push Not at hno
      have hle : ∑ i : Fin N, (m k i + n k i) ≤ ∑ _i : Fin N, 2 :=
        Finset.sum_le_sum fun i _ ↦ Nat.le_of_lt_succ (hno i)
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hle
      omega
    obtain ⟨i₀, hi₀⟩ := hex_ge3
    have hm1 := (hmn_ge1 k i₀).1
    have hn1 := (hmn_ge1 k i₀).2
    have hprod2 : (2 : ℝ) ≤ (m k i₀ : ℝ) * (n k i₀ : ℝ) := by
      exact_mod_cast (show 2 ≤ m k i₀ * n k i₀ by nlinarith)
    have hterm_nn : ∀ i : Fin N, 0 ≤ Real.log ((m k i : ℝ) * (n k i : ℝ)) := fun i ↦ by
      refine Real.log_nonneg ?_
      exact_mod_cast Nat.mul_le_mul (hmn_ge1 k i).1 (hmn_ge1 k i).2
    exact (Real.log_le_log zero_lt_two hprod2).trans
      (Finset.single_le_sum (fun i _ ↦ hterm_nn i) (Finset.mem_univ i₀))
  have hlam_pos : ∀ᶠ k in atTop, 0 < lam k := by
    filter_upwards [hseq] with k hk; exact (hk.2 0).1 ⟨0, hN⟩
  have hlam_zero : Tendsto lam atTop (nhds 0) := by
    refine squeeze_zero' (hlam_pos.mono fun _ h ↦ h.le) ?_
      (by simpa using hlam_o.const_mul (Real.log 2)⁻¹)
    filter_upwards [hlam_pos, hlog_sum_ge] with k hlk hlg
    rw [inv_mul_eq_div, le_div_iff₀ hlog2_pos]; nlinarith
  have hdBar_le : ∀ k, maxDiamBound (a k) (b k) ≤ q := fun k ↦
    (maxDiamBound_le_iff hq.le).2 fun i ↦
      diamBound_le_of_quasiUniform (hmn_ge1 k i).1 (b k i) (ha_nn k i) (ha1 k i) hq (hqa k i)
  have hhBar_le : ∀ k, maxNegEntropyOuterProd (a k) (b k) ≤
      (1 + 2 * |Real.log q|) + ∑ i : Fin N, Real.log ((m k i : ℝ) * (n k i : ℝ)) := fun k ↦ by
    have hlog_nn : ∀ i : Fin N, 0 ≤ Real.log ((m k i : ℝ) * (n k i : ℝ)) := fun i ↦ by
      refine Real.log_nonneg ?_
      exact_mod_cast Nat.mul_le_mul (hmn_ge1 k i).1 (hmn_ge1 k i).2
    simp only [maxNegEntropyOuterProd_def, hN, ↓reduceDIte]
    have hbd_i : ∀ i : Fin N, -negEntropy (outerProd (a k i) (b k i)) ≤
        (1 + 2 * |Real.log q|) + ∑ i' : Fin N, Real.log ((m k i' : ℝ) * (n k i' : ℝ)) :=
      fun i ↦ by
        have h1 := neg_negEntropy_outerProd_le_of_quasiUniform
          (hmn_ge1 k i).1 (hmn_ge1 k i).2 (ha_nn k i) (hb_nn k i)
          (ha1 k i) (hb1 k i) hq (hqa k i) (hqb k i)
        have h2 : Real.log ((m k i : ℝ) * (n k i : ℝ)) ≤
            ∑ i' : Fin N, Real.log ((m k i' : ℝ) * (n k i' : ℝ)) :=
          Finset.single_le_sum (fun i' _ ↦ hlog_nn i') (Finset.mem_univ i)
        linarith [le_abs_self (Real.log q)]
    exact (Finset.fold_max_le _).2 ⟨hbd_i ⟨0, hN⟩, fun i _ ↦ hbd_i i⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 hN
  let gap_const : ℝ := max 0 (M - fLow)
  have hratio_zero : Tendsto (fun k ↦
      2 * q * (2 * (N : ℝ) + 1) *
        Real.sqrt ((C_L * (N : ℝ) * gap_const / c_t) *
          ((S k / (N : ℝ)) ^ (-(eta - theta)))))
      atTop (nhds 0) := by
    have hdivN : Tendsto (fun k ↦ S k / (N : ℝ)) atTop atTop := hS_atTop.atTop_div_const hN_pos
    have hrpow_zero : Tendsto (fun k ↦ (S k / (N : ℝ)) ^ (-(eta - theta))) atTop (nhds 0) :=
      (tendsto_rpow_neg_atTop (sub_pos.2 heta)).comp hdivN
    have hmul_zero : Tendsto (fun k ↦ (C_L * (N : ℝ) * gap_const / c_t) *
        ((S k / (N : ℝ)) ^ (-(eta - theta)))) atTop (nhds 0) := by
      simpa using hrpow_zero.const_mul (C_L * (N : ℝ) * gap_const / c_t)
    have hsqrt_zero : Tendsto (fun k ↦ Real.sqrt ((C_L * (N : ℝ) * gap_const / c_t) *
        ((S k / (N : ℝ)) ^ (-(eta - theta))))) atTop (nhds 0) := by
      have hc := (Real.continuous_sqrt.tendsto 0).comp hmul_zero
      rwa [Real.sqrt_zero] at hc
    simpa using hsqrt_zero.const_mul (2 * q * (2 * (N : ℝ) + 1))
  have hent_zero : Tendsto (fun k ↦
      (N : ℝ) * lam k * (1 + 2 * |Real.log q|) +
        (N : ℝ) * (lam k * ∑ i : Fin N, Real.log ((m k i : ℝ) * (n k i : ℝ))))
      atTop (nhds 0) := by
    have h1 : Tendsto (fun k ↦ (N : ℝ) * lam k * (1 + 2 * |Real.log q|)) atTop (nhds 0) := by
      simpa using (hlam_zero.const_mul (N : ℝ)).mul_const (1 + 2 * |Real.log q|)
    have h2 : Tendsto (fun k ↦ (N : ℝ) *
        (lam k * ∑ i : Fin N, Real.log ((m k i : ℝ) * (n k i : ℝ)))) atTop (nhds 0) := by
      simpa using hlam_o.const_mul (N : ℝ)
    simpa using h1.add h2
  have hsum_zero : Tendsto (fun k ↦
      2 * q * (2 * (N : ℝ) + 1) *
        Real.sqrt ((C_L * (N : ℝ) * gap_const / c_t) *
          ((S k / (N : ℝ)) ^ (-(eta - theta)))) +
      ((N : ℝ) * lam k * (1 + 2 * |Real.log q|) +
        (N : ℝ) * (lam k * ∑ i : Fin N, Real.log ((m k i : ℝ) * (n k i : ℝ)))))
      atTop (nhds 0) := by
    simpa using hratio_zero.add hent_zero
  refine squeeze_zero' ?_ ?_ hsum_zero
  · filter_upwards [htMax_pos, hseq] with k htk hsk
    exact (eralm_average_residual_bound hN (ha_nn k) (hb_nn k) (ha1 k) (hb1 k)
      (hLip k).1 (hLip k).2.1 (hfLow k) htk hsk).1
  · filter_upwards [hev_big, hfM, htMax_pos, htMax_omega, hlam_pos, hseq] with
      k hk_big hfk htk ht_om hlk hsk
    have hmain := (eralm_average_residual_bound hN (ha_nn k) (hb_nn k) (ha1 k) (hb1 k)
      (hLip k).1 (hLip k).2.1 (hfLow k) htk hsk).2
    obtain ⟨i_max, _, hi_max⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin N))
      (fun i : Fin N ↦ ((m k i + n k i : ℕ) : ℝ)) ⟨⟨0, hN⟩, Finset.mem_univ _⟩
    let M_dim : ℝ := ((m k i_max + n k i_max : ℕ) : ℝ)
    have hM_pos : 0 < M_dim := by
      have h2nat : 2 ≤ m k i_max + n k i_max :=
        Nat.add_le_add (hmn_ge1 k i_max).1 (hmn_ge1 k i_max).2
      have h2real : (2 : ℝ) ≤ ((m k i_max + n k i_max : ℕ) : ℝ) := by exact_mod_cast h2nat
      exact lt_of_lt_of_le zero_lt_two h2real
    have hS_le : S k ≤ (N : ℝ) * M_dim :=
      calc S k ≤ ∑ _i : Fin N, M_dim := Finset.sum_le_sum fun i _ ↦ hi_max i (Finset.mem_univ i)
        _ = (N : ℝ) * M_dim := by simp
    have hM_ge : S k / (N : ℝ) ≤ M_dim := (div_le_iff₀ hN_pos).2 (by linarith)
    have hS_div_pos : 0 < S k / (N : ℝ) := by
      have h1nat : 1 ≤ ∑ i : Fin N, (m k i + n k i) := by omega
      have h1real : (1 : ℝ) ≤ ((∑ i : Fin N, (m k i + n k i) : ℕ) : ℝ) := by exact_mod_cast h1nat
      have hSeq : S k = ((∑ i : Fin N, (m k i + n k i) : ℕ) : ℝ) := by simp [S]
      exact div_pos (by linarith) hN_pos
    have hL_ub : L k ≤ C_L * (N : ℝ) * M_dim ^ theta := by
      calc L k ≤ C_L * ∑ i : Fin N, ((m k i + n k i : ℕ) : ℝ) ^ theta := (hLip k).2.2
        _ ≤ C_L * ∑ _i : Fin N, M_dim ^ theta :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
              Real.rpow_le_rpow (Nat.cast_nonneg _) (hi_max i (Finset.mem_univ i)) htheta) hCL.le
        _ = C_L * (N : ℝ) * M_dim ^ theta := by simp [mul_assoc]
    have ht_lb : c_t * M_dim ^ eta ≤ (tMax k : ℝ) := by
      have hsingle : M_dim ^ eta ≤ ∑ i : Fin N, ((m k i + n k i : ℕ) : ℝ) ^ eta :=
        Finset.single_le_sum (f := fun i : Fin N ↦ ((m k i + n k i : ℕ) : ℝ) ^ eta)
          (fun _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) eta) (Finset.mem_univ i_max)
      exact (mul_le_mul_of_nonneg_left hsingle hct.le).trans ht_om
    have hgap_ub : f k (X k 0) - fLow ≤ gap_const :=
      (sub_le_sub_right hfk fLow).trans (le_max_right 0 (M - fLow))
    have hgap_nn : 0 ≤ f k (X k 0) - fLow := sub_nonneg.2 (hfLow k (X k 0) hsk.1)
    have hquot : L k * (f k (X k 0) - fLow) / (tMax k : ℝ) ≤
        (C_L * (N : ℝ) * gap_const / c_t) * ((S k / (N : ℝ)) ^ (-(eta - theta))) := by
      have hnum : L k * (f k (X k 0) - fLow) ≤ C_L * (N : ℝ) * gap_const * M_dim ^ theta :=
        calc L k * (f k (X k 0) - fLow)
            ≤ (C_L * (N : ℝ) * M_dim ^ theta) * gap_const :=
              mul_le_mul hL_ub hgap_ub hgap_nn (by positivity)
          _ = C_L * (N : ℝ) * gap_const * M_dim ^ theta := by ring
      have hM_eta_pos : 0 < c_t * M_dim ^ eta := mul_pos hct (Real.rpow_pos_of_pos hM_pos eta)
      calc L k * (f k (X k 0) - fLow) / (tMax k : ℝ)
          ≤ (C_L * (N : ℝ) * gap_const * M_dim ^ theta) / (tMax k : ℝ) :=
            div_le_div_of_nonneg_right hnum (Nat.cast_nonneg _)
        _ ≤ (C_L * (N : ℝ) * gap_const * M_dim ^ theta) / (c_t * M_dim ^ eta) :=
            div_le_div_of_nonneg_left (by positivity) hM_eta_pos ht_lb
        _ = (C_L * (N : ℝ) * gap_const / c_t) * (M_dim ^ (-(eta - theta))) := by
            have hpow_div : M_dim ^ theta / M_dim ^ eta = M_dim ^ (-(eta - theta)) := by
              rw [← Real.rpow_sub hM_pos]; congr 1; ring
            rw [← hpow_div]
            field_simp [hct.ne', (Real.rpow_pos_of_pos hM_pos eta).ne']
        _ ≤ (C_L * (N : ℝ) * gap_const / c_t) * ((S k / (N : ℝ)) ^ (-(eta - theta))) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_nonpos hS_div_pos hM_ge (by linarith)) (by positivity)
    have hterm1 : 2 * maxDiamBound (a k) (b k) * (2 * (N : ℝ) + 1) *
        Real.sqrt (L k * (f k (X k 0) - fLow) / (tMax k : ℝ)) ≤
        2 * q * (2 * (N : ℝ) + 1) *
          Real.sqrt ((C_L * (N : ℝ) * gap_const / c_t) *
            ((S k / (N : ℝ)) ^ (-(eta - theta)))) := by
      refine mul_le_mul ?_ (Real.sqrt_le_sqrt hquot) (Real.sqrt_nonneg _) (by positivity)
      nlinarith [hdBar_le k]
    have hterm2 : (N : ℝ) * lam k * maxNegEntropyOuterProd (a k) (b k) ≤
        (N : ℝ) * lam k * (1 + 2 * |Real.log q|) +
          (N : ℝ) * (lam k * ∑ i : Fin N, Real.log ((m k i : ℝ) * (n k i : ℝ))) := by
      linarith [mul_le_mul_of_nonneg_left (hhBar_le k) (show 0 ≤ (N : ℝ) * lam k by positivity)]
    linarith

end Asymptotics

/-! ### Cascadic multigrid prolongation operator -/

section Prolongation

/-- Number of fine mesh elements mapped to coarse element `k'` under refinement parent map
`parent : Fin Kfine → Fin Kcoarse`. -/
def fiberCard {Kfine Kcoarse : ℕ} (parent : Fin Kfine → Fin Kcoarse) (k' : Fin Kcoarse) : ℕ :=
  ((Finset.univ : Finset (Fin Kfine)).filter (fun k ↦ parent k = k')).card

theorem fiberCard_def {Kfine Kcoarse : ℕ} (parent : Fin Kfine → Fin Kcoarse)
    (k' : Fin Kcoarse) :
    fiberCard parent k' =
      ((Finset.univ : Finset (Fin Kfine)).filter (fun k ↦ parent k = k')).card := rfl

/-- When `parent` is surjective, every coarse element has at least one fine child
(`fiberCard ≥ 1`). -/
theorem fiberCard_pos_of_surjective {Kfine Kcoarse : ℕ} {parent : Fin Kfine → Fin Kcoarse}
    (hsurj : Function.Surjective parent) (k' : Fin Kcoarse) :
    0 < fiberCard parent k' := by
  obtain ⟨k, hk⟩ := hsurj k'
  exact Finset.card_pos.2 ⟨k, Finset.mem_filter.2 ⟨Finset.mem_univ k, hk⟩⟩

/-- **Prolongation operator** for a single block: given row/column mesh refinement maps
`parentRow : Fin mFine → Fin mCoarse` and `parentCol : Fin nFine → Fin nCoarse`, each coarse entry
`Y_{k', l'}` is divided equally across the
`fiberCard parentRow k' * fiberCard parentCol l'` fine pairs `(k, l)` refining `(k', l')`. -/
noncomputable def prolongateMatrix {mFine nFine mCoarse nCoarse : ℕ}
    (parentRow : Fin mFine → Fin mCoarse) (parentCol : Fin nFine → Fin nCoarse)
    (Y : Matrix (Fin mCoarse) (Fin nCoarse) ℝ) : Matrix (Fin mFine) (Fin nFine) ℝ :=
  Matrix.of fun k l ↦
    Y (parentRow k) (parentCol l) /
      ((fiberCard parentRow (parentRow k) * fiberCard parentCol (parentCol l) : ℕ) : ℝ)

theorem prolongateMatrix_def {mFine nFine mCoarse nCoarse : ℕ}
    (parentRow : Fin mFine → Fin mCoarse) (parentCol : Fin nFine → Fin nCoarse)
    (Y : Matrix (Fin mCoarse) (Fin nCoarse) ℝ) :
    prolongateMatrix parentRow parentCol Y =
      Matrix.of (fun k l ↦
        Y (parentRow k) (parentCol l) /
          ((fiberCard parentRow (parentRow k) * fiberCard parentCol (parentCol l) : ℕ) : ℝ)) := rfl

@[simp, grind =]
theorem prolongateMatrix_apply {mFine nFine mCoarse nCoarse : ℕ}
    (parentRow : Fin mFine → Fin mCoarse) (parentCol : Fin nFine → Fin nCoarse)
    (Y : Matrix (Fin mCoarse) (Fin nCoarse) ℝ) (k : Fin mFine) (l : Fin nFine) :
    prolongateMatrix parentRow parentCol Y k l =
      Y (parentRow k) (parentCol l) /
        ((fiberCard parentRow (parentRow k) * fiberCard parentCol (parentCol l) : ℕ) : ℝ) := rfl

/-- Multi-block prolongation operator lifting a coarse block iterate `Y` to a fine mesh. -/
noncomputable def prolongateBlock {N : ℕ} {mFine nFine mCoarse nCoarse : Fin N → ℕ}
    (parentRow : ∀ i, Fin (mFine i) → Fin (mCoarse i))
    (parentCol : ∀ i, Fin (nFine i) → Fin (nCoarse i))
    (Y : BlockMatrix mCoarse nCoarse) : BlockMatrix mFine nFine :=
  fun i ↦ prolongateMatrix (parentRow i) (parentCol i) (Y i)

theorem prolongateBlock_def {N : ℕ} {mFine nFine mCoarse nCoarse : Fin N → ℕ}
    (parentRow : ∀ i, Fin (mFine i) → Fin (mCoarse i))
    (parentCol : ∀ i, Fin (nFine i) → Fin (nCoarse i))
    (Y : BlockMatrix mCoarse nCoarse) :
    prolongateBlock parentRow parentCol Y =
      fun i ↦ prolongateMatrix (parentRow i) (parentCol i) (Y i) := rfl

@[simp, grind =]
theorem prolongateBlock_apply {N : ℕ} {mFine nFine mCoarse nCoarse : Fin N → ℕ}
    (parentRow : ∀ i, Fin (mFine i) → Fin (mCoarse i))
    (parentCol : ∀ i, Fin (nFine i) → Fin (nCoarse i))
    (Y : BlockMatrix mCoarse nCoarse) (i : Fin N) :
    prolongateBlock parentRow parentCol Y i =
      prolongateMatrix (parentRow i) (parentCol i) (Y i) := rfl

/-- **Exact feasibility preservation under cascadic multigrid prolongation**: when each coarse
element is partitioned into fine elements of equal marginal share
(`aFine k = aCoarse (parentRow k) / fiberCard parentRow (parentRow k)` and
`bFine l = bCoarse (parentCol l) / fiberCard parentCol (parentCol l)`, with surjective refinement
maps), `prolongateMatrix` maps `transportPolytope aCoarse bCoarse` into
`transportPolytope aFine bFine`. -/
theorem prolongateMatrix_mem_transportPolytope {mFine nFine mCoarse nCoarse : ℕ}
    {parentRow : Fin mFine → Fin mCoarse} {parentCol : Fin nFine → Fin nCoarse}
    (hsurjR : Function.Surjective parentRow) (hsurjC : Function.Surjective parentCol)
    {aCoarse : Fin mCoarse → ℝ} {bCoarse : Fin nCoarse → ℝ}
    {aFine : Fin mFine → ℝ} {bFine : Fin nFine → ℝ}
    (haFine : ∀ k, aFine k = aCoarse (parentRow k) / (fiberCard parentRow (parentRow k) : ℝ))
    (hbFine : ∀ l, bFine l = bCoarse (parentCol l) / (fiberCard parentCol (parentCol l) : ℝ))
    {Y : Matrix (Fin mCoarse) (Fin nCoarse) ℝ}
    (hY : Y ∈ transportPolytope aCoarse bCoarse) :
    prolongateMatrix parentRow parentCol Y ∈ transportPolytope aFine bFine := by
  obtain ⟨hY_nn, hY_marg⟩ := mem_transportPolytope_iff.1 hY
  obtain ⟨hY_row, hY_col⟩ := (Matrix.hasMarginals_def Y aCoarse bCoarse).1 hY_marg
  refine mem_transportPolytope_iff.2 ⟨fun k l ↦ ?_, (Matrix.hasMarginals_def _ _ _).2 ⟨?_, ?_⟩⟩
  · rw [prolongateMatrix_apply]; exact div_nonneg (hY_nn _ _) (Nat.cast_nonneg _)
  · intro k
    have hfibC : ∀ l' : Fin nCoarse, (fiberCard parentCol l' : ℝ) ≠ 0 := fun l' ↦
      Nat.cast_ne_zero.2 (fiberCard_pos_of_surjective hsurjC l').ne'
    have hpart : (Finset.univ : Finset (Fin nFine)) =
        (Finset.univ : Finset (Fin nCoarse)).biUnion
          (fun l' ↦ (Finset.univ : Finset (Fin nFine)).filter (fun l ↦ parentCol l = l')) := by
      ext l; simp
    calc ∑ l : Fin nFine, prolongateMatrix parentRow parentCol Y k l
        = ∑ l' : Fin nCoarse,
            ∑ l ∈ (Finset.univ : Finset (Fin nFine)).filter (fun l ↦ parentCol l = l'),
              prolongateMatrix parentRow parentCol Y k l := by
          conv_lhs => rw [hpart]
          exact Finset.sum_biUnion fun _ _ _ _ hne ↦
            Finset.disjoint_filter.2 fun _ _ h1 h2 ↦ hne (h1.symm.trans h2)
      _ = ∑ l' : Fin nCoarse,
            Y (parentRow k) l' / (fiberCard parentRow (parentRow k) : ℝ) := by
          refine Finset.sum_congr rfl fun l' _ ↦ ?_
          have hcongr :
              ∑ l ∈ (Finset.univ : Finset (Fin nFine)).filter (fun l ↦ parentCol l = l'),
                prolongateMatrix parentRow parentCol Y k l =
              ∑ _l ∈ (Finset.univ : Finset (Fin nFine)).filter (fun l ↦ parentCol l = l'),
                Y (parentRow k) l' /
                  ((fiberCard parentRow (parentRow k) : ℝ) * (fiberCard parentCol l' : ℝ)) :=
            Finset.sum_congr rfl fun l hl ↦ by
              rw [prolongateMatrix_apply, (Finset.mem_filter.1 hl).2, Nat.cast_mul]
          rw [hcongr, Finset.sum_const, ← fiberCard_def, nsmul_eq_mul]
          have hc_ne := hfibC l'; field_simp [hc_ne]
      _ = (∑ l' : Fin nCoarse, Y (parentRow k) l') /
            (fiberCard parentRow (parentRow k) : ℝ) := (Finset.sum_div _ _ _).symm
      _ = aFine k := by rw [hY_row (parentRow k), haFine k]
  · intro l
    have hfibR : ∀ k' : Fin mCoarse, (fiberCard parentRow k' : ℝ) ≠ 0 := fun k' ↦
      Nat.cast_ne_zero.2 (fiberCard_pos_of_surjective hsurjR k').ne'
    have hpart : (Finset.univ : Finset (Fin mFine)) =
        (Finset.univ : Finset (Fin mCoarse)).biUnion
          (fun k' ↦ (Finset.univ : Finset (Fin mFine)).filter (fun k ↦ parentRow k = k')) := by
      ext k; simp
    calc ∑ k : Fin mFine, prolongateMatrix parentRow parentCol Y k l
        = ∑ k' : Fin mCoarse,
            ∑ k ∈ (Finset.univ : Finset (Fin mFine)).filter (fun k ↦ parentRow k = k'),
              prolongateMatrix parentRow parentCol Y k l := by
          conv_lhs => rw [hpart]
          exact Finset.sum_biUnion fun _ _ _ _ hne ↦
            Finset.disjoint_filter.2 fun _ _ h1 h2 ↦ hne (h1.symm.trans h2)
      _ = ∑ k' : Fin mCoarse,
            Y k' (parentCol l) / (fiberCard parentCol (parentCol l) : ℝ) := by
          refine Finset.sum_congr rfl fun k' _ ↦ ?_
          have hcongr :
              ∑ k ∈ (Finset.univ : Finset (Fin mFine)).filter (fun k ↦ parentRow k = k'),
                prolongateMatrix parentRow parentCol Y k l =
              ∑ _k ∈ (Finset.univ : Finset (Fin mFine)).filter (fun k ↦ parentRow k = k'),
                Y k' (parentCol l) /
                  ((fiberCard parentRow k' : ℝ) * (fiberCard parentCol (parentCol l) : ℝ)) :=
            Finset.sum_congr rfl fun k hk ↦ by
              rw [prolongateMatrix_apply, (Finset.mem_filter.1 hk).2, Nat.cast_mul]
          rw [hcongr, Finset.sum_const, ← fiberCard_def, nsmul_eq_mul]
          have hr_ne := hfibR k'; field_simp [hr_ne]
      _ = (∑ k' : Fin mCoarse, Y k' (parentCol l)) /
            (fiberCard parentCol (parentCol l) : ℝ) := (Finset.sum_div _ _ _).symm
      _ = bFine l := by rw [hY_col (parentCol l), hbFine l]

/-- Multi-block feasibility preservation for `prolongateBlock` on `multiTransportPolytope`. -/
theorem prolongateBlock_mem_multiTransportPolytope
    {N : ℕ} {mFine nFine mCoarse nCoarse : Fin N → ℕ}
    {parentRow : ∀ i, Fin (mFine i) → Fin (mCoarse i)}
    {parentCol : ∀ i, Fin (nFine i) → Fin (nCoarse i)}
    (hsurjR : ∀ i, Function.Surjective (parentRow i))
    (hsurjC : ∀ i, Function.Surjective (parentCol i))
    {aCoarse : ∀ i, Fin (mCoarse i) → ℝ} {bCoarse : ∀ i, Fin (nCoarse i) → ℝ}
    {aFine : ∀ i, Fin (mFine i) → ℝ} {bFine : ∀ i, Fin (nFine i) → ℝ}
    (haFine : ∀ i k,
      aFine i k = aCoarse i (parentRow i k) / (fiberCard (parentRow i) (parentRow i k) : ℝ))
    (hbFine : ∀ i l,
      bFine i l = bCoarse i (parentCol i l) / (fiberCard (parentCol i) (parentCol i l) : ℝ))
    {Y : BlockMatrix mCoarse nCoarse}
    (hY : Y ∈ multiTransportPolytope aCoarse bCoarse) :
    prolongateBlock parentRow parentCol Y ∈ multiTransportPolytope aFine bFine :=
  fun i ↦ prolongateMatrix_mem_transportPolytope (hsurjR i) (hsurjC i) (haFine i) (hbFine i) (hY i)

end Prolongation

/-! ### Concrete repulsive Coulomb MMOT non-vacuity witness -/

section NonvacuityWitness

/-- Nonnegativity of `mmotObj C ρ β Y` on any nonnegative multi-block matrix `Y` whenever
`0 ≤ C j k`, `0 ≤ ρ k`, and `0 ≤ β`. -/
theorem mmotObj_nonneg_of_nonneg {N K : ℕ} {C : Matrix (Fin K) (Fin K) ℝ}
    {ρ : Fin K → ℝ} {β : ℝ}
    (hC : ∀ j k, 0 ≤ C j k) (hρ : ∀ k, 0 ≤ ρ k) (hβ : 0 ≤ β)
    {Y : BlockMatrix (fun _ : Fin N ↦ K) (fun _ : Fin N ↦ K)}
    (hY : ∀ i j k, 0 ≤ Y i j k) :
    0 ≤ mmotObj C ρ β Y := by
  rw [mmotObj_def]
  have hΛ1 : ∀ j k, 0 ≤ (Matrix.diagonal (fun l ↦ (ρ l)⁻¹) : Matrix (Fin K) (Fin K) ℝ) j k := by
    intro j k; by_cases h : j = k
    · subst h; simp [inv_nonneg.2 (hρ j)]
    · simp [Matrix.diagonal_apply_ne _ h]
  have hΛ2 : ∀ j k,
      0 ≤ (Matrix.diagonal (fun l ↦ ((ρ l)⁻¹) ^ 2) : Matrix (Fin K) (Fin K) ℝ) j k := by
    intro j k; by_cases h : j = k
    · subst h; simp [sq_nonneg]
    · simp [Matrix.diagonal_apply_ne _ h]
  refine add_nonneg (Finset.sum_nonneg fun i _ ↦ ?_)
    (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_)
  · rw [matInner_def]
    refine Finset.sum_nonneg fun r _ ↦ Finset.sum_nonneg fun c _ ↦ mul_nonneg (hY i r c) ?_
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    exact add_nonneg (hC r c) (mul_nonneg hβ (hΛ1 r c))
  · rw [matInner_def]
    refine Finset.sum_nonneg fun r _ ↦ Finset.sum_nonneg fun c _ ↦ mul_nonneg (hY i r c) ?_
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply]
    exact add_nonneg (Finset.sum_nonneg fun s _ ↦
      mul_nonneg (Finset.sum_nonneg fun t _ ↦ mul_nonneg (hΛ1 r t) (hY j t s)) (hC s c))
      (mul_nonneg hβ (Finset.sum_nonneg fun s _ ↦ mul_nonneg (hΛ2 r s) (hY j s c)))

/-- **Intended-domain non-vacuity witness for ERALM convergence**: on a genuine 3-electron
(`N = 2` variable blocks), 3-element (`K = 3`) 1D equimass Coulomb MMOT instance
(`ρ = (1/3, 1/3, 1/3)` on barycenters `{-1, 0, 1}` with repulsive Coulomb cost
`C_{kl} = |d_k - d_l|⁻¹` for `k ≠ l` and `0` on the diagonal, `β = 1`, `fLow = 0`), all hypotheses
of `exists_eralm_average_residual_bound` hold jointly with `0 < L`, `0 < f X₀`,
`0 < eralmOptimalStepSize ≤ 1`, and an exact ERALM sequence satisfying the average stationarity
bound. -/
theorem mmot_eralm_nonvacuity_witness :
    let m : Fin 2 → ℕ := fun _ ↦ 3
    let n : Fin 2 → ℕ := fun _ ↦ 3
    let ρ : Fin 3 → ℝ := fun _ ↦ 1 / 3
    let a : ∀ i, Fin (m i) → ℝ := fun _ ↦ ρ
    let b : ∀ i, Fin (n i) → ℝ := fun _ ↦ ρ
    let bary : Fin 3 → ℝ := ![-1, 0, 1]
    let C : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of fun k l ↦ if k = l then 0 else |bary k - bary l|⁻¹
    let β : ℝ := 1
    let L : ℝ := Real.sqrt (2 : ℕ) *
      (‖fun k ↦ (ρ k)⁻¹‖ * matNorm C + |β| * ‖fun k ↦ ((ρ k)⁻¹) ^ 2‖)
    let X₀ : BlockMatrix m n := fun i ↦ outerProd (a i) (b i)
    let fLow : ℝ := 0
    ∃ tMax : ℕ, 0 < tMax ∧
      0 < L ∧
      HasBlockLipschitzGrad a b L (mmotObj C ρ β) (mmotGrad C ρ β) ∧
      (∀ Y ∈ multiTransportPolytope a b, fLow ≤ mmotObj C ρ β Y) ∧
      X₀ ∈ multiTransportPolytope a b ∧
      fLow < mmotObj C ρ β X₀ ∧
      0 < eralmOptimalStepSize a b L (mmotObj C ρ β X₀) fLow tMax ∧
      eralmOptimalStepSize a b L (mmotObj C ρ β X₀) fLow tMax ≤ 1 ∧
      ∃ X Xtilde : ℕ → BlockMatrix m n,
        X 0 = X₀ ∧
        IsEralmSeq a b (mmotGrad C ρ β) (fun _ _ ↦ (1 : ℝ))
          (fun _ _ ↦ eralmOptimalStepSize a b L (mmotObj C ρ β X₀) fLow tMax) X Xtilde ∧
        (1 / (tMax : ℝ)) *
          ∑ t ∈ Finset.range tMax, totalResidual a b (mmotGrad C ρ β) (X t) ≤
            2 * maxDiamBound a b * (2 * (2 : ℝ) + 1) *
              Real.sqrt (L * (mmotObj C ρ β X₀ - fLow) / (tMax : ℝ)) +
            (2 : ℝ) * 1 * maxNegEntropyOuterProd a b := by
  intro m n ρ a b bary C β L X₀ fLow
  have ha_nn : ∀ i j, 0 ≤ a i j := fun _ _ ↦ by norm_num [a, ρ]
  have hb_nn : ∀ i k, 0 ≤ b i k := fun _ _ ↦ by norm_num [b, ρ]
  have ha1 : ∀ i, ∑ j, a i j = 1 := fun _ ↦ by simp [a, ρ]; norm_num
  have hb1 : ∀ i, ∑ k, b i k = 1 := fun _ ↦ by simp [b, ρ]; norm_num
  have hX₀ : X₀ ∈ multiTransportPolytope a b := fun i ↦
    outerProd_mem_transportPolytope (ha_nn i) (hb_nn i) (ha1 i) (hb1 i)
  have hX₀_nn : ∀ i j k, 0 ≤ X₀ i j k := fun i j k ↦ (mem_transportPolytope_iff.1 (hX₀ i)).1 j k
  have hC_nn : ∀ j k, 0 ≤ C j k := fun j k ↦ by
    dsimp only [C]; rw [Matrix.of_apply]
    split_ifs
    · exact le_rfl
    · exact inv_nonneg.2 (abs_nonneg _)
  have hfLow : ∀ Y ∈ multiTransportPolytope a b, fLow ≤ mmotObj C ρ β Y := fun Y hY ↦
    mmotObj_nonneg_of_nonneg hC_nn (fun _ ↦ by norm_num [ρ]) (by norm_num [β])
      (fun i j k ↦ (mem_transportPolytope_iff.1 (hY i)).1 j k)
  have hLip : HasBlockLipschitzGrad a b L (mmotObj C ρ β) (mmotGrad C ρ β) :=
    hasBlockLipschitzGrad_mmotObj a b C ρ β
  have hL_pos : 0 < L := by
    dsimp only [L]
    have h0 := norm_le_pi_norm (fun k : Fin 3 ↦ ((ρ k)⁻¹) ^ 2) 0
    have hval : ‖((ρ 0)⁻¹) ^ 2‖ = 9 := by norm_num [ρ]
    have hterm1 : 0 ≤ ‖fun k : Fin 3 ↦ (ρ k)⁻¹‖ * matNorm C :=
      mul_nonneg (norm_nonneg _) (matNorm_nonneg _)
    have hβ1 : |β| = 1 := by norm_num [β]
    exact mul_pos (Real.sqrt_pos.2 (by norm_num)) (by rw [hβ1, one_mul]; linarith)
  have hfX₀_pos : fLow < mmotObj C ρ β X₀ := by
    dsimp only [fLow]; rw [mmotObj_def]
    let M₁ : Matrix (Fin 3) (Fin 3) ℝ := C + β • Matrix.diagonal (fun k ↦ (ρ k)⁻¹)
    have hM₁_nn : ∀ r c : Fin 3, 0 ≤ M₁ r c := fun r c ↦ by
      simp only [M₁, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      refine add_nonneg (hC_nn r c) (mul_nonneg (by norm_num [β]) ?_)
      by_cases hrc : r = c
      · subst hrc; norm_num [ρ]
      · simp [Matrix.diagonal_apply_ne _ hrc]
    have hterm_pos : 0 < ∑ i : Fin 2, matInner (X₀ i) M₁ := by
      refine Finset.sum_pos (fun i _ ↦ ?_) ⟨0, Finset.mem_univ 0⟩
      rw [matInner_def]
      have h00 : 0 < X₀ i 0 0 * M₁ 0 0 := by
        have hx : X₀ i 0 0 = 1 / 9 := by
          change outerProd (a i) (b i) 0 0 = 1 / 9; rw [outerProd_apply]; norm_num [a, b, ρ]
        have hc : M₁ 0 0 = 3 := by simp [M₁, C, β, ρ]
        rw [hx, hc]; norm_num
      have hrow0 : X₀ i 0 0 * M₁ 0 0 ≤ ∑ k : Fin 3, X₀ i 0 k * M₁ 0 k :=
        Finset.single_le_sum (f := fun k : Fin 3 ↦ X₀ i 0 k * M₁ 0 k)
          (fun k _ ↦ mul_nonneg (hX₀_nn i 0 k) (hM₁_nn 0 k)) (Finset.mem_univ 0)
      have hmat : ∑ k : Fin 3, X₀ i 0 k * M₁ 0 k ≤
          ∑ r : Fin 3, ∑ k : Fin 3, X₀ i r k * M₁ r k :=
        Finset.single_le_sum (f := fun r : Fin 3 ↦ ∑ k : Fin 3, X₀ i r k * M₁ r k)
          (fun r _ ↦ Finset.sum_nonneg fun k _ ↦ mul_nonneg (hX₀_nn i r k) (hM₁_nn r k))
          (Finset.mem_univ 0)
      exact lt_of_lt_of_le h00 (hrow0.trans hmat)
    have hpair_nn : 0 ≤ ∑ i : Fin 2,
        ∑ j ∈ (Finset.univ : Finset (Fin 2)).filter (fun j : Fin 2 ↦ i < j),
          matInner (X₀ i) (Matrix.diagonal (fun k ↦ (ρ k)⁻¹) * X₀ j * C +
            β • (Matrix.diagonal (fun k ↦ ((ρ k)⁻¹) ^ 2) * X₀ j)) := by
      refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_
      rw [matInner_def]
      refine Finset.sum_nonneg fun r _ ↦ Finset.sum_nonneg fun c _ ↦ mul_nonneg (hX₀_nn i r c) ?_
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply]
      refine add_nonneg ?_ (mul_nonneg (by norm_num [β]) ?_)
      · refine Finset.sum_nonneg fun s _ ↦ mul_nonneg (Finset.sum_nonneg fun t _ ↦ ?_) (hC_nn s c)
        refine mul_nonneg ?_ (hX₀_nn j t s)
        by_cases hrt : r = t
        · subst hrt; norm_num [ρ]
        · simp [Matrix.diagonal_apply_ne _ hrt]
      · refine Finset.sum_nonneg fun s _ ↦ mul_nonneg ?_ (hX₀_nn j s c)
        by_cases hrs : r = s
        · subst hrs; norm_num [ρ]
        · simp [Matrix.diagonal_apply_ne _ hrs]
    exact add_pos_of_pos_of_nonneg hterm_pos hpair_nn
  obtain ⟨t₀, ht₀⟩ := exists_nat_ge
    ((mmotObj C ρ β X₀ - fLow) /
      (2 * (maxDiamBound a b) ^ 2 * L * (2 : ℝ) * (2 * Real.sqrt (2 : ℕ) + 1)))
  let tMax : ℕ := t₀ + 1
  have htMax_pos : 0 < tMax := Nat.succ_pos t₀
  have htMax_ge : (mmotObj C ρ β X₀ - fLow) /
      (2 * (maxDiamBound a b) ^ 2 * L * (2 : ℝ) * (2 * Real.sqrt (2 : ℕ) + 1)) ≤ (tMax : ℝ) :=
    ht₀.trans (by exact_mod_cast Nat.le_succ t₀)
  have halpha := eralmOptimalStepSize_mem_Ioc (by norm_num) ha_nn hb_nn ha1 hb1
    hL_pos hfX₀_pos htMax_pos htMax_ge
  obtain ⟨X, Xtilde, hX0, hseq, _, hub⟩ :=
    exists_eralm_average_residual_bound (N := 2) (by norm_num) ha_nn hb_nn ha1 hb1
      hL_pos hLip hfLow hX₀ hfX₀_pos zero_lt_one htMax_pos htMax_ge
  exact ⟨tMax, htMax_pos, hL_pos, hLip, hfLow, hX₀, hfX₀_pos, halpha.1, halpha.2,
    X, Xtilde, hX0, hseq, hub⟩

end NonvacuityWitness

end Papers.arxiv_2306_16763
