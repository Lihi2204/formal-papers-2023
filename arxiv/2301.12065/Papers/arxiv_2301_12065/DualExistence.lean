module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiangfeng Wang, Hongteng Xu, Moyi Yang,
   "Decentralized Entropic Optimal Transport for Distributed Distribution Comparison",
   arXiv:2301.12065, https://arxiv.org/abs/2301.12065. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_12065.KernelApprox
public import Papers.arxiv_2301_12065.MRBCD
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Data.Matrix.Scaling.Basic

/-!
# Existence, Box Bounds, and Kernel Sensitivity of Sample Dual Optima

This file establishes existence and explicit compact-box bounds for optimal dual potentials of
`F_ε(·; K, E)` via `TauCeti.Data.Matrix.Scaling.Basic`, the kernel-perturbation Lipschitz bound
`|φ(K̂) - φ(K)| ≤ (ε / k_min) ‖K̂ - K‖_F` (`main.tex:1263-1267`), and a non-vacuity witness for
Lemma 1 (`le:algorithm-error`).

## Main definitions

* `Papers.arxiv_2301_12065.dualBox`, `Papers.arxiv_2301_12065.dualBoxProj`: compact convex
  box `[-B, B]^{N + M}` and coordinatewise clamping projection.

## Main results

* `Papers.arxiv_2301_12065.isPythagoreanProjection_dualBoxProj`,
  `Papers.arxiv_2301_12065.norm_mrbcdStochGrad_le_on_dualBox`: Pythagorean projection and
  explicit uniform stochastic gradient bound on `dualBox B`.
* `Papers.arxiv_2301_12065.exists_optSampleDualObj_attained`: every strictly positive kernel
  `K > 0` and valid communication protocol `E` (including sparse `E`) admits optimal dual
  potentials `z*` and an optimal Sinkhorn scaling coupling `P*` with total mass `1`.
* `Papers.arxiv_2301_12065.exists_optSampleDualObj_in_dualBox`: explicit closed-form box
  radius `B₀` containing an optimal potential `z*` when `E ≥ m_E > 0` and `0 < k_min ≤ K ≤ k_max`.
* `Papers.arxiv_2301_12065.optSampleDualObj_lipschitz_in_kernel`: kernel sensitivity bound
  `|φ(K̂) - φ(K)| ≤ (ε / k_min) ‖K̂ - K‖_F` (`main.tex:1266`).
* `Papers.arxiv_2301_12065.optSampleDualObj_one_eq_neg_log`: 1D exact formula
  `φ(k) = -ε log k - ε`, illustrating why `k_min > 0` is necessary for Lipschitzness.
* `Papers.arxiv_2301_12065.le_algorithm_error_nonvacuity`: concrete non-degenerate witness for
  Lemma 1 (`le:algorithm-error`).
-/

namespace Papers.arxiv_2301_12065

open Cslib.MachineLearning.OnlineLearning.OCO Real
open scoped BigOperators RealInnerProductSpace

noncomputable section

public section

/-! ### Compact box domain and uniform stochastic gradient bound -/

/-- Compact convex `ℓ_∞`-box `[-B, B]^{N + M}` in `DualSpace N M`. -/
def dualBox {I J : ℕ} {N : Fin I → ℕ} {M : Fin J → ℕ} (B : ℝ) : Set (DualSpace N M) :=
  {z | ∀ k, |z k| ≤ B}

/-- Coordinatewise clamping projection onto `dualBox B`. -/
def dualBoxProj {I J : ℕ} {N : Fin I → ℕ} {M : Fin J → ℕ} (B : ℝ)
    (z : DualSpace N M) : DualSpace N M :=
  WithLp.toLp 2 fun k ↦ max (-B) (min B (z k))

/-- `dualBox B` is convex. -/
theorem convex_dualBox {I J : ℕ} {N : Fin I → ℕ} {M : Fin J → ℕ} (B : ℝ) :
    Convex ℝ (dualBox (N := N) (M := M) B) := by
  intro x hx y hy a b ha hb hab k
  have h1 := hx k
  have h2 := hy k
  have hval : (a • x + b • y) k = a * x k + b * y k := by simp
  have habB : a * B + b * B = B := by rw [← add_mul, hab, one_mul]
  rw [hval]
  calc |a * x k + b * y k|
      ≤ |a * x k| + |b * y k| := abs_add_le _ _
    _ = a * |x k| + b * |y k| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * B + b * B := add_le_add (mul_le_mul_of_nonneg_left h1 ha)
        (mul_le_mul_of_nonneg_left h2 hb)
    _ = B := habB

/-- `0 ∈ dualBox B` whenever `0 ≤ B`. -/
theorem zero_mem_dualBox {I J : ℕ} {N : Fin I → ℕ} {M : Fin J → ℕ} {B : ℝ} (hB : 0 ≤ B) :
    (0 : DualSpace N M) ∈ dualBox B := by
  intro k
  simpa using hB

/-- `dualBoxProj B` is a Pythagorean projection onto `dualBox B` whenever `0 ≤ B`. -/
theorem isPythagoreanProjection_dualBoxProj {I J : ℕ} {N : Fin I → ℕ} {M : Fin J → ℕ}
    {B : ℝ} (hB : 0 ≤ B) :
    IsPythagoreanProjection (dualBox (N := N) (M := M) B) (dualBoxProj B) := by
  refine ⟨fun y k ↦ ?_, fun y z hz ↦ ?_⟩
  · simp only [dualBoxProj, PiLp.toLp_apply, abs_le]
    exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  · have hcoord : ∀ k, (dualBoxProj B y k - z k) ^ 2 ≤ (y k - z k) ^ 2 := by
      intro k
      have hzk : -B ≤ z k ∧ z k ≤ B := abs_le.mp (hz k)
      have hproj : dualBoxProj B y k = max (-B) (min B (y k)) := rfl
      rw [hproj]
      rcases le_total (y k) (-B) with hy1 | hy1
      · have hmin : min B (y k) = y k := min_eq_right (by linarith)
        rw [hmin, max_eq_left hy1]
        nlinarith [hzk.1]
      · rcases le_total (y k) B with hy2 | hy2
        · have hmin : min B (y k) = y k := min_eq_right hy2
          rw [hmin, max_eq_right hy1]
        · have hmin : min B (y k) = B := min_eq_left hy2
          rw [hmin, max_eq_right (by linarith)]
          nlinarith [hzk.2]
    have hsq : ‖dualBoxProj B y - z‖ ^ 2 ≤ ‖y - z‖ ^ 2 := by
      rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq,
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      simpa only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs] using hcoord k
    calc ‖dualBoxProj B y - z‖
        = Real.sqrt (‖dualBoxProj B y - z‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt (‖y - z‖ ^ 2) := Real.sqrt_le_sqrt hsq
      _ = ‖y - z‖ := Real.sqrt_sq (norm_nonneg _)

/-- Euclidean norm bound for elements of `dualBox B`: `‖z‖ ≤ B √(N_tot + M_tot)`. -/
theorem norm_le_of_mem_dualBox {I J : ℕ} {N : Fin I → ℕ} {M : Fin J → ℕ} {B : ℝ} (hB : 0 ≤ B)
    {z : DualSpace N M} (hz : z ∈ dualBox B) :
    ‖z‖ ≤ B * Real.sqrt (Fintype.card (SrcIdx N ⊕ TgtIdx M) : ℝ) := by
  have hsq : ‖z‖ ^ 2 ≤ (B * Real.sqrt (Fintype.card (SrcIdx N ⊕ TgtIdx M) : ℝ)) ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    calc ∑ k : SrcIdx N ⊕ TgtIdx M, ‖z k‖ ^ 2
        ≤ ∑ _k : SrcIdx N ⊕ TgtIdx M, B ^ 2 := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          rw [Real.norm_eq_abs]
          exact sq_le_sq' (by linarith [abs_nonneg (z k)]) (hz k)
      _ = B ^ 2 * (Fintype.card (SrcIdx N ⊕ TgtIdx M) : ℝ) := by
          simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
  calc ‖z‖ = Real.sqrt (‖z‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt ((B * Real.sqrt (Fintype.card (SrcIdx N ⊕ TgtIdx M) : ℝ)) ^ 2) :=
        Real.sqrt_le_sqrt hsq
    _ = B * Real.sqrt (Fintype.card (SrcIdx N ⊕ TgtIdx M) : ℝ) :=
        Real.sqrt_sq (by positivity)

/-- Diameter bound for `dualBox B`: `‖x - y‖ ≤ 2 B √(N_tot + M_tot)`. -/
theorem dualBox_diam_le {I J : ℕ} {N : Fin I → ℕ} {M : Fin J → ℕ} {B : ℝ} (hB : 0 ≤ B)
    {x y : DualSpace N M} (hx : x ∈ dualBox B) (hy : y ∈ dualBox B) :
    ‖x - y‖ ≤ 2 * B * Real.sqrt (Fintype.card (SrcIdx N ⊕ TgtIdx M) : ℝ) := by
  have h1 := norm_le_of_mem_dualBox hB hx
  have h2 := norm_le_of_mem_dualBox hB hy
  calc ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
    _ ≤ B * Real.sqrt (Fintype.card (SrcIdx N ⊕ TgtIdx M) : ℝ) +
          B * Real.sqrt (Fintype.card (SrcIdx N ⊕ TgtIdx M) : ℝ) := add_le_add h1 h2
    _ = 2 * B * Real.sqrt (Fintype.card (SrcIdx N ⊕ TgtIdx M) : ℝ) := by ring

/-- Uniform stochastic gradient norm bound on `dualBox B`:
for `z ∈ dualBox B` and `0 ≤ K a b ≤ k_max`, every MRBCD step satisfies
`‖mrbcdStochGrad N M ε K z ξ‖ ≤ L * (√2 * (1 + exp (2 B / ε) * k_max))`. -/
theorem norm_mrbcdStochGrad_le_on_dualBox {I J L : ℕ} {N : Fin I → ℕ} {M : Fin J → ℕ}
    (hN : ∀ i, 0 < N i) (hM : ∀ j, 0 < M j)
    {ε B k_max : ℝ} (hε : 0 < ε) {K : Matrix (SrcIdx N) (TgtIdx M) ℝ}
    (hK0 : ∀ a b, 0 ≤ K a b) (hKmax : ∀ a b, K a b ≤ k_max)
    {z : DualSpace N M} (hz : z ∈ dualBox B) (ξ : MRBCDStep I J L) :
    ‖mrbcdStochGrad N M ε K z ξ‖ ≤
      (L : ℝ) * (Real.sqrt 2 * (1 + Real.exp (2 * B / ε) * k_max)) := by
  let C : ℝ := 1 + Real.exp (2 * B / ε) * k_max
  have hkmax_nn : 0 ≤ k_max :=
    (hK0 ⟨ξ.1, ⟨0, hN ξ.1⟩⟩ ⟨ξ.2.1, ⟨0, hM ξ.2.1⟩⟩).trans
      (hKmax ⟨ξ.1, ⟨0, hN ξ.1⟩⟩ ⟨ξ.2.1, ⟨0, hM ξ.2.1⟩⟩)
  have hC : 0 ≤ C := by positivity
  have hcell : ∀ a b, |1 - Real.exp ((dualU z a + dualV z b) / ε) * K a b| ≤ C := by
    intro a b
    have hu : dualU z a ≤ B := by
      rw [dualU_apply]
      exact (abs_le.mp (hz (Sum.inl a))).2
    have hv : dualV z b ≤ B := by
      rw [dualV_apply]
      exact (abs_le.mp (hz (Sum.inr b))).2
    have hexp : Real.exp ((dualU z a + dualV z b) / ε) ≤ Real.exp (2 * B / ε) :=
      Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by linarith) hε.le)
    have hprod_nn : 0 ≤ Real.exp ((dualU z a + dualV z b) / ε) * K a b :=
      mul_nonneg (Real.exp_pos _).le (hK0 a b)
    have hprod_le : Real.exp ((dualU z a + dualV z b) / ε) * K a b ≤
        Real.exp (2 * B / ε) * k_max :=
      mul_le_mul hexp (hKmax a b) (hK0 a b) (Real.exp_pos _).le
    rw [abs_le]
    constructor <;> linarith
  have hU_sq : ∑ a : SrcIdx N, (dualU (mrbcdStochGrad N M ε K z ξ) a) ^ 2 ≤
      ((L : ℝ) * C) ^ 2 := by
    rw [Fintype.sum_sigma]
    have hrow : ∀ i : Fin I,
        ∑ n : Fin (N i), (dualU (mrbcdStochGrad N M ε K z ξ) ⟨i, n⟩) ^ 2 ≤
          if i = ξ.1 then ((L : ℝ) * C) ^ 2 else 0 := by
      intro i
      split_ifs with hi
      · have hcoord : ∀ n : Fin (N i),
            |dualU (mrbcdStochGrad N M ε K z ξ) ⟨i, n⟩| ≤ (L : ℝ) * C / (N i : ℝ) := by
          intro n
          rw [dualU_mrbcdStochGrad, ite_eq_left_iff.mpr fun h ↦ absurd hi h]
          have hNi : (0 : ℝ) < N i := Nat.cast_pos.mpr (hN i)
          calc |∑ ℓ : Fin L, (1 / ((N i : ℝ) * (M (ξ.2.2.1 ℓ) : ℝ))) *
                  localGradU ε K (dualU z) (dualV z) i (ξ.2.2.1 ℓ) n|
              ≤ ∑ ℓ : Fin L, |(1 / ((N i : ℝ) * (M (ξ.2.2.1 ℓ) : ℝ))) *
                  localGradU ε K (dualU z) (dualV z) i (ξ.2.2.1 ℓ) n| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _ℓ : Fin L, C / (N i : ℝ) := by
                refine Finset.sum_le_sum fun ℓ _ ↦ ?_
                have hMj : (0 : ℝ) < M (ξ.2.2.1 ℓ) := Nat.cast_pos.mpr (hM _)
                rw [abs_mul,
                  abs_of_pos (by positivity : 0 < 1 / ((N i : ℝ) * (M (ξ.2.2.1 ℓ) : ℝ))),
                  localGradU_eq_sum]
                have hloc : |∑ m : Fin (M (ξ.2.2.1 ℓ)),
                    (1 - Real.exp ((dualU z ⟨i, n⟩ + dualV z ⟨ξ.2.2.1 ℓ, m⟩) / ε) *
                      K ⟨i, n⟩ ⟨ξ.2.2.1 ℓ, m⟩)| ≤ (M (ξ.2.2.1 ℓ) : ℝ) * C := by
                  calc _ ≤ ∑ m : Fin (M (ξ.2.2.1 ℓ)),
                        |1 - Real.exp ((dualU z ⟨i, n⟩ + dualV z ⟨ξ.2.2.1 ℓ, m⟩) / ε) *
                          K ⟨i, n⟩ ⟨ξ.2.2.1 ℓ, m⟩| := Finset.abs_sum_le_sum_abs _ _
                    _ ≤ ∑ _m : Fin (M (ξ.2.2.1 ℓ)), C :=
                        Finset.sum_le_sum fun m _ ↦ hcell ⟨i, n⟩ ⟨ξ.2.2.1 ℓ, m⟩
                    _ = (M (ξ.2.2.1 ℓ) : ℝ) * C := by simp
                calc (1 / ((N i : ℝ) * (M (ξ.2.2.1 ℓ) : ℝ))) *
                      |∑ m : Fin (M (ξ.2.2.1 ℓ)),
                        (1 - Real.exp ((dualU z ⟨i, n⟩ + dualV z ⟨ξ.2.2.1 ℓ, m⟩) / ε) *
                          K ⟨i, n⟩ ⟨ξ.2.2.1 ℓ, m⟩)|
                    ≤ (1 / ((N i : ℝ) * (M (ξ.2.2.1 ℓ) : ℝ))) * ((M (ξ.2.2.1 ℓ) : ℝ) * C) :=
                      mul_le_mul_of_nonneg_left hloc (by positivity)
                  _ = C / (N i : ℝ) := by field_simp [hNi.ne', hMj.ne']
            _ = (L : ℝ) * C / (N i : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul, mul_div_assoc]
        have hNi1 : (1 : ℝ) ≤ N i := by exact_mod_cast hN i
        have hNi : (0 : ℝ) < N i := Nat.cast_pos.mpr (hN i)
        calc ∑ n : Fin (N i), (dualU (mrbcdStochGrad N M ε K z ξ) ⟨i, n⟩) ^ 2
            ≤ ∑ _n : Fin (N i), ((L : ℝ) * C / (N i : ℝ)) ^ 2 := by
              refine Finset.sum_le_sum fun n _ ↦ ?_
              rw [← sq_abs]
              exact pow_le_pow_left₀ (abs_nonneg _) (hcoord n) 2
          _ = ((L : ℝ) * C) ^ 2 / (N i : ℝ) := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              field_simp [hNi.ne']
          _ ≤ ((L : ℝ) * C) ^ 2 := div_le_self (sq_nonneg _) hNi1
      · simp [dualU_mrbcdStochGrad, hi]
    calc ∑ i : Fin I, ∑ n : Fin (N i), (dualU (mrbcdStochGrad N M ε K z ξ) ⟨i, n⟩) ^ 2
        ≤ ∑ i : Fin I, (if i = ξ.1 then ((L : ℝ) * C) ^ 2 else 0) :=
          Finset.sum_le_sum fun i _ ↦ hrow i
      _ = ((L : ℝ) * C) ^ 2 := by simp
  have hV_sq : ∑ b : TgtIdx M, (dualV (mrbcdStochGrad N M ε K z ξ) b) ^ 2 ≤
      ((L : ℝ) * C) ^ 2 := by
    rw [Fintype.sum_sigma]
    have hcol : ∀ j : Fin J,
        ∑ m : Fin (M j), (dualV (mrbcdStochGrad N M ε K z ξ) ⟨j, m⟩) ^ 2 ≤
          if j = ξ.2.1 then ((L : ℝ) * C) ^ 2 else 0 := by
      intro j
      split_ifs with hj
      · have hcoord : ∀ m : Fin (M j),
            |dualV (mrbcdStochGrad N M ε K z ξ) ⟨j, m⟩| ≤ (L : ℝ) * C / (M j : ℝ) := by
          intro m
          rw [dualV_mrbcdStochGrad, ite_eq_left_iff.mpr fun h ↦ absurd hj h]
          have hMj : (0 : ℝ) < M j := Nat.cast_pos.mpr (hM j)
          calc |∑ ℓ : Fin L, (1 / ((N (ξ.2.2.2 ℓ) : ℝ) * (M j : ℝ))) *
                  localGradV ε K (dualU z) (dualV z) (ξ.2.2.2 ℓ) j m|
              ≤ ∑ ℓ : Fin L, |(1 / ((N (ξ.2.2.2 ℓ) : ℝ) * (M j : ℝ))) *
                  localGradV ε K (dualU z) (dualV z) (ξ.2.2.2 ℓ) j m| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _ℓ : Fin L, C / (M j : ℝ) := by
                refine Finset.sum_le_sum fun ℓ _ ↦ ?_
                have hNi : (0 : ℝ) < N (ξ.2.2.2 ℓ) := Nat.cast_pos.mpr (hN _)
                rw [abs_mul,
                  abs_of_pos (by positivity : 0 < 1 / ((N (ξ.2.2.2 ℓ) : ℝ) * (M j : ℝ))),
                  localGradV_eq_sum]
                have hloc : |∑ n : Fin (N (ξ.2.2.2 ℓ)),
                    (1 - Real.exp ((dualU z ⟨ξ.2.2.2 ℓ, n⟩ + dualV z ⟨j, m⟩) / ε) *
                      K ⟨ξ.2.2.2 ℓ, n⟩ ⟨j, m⟩)| ≤ (N (ξ.2.2.2 ℓ) : ℝ) * C := by
                  calc _ ≤ ∑ n : Fin (N (ξ.2.2.2 ℓ)),
                        |1 - Real.exp ((dualU z ⟨ξ.2.2.2 ℓ, n⟩ + dualV z ⟨j, m⟩) / ε) *
                          K ⟨ξ.2.2.2 ℓ, n⟩ ⟨j, m⟩| := Finset.abs_sum_le_sum_abs _ _
                    _ ≤ ∑ _n : Fin (N (ξ.2.2.2 ℓ)), C :=
                        Finset.sum_le_sum fun n _ ↦ hcell ⟨ξ.2.2.2 ℓ, n⟩ ⟨j, m⟩
                    _ = (N (ξ.2.2.2 ℓ) : ℝ) * C := by simp
                calc (1 / ((N (ξ.2.2.2 ℓ) : ℝ) * (M j : ℝ))) *
                      |∑ n : Fin (N (ξ.2.2.2 ℓ)),
                        (1 - Real.exp ((dualU z ⟨ξ.2.2.2 ℓ, n⟩ + dualV z ⟨j, m⟩) / ε) *
                          K ⟨ξ.2.2.2 ℓ, n⟩ ⟨j, m⟩)|
                    ≤ (1 / ((N (ξ.2.2.2 ℓ) : ℝ) * (M j : ℝ))) * ((N (ξ.2.2.2 ℓ) : ℝ) * C) :=
                      mul_le_mul_of_nonneg_left hloc (by positivity)
                  _ = C / (M j : ℝ) := by field_simp [hNi.ne', hMj.ne']
            _ = (L : ℝ) * C / (M j : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul, mul_div_assoc]
        have hMj1 : (1 : ℝ) ≤ M j := by exact_mod_cast hM j
        have hMj : (0 : ℝ) < M j := Nat.cast_pos.mpr (hM j)
        calc ∑ m : Fin (M j), (dualV (mrbcdStochGrad N M ε K z ξ) ⟨j, m⟩) ^ 2
            ≤ ∑ _m : Fin (M j), ((L : ℝ) * C / (M j : ℝ)) ^ 2 := by
              refine Finset.sum_le_sum fun m _ ↦ ?_
              rw [← sq_abs]
              exact pow_le_pow_left₀ (abs_nonneg _) (hcoord m) 2
          _ = ((L : ℝ) * C) ^ 2 / (M j : ℝ) := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              field_simp [hMj.ne']
          _ ≤ ((L : ℝ) * C) ^ 2 := div_le_self (sq_nonneg _) hMj1
      · simp [dualV_mrbcdStochGrad, hj]
    calc ∑ j : Fin J, ∑ m : Fin (M j), (dualV (mrbcdStochGrad N M ε K z ξ) ⟨j, m⟩) ^ 2
        ≤ ∑ j : Fin J, (if j = ξ.2.1 then ((L : ℝ) * C) ^ 2 else 0) :=
          Finset.sum_le_sum fun j _ ↦ hcol j
      _ = ((L : ℝ) * C) ^ 2 := by simp
  have hsq : ‖mrbcdStochGrad N M ε K z ξ‖ ^ 2 ≤ ((L : ℝ) * (Real.sqrt 2 * C)) ^ 2 := by
    rw [norm_sq_dualSpace, mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]
    linarith
  calc ‖mrbcdStochGrad N M ε K z ξ‖
      = Real.sqrt (‖mrbcdStochGrad N M ε K z ξ‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt (((L : ℝ) * (Real.sqrt 2 * C)) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = (L : ℝ) * (Real.sqrt 2 * C) := Real.sqrt_sq (by positivity)

/-! ### Existence of optimal sample dual potentials via Sinkhorn scaling -/

/-- **Existence of optimal sample dual potentials and scaling coupling**:
for every `ε > 0`, every communication protocol `E` (even with zero entries), nonempty sample sets
`N_i, M_j > 0`, and strictly positive kernel `K > 0`, there exist potentials `z* = (u*, v*)` and
a nonnegative probability matrix `P*` such that:
1. `P* a b = exp((u* a + v* b) / ε) * (E a.1 b.1 / (N a.1 * M b.1)) * K a b`,
2. `P*` has total mass `1`,
3. `fullGrad ε K E z* = 0`, and `optSampleDualObj ε K E = dualObj ε K E z*`. -/
theorem exists_optSampleDualObj_attained {I J : ℕ} {N : Fin I → ℕ} {M : Fin J → ℕ}
    {ε : ℝ} (hε : 0 < ε) {E : Fin I → Fin J → ℝ} (hE : IsCommProtocol E)
    (hN : ∀ i, 0 < N i) (hM : ∀ j, 0 < M j)
    {K : Matrix (SrcIdx N) (TgtIdx M) ℝ} (hK : ∀ a b, 0 < K a b) :
    ∃ (zstar : DualSpace N M) (Pstar : Matrix (SrcIdx N) (TgtIdx M) ℝ),
      (∀ a b, 0 ≤ Pstar a b) ∧
      (∑ a : SrcIdx N, ∑ b : TgtIdx M, Pstar a b = 1) ∧
      (∀ a b, Pstar a b = Real.exp ((dualU zstar a + dualV zstar b) / ε) *
        (E a.1 b.1 / ((N a.1 : ℝ) * (M b.1 : ℝ))) * K a b) ∧
      fullGrad ε K E zstar = 0 ∧
      (∀ z : DualSpace N M, dualObj ε K E z ≤ dualObj ε K E zstar) ∧
      optSampleDualObj ε K E = dualObj ε K E zstar := by
  let a_m : SrcIdx N → ℝ := fun a ↦ commRowSum E a.1 / (N a.1 : ℝ)
  let b_m : TgtIdx M → ℝ := fun b ↦ commColSum E b.1 / (M b.1 : ℝ)
  let KE : Matrix (SrcIdx N) (TgtIdx M) ℝ :=
    Matrix.of fun a b ↦ (E a.1 b.1 / ((N a.1 : ℝ) * (M b.1 : ℝ))) * K a b
  let Q₀ : Matrix (SrcIdx N) (TgtIdx M) ℝ :=
    Matrix.of fun a b ↦ E a.1 b.1 / ((N a.1 : ℝ) * (M b.1 : ℝ))
  have hKE_nn : ∀ a b, 0 ≤ KE a b := fun a b ↦
    mul_nonneg (div_nonneg (hE.nonneg a.1 b.1) (by positivity)) (hK a b).le
  have hQ₀_nn : ∀ a b, 0 ≤ Q₀ a b := fun a b ↦
    div_nonneg (hE.nonneg a.1 b.1) (by positivity)
  have hQ₀_mar : Matrix.HasMarginals Q₀ a_m b_m := by
    rw [Matrix.hasMarginals_def]
    refine ⟨fun a ↦ ?_, fun b ↦ ?_⟩
    · simp only [Q₀, Matrix.of_apply, a_m, Fintype.sum_sigma]
      have hinner : ∀ j : Fin J,
          ∑ _m : Fin (M j), E a.1 j / ((N a.1 : ℝ) * (M j : ℝ)) = E a.1 j / (N a.1 : ℝ) := by
        intro j
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hMj : (M j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hM j).ne'
        field_simp [hMj]
      simp_rw [hinner, ← Finset.sum_div, ← commRowSum_eq]
    · simp only [Q₀, Matrix.of_apply, b_m, Fintype.sum_sigma]
      have hinner : ∀ i : Fin I,
          ∑ _n : Fin (N i), E i b.1 / ((N i : ℝ) * (M b.1 : ℝ)) = E i b.1 / (M b.1 : ℝ) := by
        intro i
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hNi : (N i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hN i).ne'
        field_simp [hNi]
      simp_rw [hinner, ← Finset.sum_div, ← commColSum_eq]
  have hQ₀_supp : ∀ a b, Q₀ a b = 0 ↔ KE a b = 0 := by
    intro a b
    simp only [Q₀, KE, Matrix.of_apply, mul_eq_zero, (hK a b).ne', or_false]
  let S : Set (Matrix (SrcIdx N) (TgtIdx M) ℝ) :=
    {P | (∀ a b, 0 ≤ P a b) ∧ Matrix.HasMarginals P a_m b_m} ∩
      {P | ∀ a b, KE a b = 0 → P a b = 0}
  have hS_closed :
      IsClosed {P : Matrix (SrcIdx N) (TgtIdx M) ℝ | ∀ a b, KE a b = 0 → P a b = 0} := by
    have heq : {P : Matrix (SrcIdx N) (TgtIdx M) ℝ | ∀ a b, KE a b = 0 → P a b = 0} =
        ⋂ a : SrcIdx N, ⋂ b : TgtIdx M, ⋂ _h : KE a b = 0, {P | P a b = 0} := by
      ext P
      simp
    rw [heq]
    refine isClosed_iInter fun a ↦ isClosed_iInter fun b ↦ isClosed_iInter fun _ ↦ ?_
    exact isClosed_eq ((continuous_apply b).comp (continuous_apply a)) continuous_const
  have hS_compact : IsCompact S :=
    (Matrix.isCompact_setOf_nonneg_hasMarginals a_m b_m).inter_right hS_closed
  have hS_ne : S.Nonempty := ⟨Q₀, ⟨hQ₀_nn, hQ₀_mar⟩, fun a b h ↦ (hQ₀_supp a b).2 h⟩
  obtain ⟨Pstar, ⟨⟨hPnn, hPmar⟩, hPsupp⟩, hPmin⟩ :=
    hS_compact.exists_isMinOn hS_ne (Matrix.continuous_relEntropy KE).continuousOn
  obtain ⟨α, β, hα, hβ, hscale⟩ := Matrix.exists_isDiagonalScaling_of_relEntropy_minOn_support
    hKE_nn hPnn hPmar hPsupp
    (fun Q hQnn hQmar hQsupp ↦ (isMinOn_iff.mp hPmin) Q ⟨⟨hQnn, hQmar⟩, hQsupp⟩)
    hQ₀_nn hQ₀_mar hQ₀_supp
  let ustar : SrcIdx N → ℝ := fun a ↦ ε * Real.log (α a)
  let vstar : TgtIdx M → ℝ := fun b ↦ ε * Real.log (β b)
  let zstar : DualSpace N M := mkDual ustar vstar
  have hPeq : ∀ a b, Pstar a b = Real.exp ((dualU zstar a + dualV zstar b) / ε) *
      (E a.1 b.1 / ((N a.1 : ℝ) * (M b.1 : ℝ))) * K a b := by
    intro a b
    have hs := (Matrix.isDiagonalScaling_def _ _ _ _).1 hscale a b
    have hexp : Real.exp ((dualU zstar a + dualV zstar b) / ε) = α a * β b := by
      simp only [zstar, dualU_mkDual, dualV_mkDual, ustar, vstar]
      have hdiv : (ε * Real.log (α a) + ε * Real.log (β b)) / ε =
          Real.log (α a) + Real.log (β b) := by
        field_simp [hε.ne']
      rw [hdiv, Real.exp_add, Real.exp_log (hα a), Real.exp_log (hβ b)]
    rw [hs, hexp]
    simp only [KE, Matrix.of_apply]
    ring
  have hPmar' := (Matrix.hasMarginals_def Pstar a_m b_m).1 hPmar
  have hmass : ∑ a : SrcIdx N, ∑ b : TgtIdx M, Pstar a b = 1 := by
    have h1 : ∑ a : SrcIdx N, ∑ b : TgtIdx M, Pstar a b = ∑ a : SrcIdx N, a_m a :=
      Finset.sum_congr rfl fun a _ ↦ hPmar'.1 a
    rw [h1, Fintype.sum_sigma]
    have h2 : ∀ i : Fin I, ∑ _n : Fin (N i), commRowSum E i / (N i : ℝ) = commRowSum E i := by
      intro i
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hNi : (N i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hN i).ne'
      field_simp [hNi]
    simp_rw [a_m, h2]
    exact hE.isSimplex_rowSum.sum_eq_one
  have hgrad0 : fullGrad ε K E zstar = 0 := by
    ext k
    rw [PiLp.zero_apply]
    cases k with
    | inl a =>
      rw [fullGrad_inl, sampleGradU_eq_sum]
      simp_rw [localGradU_eq_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one, mul_sub, Finset.sum_sub_distrib]
      have h1 : ∑ j : Fin J, E a.1 j / ((N a.1 : ℝ) * (M j : ℝ)) * (M j : ℝ) = a_m a := by
        have ht : ∀ j : Fin J,
            E a.1 j / ((N a.1 : ℝ) * (M j : ℝ)) * (M j : ℝ) = E a.1 j / (N a.1 : ℝ) := by
          intro j
          have hMj : (M j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hM j).ne'
          field_simp [hMj]
        simp_rw [ht, ← Finset.sum_div, ← commRowSum_eq]
        rfl
      have h2 : ∑ j : Fin J, (E a.1 j / ((N a.1 : ℝ) * (M j : ℝ))) *
          ∑ m : Fin (M j), Real.exp ((dualU zstar a + dualV zstar ⟨j, m⟩) / ε) *
            K a ⟨j, m⟩ = ∑ b : TgtIdx M, Pstar a b := by
        rw [Fintype.sum_sigma]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [hPeq a ⟨j, m⟩]
        ring
      rw [h1, h2, hPmar'.1 a, sub_self]
    | inr b =>
      rw [fullGrad_inr, sampleGradV_eq_sum]
      simp_rw [localGradV_eq_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one, mul_sub, Finset.sum_sub_distrib]
      have h1 : ∑ i : Fin I, E i b.1 / ((N i : ℝ) * (M b.1 : ℝ)) * (N i : ℝ) = b_m b := by
        have ht : ∀ i : Fin I,
            E i b.1 / ((N i : ℝ) * (M b.1 : ℝ)) * (N i : ℝ) = E i b.1 / (M b.1 : ℝ) := by
          intro i
          have hNi : (N i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hN i).ne'
          field_simp [hNi]
        simp_rw [ht, ← Finset.sum_div, ← commColSum_eq]
        rfl
      have h2 : ∑ i : Fin I, (E i b.1 / ((N i : ℝ) * (M b.1 : ℝ))) *
          ∑ n : Fin (N i), Real.exp ((dualU zstar ⟨i, n⟩ + dualV zstar b) / ε) *
            K ⟨i, n⟩ b = ∑ a : SrcIdx N, Pstar a b := by
        rw [Fintype.sum_sigma]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [hPeq ⟨i, n⟩ b]
        ring
      rw [h1, h2, hPmar'.2 b, sub_self]
  have hopt : ∀ z : DualSpace N M, dualObj ε K E z ≤ dualObj ε K E zstar :=
    dualObj_le_of_fullGrad_eq_zero hε (fun a b ↦ (hK a b).le) hE.nonneg hgrad0
  have hsup : optSampleDualObj ε K E = dualObj ε K E zstar := by
    rw [optSampleDualObj_eq_sSup]
    refine le_antisymm ?_ ?_
    · refine csSup_le ⟨dualObj ε K E zstar, dualU zstar, dualV zstar, (dualObj_eq _ _ _ _).symm⟩ ?_
      rintro r ⟨u, v, rfl⟩
      have h := hopt (mkDual u v)
      rwa [dualObj_eq, dualU_mkDual, dualV_mkDual] at h
    · refine le_csSup ?_ ⟨dualU zstar, dualV zstar, (dualObj_eq _ _ _ _).symm⟩
      refine ⟨dualObj ε K E zstar, ?_⟩
      rintro r ⟨u, v, rfl⟩
      have h := hopt (mkDual u v)
      rwa [dualObj_eq, dualU_mkDual, dualV_mkDual] at h
  exact ⟨zstar, Pstar, hPnn, hmass, hPeq, hgrad0, hopt, hsup⟩

/-- **Explicit compact box containment for optimal dual potentials**:
when `E` has positive entries `m_E ≤ E i j` (with `0 < m_E`) and `0 < k_min ≤ K a b ≤ k_max`,
setting `ρ_min = m_E * k_min` and `ρ_max = k_max / m_E ^ 2`, there exists a global maximizer
`z* ∈ dualBox (ε * (|log ρ_min| + |log ρ_max|))` of `dualObj ε K E`. -/
theorem exists_optSampleDualObj_in_dualBox {I J : ℕ} {N : Fin I → ℕ} {M : Fin J → ℕ}
    (hI : 0 < I) (hJ : 0 < J)
    {ε m_E k_min k_max : ℝ} (hε : 0 < ε) (hmE : 0 < m_E) (hkmin : 0 < k_min)
    {E : Fin I → Fin J → ℝ} (hE : IsCommProtocol E) (hE_lo : ∀ i j, m_E ≤ E i j)
    (hN : ∀ i, 0 < N i) (hM : ∀ j, 0 < M j)
    {K : Matrix (SrcIdx N) (TgtIdx M) ℝ}
    (hK_lo : ∀ a b, k_min ≤ K a b) (hK_hi : ∀ a b, K a b ≤ k_max) :
    let ρ_min := m_E * k_min
    let ρ_max := k_max / m_E ^ 2
    let B₀ := ε * (|Real.log ρ_min| + |Real.log ρ_max|)
    ∃ zstar : DualSpace N M,
      zstar ∈ dualBox B₀ ∧
      (∀ z : DualSpace N M, dualObj ε K E z ≤ dualObj ε K E zstar) ∧
      optSampleDualObj ε K E = dualObj ε K E zstar := by
  intro ρ_min ρ_max B₀
  have hKpos : ∀ a b, 0 < K a b := fun a b ↦ hkmin.trans_le (hK_lo a b)
  obtain ⟨z0, Pstar, _, _, hPeq, hgrad0, _, hsup0⟩ :=
    exists_optSampleDualObj_attained hε hE hN hM hKpos
  let a_m : SrcIdx N → ℝ := fun a ↦ commRowSum E a.1 / (N a.1 : ℝ)
  let b_m : TgtIdx M → ℝ := fun b ↦ commColSum E b.1 / (M b.1 : ℝ)
  have hr_ge : ∀ i, m_E ≤ commRowSum E i := fun i ↦ by
    rw [commRowSum_eq]
    exact (hE_lo i ⟨0, hJ⟩).trans
      (Finset.single_le_sum (fun j _ ↦ hE.nonneg i j) (Finset.mem_univ (⟨0, hJ⟩ : Fin J)))
  have hs_ge : ∀ j, m_E ≤ commColSum E j := fun j ↦ by
    rw [commColSum_eq]
    exact (hE_lo ⟨0, hI⟩ j).trans
      (Finset.single_le_sum (fun i _ ↦ hE.nonneg i j) (Finset.mem_univ (⟨0, hI⟩ : Fin I)))
  have hr_le : ∀ i, commRowSum E i ≤ 1 := fun i ↦ by
    rw [← hE.isSimplex_rowSum.sum_eq_one]
    exact Finset.single_le_sum (fun i' _ ↦ hE.isSimplex_rowSum.nonneg i') (Finset.mem_univ i)
  have hs_le : ∀ j, commColSum E j ≤ 1 := fun j ↦ by
    rw [← hE.isSimplex_colSum.sum_eq_one]
    exact Finset.single_le_sum (fun j' _ ↦ hE.isSimplex_colSum.nonneg j') (Finset.mem_univ j)
  have ha_pos : ∀ a, 0 < a_m a := fun a ↦
    div_pos (hmE.trans_le (hr_ge a.1)) (Nat.cast_pos.mpr (hN a.1))
  have hb_pos : ∀ b, 0 < b_m b := fun b ↦
    div_pos (hmE.trans_le (hs_ge b.1)) (Nat.cast_pos.mpr (hM b.1))
  have ha_sum : ∑ a : SrcIdx N, a_m a = 1 := by
    rw [Fintype.sum_sigma]
    have h2 : ∀ i : Fin I, ∑ _n : Fin (N i), commRowSum E i / (N i : ℝ) = commRowSum E i := by
      intro i
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hNi : (N i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hN i).ne'
      field_simp [hNi]
    simp_rw [a_m, h2]
    exact hE.isSimplex_rowSum.sum_eq_one
  have hPmar_row : ∀ a : SrcIdx N, ∑ b : TgtIdx M, Pstar a b = a_m a := by
    intro a
    have h0 := congr_arg (fun z : DualSpace N M ↦ z (Sum.inl a)) hgrad0
    rw [PiLp.zero_apply, fullGrad_inl, sampleGradU_eq_sum] at h0
    simp_rw [localGradU_eq_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one, mul_sub, Finset.sum_sub_distrib] at h0
    have h1 : ∑ j : Fin J, E a.1 j / ((N a.1 : ℝ) * (M j : ℝ)) * (M j : ℝ) = a_m a := by
      have ht : ∀ j : Fin J,
          E a.1 j / ((N a.1 : ℝ) * (M j : ℝ)) * (M j : ℝ) = E a.1 j / (N a.1 : ℝ) := by
        intro j
        have hMj : (M j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hM j).ne'
        field_simp [hMj]
      simp_rw [ht, ← Finset.sum_div, ← commRowSum_eq]
      rfl
    have h2 : ∑ j : Fin J, (E a.1 j / ((N a.1 : ℝ) * (M j : ℝ))) *
        ∑ m : Fin (M j), Real.exp ((dualU z0 a + dualV z0 ⟨j, m⟩) / ε) * K a ⟨j, m⟩ =
        ∑ b : TgtIdx M, Pstar a b := by
      rw [Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [hPeq a ⟨j, m⟩]
      ring
    linarith
  have hPmar_col : ∀ b : TgtIdx M, ∑ a : SrcIdx N, Pstar a b = b_m b := by
    intro b
    have h0 := congr_arg (fun z : DualSpace N M ↦ z (Sum.inr b)) hgrad0
    rw [PiLp.zero_apply, fullGrad_inr, sampleGradV_eq_sum] at h0
    simp_rw [localGradV_eq_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one, mul_sub, Finset.sum_sub_distrib] at h0
    have h1 : ∑ i : Fin I, E i b.1 / ((N i : ℝ) * (M b.1 : ℝ)) * (N i : ℝ) = b_m b := by
      have ht : ∀ i : Fin I,
          E i b.1 / ((N i : ℝ) * (M b.1 : ℝ)) * (N i : ℝ) = E i b.1 / (M b.1 : ℝ) := by
        intro i
        have hNi : (N i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hN i).ne'
        field_simp [hNi]
      simp_rw [ht, ← Finset.sum_div, ← commColSum_eq]
      rfl
    have h2 : ∑ i : Fin I, (E i b.1 / ((N i : ℝ) * (M b.1 : ℝ))) *
        ∑ n : Fin (N i), Real.exp ((dualU z0 ⟨i, n⟩ + dualV z0 b) / ε) * K ⟨i, n⟩ b =
        ∑ a : SrcIdx N, Pstar a b := by
      rw [Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [hPeq ⟨i, n⟩ b]
      ring
    linarith
  let α : SrcIdx N → ℝ := fun a ↦ Real.exp (dualU z0 a / ε)
  let β : TgtIdx M → ℝ := fun b ↦ Real.exp (dualV z0 b / ε)
  have hS_pos : 0 < ∑ b : TgtIdx M, b_m b * β b := by
    have hb0 : TgtIdx M := ⟨⟨0, hJ⟩, ⟨0, hM ⟨0, hJ⟩⟩⟩
    exact Finset.sum_pos (fun b _ ↦ mul_pos (hb_pos b) (Real.exp_pos _)) ⟨hb0, Finset.mem_univ hb0⟩
  let S : ℝ := ∑ b : TgtIdx M, b_m b * β b
  let α' : SrcIdx N → ℝ := fun a ↦ α a * S
  let β' : TgtIdx M → ℝ := fun b ↦ β b / S
  have hα'_pos : ∀ a, 0 < α' a := fun a ↦ mul_pos (Real.exp_pos _) hS_pos
  have hβ'_pos : ∀ b, 0 < β' b := fun b ↦ div_pos (Real.exp_pos _) hS_pos
  have hβ'_sum : ∑ b : TgtIdx M, b_m b * β' b = 1 := by
    have h1 : ∑ b : TgtIdx M, b_m b * β' b = (∑ b : TgtIdx M, b_m b * β b) / S := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun b _ ↦ by dsimp only [β']; ring
    rw [h1, div_self hS_pos.ne']
  have hPeq' : ∀ a b, Pstar a b =
      α' a * ((E a.1 b.1 / ((N a.1 : ℝ) * (M b.1 : ℝ))) * K a b) * β' b := by
    intro a b
    rw [hPeq a b, add_div, Real.exp_add]
    dsimp only [α', β', α, β]
    have hS : S ≠ 0 := hS_pos.ne'
    have hmul : Real.exp (dualU z0 a / ε) * S *
        (E a.1 b.1 / ((N a.1 : ℝ) * (M b.1 : ℝ)) * K a b) *
        (Real.exp (dualV z0 b / ε) / S) =
        Real.exp (dualU z0 a / ε) * Real.exp (dualV z0 b / ε) *
          (E a.1 b.1 / ((N a.1 : ℝ) * (M b.1 : ℝ))) * K a b * (S / S) := by ring
    rw [hmul, div_self hS, mul_one]
  have hKE_lo : ∀ a b, ρ_min * a_m a * b_m b ≤
      (E a.1 b.1 / ((N a.1 : ℝ) * (M b.1 : ℝ))) * K a b := by
    intro a b
    have hr1 : commRowSum E a.1 ≤ 1 := hr_le a.1
    have hs1 : commColSum E b.1 ≤ 1 := hs_le b.1
    have hrs : commRowSum E a.1 * commColSum E b.1 ≤ 1 := by
      nlinarith [hE.isSimplex_rowSum.nonneg a.1, hE.isSimplex_colSum.nonneg b.1]
    have h1 : m_E * (commRowSum E a.1 * commColSum E b.1) ≤ E a.1 b.1 := by
      calc m_E * (commRowSum E a.1 * commColSum E b.1)
          ≤ m_E * 1 := mul_le_mul_of_nonneg_left hrs hmE.le
        _ = m_E := mul_one _
        _ ≤ E a.1 b.1 := hE_lo a.1 b.1
    have hNi : (0 : ℝ) < N a.1 := Nat.cast_pos.mpr (hN a.1)
    have hMj : (0 : ℝ) < M b.1 := Nat.cast_pos.mpr (hM b.1)
    have hdiv : m_E * (commRowSum E a.1 * commColSum E b.1) / ((N a.1 : ℝ) * (M b.1 : ℝ)) ≤
        E a.1 b.1 / ((N a.1 : ℝ) * (M b.1 : ℝ)) :=
      div_le_div_of_nonneg_right h1 (by positivity)
    calc ρ_min * a_m a * b_m b
        = (m_E * (commRowSum E a.1 * commColSum E b.1) / ((N a.1 : ℝ) * (M b.1 : ℝ))) * k_min := by
          dsimp only [ρ_min, a_m, b_m]; ring
      _ ≤ (E a.1 b.1 / ((N a.1 : ℝ) * (M b.1 : ℝ))) * K a b :=
          mul_le_mul hdiv (hK_lo a b) hkmin.le (div_nonneg (hE.nonneg a.1 b.1) (by positivity))
  have hKE_hi : ∀ a b, (E a.1 b.1 / ((N a.1 : ℝ) * (M b.1 : ℝ))) * K a b ≤
      ρ_max * a_m a * b_m b := by
    intro a b
    have hE1 : E a.1 b.1 ≤ 1 := by
      calc E a.1 b.1 ≤ commRowSum E a.1 := by
            rw [commRowSum_eq]
            exact Finset.single_le_sum (fun j _ ↦ hE.nonneg a.1 j) (Finset.mem_univ b.1)
        _ ≤ 1 := hr_le a.1
    have hrs : m_E ^ 2 ≤ commRowSum E a.1 * commColSum E b.1 := by
      nlinarith [hr_ge a.1, hs_ge b.1]
    have h1 : E a.1 b.1 ≤ (commRowSum E a.1 * commColSum E b.1) / m_E ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hmE)]
      have hmE1 : m_E ≤ 1 := (hr_ge a.1).trans (hr_le a.1)
      have hmE2 : m_E ^ 2 ≤ 1 := by nlinarith
      nlinarith
    have hNi : (0 : ℝ) < N a.1 := Nat.cast_pos.mpr (hN a.1)
    have hMj : (0 : ℝ) < M b.1 := Nat.cast_pos.mpr (hM b.1)
    have hdiv : E a.1 b.1 / ((N a.1 : ℝ) * (M b.1 : ℝ)) ≤
        ((commRowSum E a.1 * commColSum E b.1) / m_E ^ 2) / ((N a.1 : ℝ) * (M b.1 : ℝ)) :=
      div_le_div_of_nonneg_right h1 (by positivity)
    have hdiv_nn : 0 ≤ ((commRowSum E a.1 * commColSum E b.1) / m_E ^ 2) /
        ((N a.1 : ℝ) * (M b.1 : ℝ)) :=
      div_nonneg (div_nonneg (mul_nonneg (hE.isSimplex_rowSum.nonneg a.1)
        (hE.isSimplex_colSum.nonneg b.1)) (sq_nonneg m_E)) (by positivity)
    calc (E a.1 b.1 / ((N a.1 : ℝ) * (M b.1 : ℝ))) * K a b
        ≤ (((commRowSum E a.1 * commColSum E b.1) / m_E ^ 2) /
            ((N a.1 : ℝ) * (M b.1 : ℝ))) * k_max :=
          mul_le_mul hdiv (hK_hi a b) (hKpos a b).le hdiv_nn
      _ = ρ_max * a_m a * b_m b := by
          dsimp only [ρ_max, a_m, b_m]
          field_simp [hmE.ne', hNi.ne', hMj.ne']
  have hρmin_pos : 0 < ρ_min := mul_pos hmE hkmin
  have hρmax_pos : 0 < ρ_max := by
    have a0 : SrcIdx N := ⟨⟨0, hI⟩, ⟨0, hN ⟨0, hI⟩⟩⟩
    have b0 : TgtIdx M := ⟨⟨0, hJ⟩, ⟨0, hM ⟨0, hJ⟩⟩⟩
    have hkmax_pos : 0 < k_max := hkmin.trans_le ((hK_lo a0 b0).trans (hK_hi a0 b0))
    exact div_pos hkmax_pos (sq_pos_of_pos hmE)
  have hα'_le : ∀ a, α' a ≤ 1 / ρ_min := by
    intro a
    have hlo : α' a * ρ_min * a_m a ≤ a_m a := by
      calc α' a * ρ_min * a_m a
          = ∑ b : TgtIdx M, α' a * (ρ_min * a_m a * b_m b) * β' b := by
            have : ∑ b : TgtIdx M, α' a * (ρ_min * a_m a * b_m b) * β' b =
                α' a * ρ_min * a_m a * ∑ b : TgtIdx M, b_m b * β' b := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun b _ ↦ by ring
            rw [this, hβ'_sum, mul_one]
        _ ≤ ∑ b : TgtIdx M, Pstar a b := by
            refine Finset.sum_le_sum fun b _ ↦ ?_
            rw [hPeq' a b]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (hKE_lo a b) (hα'_pos a).le) (hβ'_pos b).le
        _ = a_m a := hPmar_row a
    have h1 : α' a * ρ_min ≤ 1 :=
      (mul_le_mul_iff_left₀ (ha_pos a)).mp (by linarith : α' a * ρ_min * a_m a ≤ 1 * a_m a)
    exact (le_div_iff₀ hρmin_pos).mpr h1
  have hα'_ge : ∀ a, 1 / ρ_max ≤ α' a := by
    intro a
    have hhi : a_m a ≤ α' a * ρ_max * a_m a := by
      calc a_m a = ∑ b : TgtIdx M, Pstar a b := (hPmar_row a).symm
        _ ≤ ∑ b : TgtIdx M, α' a * (ρ_max * a_m a * b_m b) * β' b := by
            refine Finset.sum_le_sum fun b _ ↦ ?_
            rw [hPeq' a b]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (hKE_hi a b) (hα'_pos a).le) (hβ'_pos b).le
        _ = α' a * ρ_max * a_m a := by
            have : ∑ b : TgtIdx M, α' a * (ρ_max * a_m a * b_m b) * β' b =
                α' a * ρ_max * a_m a * ∑ b : TgtIdx M, b_m b * β' b := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun b _ ↦ by ring
            rw [this, hβ'_sum, mul_one]
    have h1 : 1 ≤ α' a * ρ_max :=
      (mul_le_mul_iff_left₀ (ha_pos a)).mp (by linarith : 1 * a_m a ≤ α' a * ρ_max * a_m a)
    exact (div_le_iff₀ hρmax_pos).mpr (by linarith)
  have hβ'_le : ∀ b, β' b ≤ ρ_max / ρ_min := by
    intro b
    have hlo : (ρ_min / ρ_max) * b_m b * β' b ≤ b_m b := by
      calc (ρ_min / ρ_max) * b_m b * β' b
          = ∑ a : SrcIdx N, (1 / ρ_max) * (ρ_min * a_m a * b_m b) * β' b := by
            have : ∑ a : SrcIdx N, (1 / ρ_max) * (ρ_min * a_m a * b_m b) * β' b =
                (ρ_min / ρ_max) * b_m b * β' b * ∑ a : SrcIdx N, a_m a := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun a _ ↦ by ring
            rw [this, ha_sum, mul_one]
        _ ≤ ∑ a : SrcIdx N, Pstar a b := by
            refine Finset.sum_le_sum fun a _ ↦ ?_
            rw [hPeq' a b]
            have h3 : (1 / ρ_max) * (ρ_min * a_m a * b_m b) ≤
                α' a * ((E a.1 b.1 / ((N a.1 : ℝ) * (M b.1 : ℝ))) * K a b) :=
              mul_le_mul (hα'_ge a) (hKE_lo a b)
                (mul_nonneg (mul_nonneg hρmin_pos.le (ha_pos a).le) (hb_pos b).le) (hα'_pos a).le
            exact mul_le_mul_of_nonneg_right h3 (hβ'_pos b).le
        _ = b_m b := hPmar_col b
    have h1 : (ρ_min / ρ_max) * β' b ≤ 1 :=
      (mul_le_mul_iff_left₀ (hb_pos b)).mp
        (by linarith : (ρ_min / ρ_max) * β' b * b_m b ≤ 1 * b_m b)
    exact (le_div_iff₀ hρmin_pos).mpr
      (by have := mul_le_mul_of_nonneg_right h1 hρmax_pos.le
          have heq : (ρ_min / ρ_max) * β' b * ρ_max = β' b * ρ_min := by
            field_simp [hρmax_pos.ne']
          linarith)
  have hβ'_ge : ∀ b, ρ_min / ρ_max ≤ β' b := by
    intro b
    have hhi : b_m b ≤ (ρ_max / ρ_min) * b_m b * β' b := by
      calc b_m b = ∑ a : SrcIdx N, Pstar a b := (hPmar_col b).symm
        _ ≤ ∑ a : SrcIdx N, (1 / ρ_min) * (ρ_max * a_m a * b_m b) * β' b := by
            refine Finset.sum_le_sum fun a _ ↦ ?_
            rw [hPeq' a b]
            have h3 : α' a * ((E a.1 b.1 / ((N a.1 : ℝ) * (M b.1 : ℝ))) * K a b) ≤
                (1 / ρ_min) * (ρ_max * a_m a * b_m b) :=
              mul_le_mul (hα'_le a) (hKE_hi a b)
                (mul_nonneg (div_nonneg (hE.nonneg a.1 b.1) (by positivity)) (hKpos a b).le)
                (by positivity)
            exact mul_le_mul_of_nonneg_right h3 (hβ'_pos b).le
        _ = (ρ_max / ρ_min) * b_m b * β' b := by
            have : ∑ a : SrcIdx N, (1 / ρ_min) * (ρ_max * a_m a * b_m b) * β' b =
                (ρ_max / ρ_min) * b_m b * β' b * ∑ a : SrcIdx N, a_m a := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun a _ ↦ by ring
            rw [this, ha_sum, mul_one]
    have h1 : 1 ≤ (ρ_max / ρ_min) * β' b :=
      (mul_le_mul_iff_left₀ (hb_pos b)).mp
        (by linarith : 1 * b_m b ≤ (ρ_max / ρ_min) * β' b * b_m b)
    exact (div_le_iff₀ hρmax_pos).mpr
      (by have := mul_le_mul_of_nonneg_right h1 hρmin_pos.le
          have heq : (ρ_max / ρ_min) * β' b * ρ_min = β' b * ρ_max := by
            field_simp [hρmin_pos.ne']
          linarith)
  let c_shift : ℝ := ε * Real.log S
  let zstar : DualSpace N M :=
    mkDual (fun a ↦ dualU z0 a + c_shift) (fun b ↦ dualV z0 b - c_shift)
  have hu_eq : ∀ a, dualU zstar a = ε * Real.log (α' a) := fun a ↦ by
    simp only [zstar, dualU_mkDual, α', α, c_shift]
    rw [Real.log_mul (Real.exp_pos _).ne' hS_pos.ne', Real.log_exp]
    field_simp [hε.ne']
    rfl
  have hv_eq : ∀ b, dualV zstar b = ε * Real.log (β' b) := fun b ↦ by
    simp only [zstar, dualV_mkDual, β', β, c_shift]
    rw [Real.log_div (Real.exp_pos _).ne' hS_pos.ne', Real.log_exp]
    field_simp [hε.ne']
    rfl
  have hobj_eq : dualObj ε K E zstar = dualObj ε K E z0 := by
    simp only [dualObj_eq, sampleDualObj_eq_sum, localSampleObj_eq_sum, zstar, dualU_mkDual,
      dualV_mkDual]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1
    refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
    ring_nf
  have hmem : zstar ∈ dualBox B₀ := by
    intro k
    cases k with
    | inl a =>
      rw [← dualU_apply, hu_eq a, abs_mul, abs_of_pos hε]
      have hhi : Real.log (α' a) ≤ -Real.log ρ_min := by
        calc Real.log (α' a) ≤ Real.log (1 / ρ_min) := Real.log_le_log (hα'_pos a) (hα'_le a)
          _ = -Real.log ρ_min := by rw [one_div, Real.log_inv]
      have hlo : -Real.log ρ_max ≤ Real.log (α' a) := by
        calc -Real.log ρ_max = Real.log (1 / ρ_max) := by rw [one_div, Real.log_inv]
          _ ≤ Real.log (α' a) := Real.log_le_log (by positivity) (hα'_ge a)
      have habs : |Real.log (α' a)| ≤ |Real.log ρ_min| + |Real.log ρ_max| := by
        rw [abs_le]
        constructor <;> linarith [neg_abs_le (Real.log ρ_min), neg_abs_le (Real.log ρ_max),
          le_abs_self (Real.log ρ_min), le_abs_self (Real.log ρ_max)]
      exact mul_le_mul_of_nonneg_left habs hε.le
    | inr b =>
      rw [← dualV_apply, hv_eq b, abs_mul, abs_of_pos hε]
      have hhi : Real.log (β' b) ≤ Real.log ρ_max - Real.log ρ_min := by
        calc Real.log (β' b) ≤ Real.log (ρ_max / ρ_min) :=
              Real.log_le_log (hβ'_pos b) (hβ'_le b)
          _ = Real.log ρ_max - Real.log ρ_min := Real.log_div hρmax_pos.ne' hρmin_pos.ne'
      have hlo : Real.log ρ_min - Real.log ρ_max ≤ Real.log (β' b) := by
        calc Real.log ρ_min - Real.log ρ_max = Real.log (ρ_min / ρ_max) :=
              (Real.log_div hρmin_pos.ne' hρmax_pos.ne').symm
          _ ≤ Real.log (β' b) := Real.log_le_log (by positivity) (hβ'_ge b)
      have habs : |Real.log (β' b)| ≤ |Real.log ρ_min| + |Real.log ρ_max| := by
        rw [abs_le]
        constructor <;> linarith [neg_abs_le (Real.log ρ_min), neg_abs_le (Real.log ρ_max),
          le_abs_self (Real.log ρ_min), le_abs_self (Real.log ρ_max)]
      exact mul_le_mul_of_nonneg_left habs hε.le
  refine ⟨zstar, hmem, fun z ↦ ?_, by rw [hsup0, hobj_eq]⟩
  rw [hobj_eq]
  exact dualObj_le_of_fullGrad_eq_zero hε (fun a b ↦ (hKpos a b).le) hE.nonneg hgrad0 z

/-! ### Kernel perturbation Lipschitz bound (`main.tex:1263-1267`) -/

/-- One-sided kernel perturbation bound: for `K, K̂ ≥ k_min > 0` with `∀ a b, |K̂ a b - K a b| ≤ Δ`,
`φ(K) - φ(K̂) ≤ (ε / k_min) * Δ`. -/
private theorem optSampleDualObj_sub_le_one_sided {I J : ℕ} {N : Fin I → ℕ} {M : Fin J → ℕ}
    {ε k_min Δ : ℝ} (hε : 0 < ε) (hkmin : 0 < k_min)
    {E : Fin I → Fin J → ℝ} (hE : IsCommProtocol E)
    (hN : ∀ i, 0 < N i) (hM : ∀ j, 0 < M j)
    {K Khat : Matrix (SrcIdx N) (TgtIdx M) ℝ}
    (hK : ∀ a b, k_min ≤ K a b) (hKhat : ∀ a b, k_min ≤ Khat a b)
    (hΔ : ∀ a b, |Khat a b - K a b| ≤ Δ) :
    optSampleDualObj ε K E - optSampleDualObj ε Khat E ≤ (ε / k_min) * Δ := by
  have hKpos : ∀ a b, 0 < K a b := fun a b ↦ hkmin.trans_le (hK a b)
  have hKhatpos : ∀ a b, 0 < Khat a b := fun a b ↦ hkmin.trans_le (hKhat a b)
  obtain ⟨zstar, Pstar, hPnn, hmass, hPeq, _, _, hsupK⟩ :=
    exists_optSampleDualObj_attained hε hE hN hM hKpos
  obtain ⟨zhat, _, _, _, _, _, hoptKhat, hsupKhat⟩ :=
    exists_optSampleDualObj_attained hε hE hN hM hKhatpos
  have hle_hat : dualObj ε Khat E zstar ≤ optSampleDualObj ε Khat E := by
    rw [hsupKhat]
    exact hoptKhat zstar
  have hdiff : dualObj ε K E zstar - dualObj ε Khat E zstar =
      ε * ∑ a : SrcIdx N, ∑ b : TgtIdx M, Pstar a b * ((Khat a b - K a b) / K a b) := by
    have hrhs : ε * ∑ a : SrcIdx N, ∑ b : TgtIdx M, Pstar a b * ((Khat a b - K a b) / K a b) =
        ∑ i : Fin I, ∑ j : Fin J, (E i j / ((N i : ℝ) * (M j : ℝ))) *
          ∑ n : Fin (N i), ∑ m : Fin (M j),
            ε * Real.exp ((dualU zstar ⟨i, n⟩ + dualV zstar ⟨j, m⟩) / ε) *
              (Khat ⟨i, n⟩ ⟨j, m⟩ - K ⟨i, n⟩ ⟨j, m⟩) := by
      rw [Fintype.sum_sigma, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hswap : ε * ∑ n : Fin (N i), ∑ b : TgtIdx M,
          Pstar ⟨i, n⟩ b * ((Khat ⟨i, n⟩ b - K ⟨i, n⟩ b) / K ⟨i, n⟩ b) =
          ∑ j : Fin J, ∑ n : Fin (N i), ∑ m : Fin (M j),
            ε * (Pstar ⟨i, n⟩ ⟨j, m⟩ *
              ((Khat ⟨i, n⟩ ⟨j, m⟩ - K ⟨i, n⟩ ⟨j, m⟩) / K ⟨i, n⟩ ⟨j, m⟩)) := by
        simp_rw [Fintype.sum_sigma, Finset.mul_sum]
        rw [Finset.sum_comm]
      rw [hswap]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [hPeq ⟨i, n⟩ ⟨j, m⟩]
      have hKpos_nm : K ⟨i, n⟩ ⟨j, m⟩ ≠ 0 := (hKpos ⟨i, n⟩ ⟨j, m⟩).ne'
      field_simp [hKpos_nm]
    rw [hrhs]
    simp only [dualObj_eq, sampleDualObj_eq_sum, localSampleObj_eq_sum]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ by ring
  have hsum_le : ∑ a : SrcIdx N, ∑ b : TgtIdx M, Pstar a b * ((Khat a b - K a b) / K a b) ≤
      Δ / k_min := by
    calc ∑ a : SrcIdx N, ∑ b : TgtIdx M, Pstar a b * ((Khat a b - K a b) / K a b)
        ≤ ∑ a : SrcIdx N, ∑ b : TgtIdx M, Pstar a b * (Δ / k_min) := by
          refine Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ ?_
          refine mul_le_mul_of_nonneg_left ?_ (hPnn a b)
          have h1 : (Khat a b - K a b) / K a b ≤ |Khat a b - K a b| / K a b :=
            div_le_div_of_nonneg_right (le_abs_self _) (hKpos a b).le
          have h2 : |Khat a b - K a b| / K a b ≤ Δ / K a b :=
            div_le_div_of_nonneg_right (hΔ a b) (hKpos a b).le
          have hΔnn : 0 ≤ Δ := (abs_nonneg _).trans (hΔ a b)
          have h3 : Δ / K a b ≤ Δ / k_min :=
            div_le_div_of_nonneg_left hΔnn hkmin (hK a b)
          linarith
      _ = (∑ a : SrcIdx N, ∑ b : TgtIdx M, Pstar a b) * (Δ / k_min) := by
          simp_rw [← Finset.sum_mul]
      _ = Δ / k_min := by rw [hmass, one_mul]
  have hmul : dualObj ε K E zstar - dualObj ε Khat E zstar ≤ (ε / k_min) * Δ := by
    rw [hdiff]
    calc ε * ∑ a : SrcIdx N, ∑ b : TgtIdx M, Pstar a b * ((Khat a b - K a b) / K a b)
        ≤ ε * (Δ / k_min) := mul_le_mul_of_nonneg_left hsum_le hε.le
      _ = (ε / k_min) * Δ := by ring
  linarith [hsupK, hle_hat, hmul]

/-- **Kernel perturbation Lipschitz bound (`main.tex:1263-1267`)** in entrywise `ℓ_∞` norm:
for any `IsCommProtocol E` and kernels `K, K̂ ≥ k_min > 0` with `∀ a b, |K̂ a b - K a b| ≤ Δ`,
`|φ(K̂) - φ(K)| ≤ (ε / k_min) * Δ`. -/
theorem optSampleDualObj_sub_le_of_entry_le {I J : ℕ} {N : Fin I → ℕ} {M : Fin J → ℕ}
    {ε k_min Δ : ℝ} (hε : 0 < ε) (hkmin : 0 < k_min)
    {E : Fin I → Fin J → ℝ} (hE : IsCommProtocol E)
    (hN : ∀ i, 0 < N i) (hM : ∀ j, 0 < M j)
    {K Khat : Matrix (SrcIdx N) (TgtIdx M) ℝ}
    (hK : ∀ a b, k_min ≤ K a b) (hKhat : ∀ a b, k_min ≤ Khat a b)
    (hΔ : ∀ a b, |Khat a b - K a b| ≤ Δ) :
    |optSampleDualObj ε Khat E - optSampleDualObj ε K E| ≤ (ε / k_min) * Δ := by
  rw [abs_le]
  refine ⟨?_, ?_⟩
  · have h1 := optSampleDualObj_sub_le_one_sided hε hkmin hE hN hM hK hKhat hΔ
    linarith
  · have h2 := optSampleDualObj_sub_le_one_sided hε hkmin hE hN hM hKhat hK
      (fun a b ↦ by rw [abs_sub_comm]; exact hΔ a b)
    linarith

/-- **Kernel perturbation Lipschitz bound (`main.tex:1266`)** in Frobenius norm:
for any `IsCommProtocol E` and kernels `K, K̂ ≥ k_min > 0`,
`|φ(K̂) - φ(K)| ≤ (ε / k_min) * ‖K̂ - K‖_F`. -/
theorem optSampleDualObj_lipschitz_in_kernel {I J : ℕ} {N : Fin I → ℕ} {M : Fin J → ℕ}
    {ε k_min : ℝ} (hε : 0 < ε) (hkmin : 0 < k_min)
    {E : Fin I → Fin J → ℝ} (hE : IsCommProtocol E)
    (hN : ∀ i, 0 < N i) (hM : ∀ j, 0 < M j)
    {K Khat : Matrix (SrcIdx N) (TgtIdx M) ℝ}
    (hK : ∀ a b, k_min ≤ K a b) (hKhat : ∀ a b, k_min ≤ Khat a b) :
    |optSampleDualObj ε Khat E - optSampleDualObj ε K E| ≤
      (ε / k_min) * frobeniusNorm (K - Khat) :=
  optSampleDualObj_sub_le_of_entry_le hε hkmin hE hN hM hK hKhat fun a b ↦ by
    rw [abs_sub_comm]
    exact abs_entry_le_frobeniusNorm (K - Khat) a b

/-- Exact 1-sample formula `φ(k) = -ε log k - ε` for `I = J = 1`, `N₀ = M₀ = 1`, `E₀₀ = 1`, `k > 0`.
This shows that `φ(K)` has unbounded derivative `-ε / k` as `k → 0⁺`, confirming that a positive
lower bound `k_min > 0` on `K` and `K̂` is necessary for the Lipschitz inequality in
`main.tex:1266`. -/
theorem optSampleDualObj_one_eq_neg_log {ε k : ℝ} (hε : 0 < ε) (hk : 0 < k) :
    let N : Fin 1 → ℕ := fun _ ↦ 1
    let M : Fin 1 → ℕ := fun _ ↦ 1
    let E : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 1
    let K : Matrix (SrcIdx N) (TgtIdx M) ℝ := Matrix.of fun _ _ ↦ k
    optSampleDualObj ε K E = -ε * Real.log k - ε := by
  intro N M E K
  let a0 : SrcIdx N := ⟨0, ⟨0, by norm_num⟩⟩
  let b0 : TgtIdx M := ⟨0, ⟨0, by norm_num⟩⟩
  let ustar : SrcIdx N → ℝ := fun _ ↦ -ε * Real.log k
  let vstar : TgtIdx M → ℝ := fun _ ↦ 0
  have heval : ∀ (u : SrcIdx N → ℝ) (v : TgtIdx M → ℝ),
      sampleDualObj ε K E u v = u a0 + v b0 - ε * Real.exp ((u a0 + v b0) / ε) * k := by
    intro u v
    simp only [sampleDualObj_eq_sum, localSampleObj_eq_sum, Fin.sum_univ_one, E, K,
      Matrix.of_apply, N, M]
    norm_num
    rfl
  have hval_star : sampleDualObj ε K E ustar vstar = -ε * Real.log k - ε := by
    rw [heval]
    simp only [ustar, vstar, add_zero]
    have hdiv : (-ε * Real.log k) / ε = -Real.log k := by field_simp [hε.ne']
    rw [hdiv, Real.exp_neg, Real.exp_log hk]
    field_simp [hk.ne']
  have hle : ∀ (u : SrcIdx N → ℝ) (v : TgtIdx M → ℝ),
      sampleDualObj ε K E u v ≤ -ε * Real.log k - ε := by
    intro u v
    rw [heval]
    set s : ℝ := (u a0 + v b0) / ε + Real.log k
    have hexp_s : Real.exp ((u a0 + v b0) / ε) * k = Real.exp s := by
      dsimp only [s]
      rw [Real.exp_add, Real.exp_log hk]
    have h1 : s + 1 ≤ Real.exp s := Real.add_one_le_exp s
    have h2 : ε * (s + 1) ≤ ε * Real.exp s := mul_le_mul_of_nonneg_left h1 hε.le
    have h3 : ε * s = u a0 + v b0 + ε * Real.log k := by
      dsimp only [s]
      field_simp [hε.ne']
    rw [mul_assoc, hexp_s]
    linarith
  rw [optSampleDualObj_eq_sSup]
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨-ε * Real.log k - ε, ustar, vstar, hval_star⟩ ?_
    rintro r ⟨u, v, rfl⟩
    exact hle u v
  · refine le_csSup ?_ ⟨ustar, vstar, hval_star⟩
    refine ⟨-ε * Real.log k - ε, ?_⟩
    rintro r ⟨u, v, rfl⟩
    exact hle u v

/-! ### Non-vacuity witness for Lemma 1 -/

/-- Non-degenerate 2-source, 2-target agent witness satisfying every hypothesis of Lemma 1
(`le_algorithm_error`) with an explicitly constructed compact box and non-constant kernel. -/
theorem le_algorithm_error_nonvacuity :
    let N : Fin 2 → ℕ := fun _ ↦ 1
    let M : Fin 2 → ℕ := fun _ ↦ 1
    let E : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1 / 4
    let K : Matrix (SrcIdx N) (TgtIdx M) ℝ :=
      Matrix.of fun a b ↦ if a.1 = b.1 then 1 else 1 / 2
    ∃ (B₀ R₀ R : ℝ) (zstar : DualSpace N M),
      0 < B₀ ∧ 0 < R ∧
      K ⟨0, ⟨0, by norm_num⟩⟩ ⟨0, ⟨0, by norm_num⟩⟩ ≠
        K ⟨0, ⟨0, by norm_num⟩⟩ ⟨1, ⟨0, by norm_num⟩⟩ ∧
      zstar ∈ dualBox B₀ ∧
      (∀ z : DualSpace N M, dualObj 1 K E z ≤ dualObj 1 K E zstar) ∧
      let η : ℕ → ℝ := fun _ ↦ 1 / (1 * (Real.sqrt 4 + 1))
      ∑ ξs : Fin 4 → MRBCDStep 2 2 1,
          mrbcdTrajWeight (by norm_num) (by norm_num) E ξs *
            |dualObj 1 K E (mrbcdAvg (dualBoxProj B₀) η 1 K 0 ξs) - dualObj 1 K E zstar| ≤
        ((2 * 2 : ℕ) : ℝ) * ((Real.sqrt 4 + 1) * R₀ ^ 2 + Real.sqrt 4 * R ^ 2) / 4 := by
  intro N M E K
  have hE : IsCommProtocol E := by
    refine ⟨fun _ _ ↦ by norm_num, ?_⟩
    simp [E]
    norm_num
  have hN : ∀ i : Fin 2, 0 < N i := fun _ ↦ by norm_num [N]
  have hM : ∀ j : Fin 2, 0 < M j := fun _ ↦ by norm_num [M]
  have hK_lo : ∀ a b, (1 / 2 : ℝ) ≤ K a b := fun a b ↦ by
    simp only [K, Matrix.of_apply]
    split_ifs <;> norm_num
  have hK_hi : ∀ a b, K a b ≤ 1 := fun a b ↦ by
    simp only [K, Matrix.of_apply]
    split_ifs <;> norm_num
  obtain ⟨zstar, hzstar_box, hzstar_opt, _⟩ :=
    exists_optSampleDualObj_in_dualBox (I := 2) (J := 2) (by norm_num) (by norm_num)
      zero_lt_one (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (0 : ℝ) < 1 / 2)
      hE (fun _ _ ↦ le_rfl) hN hM hK_lo hK_hi
  let B₀ : ℝ := 1 * (|Real.log ((1 / 4 : ℝ) * (1 / 2))| + |Real.log ((1 : ℝ) / (1 / 4) ^ 2)|)
  have hB₀_pos : 0 < B₀ := by
    have hlog_pos : 0 < Real.log ((1 : ℝ) / (1 / 4) ^ 2) := Real.log_pos (by norm_num)
    have h1 : 0 ≤ |Real.log ((1 / 4 : ℝ) * (1 / 2))| := abs_nonneg _
    have h2 : 0 < |Real.log ((1 : ℝ) / (1 / 4) ^ 2)| := abs_pos.mpr hlog_pos.ne'
    dsimp only [B₀]
    linarith
  let R : ℝ := Real.sqrt 2 * (1 + Real.exp (2 * B₀ / 1) * 1)
  have hR_pos : 0 < R := by positivity
  have hKne : K ⟨0, ⟨0, by norm_num⟩⟩ ⟨0, ⟨0, by norm_num⟩⟩ ≠
      K ⟨0, ⟨0, by norm_num⟩⟩ ⟨1, ⟨0, by norm_num⟩⟩ := by
    simp [K]
  have hbound := le_algorithm_error (I := 2) (J := 2) (L := 1) (t := 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    zero_lt_one (fun a b ↦ by linarith [hK_lo a b]) hE
    (convex_dualBox B₀) (isPythagoreanProjection_dualBoxProj hB₀_pos.le)
    (zero_mem_dualBox hB₀_pos.le) hzstar_box
    (fun z _ ↦ hzstar_opt z)
    (R₀ := ‖(0 : DualSpace N M) - zstar‖) (R := R) (L_F := 1) le_rfl zero_le_one
    (fun z hz ξ ↦ norm_mrbcdStochGrad_le_on_dualBox hN hM zero_lt_one
      (fun a b ↦ by linarith [hK_lo a b]) hK_hi hz ξ)
  refine ⟨B₀, ‖(0 : DualSpace N M) - zstar‖, R, zstar, hB₀_pos, hR_pos, hKne, hzstar_box,
    hzstar_opt, ?_⟩
  simpa using hbound

end

end

end Papers.arxiv_2301_12065
