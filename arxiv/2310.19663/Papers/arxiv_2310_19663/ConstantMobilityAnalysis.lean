module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dianming Hou, Zhonghua Qiao, Lili Ju, "A
   linear doubly stabilized Crank-Nicolson scheme for the Allen-Cahn equation with a general
   mobility", arXiv:2310.19663 (v1), https://arxiv.org/abs/2310.19663. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteDifference.NeumannLaplacian2D.Basic
public import Papers.arxiv_2310_19663.ContinuousModel
public import Papers.arxiv_2310_19663.ContinuousMBP
public import Papers.arxiv_2310_19663.EnergyAndTruncation
public import Papers.arxiv_2310_19663.SchemeAndMBP

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Discrete $H^1$ Error Estimate and Energy Stability for Constant Mobility

Fully discrete $H^1_h$ error estimates and discrete free-energy stability for the linear doubly
stabilized Crank–Nicolson scheme applied to the 2D Allen–Cahn equation with constant mobility
$M(\phi) \equiv 1$ on non-uniform temporal partitions:

1. **Discrete $H^1_h$ error estimate** (Theorem 3.1):
   - `Papers.arxiv_2310_19663.constantMobility_H1_error_estimate` and
     `Papers.arxiv_2310_19663.constantMobility_H1_error_estimate_le`: for each fixed $S_2$,
     constants $C_1, C_2 \ge 0$ (depending on the exact solution, PDE parameters, $S_1$, and $S_2$,
     and independent of the temporal partition `(N, pt)` and any spatial mesh size $M$ satisfying
     $(S_1/4 + \varepsilon^2 / h^2)^2 \le S_2$) such that
     $$\varepsilon^2 \|\nabla_h e^{n+1}\|_h^2 + S_1 \|e^{n+1}\|_h^2
       \le C_1 \exp(C_2 T) (\tau^4 + h^4)$$
     for all steps $n$ (and all nodes $0 \le n \le N$).
   - `Papers.arxiv_2310_19663.constantMobility_H1_error_estimate_of_mesh` and
     `Papers.arxiv_2310_19663.constantMobility_H1_error_estimate_of_mesh_le`: fixed-mesh
     corollaries (quantifying uniformly over all temporal partitions `(N, pt)` and CN trajectories
     inside `∃ C₁ C₂`).
2. **Discrete energy stability** (Theorem 3.2):
   - `Papers.arxiv_2310_19663.constantMobility_energy_stability`,
     `Papers.arxiv_2310_19663.constantMobility_energy_stability_le`,
     `Papers.arxiv_2310_19663.constantMobility_energy_stability_of_mesh`, and
     `Papers.arxiv_2310_19663.constantMobility_energy_stability_of_mesh_le`:
     $$E_h(\Phi^{n+1}) - E_h(\Phi^n) \le C \tau_{n+1} (h^4 + \tau^2), \qquad
       E_h(\Phi^{n+1}) \le E_h(\Phi^0) + C T (h^4 + \tau^2).$$
3. **Non-vacuity witness**:
   - `Papers.arxiv_2310_19663.constantMobility_analysis_witness`: joint instantiation on the
     non-constant exact solution `exactSolConst` on a $2 \times 2$ spatial grid, with uniform
     constants `C₁, C₂, C` across all temporal partitions `(N, pt)` and concrete instantiation on a
     strictly non-uniform 3-step temporal partition.

## Source correspondence

- `CN-AC-older-version.tex` (`arXiv:2310.19663v1`):
  - Section 3.1, Theorem 3.1, Equations (3.1)–(3.12): error equations for
    $e^{n+1/2}$ and $e^{n+1}$, discrete $L^2_h$ and $H^1_h$ inner-product estimates, and discrete
    Grönwall bound.
  - Section 3.1, Theorem 3.2, Equations (3.13)–(3.22): discrete free-energy
    increment estimate and uniform bound over non-uniform temporal partitions.

## Formalization Notes

See `README.md#formalization-notes` (`arXiv:2310.19663v1`): Item 1 (`HasSection3Regularity`
mixed regularity $\partial_t^2 \Delta \phi \in L^\infty$) and Item 2 (dependence of $C_1, C$ on the
stabilization parameter $S_2$).
-/

@[expose] public section

namespace Papers.arxiv_2310_19663

open scoped BigOperators

/-! ### 1. Algebraic, Time-Partition, and Grid-Increment Helpers -/

private lemma sq_sum_three_le (a₁ a₂ a₃ : ℝ) :
    (a₁ + a₂ + a₃) ^ 2 ≤ 3 * (a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2) := by
  nlinarith [sq_nonneg (a₁ - a₂), sq_nonneg (a₁ - a₃), sq_nonneg (a₂ - a₃)]

private lemma sq_sum_four_le (a₁ a₂ a₃ a₄ : ℝ) :
    (a₁ + a₂ + a₃ + a₄) ^ 2 ≤ 4 * (a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2 + a₄ ^ 2) := by
  nlinarith [sq_nonneg (a₁ - a₂), sq_nonneg (a₁ - a₃), sq_nonneg (a₁ - a₄),
    sq_nonneg (a₂ - a₃), sq_nonneg (a₂ - a₄), sq_nonneg (a₃ - a₄)]

private lemma sq_sum_six_le (a₁ a₂ a₃ a₄ a₅ a₆ : ℝ) :
    (a₁ + a₂ + a₃ + a₄ + a₅ + a₆) ^ 2 ≤
      6 * (a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2 + a₄ ^ 2 + a₅ ^ 2 + a₆ ^ 2) := by
  nlinarith [sq_nonneg (a₁ - a₂), sq_nonneg (a₁ - a₃), sq_nonneg (a₁ - a₄), sq_nonneg (a₁ - a₅),
    sq_nonneg (a₁ - a₆), sq_nonneg (a₂ - a₃), sq_nonneg (a₂ - a₄), sq_nonneg (a₂ - a₅),
    sq_nonneg (a₂ - a₆), sq_nonneg (a₃ - a₄), sq_nonneg (a₃ - a₅), sq_nonneg (a₃ - a₆),
    sq_nonneg (a₄ - a₅), sq_nonneg (a₄ - a₆), sq_nonneg (a₅ - a₆)]

private lemma young_two_mul_le {τ : ℝ} (hτ : 0 < τ) (a b : ℝ) :
    a * (2 * b) ≤ (τ / 2) * a ^ 2 + (2 / τ) * b ^ 2 := by
  have hid : 2 * τ * ((τ / 2) * a ^ 2 + (2 / τ) * b ^ 2 - a * (2 * b)) = (τ * a - 2 * b) ^ 2 := by
    field_simp [hτ.ne']; ring
  nlinarith [sq_nonneg (τ * a - 2 * b)]

private lemma young_four_tau_le {τ : ℝ} (hτ : 0 < τ) (a b : ℝ) :
    a * b ≤ τ * a ^ 2 + (1 / (4 * τ)) * b ^ 2 := by
  have hid : 4 * τ * (τ * a ^ 2 + (1 / (4 * τ)) * b ^ 2 - a * b) = (2 * τ * a - b) ^ 2 := by
    field_simp [hτ.ne']; ring
  nlinarith [sq_nonneg (2 * τ * a - b)]

private lemma sq_doubleWellDeriv_sub_le {a b : ℝ}
    (ha : a ∈ Set.Icc (-1 : ℝ) 1) (hb : b ∈ Set.Icc (-1 : ℝ) 1) :
    (doubleWellDeriv a - doubleWellDeriv b) ^ 2 ≤ 4 * (a - b) ^ 2 := by
  calc (doubleWellDeriv a - doubleWellDeriv b) ^ 2
      = |doubleWellDeriv a - doubleWellDeriv b| ^ 2 := (sq_abs _).symm
    _ ≤ (2 * |a - b|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (abs_doubleWellDeriv_sub_le ha hb) 2
    _ = 4 * (a - b) ^ 2 := by rw [mul_pow, sq_abs]; norm_num

private lemma cellNormSq_le_domainArea_mul_sq (LΩ : ℝ) {M : ℕ} (hM : 0 < M)
    (U : Fin M × Fin M → ℝ) {B : ℝ} (hB : 0 ≤ B) (hU : ∀ p, |U p| ≤ B) :
    NumericalAnalysis.cellNormSq M (LΩ / (M : ℝ)) U ≤ LΩ ^ 2 * B ^ 2 := by
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  have harea : ((M : ℝ) * (LΩ / (M : ℝ))) ^ 2 = LΩ ^ 2 := by field_simp
  have hlinf : NumericalAnalysis.gridLinftyNorm U ≤ B :=
    (NumericalAnalysis.gridLinftyNorm_le_iff hB).2 hU
  have hsq : NumericalAnalysis.gridLinftyNorm U ^ 2 ≤ B ^ 2 :=
    pow_le_pow_left₀ (NumericalAnalysis.gridLinftyNorm_nonneg U) hlinf 2
  calc NumericalAnalysis.cellNormSq M (LΩ / (M : ℝ)) U
      ≤ ((M : ℝ) * (LΩ / (M : ℝ))) ^ 2 * NumericalAnalysis.gridLinftyNorm U ^ 2 :=
        NumericalAnalysis.cellNormSq_le_area_mul_gridLinftyNorm_sq M (LΩ / (M : ℝ)) U
    _ ≤ LΩ ^ 2 * B ^ 2 := by
        rw [harea]; exact mul_le_mul_of_nonneg_left hsq (sq_nonneg LΩ)

private lemma cellInner_neumannLaplacian_half_add_sub (M : ℕ) (h : ℝ)
    (U V : Fin M × Fin M → ℝ) :
    NumericalAnalysis.cellInner M h
        (NumericalAnalysis.neumannLaplacian2DApply M h ((1 / 2 : ℝ) • (U + V))) (U - V) =
      -(1 / 2 : ℝ) * (NumericalAnalysis.gradNormSq M h U -
        NumericalAnalysis.gradNormSq M h V) := by
  rw [NumericalAnalysis.neumannLaplacian2DApply_smul,
    NumericalAnalysis.neumannLaplacian2DApply_add, NumericalAnalysis.cellInner_smul_left,
    NumericalAnalysis.cellInner_add_left, NumericalAnalysis.cellInner_sub_right,
    NumericalAnalysis.cellInner_sub_right,
    NumericalAnalysis.cellInner_neumannLaplacian2DApply_self,
    NumericalAnalysis.cellInner_neumannLaplacian2DApply_self,
    NumericalAnalysis.cellInner_neumannLaplacian2DApply_comm M h V U,
    NumericalAnalysis.cellInner_comm M h V
      (NumericalAnalysis.neumannLaplacian2DApply M h U)]
  ring

private lemma cellInner_const_mul_sub_two_smul (M : ℕ) (h c : ℝ) (U V : Fin M × Fin M → ℝ) :
    NumericalAnalysis.cellInner M h (fun p ↦ c * (U p - V p)) ((2 : ℝ) • (U - V)) =
      (2 * c) * NumericalAnalysis.cellNormSq M h (U - V) := by
  have hsum : (∑ p : Fin M × Fin M, c * (U p - V p) * ((2 : ℝ) • (U - V)) p) =
      (2 * c) * ∑ p : Fin M × Fin M, (U - V) p ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
  rw [NumericalAnalysis.cellInner_apply, NumericalAnalysis.cellNormSq_apply, hsum]; ring

private lemma cellInner_avg_sub_two_smul (M : ℕ) (h S₁ : ℝ) (U V : Fin M × Fin M → ℝ) :
    NumericalAnalysis.cellInner M h (fun p ↦ S₁ * ((U p + V p) / 2)) ((2 : ℝ) • (U - V)) =
      S₁ * (NumericalAnalysis.cellNormSq M h U - NumericalAnalysis.cellNormSq M h V) := by
  have hsum : (∑ p : Fin M × Fin M, S₁ * ((U p + V p) / 2) * ((2 : ℝ) • (U - V)) p) =
      S₁ * ((∑ p : Fin M × Fin M, U p ^ 2) - ∑ p : Fin M × Fin M, V p ^ 2) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
  rw [NumericalAnalysis.cellInner_apply, NumericalAnalysis.cellNormSq_apply,
    NumericalAnalysis.cellNormSq_apply, hsum]; ring

private lemma young_cellInner_two_smul_le (M : ℕ) (h : ℝ) {τ : ℝ} (hτ : 0 < τ)
    (R D : Fin M × Fin M → ℝ) :
    NumericalAnalysis.cellInner M h R ((2 : ℝ) • D) ≤
      (τ / 2) * NumericalAnalysis.cellNormSq M h R +
        (2 / τ) * NumericalAnalysis.cellNormSq M h D := by
  rw [NumericalAnalysis.cellInner_apply, NumericalAnalysis.cellNormSq_apply,
    NumericalAnalysis.cellNormSq_apply]
  have hsum : (∑ p : Fin M × Fin M, R p * ((2 : ℝ) • D) p) ≤
      ∑ p : Fin M × Fin M, ((τ / 2) * R p ^ 2 + (2 / τ) * D p ^ 2) :=
    Finset.sum_le_sum fun p _ ↦ by
      simp only [Pi.smul_apply, smul_eq_mul]; exact young_two_mul_le hτ (R p) (D p)
  have hmul := mul_le_mul_of_nonneg_left hsum (sq_nonneg h)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, mul_add,
    mul_left_comm (h ^ 2) (τ / 2), mul_left_comm (h ^ 2) (2 / τ)] at hmul
  exact hmul

private lemma young_cellInner_tau_smul_le (M : ℕ) (h τ : ℝ) (R E : Fin M × Fin M → ℝ) :
    NumericalAnalysis.cellInner M h R (τ • E) ≤
      (1 / 2 : ℝ) * (τ ^ 2 * NumericalAnalysis.cellNormSq M h R) +
        (1 / 2 : ℝ) * NumericalAnalysis.cellNormSq M h E := by
  rw [NumericalAnalysis.cellInner_apply, NumericalAnalysis.cellNormSq_apply,
    NumericalAnalysis.cellNormSq_apply]
  have hsum : (∑ p : Fin M × Fin M, R p * (τ • E) p) ≤
      ∑ p : Fin M × Fin M, ((1 / 2 : ℝ) * (τ ^ 2 * R p ^ 2) + (1 / 2 : ℝ) * E p ^ 2) :=
    Finset.sum_le_sum fun p _ ↦ by
      simp only [Pi.smul_apply, smul_eq_mul]; nlinarith [sq_nonneg (τ * R p - E p)]
  have hmul := mul_le_mul_of_nonneg_left hsum (sq_nonneg h)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, mul_add,
    mul_left_comm (h ^ 2) (1 / 2), mul_left_comm (h ^ 2) (τ ^ 2),
    mul_left_comm (h ^ 2) (1 / 2)] at hmul
  exact hmul

private lemma young_cellInner_four_tau_le (M : ℕ) (h : ℝ) {τ : ℝ} (hτ : 0 < τ)
    (U D : Fin M × Fin M → ℝ) :
    NumericalAnalysis.cellInner M h U D ≤
      τ * NumericalAnalysis.cellNormSq M h U +
        (1 / (4 * τ)) * NumericalAnalysis.cellNormSq M h D := by
  rw [NumericalAnalysis.cellInner_apply, NumericalAnalysis.cellNormSq_apply,
    NumericalAnalysis.cellNormSq_apply]
  have hsum : (∑ p : Fin M × Fin M, U p * D p) ≤
      τ * ∑ p : Fin M × Fin M, U p ^ 2 + (1 / (4 * τ)) * ∑ p : Fin M × Fin M, D p ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun p _ ↦ young_four_tau_le hτ (U p) (D p)
  have hmul := mul_le_mul_of_nonneg_left hsum (sq_nonneg h)
  linarith [hmul, show h ^ 2 * (τ * ∑ p : Fin M × Fin M, U p ^ 2 +
      (1 / (4 * τ)) * ∑ p : Fin M × Fin M, D p ^ 2) =
    τ * (h ^ 2 * ∑ p : Fin M × Fin M, U p ^ 2) +
      (1 / (4 * τ)) * (h ^ 2 * ∑ p : Fin M × Fin M, D p ^ 2) by ring]

private lemma timePartition_step_le_terminal {T : ℝ} {N : ℕ}
    (pt : TimePartition T N) (n : Fin N) : pt.step n ≤ T := by
  rw [TimePartition.step_def]
  linarith [pt.nonneg n.castSucc, pt.le_terminal n.succ]

private lemma timePartition_maxStep_le_terminal {T : ℝ} (hT : 0 ≤ T) {N : ℕ}
    (pt : TimePartition T N) : pt.maxStep ≤ T :=
  pt.maxStep_le hT fun n ↦ timePartition_step_le_terminal pt n

private lemma maxStep_pow_four_add_le {T : ℝ} (hT : 0 ≤ T) {N : ℕ}
    (pt : TimePartition T N) (h : ℝ) :
    pt.maxStep ^ 4 + h ^ 4 ≤ max 1 (T ^ 2) * (h ^ 4 + pt.maxStep ^ 2) := by
  have hmax2 : pt.maxStep ^ 2 ≤ T ^ 2 :=
    pow_le_pow_left₀ pt.maxStep_nonneg (timePartition_maxStep_le_terminal hT pt) 2
  have hm4 : pt.maxStep ^ 4 ≤ max 1 (T ^ 2) * pt.maxStep ^ 2 := by
    calc pt.maxStep ^ 4 = pt.maxStep ^ 2 * pt.maxStep ^ 2 := by ring
      _ ≤ T ^ 2 * pt.maxStep ^ 2 := mul_le_mul_of_nonneg_right hmax2 (sq_nonneg _)
      _ ≤ max 1 (T ^ 2) * pt.maxStep ^ 2 :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)
  have hh4 : h ^ 4 ≤ max 1 (T ^ 2) * h ^ 4 :=
    le_mul_of_one_le_left (by positivity) (le_max_left _ _)
  linarith

private lemma cellNormSq_add_sub_le (M : ℕ) (h : ℝ) (U V W : Fin M × Fin M → ℝ) :
    NumericalAnalysis.cellNormSq M h (fun p ↦ U p + V p - W p) ≤
      3 * NumericalAnalysis.cellNormSq M h U + 3 * NumericalAnalysis.cellNormSq M h V +
        3 * NumericalAnalysis.cellNormSq M h W := by
  simp only [NumericalAnalysis.cellNormSq_apply]
  have hs : (∑ p : Fin M × Fin M, (U p + V p - W p) ^ 2) ≤
      ∑ p : Fin M × Fin M, 3 * (U p ^ 2 + V p ^ 2 + W p ^ 2) :=
    Finset.sum_le_sum fun p _ ↦ by
      rw [sub_eq_add_neg]
      linarith [sq_sum_three_le (U p) (V p) (-W p), show (-W p) ^ 2 = W p ^ 2 by ring]
  have hmul := mul_le_mul_of_nonneg_left hs (sq_nonneg h)
  simp only [← Finset.mul_sum, Finset.sum_add_distrib] at hmul ⊢
  linarith [hmul]

private lemma cellNormSq_half_add_sub_le (M : ℕ) (h : ℝ) (U V M₀ W : Fin M × Fin M → ℝ) :
    NumericalAnalysis.cellNormSq M h (fun p ↦ (U p + V p) / 2 + M₀ p - W p) ≤
      NumericalAnalysis.cellNormSq M h U + NumericalAnalysis.cellNormSq M h V +
        4 * NumericalAnalysis.cellNormSq M h M₀ + 4 * NumericalAnalysis.cellNormSq M h W := by
  simp only [NumericalAnalysis.cellNormSq_apply]
  have hs : (∑ p : Fin M × Fin M, ((U p + V p) / 2 + M₀ p - W p) ^ 2) ≤
      ∑ p : Fin M × Fin M, (U p ^ 2 + V p ^ 2 + 4 * M₀ p ^ 2 + 4 * W p ^ 2) :=
    Finset.sum_le_sum fun p _ ↦ by
      rw [show (U p + V p) / 2 + M₀ p - W p = U p / 2 + V p / 2 + M₀ p + -W p by ring]
      linarith [sq_sum_four_le (U p / 2) (V p / 2) (M₀ p) (-W p),
        show (U p / 2) ^ 2 = U p ^ 2 / 4 by ring, show (V p / 2) ^ 2 = V p ^ 2 / 4 by ring,
        show (-W p) ^ 2 = W p ^ 2 by ring]
  have hmul := mul_le_mul_of_nonneg_left hs (sq_nonneg h)
  simp only [← Finset.mul_sum, Finset.sum_add_distrib] at hmul ⊢
  linarith [hmul]

private lemma sum_weighted_step_le_total {T : ℝ} (C : ℝ) (hC : 0 ≤ C) {N : ℕ}
    (pt : TimePartition T N) (m : ℕ) (hm : m ≤ N) :
    ∑ k ∈ Finset.range m, (if hk : k < N then C * pt.step ⟨k, hk⟩ else 0) ≤ C * T := by
  let g : ℕ → ℝ := fun k ↦ if hk : k < N then C * pt.step ⟨k, hk⟩ else 0
  have hg_nn : ∀ k ∈ Finset.range N, 0 ≤ g k := fun k hk ↦ by
    have hkN : k < N := Finset.mem_range.1 hk
    dsimp only [g]; rw [dite_eq_left hkN]
    exact mul_nonneg hC (pt.step_pos ⟨k, hkN⟩).le
  have hsub := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hm) fun k hk _ ↦ hg_nn k hk
  have hsum_N : ∑ k ∈ Finset.range N, g k = C * T := by
    rw [← Fin.sum_univ_eq_sum_range]
    have hcongr : ∑ k : Fin N, g k.1 = ∑ k : Fin N, C * pt.step k :=
      Finset.sum_congr rfl fun k _ ↦ by dsimp only [g]; rw [dite_eq_left k.isLt]
    rw [hcongr, ← Finset.mul_sum, pt.sum_steps_eq]
  exact hsub.trans_eq hsum_N

private lemma constantMobility_cn_mbp {LΩ T ε S₁ S₂ : ℝ} {M N : ℕ}
    (pt : TimePartition T N) (hLΩ : 0 < LΩ) (hM : 0 < M)
    (hS₁ : 2 ≤ S₁) (hS₂ : (S₁ / 4 + ε ^ 2 / (LΩ / (M : ℝ)) ^ 2) ^ 2 ≤ S₂)
    {Φ Φhalf : ℕ → Fin M × Fin M → ℝ}
    (hΦ0 : NumericalAnalysis.gridLinftyNorm (Φ 0) ≤ 1)
    (htraj : IsCNTrajectory LΩ T ε M (fun _ ↦ 1) S₁ S₂ pt Φ Φhalf) :
    (∀ n ≤ N, NumericalAnalysis.gridLinftyNorm (Φ n) ≤ 1) ∧
      (∀ n : Fin N, NumericalAnalysis.gridLinftyNorm (Φhalf n.1) ≤ 1) := by
  have hS₁_quad : ∀ ρ ∈ Set.Icc (-1 : ℝ) 1,
      derivWithin (fun _ : ℝ ↦ (1 : ℝ)) (Set.Icc (-1 : ℝ) 1) ρ * doubleWellDeriv ρ +
        (1 : ℝ) * doubleWellSecondDeriv ρ ≤ S₁ := fun ρ hρ ↦ by
    have hd : derivWithin (fun _ : ℝ ↦ (1 : ℝ)) (Set.Icc (-1 : ℝ) 1) ρ = 0 :=
      (hasDerivWithinAt_const ρ (Set.Icc (-1 : ℝ) 1) (1 : ℝ)).derivWithin
        (uniqueDiffOn_Icc (by norm_num : (-1 : ℝ) < 1) ρ hρ)
    rw [hd, zero_mul, zero_add, one_mul, doubleWellSecondDeriv_def]
    nlinarith [hρ.1, hρ.2, hS₁]
  exact cn_mbp_unconditional (L := 1) pt hLΩ hM contDiffOn_const (fun _ _ ↦ zero_le_one)
    hS₁_quad (fun _ _ ↦ le_rfl) (by simpa only [one_mul] using hS₂) hΦ0 htraj

private lemma abs_exactGrid_sub_le {LΩ T ε : ℝ} {mob : ℝ → ℝ} {φ : ℝ × ℝ × ℝ → ℝ}
    (hφ : IsAllenCahnSolution LΩ T ε mob φ) {Mt1 : ℝ}
    (hMt1 : ∀ x ∈ Set.Icc 0 LΩ, ∀ y ∈ Set.Icc 0 LΩ, ∀ t ∈ Set.Icc 0 T,
      |derivWithin (fun s ↦ φ (x, y, s)) (Set.Icc 0 T) t| ≤ Mt1)
    (M : ℕ) {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Set.Icc 0 T) (ht₂ : t₂ ∈ Set.Icc 0 T) (p : Fin M × Fin M) :
    |exactGrid M (LΩ / (M : ℝ)) φ t₂ p - exactGrid M (LΩ / (M : ℝ)) φ t₁ p| ≤ Mt1 * |t₂ - t₁| := by
  set h : ℝ := LΩ / (M : ℝ)
  set x := NumericalAnalysis.neumannCellCoord h p.1
  set y := NumericalAnalysis.neumannCellCoord h p.2
  have hx := Set.Ioo_subset_Icc_self (NumericalAnalysis.neumannCellCoord_mem_Ioo hφ.LΩ_pos p.1)
  have hy := Set.Ioo_subset_Icc_self (NumericalAnalysis.neumannCellCoord_mem_Ioo hφ.LΩ_pos p.2)
  have hdiff : DifferentiableOn ℝ (fun s ↦ φ (x, y, s)) (Set.Icc 0 T) :=
    (hφ.contDiff.comp (f := fun s : ℝ ↦ (x, y, s)) (by fun_prop)
      fun s hs ↦ ⟨hx, hy, hs⟩).differentiableOn (by norm_num)
  have hbd : ∀ s ∈ Set.Icc 0 T, ‖derivWithin (fun r ↦ φ (x, y, r)) (Set.Icc 0 T) s‖ ≤ Mt1 :=
    fun s hs ↦ by rw [Real.norm_eq_abs]; exact hMt1 x hx y hy s hs
  rw [exactGrid_apply, exactGrid_apply]
  simpa only [Real.norm_eq_abs, mul_comm] using
    Convex.norm_image_sub_le_of_norm_derivWithin_le hdiff hbd (convex_Icc (0 : ℝ) T) ht₁ ht₂

private lemma cellNormSq_exactGrid_sub_le {LΩ T ε : ℝ} {mob : ℝ → ℝ} {φ : ℝ × ℝ × ℝ → ℝ}
    (hφ : IsAllenCahnSolution LΩ T ε mob φ) {Mt1 : ℝ} (hMt1_nn : 0 ≤ Mt1)
    (hMt1 : ∀ x ∈ Set.Icc 0 LΩ, ∀ y ∈ Set.Icc 0 LΩ, ∀ t ∈ Set.Icc 0 T,
      |derivWithin (fun s ↦ φ (x, y, s)) (Set.Icc 0 T) t| ≤ Mt1)
    {M : ℕ} (hM : 0 < M) {t₁ t₂ c : ℝ} (ht₁ : t₁ ∈ Set.Icc 0 T) (ht₂ : t₂ ∈ Set.Icc 0 T)
    (hc : 0 ≤ c) (hdt : |t₂ - t₁| ≤ c) :
    let h : ℝ := LΩ / (M : ℝ)
    NumericalAnalysis.cellNormSq M h (exactGrid M h φ t₂ - exactGrid M h φ t₁) ≤
      LΩ ^ 2 * Mt1 ^ 2 * c ^ 2 := by
  intro h
  refine (cellNormSq_le_domainArea_mul_sq LΩ hM (exactGrid M h φ t₂ - exactGrid M h φ t₁)
    (mul_nonneg hMt1_nn hc) fun p ↦ ?_).trans_eq (by ring)
  rw [Pi.sub_apply]
  exact (abs_exactGrid_sub_le hφ hMt1 M ht₁ ht₂ p).trans (mul_le_mul_of_nonneg_left hdt hMt1_nn)

private lemma abs_midpoint_sub_castSucc {T : ℝ} {N : ℕ} (pt : TimePartition T N) (n : Fin N) :
    |pt.midpoint n - pt.nodes n.castSucc| = pt.step n / 2 := by
  rw [TimePartition.midpoint_def, TimePartition.step_def,
    show (pt.nodes n.castSucc + pt.nodes n.succ) / 2 - pt.nodes n.castSucc =
      (pt.nodes n.succ - pt.nodes n.castSucc) / 2 by ring,
    abs_of_pos (half_pos (by rw [← TimePartition.step_def]; exact pt.step_pos n))]

private lemma abs_succ_sub_midpoint {T : ℝ} {N : ℕ} (pt : TimePartition T N) (n : Fin N) :
    |pt.nodes n.succ - pt.midpoint n| = pt.step n / 2 := by
  rw [TimePartition.midpoint_def, TimePartition.step_def,
    show pt.nodes n.succ - (pt.nodes n.castSucc + pt.nodes n.succ) / 2 =
      (pt.nodes n.succ - pt.nodes n.castSucc) / 2 by ring,
    abs_of_pos (half_pos (by rw [← TimePartition.step_def]; exact pt.step_pos n))]

private lemma cellNormSq_exactGrid_midpoint_avg_sub_le {LΩ T ε : ℝ} {mob : ℝ → ℝ}
    {φ : ℝ × ℝ × ℝ → ℝ} (hφ : IsAllenCahnSolution LΩ T ε mob φ) {Mt2 : ℝ} (hMt2_nn : 0 ≤ Mt2)
    (hMt2 : ∀ x ∈ Set.Icc 0 LΩ, ∀ y ∈ Set.Icc 0 LΩ, ∀ t ∈ Set.Icc 0 T,
      |iteratedDerivWithin 2 (fun s ↦ φ (x, y, s)) (Set.Icc 0 T) t| ≤ Mt2)
    {M N : ℕ} (hM : 0 < M) (pt : TimePartition T N) (n : Fin N) :
    let h : ℝ := LΩ / (M : ℝ)
    NumericalAnalysis.cellNormSq M h (fun p ↦
        (exactGrid M h φ (pt.nodes n.succ) p + exactGrid M h φ (pt.nodes n.castSucc) p) / 2 -
          exactGrid M h φ (pt.midpoint n) p) ≤
      (LΩ ^ 2 * Mt2 ^ 2 / 64) * pt.step n ^ 4 := by
  intro h
  have hbd := cellNormSq_le_domainArea_mul_sq LΩ hM
    (fun p ↦ (exactGrid M h φ (pt.nodes n.succ) p + exactGrid M h φ (pt.nodes n.castSucc) p) / 2 -
      exactGrid M h φ (pt.midpoint n) p) (B := (1 / 8 : ℝ) * Mt2 * pt.step n ^ 2)
    (mul_nonneg (mul_nonneg (by norm_num) hMt2_nn) (sq_nonneg _)) fun p ↦ by
    set x := NumericalAnalysis.neumannCellCoord h p.1
    set y := NumericalAnalysis.neumannCellCoord h p.2
    have hx := Set.Ioo_subset_Icc_self (NumericalAnalysis.neumannCellCoord_mem_Ioo hφ.LΩ_pos p.1)
    have hy := Set.Ioo_subset_Icc_self (NumericalAnalysis.neumannCellCoord_mem_Ioo hφ.LΩ_pos p.2)
    have hcd : ContDiffOn ℝ 2 (fun s ↦ φ (x, y, s)) (Set.Icc 0 T) :=
      (hφ.contDiff.comp (f := fun s : ℝ ↦ (x, y, s)) (by fun_prop)
        fun s hs ↦ ⟨hx, hy, hs⟩).of_le (by norm_num)
    rw [exactGrid_apply, exactGrid_apply, exactGrid_apply]
    simpa only [add_comm] using
      midpoint_eval_time_trunc_le pt n hcd (fun s hs ↦ hMt2 x hx y hy s hs)
  exact hbd.trans_eq (by ring)

/-! ### 2. Half-Step and Full-Step Error Recurrence Lemmas -/

private lemma halfStep_error_cellNormSq_le {LΩ T ε S₁ : ℝ} {φ : ℝ × ℝ × ℝ → ℝ}
    (hφ : IsAllenCahnSolution LΩ T ε (fun _ ↦ 1) φ) (hreg : HasSection3Regularity LΩ T φ)
    (hmbp : ∀ x ∈ Set.Icc 0 LΩ, ∀ y ∈ Set.Icc 0 LΩ, ∀ t ∈ Set.Icc 0 T, |φ (x, y, t)| ≤ 1)
    (hS₁ : 0 ≤ S₁)
    {Mt1 Mt2 Mx4 My4 : ℝ} (hMt1_nn : 0 ≤ Mt1) (hMt2_nn : 0 ≤ Mt2) (hMx4_nn : 0 ≤ Mx4)
    (hMt1 : ∀ x ∈ Set.Icc 0 LΩ, ∀ y ∈ Set.Icc 0 LΩ, ∀ t ∈ Set.Icc 0 T,
      |derivWithin (fun s ↦ φ (x, y, s)) (Set.Icc 0 T) t| ≤ Mt1)
    (hMt2 : ∀ x ∈ Set.Icc 0 LΩ, ∀ y ∈ Set.Icc 0 LΩ, ∀ t ∈ Set.Icc 0 T,
      |iteratedDerivWithin 2 (fun s ↦ φ (x, y, s)) (Set.Icc 0 T) t| ≤ Mt2)
    (hMx4 : ∀ x ∈ Set.Icc 0 LΩ, ∀ y ∈ Set.Icc 0 LΩ, ∀ t ∈ Set.Icc 0 T,
      |iteratedDerivWithin 4 (fun ξ ↦ φ (ξ, y, t)) (Set.Icc 0 LΩ) x| ≤ Mx4)
    (hMy4 : ∀ x ∈ Set.Icc 0 LΩ, ∀ y ∈ Set.Icc 0 LΩ, ∀ t ∈ Set.Icc 0 T,
      |iteratedDerivWithin 4 (fun η ↦ φ (x, η, t)) (Set.Icc 0 LΩ) y| ≤ My4)
    {M N : ℕ} (hM : 0 < M) (pt : TimePartition T N) (n : Fin N)
    {Φ0 Φhalf_n : Fin M × Fin M → ℝ}
    (hΦ0_bd : NumericalAnalysis.gridLinftyNorm Φ0 ≤ 1)
    (hbdf1 : IsBDF1Step M (LΩ / (M : ℝ)) ε (fun _ ↦ 1) S₁ (pt.step n / 2) Φ0 Φhalf_n) :
    let h : ℝ := LΩ / (M : ℝ)
    let τ : ℝ := pt.step n
    let e0 := Φ0 - exactGrid M h φ (pt.nodes n.castSucc)
    let ehalf := Φhalf_n - exactGrid M h φ (pt.midpoint n)
    NumericalAnalysis.cellNormSq M h ehalf ≤
      (2 + 6 * (S₁ ^ 2 + 4) * τ ^ 2) * NumericalAnalysis.cellNormSq M h e0 +
        6 * LΩ ^ 2 * (S₁ ^ 2 * Mt1 ^ 2 / 4 + Mt1 ^ 2 + Mt2 ^ 2 / 16) * τ ^ 4 +
        6 * ε ^ 4 * LΩ ^ 2 * (max Mx4 My4 ^ 2 / 36) * τ ^ 2 * h ^ 4 := by
  intro h τ e0 ehalf
  have hτ : 0 < τ := pt.step_pos n
  set Φex0 := exactGrid M h φ (pt.nodes n.castSucc)
  set ΦexHalf := exactGrid M h φ (pt.midpoint n)
  set T₁ := truncErr1 LΩ T M φ pt n
  set T₂ := truncErr2 LΩ M ε φ pt n
  set R₁ : Fin M × Fin M → ℝ := fun p ↦
    S₁ * e0 p - S₁ * (ΦexHalf p - Φex0 p) +
      (doubleWellDeriv (ΦexHalf p) - doubleWellDeriv (Φex0 p)) +
      (doubleWellDeriv (Φex0 p) - doubleWellDeriv (Φ0 p)) + T₁ p - T₂ p
  have herr_pt : ∀ p : Fin M × Fin M,
      (ehalf p - e0 p) / (τ / 2) - ε ^ 2 * NumericalAnalysis.neumannLaplacian2DApply M h ehalf p +
        S₁ * ehalf p = R₁ p := by
    intro p
    have hs := (isBDF1Step_def M h ε (fun _ ↦ 1) S₁ (τ / 2) Φ0 Φhalf_n).1 hbdf1 p
    have hex := exactGrid_bdf1_identity hφ M pt n p
    change (Φhalf_n p - Φ0 p) / (τ / 2) -
        ε ^ 2 * (1 : ℝ) * NumericalAnalysis.neumannLaplacian2DApply M h Φhalf_n p +
        allenCahnReaction (fun _ ↦ 1) (Φ0 p) + S₁ * (Φhalf_n p - Φ0 p) = 0 at hs
    change (ΦexHalf p - Φex0 p) / (τ / 2) -
        ε ^ 2 * (1 : ℝ) * NumericalAnalysis.neumannLaplacian2DApply M h ΦexHalf p +
        allenCahnReaction (fun _ ↦ 1) (ΦexHalf p) = -T₁ p + (1 : ℝ) * T₂ p at hex
    rw [allenCahnReaction_def, one_mul, mul_one] at hs hex
    have hdiv : (ehalf p - e0 p) / (τ / 2) =
        (Φhalf_n p - Φ0 p) / (τ / 2) - (ΦexHalf p - Φex0 p) / (τ / 2) := by
      simp only [ehalf, e0, Pi.sub_apply]; ring
    have hlap : NumericalAnalysis.neumannLaplacian2DApply M h ehalf p =
        NumericalAnalysis.neumannLaplacian2DApply M h Φhalf_n p -
          NumericalAnalysis.neumannLaplacian2DApply M h ΦexHalf p := by
      rw [NumericalAnalysis.neumannLaplacian2DApply_sub, Pi.sub_apply]
    rw [hdiv, hlap]; simp only [ehalf, e0, Pi.sub_apply, R₁]; linarith [hs, hex]
  have hinner_eq : NumericalAnalysis.cellInner M h
      (fun p ↦ (ehalf p - e0 p) / (τ / 2) -
        ε ^ 2 * NumericalAnalysis.neumannLaplacian2DApply M h ehalf p + S₁ * ehalf p)
      (τ • ehalf) = NumericalAnalysis.cellInner M h R₁ (τ • ehalf) := by
    rw [NumericalAnalysis.cellInner_apply, NumericalAnalysis.cellInner_apply]
    congr 1; refine Finset.sum_congr rfl fun p _ ↦ ?_; rw [herr_pt p]
  have hterm1 : NumericalAnalysis.cellInner M h (fun p ↦ (ehalf p - e0 p) / (τ / 2)) (τ • ehalf) =
      NumericalAnalysis.cellNormSq M h ehalf - NumericalAnalysis.cellNormSq M h e0 +
        NumericalAnalysis.cellNormSq M h (ehalf - e0) := by
    simp only [NumericalAnalysis.cellInner_apply, NumericalAnalysis.cellNormSq_apply]
    have hsum : (∑ p : Fin M × Fin M, ((ehalf p - e0 p) / (τ / 2)) * (τ • ehalf) p) =
        (∑ p : Fin M × Fin M, ehalf p ^ 2) - (∑ p : Fin M × Fin M, e0 p ^ 2) +
          ∑ p : Fin M × Fin M, (ehalf - e0) p ^ 2 := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      have hne : τ ≠ 0 := hτ.ne'; field_simp; ring
    rw [hsum]; ring
  have hterm2 : NumericalAnalysis.cellInner M h
      (fun p ↦ -ε ^ 2 * NumericalAnalysis.neumannLaplacian2DApply M h ehalf p) (τ • ehalf) =
      (ε ^ 2 * τ) * NumericalAnalysis.gradNormSq M h ehalf := by
    have hfn : (fun p ↦ -ε ^ 2 * NumericalAnalysis.neumannLaplacian2DApply M h ehalf p) =
        (-ε ^ 2) • NumericalAnalysis.neumannLaplacian2DApply M h ehalf := rfl
    rw [hfn, NumericalAnalysis.cellInner_smul_left, NumericalAnalysis.cellInner_smul_right,
      NumericalAnalysis.cellInner_neumannLaplacian2DApply_self]; ring
  have hterm3 : NumericalAnalysis.cellInner M h (fun p ↦ S₁ * ehalf p) (τ • ehalf) =
      (S₁ * τ) * NumericalAnalysis.cellNormSq M h ehalf := by
    have hfn : (fun p ↦ S₁ * ehalf p) = S₁ • ehalf := rfl
    rw [hfn, NumericalAnalysis.cellInner_smul_left, NumericalAnalysis.cellInner_smul_right,
      ← NumericalAnalysis.cellNormSq_def]; ring
  have hsplit_lhs :
      (fun p ↦ (ehalf p - e0 p) / (τ / 2) -
        ε ^ 2 * NumericalAnalysis.neumannLaplacian2DApply M h ehalf p + S₁ * ehalf p) =
      (fun p ↦ (ehalf p - e0 p) / (τ / 2)) +
        (fun p ↦ -ε ^ 2 * NumericalAnalysis.neumannLaplacian2DApply M h ehalf p) +
        (fun p ↦ S₁ * ehalf p) := by
    ext p; simp only [Pi.add_apply]; ring
  rw [hsplit_lhs, NumericalAnalysis.cellInner_add_left, NumericalAnalysis.cellInner_add_left,
    hterm1, hterm2, hterm3] at hinner_eq
  have hrhs_le := young_cellInner_tau_smul_le M h τ R₁ ehalf
  have hgrad_nn : 0 ≤ (ε ^ 2 * τ) * NumericalAnalysis.gradNormSq M h ehalf :=
    mul_nonneg (mul_nonneg (sq_nonneg ε) hτ.le) (NumericalAnalysis.gradNormSq_nonneg M h ehalf)
  have hdiff_nn := NumericalAnalysis.cellNormSq_nonneg M h (ehalf - e0)
  have hS1_nn : 0 ≤ (S₁ * τ) * NumericalAnalysis.cellNormSq M h ehalf :=
    mul_nonneg (mul_nonneg hS₁ hτ.le) (NumericalAnalysis.cellNormSq_nonneg M h ehalf)
  have hehalf_R1 : NumericalAnalysis.cellNormSq M h ehalf ≤
      2 * NumericalAnalysis.cellNormSq M h e0 + τ ^ 2 * NumericalAnalysis.cellNormSq M h R₁ := by
    linarith [hinner_eq, hrhs_le, hgrad_nn, hdiff_nn, hS1_nn]
  have hΦ0_mem : ∀ p, Φ0 p ∈ Set.Icc (-1 : ℝ) 1 := fun p ↦
    abs_le.1 ((NumericalAnalysis.abs_apply_le_gridLinftyNorm Φ0 p).trans hΦ0_bd)
  have hΦex0_mem : ∀ p, Φex0 p ∈ Set.Icc (-1 : ℝ) 1 := fun p ↦
    abs_le.1 ((NumericalAnalysis.abs_apply_le_gridLinftyNorm Φex0 p).trans
      (gridLinftyNorm_exactGrid_le_one hφ.LΩ_pos
        (fun x hx y hy ↦ hmbp x hx y hy _ (pt.nodes_mem_Icc n.castSucc)) M))
  have hΦexHalf_mem : ∀ p, ΦexHalf p ∈ Set.Icc (-1 : ℝ) 1 := fun p ↦
    abs_le.1 ((NumericalAnalysis.abs_apply_le_gridLinftyNorm ΦexHalf p).trans
      (gridLinftyNorm_exactGrid_le_one hφ.LΩ_pos
        (fun x hx y hy ↦
          hmbp x hx y hy _ (Set.Ioo_subset_Icc_self (pt.midpoint_mem_Ioo_terminal n))) M))
  have hR1_sq : NumericalAnalysis.cellNormSq M h R₁ ≤
      6 * (S₁ ^ 2 + 4) * NumericalAnalysis.cellNormSq M h e0 +
        6 * LΩ ^ 2 * (S₁ ^ 2 * Mt1 ^ 2 / 4 + Mt1 ^ 2 + Mt2 ^ 2 / 16) * τ ^ 2 +
        6 * ε ^ 4 * LΩ ^ 2 * (max Mx4 My4 ^ 2 / 36) * h ^ 4 := by
    have hpt_sq : ∀ p : Fin M × Fin M, R₁ p ^ 2 ≤
        6 * (S₁ ^ 2 * e0 p ^ 2 + S₁ ^ 2 * (ΦexHalf p - Φex0 p) ^ 2 +
          4 * (ΦexHalf p - Φex0 p) ^ 2 + 4 * e0 p ^ 2 + T₁ p ^ 2 + T₂ p ^ 2) := by
      intro p
      have h1_sq := sq_doubleWellDeriv_sub_le (hΦexHalf_mem p) (hΦex0_mem p)
      have h2_sq : (doubleWellDeriv (Φex0 p) - doubleWellDeriv (Φ0 p)) ^ 2 ≤ 4 * e0 p ^ 2 := by
        have h2 := sq_doubleWellDeriv_sub_le (hΦex0_mem p) (hΦ0_mem p)
        have heq : (Φex0 p - Φ0 p) ^ 2 = e0 p ^ 2 := by dsimp only [e0]; rw [Pi.sub_apply]; ring
        linarith [h2, heq]
      have h6 := sq_sum_six_le (S₁ * e0 p) (-S₁ * (ΦexHalf p - Φex0 p))
        (doubleWellDeriv (ΦexHalf p) - doubleWellDeriv (Φex0 p))
        (doubleWellDeriv (Φex0 p) - doubleWellDeriv (Φ0 p)) (T₁ p) (-T₂ p)
      have hR1_eq : R₁ p = S₁ * e0 p + (-S₁ * (ΦexHalf p - Φex0 p)) +
          (doubleWellDeriv (ΦexHalf p) - doubleWellDeriv (Φex0 p)) +
          (doubleWellDeriv (Φex0 p) - doubleWellDeriv (Φ0 p)) + T₁ p + (-T₂ p) := by
        dsimp only [R₁]; ring
      rw [hR1_eq]; refine h6.trans ?_
      have hs1 : (S₁ * e0 p) ^ 2 = S₁ ^ 2 * e0 p ^ 2 := by ring
      have hs2 : (-S₁ * (ΦexHalf p - Φex0 p)) ^ 2 = S₁ ^ 2 * (ΦexHalf p - Φex0 p) ^ 2 := by ring
      have hs3 : (-T₂ p) ^ 2 = T₂ p ^ 2 := by ring
      linarith [h1_sq, h2_sq, hs1, hs2, hs3]
    have hsum_R1 : NumericalAnalysis.cellNormSq M h R₁ ≤
        6 * ((S₁ ^ 2 + 4) * NumericalAnalysis.cellNormSq M h e0 +
          (S₁ ^ 2 + 4) * NumericalAnalysis.cellNormSq M h (ΦexHalf - Φex0) +
          NumericalAnalysis.cellNormSq M h T₁ + NumericalAnalysis.cellNormSq M h T₂) := by
      simp only [NumericalAnalysis.cellNormSq_apply]
      have hs : (∑ p : Fin M × Fin M, R₁ p ^ 2) ≤
          ∑ p : Fin M × Fin M, 6 * (S₁ ^ 2 * e0 p ^ 2 + S₁ ^ 2 * (ΦexHalf p - Φex0 p) ^ 2 +
            4 * (ΦexHalf p - Φex0 p) ^ 2 + 4 * e0 p ^ 2 + T₁ p ^ 2 + T₂ p ^ 2) :=
        Finset.sum_le_sum fun p _ ↦ hpt_sq p
      have hmul := mul_le_mul_of_nonneg_left hs (sq_nonneg h)
      simp only [← Finset.mul_sum, Finset.sum_add_distrib, Pi.sub_apply] at hmul ⊢
      linarith [hmul]
    have hinc := cellNormSq_exactGrid_sub_le hφ hMt1_nn hMt1 hM
      (pt.nodes_mem_Icc n.castSucc) (Set.Ioo_subset_Icc_self (pt.midpoint_mem_Ioo_terminal n))
      (half_pos hτ).le (abs_midpoint_sub_castSucc pt n).le
    rw [show LΩ ^ 2 * Mt1 ^ 2 * (τ / 2) ^ 2 = (LΩ ^ 2 * Mt1 ^ 2 / 4) * τ ^ 2 by ring] at hinc
    have ht1 := cellNormSq_truncErr1_le hφ hMt2_nn hMt2 hM pt n
    have ht2 := cellNormSq_truncErr2_le hφ hreg hmbp contDiffOn_const (fun _ _ ↦ zero_lt_one)
      hMx4_nn hMx4 hMy4 hM pt n
    have hinc_mul : (S₁ ^ 2 + 4) * NumericalAnalysis.cellNormSq M h (ΦexHalf - Φex0) ≤
        (S₁ ^ 2 + 4) * ((LΩ ^ 2 * Mt1 ^ 2 / 4) * τ ^ 2) :=
      mul_le_mul_of_nonneg_left hinc (by positivity)
    linarith [hsum_R1, hinc_mul, ht1, ht2]
  have hmul_tau : τ ^ 2 * NumericalAnalysis.cellNormSq M h R₁ ≤
      τ ^ 2 * (6 * (S₁ ^ 2 + 4) * NumericalAnalysis.cellNormSq M h e0 +
        6 * LΩ ^ 2 * (S₁ ^ 2 * Mt1 ^ 2 / 4 + Mt1 ^ 2 + Mt2 ^ 2 / 16) * τ ^ 2 +
        6 * ε ^ 4 * LΩ ^ 2 * (max Mx4 My4 ^ 2 / 36) * h ^ 4) :=
    mul_le_mul_of_nonneg_left hR1_sq (sq_nonneg τ)
  linarith [hehalf_R1, hmul_tau]

private lemma fullStep_error_H1_step_le {LΩ T ε S₁ S₂ : ℝ} {φ : ℝ × ℝ × ℝ → ℝ}
    (hφ : IsAllenCahnSolution LΩ T ε (fun _ ↦ 1) φ) (hreg : HasSection3Regularity LΩ T φ)
    (hmbp : ∀ x ∈ Set.Icc 0 LΩ, ∀ y ∈ Set.Icc 0 LΩ, ∀ t ∈ Set.Icc 0 T, |φ (x, y, t)| ≤ 1)
    (hS₁ : 2 ≤ S₁) (hS₂ : 0 ≤ S₂)
    {Mt1 Mt2 Mt3 Mx4 My4 Mt2Lap : ℝ}
    (hMt1_nn : 0 ≤ Mt1) (hMt2_nn : 0 ≤ Mt2) (hMt3_nn : 0 ≤ Mt3)
    (hMx4_nn : 0 ≤ Mx4) (hMt2Lap_nn : 0 ≤ Mt2Lap)
    (hMt1 : ∀ x ∈ Set.Icc 0 LΩ, ∀ y ∈ Set.Icc 0 LΩ, ∀ t ∈ Set.Icc 0 T,
      |derivWithin (fun s ↦ φ (x, y, s)) (Set.Icc 0 T) t| ≤ Mt1)
    (hMt2 : ∀ x ∈ Set.Icc 0 LΩ, ∀ y ∈ Set.Icc 0 LΩ, ∀ t ∈ Set.Icc 0 T,
      |iteratedDerivWithin 2 (fun s ↦ φ (x, y, s)) (Set.Icc 0 T) t| ≤ Mt2)
    (hMt3 : ∀ x ∈ Set.Icc 0 LΩ, ∀ y ∈ Set.Icc 0 LΩ, ∀ t ∈ Set.Icc 0 T,
      |iteratedDerivWithin 3 (fun s ↦ φ (x, y, s)) (Set.Icc 0 T) t| ≤ Mt3)
    (hMx4 : ∀ x ∈ Set.Icc 0 LΩ, ∀ y ∈ Set.Icc 0 LΩ, ∀ t ∈ Set.Icc 0 T,
      |iteratedDerivWithin 4 (fun ξ ↦ φ (ξ, y, t)) (Set.Icc 0 LΩ) x| ≤ Mx4)
    (hMy4 : ∀ x ∈ Set.Icc 0 LΩ, ∀ y ∈ Set.Icc 0 LΩ, ∀ t ∈ Set.Icc 0 T,
      |iteratedDerivWithin 4 (fun η ↦ φ (x, η, t)) (Set.Icc 0 LΩ) y| ≤ My4)
    (hMt2Lap : ∀ x ∈ Set.Icc 0 LΩ, ∀ y ∈ Set.Icc 0 LΩ, ∀ t ∈ Set.Icc 0 T,
      |iteratedDerivWithin 2 (fun s ↦ laplacianWithinφ φ LΩ x y s) (Set.Icc 0 T) t| ≤ Mt2Lap)
    {M N : ℕ} (hM : 0 < M) (pt : TimePartition T N) (n : Fin N)
    {Φ0 Φhalf_n Φ1 : Fin M × Fin M → ℝ}
    (hΦ0_bd : NumericalAnalysis.gridLinftyNorm Φ0 ≤ 1)
    (hΦhalf_bd : NumericalAnalysis.gridLinftyNorm Φhalf_n ≤ 1)
    (hcn : IsCNStep M (LΩ / (M : ℝ)) ε (fun _ ↦ 1) S₁ S₂ (pt.step n) Φ0 Φhalf_n Φ1) :
    let h : ℝ := LΩ / (M : ℝ)
    let τ : ℝ := pt.step n
    let e0 := Φ0 - exactGrid M h φ (pt.nodes n.castSucc)
    let e1 := Φ1 - exactGrid M h φ (pt.nodes n.succ)
    let K₀ : ℝ := 6 * (S₁ ^ 2 + 4)
    let K_tau2 : ℝ := 6 * LΩ ^ 2 * (S₁ ^ 2 * Mt1 ^ 2 / 4 + Mt1 ^ 2 + Mt2 ^ 2 / 16)
    let K_h4 : ℝ := 6 * ε ^ 4 * LΩ ^ 2 * (max Mx4 My4 ^ 2 / 36)
    let M_tau4 : ℝ := 6 * LΩ ^ 2 *
      (S₁ ^ 2 * Mt2 ^ 2 / 64 + S₂ ^ 2 * Mt1 ^ 2 + Mt3 ^ 2 / 576 + ε ^ 4 * Mt2Lap ^ 2 / 32)
    let M_h4 : ℝ := 6 * ε ^ 4 * LΩ ^ 2 * (max Mx4 My4 ^ 2 / 18)
    let C₂ : ℝ := K₀ * (1 + (K₀ / 2) * T ^ 2)
    let B₀ : ℝ := max ((K₀ / 2) * K_tau2 + M_tau4 / 2) ((K₀ / 2) * K_h4 * T ^ 2 + M_h4 / 2)
    ε ^ 2 * NumericalAnalysis.gradNormSq M h e1 + S₁ * NumericalAnalysis.cellNormSq M h e1 ≤
      (1 + C₂ * τ) * (ε ^ 2 * NumericalAnalysis.gradNormSq M h e0 +
        S₁ * NumericalAnalysis.cellNormSq M h e0) + B₀ * τ * (pt.maxStep ^ 4 + h ^ 4) := by
  intro h τ e0 e1 K₀ K_tau2 K_h4 M_tau4 M_h4 C₂ B₀
  have hτ : 0 < τ := pt.step_pos n
  have hS1_nn : 0 ≤ S₁ := by linarith
  set Φex0 := exactGrid M h φ (pt.nodes n.castSucc)
  set ΦexHalf := exactGrid M h φ (pt.midpoint n)
  set Φex1 := exactGrid M h φ (pt.nodes n.succ)
  set ehalf := Φhalf_n - ΦexHalf
  set T₃ := truncErr3 LΩ T M φ pt n
  set T₄ := truncErr4 LΩ M ε φ pt n
  set R₂ : Fin M × Fin M → ℝ := fun p ↦
    S₁ * ehalf p - S₁ * ((Φex1 p + Φex0 p) / 2 - ΦexHalf p) - S₂ * τ * (Φex1 p - Φex0 p) +
      (doubleWellDeriv (ΦexHalf p) - doubleWellDeriv (Φhalf_n p)) + T₃ p - T₄ p
  have herr_pt : ∀ p : Fin M × Fin M,
      (e1 p - e0 p) / τ -
        ε ^ 2 * NumericalAnalysis.neumannLaplacian2DApply M h ((1 / 2 : ℝ) • (e1 + e0)) p +
        S₁ * ((e1 p + e0 p) / 2) + S₂ * τ * (e1 p - e0 p) = R₂ p := by
    intro p
    have hs := (isCNStep_def M h ε (fun _ ↦ 1) S₁ S₂ τ Φ0 Φhalf_n Φ1).1 hcn |>.2 p
    have hex := exactGrid_cn_identity hφ M pt n p
    change (Φ1 p - Φ0 p) / τ - ε ^ 2 * (1 : ℝ) *
          NumericalAnalysis.neumannLaplacian2DApply M h ((1 / 2 : ℝ) • (Φ1 + Φ0)) p +
        allenCahnReaction (fun _ ↦ 1) (Φhalf_n p) +
        S₁ * ((Φ1 p + Φ0 p) / 2 - Φhalf_n p) + S₂ * τ * (Φ1 p - Φ0 p) = 0 at hs
    change (Φex1 p - Φex0 p) / τ -
        ε ^ 2 * (1 : ℝ) *
          NumericalAnalysis.neumannLaplacian2DApply M h ((1 / 2 : ℝ) • (Φex1 + Φex0)) p +
        allenCahnReaction (fun _ ↦ 1) (ΦexHalf p) = -T₃ p + (1 : ℝ) * T₄ p at hex
    rw [allenCahnReaction_def, one_mul, mul_one] at hs hex
    have hdiv : (e1 p - e0 p) / τ = (Φ1 p - Φ0 p) / τ - (Φex1 p - Φex0 p) / τ := by
      simp only [e1, e0, Pi.sub_apply]; ring
    have havg : (1 / 2 : ℝ) • (e1 + e0) =
        (1 / 2 : ℝ) • (Φ1 + Φ0) - (1 / 2 : ℝ) • (Φex1 + Φex0) := by
      ext q; simp only [e1, e0, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]; ring
    have hlap : NumericalAnalysis.neumannLaplacian2DApply M h ((1 / 2 : ℝ) • (e1 + e0)) p =
        NumericalAnalysis.neumannLaplacian2DApply M h ((1 / 2 : ℝ) • (Φ1 + Φ0)) p -
          NumericalAnalysis.neumannLaplacian2DApply M h ((1 / 2 : ℝ) • (Φex1 + Φex0)) p := by
      rw [havg, NumericalAnalysis.neumannLaplacian2DApply_sub, Pi.sub_apply]
    rw [hdiv, hlap]; simp only [e1, e0, ehalf, Pi.sub_apply, R₂]; linarith [hs, hex]
  have hinner_eq : NumericalAnalysis.cellInner M h
      (fun p ↦ (e1 p - e0 p) / τ -
        ε ^ 2 * NumericalAnalysis.neumannLaplacian2DApply M h ((1 / 2 : ℝ) • (e1 + e0)) p +
        S₁ * ((e1 p + e0 p) / 2) + S₂ * τ * (e1 p - e0 p)) ((2 : ℝ) • (e1 - e0)) =
      NumericalAnalysis.cellInner M h R₂ ((2 : ℝ) • (e1 - e0)) := by
    rw [NumericalAnalysis.cellInner_apply, NumericalAnalysis.cellInner_apply]
    congr 1; refine Finset.sum_congr rfl fun p _ ↦ ?_; rw [herr_pt p]
  have hterm1 : NumericalAnalysis.cellInner M h (fun p ↦ (e1 p - e0 p) / τ) ((2 : ℝ) • (e1 - e0)) =
      (2 / τ) * NumericalAnalysis.cellNormSq M h (e1 - e0) := by
    simpa only [div_eq_inv_mul, mul_one_div, mul_one, mul_comm (2 : ℝ) τ⁻¹] using
      cellInner_const_mul_sub_two_smul M h (1 / τ) e1 e0
  have hterm2 : NumericalAnalysis.cellInner M h
      (fun p ↦ -ε ^ 2 * NumericalAnalysis.neumannLaplacian2DApply M h ((1 / 2 : ℝ) • (e1 + e0)) p)
      ((2 : ℝ) • (e1 - e0)) =
      ε ^ 2 * (NumericalAnalysis.gradNormSq M h e1 - NumericalAnalysis.gradNormSq M h e0) := by
    have hfn : (fun p ↦ -ε ^ 2 * NumericalAnalysis.neumannLaplacian2DApply M h
        ((1 / 2 : ℝ) • (e1 + e0)) p) =
        (-ε ^ 2) • NumericalAnalysis.neumannLaplacian2DApply M h ((1 / 2 : ℝ) • (e1 + e0)) := rfl
    rw [hfn, NumericalAnalysis.cellInner_smul_left, NumericalAnalysis.cellInner_smul_right,
      cellInner_neumannLaplacian_half_add_sub]; ring
  have hterm3 := cellInner_avg_sub_two_smul M h S₁ e1 e0
  have hterm4 := cellInner_const_mul_sub_two_smul M h (S₂ * τ) e1 e0
  have hsplit_lhs :
      (fun p ↦ (e1 p - e0 p) / τ -
        ε ^ 2 * NumericalAnalysis.neumannLaplacian2DApply M h ((1 / 2 : ℝ) • (e1 + e0)) p +
        S₁ * ((e1 p + e0 p) / 2) + S₂ * τ * (e1 p - e0 p)) =
      (fun p ↦ (e1 p - e0 p) / τ) +
        (fun p ↦ -ε ^ 2 *
          NumericalAnalysis.neumannLaplacian2DApply M h ((1 / 2 : ℝ) • (e1 + e0)) p) +
        (fun p ↦ S₁ * ((e1 p + e0 p) / 2)) + (fun p ↦ S₂ * τ * (e1 p - e0 p)) := by
    ext p; simp only [Pi.add_apply]; ring
  rw [hsplit_lhs, NumericalAnalysis.cellInner_add_left, NumericalAnalysis.cellInner_add_left,
    NumericalAnalysis.cellInner_add_left, hterm1, hterm2, hterm3, hterm4] at hinner_eq
  have hrhs_le := young_cellInner_two_smul_le M h hτ R₂ (e1 - e0)
  have hS2_term_nn : 0 ≤ (2 * S₂ * τ) * NumericalAnalysis.cellNormSq M h (e1 - e0) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hS₂) hτ.le)
      (NumericalAnalysis.cellNormSq_nonneg M h (e1 - e0))
  have hstep_R2 :
      ε ^ 2 * NumericalAnalysis.gradNormSq M h e1 + S₁ * NumericalAnalysis.cellNormSq M h e1 ≤
        ε ^ 2 * NumericalAnalysis.gradNormSq M h e0 + S₁ * NumericalAnalysis.cellNormSq M h e0 +
          (τ / 2) * NumericalAnalysis.cellNormSq M h R₂ := by
    linarith [hinner_eq, hrhs_le, hS2_term_nn]
  have hΦhalf_mem : ∀ p, Φhalf_n p ∈ Set.Icc (-1 : ℝ) 1 := fun p ↦
    abs_le.1 ((NumericalAnalysis.abs_apply_le_gridLinftyNorm Φhalf_n p).trans hΦhalf_bd)
  have hΦexHalf_mem : ∀ p, ΦexHalf p ∈ Set.Icc (-1 : ℝ) 1 := fun p ↦
    abs_le.1 ((NumericalAnalysis.abs_apply_le_gridLinftyNorm ΦexHalf p).trans
      (gridLinftyNorm_exactGrid_le_one hφ.LΩ_pos
        (fun x hx y hy ↦
          hmbp x hx y hy _ (Set.Ioo_subset_Icc_self (pt.midpoint_mem_Ioo_terminal n))) M))
  have hR2_sq : NumericalAnalysis.cellNormSq M h R₂ ≤
      K₀ * NumericalAnalysis.cellNormSq M h ehalf + M_tau4 * τ ^ 4 + M_h4 * h ^ 4 := by
    have hpt_sq : ∀ p : Fin M × Fin M, R₂ p ^ 2 ≤
        6 * (S₁ ^ 2 * ehalf p ^ 2 +
          S₁ ^ 2 * ((Φex1 p + Φex0 p) / 2 - ΦexHalf p) ^ 2 +
          S₂ ^ 2 * τ ^ 2 * (Φex1 p - Φex0 p) ^ 2 +
          4 * ehalf p ^ 2 + T₃ p ^ 2 + T₄ p ^ 2) := by
      intro p
      have hlip_sq : (doubleWellDeriv (ΦexHalf p) - doubleWellDeriv (Φhalf_n p)) ^ 2 ≤
          4 * ehalf p ^ 2 := by
        have h2 := sq_doubleWellDeriv_sub_le (hΦexHalf_mem p) (hΦhalf_mem p)
        have heq : (ΦexHalf p - Φhalf_n p) ^ 2 = ehalf p ^ 2 := by
          dsimp only [ehalf]; rw [Pi.sub_apply]; ring
        linarith [h2, heq]
      have h6 := sq_sum_six_le (S₁ * ehalf p)
        (-S₁ * ((Φex1 p + Φex0 p) / 2 - ΦexHalf p))
        (-S₂ * τ * (Φex1 p - Φex0 p))
        (doubleWellDeriv (ΦexHalf p) - doubleWellDeriv (Φhalf_n p))
        (T₃ p) (-T₄ p)
      have hR2_eq : R₂ p = S₁ * ehalf p + (-S₁ * ((Φex1 p + Φex0 p) / 2 - ΦexHalf p)) +
          (-S₂ * τ * (Φex1 p - Φex0 p)) +
          (doubleWellDeriv (ΦexHalf p) - doubleWellDeriv (Φhalf_n p)) + T₃ p + (-T₄ p) := by
        dsimp only [R₂]; ring
      rw [hR2_eq]
      refine h6.trans ?_
      have hs1 : (S₁ * ehalf p) ^ 2 = S₁ ^ 2 * ehalf p ^ 2 := by ring
      have hs2 : (-S₁ * ((Φex1 p + Φex0 p) / 2 - ΦexHalf p)) ^ 2 =
          S₁ ^ 2 * ((Φex1 p + Φex0 p) / 2 - ΦexHalf p) ^ 2 := by ring
      have hs3 : (-S₂ * τ * (Φex1 p - Φex0 p)) ^ 2 =
          S₂ ^ 2 * τ ^ 2 * (Φex1 p - Φex0 p) ^ 2 := by ring
      have hs4 : (-T₄ p) ^ 2 = T₄ p ^ 2 := by ring
      linarith [hlip_sq, hs1, hs2, hs3, hs4]
    have hsum_R2 : NumericalAnalysis.cellNormSq M h R₂ ≤
        6 * ((S₁ ^ 2 + 4) * NumericalAnalysis.cellNormSq M h ehalf +
          S₁ ^ 2 * NumericalAnalysis.cellNormSq M h (fun p ↦ (Φex1 p + Φex0 p) / 2 - ΦexHalf p) +
          S₂ ^ 2 * τ ^ 2 * NumericalAnalysis.cellNormSq M h (Φex1 - Φex0) +
          NumericalAnalysis.cellNormSq M h T₃ + NumericalAnalysis.cellNormSq M h T₄) := by
      simp only [NumericalAnalysis.cellNormSq_apply]
      have hs : (∑ p : Fin M × Fin M, R₂ p ^ 2) ≤
          ∑ p : Fin M × Fin M, 6 * (S₁ ^ 2 * ehalf p ^ 2 +
            S₁ ^ 2 * ((Φex1 p + Φex0 p) / 2 - ΦexHalf p) ^ 2 +
            S₂ ^ 2 * τ ^ 2 * (Φex1 p - Φex0 p) ^ 2 +
            4 * ehalf p ^ 2 + T₃ p ^ 2 + T₄ p ^ 2) :=
        Finset.sum_le_sum fun p _ ↦ hpt_sq p
      have hmul := mul_le_mul_of_nonneg_left hs (sq_nonneg h)
      simp only [← Finset.mul_sum, Finset.sum_add_distrib, Pi.sub_apply] at hmul ⊢
      linarith [hmul]
    have hmid := cellNormSq_exactGrid_midpoint_avg_sub_le hφ hMt2_nn hMt2 hM pt n
    have habs_full : |pt.nodes n.succ - pt.nodes n.castSucc| ≤ τ := by
      rw [← TimePartition.step_def, abs_of_pos hτ]
    have hfull := cellNormSq_exactGrid_sub_le hφ hMt1_nn hMt1 hM
      (pt.nodes_mem_Icc n.castSucc) (pt.nodes_mem_Icc n.succ) hτ.le habs_full
    have ht3 := cellNormSq_truncErr3_le hφ hreg hMt3_nn hMt3 hM pt n
    have ht4 := cellNormSq_truncErr4_le hφ hreg hmbp contDiffOn_const (fun _ _ ↦ zero_lt_one)
      hMx4_nn hMt2Lap_nn hMx4 hMy4 hMt2Lap hM pt n
    have hmid_mul : S₁ ^ 2 * NumericalAnalysis.cellNormSq M h
        (fun p ↦ (Φex1 p + Φex0 p) / 2 - ΦexHalf p) ≤
        S₁ ^ 2 * ((LΩ ^ 2 * Mt2 ^ 2 / 64) * τ ^ 4) :=
      mul_le_mul_of_nonneg_left hmid (sq_nonneg S₁)
    have hfull_mul : S₂ ^ 2 * τ ^ 2 * NumericalAnalysis.cellNormSq M h (Φex1 - Φex0) ≤
        S₂ ^ 2 * τ ^ 2 * (LΩ ^ 2 * Mt1 ^ 2 * τ ^ 2) :=
      mul_le_mul_of_nonneg_left hfull (mul_nonneg (sq_nonneg S₂) (sq_nonneg τ))
    have hcomb : 6 * ((S₁ ^ 2 + 4) * NumericalAnalysis.cellNormSq M h ehalf +
          S₁ ^ 2 * NumericalAnalysis.cellNormSq M h (fun p ↦ (Φex1 p + Φex0 p) / 2 - ΦexHalf p) +
          S₂ ^ 2 * τ ^ 2 * NumericalAnalysis.cellNormSq M h (Φex1 - Φex0) +
          NumericalAnalysis.cellNormSq M h T₃ + NumericalAnalysis.cellNormSq M h T₄) ≤
        K₀ * NumericalAnalysis.cellNormSq M h ehalf + M_tau4 * τ ^ 4 + M_h4 * h ^ 4 := by
      have hr : 6 * ((S₁ ^ 2 + 4) * NumericalAnalysis.cellNormSq M h ehalf +
            S₁ ^ 2 * ((LΩ ^ 2 * Mt2 ^ 2 / 64) * τ ^ 4) +
            S₂ ^ 2 * τ ^ 2 * (LΩ ^ 2 * Mt1 ^ 2 * τ ^ 2) + (LΩ ^ 2 * Mt3 ^ 2 / 576) * τ ^ 4 +
            ε ^ 4 * LΩ ^ 2 * ((Mt2Lap ^ 2 / 32) * τ ^ 4 + (max Mx4 My4 ^ 2 / 18) * h ^ 4)) =
          K₀ * NumericalAnalysis.cellNormSq M h ehalf + M_tau4 * τ ^ 4 + M_h4 * h ^ 4 := by
        dsimp only [K₀, M_tau4, M_h4]; ring
      linarith [hmid_mul, hfull_mul, ht3, ht4, hr]
    exact hsum_R2.trans hcomb
  have hehalf_bd := halfStep_error_cellNormSq_le hφ hreg hmbp hS1_nn hMt1_nn hMt2_nn hMx4_nn
    hMt1 hMt2 hMx4 hMy4 hM pt n hΦ0_bd hcn.1
  have htau2_le_T2 : τ ^ 2 ≤ T ^ 2 := pow_le_pow_left₀ hτ.le (timePartition_step_le_terminal pt n) 2
  have htau4_le_max4 : τ ^ 4 ≤ pt.maxStep ^ 4 :=
    pow_le_pow_left₀ hτ.le (pt.step_le_maxStep n) 4
  have hK0_nn : 0 ≤ K₀ := by dsimp only [K₀]; positivity
  have hKh4_nn : 0 ≤ K_h4 := by dsimp only [K_h4]; positivity
  set E0 : ℝ :=
    ε ^ 2 * NumericalAnalysis.gradNormSq M h e0 + S₁ * NumericalAnalysis.cellNormSq M h e0
  have he0_le_E0 : NumericalAnalysis.cellNormSq M h e0 ≤ E0 := by
    have he0_nn := NumericalAnalysis.cellNormSq_nonneg M h e0
    have hgr_nn : 0 ≤ ε ^ 2 * NumericalAnalysis.gradNormSq M h e0 :=
      mul_nonneg (sq_nonneg ε) (NumericalAnalysis.gradNormSq_nonneg M h e0)
    nlinarith [he0_nn, hgr_nn, hS₁]
  have hK0_ehalf : K₀ * NumericalAnalysis.cellNormSq M h ehalf ≤
      K₀ * ((2 + K₀ * T ^ 2) * E0 + K_tau2 * τ ^ 4 + K_h4 * T ^ 2 * h ^ 4) := by
    have h1 : 2 + K₀ * τ ^ 2 ≤ 2 + K₀ * T ^ 2 :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left htau2_le_T2 hK0_nn)
    have h2 : (2 + K₀ * τ ^ 2) * NumericalAnalysis.cellNormSq M h e0 ≤ (2 + K₀ * T ^ 2) * E0 :=
      mul_le_mul h1 he0_le_E0 (NumericalAnalysis.cellNormSq_nonneg M h e0) (by positivity)
    have h3 : K_h4 * τ ^ 2 * h ^ 4 ≤ K_h4 * T ^ 2 * h ^ 4 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htau2_le_T2 hKh4_nn)
        (by positivity : 0 ≤ h ^ 4)
    have hehalf_bd' : NumericalAnalysis.cellNormSq M h ehalf ≤
        (2 + K₀ * τ ^ 2) * NumericalAnalysis.cellNormSq M h e0 +
          K_tau2 * τ ^ 4 + K_h4 * τ ^ 2 * h ^ 4 := by
      simpa only [K₀, K_tau2, K_h4] using hehalf_bd
    exact mul_le_mul_of_nonneg_left
      (hehalf_bd'.trans (add_le_add (add_le_add h2 le_rfl) h3)) hK0_nn
  have hR2_comb : (τ / 2) * NumericalAnalysis.cellNormSq M h R₂ ≤
      C₂ * τ * E0 + ((K₀ / 2) * K_tau2 + M_tau4 / 2) * τ * τ ^ 4 +
        ((K₀ / 2) * K_h4 * T ^ 2 + M_h4 / 2) * τ * h ^ 4 := by
    have hR2' : NumericalAnalysis.cellNormSq M h R₂ ≤ 2 * C₂ * E0 +
        (K₀ * K_tau2 + M_tau4) * τ ^ 4 + (K₀ * K_h4 * T ^ 2 + M_h4) * h ^ 4 := by
      have hC2_eq : K₀ * ((2 + K₀ * T ^ 2) * E0 + K_tau2 * τ ^ 4 + K_h4 * T ^ 2 * h ^ 4) +
            M_tau4 * τ ^ 4 + M_h4 * h ^ 4 =
          2 * C₂ * E0 + (K₀ * K_tau2 + M_tau4) * τ ^ 4 + (K₀ * K_h4 * T ^ 2 + M_h4) * h ^ 4 := by
        dsimp only [C₂]; ring
      linarith [hR2_sq, hK0_ehalf, hC2_eq]
    exact (mul_le_mul_of_nonneg_left hR2' (half_pos hτ).le).trans_eq (by ring)
  have hB0_tau4 : ((K₀ / 2) * K_tau2 + M_tau4 / 2) * τ * τ ^ 4 ≤ B₀ * τ * pt.maxStep ^ 4 := by
    have hc1 : (K₀ / 2) * K_tau2 + M_tau4 / 2 ≤ B₀ := le_max_left _ _
    have hc2 : 0 ≤ (K₀ / 2) * K_tau2 + M_tau4 / 2 := by dsimp only [K₀, K_tau2, M_tau4]; positivity
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc1 hτ.le) (by positivity)).trans
      (mul_le_mul_of_nonneg_left htau4_le_max4 (mul_nonneg (le_trans hc2 hc1) hτ.le))
  have hB0_h4 : ((K₀ / 2) * K_h4 * T ^ 2 + M_h4 / 2) * τ * h ^ 4 ≤ B₀ * τ * h ^ 4 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hτ.le) (by positivity)
  have hcomb_final : C₂ * τ * E0 + B₀ * τ * pt.maxStep ^ 4 + B₀ * τ * h ^ 4 =
      C₂ * τ * E0 + B₀ * τ * (pt.maxStep ^ 4 + h ^ 4) := by ring
  linarith [hstep_R2, hR2_comb, hB0_tau4, hB0_h4, hcomb_final]

/-! ### 3. Discrete $H^1$ Error Estimate (Theorem 3.1) -/

/-- Discrete $H^1_h$ error estimate for the linear doubly stabilized Crank–Nicolson scheme in the
constant mobility case. For each fixed `S₂`, the constants `C₁, C₂ ≥ 0` depend on `φ, LΩ, T, ε,
S₁, S₂` and are independent of the temporal partition `(N, pt)` and any spatial mesh size `M`
satisfying `(S₁ / 4 + ε^2 / (LΩ / M)^2)^2 ≤ S₂`. Full-time MBP `|φ| ≤ 1` is derived from the
initial bound `|φ(x, y, 0)| ≤ 1` via `IsAllenCahnSolution.abs_le_one_of_init_nonneg`. -/
theorem constantMobility_H1_error_estimate
    {LΩ T ε S₁ : ℝ} (S₂ : ℝ) {φ : ℝ × ℝ × ℝ → ℝ}
    (hφ : IsAllenCahnSolution LΩ T ε (fun _ ↦ 1) φ)
    (hreg : HasSection3Regularity LΩ T φ)
    (hinit_mbp : ∀ x ∈ Set.Icc 0 LΩ, ∀ y ∈ Set.Icc 0 LΩ, |φ (x, y, 0)| ≤ 1)
    (hS₁ : 2 ≤ S₁) :
    ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
      ∀ {M N : ℕ}, 0 < M → ∀ (pt : TimePartition T N),
        (S₁ / 4 + ε ^ 2 / (LΩ / (M : ℝ)) ^ 2) ^ 2 ≤ S₂ →
        ∀ (Φ Φhalf : ℕ → Fin M × Fin M → ℝ),
          Φ 0 = exactGrid M (LΩ / (M : ℝ)) φ 0 →
          IsCNTrajectory LΩ T ε M (fun _ ↦ 1) S₁ S₂ pt Φ Φhalf →
          ∀ n : Fin N,
            let h : ℝ := LΩ / (M : ℝ)
            ε ^ 2 * NumericalAnalysis.gradNormSq M h
                (Φ (n.1 + 1) - exactGrid M h φ (pt.nodes n.succ)) +
              S₁ * NumericalAnalysis.cellNormSq M h
                (Φ (n.1 + 1) - exactGrid M h φ (pt.nodes n.succ)) ≤
              C₁ * Real.exp (C₂ * T) * (pt.maxStep ^ 4 + h ^ 4) := by
  have hmbp := hφ.abs_le_one_of_init_nonneg (fun _ _ ↦ zero_le_one) hinit_mbp
  obtain ⟨Mt1, Mt2, Mt3, _Mx2, _My2, Mx4, My4, Mt2Lap,
    hMt1_nn, hMt2_nn, hMt3_nn, _hMx2_nn, _hMy2_nn, hMx4_nn, _hMy4_nn, hMt2Lap_nn, hderiv⟩ :=
    hφ.exists_derivative_bounds hreg
  set K₀ : ℝ := 6 * (S₁ ^ 2 + 4)
  set K_tau2 : ℝ := 6 * LΩ ^ 2 * (S₁ ^ 2 * Mt1 ^ 2 / 4 + Mt1 ^ 2 + Mt2 ^ 2 / 16)
  set K_h4 : ℝ := 6 * ε ^ 4 * LΩ ^ 2 * (max Mx4 My4 ^ 2 / 36)
  set M_tau4 : ℝ := 6 * LΩ ^ 2 *
    (S₁ ^ 2 * Mt2 ^ 2 / 64 + S₂ ^ 2 * Mt1 ^ 2 + Mt3 ^ 2 / 576 + ε ^ 4 * Mt2Lap ^ 2 / 32)
  set M_h4 : ℝ := 6 * ε ^ 4 * LΩ ^ 2 * (max Mx4 My4 ^ 2 / 18)
  set C₂ : ℝ := K₀ * (1 + (K₀ / 2) * T ^ 2)
  set B₀ : ℝ := max ((K₀ / 2) * K_tau2 + M_tau4 / 2) ((K₀ / 2) * K_h4 * T ^ 2 + M_h4 / 2)
  set C₁ : ℝ := B₀ * T
  have hC₂_nn : 0 ≤ C₂ := by positivity
  have hB₀_nn : 0 ≤ B₀ := le_trans (by positivity) (le_max_left _ _)
  have hC₁_nn : 0 ≤ C₁ := mul_nonneg hB₀_nn hφ.T_pos.le
  refine ⟨C₁, C₂, hC₁_nn, hC₂_nn, fun {M N} hM pt hS₂ Φ Φhalf hinit htraj n ↦ ?_⟩
  set h : ℝ := LΩ / (M : ℝ)
  have hS₂_nn : 0 ≤ S₂ := le_trans (sq_nonneg _) hS₂
  have hΦ0_bd : NumericalAnalysis.gridLinftyNorm (Φ 0) ≤ 1 := by
    rw [hinit]
    exact gridLinftyNorm_exactGrid_le_one hφ.LΩ_pos hinit_mbp M
  obtain ⟨hΦ_mbp, hΦhalf_mbp⟩ :=
    constantMobility_cn_mbp pt hφ.LΩ_pos hM hS₁ hS₂ hΦ0_bd htraj
  let u : ℕ → ℝ := fun k ↦
    if hk : k < N + 1 then
      let err := Φ k - exactGrid M h φ (pt.nodes ⟨k, hk⟩)
      ε ^ 2 * NumericalAnalysis.gradNormSq M h err +
        S₁ * NumericalAnalysis.cellNormSq M h err
    else 0
  let a : ℕ → ℝ := fun k ↦ if hk : k < N then C₂ * pt.step ⟨k, hk⟩ else 0
  let b : ℕ → ℝ := fun k ↦
    if hk : k < N then (B₀ * (pt.maxStep ^ 4 + h ^ 4)) * pt.step ⟨k, hk⟩ else 0
  have hu0 : u 0 = 0 := by
    have herr0 : Φ 0 - exactGrid M h φ (pt.nodes 0) = (fun _ ↦ 0) := by
      ext p; rw [Pi.sub_apply, pt.zero_eq, hinit, sub_self]
    dsimp only [u]
    rw [dite_eq_left (Nat.zero_lt_succ N),
      show (⟨0, Nat.zero_lt_succ N⟩ : Fin (N + 1)) = 0 from rfl,
      herr0, NumericalAnalysis.gradNormSq_const, mul_zero, zero_add,
      NumericalAnalysis.cellNormSq_apply]
    simp
  have ha_nn : ∀ k < n.1 + 1, 0 ≤ a k := fun k hk ↦ by
    have hkN : k < N := lt_of_lt_of_le hk (Nat.succ_le_of_lt n.isLt)
    dsimp only [a]; rw [dite_eq_left hkN]; exact mul_nonneg hC₂_nn (pt.step_pos ⟨k, hkN⟩).le
  have hb_nn : ∀ k < n.1 + 1, 0 ≤ b k := fun k hk ↦ by
    have hkN : k < N := lt_of_lt_of_le hk (Nat.succ_le_of_lt n.isLt)
    dsimp only [b]; rw [dite_eq_left hkN]
    exact mul_nonneg (mul_nonneg hB₀_nn (by positivity)) (pt.step_pos ⟨k, hkN⟩).le
  have hstep_rec : ∀ k < n.1 + 1, u (k + 1) ≤ (1 + a k) * u k + b k := by
    intro k hk
    have hkN : k < N := lt_of_lt_of_le hk (Nat.succ_le_of_lt n.isLt)
    dsimp only [u, a, b]
    rw [dite_eq_left (Nat.succ_lt_succ hkN), dite_eq_left (Nat.lt_succ_of_lt hkN),
      dite_eq_left hkN, dite_eq_left hkN, mul_right_comm B₀ (pt.maxStep ^ 4 + h ^ 4)]
    exact fullStep_error_H1_step_le hφ hreg hmbp hS₁ hS₂_nn hMt1_nn hMt2_nn hMt3_nn hMx4_nn
      hMt2Lap_nn
      (fun x hx y hy t ht ↦ (hderiv x hx y hy t ht).1)
      (fun x hx y hy t ht ↦ (hderiv x hx y hy t ht).2.1)
      (fun x hx y hy t ht ↦ (hderiv x hx y hy t ht).2.2.1)
      (fun x hx y hy t ht ↦ (hderiv x hx y hy t ht).2.2.2.2.2.1)
      (fun x hx y hy t ht ↦ (hderiv x hx y hy t ht).2.2.2.2.2.2.1)
      (fun x hx y hy t ht ↦ (hderiv x hx y hy t ht).2.2.2.2.2.2.2)
      hM pt ⟨k, hkN⟩ (hΦ_mbp k (Nat.le_of_lt hkN)) (hΦhalf_mbp ⟨k, hkN⟩) (htraj ⟨k, hkN⟩)
  have hgr := NumericalAnalysis.discrete_gronwall_step_le
    (hu0.symm ▸ le_rfl) ha_nn hb_nn hstep_rec
  have ha_sum_le : ∑ k ∈ Finset.range (n.1 + 1), a k ≤ C₂ * T :=
    sum_weighted_step_le_total C₂ hC₂_nn pt (n.1 + 1) (Nat.succ_le_of_lt n.isLt)
  have hb_sum_le : ∑ k ∈ Finset.range (n.1 + 1), b k ≤ C₁ * (pt.maxStep ^ 4 + h ^ 4) :=
    (sum_weighted_step_le_total (B₀ * (pt.maxStep ^ 4 + h ^ 4))
      (mul_nonneg hB₀_nn (by positivity)) pt (n.1 + 1)
      (Nat.succ_le_of_lt n.isLt)).trans_eq (by dsimp only [C₁]; ring)
  have hexp_le := Real.exp_le_exp.2 ha_sum_le
  have hu_n1 : u (n.1 + 1) =
      ε ^ 2 * NumericalAnalysis.gradNormSq M h (Φ (n.1 + 1) - exactGrid M h φ (pt.nodes n.succ)) +
        S₁ * NumericalAnalysis.cellNormSq M h
          (Φ (n.1 + 1) - exactGrid M h φ (pt.nodes n.succ)) := by
    dsimp only [u]; rw [dite_eq_left (Nat.succ_lt_succ n.isLt)]; rfl
  rw [hu_n1, hu0, zero_add] at hgr
  exact (hgr.trans (mul_le_mul hb_sum_le hexp_le (Real.exp_pos _).le
    (mul_nonneg hC₁_nn (by positivity)))).trans_eq (by ring)

/-- Discrete $H^1_h$ error estimate for all time levels `0 ≤ n ≤ N` in the constant mobility case,
for fixed `S₂`, with constants `C₁, C₂ ≥ 0` independent of the temporal partition `(N, pt)` and any
spatial mesh size `M` satisfying `(S₁ / 4 + ε^2 / (LΩ / M)^2)^2 ≤ S₂`. -/
theorem constantMobility_H1_error_estimate_le
    {LΩ T ε S₁ : ℝ} (S₂ : ℝ) {φ : ℝ × ℝ × ℝ → ℝ}
    (hφ : IsAllenCahnSolution LΩ T ε (fun _ ↦ 1) φ)
    (hreg : HasSection3Regularity LΩ T φ)
    (hinit_mbp : ∀ x ∈ Set.Icc 0 LΩ, ∀ y ∈ Set.Icc 0 LΩ, |φ (x, y, 0)| ≤ 1)
    (hS₁ : 2 ≤ S₁) :
    ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
      ∀ {M N : ℕ}, 0 < M → ∀ (pt : TimePartition T N),
        (S₁ / 4 + ε ^ 2 / (LΩ / (M : ℝ)) ^ 2) ^ 2 ≤ S₂ →
        ∀ (Φ Φhalf : ℕ → Fin M × Fin M → ℝ),
          Φ 0 = exactGrid M (LΩ / (M : ℝ)) φ 0 →
          IsCNTrajectory LΩ T ε M (fun _ ↦ 1) S₁ S₂ pt Φ Φhalf →
          ∀ n : ℕ, ∀ hn : n ≤ N,
            let h : ℝ := LΩ / (M : ℝ)
            let err := Φ n - exactGrid M h φ (pt.nodes ⟨n, Nat.lt_succ_of_le hn⟩)
            ε ^ 2 * NumericalAnalysis.gradNormSq M h err +
              S₁ * NumericalAnalysis.cellNormSq M h err ≤
              C₁ * Real.exp (C₂ * T) * (pt.maxStep ^ 4 + h ^ 4) := by
  obtain ⟨C₁, C₂, hC₁, hC₂, herr⟩ :=
    constantMobility_H1_error_estimate S₂ hφ hreg hinit_mbp hS₁
  refine ⟨C₁, C₂, hC₁, hC₂, fun {M N} hM pt hS₂ Φ Φhalf hinit htraj n hn ↦ ?_⟩
  cases n with
  | zero =>
    intro h err
    have herr0 : err = (fun _ ↦ 0) := by
      ext p; dsimp only [err]
      rw [Pi.sub_apply, show (⟨0, Nat.lt_succ_of_le hn⟩ : Fin (N + 1)) = 0 from rfl,
        pt.zero_eq, hinit, sub_self]
    rw [herr0, NumericalAnalysis.gradNormSq_const, mul_zero, zero_add,
      NumericalAnalysis.cellNormSq_apply]
    simp only [zero_pow two_ne_zero, Finset.sum_const_zero, mul_zero]
    exact mul_nonneg (mul_nonneg hC₁ (Real.exp_pos (C₂ * T)).le) (by positivity)
  | succ k => exact herr hM pt hS₂ Φ Φhalf hinit htraj ⟨k, hn⟩

/-- Fixed-spatial-mesh discrete $H^1_h$ error estimate for the linear doubly stabilized
Crank–Nicolson scheme in the constant mobility case, with constants `C₁, C₂ ≥ 0` uniform over all
temporal partitions `(N, pt)` and trajectories `(Φ, Φhalf)`. -/
theorem constantMobility_H1_error_estimate_of_mesh
    {LΩ T ε : ℝ} {M : ℕ} (hM : 0 < M)
    {S₁ S₂ : ℝ} {φ : ℝ × ℝ × ℝ → ℝ}
    (hφ : IsAllenCahnSolution LΩ T ε (fun _ ↦ 1) φ)
    (hreg : HasSection3Regularity LΩ T φ)
    (hinit_mbp : ∀ x ∈ Set.Icc 0 LΩ, ∀ y ∈ Set.Icc 0 LΩ, |φ (x, y, 0)| ≤ 1)
    (hS₁ : 2 ≤ S₁) (hS₂ : (S₁ / 4 + ε ^ 2 / (LΩ / (M : ℝ)) ^ 2) ^ 2 ≤ S₂) :
    ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
      ∀ {N : ℕ} (pt : TimePartition T N) {Φ Φhalf : ℕ → Fin M × Fin M → ℝ},
        Φ 0 = exactGrid M (LΩ / (M : ℝ)) φ 0 →
        IsCNTrajectory LΩ T ε M (fun _ ↦ 1) S₁ S₂ pt Φ Φhalf →
        ∀ n : Fin N,
          let h : ℝ := LΩ / (M : ℝ)
          ε ^ 2 * NumericalAnalysis.gradNormSq M h
              (Φ (n.1 + 1) - exactGrid M h φ (pt.nodes n.succ)) +
            S₁ * NumericalAnalysis.cellNormSq M h
              (Φ (n.1 + 1) - exactGrid M h φ (pt.nodes n.succ)) ≤
            C₁ * Real.exp (C₂ * T) * (pt.maxStep ^ 4 + h ^ 4) := by
  obtain ⟨C₁, C₂, hC₁, hC₂, herr⟩ :=
    constantMobility_H1_error_estimate S₂ hφ hreg hinit_mbp hS₁
  exact ⟨C₁, C₂, hC₁, hC₂, fun {_N} pt {Φ Φhalf} hinit htraj ↦
    herr hM pt hS₂ Φ Φhalf hinit htraj⟩

/-- Fixed-spatial-mesh discrete $H^1_h$ error estimate for all time levels `0 ≤ n ≤ N` in the
constant mobility case, with constants `C₁, C₂ ≥ 0` uniform over all temporal partitions `(N, pt)`
and trajectories `(Φ, Φhalf)`. -/
theorem constantMobility_H1_error_estimate_of_mesh_le
    {LΩ T ε : ℝ} {M : ℕ} (hM : 0 < M)
    {S₁ S₂ : ℝ} {φ : ℝ × ℝ × ℝ → ℝ}
    (hφ : IsAllenCahnSolution LΩ T ε (fun _ ↦ 1) φ)
    (hreg : HasSection3Regularity LΩ T φ)
    (hinit_mbp : ∀ x ∈ Set.Icc 0 LΩ, ∀ y ∈ Set.Icc 0 LΩ, |φ (x, y, 0)| ≤ 1)
    (hS₁ : 2 ≤ S₁) (hS₂ : (S₁ / 4 + ε ^ 2 / (LΩ / (M : ℝ)) ^ 2) ^ 2 ≤ S₂) :
    ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
      ∀ {N : ℕ} (pt : TimePartition T N) {Φ Φhalf : ℕ → Fin M × Fin M → ℝ},
        Φ 0 = exactGrid M (LΩ / (M : ℝ)) φ 0 →
        IsCNTrajectory LΩ T ε M (fun _ ↦ 1) S₁ S₂ pt Φ Φhalf →
        ∀ n : ℕ, ∀ hn : n ≤ N,
          let h : ℝ := LΩ / (M : ℝ)
          let err := Φ n - exactGrid M h φ (pt.nodes ⟨n, Nat.lt_succ_of_le hn⟩)
          ε ^ 2 * NumericalAnalysis.gradNormSq M h err + S₁ * NumericalAnalysis.cellNormSq M h err ≤
            C₁ * Real.exp (C₂ * T) * (pt.maxStep ^ 4 + h ^ 4) := by
  obtain ⟨C₁, C₂, hC₁, hC₂, herr⟩ :=
    constantMobility_H1_error_estimate_le S₂ hφ hreg hinit_mbp hS₁
  exact ⟨C₁, C₂, hC₁, hC₂, fun {_N} pt {Φ Φhalf} hinit htraj ↦
    herr hM pt hS₂ Φ Φhalf hinit htraj⟩

/-! ### 4. Discrete Energy Stability (Theorem 3.2) -/

private lemma constantMobility_energy_step_raw {M : ℕ} {h ε S₁ S₂ τ : ℝ}
    (hτ : 0 < τ) (hS₂_quarter : 1 / 4 ≤ S₂)
    {Φ0 Φhalf_n Φ1 : Fin M × Fin M → ℝ}
    (hΦhalf_bd : NumericalAnalysis.gridLinftyNorm Φhalf_n ≤ 1)
    (hΦ1_bd : NumericalAnalysis.gridLinftyNorm Φ1 ≤ 1)
    (hcn : IsCNStep M h ε (fun _ ↦ 1) S₁ S₂ τ Φ0 Φhalf_n Φ1) :
    discreteFreeEnergy M h ε Φ1 - discreteFreeEnergy M h ε Φ0 ≤
      4 * τ * NumericalAnalysis.cellNormSq M h (Φ1 - Φhalf_n) +
        S₁ ^ 2 * τ * NumericalAnalysis.cellNormSq M h
          (fun p ↦ (Φ1 p + Φ0 p) / 2 - Φhalf_n p) := by
  let D : Fin M × Fin M → ℝ := Φ1 - Φ0
  have hinner_eq : NumericalAnalysis.cellInner M h
      (fun p ↦ (Φ1 p - Φ0 p) / τ - ε ^ 2 * (1 : ℝ) *
          NumericalAnalysis.neumannLaplacian2DApply M h ((1 / 2 : ℝ) • (Φ1 + Φ0)) p +
        allenCahnReaction (fun _ ↦ 1) (Φhalf_n p) +
        S₁ * ((Φ1 p + Φ0 p) / 2 - Φhalf_n p) + S₂ * τ * (Φ1 p - Φ0 p)) D = 0 := by
    rw [NumericalAnalysis.cellInner_apply]
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun p _ ↦ ?_)
    rw [(isCNStep_def M h ε (fun _ ↦ 1) S₁ S₂ τ Φ0 Φhalf_n Φ1).1 hcn |>.2 p, zero_mul]
  have hsplit :
      (fun p ↦ (Φ1 p - Φ0 p) / τ - ε ^ 2 * (1 : ℝ) *
          NumericalAnalysis.neumannLaplacian2DApply M h ((1 / 2 : ℝ) • (Φ1 + Φ0)) p +
        allenCahnReaction (fun _ ↦ 1) (Φhalf_n p) +
        S₁ * ((Φ1 p + Φ0 p) / 2 - Φhalf_n p) + S₂ * τ * (Φ1 p - Φ0 p)) =
      (1 / τ + S₂ * τ) • D -
        ε ^ 2 • NumericalAnalysis.neumannLaplacian2DApply M h ((1 / 2 : ℝ) • (Φ1 + Φ0)) +
        (fun p ↦ doubleWellDeriv (Φhalf_n p)) + S₁ • (fun p ↦ (Φ1 p + Φ0 p) / 2 - Φhalf_n p) := by
    ext p
    simp only [D, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, allenCahnReaction_def,
      one_mul]; ring
  rw [hsplit, NumericalAnalysis.cellInner_add_left, NumericalAnalysis.cellInner_add_left,
    NumericalAnalysis.cellInner_sub_left, NumericalAnalysis.cellInner_smul_left,
    NumericalAnalysis.cellInner_smul_left, NumericalAnalysis.cellInner_smul_left,
    cellInner_neumannLaplacian_half_add_sub] at hinner_eq
  change (1 / τ + S₂ * τ) * NumericalAnalysis.cellNormSq M h D -
      ε ^ 2 * (-(1 / 2 : ℝ) * (NumericalAnalysis.gradNormSq M h Φ1 -
        NumericalAnalysis.gradNormSq M h Φ0)) +
      NumericalAnalysis.cellInner M h (fun p ↦ doubleWellDeriv (Φhalf_n p)) D +
      S₁ * NumericalAnalysis.cellInner M h (fun p ↦ (Φ1 p + Φ0 p) / 2 - Φhalf_n p) D =
    0 at hinner_eq
  have hpot : h ^ 2 * ∑ p : Fin M × Fin M, (doubleWell (Φ1 p) - doubleWell (Φ0 p)) ≤
      NumericalAnalysis.cellInner M h (fun p ↦ doubleWellDeriv (Φ1 p)) D +
        (1 / 2 : ℝ) * NumericalAnalysis.cellNormSq M h D := by
    have hsum_le : h ^ 2 * ∑ p : Fin M × Fin M, (doubleWell (Φ1 p) - doubleWell (Φ0 p)) ≤
        h ^ 2 * ∑ p : Fin M × Fin M, (doubleWellDeriv (Φ1 p) * D p + D p ^ 2 / 2) :=
      mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun p _ ↦ doubleWell_sub_le_mul_sub (Φ1 p) (Φ0 p)) (sq_nonneg h)
    have hrhs_eq :
        h ^ 2 * ∑ p : Fin M × Fin M, (doubleWellDeriv (Φ1 p) * D p + D p ^ 2 / 2) =
          NumericalAnalysis.cellInner M h (fun p ↦ doubleWellDeriv (Φ1 p)) D +
            (1 / 2 : ℝ) * NumericalAnalysis.cellNormSq M h D := by
      rw [NumericalAnalysis.cellInner_apply, NumericalAnalysis.cellNormSq_apply,
        Finset.sum_add_distrib, ← Finset.sum_div]; ring
    linarith [hsum_le, hrhs_eq]
  have hΦhalf_mem : ∀ p, Φhalf_n p ∈ Set.Icc (-1 : ℝ) 1 := fun p ↦
    abs_le.1 ((NumericalAnalysis.abs_apply_le_gridLinftyNorm Φhalf_n p).trans hΦhalf_bd)
  have hΦ1_mem : ∀ p, Φ1 p ∈ Set.Icc (-1 : ℝ) 1 := fun p ↦
    abs_le.1 ((NumericalAnalysis.abs_apply_le_gridLinftyNorm Φ1 p).trans hΦ1_bd)
  have hyoung1 : NumericalAnalysis.cellInner M h
      (fun p ↦ doubleWellDeriv (Φ1 p) - doubleWellDeriv (Φhalf_n p)) D ≤
      4 * τ * NumericalAnalysis.cellNormSq M h (Φ1 - Φhalf_n) +
        (1 / (4 * τ)) * NumericalAnalysis.cellNormSq M h D := by
    have hy := young_cellInner_four_tau_le M h hτ
      (fun p ↦ doubleWellDeriv (Φ1 p) - doubleWellDeriv (Φhalf_n p)) D
    have hnorm : NumericalAnalysis.cellNormSq M h
        (fun p ↦ doubleWellDeriv (Φ1 p) - doubleWellDeriv (Φhalf_n p)) ≤
        4 * NumericalAnalysis.cellNormSq M h (Φ1 - Φhalf_n) := by
      rw [NumericalAnalysis.cellNormSq_apply, NumericalAnalysis.cellNormSq_apply]
      have hsum : (∑ p : Fin M × Fin M,
          (doubleWellDeriv (Φ1 p) - doubleWellDeriv (Φhalf_n p)) ^ 2) ≤
          4 * ∑ p : Fin M × Fin M, (Φ1 - Φhalf_n) p ^ 2 := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun p _ ↦ by
          simpa only [Pi.sub_apply] using sq_doubleWellDeriv_sub_le (hΦ1_mem p) (hΦhalf_mem p)
      linarith [mul_le_mul_of_nonneg_left hsum (sq_nonneg h)]
    nlinarith [hy, hnorm, hτ]
  have hyoung2 : -S₁ * NumericalAnalysis.cellInner M h
      (fun p ↦ (Φ1 p + Φ0 p) / 2 - Φhalf_n p) D ≤
      S₁ ^ 2 * τ * NumericalAnalysis.cellNormSq M h (fun p ↦ (Φ1 p + Φ0 p) / 2 - Φhalf_n p) +
        (1 / (4 * τ)) * NumericalAnalysis.cellNormSq M h D := by
    have hfn : (-S₁) • (fun p ↦ (Φ1 p + Φ0 p) / 2 - Φhalf_n p) =
        fun p ↦ -S₁ * ((Φ1 p + Φ0 p) / 2 - Φhalf_n p) := rfl
    have hy := young_cellInner_four_tau_le M h hτ
      (fun p ↦ -S₁ * ((Φ1 p + Φ0 p) / 2 - Φhalf_n p)) D
    have hinner_s : -S₁ * NumericalAnalysis.cellInner M h
        (fun p ↦ (Φ1 p + Φ0 p) / 2 - Φhalf_n p) D =
        NumericalAnalysis.cellInner M h (fun p ↦ -S₁ * ((Φ1 p + Φ0 p) / 2 - Φhalf_n p)) D := by
      rw [← hfn, NumericalAnalysis.cellInner_smul_left]
    have hnorm_s : NumericalAnalysis.cellNormSq M h
        (fun p ↦ -S₁ * ((Φ1 p + Φ0 p) / 2 - Φhalf_n p)) =
        S₁ ^ 2 * NumericalAnalysis.cellNormSq M h (fun p ↦ (Φ1 p + Φ0 p) / 2 - Φhalf_n p) := by
      rw [NumericalAnalysis.cellNormSq_apply, NumericalAnalysis.cellNormSq_apply]
      have hsum : (∑ p : Fin M × Fin M, (-S₁ * ((Φ1 p + Φ0 p) / 2 - Φhalf_n p)) ^ 2) =
          S₁ ^ 2 * ∑ p : Fin M × Fin M, ((Φ1 p + Φ0 p) / 2 - Φhalf_n p) ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ ↦ by ring
      rw [hsum]; ring
    rw [← hinner_s, hnorm_s] at hy; exact hy.trans_eq (by ring)
  have hcoeff_nn : 0 ≤ (1 / (2 * τ) + S₂ * τ - 1 / 2) * NumericalAnalysis.cellNormSq M h D := by
    have hquad : 0 ≤ 1 / (2 * τ) + S₂ * τ - 1 / 2 := by
      have hid : 2 * τ * (1 / (2 * τ) + S₂ * τ - 1 / 2) =
          (1 - τ) ^ 2 / 2 + 1 / 2 + 2 * (S₂ - 1 / 4) * τ ^ 2 := by
        have hτ_ne : τ ≠ 0 := hτ.ne'; field_simp; ring
      nlinarith [sq_nonneg (1 - τ), sq_nonneg τ, hS₂_quarter, hid]
    exact mul_nonneg hquad (NumericalAnalysis.cellNormSq_nonneg M h D)
  have hinner_diff :
      NumericalAnalysis.cellInner M h (fun p ↦ doubleWellDeriv (Φ1 p)) D -
        NumericalAnalysis.cellInner M h (fun p ↦ doubleWellDeriv (Φhalf_n p)) D =
      NumericalAnalysis.cellInner M h
        (fun p ↦ doubleWellDeriv (Φ1 p) - doubleWellDeriv (Φhalf_n p)) D := by
    rw [← NumericalAnalysis.cellInner_sub_left]; rfl
  have hcoeff_D : (1 / (4 * τ)) * NumericalAnalysis.cellNormSq M h D +
      (1 / (4 * τ)) * NumericalAnalysis.cellNormSq M h D -
      (1 / τ + S₂ * τ - 1 / 2) * NumericalAnalysis.cellNormSq M h D =
      -((1 / (2 * τ) + S₂ * τ - 1 / 2) * NumericalAnalysis.cellNormSq M h D) := by
    have hτ_ne : τ ≠ 0 := hτ.ne'; field_simp; ring
  rw [discreteFreeEnergy_apply, discreteFreeEnergy_apply]
  have hmul_w : h ^ 2 * ∑ p : Fin M × Fin M, doubleWell (Φ1 p) -
      h ^ 2 * ∑ p : Fin M × Fin M, doubleWell (Φ0 p) =
      h ^ 2 * ∑ p : Fin M × Fin M, (doubleWell (Φ1 p) - doubleWell (Φ0 p)) := by
    rw [← mul_sub, Finset.sum_sub_distrib]
  linarith [hinner_eq, hpot, hyoung1, hyoung2, hcoeff_nn, hinner_diff, hcoeff_D, hmul_w]

private lemma constantMobility_energy_step_bound {LΩ T ε S₁ S₂ : ℝ} {φ : ℝ × ℝ × ℝ → ℝ}
    (hφ : IsAllenCahnSolution LΩ T ε (fun _ ↦ 1) φ) (hreg : HasSection3Regularity LΩ T φ)
    (hmbp : ∀ x ∈ Set.Icc 0 LΩ, ∀ y ∈ Set.Icc 0 LΩ, ∀ t ∈ Set.Icc 0 T, |φ (x, y, t)| ≤ 1)
    (hS₁ : 2 ≤ S₁) {Mt1 Mt2 Mx4 My4 C₁ C₂ : ℝ}
    (hMt1_nn : 0 ≤ Mt1) (hMt2_nn : 0 ≤ Mt2) (hMx4_nn : 0 ≤ Mx4) (hC₁ : 0 ≤ C₁)
    (hMt1 : ∀ x ∈ Set.Icc 0 LΩ, ∀ y ∈ Set.Icc 0 LΩ, ∀ t ∈ Set.Icc 0 T,
      |derivWithin (fun s ↦ φ (x, y, s)) (Set.Icc 0 T) t| ≤ Mt1)
    (hMt2 : ∀ x ∈ Set.Icc 0 LΩ, ∀ y ∈ Set.Icc 0 LΩ, ∀ t ∈ Set.Icc 0 T,
      |iteratedDerivWithin 2 (fun s ↦ φ (x, y, s)) (Set.Icc 0 T) t| ≤ Mt2)
    (hMx4 : ∀ x ∈ Set.Icc 0 LΩ, ∀ y ∈ Set.Icc 0 LΩ, ∀ t ∈ Set.Icc 0 T,
      |iteratedDerivWithin 4 (fun ξ ↦ φ (ξ, y, t)) (Set.Icc 0 LΩ) x| ≤ Mx4)
    (hMy4 : ∀ x ∈ Set.Icc 0 LΩ, ∀ y ∈ Set.Icc 0 LΩ, ∀ t ∈ Set.Icc 0 T,
      |iteratedDerivWithin 4 (fun η ↦ φ (x, η, t)) (Set.Icc 0 LΩ) y| ≤ My4)
    {M N : ℕ} (hM : 0 < M) (pt : TimePartition T N)
    (hS₂ : (S₁ / 4 + ε ^ 2 / (LΩ / (M : ℝ)) ^ 2) ^ 2 ≤ S₂)
    {Φ Φhalf : ℕ → Fin M × Fin M → ℝ}
    (hΦ_mbp : ∀ n ≤ N, NumericalAnalysis.gridLinftyNorm (Φ n) ≤ 1)
    (hΦhalf_mbp : ∀ n : Fin N, NumericalAnalysis.gridLinftyNorm (Φhalf n.1) ≤ 1)
    (herr_le : ∀ n : ℕ, ∀ hn : n ≤ N,
      let h : ℝ := LΩ / (M : ℝ)
      let err := Φ n - exactGrid M h φ (pt.nodes ⟨n, Nat.lt_succ_of_le hn⟩)
      ε ^ 2 * NumericalAnalysis.gradNormSq M h err +
        S₁ * NumericalAnalysis.cellNormSq M h err ≤
        C₁ * Real.exp (C₂ * T) * (pt.maxStep ^ 4 + h ^ 4))
    (htraj : IsCNTrajectory LΩ T ε M (fun _ ↦ 1) S₁ S₂ pt Φ Φhalf) (k : Fin N) :
    let h : ℝ := LΩ / (M : ℝ)
    let M_err : ℝ := C₁ * Real.exp (C₂ * T) * max 1 (T ^ 2)
    let K₀ : ℝ := 6 * (S₁ ^ 2 + 4)
    let K_tau2 : ℝ := 6 * LΩ ^ 2 * (S₁ ^ 2 * Mt1 ^ 2 / 4 + Mt1 ^ 2 + Mt2 ^ 2 / 16)
    let K_h4 : ℝ := 6 * ε ^ 4 * LΩ ^ 2 * (max Mx4 My4 ^ 2 / 36)
    let M_half : ℝ := (2 + K₀ * T ^ 2) * M_err + K_tau2 * T ^ 2 + K_h4 * T ^ 2
    let C : ℝ := 4 * (3 * M_err + 3 * (LΩ ^ 2 * Mt1 ^ 2 / 4) + 3 * M_half) +
      S₁ ^ 2 * (2 * M_err + 4 * (LΩ ^ 2 * Mt2 ^ 2 / 64) * T ^ 2 + 4 * M_half)
    discreteFreeEnergy M h ε (Φ (k.1 + 1)) - discreteFreeEnergy M h ε (Φ k.1) ≤
      C * pt.step k * (h ^ 4 + pt.maxStep ^ 2) := by
  intro h M_err K₀ K_tau2 K_h4 M_half C
  set τ : ℝ := pt.step k
  have hτ : 0 < τ := pt.step_pos k
  have hS1_nn : 0 ≤ S₁ := by linarith
  have hS₂_quarter : 1 / 4 ≤ S₂ := by
    have hge : (1 / 2 : ℝ) ≤ S₁ / 4 + ε ^ 2 / h ^ 2 := by
      have h1 : (1 / 2 : ℝ) ≤ S₁ / 4 := by linarith
      have h2 : 0 ≤ ε ^ 2 / h ^ 2 := by positivity
      linarith
    have hsq : (1 / 4 : ℝ) ≤ (S₁ / 4 + ε ^ 2 / h ^ 2) ^ 2 := by nlinarith
    exact le_trans hsq hS₂
  have htau2_le_max2 : τ ^ 2 ≤ pt.maxStep ^ 2 := pow_le_pow_left₀ hτ.le (pt.step_le_maxStep k) 2
  have htau2_le_T2 : τ ^ 2 ≤ T ^ 2 := pow_le_pow_left₀ hτ.le (timePartition_step_le_terminal pt k) 2
  have hmax4_le := maxStep_pow_four_add_le hφ.T_pos.le pt h
  have herr_at : ∀ (m : ℕ) (hm : m ≤ N),
      NumericalAnalysis.cellNormSq M h
          (Φ m - exactGrid M h φ (pt.nodes ⟨m, Nat.lt_succ_of_le hm⟩)) ≤
        M_err * (h ^ 4 + pt.maxStep ^ 2) := by
    intro m hm
    set em := Φ m - exactGrid M h φ (pt.nodes ⟨m, Nat.lt_succ_of_le hm⟩)
    have h1 : NumericalAnalysis.cellNormSq M h em ≤
        ε ^ 2 * NumericalAnalysis.gradNormSq M h em + S₁ * NumericalAnalysis.cellNormSq M h em := by
      have hcm := NumericalAnalysis.cellNormSq_nonneg M h em
      have hgm : 0 ≤ ε ^ 2 * NumericalAnalysis.gradNormSq M h em :=
        mul_nonneg (sq_nonneg ε) (NumericalAnalysis.gradNormSq_nonneg M h em)
      nlinarith
    have h3 :
        C₁ * Real.exp (C₂ * T) * (pt.maxStep ^ 4 + h ^ 4) ≤ M_err * (h ^ 4 + pt.maxStep ^ 2) :=
      (mul_le_mul_of_nonneg_left hmax4_le
        (mul_nonneg hC₁ (Real.exp_pos (C₂ * T)).le)).trans_eq (by dsimp only [M_err]; ring)
    exact h1.trans ((herr_le m hm).trans h3)
  set Φex0 := exactGrid M h φ (pt.nodes k.castSucc)
  set ΦexHalf := exactGrid M h φ (pt.midpoint k)
  set Φex1 := exactGrid M h φ (pt.nodes k.succ)
  set e0 := Φ k.1 - Φex0
  set ehalf := Φhalf k.1 - ΦexHalf
  set e1 := Φ (k.1 + 1) - Φex1
  have he0_bd : NumericalAnalysis.cellNormSq M h e0 ≤ M_err * (h ^ 4 + pt.maxStep ^ 2) :=
    herr_at k.1 (Nat.le_of_lt k.isLt)
  have he1_bd : NumericalAnalysis.cellNormSq M h e1 ≤ M_err * (h ^ 4 + pt.maxStep ^ 2) :=
    herr_at (k.1 + 1) (Nat.succ_le_of_lt k.isLt)
  have hehalf_bd : NumericalAnalysis.cellNormSq M h ehalf ≤ M_half * (h ^ 4 + pt.maxStep ^ 2) := by
    have hraw := halfStep_error_cellNormSq_le hφ hreg hmbp hS1_nn hMt1_nn hMt2_nn hMx4_nn
      hMt1 hMt2 hMx4 hMy4 hM pt k (hΦ_mbp k.1 (Nat.le_of_lt k.isLt)) (htraj k).1
    have h1 : (2 + K₀ * τ ^ 2) * NumericalAnalysis.cellNormSq M h e0 ≤
        (2 + K₀ * T ^ 2) * (M_err * (h ^ 4 + pt.maxStep ^ 2)) := by
      have hK0_nn : 0 ≤ K₀ := by dsimp only [K₀]; positivity
      exact mul_le_mul (by nlinarith) he0_bd (NumericalAnalysis.cellNormSq_nonneg M h e0)
        (by positivity)
    have htau4_le : τ ^ 4 ≤ T ^ 2 * (h ^ 4 + pt.maxStep ^ 2) :=
      (show τ ^ 4 = τ ^ 2 * τ ^ 2 by ring).symm ▸
        (mul_le_mul htau2_le_T2 htau2_le_max2 (sq_nonneg τ) (sq_nonneg T)).trans
          (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (sq_nonneg T))
    have h2 : K_tau2 * τ ^ 4 ≤ K_tau2 * T ^ 2 * (h ^ 4 + pt.maxStep ^ 2) :=
      (mul_le_mul_of_nonneg_left htau4_le (by dsimp only [K_tau2]; positivity)).trans_eq (by ring)
    have h3 : K_h4 * τ ^ 2 * h ^ 4 ≤ K_h4 * T ^ 2 * (h ^ 4 + pt.maxStep ^ 2) :=
      ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htau2_le_T2
        (by dsimp only [K_h4]; positivity)) (by positivity)).trans
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) (by positivity)))
    have hraw' : NumericalAnalysis.cellNormSq M h ehalf ≤
        (2 + K₀ * τ ^ 2) * NumericalAnalysis.cellNormSq M h e0 +
          K_tau2 * τ ^ 4 + K_h4 * τ ^ 2 * h ^ 4 := by
      simpa only [K₀, K_tau2, K_h4] using hraw
    have hMhalf_eq : M_half * (h ^ 4 + pt.maxStep ^ 2) =
        (2 + K₀ * T ^ 2) * (M_err * (h ^ 4 + pt.maxStep ^ 2)) +
          K_tau2 * T ^ 2 * (h ^ 4 + pt.maxStep ^ 2) + K_h4 * T ^ 2 * (h ^ 4 + pt.maxStep ^ 2) := by
      dsimp only [M_half]; ring
    linarith [hraw', h1, h2, h3, hMhalf_eq]
  have hdiff1_bd : NumericalAnalysis.cellNormSq M h (Φ (k.1 + 1) - Φhalf k.1) ≤
      (3 * M_err + 3 * (LΩ ^ 2 * Mt1 ^ 2 / 4) + 3 * M_half) * (h ^ 4 + pt.maxStep ^ 2) := by
    have heq : Φ (k.1 + 1) - Φhalf k.1 = fun p ↦ e1 p + (Φex1 - ΦexHalf) p - ehalf p := by
      ext p; simp only [e1, ehalf, Pi.sub_apply]; ring
    have hsum_pt := heq ▸ cellNormSq_add_sub_le M h e1 (Φex1 - ΦexHalf) ehalf
    have hinc := cellNormSq_exactGrid_sub_le hφ hMt1_nn hMt1 hM
      (Set.Ioo_subset_Icc_self (pt.midpoint_mem_Ioo_terminal k))
      (pt.nodes_mem_Icc k.succ) (half_pos hτ).le (abs_succ_sub_midpoint pt k).le
    rw [show LΩ ^ 2 * Mt1 ^ 2 * (τ / 2) ^ 2 = (LΩ ^ 2 * Mt1 ^ 2 / 4) * τ ^ 2 by ring] at hinc
    have hinc' : NumericalAnalysis.cellNormSq M h (Φex1 - ΦexHalf) ≤
        (LΩ ^ 2 * Mt1 ^ 2 / 4) * (h ^ 4 + pt.maxStep ^ 2) :=
      hinc.trans (mul_le_mul_of_nonneg_left
        (htau2_le_max2.trans (le_add_of_nonneg_left (by positivity))) (by positivity))
    linarith [hsum_pt, he1_bd, hinc', hehalf_bd]
  have hdiff2_bd : NumericalAnalysis.cellNormSq M h
      (fun p ↦ (Φ (k.1 + 1) p + Φ k.1 p) / 2 - Φhalf k.1 p) ≤
      (2 * M_err + 4 * (LΩ ^ 2 * Mt2 ^ 2 / 64) * T ^ 2 + 4 * M_half) *
        (h ^ 4 + pt.maxStep ^ 2) := by
    set M₀ : Fin M × Fin M → ℝ := fun p ↦ (Φex1 p + Φex0 p) / 2 - ΦexHalf p
    have heq : (fun p ↦ (Φ (k.1 + 1) p + Φ k.1 p) / 2 - Φhalf k.1 p) =
        fun p ↦ (e1 p + e0 p) / 2 + M₀ p - ehalf p := by
      ext p; simp only [e1, e0, ehalf, M₀, Pi.sub_apply]; ring
    have hsum_pt := heq ▸ cellNormSq_half_add_sub_le M h e1 e0 M₀ ehalf
    have hmid := cellNormSq_exactGrid_midpoint_avg_sub_le hφ hMt2_nn hMt2 hM pt k
    have htau4_le : τ ^ 4 ≤ T ^ 2 * (h ^ 4 + pt.maxStep ^ 2) :=
      (show τ ^ 4 = τ ^ 2 * τ ^ 2 by ring).symm ▸
        (mul_le_mul htau2_le_T2 htau2_le_max2 (sq_nonneg τ) (sq_nonneg T)).trans
          (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (sq_nonneg T))
    have hmid' : NumericalAnalysis.cellNormSq M h M₀ ≤
        (LΩ ^ 2 * Mt2 ^ 2 / 64) * T ^ 2 * (h ^ 4 + pt.maxStep ^ 2) :=
      (hmid.trans (mul_le_mul_of_nonneg_left htau4_le (by positivity))).trans_eq (by ring)
    linarith [hsum_pt, he1_bd, he0_bd, hmid', hehalf_bd]
  have hraw := constantMobility_energy_step_raw hτ hS₂_quarter
    (hΦhalf_mbp k) (hΦ_mbp (k.1 + 1) (Nat.succ_le_of_lt k.isLt)) (htraj k)
  have htermA : 4 * τ * NumericalAnalysis.cellNormSq M h (Φ (k.1 + 1) - Φhalf k.1) ≤
      4 * (3 * M_err + 3 * (LΩ ^ 2 * Mt1 ^ 2 / 4) + 3 * M_half) * τ * (h ^ 4 + pt.maxStep ^ 2) :=
    (mul_le_mul_of_nonneg_left hdiff1_bd
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hτ.le)).trans_eq (by ring)
  have htermB : S₁ ^ 2 * τ * NumericalAnalysis.cellNormSq M h
        (fun p ↦ (Φ (k.1 + 1) p + Φ k.1 p) / 2 - Φhalf k.1 p) ≤
      S₁ ^ 2 * (2 * M_err + 4 * (LΩ ^ 2 * Mt2 ^ 2 / 64) * T ^ 2 + 4 * M_half) * τ *
        (h ^ 4 + pt.maxStep ^ 2) :=
    (mul_le_mul_of_nonneg_left hdiff2_bd (mul_nonneg (sq_nonneg S₁) hτ.le)).trans_eq (by ring)
  have hC_eq : C * τ * (h ^ 4 + pt.maxStep ^ 2) =
      4 * (3 * M_err + 3 * (LΩ ^ 2 * Mt1 ^ 2 / 4) + 3 * M_half) * τ * (h ^ 4 + pt.maxStep ^ 2) +
        S₁ ^ 2 * (2 * M_err + 4 * (LΩ ^ 2 * Mt2 ^ 2 / 64) * T ^ 2 + 4 * M_half) * τ *
          (h ^ 4 + pt.maxStep ^ 2) := by
    dsimp only [C]; ring
  linarith [hraw, htermA, htermB, hC_eq]

/-- Discrete free-energy stability for the linear doubly stabilized Crank–Nicolson scheme in the
constant mobility case, with a fixed-`S₂` constant `C ≥ 0` uniform across all temporal partitions
`pt` and spatial meshes `M` satisfying `(S₁ / 4 + ε^2 / (LΩ / M)^2)^2 ≤ S₂`. -/
theorem constantMobility_energy_stability
    {LΩ T ε S₁ : ℝ} (S₂ : ℝ) {φ : ℝ × ℝ × ℝ → ℝ}
    (hφ : IsAllenCahnSolution LΩ T ε (fun _ ↦ 1) φ)
    (hreg : HasSection3Regularity LΩ T φ)
    (hinit_mbp : ∀ x ∈ Set.Icc 0 LΩ, ∀ y ∈ Set.Icc 0 LΩ, |φ (x, y, 0)| ≤ 1)
    (hS₁ : 2 ≤ S₁) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {M N : ℕ}, 0 < M → ∀ (pt : TimePartition T N),
        (S₁ / 4 + ε ^ 2 / (LΩ / (M : ℝ)) ^ 2) ^ 2 ≤ S₂ →
        ∀ (Φ Φhalf : ℕ → Fin M × Fin M → ℝ),
          Φ 0 = exactGrid M (LΩ / (M : ℝ)) φ 0 →
          IsCNTrajectory LΩ T ε M (fun _ ↦ 1) S₁ S₂ pt Φ Φhalf →
          ∀ n : Fin N,
            let h : ℝ := LΩ / (M : ℝ)
            discreteFreeEnergy M h ε (Φ (n.1 + 1)) - discreteFreeEnergy M h ε (Φ n.1) ≤
              C * pt.step n * (h ^ 4 + pt.maxStep ^ 2) ∧
            discreteFreeEnergy M h ε (Φ (n.1 + 1)) ≤
              discreteFreeEnergy M h ε (Φ 0) + C * T * (h ^ 4 + pt.maxStep ^ 2) := by
  have hmbp : ∀ x ∈ Set.Icc 0 LΩ, ∀ y ∈ Set.Icc 0 LΩ, ∀ t ∈ Set.Icc 0 T, |φ (x, y, t)| ≤ 1 :=
    hφ.abs_le_one_of_init continuousAt_const continuousAt_const zero_lt_one zero_lt_one hinit_mbp
  obtain ⟨Mt1, Mt2, _Mt3, _Mx2, _My2, Mx4, My4, _Mt2Lap,
    hMt1_nn, hMt2_nn, _hMt3_nn, _hMx2_nn, _hMy2_nn, hMx4_nn, _hMy4_nn, _hMt2Lap_nn, hderiv⟩ :=
    hφ.exists_derivative_bounds hreg
  obtain ⟨C₁, C₂, hC₁, _hC₂, herr_le⟩ :=
    constantMobility_H1_error_estimate_le S₂ hφ hreg hinit_mbp hS₁
  set M_err : ℝ := C₁ * Real.exp (C₂ * T) * max 1 (T ^ 2)
  set K₀ : ℝ := 6 * (S₁ ^ 2 + 4)
  set K_tau2 : ℝ := 6 * LΩ ^ 2 * (S₁ ^ 2 * Mt1 ^ 2 / 4 + Mt1 ^ 2 + Mt2 ^ 2 / 16)
  set K_h4 : ℝ := 6 * ε ^ 4 * LΩ ^ 2 * (max Mx4 My4 ^ 2 / 36)
  set M_half : ℝ := (2 + K₀ * T ^ 2) * M_err + K_tau2 * T ^ 2 + K_h4 * T ^ 2
  set C : ℝ := 4 * (3 * M_err + 3 * (LΩ ^ 2 * Mt1 ^ 2 / 4) + 3 * M_half) +
    S₁ ^ 2 * (2 * M_err + 4 * (LΩ ^ 2 * Mt2 ^ 2 / 64) * T ^ 2 + 4 * M_half)
  have hM_err_nn : 0 ≤ M_err :=
    mul_nonneg (mul_nonneg hC₁ (Real.exp_pos _).le) (le_trans zero_le_one (le_max_left _ _))
  have hM_half_nn : 0 ≤ M_half := by positivity
  have hC_nn : 0 ≤ C := by positivity
  refine ⟨C, hC_nn, fun {M N} hM pt hS₂ Φ Φhalf hinit htraj ↦ ?_⟩
  set h : ℝ := LΩ / (M : ℝ)
  have hΦ0_bd : NumericalAnalysis.gridLinftyNorm (Φ 0) ≤ 1 := by
    rw [hinit]; exact gridLinftyNorm_exactGrid_le_one hφ.LΩ_pos hinit_mbp M
  obtain ⟨hΦ_mbp, hΦhalf_mbp⟩ :=
    constantMobility_cn_mbp pt hφ.LΩ_pos hM hS₁ hS₂ hΦ0_bd htraj
  have hstep_bound : ∀ k : Fin N,
      discreteFreeEnergy M h ε (Φ (k.1 + 1)) - discreteFreeEnergy M h ε (Φ k.1) ≤
        C * pt.step k * (h ^ 4 + pt.maxStep ^ 2) :=
    constantMobility_energy_step_bound hφ hreg hmbp hS₁ hMt1_nn hMt2_nn hMx4_nn hC₁
      (fun x hx y hy t ht ↦ (hderiv x hx y hy t ht).1)
      (fun x hx y hy t ht ↦ (hderiv x hx y hy t ht).2.1)
      (fun x hx y hy t ht ↦ (hderiv x hx y hy t ht).2.2.2.2.2.1)
      (fun x hx y hy t ht ↦ (hderiv x hx y hy t ht).2.2.2.2.2.2.1)
      hM pt hS₂ hΦ_mbp hΦhalf_mbp (herr_le hM pt hS₂ Φ Φhalf hinit htraj) htraj
  intro n
  refine ⟨hstep_bound n, ?_⟩
  let E : ℕ → ℝ := fun k ↦ discreteFreeEnergy M h ε (Φ k)
  let g : ℕ → ℝ := fun k ↦
    if hk : k < N then (C * (h ^ 4 + pt.maxStep ^ 2)) * pt.step ⟨k, hk⟩ else 0
  have htel : E (n.1 + 1) - E 0 = ∑ k ∈ Finset.range (n.1 + 1), (E (k + 1) - E k) :=
    (Finset.sum_range_sub E (n.1 + 1)).symm
  have hsum_le :
      ∑ k ∈ Finset.range (n.1 + 1), (E (k + 1) - E k) ≤ ∑ k ∈ Finset.range (n.1 + 1), g k := by
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hkN : k < N := lt_of_lt_of_le (Finset.mem_range.1 hk) (Nat.succ_le_of_lt n.isLt)
    dsimp only [E, g]; rw [dite_eq_left hkN, mul_right_comm C (h ^ 4 + pt.maxStep ^ 2)]
    exact hstep_bound ⟨k, hkN⟩
  have hsum_N : ∑ k ∈ Finset.range (n.1 + 1), g k ≤ C * T * (h ^ 4 + pt.maxStep ^ 2) :=
    (sum_weighted_step_le_total (C * (h ^ 4 + pt.maxStep ^ 2))
      (mul_nonneg hC_nn (by positivity)) pt (n.1 + 1)
      (Nat.succ_le_of_lt n.isLt)).trans_eq (by ring)
  change E (n.1 + 1) ≤ E 0 + C * T * (h ^ 4 + pt.maxStep ^ 2)
  linarith [htel, hsum_le, hsum_N]

/-- Discrete free-energy stability for all time levels `0 ≤ n ≤ N` in the constant mobility case,
with a fixed-`S₂` constant `C ≥ 0` uniform across all temporal partitions `pt` and admissible
spatial meshes `M`. -/
theorem constantMobility_energy_stability_le
    {LΩ T ε S₁ : ℝ} (S₂ : ℝ) {φ : ℝ × ℝ × ℝ → ℝ}
    (hφ : IsAllenCahnSolution LΩ T ε (fun _ ↦ 1) φ)
    (hreg : HasSection3Regularity LΩ T φ)
    (hinit_mbp : ∀ x ∈ Set.Icc 0 LΩ, ∀ y ∈ Set.Icc 0 LΩ, |φ (x, y, 0)| ≤ 1)
    (hS₁ : 2 ≤ S₁) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {M N : ℕ}, 0 < M → ∀ (pt : TimePartition T N),
        (S₁ / 4 + ε ^ 2 / (LΩ / (M : ℝ)) ^ 2) ^ 2 ≤ S₂ →
        ∀ (Φ Φhalf : ℕ → Fin M × Fin M → ℝ),
          Φ 0 = exactGrid M (LΩ / (M : ℝ)) φ 0 →
          IsCNTrajectory LΩ T ε M (fun _ ↦ 1) S₁ S₂ pt Φ Φhalf →
          ∀ n : ℕ, n ≤ N →
            let h : ℝ := LΩ / (M : ℝ)
            discreteFreeEnergy M h ε (Φ n) ≤
              discreteFreeEnergy M h ε (Φ 0) + C * T * (h ^ 4 + pt.maxStep ^ 2) := by
  obtain ⟨C, hC, hstab⟩ := constantMobility_energy_stability S₂ hφ hreg hinit_mbp hS₁
  refine ⟨C, hC, fun {M N} hM pt hS₂ Φ Φhalf hinit htraj n hn ↦ ?_⟩
  cases n with
  | zero =>
    intro h
    linarith [mul_nonneg (mul_nonneg hC hφ.T_pos.le) (by positivity : 0 ≤ h ^ 4 + pt.maxStep ^ 2)]
  | succ k => exact (hstab hM pt hS₂ Φ Φhalf hinit htraj ⟨k, hn⟩).2

/-- Fixed-spatial-mesh discrete free-energy stability for the linear doubly stabilized
Crank–Nicolson scheme in the constant mobility case, with constant `C ≥ 0` uniform over all
temporal partitions `(N, pt)` and trajectories `(Φ, Φhalf)`. -/
theorem constantMobility_energy_stability_of_mesh
    {LΩ T ε : ℝ} {M : ℕ} (hM : 0 < M)
    {S₁ S₂ : ℝ} {φ : ℝ × ℝ × ℝ → ℝ}
    (hφ : IsAllenCahnSolution LΩ T ε (fun _ ↦ 1) φ)
    (hreg : HasSection3Regularity LΩ T φ)
    (hinit_mbp : ∀ x ∈ Set.Icc 0 LΩ, ∀ y ∈ Set.Icc 0 LΩ, |φ (x, y, 0)| ≤ 1)
    (hS₁ : 2 ≤ S₁) (hS₂ : (S₁ / 4 + ε ^ 2 / (LΩ / (M : ℝ)) ^ 2) ^ 2 ≤ S₂) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {N : ℕ} (pt : TimePartition T N) {Φ Φhalf : ℕ → Fin M × Fin M → ℝ},
        Φ 0 = exactGrid M (LΩ / (M : ℝ)) φ 0 →
        IsCNTrajectory LΩ T ε M (fun _ ↦ 1) S₁ S₂ pt Φ Φhalf →
        ∀ n : Fin N,
          let h : ℝ := LΩ / (M : ℝ)
          discreteFreeEnergy M h ε (Φ (n.1 + 1)) - discreteFreeEnergy M h ε (Φ n.1) ≤
            C * pt.step n * (h ^ 4 + pt.maxStep ^ 2) ∧
          discreteFreeEnergy M h ε (Φ (n.1 + 1)) ≤
            discreteFreeEnergy M h ε (Φ 0) + C * T * (h ^ 4 + pt.maxStep ^ 2) := by
  obtain ⟨C, hC, hstab⟩ := constantMobility_energy_stability S₂ hφ hreg hinit_mbp hS₁
  exact ⟨C, hC, fun {_N} pt {Φ Φhalf} hinit htraj ↦ hstab hM pt hS₂ Φ Φhalf hinit htraj⟩

/-- Fixed-spatial-mesh discrete free-energy stability for all time levels `0 ≤ n ≤ N` in the
constant mobility case, with constant `C ≥ 0` uniform over all temporal partitions `(N, pt)` and
trajectories `(Φ, Φhalf)`. -/
theorem constantMobility_energy_stability_of_mesh_le
    {LΩ T ε : ℝ} {M : ℕ} (hM : 0 < M)
    {S₁ S₂ : ℝ} {φ : ℝ × ℝ × ℝ → ℝ}
    (hφ : IsAllenCahnSolution LΩ T ε (fun _ ↦ 1) φ)
    (hreg : HasSection3Regularity LΩ T φ)
    (hinit_mbp : ∀ x ∈ Set.Icc 0 LΩ, ∀ y ∈ Set.Icc 0 LΩ, |φ (x, y, 0)| ≤ 1)
    (hS₁ : 2 ≤ S₁) (hS₂ : (S₁ / 4 + ε ^ 2 / (LΩ / (M : ℝ)) ^ 2) ^ 2 ≤ S₂) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {N : ℕ} (pt : TimePartition T N) {Φ Φhalf : ℕ → Fin M × Fin M → ℝ},
        Φ 0 = exactGrid M (LΩ / (M : ℝ)) φ 0 →
        IsCNTrajectory LΩ T ε M (fun _ ↦ 1) S₁ S₂ pt Φ Φhalf →
        ∀ n : ℕ, n ≤ N →
          let h : ℝ := LΩ / (M : ℝ)
          discreteFreeEnergy M h ε (Φ n) ≤
            discreteFreeEnergy M h ε (Φ 0) + C * T * (h ^ 4 + pt.maxStep ^ 2) := by
  obtain ⟨C, hC, hstab⟩ := constantMobility_energy_stability_le S₂ hφ hreg hinit_mbp hS₁
  exact ⟨C, hC, fun {_N} pt {Φ Φhalf} hinit htraj ↦ hstab hM pt hS₂ Φ Φhalf hinit htraj⟩

/-! ### 5. Non-Vacuity Witness -/

/-- Non-vacuity witness establishing joint satisfiability of the constant-mobility $H^1_h$ error
estimate and discrete energy stability on the genuinely time-evolving exact solution
`exactSolConst` (`φ(x, y, 0) = 1/2`, strictly positive initial discrete free energy `9 / 64`),
providing uniform constants `C₁, C₂, C ≥ 0` across all temporal partitions `(N, pt)` as well as
an explicit trajectory on the non-uniform 3-step partition (`steps = 1/6, 1/3, 1/2`). -/
theorem constantMobility_analysis_witness :
    let ptNonunif : TimePartition 1 3 :=
      { nodes := ![0, 1 / 6, 1 / 2, 1], zero_eq := by norm_num, last_eq := by norm_num,
        strictMono := fun i j hij ↦ by
          fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> norm_num }
    ∃ (Φ Φhalf : ℕ → Fin 2 × Fin 2 → ℝ) (C₁ C₂ C : ℝ),
      0 ≤ C₁ ∧ 0 ≤ C₂ ∧ 0 ≤ C ∧ Φ 0 = exactGrid 2 (1 / 2) exactSolConst 0 ∧
      0 < discreteFreeEnergy 2 (1 / 2) (1 / 2) (Φ 0) ∧
      IsCNTrajectory 1 1 (1 / 2) 2 (fun _ ↦ 1) 2 (9 / 4) ptNonunif Φ Φhalf ∧
      (∀ {N : ℕ} (pt : TimePartition 1 N) {Ψ Ψhalf : ℕ → Fin 2 × Fin 2 → ℝ},
        Ψ 0 = exactGrid 2 (1 / 2) exactSolConst 0 →
        IsCNTrajectory 1 1 (1 / 2) 2 (fun _ ↦ 1) 2 (9 / 4) pt Ψ Ψhalf →
        ∀ n : Fin N,
          (1 / 2 : ℝ) ^ 2 * NumericalAnalysis.gradNormSq 2 (1 / 2)
              (Ψ (n.1 + 1) - exactGrid 2 (1 / 2) exactSolConst (pt.nodes n.succ)) +
            2 * NumericalAnalysis.cellNormSq 2 (1 / 2)
              (Ψ (n.1 + 1) - exactGrid 2 (1 / 2) exactSolConst (pt.nodes n.succ)) ≤
            C₁ * Real.exp (C₂ * 1) * (pt.maxStep ^ 4 + (1 / 2 : ℝ) ^ 4) ∧
          discreteFreeEnergy 2 (1 / 2) (1 / 2) (Ψ (n.1 + 1)) ≤
            discreteFreeEnergy 2 (1 / 2) (1 / 2) (Ψ 0) +
              C * 1 * ((1 / 2 : ℝ) ^ 4 + pt.maxStep ^ 2)) := by
  intro ptNonunif
  have hφ := isAllenCahnSolution_exactSolConst (LΩ := 1) (T := 1) (ε := 1 / 2)
    one_pos one_pos (by norm_num)
  have hreg := hasSection3Regularity_exactSolConst (LΩ := 1) (T := 1) one_pos one_pos
  have hinit_mbp : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      |exactSolConst (x, y, 0)| ≤ 1 := fun x _ y _ ↦ (exactSolConst_init_abs_le_one x y).2
  have hS₁ : ∀ ρ ∈ Set.Icc (-1 : ℝ) 1,
      derivWithin (fun _ : ℝ ↦ (1 : ℝ)) (Set.Icc (-1 : ℝ) 1) ρ * doubleWellDeriv ρ +
        (1 : ℝ) * doubleWellSecondDeriv ρ ≤ (2 : ℝ) := fun ρ hρ ↦ by
    have hd : derivWithin (fun _ : ℝ ↦ (1 : ℝ)) (Set.Icc (-1 : ℝ) 1) ρ = 0 :=
      (hasDerivWithinAt_const ρ (Set.Icc (-1 : ℝ) 1) (1 : ℝ)).derivWithin
        (uniqueDiffOn_Icc (by norm_num : (-1 : ℝ) < 1) ρ hρ)
    rw [hd, zero_mul, zero_add, one_mul, doubleWellSecondDeriv_def]; nlinarith [hρ.1, hρ.2]
  have hhalf : (1 : ℝ) / (2 : ℕ) = 1 / 2 := by norm_num
  have hinit_bd : NumericalAnalysis.gridLinftyNorm (exactGrid 2 (1 / 2) exactSolConst 0) ≤ 1 := by
    simpa [hhalf] using gridLinftyNorm_exactGrid_le_one one_pos hinit_mbp 2
  obtain ⟨Φ, Φhalf, hinit, htraj, _⟩ := exists_cnTrajectory_unconditional
    (LΩ := 1) (T := 1) (ε := 1 / 2) (M := 2) (S₁ := 2) (S₂ := 9 / 4) (L := 1)
    ptNonunif one_pos (by norm_num : 0 < 2)
    contDiffOn_const (fun _ _ ↦ zero_le_one) hS₁ (fun _ _ ↦ le_rfl) (by norm_num)
    (exactGrid 2 (1 / 2) exactSolConst 0) hinit_bd
  have hinit' : Φ 0 = exactGrid 2 (1 / 2) exactSolConst 0 := by simpa [hhalf] using hinit
  have htraj' : IsCNTrajectory 1 1 (1 / 2) 2 (fun _ ↦ 1) 2 (9 / 4) ptNonunif Φ Φhalf := by
    simpa [hhalf] using htraj
  obtain ⟨C₁, C₂, hC₁, hC₂, herr⟩ := constantMobility_H1_error_estimate_of_mesh
    (S₂ := 9 / 4) (by norm_num : 0 < 2) hφ hreg hinit_mbp le_rfl (by norm_num)
  obtain ⟨C, hC, hstab⟩ := constantMobility_energy_stability_of_mesh
    (S₂ := 9 / 4) (by norm_num : 0 < 2) hφ hreg hinit_mbp le_rfl (by norm_num)
  have hE0 : 0 < discreteFreeEnergy 2 (1 / 2) (1 / 2) (Φ 0) := by
    have hex0 : exactGrid 2 (1 / 2) exactSolConst 0 = fun _ ↦ (1 / 2 : ℝ) := by
      ext p; rw [exactGrid_apply]; exact (exactSolConst_init_abs_le_one _ _).1
    rw [hinit', discreteFreeEnergy_apply, hex0, NumericalAnalysis.gradNormSq_const]
    simp only [doubleWell_def, mul_zero, zero_add]; norm_num
  refine ⟨Φ, Φhalf, C₁, C₂, C, hC₁, hC₂, hC, hinit', hE0, htraj',
    fun {N} pt {Ψ Ψhalf} hΨ0 hΨt n ↦ ?_⟩
  have hΨ0' : Ψ 0 = exactGrid 2 ((1 : ℝ) / (2 : ℕ)) exactSolConst 0 := by simpa [hhalf] using hΨ0
  exact ⟨by simpa only [hhalf] using herr pt hΨ0' hΨt n,
    by simpa only [hhalf] using (hstab pt hΨ0' hΨt n).2⟩

end Papers.arxiv_2310_19663
