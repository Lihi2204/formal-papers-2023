module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Zhana Kuncheva and Ognyan Kounchev,
"Spectral properties of the Laplacian of temporal networks following a constant block Jacobi
model", arXiv:2301.13159 (v1), https://arxiv.org/abs/2301.13159. Original paper copyright (c)
2023 Zhana Kuncheva and Ognyan Kounchev, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Papers.arxiv_2301_13159.Defs
public import Papers.arxiv_2301_13159.SupraLaplacianTheory
public import Papers.arxiv_2301_13159.EigenvectorApproximation

import PaperLib.Combinatorics.SpectralGraph.NormalizedLaplacianSpectrum
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm

/-!
# Explicit `O(ω)` Supra-Laplacian Perturbation Bounds and Non-Regular Path-Graph Witness

Quantitative `O(ω)` Euclidean operator-norm and least-squares eigenvector approximation bounds for
periodic constant block Jacobi supra-Laplacians (`constBlockJacobiSupraLap`) and general
time-varying ordinal-coupled multilayer supra-Laplacians (`supraNormLapMatrix`), with right-hand
`ω → 0⁺` convergence and a non-regular connected intended-domain witness on
`SimpleGraph.pathGraph 3` (`P₃`), inside `namespace Papers.arxiv_2301_13159` under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Constant block Jacobi `O(ω)` bounds and `ω → 0⁺` convergence**:
  `norm_jacobiOffDiagBlock_le`, `Connected.norm_jacobiDiagBlock_sub_normLapMatrix_le`,
  `norm_constBlockJacobiSupraLap_sub_zero_le`,
  `layerZeroApproxError_constBlockJacobiSupraLap_le`, `exists_pos_omega_layerZeroApproxError_le`,
  `tendsto_norm_constBlockJacobiSupraLap_sub_zero`, `tendsto_layerZeroApproxError_zero`.
- **General time-varying ordinal-coupling `O(ω_max)` bounds**:
  `norm_supraNormLapMatrix_sub_zero_le`, `layerZeroApproxError_supraNormLapMatrix_le`,
  `exists_pos_omega_supraNormLapMatrix_layerZeroApproxError_le`.
- **Non-regular connected intended-domain witness (`SimpleGraph.pathGraph 3`)**:
  `connected_pathGraph_three`, `degree_pathGraph_three_zero`, `degree_pathGraph_three_one`,
  `degree_pathGraph_three_two`, `not_isRegularOfDegree_pathGraph_three`,
  `normLapSecondEigenvalue_pathGraph_three_pos`,
  `layerZeroApproxError_pathGraph_three_zeroFreq_pos`, `intendedDomain_pathGraph_three_witness`.
-/

public section

namespace Papers.arxiv_2301_13159

open Finset Matrix
open scoped InnerProductSpace Matrix.Norms.L2Operator

/-! ### Private Helpers -/

private lemma euclid_norm_sq_eq_sum_layers {T : ℕ} {V : Type*} [Fintype V]
    (x : EuclideanSpace ℝ (Fin T × V)) :
    ‖x‖ ^ 2 =
      ∑ t : Fin T, ‖(WithLp.toLp 2 fun u : V ↦ x.ofLp (t, u) : EuclideanSpace ℝ V)‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [PiLp.norm_sq_eq_of_L2]

private lemma diag_mul_mul_diag {Q : Type*} [Fintype Q] (D₁ M D₂ : Matrix Q Q ℝ)
    (hD₁ : ∀ q r, q ≠ r → D₁ q r = 0) (hD₂ : ∀ q r, q ≠ r → D₂ q r = 0) (q r : Q) :
    (D₁ * M * D₂) q r = D₁ q q * M q r * D₂ r r := by
  simp only [Matrix.mul_apply]
  rw [Finset.sum_eq_single r _ (by simp), Finset.sum_eq_single q _ (by simp)]
  · intro s _ hsq; rw [hD₁ q s hsq.symm, zero_mul]
  · intro s _ hsr; rw [hD₂ s r hsr, mul_zero]

private lemma fin_val_sub_one {T : ℕ} [NeZero T] {t : Fin T} (ht : 0 < (t : ℕ)) :
    ((t - 1 : Fin T) : ℕ) = (t : ℕ) - 1 := by
  have hT : 2 ≤ T := by omega
  have h1 : ((1 : Fin T) : ℕ) = 1 := by rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
  rw [Fin.val_sub, h1, show T - 1 + (t : ℕ) = T + ((t : ℕ) - 1) by omega, Nat.add_mod_left,
    Nat.mod_eq_of_lt (by omega)]

private lemma fin_val_add_one {T : ℕ} [NeZero T] {t : Fin T} (ht : (t : ℕ) + 1 < T) :
    ((t + 1 : Fin T) : ℕ) = (t : ℕ) + 1 := by
  have hT : 2 ≤ T := by omega
  have h1 : ((1 : Fin T) : ℕ) = 1 := by rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
  rw [Fin.val_add, h1, Nat.mod_eq_of_lt ht]

private lemma one_sub_sqrt_ratio_bounds_of_le {d d' ω_max : ℝ} (hd : 1 ≤ d)
    (hdd' : d ≤ d') (hd'le : d' ≤ d + 2 * ω_max) (hω : 0 ≤ ω_max) :
    0 ≤ Real.sqrt d * (Real.sqrt d')⁻¹ ∧ Real.sqrt d * (Real.sqrt d')⁻¹ ≤ 1 ∧
      0 ≤ 1 - Real.sqrt d * (Real.sqrt d')⁻¹ ∧
      1 - Real.sqrt d * (Real.sqrt d')⁻¹ ≤ ω_max := by
  have hd_pos : 0 < d := by linarith
  have hp_pos : 0 < d + 2 * ω_max := by linarith
  have hsp_pos : 0 < Real.sqrt (d + 2 * ω_max) := Real.sqrt_pos.mpr hp_pos
  have hsd'_pos : 0 < Real.sqrt d' := Real.sqrt_pos.mpr (by linarith)
  have hs0 : 0 ≤ Real.sqrt d * (Real.sqrt d')⁻¹ :=
    mul_nonneg (Real.sqrt_nonneg _) (inv_nonneg.mpr hsd'_pos.le)
  have hs1 : Real.sqrt d * (Real.sqrt d')⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one hsd'_pos]; exact Real.sqrt_le_sqrt hdd'
  refine ⟨hs0, hs1, sub_nonneg.mpr hs1, ?_⟩
  by_cases hω1 : 1 ≤ ω_max
  · linarith
  · have h1m : 0 ≤ 1 - ω_max := by linarith
    have hle : (1 - ω_max) * Real.sqrt (d + 2 * ω_max) ≤ Real.sqrt d := by
      have hsq : ((1 - ω_max) * Real.sqrt (d + 2 * ω_max)) ^ 2 ≤ (Real.sqrt d) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hp_pos.le, Real.sq_sqrt hd_pos.le]
        have hident :
            (1 - ω_max) ^ 2 * (d + 2 * ω_max) - d =
              -ω_max * ((d - 1) * (2 - ω_max) + ω_max * (3 - 2 * ω_max)) := by ring
        have hprod : 0 ≤ (d - 1) * (2 - ω_max) + ω_max * (3 - 2 * ω_max) :=
          add_nonneg (mul_nonneg (by linarith) (by linarith)) (mul_nonneg hω (by linarith))
        nlinarith
      exact nonneg_le_nonneg_of_sq_le_sq (Real.sqrt_nonneg _) (by rwa [← sq, ← sq])
    have hdiv : 1 - ω_max ≤ Real.sqrt d * (Real.sqrt (d + 2 * ω_max))⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ hsp_pos]; exact hle
    have hmul :
        Real.sqrt d * (Real.sqrt (d + 2 * ω_max))⁻¹ ≤ Real.sqrt d * (Real.sqrt d')⁻¹ :=
      mul_le_mul_of_nonneg_left (inv_anti₀ hsd'_pos (Real.sqrt_le_sqrt hd'le)) (Real.sqrt_nonneg _)
    linarith

private lemma norm_one_sub_hermitian_le_one {Q : Type*} [Fintype Q] [DecidableEq Q]
    {L : Matrix Q Q ℝ} (hL : L.IsHermitian)
    (hquad : ∀ x : Q → ℝ,
      0 ≤ dotProduct x (L *ᵥ x) ∧ dotProduct x (L *ᵥ x) ≤ 2 * dotProduct x x) :
    ‖(1 : Matrix Q Q ℝ) - L‖ ≤ 1 := by
  have hHerm : ((1 : Matrix Q Q ℝ) - L).IsHermitian := Matrix.isHermitian_one.sub hL
  rw [hHerm.l2_opNorm_eq_norm_eigenvalues]
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j ↦ ?_
  let b := hHerm.eigenvectorBasis
  have hnorm_bj : dotProduct (⇑(b j)) (⇑(b j)) = 1 := by
    have hinner : ⟪b j, b j⟫_ℝ = dotProduct (⇑(b j)) (⇑(b j)) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
    rw [← hinner, real_inner_self_eq_norm_sq, b.orthonormal.1 j, one_pow]
  have heig : hHerm.eigenvalues j = 1 - dotProduct (⇑(b j)) (L *ᵥ ⇑(b j)) := by
    have heq :
        hHerm.eigenvalues j = dotProduct (⇑(b j)) (((1 : Matrix Q Q ℝ) - L) *ᵥ ⇑(b j)) := by
      simpa only [RCLike.re_to_real, star_trivial, b] using hHerm.eigenvalues_eq j
    rwa [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, hnorm_bj] at heq
  obtain ⟨hlo, hhi⟩ := hquad (⇑(b j))
  rw [hnorm_bj, mul_one] at hhi
  rw [Real.norm_eq_abs, heig, abs_le]; constructor <;> linarith

private lemma norm_sub_diag_mul_self_le {Q : Type*} [Fintype Q] [DecidableEq Q]
    {N₀ : Matrix Q Q ℝ} (hN₀ : ‖N₀‖ ≤ 1) {d d' : Q → ℝ} {ω_max : ℝ} (hω : 0 ≤ ω_max)
    (hd : ∀ q, 1 ≤ d q) (hdd' : ∀ q, d q ≤ d' q) (hd'le : ∀ q, d' q ≤ d q + 2 * ω_max) :
    ‖N₀ - Matrix.diagonal (fun q ↦ Real.sqrt (d q) * (Real.sqrt (d' q))⁻¹) * N₀ *
        Matrix.diagonal (fun q ↦ Real.sqrt (d q) * (Real.sqrt (d' q))⁻¹)‖ ≤ 2 * ω_max := by
  let s : Q → ℝ := fun q ↦ Real.sqrt (d q) * (Real.sqrt (d' q))⁻¹
  let S := Matrix.diagonal s
  have hdiff : N₀ - S * N₀ * S = (1 - S) * N₀ + S * N₀ * (1 - S) := by noncomm_ring
  have hS_norm : ‖S‖ ≤ 1 := by
    rw [Matrix.l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun q ↦ ?_
    obtain ⟨hs0, hs1, -, -⟩ := one_sub_sqrt_ratio_bounds_of_le (hd q) (hdd' q) (hd'le q) hω
    simpa only [s, Real.norm_eq_abs, abs_of_nonneg hs0] using hs1
  have h1S_norm : ‖(1 : Matrix Q Q ℝ) - S‖ ≤ ω_max := by
    rw [show (1 : Matrix Q Q ℝ) - S = Matrix.diagonal fun q ↦ 1 - s q from by
      rw [← Matrix.diagonal_one, ← Matrix.diagonal_sub], Matrix.l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg hω).mpr fun q ↦ ?_
    obtain ⟨-, -, h1s0, h1sω⟩ := one_sub_sqrt_ratio_bounds_of_le (hd q) (hdd' q) (hd'le q) hω
    simpa only [s, Real.norm_eq_abs, abs_of_nonneg h1s0] using h1sω
  rw [hdiff]
  calc ‖(1 - S) * N₀ + S * N₀ * (1 - S)‖
      ≤ ‖(1 - S) * N₀‖ + ‖S * N₀ * (1 - S)‖ := norm_add_le _ _
    _ ≤ ‖(1 : Matrix Q Q ℝ) - S‖ * ‖N₀‖ + ‖S‖ * ‖N₀‖ * ‖(1 : Matrix Q Q ℝ) - S‖ :=
        add_le_add (norm_mul_le _ _) ((norm_mul_le _ _).trans
          (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)))
    _ ≤ ω_max * 1 + 1 * 1 * ω_max := add_le_add
        (mul_le_mul h1S_norm hN₀ (norm_nonneg _) hω)
        (mul_le_mul (mul_le_mul hS_norm hN₀ (norm_nonneg _) zero_le_one)
          h1S_norm (norm_nonneg _) (by norm_num))
    _ = 2 * ω_max := by ring

private lemma norm_conditional_shift_mulVec_le {T : ℕ} {V : Type*} [Fintype V]
    (E : Matrix (Fin T × V) (Fin T × V) ℝ) (P : Fin T → Prop) [DecidablePred P]
    (σ : Fin T ≃ Fin T) {ω_max : ℝ} (hω : 0 ≤ ω_max)
    (hE_sq : ∀ t u, P t → E (t, u) (σ t, u) ^ 2 ≤ ω_max ^ 2)
    (x : EuclideanSpace ℝ (Fin T × V)) :
    ‖(WithLp.toLp 2 fun q : Fin T × V ↦
        if P q.1 then E q (σ q.1, q.2) * x.ofLp (σ q.1, q.2) else 0 :
        EuclideanSpace ℝ (Fin T × V))‖ ≤ ω_max * ‖x‖ := by
  let y : EuclideanSpace ℝ (Fin T × V) :=
    WithLp.toLp 2 fun q ↦ if P q.1 then E q (σ q.1, q.2) * x.ofLp (σ q.1, q.2) else 0
  have hsq : ‖y‖ ^ 2 ≤ (ω_max * ‖x‖) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum,
      Fintype.sum_prod_type, Fintype.sum_prod_type]
    calc ∑ t : Fin T, ∑ u : V, ‖y.ofLp (t, u)‖ ^ 2
        ≤ ∑ t : Fin T, ∑ u : V, ω_max ^ 2 * ‖x.ofLp (σ t, u)‖ ^ 2 := by
          refine Finset.sum_le_sum fun t _ ↦ Finset.sum_le_sum fun u _ ↦ ?_
          simp only [y, Real.norm_eq_abs, sq_abs]
          split_ifs with ht
          · rw [mul_pow]; exact mul_le_mul_of_nonneg_right (hE_sq t u ht) (sq_nonneg _)
          · rw [zero_pow (by decide)]; positivity
      _ = ∑ t : Fin T, ∑ u : V, ω_max ^ 2 * ‖x.ofLp (t, u)‖ ^ 2 :=
          Fintype.sum_equiv σ _ _ fun _ ↦ rfl
  exact nonneg_le_nonneg_of_sq_le_sq (mul_nonneg hω (norm_nonneg _)) (by rwa [← sq, ← sq])

/-! ### 1. Constant Block Jacobi `O(ω)` Perturbation Bounds and `ω → 0⁺` Convergence -/

section ConstBlockJacobiPerturbation

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma norm_shiftedBlockDiag_mulVec_le {T : ℕ} (A : Matrix V V ℝ) (σ : Fin T ≃ Fin T)
    (x : EuclideanSpace ℝ (Fin T × V)) :
    ‖(WithLp.toLp 2 fun q : Fin T × V ↦ (A *ᵥ fun v ↦ x.ofLp (σ q.1, v)) q.2 :
        EuclideanSpace ℝ (Fin T × V))‖ ≤ ‖A‖ * ‖x‖ := by
  let xt : Fin T → EuclideanSpace ℝ V := fun t ↦ WithLp.toLp 2 fun v ↦ x.ofLp (t, v)
  let y : EuclideanSpace ℝ (Fin T × V) :=
    WithLp.toLp 2 fun q : Fin T × V ↦ (A *ᵥ fun v ↦ x.ofLp (σ q.1, v)) q.2
  have hpoint (t : Fin T) : ‖Matrix.toEuclideanLin A (xt (σ t))‖ ≤ ‖A‖ * ‖xt (σ t)‖ := by
    rw [← Matrix.toEuclideanCLM_apply (𝕜 := ℝ), ← Matrix.l2_opNorm_toEuclideanCLM]
    exact (Matrix.toEuclideanCLM (𝕜 := ℝ) A).le_opNorm _
  have hsq : ‖y‖ ^ 2 ≤ (‖A‖ * ‖x‖) ^ 2 := by
    rw [euclid_norm_sq_eq_sum_layers y, mul_pow, euclid_norm_sq_eq_sum_layers x, Finset.mul_sum]
    calc ∑ t : Fin T, ‖(WithLp.toLp 2 fun u : V ↦ y.ofLp (t, u) : EuclideanSpace ℝ V)‖ ^ 2
        ≤ ∑ t : Fin T, (‖A‖ * ‖xt (σ t)‖) ^ 2 :=
          Finset.sum_le_sum fun t _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hpoint t) 2
      _ = ∑ t : Fin T, ‖A‖ ^ 2 * ‖xt (σ t)‖ ^ 2 := Finset.sum_congr rfl fun _ _ ↦ mul_pow _ _ 2
      _ = ∑ t : Fin T, ‖A‖ ^ 2 * ‖xt t‖ ^ 2 := Fintype.sum_equiv σ _ _ fun _ ↦ rfl
  exact nonneg_le_nonneg_of_sq_le_sq (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (by rwa [← sq, ← sq])

private lemma norm_periodicBlockJacobi_le (T : ℕ) [NeZero T] (B C : Matrix V V ℝ) :
    ‖periodicBlockJacobi T B C‖ ≤ ‖B‖ + 2 * ‖C‖ := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM (𝕜 := ℝ)]
  refine (Matrix.toEuclideanCLM (𝕜 := ℝ) (periodicBlockJacobi T B C)).opNorm_le_bound
    (by positivity) fun x ↦ ?_
  let ym : EuclideanSpace ℝ (Fin T × V) :=
    WithLp.toLp 2 fun q ↦ (C *ᵥ fun v ↦ x.ofLp (q.1 - 1, v)) q.2
  let y0 : EuclideanSpace ℝ (Fin T × V) :=
    WithLp.toLp 2 fun q ↦ (B *ᵥ fun v ↦ x.ofLp (q.1, v)) q.2
  let yp : EuclideanSpace ℝ (Fin T × V) :=
    WithLp.toLp 2 fun q ↦ (C *ᵥ fun v ↦ x.ofLp (q.1 + 1, v)) q.2
  have hsplit :
      Matrix.toEuclideanCLM (𝕜 := ℝ) (periodicBlockJacobi T B C) x = ym + y0 + yp := by
    apply WithLp.ofLp_injective 2; ext ⟨t, u⟩
    simpa only [Matrix.toEuclideanCLM_apply, Matrix.toLpLin_apply, WithLp.ofLp_add,
      WithLp.ofLp_toLp, Pi.add_apply, ym, y0, yp] using
      periodicBlockJacobi_mulVec_apply T B C x.ofLp t u
  rw [hsplit]
  have hm : ‖ym‖ ≤ ‖C‖ * ‖x‖ := norm_shiftedBlockDiag_mulVec_le C (Equiv.subRight 1) x
  have h0 : ‖y0‖ ≤ ‖B‖ * ‖x‖ := norm_shiftedBlockDiag_mulVec_le B (Equiv.refl _) x
  have hp : ‖yp‖ ≤ ‖C‖ * ‖x‖ := norm_shiftedBlockDiag_mulVec_le C (Equiv.addRight 1) x
  have h1 := norm_add_le (ym + y0) yp
  have h2 := norm_add_le ym y0
  linarith

/-- On a connected graph over a nontrivial vertex type with `0 ≤ ω`, the off-diagonal coupling
block `jacobiOffDiagBlock G₀ ω` has Euclidean operator norm at most `ω`. -/
theorem norm_jacobiOffDiagBlock_le [Nontrivial V] {G₀ : SimpleGraph V} [DecidableRel G₀.Adj]
    (hconn : G₀.Connected) {ω : ℝ} (hω : 0 ≤ ω) : ‖jacobiOffDiagBlock G₀ ω‖ ≤ ω := by
  have hdiag :
      jacobiOffDiagBlock G₀ ω = Matrix.diagonal fun i ↦ -ω * (perturbedDeg G₀ ω i)⁻¹ := by
    ext i j; rcases eq_or_ne i j with rfl | hij <;> simp [*]
  rw [hdiag, Matrix.l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg hω).mpr fun i ↦ ?_
  have hd1 : (1 : ℝ) ≤ G₀.degree i := by exact_mod_cast degree_pos_of_connected hconn i
  have hp1 : 1 ≤ perturbedDeg G₀ ω i := by rw [perturbedDeg_def]; linarith
  have hinv_le : (perturbedDeg G₀ ω i)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hp1
  have hinv_nonneg : 0 ≤ (perturbedDeg G₀ ω i)⁻¹ := inv_nonneg.mpr (by linarith)
  rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg hω, abs_of_nonneg hinv_nonneg]
  nlinarith

/-- On a connected graph over a nontrivial vertex type with `0 ≤ ω`, the diagonal-block
perturbation `jacobiDiagBlock G₀ ω - G₀.normLapMatrix` has Euclidean operator norm at most
`2 * ω`. -/
theorem Connected.norm_jacobiDiagBlock_sub_normLapMatrix_le [Nontrivial V] {G₀ : SimpleGraph V}
    [DecidableRel G₀.Adj] (hconn : G₀.Connected) {ω : ℝ} (hω : 0 ≤ ω) :
    ‖jacobiDiagBlock G₀ ω - G₀.normLapMatrix‖ ≤ 2 * ω := by
  let N₀ := G₀.invSqrtDegMatrix * G₀.adjMatrix ℝ * G₀.invSqrtDegMatrix
  let S := Matrix.diagonal fun i ↦ Real.sqrt (G₀.degree i) * (Real.sqrt (perturbedDeg G₀ ω i))⁻¹
  have hS_mul : invSqrtPerturbedDegMatrix G₀ ω = S * G₀.invSqrtDegMatrix := by
    rw [invSqrtPerturbedDegMatrix_def, G₀.invSqrtDegMatrix_def, Matrix.diagonal_mul_diagonal]
    congr 1; funext i
    have hne : Real.sqrt (G₀.degree i) ≠ 0 :=
      (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (degree_pos_of_connected hconn i))).ne'
    rw [mul_assoc, mul_comm (Real.sqrt (perturbedDeg G₀ ω i))⁻¹, ← mul_assoc,
      mul_inv_cancel₀ hne, one_mul]
  have hS_mul' : invSqrtPerturbedDegMatrix G₀ ω = G₀.invSqrtDegMatrix * S := by
    rw [hS_mul, G₀.invSqrtDegMatrix_def, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_mul_diagonal]
    congr 1; funext i; ring
  have hnormLap : G₀.normLapMatrix = 1 - N₀ := by
    rw [G₀.normLapMatrix_eq_invSqrtDegMatrix_mul_lapMatrix_mul, SimpleGraph.lapMatrix,
      Matrix.mul_sub, Matrix.sub_mul]
    congr 1
    rw [G₀.invSqrtDegMatrix_def, SimpleGraph.degMatrix, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; funext i
    have hpos : (0 : ℝ) < G₀.degree i := Nat.cast_pos.mpr (degree_pos_of_connected hconn i)
    rw [mul_assoc, mul_comm (G₀.degree i : ℝ), ← mul_assoc, ← mul_inv,
      Real.mul_self_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
  have hdiff : jacobiDiagBlock G₀ ω - G₀.normLapMatrix = N₀ - S * N₀ * S := by
    rw [jacobiDiagBlock_eq_one_sub G₀ (fun i ↦ perturbedDeg_pos_of_connected hconn hω i),
      hnormLap, show invSqrtPerturbedDegMatrix G₀ ω * G₀.adjMatrix ℝ *
        invSqrtPerturbedDegMatrix G₀ ω = S * N₀ * S from by
      nth_rw 1 [hS_mul]
      rw [hS_mul']
      simp only [N₀, Matrix.mul_assoc]]
    noncomm_ring
  have hN₀_norm : ‖N₀‖ ≤ 1 := by
    rw [show N₀ = 1 - G₀.normLapMatrix from by rw [hnormLap, sub_sub_cancel]]
    exact norm_one_sub_hermitian_le_one G₀.isHermitian_normLapMatrix fun x ↦
      ⟨by rw [G₀.dotProduct_normLapMatrix_mulVec_eq_half_sum]; positivity,
        G₀.dotProduct_normLapMatrix_mulVec_le_two_mul x⟩
  rw [hdiff]
  exact norm_sub_diag_mul_self_le hN₀_norm hω
    (fun i ↦ by exact_mod_cast degree_pos_of_connected hconn i)
    (fun i ↦ by rw [perturbedDeg_def]; linarith) (fun i ↦ by rw [perturbedDeg_def])

/-- Explicit `O(ω)` Euclidean operator-norm bound between the constant block Jacobi supra-Laplacian
`constBlockJacobiSupraLap G₀ T ω` and `supraNormLapMatrix (fun _ ↦ G₀) 0` on any connected graph
`G₀` over a nontrivial vertex set and `0 ≤ ω`. -/
theorem norm_constBlockJacobiSupraLap_sub_zero_le {T : ℕ} [NeZero T] [Nontrivial V]
    {G₀ : SimpleGraph V} [DecidableRel G₀.Adj] (hconn : G₀.Connected) {ω : ℝ} (hω : 0 ≤ ω) :
    ‖constBlockJacobiSupraLap G₀ T ω - supraNormLapMatrix (fun _ : Fin T ↦ G₀) 0‖ ≤ 4 * ω := by
  have hsub :
      constBlockJacobiSupraLap G₀ T ω - supraNormLapMatrix (fun _ : Fin T ↦ G₀) 0 =
        periodicBlockJacobi T (jacobiDiagBlock G₀ ω - G₀.normLapMatrix)
          (jacobiOffDiagBlock G₀ ω) := by
    rw [← constBlockJacobiSupraLap_zero G₀ T, constBlockJacobiSupraLap_def,
      constBlockJacobiSupraLap_def, jacobiDiagBlock_zero, jacobiOffDiagBlock_zero]
    ext q r
    simp only [Matrix.sub_apply, periodicBlockJacobi_apply, Matrix.zero_apply, ite_self, add_zero]
    split_ifs <;> ring
  rw [hsub]
  calc ‖periodicBlockJacobi T (jacobiDiagBlock G₀ ω - G₀.normLapMatrix)
          (jacobiOffDiagBlock G₀ ω)‖
      ≤ ‖jacobiDiagBlock G₀ ω - G₀.normLapMatrix‖ + 2 * ‖jacobiOffDiagBlock G₀ ω‖ :=
        norm_periodicBlockJacobi_le T _ _
    _ ≤ 2 * ω + 2 * ω :=
        add_le_add (Connected.norm_jacobiDiagBlock_sub_normLapMatrix_le hconn hω)
          (mul_le_mul_of_nonneg_left (norm_jacobiOffDiagBlock_le hconn hω) (by norm_num))
    _ = 4 * ω := by ring

/-- Explicit `8 * ω / normLapSecondEigenvalue G₀` least-squares approximation bound for every unit
eigenvector of `constBlockJacobiSupraLap G₀ T ω` paired to any of its `T` smallest sorted
eigenvalues (`0 ≤ ω`). -/
theorem layerZeroApproxError_constBlockJacobiSupraLap_le {T : ℕ} [NeZero T] [Nontrivial V]
    {G₀ : SimpleGraph V} [DecidableRel G₀.Adj] (hconn : G₀.Connected) {ω : ℝ} (hω : 0 ≤ ω)
    {i : Fin (Fintype.card (Fin T × V))} (hi : Fintype.card (Fin T × V) - T ≤ (i : ℕ))
    {v : EuclideanSpace ℝ (Fin T × V)} (hv_norm : ‖v‖ = 1)
    (hv_eig :
      Matrix.toEuclideanLin (constBlockJacobiSupraLap G₀ T ω) v =
        ((isHermitian_constBlockJacobiSupraLap G₀ T ω).eigenvalues₀ i) • v) :
    layerZeroApproxError (fun _ : Fin T ↦ G₀) v ≤ 8 * ω / normLapSecondEigenvalue G₀ := by
  have hstep := layerZeroApproxError_le_two_mul_norm_sub_div_of_small_eigenvalue
    (fun _ ↦ hconn) (posSemidef_constBlockJacobiSupraLap G₀ T hω) hi hv_norm hv_eig
  rw [uncoupledSpectralGap_const] at hstep
  have hgap := Connected.normLapSecondEigenvalue_pos hconn
  refine hstep.trans (div_le_div_of_nonneg_right ?_ hgap.le)
  linarith [norm_constBlockJacobiSupraLap_sub_zero_le (T := T) hconn hω]

/-- Quantitative `ε`-`ω` guarantee for small-eigenvalue eigenvectors in the constant block Jacobi
model: for every `ε > 0`, there exists `ω_max > 0` such that whenever `0 < ω ≤ ω_max`, every unit
eigenvector paired to any of the `T` smallest eigenvalues of `constBlockJacobiSupraLap G₀ T ω` has
`layerZeroApproxError ≤ ε`. -/
theorem exists_pos_omega_layerZeroApproxError_le {T : ℕ} [NeZero T] [Nontrivial V]
    {G₀ : SimpleGraph V} [DecidableRel G₀.Adj] (hconn : G₀.Connected) {ε : ℝ} (hε : 0 < ε) :
    ∃ ω_max : ℝ, 0 < ω_max ∧
      ∀ ω : ℝ, 0 < ω → ω ≤ ω_max →
        ∀ i : Fin (Fintype.card (Fin T × V)), Fintype.card (Fin T × V) - T ≤ (i : ℕ) →
          ∀ v : EuclideanSpace ℝ (Fin T × V), ‖v‖ = 1 →
            Matrix.toEuclideanLin (constBlockJacobiSupraLap G₀ T ω) v =
              ((isHermitian_constBlockJacobiSupraLap G₀ T ω).eigenvalues₀ i) • v →
            layerZeroApproxError (fun _ : Fin T ↦ G₀) v ≤ ε := by
  have hgap := Connected.normLapSecondEigenvalue_pos hconn
  refine ⟨ε * normLapSecondEigenvalue G₀ / 8, by positivity,
    fun ω hω_pos hω_le i hi v hv_norm hv_eig ↦ ?_⟩
  calc layerZeroApproxError (fun _ : Fin T ↦ G₀) v
      ≤ 8 * ω / normLapSecondEigenvalue G₀ :=
        layerZeroApproxError_constBlockJacobiSupraLap_le hconn hω_pos.le hi hv_norm hv_eig
    _ ≤ 8 * (ε * normLapSecondEigenvalue G₀ / 8) / normLapSecondEigenvalue G₀ :=
        div_le_div_of_nonneg_right (by linarith) hgap.le
    _ = ε := by field_simp [hgap.ne']

/-- Operator-norm convergence `‖constBlockJacobiSupraLap G₀ T ω - ℒ⁰‖ → 0` as `ω → 0⁺`. -/
theorem tendsto_norm_constBlockJacobiSupraLap_sub_zero (T : ℕ) [NeZero T] [Nontrivial V]
    {G₀ : SimpleGraph V} [DecidableRel G₀.Adj] (hconn : G₀.Connected) :
    Filter.Tendsto
      (fun ω : ℝ ↦
        ‖constBlockJacobiSupraLap G₀ T ω - supraNormLapMatrix (fun _ : Fin T ↦ G₀) 0‖)
      (nhdsWithin 0 (Set.Ici 0)) (nhds 0) := by
  have hcont : Continuous (fun ω : ℝ ↦ 4 * ω) := continuous_const.mul continuous_id
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using (hcont.continuousWithinAt (x := 0) (s := Set.Ici 0)).tendsto)
    (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [self_mem_nhdsWithin] with ω hω
  exact norm_constBlockJacobiSupraLap_sub_zero_le hconn hω

/-- Right-hand limit `layerZeroApproxError (fun _ ↦ G₀) (v ω) → 0` as `ω → 0⁺` for any family of
unit eigenvectors `v ω` paired to the `T` smallest sorted eigenvalues of
`constBlockJacobiSupraLap G₀ T ω`. -/
theorem tendsto_layerZeroApproxError_zero {T : ℕ} [NeZero T] [Nontrivial V]
    {G₀ : SimpleGraph V} [DecidableRel G₀.Adj] (hconn : G₀.Connected)
    (i : ℝ → Fin (Fintype.card (Fin T × V)))
    (v : ℝ → EuclideanSpace ℝ (Fin T × V))
    (hi : ∀ ω : ℝ, 0 ≤ ω → Fintype.card (Fin T × V) - T ≤ (i ω : ℕ))
    (hv_norm : ∀ ω : ℝ, 0 ≤ ω → ‖v ω‖ = 1)
    (hv_eig : ∀ ω : ℝ, 0 ≤ ω →
      Matrix.toEuclideanLin (constBlockJacobiSupraLap G₀ T ω) (v ω) =
        ((isHermitian_constBlockJacobiSupraLap G₀ T ω).eigenvalues₀ (i ω)) • v ω) :
    Filter.Tendsto (fun ω : ℝ ↦ layerZeroApproxError (fun _ : Fin T ↦ G₀) (v ω))
      (nhdsWithin 0 (Set.Ici 0)) (nhds 0) := by
  have hcont : Continuous (fun ω : ℝ ↦ 8 * ω / normLapSecondEigenvalue G₀) :=
    (continuous_const.mul continuous_id).div_const _
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using (hcont.continuousWithinAt (x := 0) (s := Set.Ici 0)).tendsto)
    (Filter.Eventually.of_forall fun ω ↦ layerZeroApproxError_nonneg _ (v ω)) ?_
  filter_upwards [self_mem_nhdsWithin] with ω hω
  exact layerZeroApproxError_constBlockJacobiSupraLap_le hconn hω (hi ω hω) (hv_norm ω hω)
    (hv_eig ω hω)

end ConstBlockJacobiPerturbation

/-! ### 2. General Time-Varying Ordinal-Coupling `O(ω_max)` Perturbation Bounds -/

section GeneralOrdinalPerturbation

variable {T : ℕ} {V : Type*} [Fintype V] [DecidableEq V]

private lemma norm_invSqrt_offDiag_mul_invSqrt_le [NeZero T] [Nontrivial V]
    (G : Fin T → SimpleGraph V) [∀ t, DecidableRel (G t).Adj] (hconn : ∀ t, (G t).Connected)
    {ω : Fin T → Fin T → V → ℝ} (hω_ord : IsOrdinalCoupling ω)
    (hω_nonneg : ∀ t p i, 0 ≤ ω t p i) {ω_max : ℝ} (hω_le : ∀ t p i, ω t p i ≤ ω_max)
    (hω_max : 0 ≤ ω_max) :
    ‖invSqrtSupraDegMatrix G ω * (supraAdjMatrix G ω - supraAdjMatrix G 0) *
        invSqrtSupraDegMatrix G ω‖ ≤ 2 * ω_max := by
  let E :=
    invSqrtSupraDegMatrix G ω * (supraAdjMatrix G ω - supraAdjMatrix G 0) *
      invSqrtSupraDegMatrix G ω
  have hinv_bounds (t : Fin T) (u : V) :
      0 ≤ (Real.sqrt (supraDeg G ω t u))⁻¹ ∧ (Real.sqrt (supraDeg G ω t u))⁻¹ ≤ 1 := by
    have hd1 : (1 : ℝ) ≤ (G t).degree u := by exact_mod_cast degree_pos_of_connected (hconn t) u
    have hdeg1 : 1 ≤ supraDeg G ω t u := by
      rw [supraDeg_def]
      linarith [Finset.sum_nonneg fun p (_ : p ∈ Finset.univ.erase t) ↦ hω_nonneg t p u]
    have hs1 : 1 ≤ Real.sqrt (supraDeg G ω t u) := by
      simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hdeg1
    exact ⟨inv_nonneg.mpr (by linarith), inv_le_one_of_one_le₀ hs1⟩
  have hE_entry (t p : Fin T) (u v : V) :
      E (t, u) (p, v) =
        if t ≠ p ∧ u = v then
          (Real.sqrt (supraDeg G ω t u))⁻¹ * ω t p u * (Real.sqrt (supraDeg G ω p u))⁻¹
        else 0 := by
    dsimp only [E]
    rw [diag_mul_mul_diag _ _ _ (fun _ _ h ↦ invSqrtSupraDegMatrix_apply_of_ne G ω h)
      (fun _ _ h ↦ invSqrtSupraDegMatrix_apply_of_ne G ω h)]
    simp only [invSqrtSupraDegMatrix_apply_self, Matrix.sub_apply, supraAdjMatrix_zero_apply]
    rcases eq_or_ne t p with rfl | htp
    · simp
    · rcases eq_or_ne u v with rfl | huv <;> simp [htp.symm, *]
  have hE_sq (q r : Fin T × V) : E q r ^ 2 ≤ ω_max ^ 2 := by
    rcases q with ⟨t, u⟩; rcases r with ⟨p, v⟩
    rw [hE_entry]; split_ifs
    · obtain ⟨ht0, ht1⟩ := hinv_bounds t u
      obtain ⟨hp0, hp1⟩ := hinv_bounds p u
      have h0 : 0 ≤ (Real.sqrt (supraDeg G ω t u))⁻¹ * ω t p u *
          (Real.sqrt (supraDeg G ω p u))⁻¹ :=
        mul_nonneg (mul_nonneg ht0 (hω_nonneg t p u)) hp0
      have hle : (Real.sqrt (supraDeg G ω t u))⁻¹ * ω t p u *
          (Real.sqrt (supraDeg G ω p u))⁻¹ ≤ ω_max :=
        (mul_le_mul (mul_le_mul ht1 (hω_le t p u) (hω_nonneg t p u) zero_le_one)
          hp1 hp0 (by linarith)).trans_eq (by ring)
      exact sq_le_sq' (by linarith) hle
    · rw [zero_pow (by decide)]; positivity
  have hE_mulVec (x : Fin T × V → ℝ) (t : Fin T) (u : V) :
      (E *ᵥ x) (t, u) =
        (if 0 < (t : ℕ) then E (t, u) (t - 1, u) * x (t - 1, u) else 0) +
          (if (t : ℕ) + 1 < T then E (t, u) (t + 1, u) * x (t + 1, u) else 0) := by
    rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    have hinner (p : Fin T) :
        ∑ v : V, E (t, u) (p, v) * x (p, v) = E (t, u) (p, u) * x (p, u) := by
      refine Finset.sum_eq_single u (fun v _ hvu ↦ ?_) (by simp)
      rw [hE_entry, ite_eq_right_iff.mpr (fun h ↦ (hvu h.2.symm).elim), zero_mul]
    simp_rw [hinner]
    have hm_iff (p : Fin T) : (p : ℕ) + 1 = (t : ℕ) ↔ 0 < (t : ℕ) ∧ p = t - 1 :=
      ⟨fun h ↦ ⟨by omega, Fin.ext (by rw [fin_val_sub_one (by omega)]; omega)⟩,
        fun ⟨ht0, h⟩ ↦ h ▸ by rw [fin_val_sub_one ht0]; omega⟩
    have hp_iff (p : Fin T) : (t : ℕ) + 1 = (p : ℕ) ↔ (t : ℕ) + 1 < T ∧ p = t + 1 :=
      ⟨fun h ↦ ⟨by omega, Fin.ext (by rw [fin_val_add_one (by omega)]; omega)⟩,
        fun ⟨htT, h⟩ ↦ h ▸ (fin_val_add_one htT).symm⟩
    have hterm (p : Fin T) :
        E (t, u) (p, u) * x (p, u) =
          (if 0 < (t : ℕ) ∧ p = t - 1 then E (t, u) (t - 1, u) * x (t - 1, u) else 0) +
            (if (t : ℕ) + 1 < T ∧ p = t + 1 then E (t, u) (t + 1, u) * x (t + 1, u) else 0) := by
      by_cases h1 : (p : ℕ) + 1 = (t : ℕ)
      · rcases (hm_iff p).mp h1 with ⟨ht0, rfl⟩
        have hnot : ¬((t : ℕ) + 1 < T ∧ t - 1 = t + 1) :=
          fun h ↦ by have := (hp_iff (t - 1)).mpr h; omega
        rw [ite_eq_left_iff.mpr (fun h ↦ (h ⟨ht0, rfl⟩).elim),
          ite_eq_right_iff.mpr (fun h ↦ (hnot h).elim), add_zero]
      · by_cases h2 : (t : ℕ) + 1 = (p : ℕ)
        · rcases (hp_iff p).mp h2 with ⟨htT, rfl⟩
          have hnot : ¬(0 < (t : ℕ) ∧ t + 1 = t - 1) :=
            fun h ↦ by have := (hm_iff (t + 1)).mpr h; omega
          rw [ite_eq_right_iff.mpr (fun h ↦ (hnot h).elim),
            ite_eq_left_iff.mpr (fun h ↦ (h ⟨htT, rfl⟩).elim), zero_add]
        · have hnot1 : ¬(0 < (t : ℕ) ∧ p = t - 1) := fun h ↦ h1 ((hm_iff p).mpr h)
          have hnot2 : ¬((t : ℕ) + 1 < T ∧ p = t + 1) := fun h ↦ h2 ((hp_iff p).mpr h)
          have hE0 : E (t, u) (p, u) = 0 := by
            rw [hE_entry]; split_ifs
            · rw [congrFun (hω_ord t p h2 h1) u, Pi.zero_apply, mul_zero, zero_mul]
            · rfl
          rw [hE0, zero_mul, ite_eq_right_iff.mpr (fun h ↦ (hnot1 h).elim),
            ite_eq_right_iff.mpr (fun h ↦ (hnot2 h).elim), add_zero]
    rw [Finset.sum_congr rfl fun p _ ↦ hterm p, Finset.sum_add_distrib]
    congr 1
    · by_cases ht0 : 0 < (t : ℕ)
      · simp only [ht0, true_and, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      · simp [ht0]
    · by_cases htT : (t : ℕ) + 1 < T
      · simp only [htT, true_and, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      · simp [htT]
  rw [← Matrix.l2_opNorm_toEuclideanCLM (𝕜 := ℝ)]
  refine (Matrix.toEuclideanCLM (𝕜 := ℝ) E).opNorm_le_bound (by positivity) fun x ↦ ?_
  let y_sub : EuclideanSpace ℝ (Fin T × V) :=
    WithLp.toLp 2 fun q ↦ if 0 < (q.1 : ℕ) then E q (q.1 - 1, q.2) * x.ofLp (q.1 - 1, q.2) else 0
  let y_sup : EuclideanSpace ℝ (Fin T × V) :=
    WithLp.toLp 2 fun q ↦
      if (q.1 : ℕ) + 1 < T then E q (q.1 + 1, q.2) * x.ofLp (q.1 + 1, q.2) else 0
  have hsplit : Matrix.toEuclideanCLM (𝕜 := ℝ) E x = y_sub + y_sup := by
    apply WithLp.ofLp_injective 2; ext ⟨t, u⟩
    simpa only [Matrix.toEuclideanCLM_apply, Matrix.toLpLin_apply, WithLp.ofLp_add,
      WithLp.ofLp_toLp, Pi.add_apply, y_sub, y_sup] using hE_mulVec x.ofLp t u
  have hsub := norm_conditional_shift_mulVec_le E (fun t ↦ 0 < (t : ℕ)) (Equiv.subRight 1)
    hω_max (fun t u _ ↦ hE_sq (t, u) (t - 1, u)) x
  have hsup := norm_conditional_shift_mulVec_le E (fun t ↦ (t : ℕ) + 1 < T) (Equiv.addRight 1)
    hω_max (fun t u _ ↦ hE_sq (t, u) (t + 1, u)) x
  rw [hsplit]
  calc ‖y_sub + y_sup‖ ≤ ‖y_sub‖ + ‖y_sup‖ := norm_add_le _ _
    _ ≤ ω_max * ‖x‖ + ω_max * ‖x‖ := add_le_add hsub hsup
    _ = 2 * ω_max * ‖x‖ := by ring

/-- Explicit `O(ω_max)` Euclidean operator-norm bound between the general time-varying
ordinal-coupled supra-Laplacian `supraNormLapMatrix G ω` and `supraNormLapMatrix G 0` whenever all
layers are connected on a nontrivial vertex set and `0 ≤ ω t p i ≤ ω_max`. -/
theorem norm_supraNormLapMatrix_sub_zero_le [Nontrivial V] {G : Fin T → SimpleGraph V}
    [∀ t, DecidableRel (G t).Adj] (hconn : ∀ t, (G t).Connected) {ω : Fin T → Fin T → V → ℝ}
    (hω_ord : IsOrdinalCoupling ω) (hω_nonneg : ∀ t p i, 0 ≤ ω t p i) {ω_max : ℝ}
    (hω_le : ∀ t p i, ω t p i ≤ ω_max) (hω_max : 0 ≤ ω_max) :
    ‖supraNormLapMatrix G ω - supraNormLapMatrix G 0‖ ≤ 4 * ω_max := by
  rcases eq_or_ne T 0 with rfl | hT
  · have hzero : supraNormLapMatrix G ω = supraNormLapMatrix G 0 := by
      ext ⟨t, _⟩; exact Fin.elim0 t
    rw [hzero, sub_self, norm_zero]; positivity
  have : NeZero T := ⟨hT⟩
  let N₀ := invSqrtSupraDegMatrix G 0 * supraAdjMatrix G 0 * invSqrtSupraDegMatrix G 0
  let S := Matrix.diagonal fun q : Fin T × V ↦
    Real.sqrt ((G q.1).degree q.2) * (Real.sqrt (supraDeg G ω q.1 q.2))⁻¹
  let E :=
    invSqrtSupraDegMatrix G ω * (supraAdjMatrix G ω - supraAdjMatrix G 0) *
      invSqrtSupraDegMatrix G ω
  have hpos0 : ∀ t i, 0 < supraDeg G 0 t i := fun t i ↦ by
    rw [supraDeg_zero]; exact Nat.cast_pos.mpr (degree_pos_of_connected (hconn t) i)
  have hposω : ∀ t i, 0 < supraDeg G ω t i := fun t i ↦
    supraDeg_pos G (hconn t) fun p _ ↦ hω_nonneg t p i
  have hS_mul : invSqrtSupraDegMatrix G ω = S * invSqrtSupraDegMatrix G 0 := by
    rw [invSqrtSupraDegMatrix_def, invSqrtSupraDegMatrix_def, Matrix.diagonal_mul_diagonal]
    congr 1; funext ⟨t, i⟩
    have hne : Real.sqrt ((G t).degree i) ≠ 0 :=
      (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (degree_pos_of_connected (hconn t) i))).ne'
    simp only [supraDeg_zero]
    rw [mul_assoc, mul_comm (Real.sqrt (supraDeg G ω t i))⁻¹, ← mul_assoc,
      mul_inv_cancel₀ hne, one_mul]
  have hS_mul' : invSqrtSupraDegMatrix G ω = invSqrtSupraDegMatrix G 0 * S := by
    rw [hS_mul, invSqrtSupraDegMatrix_def, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_mul_diagonal]
    congr 1; funext ⟨t, i⟩; ring
  have hsplit : supraNormLapMatrix G ω - supraNormLapMatrix G 0 = (N₀ - S * N₀ * S) - E := by
    rw [supraNormLapMatrix_eq_one_sub G hposω, supraNormLapMatrix_eq_one_sub G hpos0]
    have hadj :
        supraAdjMatrix G ω = supraAdjMatrix G 0 + (supraAdjMatrix G ω - supraAdjMatrix G 0) :=
      (add_sub_cancel _ _).symm
    have hcongr :
        invSqrtSupraDegMatrix G ω * supraAdjMatrix G 0 * invSqrtSupraDegMatrix G ω =
          S * N₀ * S := by
      nth_rw 1 [hS_mul]
      rw [hS_mul']
      simp only [N₀, Matrix.mul_assoc]
    have hω_expand :
        invSqrtSupraDegMatrix G ω * supraAdjMatrix G ω * invSqrtSupraDegMatrix G ω =
          S * N₀ * S + E := by
      conv_lhs => rw [hadj, Matrix.mul_add, Matrix.add_mul, hcongr]
    rw [hω_expand]
    change (1 - (S * N₀ * S + E)) - (1 - N₀) = (N₀ - S * N₀ * S) - E
    noncomm_ring
  have hN₀_norm : ‖N₀‖ ≤ 1 := by
    rw [show N₀ = 1 - supraNormLapMatrix G 0 from by
      rw [supraNormLapMatrix_eq_one_sub G hpos0, sub_sub_cancel]]
    refine norm_one_sub_hermitian_le_one
      (isHermitian_supraNormLapMatrix G (ω := 0) (fun _ _ _ ↦ rfl)) fun x ↦ ⟨?_, ?_⟩
    · rw [dotProduct_supraNormLapMatrix_mulVec G (ω := 0) (fun _ _ _ ↦ rfl) x]
      refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun ⟨t, u⟩ _ ↦
        Finset.sum_nonneg fun ⟨p, v⟩ _ ↦ mul_nonneg ?_ (sq_nonneg _))
      rw [supraAdjMatrix_zero_apply]; split_ifs
      · simp only [SimpleGraph.adjMatrix_apply]; split_ifs <;> norm_num
      · exact le_rfl
    · have hdecomp :
          dotProduct x (supraNormLapMatrix G 0 *ᵥ x) =
            ∑ t : Fin T,
              dotProduct (fun u ↦ x (t, u)) ((G t).normLapMatrix *ᵥ fun u ↦ x (t, u)) := by
        rw [dotProduct, Fintype.sum_prod_type]
        exact Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun u _ ↦ by
          rw [supraNormLapMatrix_zero_mulVec_apply]
      rw [hdecomp]
      calc ∑ t : Fin T, dotProduct (fun u ↦ x (t, u)) ((G t).normLapMatrix *ᵥ fun u ↦ x (t, u))
          ≤ ∑ t : Fin T, 2 * dotProduct (fun u ↦ x (t, u)) (fun u ↦ x (t, u)) :=
            Finset.sum_le_sum fun t _ ↦ (G t).dotProduct_normLapMatrix_mulVec_le_two_mul _
        _ = 2 * dotProduct x x := by
            rw [← Finset.mul_sum]; simp only [dotProduct, Fintype.sum_prod_type]
  have hdiag_norm : ‖N₀ - S * N₀ * S‖ ≤ 2 * ω_max := by
    refine norm_sub_diag_mul_self_le hN₀_norm hω_max
      (fun q ↦ by exact_mod_cast degree_pos_of_connected (hconn q.1) q.2)
      (fun q ↦ by
        rw [supraDeg_def]
        exact le_add_of_nonneg_right (Finset.sum_nonneg fun p _ ↦ hω_nonneg q.1 p q.2))
      (fun q ↦ ?_)
    rw [supraDeg_eq_of_isOrdinalCoupling G hω_ord q.1 q.2]
    have h1 : (if 0 < (q.1 : ℕ) then ω q.1 (q.1 - 1) q.2 else 0) ≤ ω_max := by
      split_ifs <;> [exact hω_le q.1 (q.1 - 1) q.2; exact hω_max]
    have h2 : (if (q.1 : ℕ) + 1 < T then ω q.1 (q.1 + 1) q.2 else 0) ≤ ω_max := by
      split_ifs <;> [exact hω_le q.1 (q.1 + 1) q.2; exact hω_max]
    linarith
  have hE_norm := norm_invSqrt_offDiag_mul_invSqrt_le G hconn hω_ord hω_nonneg hω_le hω_max
  rw [hsplit]
  calc ‖(N₀ - S * N₀ * S) - E‖ ≤ ‖N₀ - S * N₀ * S‖ + ‖E‖ := norm_sub_le _ _
    _ ≤ 2 * ω_max + 2 * ω_max := add_le_add hdiag_norm hE_norm
    _ = 4 * ω_max := by ring

/-- Explicit `8 * ω_max / uncoupledSpectralGap G` least-squares approximation bound for any unit
eigenvector `v` of a general time-varying ordinal-coupled supra-Laplacian `supraNormLapMatrix G ω`
paired to any of its `T` smallest sorted eigenvalues (`0 ≤ ω t p i ≤ ω_max`). -/
theorem layerZeroApproxError_supraNormLapMatrix_le [NeZero T] [Nontrivial V]
    {G : Fin T → SimpleGraph V} [∀ t, DecidableRel (G t).Adj] (hconn : ∀ t, (G t).Connected)
    {ω : Fin T → Fin T → V → ℝ} (hω_ord : IsOrdinalCoupling ω)
    (hω_symm : ∀ t p i, ω t p i = ω p t i) (hω_nonneg : ∀ t p i, 0 ≤ ω t p i)
    {ω_max : ℝ} (hω_le : ∀ t p i, ω t p i ≤ ω_max) (hω_max : 0 ≤ ω_max)
    {i : Fin (Fintype.card (Fin T × V))} (hi : Fintype.card (Fin T × V) - T ≤ (i : ℕ))
    {v : EuclideanSpace ℝ (Fin T × V)} (hv_norm : ‖v‖ = 1)
    (hv_eig :
      Matrix.toEuclideanLin (supraNormLapMatrix G ω) v =
        ((isHermitian_supraNormLapMatrix G hω_symm).eigenvalues₀ i) • v) :
    layerZeroApproxError G v ≤ 8 * ω_max / uncoupledSpectralGap G := by
  have hstep := layerZeroApproxError_le_two_mul_norm_sub_div_of_small_eigenvalue
    hconn (posSemidef_supraNormLapMatrix G hω_symm hω_nonneg) hi hv_norm hv_eig
  refine hstep.trans (div_le_div_of_nonneg_right ?_ (uncoupledSpectralGap_pos hconn).le)
  linarith [norm_supraNormLapMatrix_sub_zero_le hconn hω_ord hω_nonneg hω_le hω_max]

/-- Quantitative `ε`-`ω_max` guarantee for small-eigenvalue eigenvectors of general time-varying
ordinal-coupled supra-Laplacians: for every `ε > 0`, there exists `ω_max > 0` such that for any
symmetric nonnegative ordinal coupling `ω` bounded by `ω_max`, every unit eigenvector paired to any
of the `T` smallest eigenvalues of `supraNormLapMatrix G ω` has `layerZeroApproxError ≤ ε`. -/
theorem exists_pos_omega_supraNormLapMatrix_layerZeroApproxError_le [NeZero T] [Nontrivial V]
    {G : Fin T → SimpleGraph V} [∀ t, DecidableRel (G t).Adj] (hconn : ∀ t, (G t).Connected)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ ω_max : ℝ, 0 < ω_max ∧
      ∀ ω : Fin T → Fin T → V → ℝ, IsOrdinalCoupling ω →
        (hω_symm : ∀ t p i, ω t p i = ω p t i) → (∀ t p i, 0 ≤ ω t p i) →
        (∀ t p i, ω t p i ≤ ω_max) →
        ∀ i : Fin (Fintype.card (Fin T × V)), Fintype.card (Fin T × V) - T ≤ (i : ℕ) →
          ∀ v : EuclideanSpace ℝ (Fin T × V), ‖v‖ = 1 →
            Matrix.toEuclideanLin (supraNormLapMatrix G ω) v =
              ((isHermitian_supraNormLapMatrix G hω_symm).eigenvalues₀ i) • v →
            layerZeroApproxError G v ≤ ε := by
  have hgap := uncoupledSpectralGap_pos hconn
  refine ⟨ε * uncoupledSpectralGap G / 8, by positivity,
    fun ω hω_ord hω_symm hω_nonneg hω_le i hi v hv_norm hv_eig ↦ ?_⟩
  calc layerZeroApproxError G v
      ≤ 8 * (ε * uncoupledSpectralGap G / 8) / uncoupledSpectralGap G :=
        layerZeroApproxError_supraNormLapMatrix_le hconn hω_ord hω_symm hω_nonneg hω_le
          (by positivity) hi hv_norm hv_eig
    _ = ε := by field_simp [hgap.ne']

end GeneralOrdinalPerturbation

/-! ### 3. Canonical `SimpleGraph.pathGraph 3` Non-Regular Connected Intended-Domain Witness -/

section PathGraphThreeWitness

/-- Decidable adjacency for a conditionally selected simple graph. -/
local instance instDecidableRelIteSimpleGraphAdj {V : Type*} (p : Prop) [Decidable p]
    (G₁ G₂ : SimpleGraph V) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] :
    DecidableRel (if p then G₁ else G₂).Adj :=
  fun u v ↦ by split_ifs <;> infer_instance

/-- The canonical 3-vertex path graph `SimpleGraph.pathGraph 3` (`P₃`) is connected. -/
theorem connected_pathGraph_three : (SimpleGraph.pathGraph 3).Connected :=
  SimpleGraph.connected_pathGraph_add_one 2

/-- Leaf vertex `0` of `SimpleGraph.pathGraph 3` has degree `1`. -/
theorem degree_pathGraph_three_zero : (SimpleGraph.pathGraph 3).degree 0 = 1 := by decide

/-- Centre vertex `1` of `SimpleGraph.pathGraph 3` has degree `2`. -/
theorem degree_pathGraph_three_one : (SimpleGraph.pathGraph 3).degree 1 = 2 := by decide

/-- Leaf vertex `2` of `SimpleGraph.pathGraph 3` has degree `1`. -/
theorem degree_pathGraph_three_two : (SimpleGraph.pathGraph 3).degree 2 = 1 := by decide

/-- `SimpleGraph.pathGraph 3` is not `d`-regular for any `d : ℕ`. -/
theorem not_isRegularOfDegree_pathGraph_three :
    ∀ d : ℕ, ¬ (SimpleGraph.pathGraph 3).IsRegularOfDegree d := by
  intro d hreg
  have h0 := hreg 0; have h1 := hreg 1
  rw [degree_pathGraph_three_zero] at h0; rw [degree_pathGraph_three_one] at h1; omega

/-- `SimpleGraph.pathGraph 3` has strictly positive normalized algebraic connectivity. -/
theorem normLapSecondEigenvalue_pathGraph_three_pos :
    0 < normLapSecondEigenvalue (SimpleGraph.pathGraph 3) :=
  Connected.normLapSecondEigenvalue_pos connected_pathGraph_three

/-- Non-collapse witness on the non-regular graph `SimpleGraph.pathGraph 3` at coupling `ω = 1`:
the exact zero-frequency nullvector of `constBlockJacobiSupraLap (SimpleGraph.pathGraph 3) 5 1` has
strictly positive `layerZeroApproxError`, contrasting with regular graphs where the error vanishes
identically. -/
theorem layerZeroApproxError_pathGraph_three_zeroFreq_pos :
    let z : EuclideanSpace ℝ (Fin 5 × Fin 3) :=
      WithLp.toLp 2 fun q ↦ (sqrtPerturbedDegMatrix (SimpleGraph.pathGraph 3) 1 *ᵥ 1) q.2
    Matrix.toEuclideanLin (constBlockJacobiSupraLap (SimpleGraph.pathGraph 3) 5 1) z = 0 ∧
      0 < layerZeroApproxError (fun _ : Fin 5 ↦ SimpleGraph.pathGraph 3) z := by
  intro z
  refine ⟨?_, ?_⟩
  · apply WithLp.ofLp_injective 2; ext ⟨j, u⟩
    change (constBlockJacobiSupraLap (SimpleGraph.pathGraph 3) 5 1 *ᵥ z.ofLp) (j, u) = 0
    rw [constBlockJacobiSupraLap_def, periodicBlockJacobi_mulVec_apply]
    have hzero := jacobiFiber_zero_mulVec_sqrtPerturbedDeg (SimpleGraph.pathGraph 3) 5
      (fun i ↦ perturbedDeg_pos_of_connected connected_pathGraph_three zero_le_one i)
    rw [jacobiFiber_zero, Matrix.add_mulVec, Matrix.smul_mulVec] at hzero
    have hu := congrFun hzero u
    simp only [z, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hu ⊢; linarith
  · refine lt_of_le_of_ne (layerZeroApproxError_nonneg _ z) fun h0 ↦ ?_
    obtain ⟨α, hα⟩ := (mem_layerZeroSubspace_iff _ z).mp
      ((layerZeroApproxError_eq_zero_iff _ z).mp h0.symm)
    have eval_at (u : Fin 3) :
        (sqrtPerturbedDegMatrix (SimpleGraph.pathGraph 3) 1 *ᵥ 1) u =
          α 0 * Real.sqrt ((SimpleGraph.pathGraph 3).degree u) := by
      have h := congrFun (congrArg WithLp.ofLp hα) (0, u)
      simp only [z, WithLp.ofLp_sum, WithLp.ofLp_smul, layerZeroEuclidVec_ofLp, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul] at h
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin 5))] at h
      have hrest :
          ∑ t ∈ Finset.univ.erase (0 : Fin 5),
              α t * layerZeroVec (fun _ : Fin 5 ↦ SimpleGraph.pathGraph 3) t (0, u) = 0 :=
        Finset.sum_eq_zero fun t ht ↦ by
          rw [layerZeroVec_apply_of_ne _ t (Finset.ne_of_mem_erase ht).symm u, mul_zero]
      rwa [hrest, add_zero, layerZeroVec_apply_same] at h
    have h0_eq := eval_at 0; have h1_eq := eval_at 1
    simp only [sqrtPerturbedDegMatrix_mulVec_apply, Pi.one_apply, mul_one, perturbedDeg_def,
      degree_pathGraph_three_zero, degree_pathGraph_three_one, Nat.cast_one, Nat.cast_ofNat,
      Real.sqrt_one] at h0_eq h1_eq
    norm_num at h0_eq h1_eq
    have hsq : (Real.sqrt 4) ^ 2 = (α 0 * Real.sqrt 2) ^ 2 := by rw [h1_eq]
    rw [Real.sq_sqrt (by norm_num), mul_pow, ← h0_eq, Real.sq_sqrt (by norm_num),
      Real.sq_sqrt (by norm_num)] at hsq
    norm_num at hsq

/-- Joint intended-domain non-vacuity witness on the connected non-regular graph
`SimpleGraph.pathGraph 3` across odd (`T = 5`) and even (`T = 4`) periodic constant block Jacobi
models (`3 ≤ T`), as well as a genuinely time-varying 4-layer network with non-constant symmetric
nonnegative ordinal coupling. -/
theorem intendedDomain_pathGraph_three_witness :
    let G_tv : Fin 4 → SimpleGraph (Fin 3) :=
      fun t ↦ if t.val % 2 = 0 then SimpleGraph.pathGraph 3 else ⊤
    let ω_tv : Fin 4 → Fin 4 → Fin 3 → ℝ :=
      fun t p u ↦
        if t.val + 1 = p.val ∨ p.val + 1 = t.val then
          ((min t.val p.val + 1 : ℕ) : ℝ) * ((u.val + 1 : ℕ) : ℝ)
        else 0
    (SimpleGraph.pathGraph 3).Connected ∧
      (∀ d : ℕ, ¬ (SimpleGraph.pathGraph 3).IsRegularOfDegree d) ∧
      0 < normLapSecondEigenvalue (SimpleGraph.pathGraph 3) ∧
      Module.finrank ℝ (layerZeroSubspace (fun _ : Fin 5 ↦ SimpleGraph.pathGraph 3)) = 5 ∧
      Module.finrank ℝ (layerZeroSubspace (fun _ : Fin 4 ↦ SimpleGraph.pathGraph 3)) = 4 ∧
      supraNormLapMatrix (fun _ : Fin 5 ↦ SimpleGraph.pathGraph 3) (periodicConstCoupling 5 1) =
        constBlockJacobiSupraLap (SimpleGraph.pathGraph 3) 5 1 ∧
      supraNormLapMatrix (fun _ : Fin 4 ↦ SimpleGraph.pathGraph 3) (periodicConstCoupling 4 1) =
        constBlockJacobiSupraLap (SimpleGraph.pathGraph 3) 4 1 ∧
      (∀ ε : ℝ, 0 < ε →
        ∃ ω₀ : ℝ, 0 < ω₀ ∧ ∀ ω : ℝ, 0 < ω → ω ≤ ω₀ →
          ∀ i : Fin (Fintype.card (Fin 5 × Fin 3)),
            Fintype.card (Fin 5 × Fin 3) - 5 ≤ (i : ℕ) →
            ∀ v : EuclideanSpace ℝ (Fin 5 × Fin 3), ‖v‖ = 1 →
              Matrix.toEuclideanLin
                  (constBlockJacobiSupraLap (SimpleGraph.pathGraph 3) 5 ω) v =
                ((isHermitian_constBlockJacobiSupraLap
                  (SimpleGraph.pathGraph 3) 5 ω).eigenvalues₀ i) • v →
              layerZeroApproxError (fun _ : Fin 5 ↦ SimpleGraph.pathGraph 3) v ≤ ε) ∧
      (∀ ε : ℝ, 0 < ε →
        ∃ ω₀ : ℝ, 0 < ω₀ ∧ ∀ ω : ℝ, 0 < ω → ω ≤ ω₀ →
          ∀ i : Fin (Fintype.card (Fin 4 × Fin 3)),
            Fintype.card (Fin 4 × Fin 3) - 4 ≤ (i : ℕ) →
            ∀ v : EuclideanSpace ℝ (Fin 4 × Fin 3), ‖v‖ = 1 →
              Matrix.toEuclideanLin
                  (constBlockJacobiSupraLap (SimpleGraph.pathGraph 3) 4 ω) v =
                ((isHermitian_constBlockJacobiSupraLap
                  (SimpleGraph.pathGraph 3) 4 ω).eigenvalues₀ i) • v →
              layerZeroApproxError (fun _ : Fin 4 ↦ SimpleGraph.pathGraph 3) v ≤ ε) ∧
      (G_tv 0 ≠ G_tv 1 ∧ (∀ t : Fin 4, (G_tv t).Connected) ∧ IsOrdinalCoupling ω_tv ∧
        (∀ t p u, ω_tv t p u = ω_tv p t u) ∧ (∀ t p u, 0 ≤ ω_tv t p u) ∧
        ‖supraNormLapMatrix G_tv ω_tv - supraNormLapMatrix G_tv 0‖ ≤ 4 * 12 ∧
        (∀ ε : ℝ, 0 < ε →
          ∃ ω_max : ℝ, 0 < ω_max ∧ ∀ ω : Fin 4 → Fin 4 → Fin 3 → ℝ, IsOrdinalCoupling ω →
            (hω_symm : ∀ t p i, ω t p i = ω p t i) → (∀ t p i, 0 ≤ ω t p i) →
            (∀ t p i, ω t p i ≤ ω_max) →
            ∀ i : Fin (Fintype.card (Fin 4 × Fin 3)),
              Fintype.card (Fin 4 × Fin 3) - 4 ≤ (i : ℕ) →
              ∀ v : EuclideanSpace ℝ (Fin 4 × Fin 3), ‖v‖ = 1 →
                Matrix.toEuclideanLin (supraNormLapMatrix G_tv ω) v =
                  ((isHermitian_supraNormLapMatrix G_tv hω_symm).eigenvalues₀ i) • v →
                layerZeroApproxError G_tv v ≤ ε)) := by
  intro G_tv ω_tv
  have hG_conn : ∀ t : Fin 4, (G_tv t).Connected := fun t ↦ by
    fin_cases t <;> [exact connected_pathGraph_three; exact SimpleGraph.connected_top;
      exact connected_pathGraph_three; exact SimpleGraph.connected_top]
  have hG_ne : G_tv 0 ≠ G_tv 1 := by
    intro h; have hadj : (G_tv 0).Adj 0 2 ↔ (G_tv 1).Adj 0 2 := by rw [h]
    simp [G_tv, SimpleGraph.pathGraph_adj] at hadj
  have hω_ord : IsOrdinalCoupling ω_tv := fun t p h1 h2 ↦ by funext u; simp [ω_tv, h1, h2]
  have hω_symm : ∀ t p u, ω_tv t p u = ω_tv p t u := fun t p u ↦ by
    simp only [ω_tv, or_comm, Nat.min_comm]
  have hω_nonneg : ∀ t p u, 0 ≤ ω_tv t p u := fun t p u ↦ by
    dsimp only [ω_tv]; split_ifs <;> positivity
  have hω_le : ∀ t p u, ω_tv t p u ≤ 12 := fun t p u ↦ by
    dsimp only [ω_tv]; split_ifs
    · have h1 : ((min t.val p.val + 1 : ℕ) : ℝ) ≤ 4 := by exact_mod_cast (by omega : _ ≤ 4)
      have h2 : ((u.val + 1 : ℕ) : ℝ) ≤ 3 := by exact_mod_cast (by omega : _ ≤ 3)
      nlinarith
    · norm_num
  refine ⟨connected_pathGraph_three, not_isRegularOfDegree_pathGraph_three,
    normLapSecondEigenvalue_pathGraph_three_pos,
    finrank_layerZeroSubspace _ fun _ ↦ connected_pathGraph_three,
    finrank_layerZeroSubspace _ fun _ ↦ connected_pathGraph_three,
    supraNormLapMatrix_periodicConstCoupling (SimpleGraph.pathGraph 3) (by decide) zero_le_one,
    supraNormLapMatrix_periodicConstCoupling (SimpleGraph.pathGraph 3) (by decide) zero_le_one,
    fun _ hε ↦ exists_pos_omega_layerZeroApproxError_le (T := 5) connected_pathGraph_three hε,
    fun _ hε ↦ exists_pos_omega_layerZeroApproxError_le (T := 4) connected_pathGraph_three hε,
    hG_ne, hG_conn, hω_ord, hω_symm, hω_nonneg,
    norm_supraNormLapMatrix_sub_zero_le hG_conn hω_ord hω_nonneg hω_le (by norm_num),
    fun _ hε ↦ exists_pos_omega_supraNormLapMatrix_layerZeroApproxError_le hG_conn hε⟩

end PathGraphThreeWitness

end Papers.arxiv_2301_13159
