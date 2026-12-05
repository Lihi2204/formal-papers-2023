module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hannah Lu, Daniel M. Tartakovsky, "Learning
   Nonautonomous Systems via Dynamic Mode Decomposition", arXiv:2306.15618 (v1),
   https://arxiv.org/abs/2306.15618. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_15618.BenchmarkSystems

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Analysis.ODE.Gronwall

/-!
# Joint Non-Degenerate Intended-Domain Witness

Constructs a unified non-degenerate intended-domain witness exercising the full DRIPS–DMD
pipeline of Hannah Lu and Daniel M. Tartakovsky, *Learning Nonautonomous Systems via Dynamic Mode
Decomposition* (`arXiv:2306.15618v1`) under standard Lean axioms.

## Main declarations

* `witnessStiefel₀`, `witnessStiefel₁`: distinct Stiefel reduced-order bases in
  $\mathcal{ST}(2, 3)$ spanning distinct Grassmann subspaces in $\mathcal{G}(2, 3)$.
* `witnessInitSnaps₀`, `witnessInitSnaps₁`: full-rank two-snapshot ensembles on `StateSpace 2`.
* `exists_joint_nonautonomous_drips_dmd_witness`: single unified non-degenerate witness linking
  nonautonomous ODE solutions, `localParamFlow`, Koopman invariance, rank-$2$ SVD and
  `dmdReducedOp`, Grassmann log/exp, Procrustes alignment, and nonsingular `promExp`.

## Source correspondence

* `\label{sec:3}`, `\label{eq:FO}`: unified instantiation of the modified
  system, offline DMD, Grassmann ROB interpolation, and PROM interpolation on the forced
  oscillator benchmark.

## Formalization Notes

None.
-/

@[expose] public section

open Function MeasureTheory Set
open scoped InnerProductSpace Matrix NNReal Topology

namespace Papers.arxiv_2306_15618

/-! ### 1. Positive-Definite Invertibility & Witness Data -/

private theorem isUnit_of_pos_dotProduct {r : ℕ} {B : Matrix (Fin r) (Fin r) ℝ}
    (hpos : ∀ z : Fin r → ℝ, z ≠ 0 → 0 < dotProduct z (B *ᵥ z)) : IsUnit B := by
  have hinj : Function.Injective B.toLin' := by
    rw [injective_iff_map_eq_zero]; intro z hz; by_contra hz0
    have hlt := hpos z hz0; rw [Matrix.toLin'_apply] at hz; rw [hz, dotProduct_zero] at hlt
    exact lt_irrefl 0 hlt
  let e := LinearEquiv.ofBijective B.toLin' ⟨hinj, LinearMap.surjective_of_injective hinj⟩
  let Binv : Matrix (Fin r) (Fin r) ℝ := Matrix.of fun i j ↦ e.symm (Pi.single j 1) i
  have h1 : B * Binv = 1 := by
    ext i j; have hv : B *ᵥ (e.symm (Pi.single j 1)) = Pi.single j 1 := e.apply_symm_apply _
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Binv, Matrix.one_apply, Pi.single_apply]
      using congrFun hv i
  have h2 : Binv * B = 1 := by
    ext i j
    have hv (k : Fin r) : Binv *ᵥ (Pi.single k 1) = e.symm (Pi.single k 1) := by
      ext l; simp [Matrix.mulVec, dotProduct, Binv, Pi.single_apply]
    have hBcol : B *ᵥ (Pi.single j 1) = ∑ k : Fin r, B k j • Pi.single k 1 := by
      ext k; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    have hmul : (Binv * B) *ᵥ (Pi.single j 1) = Pi.single j 1 := by
      rw [← Matrix.mulVec_mulVec, hBcol]
      change Binv.mulVecLin (∑ k : Fin r, B k j • Pi.single k 1) = _
      simp_rw [map_sum, map_smul, Matrix.mulVecLin_apply, hv, ← map_smul, ← map_sum, ← hBcol]
      exact e.symm_apply_apply (Pi.single j 1)
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply, Matrix.one_apply] using congrFun hmul i
  exact ⟨⟨B, Binv, h1, h2⟩, rfl⟩

/-- First Stiefel reduced-order basis $\mathbf{V}_0 \in \mathcal{ST}(2, 3)$ for the joint witness.
-/
noncomputable def witnessStiefel₀ : StiefelManifold 2 3 :=
  ⟨Matrix.of ![![4 / 5, -3 / 13], ![0, 12 / 13], ![3 / 5, 4 / 13]], by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num⟩
/-- Second Stiefel reduced-order basis $\mathbf{V}_1 \in \mathcal{ST}(2, 3)$ for the joint
witness. -/
noncomputable def witnessStiefel₁ : StiefelManifold 2 3 :=
  ⟨Matrix.of ![![4 / 5, -3 / 13], ![0, -12 / 13], ![3 / 5, 4 / 13]], by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num⟩
/-- First two-snapshot ensemble on `StateSpace 2` for the joint witness. -/
noncomputable def witnessInitSnaps₀ : Fin 2 → StateSpace 2 :=
  ![WithLp.toLp 2 ![4 / 3, 0], WithLp.toLp 2 ![-3 / 4, 3]]
/-- Second two-snapshot ensemble on `StateSpace 2` for the joint witness. -/
noncomputable def witnessInitSnaps₁ : Fin 2 → StateSpace 2 :=
  ![WithLp.toLp 2 ![4 / 3, 0], WithLp.toLp 2 ![-3 / 4, -3]]

private theorem isUnit_witnessOverlap : IsUnit (witnessStiefel₀.1ᵀ * witnessStiefel₁.1) := by
  have hprod : witnessStiefel₀.1ᵀ * witnessStiefel₁.1 = Matrix.diagonal ![1, -119 / 169] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [witnessStiefel₀, witnessStiefel₁, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  rw [hprod, Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal]
  simp only [Fin.prod_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul,
    isUnit_iff_ne_zero]; norm_num

private theorem stiefelToGrassmann_witness_ne :
    stiefelToGrassmann witnessStiefel₀ ≠ stiefelToGrassmann witnessStiefel₁ := by
  intro heq; obtain ⟨Q, hQ⟩ := stiefelToGrassmann_eq_iff.mp heq
  have hprod : witnessStiefel₀.1ᵀ * witnessStiefel₁.1 = Q.1 := by
    rw [hQ, ← Matrix.mul_assoc, witnessStiefel₀.2, Matrix.one_mul]
  have horth := congrFun (congrFun ((Matrix.mem_orthogonalGroup_iff' (A := Q.1)).mp Q.2) 1) 1
  rw [← hprod] at horth
  simp only [witnessStiefel₀, witnessStiefel₁, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.one_apply, Fin.sum_univ_two, Fin.sum_univ_three, Fin.isValue, Matrix.of_apply,
    ↓reduceIte] at horth
  norm_num at horth

private theorem grassmannLog_witness_ne_zero :
    grassmannLog (by decide) witnessStiefel₀ witnessStiefel₁ isUnit_witnessOverlap ≠ 0 := by
  intro hzero
  have hinv := grassmannExpSubspace_grassmannLog (by decide) witnessStiefel₀ witnessStiefel₁
    isUnit_witnessOverlap
  have hSVD0 : IsThinSVD (0 : Matrix (Fin 3) (Fin 2) ℝ) witnessStiefel₀ (fun _ ↦ 0) 1 :=
    ⟨fun _ ↦ le_rfl, by simp⟩
  have hzero_mem : (0 : Matrix (Fin 3) (Fin 2) ℝ) ∈ grassmannHorizTangent witnessStiefel₀ :=
    (grassmannHorizTangent witnessStiefel₀).zero_mem
  have hexp0 : grassmannExpSubspace (by decide) witnessStiefel₀ 0 hzero_mem =
      stiefelToGrassmann witnessStiefel₀ := by
    rw [grassmannExpSubspace_eq_of_isThinSVD (by decide) witnessStiefel₀ hzero_mem hSVD0]
    congr 1; ext i j
    change (grassmannExpFormula witnessStiefel₀ witnessStiefel₀ (fun _ ↦ 0) 1) i j =
      witnessStiefel₀.1 i j
    rw [grassmannExpFormula_def]
    have hdiag : Matrix.diagonal (Real.cos ∘ fun _ : Fin 2 ↦ (0 : ℝ)) = 1 := by
      ext a b; by_cases hab : a = b <;> simp [Matrix.one_apply, hab]
    have hsin : Matrix.diagonal (Real.sin ∘ fun _ : Fin 2 ↦ (0 : ℝ)) = 0 := by
      ext a b; by_cases hab : a = b <;> simp [hab]
    simp [hdiag, hsin]
  have hcongr : ∀ {M₁ M₂ : Matrix (Fin 3) (Fin 2) ℝ} {h₁ : M₁ ∈ grassmannHorizTangent
      witnessStiefel₀} {h₂ : M₂ ∈ grassmannHorizTangent witnessStiefel₀}, M₁ = M₂ →
      grassmannExpSubspace (by decide) witnessStiefel₀ M₁ h₁ =
        grassmannExpSubspace (by decide) witnessStiefel₀ M₂ h₂ := by
    rintro M₁ _ h₁ h₂ rfl; rfl
  rw [hcongr (h₂ := hzero_mem) hzero, hexp0] at hinv; exact stiefelToGrassmann_witness_ne hinv

private theorem dotProduct_transpose_mul_mulVec {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (B : Matrix (Fin m) (Fin k) ℝ) (y : Fin n → ℝ) (x : Fin k → ℝ) :
    dotProduct y ((Aᵀ * B) *ᵥ x) = dotProduct (A *ᵥ y) (B *ᵥ x) := by
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

private theorem localParamFlow_clamped_eq_unclamped
    (hΦ : Continuous (uncurry (forcedOscillatorClampedField 2)))
    (hL_S : ∀ u, LipschitzWith (4 : ℝ≥0) (fun x ↦ forcedOscillatorClampedField 2 x u))
    (hb : ∀ j, ContinuousOn (quadraticPairBasis j) (Icc 0 (1 / 10))) (p_k : Fin 6 → ℝ)
    (habs : ∀ τ ∈ Icc 0 (1 / 10 : ℝ), |(localParamInput quadraticPairBasis p_k τ) 0| ≤ 2)
    (x : StateSpace 2) : ∃ S_loc,
      IsNonautonomousODESolution forcedOscillatorField (localParamInput quadraticPairBasis p_k) x
        (1 / 10) S_loc ∧
      localParamFlow (forcedOscillatorClampedField 2) (1 / 10) quadraticPairBasis hΦ hL_S hb
        (by norm_num) x p_k = S_loc (1 / 10) := by
  let ex := exists_localParamInput_isNonautonomousODESolution (forcedOscillatorClampedField 2)
    (1 / 10) quadraticPairBasis hΦ hL_S hb (by norm_num) x p_k
  refine ⟨ex.choose, ⟨ex.choose_spec.continuousOn, ex.choose_spec.initial, fun t ht ↦ ?_⟩, rfl⟩
  have hsub : uIoc (0 : ℝ) t ⊆ Icc 0 (1 / 10) := by
    rw [uIoc_of_le ht.1]; exact Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)
  have hae : (fun τ ↦ forcedOscillatorClampedField 2 (ex.choose τ)
      (localParamInput quadraticPairBasis p_k τ)) =ᵐ[volume.restrict (uIoc 0 t)]
      (fun τ ↦ forcedOscillatorField (ex.choose τ) (localParamInput quadraticPairBasis p_k τ)) := by
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with τ hτ
    exact forcedOscillatorClampedField_eq_of_abs_le (ex.choose τ) (habs τ (hsub hτ))
  refine ⟨(ex.choose_spec.intervalIntegrable ht).congr_ae hae, ?_⟩
  rw [← intervalIntegral.integral_congr_ae_restrict hae]
  exact ex.choose_spec.eq_add_intervalIntegral ht

private theorem isUnit_witness_reducedKoopmanOp
    (hΦ : Continuous (uncurry (forcedOscillatorClampedField 2)))
    (hL_S : ∀ u, LipschitzWith (4 : ℝ≥0) (fun x ↦ forcedOscillatorClampedField 2 x u))
    (hb : ∀ j, ContinuousOn (quadraticPairBasis j) (Icc 0 (1 / 10)))
    (A₀ : Matrix (Fin 2) (Fin 2) ℝ) (hflow₀ : ∀ x,
      localParamFlow (forcedOscillatorClampedField 2) (1 / 10) quadraticPairBasis hΦ hL_S hb
        (by norm_num) x ![1, 0, 0, 0, 0, 0] = stateSpace2AffineStep A₀ 0 x ()) :
    IsUnit (reducedKoopmanOp witnessStiefel₀.1 (oscillatorAffineMatrix A₀ 0)) := by
  let p₀ : Fin 6 → ℝ := ![1, 0, 0, 0, 0, 0]
  have hp₀_1 (τ : ℝ) : (localParamInput quadraticPairBasis p₀ τ) 1 = 0 := by
    rw [localParamInput_quadraticPairBasis_apply_one]; simp [p₀]
  have hp₀_0 (τ : ℝ) : (localParamInput quadraticPairBasis p₀ τ) 0 = 1 := by
    rw [localParamInput_quadraticPairBasis_apply_zero]; simp [p₀]
  have hhom_le (y : StateSpace 2) (τ : ℝ) :
      ‖forcedOscillatorField y (localParamInput quadraticPairBasis p₀ τ)‖ ≤ 2 * ‖y‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    have hsq : ‖forcedOscillatorField y (localParamInput quadraticPairBasis p₀ τ) 0‖ ^ 2 +
        ‖forcedOscillatorField y (localParamInput quadraticPairBasis p₀ τ) 1‖ ^ 2 ≤
        4 * (‖y 0‖ ^ 2 + ‖y 1‖ ^ 2) := by
      simp only [Real.norm_eq_abs, sq_abs, forcedOscillatorField_apply_zero,
        forcedOscillatorField_apply_one, hp₀_0, hp₀_1]
      nlinarith [sq_nonneg (y 0 - y 1), sq_nonneg (y 0), sq_nonneg (y 1)]
    calc √(‖forcedOscillatorField y (localParamInput quadraticPairBasis p₀ τ) 0‖ ^ 2 +
          ‖forcedOscillatorField y (localParamInput quadraticPairBasis p₀ τ) 1‖ ^ 2)
        ≤ √(4 * (‖y 0‖ ^ 2 + ‖y 1‖ ^ 2)) := Real.sqrt_le_sqrt hsq
      _ = 2 * √(‖y 0‖ ^ 2 + ‖y 1‖ ^ 2) := by
          rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
            Real.sqrt_sq (by norm_num)]
  have hA₀_bound : ∀ x : StateSpace 2, ‖WithLp.toLp 2 (A₀ *ᵥ x.ofLp) - x‖ ≤ (2 / 5) * ‖x‖ := by
    intro x; obtain ⟨S_x, hS_x, heq_x⟩ := localParamFlow_clamped_eq_unclamped hΦ hL_S hb p₀
      (fun τ _ ↦ by rw [hp₀_0]; norm_num) x
    have hS_x_dt : S_x (1 / 10) = WithLp.toLp 2 (A₀ *ᵥ x.ofLp) := by
      rw [← heq_x, hflow₀ x, stateSpace2AffineStep_def]; ext i; fin_cases i <;> simp
    have hφ : ContinuousOn (fun r ↦ ‖S_x r‖) (Icc 0 (1 / 10)) := hS_x.continuousOn.norm
    have hgr : ∀ r ∈ Icc 0 (1 / 10 : ℝ), ‖S_x r‖ ≤ ‖x‖ + 2 * ∫ τ in (0 : ℝ)..r, ‖S_x τ‖ := by
      intro r hr; rw [hS_x.eq_add_intervalIntegral hr]
      have hint : IntervalIntegrable (fun τ ↦ 2 * ‖S_x τ‖) volume 0 r :=
        ((hφ.mono (Icc_subset_Icc_right hr.2)).intervalIntegrable_of_Icc hr.1).const_mul 2
      calc ‖x + ∫ τ in (0 : ℝ)..r, forcedOscillatorField (S_x τ)
            (localParamInput quadraticPairBasis p₀ τ)‖
          ≤ ‖x‖ + ∫ τ in (0 : ℝ)..r, 2 * ‖S_x τ‖ :=
            (norm_add_le _ _).trans (add_le_add le_rfl (intervalIntegral.norm_integral_le_of_norm_le
              hr.1 (Filter.Eventually.of_forall fun τ _ ↦ hhom_le (S_x τ) τ) hint))
        _ = ‖x‖ + 2 * ∫ τ in (0 : ℝ)..r, ‖S_x τ‖ := by rw [intervalIntegral.integral_const_mul]
    have h_norm_S (τ : ℝ) (hτ : τ ∈ Icc 0 (1 / 10 : ℝ)) : ‖S_x τ‖ ≤ 2 * ‖x‖ := by
      have hle := TauCeti.le_mul_exp_of_le_add_mul_integral hφ (by norm_num) hgr τ hτ
      have h1 : Real.exp (2 * τ) ≤ Real.exp (1 / 2) := Real.exp_le_exp.mpr (by linarith [hτ.2])
      have h2 : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
        rw [← Real.exp_nat_mul]; congr 1; norm_num
      have hexp : Real.exp (2 * τ) ≤ 2 := by
        nlinarith [Real.exp_one_lt_d9, Real.exp_pos (1 / 2 : ℝ)]
      rw [sub_zero] at hle; exact hle.trans (by nlinarith [norm_nonneg x])
    rw [← hS_x_dt, hS_x.eq_add_intervalIntegral (⟨by norm_num, le_rfl⟩ : (1 / 10 : ℝ) ∈ Icc 0 _),
      add_sub_cancel_left]
    have h_int_le : ‖∫ τ in (0 : ℝ)..(1 / 10),
        forcedOscillatorField (S_x τ) (localParamInput quadraticPairBasis p₀ τ)‖ ≤
        ∫ _ in (0 : ℝ)..(1 / 10), (4 : ℝ) * ‖x‖ := by
      refine intervalIntegral.norm_integral_le_of_norm_le (by norm_num) ?_ intervalIntegrable_const
      filter_upwards with τ hτ
      exact (hhom_le (S_x τ) τ).trans (by linarith [h_norm_S τ ⟨hτ.1.le, hτ.2⟩])
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h_int_le; linarith [h_int_le]
  refine isUnit_of_pos_dotProduct fun z hz ↦ ?_
  let K₀ := oscillatorAffineMatrix A₀ 0; let w : Fin 3 → ℝ := witnessStiefel₀.1 *ᵥ z
  have hww : dotProduct w w = dotProduct z z := by
    rw [← dotProduct_transpose_mul_mulVec, witnessStiefel₀.2, Matrix.one_mulVec]
  have hzz_pos : 0 < dotProduct z z := by
    rcases Function.ne_iff.mp hz with ⟨i₀, hi₀⟩
    rw [show dotProduct z z = ∑ i : Fin 2, z i ^ 2 by simp [dotProduct, Fin.sum_univ_two, sq]]
    exact Finset.sum_pos' (fun i _ ↦ sq_nonneg _) ⟨i₀, Finset.mem_univ i₀, sq_pos_of_ne_zero hi₀⟩
  let u : StateSpace 2 := WithLp.toLp 2 ![w 0, w 1]
  have hnorm_diff : ‖WithLp.toLp 2 ((K₀ - 1) *ᵥ w)‖ ≤ (2 / 5) * ‖WithLp.toLp 2 w‖ := by
    have hnorm1 : ‖WithLp.toLp 2 ((K₀ - 1) *ᵥ w)‖ = ‖WithLp.toLp 2 (A₀ *ᵥ u.ofLp) - u‖ := by
      rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_three, Fin.sum_univ_two]
      congr 1; dsimp only [K₀]; rw [oscillatorAffineMatrix_def]
      simp [u, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.sum_univ_two]; ring
    have hnorm2 : ‖u‖ ≤ ‖WithLp.toLp 2 w‖ := by
      rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_two, Fin.sum_univ_three]
      refine Real.sqrt_le_sqrt ?_
      simp only [u, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs,
        sq_abs]
      linarith [sq_nonneg (w 2)]
    rw [hnorm1]; exact (hA₀_bound u).trans (mul_le_mul_of_nonneg_left hnorm2 (by norm_num))
  have hcs : |dotProduct w ((K₀ - 1) *ᵥ w)| ≤ (2 / 5) * dotProduct w w := by
    have hinner : dotProduct w ((K₀ - 1) *ᵥ w) =
        inner ℝ (WithLp.toLp 2 ((K₀ - 1) *ᵥ w)) (WithLp.toLp 2 w) := by
      rw [PiLp.inner_apply]; simp [dotProduct, RCLike.inner_apply]
    have hww_sq : ‖WithLp.toLp 2 w‖ ^ 2 = dotProduct w w := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      simp [dotProduct, sq]
    calc |dotProduct w ((K₀ - 1) *ᵥ w)|
        ≤ ‖WithLp.toLp 2 ((K₀ - 1) *ᵥ w)‖ * ‖WithLp.toLp 2 w‖ := hinner ▸ abs_real_inner_le_norm _ _
      _ ≤ (2 / 5) * (‖WithLp.toLp 2 w‖ ^ 2) := by
          rw [sq, ← mul_assoc]; exact mul_le_mul_of_nonneg_right hnorm_diff (norm_nonneg _)
      _ = (2 / 5) * dotProduct w w := by rw [hww_sq]
  have hquad : dotProduct z (reducedKoopmanOp witnessStiefel₀.1 K₀ *ᵥ z) =
      dotProduct w w + dotProduct w ((K₀ - 1) *ᵥ w) := by
    rw [reducedKoopmanOp_real, Matrix.mul_assoc, dotProduct_transpose_mul_mulVec,
      ← Matrix.mulVec_mulVec, show K₀ *ᵥ (witnessStiefel₀.1 *ᵥ z) = w + (K₀ - 1) *ᵥ w by
        simp only [w, Matrix.sub_mulVec, Matrix.one_mulVec]; abel, dotProduct_add]
  rw [hquad]; linarith [(abs_le.mp hcs).1, hww, hzz_pos]

/-! ### 2. Unified Non-Degenerate Pipeline Witness -/

/-- **Joint non-degenerate intended-domain non-vacuity witness** combining a nonautonomous forced
oscillator on `StateSpace 2` ($\Delta t = 1/10$, $N_T = 2$, $N = 3$, $r = 2$, $\mathbf{p}_0 \ne
\mathbf{p}_1 \in [-1, 1]^6$) with exact `localParamFlow` decomposition, Koopman-invariant linear
observables, rank-$2$ SVD and `dmdReducedOp` recovery, distinct Grassmann ROBs with nonzero
`grassmannLog` and exact `grassmannExpSubspace` inversion, Procrustes alignment, and nonsingular
PROM exponential `isUnit_promExp`. -/
theorem exists_joint_nonautonomous_drips_dmd_witness :
    let dt : ℝ := 1 / 10; let Φ_cl := forcedOscillatorClampedField 2
    let b := quadraticPairBasis; let p₀ : Fin 6 → ℝ := ![1, 0, 0, 0, 0, 0]
    let p₁ : Fin 6 → ℝ := ![1 / 2, 1 / 2, 0, 1, 1, 0]; let pArr : Fin 2 → Fin 6 → ℝ := ![p₀, p₁]
    let S₀ : StateSpace 2 := WithLp.toLp 2 ![4 / 3, 0]
    ∃ (hΦ : Continuous (uncurry Φ_cl))
      (hL_S : ∀ u, LipschitzWith (4 : ℝ≥0) (fun x ↦ Φ_cl x u))
      (hb : ∀ j, ContinuousOn (b j) (Icc 0 dt)) (S_tilde : ℝ → StateSpace 2)
      (K₀ K₁ : Matrix (Fin 3) (Fin 3) ℝ) (V₀ V₁ : StiefelManifold 2 3)
      (Sigma Z₀ Z₁ : Matrix (Fin 2) (Fin 2) ℝ) (hP : IsUnit (V₀.1ᵀ * V₁.1))
      (U_proc Z_proc S_proc : Matrix.orthogonalGroup (Fin 2) ℝ) (σ_proc : Fin 2 → ℝ),
      p₀ ≠ p₁ ∧ (1 : ℕ) ≤ 2 ∧ (2 : ℕ) < 3 ∧
      IsNonautonomousODESolution forcedOscillatorField (globalParamInput dt b pArr) S₀
        (timeGrid dt 2) S_tilde ∧
      (∀ k : Fin 2, S_tilde (timeGrid dt (k.val + 1)) =
        localParamFlow Φ_cl dt b hΦ hL_S hb (by norm_num) (S_tilde (timeGrid dt k.val))
          (pArr k)) ∧
      LinearIndependent ℝ oscillatorAffineDict ∧
      (∀ x, evalObservables oscillatorAffineDict
        (localParamFlow Φ_cl dt b hΦ hL_S hb (by norm_num) x p₀) =
          K₀ *ᵥ evalObservables oscillatorAffineDict x) ∧
      (∀ x, evalObservables oscillatorAffineDict
        (localParamFlow Φ_cl dt b hΦ hL_S hb (by norm_num) x p₁) =
          K₁ *ᵥ evalObservables oscillatorAffineDict x) ∧
      IsKoopmanInvariantDict (fun x p ↦ localParamFlow Φ_cl dt b hΦ hL_S hb (by norm_num) x p)
        p₀ oscillatorAffineDict ∧
      IsKoopmanInvariantDict (fun x p ↦ localParamFlow Φ_cl dt b hΦ hL_S hb (by norm_num) x p)
        p₁ oscillatorAffineDict ∧
      IsExactRankRSVD (dmdSnapshotMatrix oscillatorAffineDict witnessInitSnaps₀) V₀.1 Sigma Z₀ ∧
      IsExactRankRSVD (dmdSnapshotMatrix oscillatorAffineDict witnessInitSnaps₁) V₁.1 Sigma Z₁ ∧
      dmdReducedOp V₀.1 (dmdSnapshotMatrix oscillatorAffineDict
        (fun j ↦ localParamFlow Φ_cl dt b hΦ hL_S hb (by norm_num) (witnessInitSnaps₀ j) p₀))
          Z₀ Sigma = reducedKoopmanOp V₀.1 K₀ ∧
      dmdReducedOp V₁.1 (dmdSnapshotMatrix oscillatorAffineDict
        (fun j ↦ localParamFlow Φ_cl dt b hΦ hL_S hb (by norm_num) (witnessInitSnaps₁ j) p₁))
          Z₁ Sigma = reducedKoopmanOp V₁.1 K₁ ∧
      stiefelToGrassmann V₀ ≠ stiefelToGrassmann V₁ ∧
      grassmannLog (by decide) V₀ V₁ hP ≠ 0 ∧
      grassmannExpSubspace (by decide) V₀ (grassmannLog (by decide) V₀ V₁ hP)
        (grassmannLog_mem_horizTangent (by decide) V₀ V₁ hP) = stiefelToGrassmann V₁ ∧
      (∀ i, 0 ≤ σ_proc i) ∧ V₁.1ᵀ * V₀.1 = U_proc.1 * Matrix.diagonal σ_proc * Z_proc.1ᵀ ∧
      S_proc.1 = U_proc.1 * Z_proc.1ᵀ ∧
      (∀ Q : Matrix.orthogonalGroup (Fin 2) ℝ,
        frobeniusNorm (V₁.1 * S_proc.1 - V₀.1) ≤ frobeniusNorm (V₁.1 * Q.1 - V₀.1)) ∧
      IsUnit (promExp (reducedKoopmanOp V₀.1 K₀)
        (entrywiseMatrixInterp (lagrangeInterpWeights ![0, 1] (1 / 2))
          ![0, promLog (reducedKoopmanOp V₀.1 K₀)
            (procrustesTransformROM S_proc (reducedKoopmanOp V₁.1 K₁))])) := by
  intro dt Φ_cl b p₀ p₁ pArr S₀
  have hdt : (0 : ℝ) < dt := by norm_num [dt]
  have hΦ := continuous_forcedOscillatorClampedField 2
  have h4eq : ((2 + 2 : ℝ).toNNReal) = (4 : ℝ≥0) := by ext; norm_num
  have hL_S : ∀ u, LipschitzWith (4 : ℝ≥0) (fun x ↦ Φ_cl x u) := fun u ↦
    h4eq ▸ lipschitzWith_forcedOscillatorClampedField (M := 2) (by norm_num) u
  have hb := continuousOn_quadraticPairBasis dt
  have hp_ne : p₀ ≠ p₁ := fun h ↦ by
    have h0 := congrFun h 0
    simp only [p₀, p₁, Fin.isValue, Matrix.cons_val_zero] at h0; norm_num at h0
  have hp₁0 : p₁ 0 = 1 / 2 := rfl; have hp₁1 : p₁ 1 = 1 / 2 := rfl; have hp₁2 : p₁ 2 = 0 := rfl
  have hpArr1 : pArr ⟨1, by decide⟩ = p₁ := rfl
  have hloc_abs0 : ∀ τ ∈ Icc 0 dt, |(localParamInput b p₀ τ) 0| ≤ 2 := fun τ _ ↦ by
    rw [localParamInput_quadraticPairBasis_apply_zero]; simp [p₀]
  have hloc_abs1 : ∀ τ ∈ Icc 0 dt, |(localParamInput b p₁ τ) 0| ≤ 2 := fun τ hτ ↦ by
    rw [localParamInput_quadraticPairBasis_apply_zero, hp₁0, hp₁1, hp₁2]; dsimp only [dt] at hτ
    rw [abs_of_nonneg (by linarith [hτ.1])]; linarith [hτ.2]
  have hglobal_abs : ∀ t ∈ Icc 0 (timeGrid dt 2), |(globalParamInput dt b pArr t) 0| ≤ 2 := by
    intro t _; have hterm (k : Fin 2) : |intervalIndicator (timeGrid dt k.val)
        (timeGrid dt (k.val + 1)) t *
        (localParamInput b (pArr k) (t - timeGrid dt k.val)) 0| ≤ 1 := by
      by_cases hmem : t ∈ Icc (timeGrid dt k.val) (timeGrid dt (k.val + 1))
      · rw [intervalIndicator_of_mem hmem, one_mul, localParamInput_quadraticPairBasis_apply_zero]
        fin_cases k
        · simp [pArr, p₀]
        · have hτ1 : 0 ≤ t - dt := by
            have h1 := hmem.1; rw [timeGrid_def] at h1; dsimp only [dt] at h1 ⊢; linarith
          have hτ2 : t - dt ≤ 1 / 10 := by
            have h2 := hmem.2; rw [timeGrid_def] at h2; dsimp only [dt] at h2 ⊢; linarith
          rw [hpArr1, hp₁0, hp₁1, hp₁2, timeGrid_def]; dsimp only [dt] at hτ1 hτ2 ⊢
          rw [abs_of_nonneg (by linarith)]; linarith
      · rw [intervalIndicator_of_notMem hmem, zero_mul, abs_zero]; norm_num
    have hcoord : (globalParamInput dt b pArr t) 0 = ∑ k : Fin 2,
        intervalIndicator (timeGrid dt k.val) (timeGrid dt (k.val + 1)) t *
          (localParamInput b (pArr k) (t - timeGrid dt k.val)) 0 := by
      rw [globalParamInput_def, Fin.sum_univ_two, Fin.sum_univ_two]; rfl
    rw [hcoord, Fin.sum_univ_two]; exact (abs_add_le _ _).trans (by linarith [hterm 0, hterm 1])
  obtain ⟨S_tilde, hS_cl⟩ :=
    exists_modified_isNonautonomousODESolution Φ_cl dt b hΦ hL_S hb hdt.le S₀ pArr
  have hS_unclamped : IsNonautonomousODESolution forcedOscillatorField
      (globalParamInput dt b pArr) S₀ (timeGrid dt 2) S_tilde := by
    refine ⟨hS_cl.continuousOn, hS_cl.initial, fun t ht ↦ ?_⟩
    have hsub : uIoc (0 : ℝ) t ⊆ Icc 0 (timeGrid dt 2) := by
      rw [uIoc_of_le ht.1]; exact Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)
    have hae : (fun τ ↦ Φ_cl (S_tilde τ) (globalParamInput dt b pArr τ)) =ᵐ[volume.restrict
        (uIoc 0 t)] (fun τ ↦ forcedOscillatorField (S_tilde τ) (globalParamInput dt b pArr τ)) := by
      filter_upwards [ae_restrict_mem measurableSet_uIoc] with τ hτ
      exact forcedOscillatorClampedField_eq_of_abs_le (S_tilde τ) (hglobal_abs τ (hsub hτ))
    refine ⟨(hS_cl.intervalIntegrable ht).congr_ae hae, ?_⟩
    rw [← intervalIntegral.integral_congr_ae_restrict hae]; exact hS_cl.eq_add_intervalIntegral ht
  obtain ⟨A₀, v₀, hv₀_zero, hA₀⟩ :=
    exists_forcedOscillator_local_affine_step hdt.le (continuousOn_localParamInput_Icc hb p₀)
  obtain ⟨A₁, v₁, _, hA₁⟩ :=
    exists_forcedOscillator_local_affine_step hdt.le (continuousOn_localParamInput_Icc hb p₁)
  have hv₀_eq : v₀ = 0 := hv₀_zero fun τ _ ↦ by
    rw [localParamInput_quadraticPairBasis_apply_one]; simp [p₀]
  subst hv₀_eq; let K₀ := oscillatorAffineMatrix A₀ 0; let K₁ := oscillatorAffineMatrix A₁ v₁
  have hflow₀ (x : StateSpace 2) :
      localParamFlow Φ_cl dt b hΦ hL_S hb hdt.le x p₀ = stateSpace2AffineStep A₀ 0 x () := by
    obtain ⟨S_loc, hS_loc, heq⟩ := localParamFlow_clamped_eq_unclamped hΦ hL_S hb p₀ hloc_abs0 x
    exact heq.trans (hA₀ x S_loc hS_loc)
  have hflow₁ (x : StateSpace 2) :
      localParamFlow Φ_cl dt b hΦ hL_S hb hdt.le x p₁ = stateSpace2AffineStep A₁ v₁ x () := by
    obtain ⟨S_loc, hS_loc, heq⟩ := localParamFlow_clamped_eq_unclamped hΦ hL_S hb p₁ hloc_abs1 x
    exact heq.trans (hA₁ x S_loc hS_loc)
  have hK₀_step : ∀ x, evalObservables oscillatorAffineDict
      (localParamFlow Φ_cl dt b hΦ hL_S hb hdt.le x p₀) =
      K₀ *ᵥ evalObservables oscillatorAffineDict x := fun x ↦ by
    rw [hflow₀ x]; exact (isKoopmanInvariantDict_oscillatorAffineDict A₀ 0).1 x
  have hK₁_step : ∀ x, evalObservables oscillatorAffineDict
      (localParamFlow Φ_cl dt b hΦ hL_S hb hdt.le x p₁) =
      K₁ *ᵥ evalObservables oscillatorAffineDict x := fun x ↦ by
    rw [hflow₁ x]; exact (isKoopmanInvariantDict_oscillatorAffineDict A₁ v₁).1 x
  have hdiag_u : IsUnit (Matrix.diagonal ![5 / 3, 13 / 4] : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal]; simp [isUnit_iff_ne_zero]
  have hSVD₀ : IsExactRankRSVD (dmdSnapshotMatrix oscillatorAffineDict witnessInitSnaps₀)
      witnessStiefel₀.1 (Matrix.diagonal ![5 / 3, 13 / 4]) (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [isExactRankRSVD_iff]; refine ⟨witnessStiefel₀.2, by simp, hdiag_u, ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [dmdSnapshotMatrix_apply, oscillatorAffineDict_def, witnessInitSnaps₀, witnessStiefel₀,
        Matrix.mul_apply, Matrix.vecMul, dotProduct, Matrix.diagonal_apply, Fin.sum_univ_two] <;>
      norm_num
  have hSVD₁ : IsExactRankRSVD (dmdSnapshotMatrix oscillatorAffineDict witnessInitSnaps₁)
      witnessStiefel₁.1 (Matrix.diagonal ![5 / 3, 13 / 4]) (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [isExactRankRSVD_iff]; refine ⟨witnessStiefel₁.2, by simp, hdiag_u, ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [dmdSnapshotMatrix_apply, oscillatorAffineDict_def, witnessInitSnaps₁, witnessStiefel₁,
        Matrix.mul_apply, Matrix.vecMul, dotProduct, Matrix.diagonal_apply, Fin.sum_univ_two] <;>
      norm_num
  have hY₂₀ := dmdSnapshotMatrix_eq_mul_of_step oscillatorAffineDict witnessInitSnaps₀ _ K₀
    fun j ↦ hK₀_step (witnessInitSnaps₀ j)
  have hY₂₁ := dmdSnapshotMatrix_eq_mul_of_step oscillatorAffineDict witnessInitSnaps₁ _ K₁
    fun j ↦ hK₁_step (witnessInitSnaps₁ j)
  let U_proc : Matrix.orthogonalGroup (Fin 2) ℝ := ⟨Matrix.diagonal ![1, -1], by
    rw [Matrix.mem_orthogonalGroup_iff']; ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two]⟩
  let Z_proc : Matrix.orthogonalGroup (Fin 2) ℝ := 1; let σ_proc : Fin 2 → ℝ := ![1, 119 / 169]
  have hσ_proc : ∀ i, 0 ≤ σ_proc i := fun i ↦ by fin_cases i <;> norm_num [σ_proc]
  have hproc_svd : witnessStiefel₁.1ᵀ * witnessStiefel₀.1 =
      U_proc.1 * Matrix.diagonal σ_proc * Z_proc.1ᵀ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [witnessStiefel₀, witnessStiefel₁, U_proc,
      Z_proc, σ_proc, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_two] <;> norm_num
  obtain ⟨hS_orth, hproc_min⟩ := procrustes_minimizes_frobenius witnessStiefel₁ witnessStiefel₀
    U_proc Z_proc σ_proc hσ_proc hproc_svd
  let S_proc : Matrix.orthogonalGroup (Fin 2) ℝ := ⟨U_proc.1 * Z_proc.1ᵀ, hS_orth⟩
  have hB₀_unit : IsUnit (reducedKoopmanOp witnessStiefel₀.1 K₀) :=
    isUnit_witness_reducedKoopmanOp hΦ hL_S hb A₀ hflow₀
  refine ⟨hΦ, hL_S, hb, S_tilde, K₀, K₁, witnessStiefel₀, witnessStiefel₁,
    Matrix.diagonal ![5 / 3, 13 / 4], 1, 1, isUnit_witnessOverlap, U_proc, Z_proc, S_proc,
    σ_proc, hp_ne, by decide, by decide, hS_unclamped,
    modified_solution_step_eq_localParamFlow Φ_cl dt b hΦ hL_S hb hdt hS_cl,
    linearIndependent_oscillatorAffineDict, hK₀_step, hK₁_step,
    (exists_koopmanMatrix_of_isKoopmanInvariantDict _ p₀ oscillatorAffineDict).mpr ⟨K₀, hK₀_step⟩,
    (exists_koopmanMatrix_of_isKoopmanInvariantDict _ p₁ oscillatorAffineDict).mpr ⟨K₁, hK₁_step⟩,
    hSVD₀, hSVD₁, hSVD₀.dmdReducedOp_eq_reducedKoopmanOp hY₂₀,
    hSVD₁.dmdReducedOp_eq_reducedKoopmanOp hY₂₁, stiefelToGrassmann_witness_ne,
    grassmannLog_witness_ne_zero, grassmannExpSubspace_grassmannLog (by decide) witnessStiefel₀
      witnessStiefel₁ isUnit_witnessOverlap, hσ_proc, hproc_svd, rfl, hproc_min,
    isUnit_promExp hB₀_unit _⟩

end Papers.arxiv_2306_15618
