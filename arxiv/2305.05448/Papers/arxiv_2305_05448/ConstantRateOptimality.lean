/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hung-Hsu Chou, Holger Rauhut, Rachel Ward,
   "Robust Implicit Regularization via Weight Normalization", arXiv:2305.05448 (v4),
   https://arxiv.org/abs/2305.05448, DOI: https://doi.org/10.1093/imaiai/iaae022. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_05448.WeightedL1Optimality
import Papers.arxiv_2305_05448.BasicDynamics
import PaperLib.Analysis.ODE.AutonomousFlow

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Global Existence and Constant-Rate Weight-Normalized Optimality

This module formalizes `\label{theorem:optimality_constant_rate}` (Theorem 2.2 of
Chou–Rauhut–Ward, `arXiv:2305.05448v4`, `main.tex:427-446`), together with global existence and
uniqueness of the positive unnormalized gradient flow when $\ker(\mathbf{A}) \cap \mathbb{R}_{>0}^N
\ne \emptyset$:

- `existsUnique_isUnnormGradientFlow_of_kernelPos`: global forward existence and uniqueness on
  $[0, \infty)$ for the unnormalized gradient flow via
  `ODE.existsUnique_globalForward_of_compactTrapping` on the positive orthant.
- `one_le_magnificationFactor`: lower bound $1 \le \rho$ under the `v4` initialization order
  $\sqrt{\tilde{\eta}} \le r_0 \le \|\mathbf{A}^\dagger \mathbf{b}\|_2^{1/L}$.
- `optimality_constant_rate`: exponential loss decay and weighted $\ell_1$-optimality bound for
  $(\eta_r, \eta_{\mathbf{u}}) = (\tilde{\eta}, 1)$ under $\sqrt{\tilde{\eta}} \le r_0 \le
  \|\mathbf{A}^\dagger \mathbf{b}\|_2^{1/L}$, with the omitted hypotheses
  $\tilde{\mathbf{x}}_\infty \in S_+$ and $c_L (\rho^{-L} \beta_1) < Q$ made explicit and
  `l1ErrorBound` using the intended Chou–Maly–Rauhut exponent $1 - 2/L$ (see `README.md`
  `## Formalization Notes`).

For the concrete intended-domain non-vacuity witness `intended_domain_nonvacuity`, see
`Papers.arxiv_2305_05448.ConstantRateWitness`.
-/

public section

noncomputable section

open Filter Set Topology Real
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2305_05448

/-! ### Private Calculus, Continuity, and Trapping Helpers -/

section Helpers

private lemma hasDerivAt_euclidean_coord {N : ℕ} {x : ℝ → EuclideanSpace ℝ (Fin N)}
    {x' : EuclideanSpace ℝ (Fin N)} {t : ℝ} (hx : HasDerivAt x x' t) (i : Fin N) :
    HasDerivAt (fun s ↦ x s i) (x' i) t :=
  (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t hx

private lemma continuousOn_euclidean_coord {N : ℕ} {g : ℝ → EuclideanSpace ℝ (Fin N)}
    {s : Set ℝ} (hg : ContinuousOn g s) (i : Fin N) :
    ContinuousOn (fun t ↦ g t i) s :=
  (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ).continuous.comp_continuousOn hg

private lemma isOpen_posOrthant (N : ℕ) :
    IsOpen {x : EuclideanSpace ℝ (Fin N) | isPosVec x} := by
  have heq : {x : EuclideanSpace ℝ (Fin N) | isPosVec x} =
      ⋂ i : Fin N, (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ) ⁻¹' Ioi 0 := by
    ext x; simp [isPosVec_iff]
  rw [heq]
  exact isOpen_iInter_of_finite fun i ↦
    isOpen_Ioi.preimage (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ).continuous

private lemma norm_le_sum_abs {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) :
    ‖x‖ ≤ ∑ i : Fin N, |x i| := by
  have hsq : ‖x‖ ^ 2 ≤ (∑ i : Fin N, |x i|) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ i : Fin N, ‖x i‖ ^ 2 = ∑ i : Fin N, |x i| ^ 2 := by simp [Real.norm_eq_abs]
      _ ≤ (∑ i : Fin N, |x i|) ^ 2 := Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ abs_nonneg _
  nlinarith [norm_nonneg x,
    Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) ↦ abs_nonneg (x i))]

private lemma contDiff_gradFactorizedLoss {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ)
    (b : EuclideanSpace ℝ (Fin M)) (L : ℕ) :
    ContDiff ℝ 1 (gradFactorizedLoss A b L) := by
  let e : (Fin N → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin N) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin N ↦ ℝ)).symm
  have hcoord : ∀ i : Fin N, ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin N) ↦ x i) := fun i ↦
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ).contDiff
  have hpowL : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin N) ↦ hadamardPowNat x L) := by
    have hfun : (fun x : EuclideanSpace ℝ (Fin N) ↦ hadamardPowNat x L) =
        (fun x ↦ e (fun i : Fin N ↦ x i ^ L)) := funext fun x ↦ hadamardPowNat_def x L
    rw [hfun]; exact e.contDiff.comp (contDiff_pi.mpr fun i ↦ (hcoord i).pow L)
  have hres : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin N) ↦
      Aᵀ.toEuclideanLin (A.toEuclideanLin (hadamardPowNat x L) - b)) := by
    have heq : (fun x : EuclideanSpace ℝ (Fin N) ↦
        Aᵀ.toEuclideanLin (A.toEuclideanLin (hadamardPowNat x L) - b)) =
        (fun x ↦ (Aᵀ.toEuclideanLin.comp A.toEuclideanLin).toContinuousLinearMap
          (hadamardPowNat x L) - Aᵀ.toEuclideanLin b) := by
      ext x i; simp [map_sub]
    rw [heq]
    exact (ContinuousLinearMap.contDiff _ |>.comp hpowL).sub contDiff_const
  have hfun : gradFactorizedLoss A b L =
      (fun x ↦ e (fun i : Fin N ↦
        Aᵀ.toEuclideanLin (A.toEuclideanLin (hadamardPowNat x L) - b) i * x i ^ (L - 1))) := by
    ext x i; simp [e, gradFactorizedLoss_apply]
  rw [hfun]
  exact e.contDiff.comp
    (contDiff_pi.mpr fun i ↦ ((hcoord i).comp hres).mul ((hcoord i).pow (L - 1)))

private lemma continuousOn_finset_sum' {ι : Type*} (s : Finset ι)
    (f : ι → ℝ → ℝ) {t : Set ℝ} (hf : ∀ i ∈ s, ContinuousOn (f i) t) :
    ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuousOn_const]
  | insert a s ha ih =>
      exact ((hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))).congr
        fun x _ ↦ by simp [Finset.sum_insert ha]

private lemma continuousOn_specificBregmanDiv_pos {N : ℕ} {L : ℕ} (hL : 2 ≤ L)
    (z : EuclideanSpace ℝ (Fin N)) {γ : ℝ → EuclideanSpace ℝ (Fin N)} {s : Set ℝ}
    (hγ_cont : ContinuousOn γ s) (hγ_pos : ∀ t ∈ s, isPosVec (γ t)) :
    ContinuousOn (fun t ↦ specificBregmanDiv L z (hadamardPowNat (γ t) L)) s := by
  have hfun : (fun t ↦ specificBregmanDiv L z (hadamardPowNat (γ t) L)) =
      (fun t ↦ ∑ i : Fin N, bregmanTerm L (z i) (γ t i ^ L)) := by
    ext t; rw [specificBregmanDiv_eq_sum]; simp
  rw [hfun]
  refine continuousOn_finset_sum' Finset.univ _ fun i _ ↦ ?_
  by_cases hL2 : L = 2
  · subst hL2
    have hcoord : ContinuousOn (fun t ↦ γ t i ^ 2) s :=
      (continuousOn_euclidean_coord hγ_cont i).pow 2
    have hpos_L : ∀ t ∈ s, 0 < γ t i ^ 2 := fun t ht ↦ pow_pos (isPosVec_iff.mp (hγ_pos t ht) i) 2
    simp only [bregmanTerm_def, ↓reduceIte]
    exact continuousOn_const.mul (((continuousOn_const.sub
      (continuousOn_const.mul (hcoord.log fun t ht ↦ ne_of_gt (hpos_L t ht)))).sub
        continuousOn_const).add hcoord)
  · have hcoord : ContinuousOn (fun t ↦ γ t i ^ L) s :=
      (continuousOn_euclidean_coord hγ_cont i).pow L
    have hpos_L : ∀ t ∈ s, 0 < γ t i ^ L := fun t ht ↦ pow_pos (isPosVec_iff.mp (hγ_pos t ht) i) L
    simp only [bregmanTerm_def, hL2, ↓reduceIte]
    exact (continuousOn_const.mul (continuousOn_const.sub
      (hcoord.rpow_const fun t ht ↦ Or.inl (ne_of_gt (hpos_L t ht))))).sub
      ((continuousOn_const.mul
        (hcoord.rpow_const fun t ht ↦ Or.inl (ne_of_gt (hpos_L t ht)))).mul
          (continuousOn_const.sub hcoord))

private lemma hasDerivAt_gradSpecificBregmanPotential_apply_unnorm {M N : ℕ}
    (A : Matrix (Fin M) (Fin N) ℝ) (b : EuclideanSpace ℝ (Fin M)) {L : ℕ} (hL : 2 ≤ L)
    {x : ℝ → EuclideanSpace ℝ (Fin N)} {t : ℝ}
    (hx : HasDerivAt x (-gradFactorizedLoss A b L (x t)) t)
    (hxt_pos : isPosVec (x t)) (i : Fin N) :
    HasDerivAt (fun s ↦ gradSpecificBregmanPotential L (hadamardPowNat (x s) L) i)
      (-(Aᵀ.toEuclideanLin (A.toEuclideanLin (hadamardPowNat (x t) L) - b)) i) t := by
  have hL_ne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hxti : 0 < x t i := isPosVec_iff.mp hxt_pos i
  by_cases hL2 : L = 2
  · subst hL2
    have hxi : HasDerivAt (fun s ↦ x s i)
        (-((Aᵀ.toEuclideanLin (A.toEuclideanLin (hadamardPowNat (x t) 2) - b)) i * x t i)) t := by
      convert hasDerivAt_euclidean_coord hx i using 1; simp [gradFactorizedLoss_apply]
    have hpos_ev : ∀ᶠ s in 𝓝 t, 0 < x s i := continuousAt_const.eventually_lt hxi.continuousAt hxti
    have heq : (fun s ↦ gradSpecificBregmanPotential 2 (hadamardPowNat (x s) 2) i) =ᶠ[𝓝 t]
        (fun s ↦ Real.log (x s i)) := by
      filter_upwards [hpos_ev] with s _
      simp only [gradSpecificBregmanPotential_apply, ↓reduceIte, hadamardPowNat_apply]
      rw [Real.log_pow]; push_cast; ring
    refine ((hxi.log (ne_of_gt hxti)).congr_of_eventuallyEq heq).congr_deriv ?_
    field_simp [ne_of_gt hxti]
  · have h2subL_ne : (2 : ℝ) - (L : ℝ) ≠ 0 := by
      have : (2 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 2 < L)
      linarith
    have hxi : HasDerivAt (fun s ↦ x s i)
        (-((Aᵀ.toEuclideanLin (A.toEuclideanLin (hadamardPowNat (x t) L) - b)) i *
          x t i ^ (L - 1))) t := by
      convert hasDerivAt_euclidean_coord hx i using 1; simp [gradFactorizedLoss_apply]
    have hpos_ev : ∀ᶠ s in 𝓝 t, 0 < x s i := continuousAt_const.eventually_lt hxi.continuousAt hxti
    have heq : (fun s ↦ gradSpecificBregmanPotential L (hadamardPowNat (x s) L) i) =ᶠ[𝓝 t]
        (fun s ↦ ((1 : ℝ) / (2 - (L : ℝ))) * x s i ^ ((2 : ℝ) - (L : ℝ))) := by
      filter_upwards [hpos_ev] with s hs
      simp only [gradSpecificBregmanPotential_apply, hL2, ↓reduceIte, hadamardPowNat_apply]
      rw [← Real.rpow_natCast (x s i) L, ← Real.rpow_mul (le_of_lt hs),
        show (L : ℝ) * ((2 : ℝ) / (L : ℝ) - 1) = (2 : ℝ) - (L : ℝ) by field_simp [hL_ne]]
    have hd := ((HasDerivAt.rpow_const (p := (2 : ℝ) - (L : ℝ)) hxi
      (Or.inl (ne_of_gt hxti))).const_mul ((1 : ℝ) / (2 - (L : ℝ)))).congr_of_eventuallyEq heq
    refine hd.congr_deriv ?_
    have hcancel : x t i ^ ((2 : ℝ) - (L : ℝ) - 1) * x t i ^ (L - 1) = 1 := by
      rw [← Real.rpow_natCast (x t i) (L - 1), ← Real.rpow_add hxti,
        Nat.cast_sub (by omega), Nat.cast_one,
        show (2 : ℝ) - (L : ℝ) - 1 + ((L : ℝ) - 1) = 0 by ring, Real.rpow_zero]
    calc ((1 : ℝ) / (2 - (L : ℝ))) *
          (-((Aᵀ.toEuclideanLin (A.toEuclideanLin (hadamardPowNat (x t) L) - b)) i *
              x t i ^ (L - 1)) * ((2 : ℝ) - (L : ℝ)) * x t i ^ ((2 : ℝ) - (L : ℝ) - 1))
        = -((Aᵀ.toEuclideanLin (A.toEuclideanLin (hadamardPowNat (x t) L) - b)) i *
            (x t i ^ ((2 : ℝ) - (L : ℝ) - 1) * x t i ^ (L - 1))) := by field_simp [h2subL_ne]
      _ = -(Aᵀ.toEuclideanLin (A.toEuclideanLin (hadamardPowNat (x t) L) - b)) i := by
          rw [hcancel, mul_one]

private lemma continuousOn_inner_gradSpecificBregmanPotential {N : ℕ} {L : ℕ} (hL : 2 ≤ L)
    (v : EuclideanSpace ℝ (Fin N)) {γ : ℝ → EuclideanSpace ℝ (Fin N)} {s : Set ℝ}
    (hγ_cont : ContinuousOn γ s) (hγ_pos : ∀ t ∈ s, isPosVec (γ t)) :
    ContinuousOn (fun t ↦ ⟪gradSpecificBregmanPotential L (hadamardPowNat (γ t) L), v⟫_ℝ) s := by
  have hL_ne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hfun : (fun t ↦ ⟪gradSpecificBregmanPotential L (hadamardPowNat (γ t) L), v⟫_ℝ) =
      (fun t ↦ ∑ i : Fin N, gradSpecificBregmanPotential L (hadamardPowNat (γ t) L) i * v i) := by
    ext t; simp [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_comm]
  rw [hfun]
  refine continuousOn_finset_sum' Finset.univ _ fun i _ ↦ ?_
  have hc := continuousOn_euclidean_coord hγ_cont i
  have hpos : ∀ t ∈ s, 0 < γ t i := fun t ht ↦ isPosVec_iff.mp (hγ_pos t ht) i
  by_cases hL2 : L = 2
  · subst hL2
    refine ((hc.log fun t ht ↦ ne_of_gt (hpos t ht)).mul
      (continuousOn_const (c := v i))).congr fun t _ ↦ ?_
    dsimp only [Pi.mul_apply]
    simp only [gradSpecificBregmanPotential_apply, ↓reduceIte, hadamardPowNat_apply]
    rw [Real.log_pow]; push_cast; ring
  · refine (((continuousOn_const (c := (1 : ℝ) / ((2 : ℝ) - (L : ℝ)))).mul
        (hc.rpow_const (p := (2 : ℝ) - (L : ℝ)) fun t ht ↦
          Or.inl (ne_of_gt (hpos t ht)))).mul
      (continuousOn_const (c := v i))).congr fun t ht ↦ ?_
    dsimp only [Pi.mul_apply]
    simp only [gradSpecificBregmanPotential_apply, hL2, ↓reduceIte, hadamardPowNat_apply]
    rw [← Real.rpow_natCast (γ t i) L, ← Real.rpow_mul (le_of_lt (hpos t ht)),
      show (L : ℝ) * ((2 : ℝ) / (L : ℝ) - 1) = (2 : ℝ) - (L : ℝ) by field_simp [hL_ne]]

private lemma antitoneOn_Ico_of_hasDerivAt_nonpos_Ioo {f f' : ℝ → ℝ} {T : ℝ}
    (hcont : ContinuousOn f (Ico 0 T)) (hderiv : ∀ t ∈ Ioo 0 T, HasDerivAt f (f' t) t)
    (hnonpos : ∀ t ∈ Ioo 0 T, f' t ≤ 0) :
    AntitoneOn f (Ico 0 T) :=
  antitoneOn_of_deriv_nonpos (convex_Ico 0 T) hcont
    (fun t ht ↦ by
      rw [interior_Ico] at ht; exact (hderiv t ht).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ by rw [interior_Ico] at ht; rw [(hderiv t ht).deriv]; exact hnonpos t ht)

private lemma const_Ico_of_hasDerivAt_zero_Ioo {f : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hcont : ContinuousOn f (Ico 0 T)) (hderiv : ∀ t ∈ Ioo 0 T, HasDerivAt f 0 t) :
    ∀ t ∈ Ico 0 T, f t = f 0 := by
  have hanti := antitoneOn_Ico_of_hasDerivAt_nonpos_Ioo hcont hderiv (fun _ _ ↦ le_rfl)
  have hneg := antitoneOn_Ico_of_hasDerivAt_nonpos_Ioo hcont.neg
    (fun t ht ↦ by simpa [Pi.neg_def] using (hderiv t ht).fun_neg) (fun _ _ ↦ le_rfl)
  intro t ht
  have h1 : f t ≤ f 0 := hanti ⟨le_rfl, hT⟩ ht ht.1
  have h2 : (-f) t ≤ (-f) 0 := hneg ⟨le_rfl, hT⟩ ht ht.1
  change -f t ≤ -f 0 at h2
  linarith

private lemma lowerBound_of_inner_gradBregman_const {N : ℕ} {L : ℕ} (hL : 2 ≤ L) {B : ℝ}
    {v : EuclideanSpace ℝ (Fin N)} (hv_pos : isPosVec v) (C₀ : ℝ) :
    ∃ c > 0, ∀ {y : EuclideanSpace ℝ (Fin N)}, isPosVec y → (∀ i, y i ≤ B) →
      ⟪gradSpecificBregmanPotential L (hadamardPowNat y L), v⟫_ℝ = C₀ →
      ∀ i, c ≤ y i := by
  have hv_pos' := isPosVec_iff.mp hv_pos
  have hL_ne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  by_cases hN : Nonempty (Fin N)
  · have : Nonempty (Fin N) := hN
    by_cases hL2 : L = 2
    · subst hL2
      let c_coord : Fin N → ℝ := fun i ↦
        Real.exp ((C₀ - ∑ j ∈ Finset.univ.erase i, Real.log B * v j) / v i)
      refine ⟨Finset.univ.inf' Finset.univ_nonempty c_coord,
        (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ Real.exp_pos _,
        fun {y} hy_pos hy_ub hinner i ↦ (Finset.inf'_le c_coord (Finset.mem_univ i)).trans ?_⟩
      have hy' := isPosVec_iff.mp hy_pos
      have h : ∑ j : Fin N, Real.log (y j) * v j = C₀ := by
        rw [PiLp.inner_apply] at hinner
        refine Eq.trans (Finset.sum_congr rfl fun j _ ↦ ?_) hinner
        simp only [gradSpecificBregmanPotential_apply, ↓reduceIte, hadamardPowNat_apply,
          RCLike.inner_apply, conj_trivial]
        rw [Real.log_pow]; push_cast; ring
      have hsum_ge : C₀ ≤ Real.log (y i) * v i +
          ∑ j ∈ Finset.univ.erase i, Real.log (y j) * v j := by
        rw [← h]; exact le_of_eq (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
      have hrest_le : ∑ j ∈ Finset.univ.erase i, Real.log (y j) * v j ≤
          ∑ j ∈ Finset.univ.erase i, Real.log B * v j :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right
          (Real.log_le_log (hy' j) (hy_ub j)) (le_of_lt (hv_pos' j))
      have hdiv_le : (C₀ - ∑ j ∈ Finset.univ.erase i, Real.log B * v j) / v i ≤ Real.log (y i) := by
        rw [div_le_iff₀ (hv_pos' i)]; linarith
      exact (Real.exp_le_exp.mpr hdiv_le).trans_eq (Real.exp_log (hy' i))
    · let p : ℝ := (2 : ℝ) - (L : ℝ)
      have hp_neg : p < 0 := by
        have : (2 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 2 < L)
        simp only [p]; linarith
      let C₁ : ℝ := p * C₀
      let c_coord : Fin N → ℝ := fun i ↦
        (max 1 ((C₁ - ∑ j ∈ Finset.univ.erase i, B ^ p * v j) / v i)) ^ (1 / p)
      refine ⟨Finset.univ.inf' Finset.univ_nonempty c_coord,
        (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦
          Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) _,
        fun {y} hy_pos hy_ub hinner i ↦ (Finset.inf'_le c_coord (Finset.mem_univ i)).trans ?_⟩
      have hy' := isPosVec_iff.mp hy_pos
      have hsum_eq : ∑ j : Fin N, y j ^ p * v j = C₁ := by
        have h : (1 / p) * ∑ j : Fin N, y j ^ p * v j = C₀ := by
          rw [PiLp.inner_apply] at hinner; rw [Finset.mul_sum]
          refine Eq.trans (Finset.sum_congr rfl fun j _ ↦ ?_) hinner
          simp only [gradSpecificBregmanPotential_apply, hL2, ↓reduceIte, hadamardPowNat_apply,
            RCLike.inner_apply, conj_trivial]
          rw [← Real.rpow_natCast (y j) L, ← Real.rpow_mul (le_of_lt (hy' j)),
            show (L : ℝ) * ((2 : ℝ) / (L : ℝ) - 1) = p by simp only [p]; field_simp [hL_ne]]
          simp only [p]; ring
        have hp_ne : p ≠ 0 := ne_of_lt hp_neg
        calc ∑ j : Fin N, y j ^ p * v j = p * ((1 / p) * ∑ j : Fin N, y j ^ p * v j) := by
              field_simp [hp_ne]
          _ = C₁ := by rw [h]
      have hsum_le : y i ^ p * v i + ∑ j ∈ Finset.univ.erase i, y j ^ p * v j ≤ C₁ := by
        rw [← hsum_eq]
        exact le_of_eq
          (Finset.add_sum_erase Finset.univ (fun j ↦ y j ^ p * v j) (Finset.mem_univ i))
      have hrest_ge : ∑ j ∈ Finset.univ.erase i, B ^ p * v j ≤
          ∑ j ∈ Finset.univ.erase i, y j ^ p * v j :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_nonpos (hy' j) (hy_ub j) (le_of_lt hp_neg))
          (le_of_lt (hv_pos' j))
      have hdiv_le : y i ^ p ≤ (C₁ - ∑ j ∈ Finset.univ.erase i, B ^ p * v j) / v i := by
        rw [le_div_iff₀ (hv_pos' i)]; linarith
      have hpow_le := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos (hy' i) p)
        (hdiv_le.trans (le_max_right (1 : ℝ) _)) (one_div_nonpos.mpr (le_of_lt hp_neg))
      rwa [← Real.rpow_mul (le_of_lt (hy' i)), mul_one_div_cancel (ne_of_lt hp_neg),
        Real.rpow_one] at hpow_le
  · exact ⟨1, zero_lt_one, fun _ _ _ i ↦ False.elim (hN ⟨i⟩)⟩

end Helpers

/-! ### Global Existence and Uniqueness of Unnormalized Gradient Flow -/

section GlobalUnnormFlow

/-- Global forward existence and uniqueness on $[0, \infty)$ for the unnormalized gradient flow
$\mathbf{x}'(t) = -\nabla \mathcal{L}(\mathbf{x}(t))$ starting from $\mathbf{x}_0 > 0$, when
$S_+ \ne \emptyset$ and $\ker(\mathbf{A})$ contains a strictly positive vector. -/
theorem existsUnique_isUnnormGradientFlow_of_kernelPos {M N : ℕ}
    (A : Matrix (Fin M) (Fin N) ℝ) (b : EuclideanSpace ℝ (Fin M)) {L : ℕ} (hL : 2 ≤ L)
    (hS : (nonnegSolSet A b).Nonempty) (hv : ∃ v, isPosVec v ∧ A.toEuclideanLin v = 0)
    {x₀ : EuclideanSpace ℝ (Fin N)} (hx₀ : isPosVec x₀) :
    ∃ x : ℝ → EuclideanSpace ℝ (Fin N),
      x 0 = x₀ ∧ IsUnnormGradientFlow A b L x ∧
      ∀ y : ℝ → EuclideanSpace ℝ (Fin N),
        y 0 = x₀ → IsUnnormGradientFlow A b L y → EqOn y x (Ici 0) := by
  let U : Set (EuclideanSpace ℝ (Fin N)) := {x | isPosVec x}
  have hU : IsOpen U := isOpen_posOrthant N
  let vf : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) :=
    fun x ↦ -gradFactorizedLoss A b L x
  have hvf : ContDiffOn ℝ 1 vf U := (contDiff_gradFactorizedLoss A b L).neg.contDiffOn
  have ⟨z, hz⟩ := hS
  have hz_nn : isNonnegVec z := (mem_nonnegSolSet_iff.mp hz).1
  obtain ⟨v_ker, hv_pos, hv_ker⟩ := hv
  let D₀ : ℝ := specificBregmanDiv L z (hadamardPowNat x₀ L)
  have hB₁_ex : ∀ i : Fin N, ∃ B_i : ℝ,
      ∀ y : ℝ, 0 < y → bregmanTerm L (z i) y ≤ D₀ → y ≤ B_i := fun i ↦
    bregmanTerm_upper_bound hL (isNonnegVec_iff.mp hz_nn i)
  choose B₁ hB₁ using hB₁_ex
  let B : ℝ := 1 + ∑ i : Fin N, max (B₁ i) 0
  have hB₁_le_B : ∀ i : Fin N, B₁ i ≤ B := fun i ↦ by
    have : B₁ i ≤ ∑ j : Fin N, max (B₁ j) 0 :=
      (le_max_left (B₁ i) 0).trans
        (Finset.single_le_sum (fun j _ ↦ le_max_right (B₁ j) 0) (Finset.mem_univ i))
    linarith
  let C₀ : ℝ := ⟪gradSpecificBregmanPotential L (hadamardPowNat x₀ L), v_ker⟫_ℝ
  obtain ⟨c, hc_pos, hc_lb⟩ := lowerBound_of_inner_gradBregman_const hL hv_pos C₀
  let K : Set (EuclideanSpace ℝ (Fin N)) := {x | ∀ i : Fin N, c ≤ x i ∧ x i ≤ B}
  have hK_closed : IsClosed K := by
    rw [show K = ⋂ i : Fin N,
        (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ) ⁻¹' Icc c B by ext x; simp [K]]
    exact isClosed_iInter fun i ↦
      isClosed_Icc.preimage (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ).continuous
  have hK_sub : K ⊆ Metric.closedBall 0 ((N : ℝ) * B) := fun x hx ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    refine (norm_le_sum_abs x).trans ?_
    calc ∑ i : Fin N, |x i| ≤ ∑ _i : Fin N, B := Finset.sum_le_sum fun i _ ↦ by
          rw [abs_of_pos (lt_of_lt_of_le hc_pos (hx i).1)]; exact (hx i).2
      _ = (N : ℝ) * B := by simp
  have hK : IsCompact K :=
    (isCompact_closedBall 0 ((N : ℝ) * B)).of_isClosed_subset hK_closed hK_sub
  have hKU : K ⊆ U := fun x hx ↦ isPosVec_iff.mpr fun i ↦ lt_of_lt_of_le hc_pos (hx i).1
  have htrap : ∀ (T : ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin N)), 0 < T → γ 0 = x₀ →
      (∀ t ∈ Ico 0 T, γ t ∈ U ∧ HasDerivWithinAt γ (vf (γ t)) (Ici 0) t) →
      ∀ t ∈ Ico 0 T, γ t ∈ K := by
    intro T γ hT hγ0 hγ t ht i
    have hγ_cont : ContinuousOn γ (Ico 0 T) := fun s hs ↦
      (hγ s hs).2.continuousWithinAt.mono Ico_subset_Ici_self
    have hγ_deriv : ∀ s ∈ Ioo 0 T, HasDerivAt γ (-gradFactorizedLoss A b L (γ s)) s :=
      fun s hs ↦ (hγ s (Ioo_subset_Ico_self hs)).2.hasDerivAt (Ici_mem_nhds hs.1)
    have hD_anti : AntitoneOn (fun s ↦ specificBregmanDiv L z (hadamardPowNat (γ s) L))
        (Ico 0 T) :=
      antitoneOn_Ico_of_hasDerivAt_nonpos_Ioo
        (continuousOn_specificBregmanDiv_pos hL z hγ_cont fun s hs ↦ (hγ s hs).1)
        (f' := fun s ↦ -2 * (L : ℝ) * (1 : ℝ) * factorizedLoss A b L (γ s))
        (fun s hs ↦ hasDerivAt_specificBregmanDiv_of_hasDerivAt_grad A b hL
          (by simpa using hγ_deriv s hs) (hγ s (Ioo_subset_Ico_self hs)).1 hz)
        fun s _ ↦ by
          have : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
          nlinarith [factorizedLoss_nonneg A b L (γ s)]
    have hD_le : specificBregmanDiv L z (hadamardPowNat (γ t) L) ≤ D₀ := by
      simpa [D₀, hγ0] using hD_anti ⟨le_rfl, hT⟩ ht ht.1
    have h_ub : ∀ j : Fin N, γ t j ≤ B := fun j ↦ by
      have hterm_j : bregmanTerm L (z j) (γ t j ^ L) ≤ D₀ := by
        refine le_trans ?_ hD_le
        rw [specificBregmanDiv_eq_sum]; simp_rw [hadamardPowNat_apply]
        exact Finset.single_le_sum (fun k _ ↦ bregmanTerm_nonneg hL
          (isNonnegVec_iff.mp hz_nn k) (pow_pos (isPosVec_iff.mp (hγ t ht).1 k) L))
          (Finset.mem_univ j)
      have hpow_j : γ t j ^ L ≤ B :=
        (hB₁ j (γ t j ^ L) (pow_pos (isPosVec_iff.mp (hγ t ht).1 j) L) hterm_j).trans
          (hB₁_le_B j)
      rcases le_or_gt (γ t j) 1 with hle1 | hgt1
      · linarith [show (0 : ℝ) ≤ ∑ k : Fin N, max (B₁ k) 0 from
          Finset.sum_nonneg fun _ _ ↦ le_max_right _ _]
      · exact (le_self_pow₀ hgt1.le (by omega : L ≠ 0)).trans hpow_j
    have hI_const :
        ⟪gradSpecificBregmanPotential L (hadamardPowNat (γ t) L), v_ker⟫_ℝ = C₀ := by
      have heq0 : ⟪gradSpecificBregmanPotential L (hadamardPowNat (γ 0) L), v_ker⟫_ℝ = C₀ := by
        simp [C₀, hγ0]
      refine (const_Ico_of_hasDerivAt_zero_Ioo hT
        (continuousOn_inner_gradSpecificBregmanPotential hL v_ker hγ_cont
          fun s hs ↦ (hγ s hs).1) (fun s hs ↦ ?_) t ht).trans heq0
      have hsum : HasDerivAt (fun τ ↦ ∑ j : Fin N,
          gradSpecificBregmanPotential L (hadamardPowNat (γ τ) L) j * v_ker j)
          (∑ j : Fin N,
            (-(Aᵀ.toEuclideanLin (A.toEuclideanLin (hadamardPowNat (γ s) L) - b)) j) * v_ker j)
          s :=
        HasDerivAt.fun_sum fun j _ ↦
          (hasDerivAt_gradSpecificBregmanPotential_apply_unnorm A b hL (hγ_deriv s hs)
            (hγ s (Ioo_subset_Ico_self hs)).1 j).mul_const (v_ker j)
      have hfun : (fun τ ↦ ⟪gradSpecificBregmanPotential L (hadamardPowNat (γ τ) L), v_ker⟫_ℝ) =
          (fun τ ↦ ∑ j : Fin N,
            gradSpecificBregmanPotential L (hadamardPowNat (γ τ) L) j * v_ker j) := by
        ext τ; simp [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_comm]
      rw [hfun]; convert hsum using 1
      have horth :
          ⟪-(Aᵀ.toEuclideanLin (A.toEuclideanLin (hadamardPowNat (γ s) L) - b)), v_ker⟫_ℝ = 0 := by
        rw [inner_neg_left, inner_transpose_mulVec_eq, hv_ker, inner_zero_right, neg_zero]
      simpa [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_comm] using horth.symm
    exact ⟨hc_lb (hγ t ht).1 h_ub hI_const i, h_ub i⟩
  obtain ⟨x, hx0_eq, hx_sol, hx_uniq⟩ :=
    ODE.existsUnique_globalForward_of_compactTrapping hU hvf hx₀ hK hKU htrap
  refine ⟨x, hx0_eq, (isUnnormGradientFlow_def A b L x).mpr fun t ht ↦ (hx_sol t ht).2.2,
    fun y hy0 hy_flow ↦ hx_uniq y hy0 fun t ht ↦ ?_⟩
  exact ⟨isPosVec_of_isUnnormGradientFlow hL hy_flow (hy0 ▸ hx₀) t ht,
    ((isUnnormGradientFlow_def A b L y).mp hy_flow t ht).hasDerivWithinAt⟩

end GlobalUnnormFlow

/-! ### Constant-Rate Weight-Normalized Optimality -/

section ConstantRateOptimality

private lemma norm_rpow_one_div_ge {N L : ℕ} (hL : 1 ≤ L)
    {z : EuclideanSpace ℝ (Fin N)} (hz : isNonnegVec z) :
    ‖z‖ ^ ((1 : ℝ) / (L : ℝ)) ≤ ‖hadamardPowReal z ((1 : ℝ) / (L : ℝ))‖ := by
  have hz' := isNonnegVec_iff.mp hz
  have hL_ne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  set p : EuclideanSpace ℝ (Fin N) := hadamardPowReal z ((1 : ℝ) / (L : ℝ))
  have hsum_pow : ∑ i : Fin N, z i ^ 2 ≤ (∑ i : Fin N, z i ^ ((2 : ℝ) / (L : ℝ))) ^ L := by
    let a : Fin N → ℝ := fun i ↦ z i ^ ((2 : ℝ) / (L : ℝ))
    have ha_nn : ∀ i : Fin N, 0 ≤ a i := fun i ↦ Real.rpow_nonneg (hz' i) _
    have haL : ∀ i : Fin N, a i ^ L = z i ^ 2 := fun i ↦ by
      simp only [a]
      rw [← Real.rpow_natCast _ L, ← Real.rpow_mul (hz' i), div_mul_cancel₀ _ hL_ne, Real.rpow_two]
    calc ∑ i : Fin N, z i ^ 2 = ∑ i : Fin N, a i ^ L := Finset.sum_congr rfl fun i _ ↦ (haL i).symm
      _ ≤ ∑ i : Fin N, a i * (∑ j : Fin N, a j) ^ (L - 1) := Finset.sum_le_sum fun i _ ↦ by
          have h1 := pow_le_pow_left₀ (ha_nn i)
            (Finset.single_le_sum (fun j _ ↦ ha_nn j) (Finset.mem_univ i)) (L - 1)
          simpa [← pow_succ', show (L - 1) + 1 = L by omega] using
            mul_le_mul_of_nonneg_left h1 (ha_nn i)
      _ = (∑ j : Fin N, a j) ^ L := by
          rw [← Finset.sum_mul, ← pow_succ', show (L - 1) + 1 = L by omega]
  have hp_sq : ‖p‖ ^ 2 = ∑ i : Fin N, z i ^ ((2 : ℝ) / (L : ℝ)) := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [p, hadamardPowReal_apply, Real.norm_eq_abs, sq_abs]
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (hz' i), Nat.cast_ofNat]; congr 1; ring
  have hnorm_sq : ‖z‖ ^ 2 ≤ (‖p‖ ^ L) ^ 2 := by
    have h1 : ‖z‖ ^ 2 = ∑ i : Fin N, z i ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs]
    rw [h1, ← pow_mul, mul_comm L 2, pow_mul, hp_sq]; exact hsum_pow
  have hnorm_le : ‖z‖ ≤ ‖p‖ ^ L := by nlinarith [norm_nonneg z, pow_nonneg (norm_nonneg p) L]
  have hrpow :=
    Real.rpow_le_rpow (norm_nonneg z) hnorm_le (by positivity : (0 : ℝ) ≤ (1 : ℝ) / (L : ℝ))
  rwa [← Real.rpow_natCast ‖p‖ L, ← Real.rpow_mul (norm_nonneg p),
    mul_one_div_cancel hL_ne, Real.rpow_one] at hrpow

private lemma rescalingFactor_antitoneOn {ηtilde r₀ : ℝ} (hη : 0 < ηtilde) (hr₀ : 0 < r₀) :
    AntitoneOn (rescalingFactor ηtilde r₀) (Ici (Real.sqrt ηtilde)) := by
  have hderiv : ∀ s : ℝ, HasDerivAt (rescalingFactor ηtilde r₀)
      ((1 / r₀) * (1 - s ^ 2 / ηtilde) * Real.exp ((r₀ ^ 2 - s ^ 2) / (2 * ηtilde))) s := by
    intro s
    have hfun : rescalingFactor ηtilde r₀ =
        (fun τ ↦ (τ / r₀) * Real.exp ((r₀ ^ 2 - τ ^ 2) / (2 * ηtilde))) :=
      funext fun τ ↦ rescalingFactor_def ηtilde r₀ τ
    rw [hfun]
    have hsq : HasDerivAt (fun τ : ℝ ↦ r₀ ^ 2 - τ ^ 2) (-2 * s) s := by
      convert ((hasDerivAt_id' s).fun_pow 2).const_sub (r₀ ^ 2) using 1; simp
    convert ((by simpa using (hasDerivAt_id' s).div_const r₀ :
        HasDerivAt (fun τ : ℝ ↦ τ / r₀) (1 / r₀) s).mul
      (hsq.div_const (2 * ηtilde)).exp) using 1
    field_simp [ne_of_gt hr₀, ne_of_gt hη]; ring
  refine antitoneOn_of_deriv_nonpos (convex_Ici _)
    (fun s _ ↦ (hderiv s).continuousAt.continuousWithinAt)
    (fun s _ ↦ (hderiv s).differentiableAt.differentiableWithinAt) fun s hs ↦ ?_
  rw [interior_Ici] at hs; rw [(hderiv s).deriv]
  have hs_sq : ηtilde ≤ s ^ 2 := by
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg ηtilde) (le_of_lt hs) 2
    rwa [Real.sq_sqrt (le_of_lt hη)] at hsq
  have hnonpos : 1 - s ^ 2 / ηtilde ≤ 0 := by rw [sub_nonpos, one_le_div hη]; exact hs_sq
  exact mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (by positivity) hnonpos) (le_of_lt (Real.exp_pos _))

/-- Lower bound $1 \le \rho(\mathbf{A}, \mathbf{b}, L, \tilde{\eta}, r_0)$ under the
initialization order $\sqrt{\tilde{\eta}} \le r_0 \le \|\mathbf{A}^\dagger \mathbf{b}\|_2^{1/L}$
with $\tilde{\eta} > 0$ and $r_0 > 0$. -/
theorem one_le_magnificationFactor {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ)
    (b : EuclideanSpace ℝ (Fin M)) (L : ℕ) (hL : 1 ≤ L) {ηtilde r₀ : ℝ}
    (hη : 0 < ηtilde) (hr₀ : 0 < r₀) (hr₀_lb : Real.sqrt ηtilde ≤ r₀)
    (hr₀_ub : r₀ ≤ ‖LinearMap.moorePenroseInverse A.toEuclideanLin b‖ ^ ((1 : ℝ) / (L : ℝ))) :
    1 ≤ magnificationFactor A b L ηtilde r₀ := by
  let rstar : ℝ := ‖LinearMap.moorePenroseInverse A.toEuclideanLin b‖ ^ ((1 : ℝ) / (L : ℝ))
  have hrstar_pos : 0 < rstar := lt_of_lt_of_le hr₀ hr₀_ub
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hexp_ne : (1 : ℝ) / (L : ℝ) ≠ 0 := by positivity
  have hAdag_ne : LinearMap.moorePenroseInverse A.toEuclideanLin b ≠ 0 := by
    intro h0
    have hrstar0 : rstar = 0 := by
      dsimp only [rstar]; rw [h0, norm_zero, Real.zero_rpow hexp_ne]
    linarith
  have hmul : magnificationFactor A b L ηtilde r₀ * rescalingFactor ηtilde r₀ rstar = 1 :=
    magnificationFactor_mul_rescalingFactor A b L (ne_of_gt hr₀) hAdag_ne
  have hres_pos : 0 < rescalingFactor ηtilde r₀ rstar := by
    rw [rescalingFactor_def]; exact mul_pos (div_pos hrstar_pos hr₀) (Real.exp_pos _)
  have hres_le1 : rescalingFactor ηtilde r₀ rstar ≤ 1 :=
    (rescalingFactor_antitoneOn hη hr₀ hr₀_lb (hr₀_lb.trans hr₀_ub) hr₀_ub).trans_eq
      (rescalingFactor_self (ne_of_gt hr₀))
  nlinarith

private lemma eq_of_proj_agree_at_limit {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ)
    {b : EuclideanSpace ℝ (Fin M)} {L : ℕ} (hL : 2 ≤ L)
    {ηtilde : ℝ} (hη : 0 < ηtilde)
    {y : ℝ → EuclideanSpace ℝ (Fin N)} (hy : IsUnnormGradientFlow A b L y) (hy0 : isPosVec (y 0))
    {r : ℝ → ℝ} {u : ℝ → EuclideanSpace ℝ (Fin N)}
    (hflow : IsWnGradientFlow A b L (fun _ ↦ ηtilde) (fun _ ↦ 1) r u)
    (hr0 : 0 < r 0) (hu0 : isPosVec (u 0)) (hu0_norm : ‖u 0‖ = 1)
    {rinf : ℝ} (hr_lim : Tendsto r atTop (nhds rinf)) (hrinf : rinf ≠ 0)
    (hy0_eq : y 0 = rescalingFactor ηtilde (r 0) rinf • polarParam (r 0) (u 0))
    {yprod_inf xprod_inf : EuclideanSpace ℝ (Fin N)}
    (hy_lim : Tendsto (fun t ↦ hadamardPowNat (y t) L) atTop (nhds yprod_inf))
    (hx_lim : Tendsto (fun t ↦ hadamardPowNat (polarParam (r t) (u t)) L) atTop (nhds xprod_inf))
    (hy_mem : yprod_inf ∈ nonnegSolSet A b) (hx_mem : xprod_inf ∈ nonnegSolSet A b)
    (hbdd : ∃ c B, 0 < c ∧ c ≤ B ∧
      ∀ t ≥ (0 : ℝ), ∀ i, c ≤ y t i ∧ y t i ≤ B ∧
        c ≤ polarParam (r t) (u t) i ∧ polarParam (r t) (u t) i ≤ B) :
    yprod_inf = xprod_inf := by
  obtain ⟨c, B, hc_pos, hcB, hbounds⟩ := hbdd
  have hinv_cmp :=
    invariant_compare_1 (by omega) hη hy (fun _ ↦ hy0) hflow hr0 hu0 hu0_norm hr_lim hrinf
  have hy_eq_b : A.toEuclideanLin yprod_inf = b := (mem_nonnegSolSet_iff.mp hy_mem).2
  have hx_eq_b : A.toEuclideanLin xprod_inf = b := (mem_nonnegSolSet_iff.mp hx_mem).2
  have hA_diff : Tendsto (fun t ↦ A.toEuclideanLin
      (hadamardPowNat (y t) L - hadamardPowNat (polarParam (r t) (u t)) L)) atTop (nhds 0) := by
    have hcont := (A.toEuclideanLin.continuous_of_finiteDimensional.tendsto
      (yprod_inf - xprod_inf)).comp (hy_lim.sub hx_lim)
    rwa [map_sub, hy_eq_b, hx_eq_b, sub_self] at hcont
  have hbdd_pow : ∃ c' B', 0 < c' ∧ c' ≤ B' ∧
      ∀ t ≥ (0 : ℝ), ∀ i, c' ≤ hadamardPowNat (y t) L i ∧ hadamardPowNat (y t) L i ≤ B' ∧
        c' ≤ hadamardPowNat (polarParam (r t) (u t)) L i ∧
        hadamardPowNat (polarParam (r t) (u t)) L i ≤ B' := by
    refine ⟨c ^ L, B ^ L, pow_pos hc_pos L, pow_le_pow_left₀ hc_pos.le hcB L, fun t ht i ↦ ?_⟩
    obtain ⟨h1c, h1B, h2c, h2B⟩ := hbounds t ht i
    simp only [hadamardPowNat_apply]
    exact ⟨pow_le_pow_left₀ hc_pos.le h1c L,
      pow_le_pow_left₀ (le_trans hc_pos.le h1c) h1B L,
      pow_le_pow_left₀ hc_pos.le h2c L,
      pow_le_pow_left₀ (le_trans hc_pos.le h2c) h2B L⟩
  have hproj :
      (L = 2 →
        Tendsto (fun t ↦
          ((LinearMap.id : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin N)) - projA A)
            (vecLog (hadamardPowNat (y t) L) -
              vecLog (hadamardPowNat (polarParam (r t) (u t)) L))) atTop (nhds 0)) ∧
      (L ≠ 2 →
        Tendsto (fun t ↦
          ((LinearMap.id : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin N)) - projA A)
            (hadamardPowReal (hadamardPowNat (y t) L) ((2 : ℝ) / (L : ℝ) - 1) -
              hadamardPowReal (hadamardPowNat (polarParam (r t) (u t)) L)
                ((2 : ℝ) / (L : ℝ) - 1))) atTop (nhds 0)) := by
    constructor
    · intro hL2; subst hL2
      have h2_lim := (hinv_cmp.1 rfl).2
      rw [← hy0_eq] at h2_lim
      have hdiff : Tendsto (fun t ↦
          ((LinearMap.id : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin N)) - projA A)
            (vecLog (y t) - vecLog (polarParam (r t) (u t)))) atTop (nhds 0) := by
        simpa [map_sub, sub_self] using (hinv_cmp.1 rfl).1.sub h2_lim
      have hev : ∀ᶠ t in atTop,
          ((LinearMap.id : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin N)) - projA A)
            (vecLog (hadamardPowNat (y t) 2) -
              vecLog (hadamardPowNat (polarParam (r t) (u t)) 2)) =
          (2 : ℝ) •
            ((LinearMap.id : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin N)) - projA A)
              (vecLog (y t) - vecLog (polarParam (r t) (u t))) := by
        filter_upwards [Ici_mem_atTop (0 : ℝ)] with t _
        have hvec : vecLog (hadamardPowNat (y t) 2) -
            vecLog (hadamardPowNat (polarParam (r t) (u t)) 2) =
            (2 : ℝ) • (vecLog (y t) - vecLog (polarParam (r t) (u t))) := by
          ext i
          simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, vecLog_apply,
            hadamardPowNat_apply]
          rw [Real.log_pow, Real.log_pow]; push_cast; ring
        rw [hvec, map_smul]
      exact Tendsto.congr' (hev.mono fun _ h ↦ h.symm)
        (by simpa [smul_zero] using (tendsto_const_nhds (x := (2 : ℝ))).smul hdiff)
    · intro hL2
      have hL_ne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have h2_lim := (hinv_cmp.2 hL2).2
      rw [← hy0_eq] at h2_lim
      have hdiff : Tendsto (fun t ↦
          ((LinearMap.id : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin N)) - projA A)
            (hadamardPowReal (y t) ((2 : ℝ) - (L : ℝ)) -
              hadamardPowReal (polarParam (r t) (u t)) ((2 : ℝ) - (L : ℝ)))) atTop (nhds 0) := by
        simpa [map_sub, sub_self] using (hinv_cmp.2 hL2).1.sub h2_lim
      have hrpow_pow : ∀ {z : ℝ}, 0 ≤ z →
          (z ^ L) ^ ((2 : ℝ) / (L : ℝ) - 1) = z ^ ((2 : ℝ) - (L : ℝ)) := fun {z} hz ↦ by
        rw [← Real.rpow_natCast z L, ← Real.rpow_mul hz]
        congr 1; field_simp [hL_ne]
      have hev : ∀ᶠ t in atTop,
          ((LinearMap.id : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin N)) - projA A)
            (hadamardPowReal (hadamardPowNat (y t) L) ((2 : ℝ) / (L : ℝ) - 1) -
              hadamardPowReal (hadamardPowNat (polarParam (r t) (u t)) L)
                ((2 : ℝ) / (L : ℝ) - 1)) =
          ((LinearMap.id : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin N)) - projA A)
            (hadamardPowReal (y t) ((2 : ℝ) - (L : ℝ)) -
              hadamardPowReal (polarParam (r t) (u t)) ((2 : ℝ) - (L : ℝ))) := by
        filter_upwards [Ici_mem_atTop (0 : ℝ)] with t ht
        have hvec : hadamardPowReal (hadamardPowNat (y t) L) ((2 : ℝ) / (L : ℝ) - 1) -
            hadamardPowReal (hadamardPowNat (polarParam (r t) (u t)) L)
              ((2 : ℝ) / (L : ℝ) - 1) =
            hadamardPowReal (y t) ((2 : ℝ) - (L : ℝ)) -
              hadamardPowReal (polarParam (r t) (u t)) ((2 : ℝ) - (L : ℝ)) := by
          ext i
          obtain ⟨h1c, _, h2c, _⟩ := hbounds t ht i
          simp only [PiLp.sub_apply, hadamardPowReal_apply, hadamardPowNat_apply]
          rw [hrpow_pow (le_trans hc_pos.le h1c), hrpow_pow (le_trans hc_pos.le h2c)]
        rw [hvec]
      exact Tendsto.congr' (hev.mono fun _ h ↦ h.symm) hdiff
  exact sub_eq_zero.mp (tendsto_nhds_unique (hy_lim.sub hx_lim)
    (unique_limit_of_proj_agree A (by omega) hbdd_pow hA_diff hproj))

/-- Constant-rate weight-normalized convergence rate and weighted $\ell_1$-optimality bound
(`\label{theorem:optimality_constant_rate}`, `main.tex:427-446`, with explicit limit membership
$\tilde{\mathbf{x}}_\infty \in S_+$, weighted $\ell_1$ bound conditioned on
$c_L (\rho^{-L} \beta_1) < Q$, and `l1ErrorBound` using exponent $1 - 2/L$). -/
theorem optimality_constant_rate {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ)
    (b : EuclideanSpace ℝ (Fin M)) {L : ℕ} (hL : 2 ≤ L)
    {ηtilde : ℝ} (hη : 0 < ηtilde)
    {r : ℝ → ℝ} {u : ℝ → EuclideanSpace ℝ (Fin N)}
    (hflow : IsWnGradientFlow A b L (fun _ ↦ ηtilde) (fun _ ↦ 1) r u)
    (hr0 : 0 < r 0) (hu0 : isPosVec (u 0)) (hu0_norm : ‖u 0‖ = 1)
    (hr0_lb : Real.sqrt ηtilde ≤ r 0)
    (hr0_ub : r 0 ≤ ‖LinearMap.moorePenroseInverse A.toEuclideanLin b‖ ^ ((1 : ℝ) / (L : ℝ)))
    (hv : ∃ v, isPosVec v ∧ A.toEuclideanLin v = 0)
    (hS : (nonnegSolSet A b).Nonempty)
    {xprod_inf : EuclideanSpace ℝ (Fin N)}
    (hlim : Tendsto (fun t ↦ hadamardPowNat (polarParam (r t) (u t)) L) atTop (nhds xprod_inf))
    (hxprod_mem : xprod_inf ∈ nonnegSolSet A b) :
    (∃ c > 0, ∀ t ≥ (0 : ℝ),
      factorizedLoss A b L (polarParam (r t) (u t)) ≤
        factorizedLoss A b L (polarParam (r 0) (u 0)) * Real.exp (-c * t)) ∧
    1 ≤ magnificationFactor A b L ηtilde (r 0) ∧
    ∀ [NeZero N],
      let q₀ := hadamardPowNat (polarParam (r 0) (u 0)) L
      let w := initWeight q₀ L
      let Q := minWeightedL1Norm A b w
      let β₁ := betaOne q₀ L
      let βmin := betaMin q₀ L
      let ρ := magnificationFactor A b L ηtilde (r 0)
      thresholdConst L * (ρ ^ (-(L : ℝ)) * β₁) < Q →
      weightedL1Norm w xprod_inf - Q ≤
        l1ErrorBound L Q (ρ ^ (-(L : ℝ)) * β₁) (ρ ^ (-(L : ℝ)) * βmin) * Q := by
  have hL_ne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hAdag_ne : LinearMap.moorePenroseInverse A.toEuclideanLin b ≠ 0 := by
    intro h0; have : (0 : ℝ) = 0 := rfl
    rw [h0, norm_zero, Real.zero_rpow (by positivity)] at hr0_ub; linarith
  have hb_ne : b ≠ 0 := fun hb0 ↦ by simp [hb0] at hAdag_ne
  have ⟨z_sol, hz_sol⟩ := hS
  have hb_range : b ∈ LinearMap.range A.toEuclideanLin :=
    ⟨z_sol, (mem_nonnegSolSet_iff.mp hz_sol).2⟩
  have hA_ne : A ≠ 0 := fun hA0 ↦
    hb_ne ((mem_nonnegSolSet_iff.mp hz_sol).2.symm.trans (by simp [hA0]))
  have hσ_pos : 0 < A.minPosSingularValue := Matrix.minPosSingularValue_pos_iff.mpr hA_ne
  have hN_pos : 0 < N := by
    by_contra hN0; have hN : N = 0 := by omega
    subst hN
    exact hb_ne
      (by simpa [Subsingleton.elim z_sol 0] using (mem_nonnegSolSet_iff.mp hz_sol).2.symm)
  have : NeZero N := ⟨Nat.ne_of_gt hN_pos⟩
  have hunorm : ∀ t ≥ (0 : ℝ), ‖u t‖ = 1 := fun t ht ↦ (constant_norm hflow ht).trans hu0_norm
  have hru_pos : ∀ t ≥ (0 : ℝ), 0 < r t ∧ isPosVec (u t) := fun t ht ↦
    non_negative hL continuousOn_const continuousOn_const hflow hr0 hu0 ht
  have hx_pos : ∀ t ≥ (0 : ℝ), isPosVec (polarParam (r t) (u t)) := fun t ht ↦
    isPosVec_iff.mpr fun i ↦ by
      simp only [polarParam_apply, hunorm t ht, div_one]
      exact mul_pos (hru_pos t ht).1 (isPosVec_iff.mp (hru_pos t ht).2 i)
  let rinf : ℝ := ‖hadamardPowReal xprod_inf ((1 : ℝ) / (L : ℝ))‖
  have hr_lim : Tendsto r atTop (nhds rinf) := by
    have hc_pow : Continuous (fun y : EuclideanSpace ℝ (Fin N) ↦
        ‖hadamardPowReal y ((1 : ℝ) / (L : ℝ))‖) := by
      let e : (Fin N → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin N) :=
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin N ↦ ℝ)).symm
      have heq : (fun y : EuclideanSpace ℝ (Fin N) ↦ hadamardPowReal y ((1 : ℝ) / (L : ℝ))) =
          (fun y ↦ e (fun i : Fin N ↦ y i ^ ((1 : ℝ) / (L : ℝ)))) :=
        funext fun y ↦ hadamardPowReal_def y _
      refine Continuous.norm ?_; rw [heq]
      exact e.continuous.comp (continuous_pi fun i ↦
        (Continuous.rpow_const
          (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ).continuous
          fun _ ↦ Or.inr (by positivity)))
    have hev : r =ᶠ[atTop] fun t ↦
        ‖hadamardPowReal (hadamardPowNat (polarParam (r t) (u t)) L) ((1 : ℝ) / (L : ℝ))‖ := by
      filter_upwards [Ici_mem_atTop (0 : ℝ)] with t ht
      have hvec : hadamardPowReal (hadamardPowNat (polarParam (r t) (u t)) L) ((1 : ℝ) / (L : ℝ)) =
          polarParam (r t) (u t) := by
        ext i
        have hpos : 0 ≤ polarParam (r t) (u t) i := le_of_lt (isPosVec_iff.mp (hx_pos t ht) i)
        simp only [hadamardPowReal_apply, hadamardPowNat_apply]
        rw [← Real.rpow_natCast _ L, ← Real.rpow_mul hpos, mul_one_div_cancel hL_ne, Real.rpow_one]
      have hu_ne : u t ≠ 0 := fun h0 ↦ by have h1 := hunorm t ht; simp [h0] at h1
      rw [hvec, norm_polarParam_of_ne_zero (r t) hu_ne, abs_of_pos (hru_pos t ht).1]
    exact ((hc_pow.tendsto xprod_inf).comp hlim).congr' hev.symm
  let rstar : ℝ := ‖LinearMap.moorePenroseInverse A.toEuclideanLin b‖ ^ ((1 : ℝ) / (L : ℝ))
  have hrstar_le_rinf : rstar ≤ rinf :=
    (Real.rpow_le_rpow (norm_nonneg _)
      (norm_moorePenrose_le_of_mulVec_eq A (mem_nonnegSolSet_iff.mp hxprod_mem).2)
      (by positivity : (0 : ℝ) ≤ (1 : ℝ) / (L : ℝ))).trans
      (norm_rpow_one_div_ge (by omega : 1 ≤ L) (mem_nonnegSolSet_iff.mp hxprod_mem).1)
  have hrinf_pos : 0 < rinf := lt_of_lt_of_le hr0 (hr0_ub.trans hrstar_le_rinf)
  have hr_ub : ∃ B_r > 0, ∀ t ≥ (0 : ℝ), r t ≤ B_r := by
    obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp (hr_lim.eventually (Iic_mem_nhds (lt_add_one rinf)))
    have hr_cont : ContinuousOn r (Icc 0 (max 0 T₀)) := fun s hs ↦
      ((isWnGradientFlow_def A b L (fun _ ↦ ηtilde) (fun _ ↦ 1) r u).mp
        hflow s hs.1).1.continuousAt.continuousWithinAt
    obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hr_cont
    refine ⟨max (max M₀ 1) (rinf + 1), by positivity, fun t ht ↦ ?_⟩
    rcases le_or_gt t (max 0 T₀) with htT | htT
    · exact ((le_abs_self (r t)).trans (hM₀ t ⟨ht, htT⟩)).trans
        ((le_max_left M₀ 1).trans (le_max_left _ _))
    · exact (hT₀ t ((le_max_right 0 T₀).trans (le_of_lt htT))).trans (le_max_right _ _)
  obtain ⟨B₁, hB₁_pos, hB₁⟩ := hr_ub
  have hx_ub : ∀ t ≥ (0 : ℝ), ∀ i : Fin N, polarParam (r t) (u t) i ≤ B₁ := fun t ht i ↦ by
    have hu_le : u t i ≤ 1 := (le_abs_self _).trans
      (by have h1 := PiLp.norm_apply_le (u t) i; rwa [hunorm t ht, Real.norm_eq_abs] at h1)
    simp only [polarParam_apply, hunorm t ht, div_one]
    calc r t * u t i ≤ r t * 1 := mul_le_mul_of_nonneg_left hu_le (le_of_lt (hru_pos t ht).1)
      _ ≤ B₁ := by simpa using hB₁ t ht
  let γ : ℝ := rescalingFactor ηtilde (r 0) rinf
  have hγ_pos : 0 < γ := by
    dsimp only [γ]; rw [rescalingFactor_def]; exact mul_pos (div_pos hrinf_pos hr0) (Real.exp_pos _)
  let y₀ : EuclideanSpace ℝ (Fin N) := γ • polarParam (r 0) (u 0)
  have hy₀_pos : isPosVec y₀ := isPosVec_iff.mpr fun i ↦ by
    simpa [y₀] using mul_pos hγ_pos (isPosVec_iff.mp (hx_pos 0 le_rfl) i)
  obtain ⟨y, hy0_eq, hy_flow, _⟩ :=
    existsUnique_isUnnormGradientFlow_of_kernelPos A b hL hS hv hy₀_pos
  obtain ⟨yprod_inf, hyprod_mem, hy_lim, ⟨B₂, hB₂_pos, hB₂⟩, hBreg_min⟩ :=
    unnorm_flow_convergence A b hL hS hy_flow (hy0_eq ▸ hy₀_pos)
  obtain ⟨cx, hcx_pos, hcx⟩ := bounded_above_implies_bounded_below hL hη hy_flow (hy0_eq ▸ hy₀_pos)
    hflow hr0 hu0 hu0_norm hr_lim (ne_of_gt hrinf_pos) hv
    ⟨max B₁ B₂, lt_max_of_lt_left hB₁_pos, fun t ht ↦
      ⟨fun i ↦ (hB₂ t ht i).trans (le_max_right _ _),
       fun i ↦ (hx_ub t ht i).trans (le_max_left _ _)⟩⟩
  have hpart1 : ∃ c > 0, ∀ t ≥ (0 : ℝ),
      factorizedLoss A b L (polarParam (r t) (u t)) ≤
        factorizedLoss A b L (polarParam (r 0) (u 0)) * Real.exp (-c * t) := by
    let c : ℝ := min ηtilde (1 * cx ^ 2 * (N : ℝ)) *
      (2 * (L : ℝ) * cx ^ (2 * L - 2) * A.minPosSingularValue ^ 2)
    have hc_pos : 0 < c :=
      mul_pos (lt_min hη (by have : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos; positivity))
        (by have : (0 : ℝ) < L := Nat.cast_pos.mpr (by omega); positivity)
    refine ⟨c, hc_pos, fun t ht ↦ ?_⟩
    simpa [c] using convergence_rate_of_minPosSingularValue (by omega : 1 ≤ L) hflow hu0_norm
      hb_range le_rfl hη zero_lt_one hcx_pos (fun _ _ ↦ ⟨le_rfl, le_rfl⟩)
      (fun s hs i ↦ (hcx s hs.1 i).2.trans (le_abs_self _)) ⟨ht, le_rfl⟩
  have hy_eq_x : yprod_inf = xprod_inf :=
    eq_of_proj_agree_at_limit A hL hη hy_flow (hy0_eq ▸ hy₀_pos) hflow hr0 hu0 hu0_norm
      hr_lim (ne_of_gt hrinf_pos) hy0_eq hy_lim hlim hyprod_mem hxprod_mem
      ⟨cx, max B₁ B₂, hcx_pos, le_trans (hcx 0 le_rfl ⟨0, hN_pos⟩).1
          ((hB₂ 0 le_rfl ⟨0, hN_pos⟩).trans (le_max_right _ _)),
        fun t ht i ↦ ⟨(hcx t ht i).1, (hB₂ t ht i).trans (le_max_right _ _),
          (hcx t ht i).2, (hx_ub t ht i).trans (le_max_left _ _)⟩⟩
  let ρ : ℝ := magnificationFactor A b L ηtilde (r 0)
  have hρ_ge1 : 1 ≤ ρ := one_le_magnificationFactor A b L (by omega) hη hr0 hr0_lb hr0_ub
  have hγ_le_inv : γ ≤ ρ⁻¹ :=
    (rescalingFactor_antitoneOn hη hr0 (hr0_lb.trans hr0_ub)
      (hr0_lb.trans (hr0_ub.trans hrstar_le_rinf)) hrstar_le_rinf).trans_eq
      (eq_inv_of_mul_eq_one_right
        (magnificationFactor_mul_rescalingFactor A b L (ne_of_gt hr0) hAdag_ne))
  have hγL_pos : 0 < γ ^ L := pow_pos hγ_pos L
  have hγL_le : γ ^ L ≤ ρ ^ (-(L : ℝ)) := by
    have hpow := pow_le_pow_left₀ (le_of_lt hγ_pos) hγ_le_inv L
    rwa [inv_pow, ← Real.rpow_natCast ρ L,
      ← Real.rpow_neg (le_of_lt (lt_of_lt_of_le zero_lt_one hρ_ge1))] at hpow
  refine ⟨hpart1, hρ_ge1, fun {_inst} hthresh ↦ ?_⟩
  let q₀ : EuclideanSpace ℝ (Fin N) := hadamardPowNat (polarParam (r 0) (u 0)) L
  let w : EuclideanSpace ℝ (Fin N) := initWeight q₀ L
  let Q : ℝ := minWeightedL1Norm A b w
  let β₁ : ℝ := betaOne q₀ L
  let βmin : ℝ := betaMin q₀ L
  have hq₀_pos : isPosVec q₀ := isPosVec_hadamardPowNat (hx_pos 0 le_rfl) L
  have hq₀' := isPosVec_iff.mp hq₀_pos
  have hw_pos : isPosVec w := isPosVec_iff.mpr fun i ↦ by
    simp only [w, initWeight_def, hadamardPowReal_apply]; exact Real.rpow_pos_of_pos (hq₀' i) _
  have hy0_pow : hadamardPowNat (y 0) L = γ ^ L • q₀ := by
    ext i; simp only [hy0_eq, y₀, q₀, hadamardPowNat_apply, PiLp.smul_apply, smul_eq_mul, mul_pow]
  have hw_smul : initWeight (γ ^ L • q₀) L = γ ^ ((2 : ℝ) - (L : ℝ)) • w :=
    initWeight_smul_pow hL hγ_pos hq₀_pos
  have hQ_smul : minWeightedL1Norm A b (initWeight (γ ^ L • q₀) L) =
      γ ^ ((2 : ℝ) - (L : ℝ)) * Q := by
    rw [hw_smul]; exact minWeightedL1Norm_smul A b (Real.rpow_pos_of_pos hγ_pos _) hw_pos hS
  have hβ₁_smul : betaOne (γ ^ L • q₀) L = γ ^ 2 * β₁ := betaOne_smul_pow hL hγ_pos hq₀_pos
  have hβmin_smul : betaMin (γ ^ L • q₀) L = γ ^ 2 * βmin := betaMin_smul_pow hL hγ_pos hq₀_pos
  have hcL_pos : 0 < thresholdConst L := by
    by_cases hL2 : L = 2
    · simp [thresholdConst_def, hL2]
    · have : (3 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : 3 ≤ L)
      simp only [thresholdConst_def, hL2, ↓reduceIte]; positivity
  have hβ₁_nn : 0 ≤ β₁ := by
    dsimp only [β₁]; rw [betaOne_def]; exact weightedL1Norm_nonneg (initWeight q₀ L) q₀
  have hβmin_pos : 0 < βmin := by
    dsimp only [βmin]; rw [betaMin_def]
    exact (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦
      mul_pos (isPosVec_iff.mp hw_pos i) (hq₀' i)
  have hβmin_le_β₁ : βmin ≤ β₁ := by
    let idx : Fin N := ⟨0, hN_pos⟩
    dsimp only [βmin]; rw [betaMin_def]
    refine (Finset.inf'_le (fun j : Fin N ↦ initWeight q₀ L j * q₀ j)
      (Finset.mem_univ idx)).trans ?_
    simp only [β₁, betaOne_def]
    rw [weightedL1Norm_eq_sum_of_nonneg hw_pos.isNonnegVec hq₀_pos.isNonnegVec]
    exact Finset.single_le_sum (fun j _ ↦ mul_nonneg (le_of_lt (isPosVec_iff.mp hw_pos j))
      (le_of_lt (hq₀' j))) (Finset.mem_univ idx)
  have hthresh_γ : thresholdConst L * (γ ^ L * β₁) < Q :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hγL_le hβ₁_nn)
      (le_of_lt hcL_pos)).trans_lt hthresh
  have hk_pos : 0 < γ ^ ((2 : ℝ) - (L : ℝ)) := Real.rpow_pos_of_pos hγ_pos _
  have hthresh_smul :
      thresholdConst L * betaOne (γ ^ L • q₀) L <
        minWeightedL1Norm A b (initWeight (γ ^ L • q₀) L) := by
    rw [hβ₁_smul, hQ_smul]
    have hpow_mul : γ ^ ((2 : ℝ) - (L : ℝ)) * γ ^ L = γ ^ 2 := by
      rw [← Real.rpow_natCast γ L, ← Real.rpow_add hγ_pos,
        show (2 : ℝ) - (L : ℝ) + (L : ℝ) = (2 : ℝ) by ring, Real.rpow_two]
    calc thresholdConst L * (γ ^ 2 * β₁)
        = γ ^ ((2 : ℝ) - (L : ℝ)) * (thresholdConst L * (γ ^ L * β₁)) := by
          rw [← hpow_mul]; ring
      _ < γ ^ ((2 : ℝ) - (L : ℝ)) * Q := mul_lt_mul_of_pos_left hthresh_γ hk_pos
  have hq'_pos : isPosVec (γ ^ L • q₀) := isPosVec_iff.mpr fun i ↦ by
    simpa using mul_pos hγL_pos (hq₀' i)
  have hBreg_min' : ∀ z ∈ nonnegSolSet A b,
      specificBregmanDiv L xprod_inf (γ ^ L • q₀) ≤ specificBregmanDiv L z (γ ^ L • q₀) := by
    intro z hz; rw [← hy0_pow, ← hy_eq_x]; exact hBreg_min z hz
  have hbreg := bregman_l1_bound_of_min A b hL hq'_pos hxprod_mem hBreg_min' hthresh_smul
  dsimp only at hbreg
  rw [hQ_smul, hw_smul, hβ₁_smul, hβmin_smul] at hbreg
  have hQ_nn : 0 ≤ Q := by
    obtain ⟨zstar, _, hzstar_eq, _⟩ := exists_isMinOn_weightedL1Norm hS hw_pos
    simpa [Q, w, ← hzstar_eq] using weightedL1Norm_nonneg w zstar
  rw [weightedL1Norm_smul_left (le_of_lt hk_pos),
    l1ErrorBound_smul_pow hL hγ_pos hQ_nn hβ₁_nn (le_of_lt hβmin_pos)] at hbreg
  have hdiv_step : weightedL1Norm w xprod_inf - Q ≤
      l1ErrorBound L Q (γ ^ L * β₁) (γ ^ L * βmin) * Q :=
    (mul_le_mul_iff_of_pos_left hk_pos).mp (by linarith)
  exact hdiv_step.trans
    (mul_le_mul_of_nonneg_right
      (l1ErrorBound_scale_mono hL hβmin_pos hβmin_le_β₁ hγL_pos hγL_le hthresh) hQ_nn)

end ConstantRateOptimality

end Papers.arxiv_2305_05448
