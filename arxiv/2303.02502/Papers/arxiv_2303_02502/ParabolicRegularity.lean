module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Félix del Teso, María Medina, Pablo Ochoa,
   "Higher-order asymptotic expansions and finite difference schemes for the fractional
   p-Laplacian", arXiv:2303.02502v1, https://arxiv.org/abs/2303.02502, DOI:
   https://doi.org/10.1007/s00208-023-02748-x. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2303_02502.ParabolicStability

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Calculus.Gradient

/-!
# Uniform Spatial Regularity, Continuous Dependence, and Temporal Regularity

Uniform `L^\infty` and `a`-Hölder spatial bounds (Lemma 5.3), continuous dependence in `L^\infty`
(Lemma 5.4), and both temporal regularity bounds (Eq. (5.9) and Eq. (5.8) of Lemma 5.5) for the
spatially continuous explicit scheme Eq. (5.7), together with `[Nontrivial]` positive and negative
witnesses.

## Main declarations
* `spaceSchemeSol_dataConst_bounds`,
  `spaceSchemeSol_bounded_and_holder`,
  `spaceSchemeSol_isBoundedHolderData`, `spaceSchemeSol_sub_le`,
  `not_spaceSchemeSol_sub_le_without_joint_cfl`.
* `spaceSchemeSol_time_scale_le`, `spaceSchemeSol_time_holder`.

## Source correspondence
* `2023-03-04-OrdersMVP.tex` (`arXiv:2303.02502v1`):
  Lemma 5.3 (lines 1440–1449), Lemma 5.4 (lines 1521–1526), and Lemma 5.5 (lines 1529–1539,
  Eq. (5.9) and Eq. (5.8)).

## Formalization notes
* **Large-`t_k` exterior term in Lemma 5.5 (Eq. (5.8))**:
  The paper's mollification estimate `1 \le \delta^{(a-1)(p-2)+a-2}` holds only when `\delta \le 1`
  (`L_{u_0}^{p-2} t_k \le 1`). For `L_{u_0}^{p-2} t_k \ge 1`, `spaceSchemeSol_time_holder` instead
  combines Lemma 5.4 (`spaceSchemeSol_sub_le` against `(0, f)`) with Eq. (5.9)
  (`timeStepDerivConst ... 0 = 0`), preserving exact `K > 0` uniformity independent of `T`.
* **Joint CFL in Lemma 5.4**: Assuming `IsCFLAdmissible` for `(u₀, f)` alone does not yield the
  `L^\infty` contraction (`not_spaceSchemeSol_sub_le_without_joint_cfl`), because `cflBound` for
  `(0, 0)` permits a fixed step `τ > 0` that destabilizes arbitrarily large Lipschitz data `v₀`.
  See `Papers.arxiv_2303_02502.ParabolicStability` for the near-`1` CFL discrepancy and
  non-circular `\tilde{K}_2`.
-/

public section
open Filter Function MeasureTheory Metric Set
open scoped Convolution ENNReal Gradient NNReal RealInnerProductSpace Topology
noncomputable section
namespace Papers.arxiv_2303_02502

open TauCeti TauCeti.PDE

/-! ### Section 4: Spatial Regularity and Stability -/

section SpatialRegularityAndStability

/-- Time-slice `dataConst` bounds extracted from `spaceSchemeSol_bounded_and_holder`. -/
theorem spaceSchemeSol_dataConst_bounds {d : ℕ} {p a T h τ : ℝ} (hT : 0 ≤ T)
    {N : ℕ} (hTN : timeGridPoint τ N ≤ T) {ω : (Fin d → ℤ) → ℝ}
    {u₀ f : EuclideanSpace ℝ (Fin d) → ℝ} (htau : 0 ≤ τ) {j : Fin (N + 1)}
    (hb : (∀ y, |spaceSchemeSol ω p h τ N u₀ f j y| ≤ supNorm u₀ + timeGridPoint τ j * supNorm f) ∧
      (∀ y z, |spaceSchemeSol ω p h τ N u₀ f j y - spaceSchemeSol ω p h τ N u₀ f j z| ≤
        holderModulus a u₀ ‖y - z‖ + timeGridPoint τ j * holderModulus a f ‖y - z‖)) :
    (∀ y, |spaceSchemeSol ω p h τ N u₀ f j y| ≤ dataConst a u₀ + T * dataConst a f) ∧
      (∀ y z, |spaceSchemeSol ω p h τ N u₀ f j y - spaceSchemeSol ω p h τ N u₀ f j z| ≤
        (dataConst a u₀ + T * dataConst a f) * ‖y - z‖ ^ a) := by
  have htj_le : timeGridPoint τ j ≤ T := hTN.trans' (by
    rw [timeGridPoint_def, timeGridPoint_def]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.le_of_lt_succ j.isLt)) htau)
  refine ⟨fun y ↦ (hb.1 y).trans (add_le_add (by rw [dataConst_def]; exact le_max_right _ _)
      (mul_le_mul htj_le (by rw [dataConst_def]; exact le_max_right _ _)
        (supNorm_nonneg f) hT)),
    fun y z ↦ (hb.2 y z).trans ?_⟩
  rw [holderModulus_def, holderModulus_def]
  calc dataConst a u₀ * ‖y - z‖ ^ a + timeGridPoint τ j * (dataConst a f * ‖y - z‖ ^ a)
      = (dataConst a u₀ + timeGridPoint τ j * dataConst a f) * ‖y - z‖ ^ a := by ring
    _ ≤ (dataConst a u₀ + T * dataConst a f) * ‖y - z‖ ^ a :=
        mul_le_mul_of_nonneg_right (add_le_add le_rfl (mul_le_mul_of_nonneg_right htj_le
          (dataConst_nonneg a f))) (Real.rpow_nonneg (norm_nonneg _) _)

/-- **Uniform spatial `L^\infty` and `a`-Hölder regularity:**
Under `IsCFLAdmissible s p d a T u₀ f h r τ` and `timeGridPoint τ N ≤ T`, for all `j : Fin (N + 1)`
and `x, z : EuclideanSpace ℝ (Fin d)`:
1. `|U j x| ≤ supNorm u₀ + timeGridPoint τ j * supNorm f`, and
2. `|U j x - U j z| ≤ holderModulus a u₀ ‖x - z‖ + timeGridPoint τ j * holderModulus a f ‖x - z‖`.
-/
theorem spaceSchemeSol_bounded_and_holder {d : ℕ} (hd : 1 ≤ d) {s p h r τ a T : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) (hp : 2 < p) (ha : a ∈ Set.Ioc (0 : ℝ) 1) (hT : 0 ≤ T)
    {N : ℕ} (hTN : timeGridPoint τ N ≤ T) {ω : (Fin d → ℤ) → ℝ}
    (hω : IsSchemeWeightFamily s p h r ω) {u₀ f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu₀ : IsBoundedHolderData a u₀) (hf : IsBoundedHolderData a f)
    (hcfl : IsCFLAdmissible s p d a T u₀ f h r τ) (j : Fin (N + 1)) :
    (∀ x, |spaceSchemeSol ω p h τ N u₀ f j x| ≤
        supNorm u₀ + timeGridPoint τ j * supNorm f) ∧
      (∀ x z, |spaceSchemeSol ω p h τ N u₀ f j x - spaceSchemeSol ω p h τ N u₀ f j z| ≤
        holderModulus a u₀ ‖x - z‖ + timeGridPoint τ j * holderModulus a f ‖x - z‖) := by
  have hcfl0 : IsCFLAdmissible s p d a T 0 0 h r τ :=
    hcfl.mono_data hp hT (by rw [dataConst_zero_eq]; exact dataConst_nonneg a u₀)
      (by rw [dataConst_zero_eq]; exact dataConst_nonneg a f)
  let U := spaceSchemeSol ω p h τ N u₀ f
  change (∀ x, |U j x| ≤ supNorm u₀ + timeGridPoint τ j * supNorm f) ∧
    (∀ x z, |U j x - U j z| ≤
      holderModulus a u₀ ‖x - z‖ + timeGridPoint τ j * holderModulus a f ‖x - z‖)
  induction j using Fin.induction with
  | zero =>
    refine ⟨fun x ↦ ?_, fun x z ↦ ?_⟩
    · rw [show U 0 x = u₀ x from spaceSchemeSol_zero ω p h τ N u₀ f x,
        Fin.val_zero, timeGridPoint_zero, zero_mul, add_zero]
      exact abs_le_supNorm (isBoundedHolderData_iff.mp hu₀).1 x
    · rw [show U 0 x = u₀ x from spaceSchemeSol_zero ω p h τ N u₀ f x,
        show U 0 z = u₀ z from spaceSchemeSol_zero ω p h τ N u₀ f z,
        Fin.val_zero, timeGridPoint_zero, zero_mul, add_zero]
      exact hu₀.abs_sub_le_holderModulus ha.1.le x z
  | succ j ih =>
    have hL := spaceSchemeSol_dataConst_bounds hT hTN hcfl.tau_pos.le ih
    constructor
    · intro x
      have hsucc : U j.succ x = U j.castSucc x + τ * (discreteNonlocalOp ω p h (U j.castSucc) x +
          f x) := spaceSchemeSol_succ ω p h τ N u₀ f j x
      rw [hsucc]
      have hcontr := discreteNonlocalOp_sub_contraction hd hs₀ hs₁ hp ha hT hω hcfl hcfl0
        (φ₁ := U j.castSucc) (φ₂ := 0) hL.1 hL.2 (fun _ ↦ by simp [dataConst_zero_eq])
        (fun y w ↦ by simp [dataConst_zero_eq]) (fun y ↦ by simpa using ih.1 y) x
      simp only [Pi.zero_apply, sub_zero] at hcontr
      rw [show (0 : EuclideanSpace ℝ (Fin d) → ℝ) = fun _ ↦ 0 from rfl, discreteNonlocalOp_const,
        sub_zero] at hcontr
      rw [show U j.castSucc x + τ * (discreteNonlocalOp ω p h (U j.castSucc) x + f x) =
        (U j.castSucc x + τ * discreteNonlocalOp ω p h (U j.castSucc) x) + τ * f x by ring]
      have hf_bd : |τ * f x| ≤ τ * supNorm f := by
        rw [abs_mul, abs_of_pos hcfl.tau_pos]
        exact mul_le_mul_of_nonneg_left
          (abs_le_supNorm (isBoundedHolderData_iff.mp hf).1 x) hcfl.tau_pos.le
      calc |(U j.castSucc x + τ * discreteNonlocalOp ω p h (U j.castSucc) x) + τ * f x|
          ≤ |U j.castSucc x + τ * discreteNonlocalOp ω p h (U j.castSucc) x| +
              |τ * f x| := abs_add_le _ _
        _ ≤ (supNorm u₀ + timeGridPoint τ j * supNorm f) + τ * supNorm f :=
            add_le_add hcontr hf_bd
        _ = supNorm u₀ + timeGridPoint τ j.succ * supNorm f := by
            rw [Fin.val_succ, timeGridPoint_succ]; ring
    · intro x z
      have hsucc_x : U j.succ x = U j.castSucc x +
          τ * (discreteNonlocalOp ω p h (U j.castSucc) x + f x) :=
        spaceSchemeSol_succ ω p h τ N u₀ f j x
      have hsucc_z : U j.succ z = U j.castSucc z +
          τ * (discreteNonlocalOp ω p h (U j.castSucc) z + f z) :=
        spaceSchemeSol_succ ω p h τ N u₀ f j z
      rw [hsucc_x, hsucc_z]
      let v : EuclideanSpace ℝ (Fin d) := z - x
      let φ₂ : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ U j.castSucc (y + v)
      have hop2 : discreteNonlocalOp ω p h φ₂ x = discreteNonlocalOp ω p h (U j.castSucc) z := by
        rw [discreteNonlocalOp_def, discreteNonlocalOp_def]
        refine tsum_congr fun β ↦ ?_
        have hx : x + gridPoint h β.1 + v = z + gridPoint h β.1 := by dsimp [v]; abel
        have hx0 : x + v = z := by dsimp [v]; abel
        dsimp [φ₂]; rw [hx, hx0]
      have hcontr := discreteNonlocalOp_sub_contraction hd hs₀ hs₁ hp ha hT hω hcfl hcfl
        hL.1 hL.2 (fun y ↦ hL.1 (y + v))
        (fun y w ↦ by simpa [φ₂, add_sub_add_right_eq_sub] using hL.2 (y + v) (w + v))
        (fun y ↦ by
          have hn : ‖y - (y + v)‖ = ‖x - z‖ := by rw [show y - (y + v) = x - z by dsimp [v]; abel]
          simpa [φ₂, hn] using ih.2 y (y + v)) x
      have hφ₂x : U j.castSucc (x + v) = U j.castSucc z := by dsimp [v]; simp
      have hop2' : discreteNonlocalOp ω p h (fun y ↦ U j.castSucc (y + v)) x =
          discreteNonlocalOp ω p h (U j.castSucc) z := hop2
      dsimp only [U] at hφ₂x hop2'
      rw [hφ₂x, hop2', show ‖v‖ = ‖x - z‖ by dsimp [v]; rw [norm_sub_rev]] at hcontr
      rw [show (U j.castSucc x + τ * (discreteNonlocalOp ω p h (U j.castSucc) x + f x)) -
          (U j.castSucc z + τ * (discreteNonlocalOp ω p h (U j.castSucc) z + f z)) =
          ((U j.castSucc x - U j.castSucc z) +
            τ * (discreteNonlocalOp ω p h (U j.castSucc) x -
              discreteNonlocalOp ω p h (U j.castSucc) z)) + τ * (f x - f z) by ring]
      have hf_diff : |τ * (f x - f z)| ≤ τ * holderModulus a f ‖x - z‖ := by
        rw [abs_mul, abs_of_pos hcfl.tau_pos]
        exact mul_le_mul_of_nonneg_left (hf.abs_sub_le_holderModulus ha.1.le x z) hcfl.tau_pos.le
      calc |((U j.castSucc x - U j.castSucc z) +
              τ * (discreteNonlocalOp ω p h (U j.castSucc) x -
                discreteNonlocalOp ω p h (U j.castSucc) z)) + τ * (f x - f z)|
          ≤ |(U j.castSucc x - U j.castSucc z) +
              τ * (discreteNonlocalOp ω p h (U j.castSucc) x -
                discreteNonlocalOp ω p h (U j.castSucc) z)| + |τ * (f x - f z)| := abs_add_le _ _
        _ ≤ (holderModulus a u₀ ‖x - z‖ +
              timeGridPoint τ j * holderModulus a f ‖x - z‖) +
              τ * holderModulus a f ‖x - z‖ := add_le_add hcontr hf_diff
        _ = holderModulus a u₀ ‖x - z‖ + timeGridPoint τ j.succ * holderModulus a f ‖x - z‖ := by
            rw [Fin.val_succ, timeGridPoint_succ]; ring

/-- Each time slice `spaceSchemeSol ω p h τ N u₀ f j` belongs to `IsBoundedHolderData a` with
`dataConst a (U j) ≤ dataConst a u₀ + timeGridPoint τ j * dataConst a f`. -/
theorem spaceSchemeSol_isBoundedHolderData {d : ℕ} (hd : 1 ≤ d) {s p h r τ a T : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) (hp : 2 < p) (ha : a ∈ Set.Ioc (0 : ℝ) 1) (hT : 0 ≤ T)
    {N : ℕ} (hTN : timeGridPoint τ N ≤ T) {ω : (Fin d → ℤ) → ℝ}
    (hω : IsSchemeWeightFamily s p h r ω) {u₀ f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu₀ : IsBoundedHolderData a u₀) (hf : IsBoundedHolderData a f)
    (hcfl : IsCFLAdmissible s p d a T u₀ f h r τ) (j : Fin (N + 1)) :
    IsBoundedHolderData a (spaceSchemeSol ω p h τ N u₀ f j) ∧
      dataConst a (spaceSchemeSol ω p h τ N u₀ f j) ≤
        dataConst a u₀ + timeGridPoint τ j * dataConst a f := by
  have hbh := spaceSchemeSol_bounded_and_holder hd hs₀ hs₁ hp ha hT hTN hω hu₀ hf hcfl j
  set L : ℝ := dataConst a u₀ + timeGridPoint τ j * dataConst a f
  have htj_nn : 0 ≤ timeGridPoint τ j := by
    rw [timeGridPoint_def]; exact mul_nonneg hcfl.tau_pos.le (Nat.cast_nonneg _)
  have hL0 : 0 ≤ L := add_nonneg (dataConst_nonneg a u₀) (mul_nonneg htj_nn (dataConst_nonneg a f))
  have hsup_le : ∀ x, |spaceSchemeSol ω p h τ N u₀ f j x| ≤ L := fun x ↦
    (hbh.1 x).trans (add_le_add (by rw [dataConst_def]; exact le_max_right _ _)
      (mul_le_mul_of_nonneg_left (by rw [dataConst_def]; exact le_max_right _ _) htj_nn))
  have hbdd : BddAbove ((fun x ↦ |spaceSchemeSol ω p h τ N u₀ f j x|) '' Set.univ) :=
    ⟨L, by rintro _ ⟨x, _, rfl⟩; exact hsup_le x⟩
  have hhw : HolderWith L.toNNReal a.toNNReal (spaceSchemeSol ω p h τ N u₀ f j) := fun x z ↦ by
    rw [edist_dist, edist_dist, Real.dist_eq, dist_eq_norm, ← ENNReal.ofReal_coe_nnreal,
      Real.coe_toNNReal L hL0, Real.coe_toNNReal a ha.1.le]
    calc ENNReal.ofReal |spaceSchemeSol ω p h τ N u₀ f j x -
            spaceSchemeSol ω p h τ N u₀ f j z|
        ≤ ENNReal.ofReal (L * ‖x - z‖ ^ a) := ENNReal.ofReal_le_ofReal (by
          refine (hbh.2 x z).trans_eq ?_; rw [holderModulus_def, holderModulus_def]; ring)
      _ = ENNReal.ofReal L * ENNReal.ofReal (‖x - z‖ ^ a) := ENNReal.ofReal_mul hL0
      _ = ENNReal.ofReal L * ENNReal.ofReal ‖x - z‖ ^ a := by
          rw [ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) ha.1.le]
  refine ⟨isBoundedHolderData_iff.mpr ⟨hbdd, L.toNNReal, hhw⟩, ?_⟩
  have hsup_norm : supNorm (spaceSchemeSol ω p h τ N u₀ f j) ≤ L := by
    rw [supNorm_def]; exact ciSup_le hsup_le
  have hsem : holderSeminorm a (spaceSchemeSol ω p h τ N u₀ f j) ≤ L := by
    rw [holderSeminorm_def]
    exact (ENNReal.toReal_mono ENNReal.coe_ne_top hhw.eHolderNorm_le).trans_eq
      (Real.coe_toNNReal L hL0)
  rw [dataConst_def]; exact max_le hsem hsup_norm

/-- **Continuous dependence:** assuming BOTH `(u₀, f)` and `(v₀, g)` satisfy
`IsBoundedHolderData a` and `IsCFLAdmissible s p d a T ... h r τ`, for all `j : Fin (N + 1)`
and `x`: `|U j x - V j x| ≤ supNorm (u₀ - v₀) + timeGridPoint τ j * supNorm (f - g)`. -/
theorem spaceSchemeSol_sub_le {d : ℕ} (hd : 1 ≤ d) {s p h r τ a T : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) (hp : 2 < p) (ha : a ∈ Set.Ioc (0 : ℝ) 1) (hT : 0 ≤ T)
    {N : ℕ} (hTN : timeGridPoint τ N ≤ T) {ω : (Fin d → ℤ) → ℝ}
    (hω : IsSchemeWeightFamily s p h r ω)
    {u₀ v₀ f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu₀ : IsBoundedHolderData a u₀) (hf : IsBoundedHolderData a f)
    (hv₀ : IsBoundedHolderData a v₀) (hg : IsBoundedHolderData a g)
    (hcfl_u : IsCFLAdmissible s p d a T u₀ f h r τ)
    (hcfl_v : IsCFLAdmissible s p d a T v₀ g h r τ) (j : Fin (N + 1))
    (x : EuclideanSpace ℝ (Fin d)) :
    |spaceSchemeSol ω p h τ N u₀ f j x - spaceSchemeSol ω p h τ N v₀ g j x| ≤
      supNorm (u₀ - v₀) + timeGridPoint τ j * supNorm (f - g) := by
  have hub := spaceSchemeSol_bounded_and_holder hd hs₀ hs₁ hp ha hT hTN hω hu₀ hf hcfl_u
  have hvb := spaceSchemeSol_bounded_and_holder hd hs₀ hs₁ hp ha hT hTN hω hv₀ hg hcfl_v
  induction j using Fin.induction generalizing x with
  | zero =>
    rw [spaceSchemeSol_zero, spaceSchemeSol_zero, Fin.val_zero, timeGridPoint_zero, zero_mul,
      add_zero]
    exact abs_le_supNorm (isBoundedHolderData_iff.mp (hu₀.sub hv₀)).1 x
  | succ j ih =>
    have hU_bd := spaceSchemeSol_dataConst_bounds hT hTN hcfl_u.tau_pos.le (hub j.castSucc)
    have hV_bd := spaceSchemeSol_dataConst_bounds hT hTN hcfl_u.tau_pos.le (hvb j.castSucc)
    have hcontr := discreteNonlocalOp_sub_contraction hd hs₀ hs₁ hp ha hT hω hcfl_u hcfl_v
      hU_bd.1 hU_bd.2 hV_bd.1 hV_bd.2 ih x
    rw [Fin.val_castSucc] at hcontr
    rw [spaceSchemeSol_succ, spaceSchemeSol_succ]
    rw [show (spaceSchemeSol ω p h τ N u₀ f j.castSucc x +
          τ * (discreteNonlocalOp ω p h (spaceSchemeSol ω p h τ N u₀ f j.castSucc) x + f x)) -
        (spaceSchemeSol ω p h τ N v₀ g j.castSucc x +
          τ * (discreteNonlocalOp ω p h (spaceSchemeSol ω p h τ N v₀ g j.castSucc) x + g x)) =
        ((spaceSchemeSol ω p h τ N u₀ f j.castSucc x -
            spaceSchemeSol ω p h τ N v₀ g j.castSucc x) +
          τ * (discreteNonlocalOp ω p h (spaceSchemeSol ω p h τ N u₀ f j.castSucc) x -
            discreteNonlocalOp ω p h (spaceSchemeSol ω p h τ N v₀ g j.castSucc) x)) +
          τ * (f x - g x) by ring]
    have hfg : |τ * (f x - g x)| ≤ τ * supNorm (f - g) := by
      rw [abs_mul, abs_of_pos hcfl_u.tau_pos]
      exact mul_le_mul_of_nonneg_left (abs_le_supNorm (isBoundedHolderData_iff.mp (hf.sub hg)).1 x)
        hcfl_u.tau_pos.le
    calc |((spaceSchemeSol ω p h τ N u₀ f j.castSucc x -
              spaceSchemeSol ω p h τ N v₀ g j.castSucc x) +
            τ * (discreteNonlocalOp ω p h (spaceSchemeSol ω p h τ N u₀ f j.castSucc) x -
              discreteNonlocalOp ω p h (spaceSchemeSol ω p h τ N v₀ g j.castSucc) x)) +
            τ * (f x - g x)|
        ≤ |(spaceSchemeSol ω p h τ N u₀ f j.castSucc x -
              spaceSchemeSol ω p h τ N v₀ g j.castSucc x) +
            τ * (discreteNonlocalOp ω p h (spaceSchemeSol ω p h τ N u₀ f j.castSucc) x -
              discreteNonlocalOp ω p h (spaceSchemeSol ω p h τ N v₀ g j.castSucc) x)| +
            |τ * (f x - g x)| := abs_add_le _ _
      _ ≤ (supNorm (u₀ - v₀) + timeGridPoint τ j * supNorm (f - g)) +
            τ * supNorm (f - g) := add_le_add hcontr hfg
      _ = supNorm (u₀ - v₀) + timeGridPoint τ j.succ * supNorm (f - g) := by
          rw [Fin.val_succ, timeGridPoint_succ]; ring

end SpatialRegularityAndStability

/-! ### Section 5: Temporal Regularity -/

section TemporalRegularity

private theorem spaceSchemeSol_time_step_le {d : ℕ} (hd : 1 ≤ d) {s p h r τ a T : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) (hp : 2 < p) (ha : a ∈ Set.Ioc (0 : ℝ) 1) (hT : 0 ≤ T)
    {N : ℕ} (hTN : timeGridPoint τ N ≤ T) {ω : (Fin d → ℤ) → ℝ}
    (hω : IsSchemeWeightFamily s p h r ω) {u₀ f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu₀ : IsBoundedHolderData a u₀) (hf : IsBoundedHolderData a f)
    (hcfl : IsCFLAdmissible s p d a T u₀ f h r τ) {M₀ : ℝ}
    (hM₀ : ∀ x, |discreteNonlocalOp ω p h u₀ x| ≤ M₀)
    {m : ℕ} (hm : m < N) (x : EuclideanSpace ℝ (Fin d)) :
    |spaceSchemeSol ω p h τ N u₀ f ⟨m + 1, Nat.succ_lt_succ hm⟩ x -
        spaceSchemeSol ω p h τ N u₀ f ⟨m, Nat.lt_succ_of_lt hm⟩ x| ≤
      τ * (M₀ + supNorm f) := by
  have hub := spaceSchemeSol_bounded_and_holder hd hs₀ hs₁ hp ha hT hTN hω hu₀ hf hcfl
  induction m generalizing x with
  | zero =>
    have hsucc := spaceSchemeSol_succ ω p h τ N u₀ f ⟨0, hm⟩ x
    change spaceSchemeSol ω p h τ N u₀ f ⟨1, Nat.succ_lt_succ hm⟩ x =
        spaceSchemeSol ω p h τ N u₀ f ⟨0, Nat.lt_succ_of_lt hm⟩ x +
          τ * (discreteNonlocalOp ω p h
            (spaceSchemeSol ω p h τ N u₀ f ⟨0, Nat.lt_succ_of_lt hm⟩) x + f x) at hsucc
    have hu_eq : spaceSchemeSol ω p h τ N u₀ f ⟨0, Nat.lt_succ_of_lt hm⟩ = u₀ := by
      ext y; exact spaceSchemeSol_zero ω p h τ N u₀ f y
    rw [hsucc, hu_eq, add_sub_cancel_left, abs_mul, abs_of_pos hcfl.tau_pos]
    exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans
      (add_le_add (hM₀ x) (abs_le_supNorm (isBoundedHolderData_iff.mp hf).1 x))) hcfl.tau_pos.le
  | succ m ih =>
    have hm_lt : m < N := Nat.lt_of_succ_lt hm
    have hbd₁ := spaceSchemeSol_dataConst_bounds hT hTN hcfl.tau_pos.le
      (hub ⟨m + 1, Nat.lt_succ_of_lt hm⟩)
    have hbd₂ := spaceSchemeSol_dataConst_bounds hT hTN hcfl.tau_pos.le
      (hub ⟨m, Nat.lt_succ_of_lt hm_lt⟩)
    have hcontr := discreteNonlocalOp_sub_contraction hd hs₀ hs₁ hp ha hT hω hcfl hcfl
      hbd₁.1 hbd₁.2 hbd₂.1 hbd₂.2 (fun y ↦ ih hm_lt y) x
    have hs₁ := spaceSchemeSol_succ ω p h τ N u₀ f ⟨m + 1, hm⟩ x
    have hs₂ := spaceSchemeSol_succ ω p h τ N u₀ f ⟨m, hm_lt⟩ x
    change spaceSchemeSol ω p h τ N u₀ f ⟨m + 2, Nat.succ_lt_succ hm⟩ x =
        spaceSchemeSol ω p h τ N u₀ f ⟨m + 1, Nat.lt_succ_of_lt hm⟩ x +
          τ * (discreteNonlocalOp ω p h
            (spaceSchemeSol ω p h τ N u₀ f ⟨m + 1, Nat.lt_succ_of_lt hm⟩) x + f x) at hs₁
    change spaceSchemeSol ω p h τ N u₀ f ⟨m + 1, Nat.lt_succ_of_lt hm⟩ x =
        spaceSchemeSol ω p h τ N u₀ f ⟨m, Nat.lt_succ_of_lt hm_lt⟩ x +
          τ * (discreteNonlocalOp ω p h
            (spaceSchemeSol ω p h τ N u₀ f ⟨m, Nat.lt_succ_of_lt hm_lt⟩) x + f x) at hs₂
    have hdiff : spaceSchemeSol ω p h τ N u₀ f ⟨m + 2, Nat.succ_lt_succ hm⟩ x -
          spaceSchemeSol ω p h τ N u₀ f ⟨m + 1, Nat.lt_succ_of_lt hm⟩ x =
        (spaceSchemeSol ω p h τ N u₀ f ⟨m + 1, Nat.lt_succ_of_lt hm⟩ x -
          spaceSchemeSol ω p h τ N u₀ f ⟨m, Nat.lt_succ_of_lt hm_lt⟩ x) +
          τ * (discreteNonlocalOp ω p h
            (spaceSchemeSol ω p h τ N u₀ f ⟨m + 1, Nat.lt_succ_of_lt hm⟩) x -
            discreteNonlocalOp ω p h
              (spaceSchemeSol ω p h τ N u₀ f ⟨m, Nat.lt_succ_of_lt hm_lt⟩) x) := by
      rw [hs₁]; nth_rw 2 [hs₂]; ring
    rw [hdiff]; exact hcontr

private theorem spaceSchemeSol_time_diff_le_of_op_bound {d : ℕ} (hd : 1 ≤ d) {s p h r τ a T : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) (hp : 2 < p) (ha : a ∈ Set.Ioc (0 : ℝ) 1) (hT : 0 ≤ T)
    {N : ℕ} (hTN : timeGridPoint τ N ≤ T) {ω : (Fin d → ℤ) → ℝ}
    (hω : IsSchemeWeightFamily s p h r ω) {u₀ f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu₀ : IsBoundedHolderData a u₀) (hf : IsBoundedHolderData a f)
    (hcfl : IsCFLAdmissible s p d a T u₀ f h r τ) {M₀ : ℝ}
    (hM₀ : ∀ x, |discreteNonlocalOp ω p h u₀ x| ≤ M₀)
    {m : ℕ} (hm : m < N + 1) (k : ℕ) (hmk : m + k < N + 1)
    (x : EuclideanSpace ℝ (Fin d)) :
    |spaceSchemeSol ω p h τ N u₀ f ⟨m + k, hmk⟩ x -
        spaceSchemeSol ω p h τ N u₀ f ⟨m, hm⟩ x| ≤
      timeGridPoint τ k * (M₀ + supNorm f) := by
  induction k with
  | zero =>
    rw [timeGridPoint_zero, zero_mul,
      show (⟨m + 0, hmk⟩ : Fin (N + 1)) = ⟨m, hm⟩ from Fin.ext rfl, sub_self, abs_zero]
  | succ k ih =>
    have hmk_lt : m + k < N := Nat.lt_of_succ_lt_succ hmk
    have hmk' : m + k < N + 1 := Nat.lt_succ_of_lt hmk_lt
    have hstep := spaceSchemeSol_time_step_le hd hs₀ hs₁ hp ha hT hTN hω hu₀ hf hcfl hM₀ hmk_lt x
    have htri := abs_add_le
      (spaceSchemeSol ω p h τ N u₀ f ⟨m + (k + 1), hmk⟩ x -
        spaceSchemeSol ω p h τ N u₀ f ⟨m + k, hmk'⟩ x)
      (spaceSchemeSol ω p h τ N u₀ f ⟨m + k, hmk'⟩ x -
        spaceSchemeSol ω p h τ N u₀ f ⟨m, hm⟩ x)
    rw [sub_add_sub_cancel] at htri
    refine htri.trans ((add_le_add hstep (ih hmk')).trans_eq ?_)
    rw [timeGridPoint_succ]; ring

private theorem abs_discreteNonlocalOp_le_timeStepDerivConst {d : ℕ} (hd : 1 ≤ d)
    {s p h r a : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) (hp : 2 < p) (ha : a ∈ Set.Ioc (0 : ℝ) 1)
    (hh : h ∈ Set.Ioo (0 : ℝ) 1) (hr : r ∈ Set.Ioc (0 : ℝ) (Real.exp (-1)))
    (hhr : h ≤ (Real.sqrt d / 2) * r) {ω : (Fin d → ℤ) → ℝ}
    (hω : IsSchemeWeightFamily s p h r ω) {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : IsBoundedHolderData a φ) (x : EuclideanSpace ℝ (Fin d)) :
    |discreteNonlocalOp ω p h φ x| ≤
      timeStepDerivConst s p d a φ * weightMomentScale s p (a * (p - 1)) r := by
  have hp0 : 0 < p := by linarith
  have hω_nn : ∀ β : {β : Fin d → ℤ // β ≠ 0}, 0 ≤ ω β.1 :=
    fun β ↦ hω.nonneg hs₁ hp0 hh.1.le hr.1 β.2
  have hω_sum := hω.summable hd hs₀ hs₁ hp0 hh.1 hr.1
  have hsumm := summable_discreteNonlocalOp (h := h) (by linarith : 1 < p) hω_nn hω_sum
    (fun y ↦ abs_le_supNorm (isBoundedHolderData_iff.mp hφ).1 y) x
  have hspec := weightSumConst_spec hd hs₀ hs₁ hp ha hh hr hhr hω
  set L := dataConst a φ
  have hL0 : 0 ≤ L := dataConst_nonneg a φ
  have hsplit := tsum_split_unit_ball_le hd hs₀ hs₁ hp ha hh hr hhr hω
    (g := fun y ↦ |φ (x + y) - φ x| ^ (p - 1)) (fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
    (C_in := L ^ (p - 1)) (C_out := (2 * L) ^ (p - 1)) (Real.rpow_nonneg hL0 _)
    (Real.rpow_nonneg (by positivity) _) (mul_nonneg ha.1.le (by linarith)) hspec.2.2.2.1
    (fun y _ ↦ by
      have hh_y : |φ (x + y) - φ x| ≤ L * ‖y‖ ^ a := by
        simpa [holderModulus_def, add_sub_cancel_left] using
          hφ.abs_sub_le_holderModulus ha.1.le (x + y) x
      have hrp := Real.rpow_le_rpow (abs_nonneg _) hh_y (by linarith : 0 ≤ p - 1)
      rwa [Real.mul_rpow hL0 (Real.rpow_nonneg (norm_nonneg _) _),
        ← Real.rpow_mul (norm_nonneg _)] at hrp)
    (fun y _ ↦ Real.rpow_le_rpow (abs_nonneg _)
      ((abs_sub _ _).trans (by
        have hsup_le : supNorm φ ≤ L := by
          change supNorm φ ≤ dataConst a φ; rw [dataConst_def]; exact le_max_right _ _
        linarith [abs_le_supNorm (isBoundedHolderData_iff.mp hφ).1 (x + y),
          abs_le_supNorm (isBoundedHolderData_iff.mp hφ).1 x])) (by linarith))
  have hnorm_le : |discreteNonlocalOp ω p h φ x| ≤
      ∑' β : {β : Fin d → ℤ // β ≠ 0}, |φ (x + gridPoint h β.1) - φ x| ^ (p - 1) * ω β.1 := by
    rw [discreteNonlocalOp_def]
    refine (norm_tsum_le_tsum_norm hsumm.norm).trans ?_
    refine hsumm.norm.tsum_le_tsum (fun β ↦ ?_) hsplit.1
    rw [Real.norm_eq_abs, abs_mul, ← Real.norm_eq_abs (pLaplaceVec p _),
      norm_pLaplaceVec (by linarith : 1 < p), Real.norm_eq_abs, abs_of_nonneg (hω_nn β)]
  have hS1 := one_le_weightMomentScale hr s p (a * (p - 1))
  have hS_nn : 0 ≤ weightMomentScale s p (a * (p - 1)) r :=
    weightMomentScale_nonneg hr.1.le s p _
  have hws := (weightSumConst_pos s p d a).le
  have h_out : (2 * L) ^ (p - 1) * weightSumConst s p d a ≤
      (2 : ℝ) ^ (p - 1) * L ^ (p - 1) * weightSumConst s p d a *
        weightMomentScale s p (a * (p - 1)) r := by
    rw [Real.mul_rpow (by norm_num) hL0]
    exact le_mul_of_one_le_right (mul_nonneg (mul_nonneg (by positivity)
      (Real.rpow_nonneg hL0 _)) hws) hS1
  have h12 : (1 + (2 : ℝ) ^ (p - 1)) * L ^ (p - 1) * weightSumConst s p d a *
      weightMomentScale s p (a * (p - 1)) r ≤
      timeStepDerivConst s p d a φ * weightMomentScale s p (a * (p - 1)) r := by
    rw [timeStepDerivConst_def]
    have hbk1 : (1 : ℝ) ≤ bumpKernelConst d :=
      (by norm_num : (1 : ℝ) ≤ 2).trans (two_le_bumpKernelConst d)
    have hmul : (1 + (2 : ℝ) ^ (p - 1)) * weightSumConst s p d a * L ^ (p - 1) ≤
        (1 + (2 : ℝ) ^ (p - 1)) * bumpKernelConst d * weightSumConst s p d a * L ^ (p - 1) := by
      have h1 : (1 + (2 : ℝ) ^ (p - 1)) * 1 ≤ (1 + (2 : ℝ) ^ (p - 1)) * bumpKernelConst d :=
        mul_le_mul_of_nonneg_left hbk1 (by positivity)
      simpa [mul_one, mul_assoc] using mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right h1 hws) (Real.rpow_nonneg hL0 _)
    refine mul_le_mul_of_nonneg_right ?_ hS_nn
    simpa [mul_assoc, mul_comm, mul_left_comm] using hmul
  calc |discreteNonlocalOp ω p h φ x|
      ≤ ∑' β : {β : Fin d → ℤ // β ≠ 0},
          |φ (x + gridPoint h β.1) - φ x| ^ (p - 1) * ω β.1 := hnorm_le
    _ ≤ L ^ (p - 1) * (weightSumConst s p d a * weightMomentScale s p (a * (p - 1)) r) +
          (2 * L) ^ (p - 1) * weightSumConst s p d a := hsplit.2
    _ ≤ L ^ (p - 1) * (weightSumConst s p d a * weightMomentScale s p (a * (p - 1)) r) +
          (2 : ℝ) ^ (p - 1) * L ^ (p - 1) * weightSumConst s p d a *
            weightMomentScale s p (a * (p - 1)) r := add_le_add_right h_out _
    _ = (1 + (2 : ℝ) ^ (p - 1)) * L ^ (p - 1) * weightSumConst s p d a *
          weightMomentScale s p (a * (p - 1)) r := by ring
    _ ≤ timeStepDerivConst s p d a φ * weightMomentScale s p (a * (p - 1)) r := h12

/-- **Temporal Lipschitz-in-`S_{a(p-1)}(r)` bound (Eq. (5.9) of Lemma 5.5,
`2023-03-04-OrdersMVP.tex:1529-1539`):** for all `m + k ≤ N` and `x`,
`|U^{m+k}(x) - U^m(x)| ≤ timeStepDerivConst s p d a u₀ * timeGridPoint τ k * S_{a(p-1)}(r) +`
`supNorm f * timeGridPoint τ k`. -/
theorem spaceSchemeSol_time_scale_le {d : ℕ} (hd : 1 ≤ d) {s p h r τ a T : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) (hp : 2 < p) (ha : a ∈ Set.Ioc (0 : ℝ) 1) (hT : 0 ≤ T)
    {N : ℕ} (hTN : timeGridPoint τ N ≤ T) {ω : (Fin d → ℤ) → ℝ}
    (hω : IsSchemeWeightFamily s p h r ω) {u₀ f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu₀ : IsBoundedHolderData a u₀) (hf : IsBoundedHolderData a f)
    (hcfl : IsCFLAdmissible s p d a T u₀ f h r τ)
    {m : ℕ} (hm : m < N + 1) (k : ℕ) (hmk : m + k < N + 1)
    (x : EuclideanSpace ℝ (Fin d)) :
    |spaceSchemeSol ω p h τ N u₀ f ⟨m + k, hmk⟩ x -
        spaceSchemeSol ω p h τ N u₀ f ⟨m, hm⟩ x| ≤
      timeStepDerivConst s p d a u₀ * timeGridPoint τ k *
          weightMomentScale s p (a * (p - 1)) r +
        supNorm f * timeGridPoint τ k := by
  have hop := fun y ↦ abs_discreteNonlocalOp_le_timeStepDerivConst hd hs₀ hs₁ hp ha
    hcfl.h_mem hcfl.r_mem hcfl.h_le hω hu₀ y
  have hdiff := spaceSchemeSol_time_diff_le_of_op_bound hd hs₀ hs₁ hp ha hT hTN hω hu₀ hf hcfl
    hop hm k hmk x
  refine hdiff.trans_eq (by ring)

private lemma supNorm_zero_eq {X : Type*} : supNorm (0 : X → ℝ) = 0 := by
  rw [supNorm_def]; simp

private lemma supNorm_neg {X : Type*} (g : X → ℝ) : supNorm (-g) = supNorm g := by
  rw [supNorm_def, supNorm_def]; simp

private theorem spaceSchemeSol_time_diff_le_supNorm_u0 {d : ℕ} (hd : 1 ≤ d) {s p h r τ a T : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) (hp : 2 < p) (ha : a ∈ Set.Ioc (0 : ℝ) 1) (hT : 0 ≤ T)
    {N : ℕ} (hTN : timeGridPoint τ N ≤ T) {ω : (Fin d → ℤ) → ℝ}
    (hω : IsSchemeWeightFamily s p h r ω) {u₀ f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu₀ : IsBoundedHolderData a u₀) (hf : IsBoundedHolderData a f)
    (hcfl : IsCFLAdmissible s p d a T u₀ f h r τ)
    {m : ℕ} (hm : m < N + 1) (k : ℕ) (hmk : m + k < N + 1)
    (x : EuclideanSpace ℝ (Fin d)) :
    |spaceSchemeSol ω p h τ N u₀ f ⟨m + k, hmk⟩ x -
        spaceSchemeSol ω p h τ N u₀ f ⟨m, hm⟩ x| ≤
      2 * dataConst a u₀ + supNorm f * timeGridPoint τ k := by
  have hcfl0 : IsCFLAdmissible s p d a T 0 f h r τ :=
    hcfl.mono_data hp hT (by rw [dataConst_zero_eq]; exact dataConst_nonneg a u₀) le_rfl
  have h0data : IsBoundedHolderData a (0 : EuclideanSpace ℝ (Fin d) → ℝ) :=
    isBoundedHolderData_const a 0
  have hsub1 := spaceSchemeSol_sub_le hd hs₀ hs₁ hp ha hT hTN hω hu₀ hf h0data hf hcfl hcfl0
    ⟨m + k, hmk⟩ x
  have hsub2 := spaceSchemeSol_sub_le hd hs₀ hs₁ hp ha hT hTN hω h0data hf hu₀ hf hcfl0 hcfl
    ⟨m, hm⟩ x
  simp only [sub_zero, zero_sub, sub_self, supNorm_neg, supNorm_zero_eq, mul_zero,
    add_zero] at hsub1 hsub2
  have hV := spaceSchemeSol_time_scale_le hd hs₀ hs₁ hp ha hT hTN hω h0data hf hcfl0 hm k hmk x
  rw [timeStepDerivConst_zero s (by linarith), zero_mul, zero_mul, zero_add] at hV
  have htri := abs_add_le
    (spaceSchemeSol ω p h τ N u₀ f ⟨m + k, hmk⟩ x -
      spaceSchemeSol ω p h τ N 0 f ⟨m + k, hmk⟩ x)
    ((spaceSchemeSol ω p h τ N 0 f ⟨m + k, hmk⟩ x -
      spaceSchemeSol ω p h τ N 0 f ⟨m, hm⟩ x) +
      (spaceSchemeSol ω p h τ N 0 f ⟨m, hm⟩ x -
      spaceSchemeSol ω p h τ N u₀ f ⟨m, hm⟩ x))
  have htri2 := abs_add_le
    (spaceSchemeSol ω p h τ N 0 f ⟨m + k, hmk⟩ x - spaceSchemeSol ω p h τ N 0 f ⟨m, hm⟩ x)
    (spaceSchemeSol ω p h τ N 0 f ⟨m, hm⟩ x - spaceSchemeSol ω p h τ N u₀ f ⟨m, hm⟩ x)
  have hsup_le : supNorm u₀ ≤ dataConst a u₀ := by rw [dataConst_def]; exact le_max_right _ _
  calc |spaceSchemeSol ω p h τ N u₀ f ⟨m + k, hmk⟩ x -
          spaceSchemeSol ω p h τ N u₀ f ⟨m, hm⟩ x|
      ≤ |spaceSchemeSol ω p h τ N u₀ f ⟨m + k, hmk⟩ x -
            spaceSchemeSol ω p h τ N 0 f ⟨m + k, hmk⟩ x| +
          (|spaceSchemeSol ω p h τ N 0 f ⟨m + k, hmk⟩ x -
              spaceSchemeSol ω p h τ N 0 f ⟨m, hm⟩ x| +
            |spaceSchemeSol ω p h τ N 0 f ⟨m, hm⟩ x -
              spaceSchemeSol ω p h τ N u₀ f ⟨m, hm⟩ x|) := by
          refine (htri.trans (add_le_add le_rfl htri2)).trans_eq' ?_
          congr 1; ring
    _ ≤ supNorm u₀ + (supNorm f * timeGridPoint τ k + supNorm u₀) :=
        add_le_add hsub1 (add_le_add hV hsub2)
    _ ≤ 2 * dataConst a u₀ + supNorm f * timeGridPoint τ k := by linarith

private def mollifyKernel (d : ℕ) (δ : ℝ) (w : EuclideanSpace ℝ (Fin d)) : ℝ :=
  δ ^ (-(d : ℝ)) * (unitBump d).normed volume (δ⁻¹ • w)

private def mollify {d : ℕ} (δ : ℝ) (u : EuclideanSpace ℝ (Fin d) → ℝ) :
    EuclideanSpace ℝ (Fin d) → ℝ :=
  u ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] mollifyKernel d δ

private lemma mollifyKernel_nonneg {d : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) (w : EuclideanSpace ℝ (Fin d)) :
    0 ≤ mollifyKernel d δ w :=
  mul_nonneg (Real.rpow_nonneg hδ _) ((unitBump d).nonneg_normed (μ := volume) _)

private lemma mollifyKernel_eq_zero_of_le_norm {d : ℕ} {δ : ℝ} (hδ : 0 < δ)
    {w : EuclideanSpace ℝ (Fin d)} (hw : δ ≤ ‖w‖) : mollifyKernel d δ w = 0 := by
  have h1 : 1 ≤ ‖δ⁻¹ • w‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hδ).le]
    exact (one_le_inv_mul₀ hδ).mpr hw
  have hnot : δ⁻¹ • w ∉ Function.support ((unitBump d).normed volume) := by
    rw [ContDiffBump.support_normed_eq, mem_ball_zero_iff, not_lt, unitBump_def]; exact h1
  rw [mollifyKernel, Function.notMem_support.mp hnot, mul_zero]

private lemma hasCompactSupport_mollifyKernel {d : ℕ} {δ : ℝ} (hδ : 0 < δ) :
    HasCompactSupport (mollifyKernel d δ) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : _) δ) ?_
  intro w hw
  rw [mem_closedBall_zero_iff]
  by_contra! hlt
  exact hw (mollifyKernel_eq_zero_of_le_norm hδ hlt.le)

private lemma contDiff_mollifyKernel {d : ℕ} (δ : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (mollifyKernel d δ) :=
  contDiff_const.mul
    (((unitBump d).contDiff_normed (μ := volume) (n := (⊤ : ℕ∞))).comp
      (contDiff_id.const_smul δ⁻¹))

private lemma integral_mollifyKernel {d : ℕ} {δ : ℝ} (hδ : 0 < δ) :
    ∫ w : EuclideanSpace ℝ (Fin d), mollifyKernel d δ w = 1 := by
  change ∫ w : EuclideanSpace ℝ (Fin d),
    δ ^ (-(d : ℝ)) * (unitBump d).normed volume (δ⁻¹ • w) = 1
  rw [integral_const_mul]
  have hcomp := Measure.integral_comp_smul_of_nonneg (volume : Measure (EuclideanSpace ℝ (Fin d)))
    ((unitBump d).normed volume) δ⁻¹ (hR := (inv_pos.mpr hδ).le)
  rw [hcomp, finrank_euclideanSpace_fin, (unitBump d).integral_normed, smul_eq_mul, mul_one,
    inv_pow, inv_inv, Real.rpow_neg hδ.le, Real.rpow_natCast]
  exact inv_mul_cancel₀ (pow_ne_zero d hδ.ne')

private lemma isBoundedHolderData_continuous {d : ℕ} {a : ℝ} (ha : 0 < a)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : IsBoundedHolderData a u) : Continuous u := by
  obtain ⟨C, hC⟩ := (isBoundedHolderData_iff.mp hu).2
  exact hC.continuous (by simpa [Real.toNNReal_pos] using ha)

private lemma convolution_mollify_eq_integral {d : ℕ} (δ : ℝ)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (x : EuclideanSpace ℝ (Fin d)) :
    mollify δ u x = ∫ w, u (x - w) * mollifyKernel d δ w := by
  rw [mollify, convolution_def]
  have heq := MeasureTheory.integral_sub_left_eq_self
    (fun t ↦ u (x - t) * mollifyKernel d δ t) volume x
  simpa only [ContinuousLinearMap.lsmul_apply, smul_eq_mul, sub_sub_cancel] using heq

private lemma mollify_isBoundedHolderData_and_sub {d : ℕ} {a : ℝ} (ha : a ∈ Set.Ioc (0 : ℝ) 1)
    {δ : ℝ} (hδ : 0 < δ) {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : IsBoundedHolderData a u) :
    IsBoundedHolderData a (mollify δ u) ∧ dataConst a (mollify δ u) ≤ dataConst a u ∧
      ∀ x, |mollify δ u x - u x| ≤ dataConst a u * δ ^ a := by
  have hu_cont := isBoundedHolderData_continuous ha.1 hu
  have hmk_int : Integrable (mollifyKernel d δ) volume :=
    (contDiff_mollifyKernel δ).continuous.integrable_of_hasCompactSupport
      (hasCompactSupport_mollifyKernel hδ)
  have hu_int (x : EuclideanSpace ℝ (Fin d)) :
      Integrable (fun w ↦ u (x - w) * mollifyKernel d δ w) volume := by
    refine Integrable.bdd_mul hmk_int
      (hu_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
      (ae_of_all _ fun w ↦ by
        rw [Real.norm_eq_abs]; exact abs_le_supNorm (isBoundedHolderData_iff.mp hu).1 _)
  have hsup_bd : ∀ x, |mollify δ u x| ≤ supNorm u := fun x ↦ by
    rw [convolution_mollify_eq_integral δ x, ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    refine (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
      (hmk_int.mul_const (supNorm u)) (ae_of_all _ fun w ↦ ?_)).trans ?_
    · dsimp only
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mollifyKernel_nonneg hδ.le w), mul_comm]
      exact mul_le_mul_of_nonneg_left (abs_le_supNorm (isBoundedHolderData_iff.mp hu).1 _)
        (mollifyKernel_nonneg hδ.le w)
    · rw [integral_mul_const, integral_mollifyKernel hδ, one_mul]
  have hhold_bd : ∀ x z, |mollify δ u x - mollify δ u z| ≤
      holderSeminorm a u * ‖x - z‖ ^ a := fun x z ↦ by
    rw [convolution_mollify_eq_integral δ x, convolution_mollify_eq_integral δ z,
      ← integral_sub (hu_int x) (hu_int z), ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    refine (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
      (hmk_int.mul_const (holderSeminorm a u * ‖x - z‖ ^ a)) (ae_of_all _ fun w ↦ ?_)).trans ?_
    · dsimp only
      rw [← sub_mul, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (mollifyKernel_nonneg hδ.le w), mul_comm]
      refine mul_le_mul_of_nonneg_left ?_ (mollifyKernel_nonneg hδ.le w)
      have h1 :=
        abs_sub_le_holderSeminorm_mul ha.1.le (isBoundedHolderData_iff.mp hu).2 (x - w) (z - w)
      rw [dist_eq_norm, sub_sub_sub_cancel_right] at h1
      exact h1
    · rw [integral_mul_const, integral_mollifyKernel hδ, one_mul]
  have hsub_bd : ∀ x, |mollify δ u x - u x| ≤ dataConst a u * δ ^ a := fun x ↦ by
    have hconst : u x = ∫ w, u x * mollifyKernel d δ w := by
      rw [integral_const_mul, integral_mollifyKernel hδ, mul_one]
    rw [convolution_mollify_eq_integral δ x, hconst,
      ← integral_sub (hu_int x) (hmk_int.const_mul (u x)), ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    refine (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
      (hmk_int.mul_const (dataConst a u * δ ^ a)) (ae_of_all _ fun w ↦ ?_)).trans ?_
    · dsimp only
      rw [← sub_mul, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (mollifyKernel_nonneg hδ.le w), mul_comm]
      by_cases hw : ‖w‖ < δ
      · refine mul_le_mul_of_nonneg_left ?_ (mollifyKernel_nonneg hδ.le w)
        have h1 := hu.abs_sub_le_holderModulus ha.1.le (x - w) x
        rw [holderModulus_def, sub_sub_cancel_left, norm_neg] at h1
        exact h1.trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (norm_nonneg _) hw.le ha.1.le) (dataConst_nonneg a u))
      · rw [mollifyKernel_eq_zero_of_le_norm hδ (not_lt.mp hw), zero_mul, zero_mul]
    · rw [integral_mul_const, integral_mollifyKernel hδ, one_mul]
  have hbdd : BddAbove ((fun x ↦ |mollify δ u x|) '' Set.univ) :=
    ⟨supNorm u, by rintro _ ⟨x, _, rfl⟩; exact hsup_bd x⟩
  have hhw : HolderWith (holderSeminorm a u).toNNReal a.toNNReal (mollify δ u) := fun x z ↦ by
    have hhs0 : 0 ≤ holderSeminorm a u := holderSeminorm_nonneg a u
    rw [edist_dist, edist_dist, Real.dist_eq, dist_eq_norm, ← ENNReal.ofReal_coe_nnreal,
      Real.coe_toNNReal (holderSeminorm a u) hhs0, Real.coe_toNNReal a ha.1.le]
    calc ENNReal.ofReal |mollify δ u x - mollify δ u z|
        ≤ ENNReal.ofReal (holderSeminorm a u * ‖x - z‖ ^ a) :=
          ENNReal.ofReal_le_ofReal (hhold_bd x z)
      _ = ENNReal.ofReal (holderSeminorm a u) * ENNReal.ofReal (‖x - z‖ ^ a) :=
          ENNReal.ofReal_mul hhs0
      _ = ENNReal.ofReal (holderSeminorm a u) * ENNReal.ofReal ‖x - z‖ ^ a := by
          rw [ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) ha.1.le]
  have hsup_le : supNorm (mollify δ u) ≤ supNorm u := by rw [supNorm_def]; exact ciSup_le hsup_bd
  have hsem_le : holderSeminorm a (mollify δ u) ≤ holderSeminorm a u := by
    rw [holderSeminorm_def]
    exact (ENNReal.toReal_mono ENNReal.coe_ne_top hhw.eHolderNorm_le).trans_eq
      (Real.coe_toNNReal (holderSeminorm a u) (holderSeminorm_nonneg a u))
  have hdc_le : dataConst a (mollify δ u) ≤ dataConst a u := by
    rw [dataConst_def, dataConst_def]; exact max_le_max hsem_le hsup_le
  exact ⟨isBoundedHolderData_iff.mpr ⟨hbdd, (holderSeminorm a u).toNNReal, hhw⟩, hdc_le, hsub_bd⟩

private lemma iteratedFDeriv_mollifyKernel_eq_zero_of_lt_norm {d : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (n : ℕ) {w : EuclideanSpace ℝ (Fin d)} (hw : δ < ‖w‖) :
    iteratedFDeriv ℝ n (mollifyKernel d δ) w = 0 := by
  have hev : mollifyKernel d δ =ᶠ[𝓝 w] 0 := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (sub_pos.mpr hw))] with z hz
    have hle : δ ≤ ‖z‖ := by
      have := norm_le_norm_sub_add w z
      rw [mem_ball, dist_eq_norm, norm_sub_rev] at hz
      linarith
    exact mollifyKernel_eq_zero_of_le_norm hδ hle
  rw [(hev.iteratedFDeriv ℝ n).eq_of_nhds]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [show (0 : EuclideanSpace ℝ (Fin d) → ℝ) = fun _ ↦ 0 from rfl,
      iteratedFDeriv_const_of_ne hn 0]
    simp

private lemma norm_iteratedFDeriv_mollifyKernel_le {d : ℕ} {δ : ℝ} (hδ : 0 < δ)
    {n : ℕ} (hn : n ≤ 2) (w : EuclideanSpace ℝ (Fin d)) :
    ‖iteratedFDeriv ℝ n (mollifyKernel d δ) w‖ ≤
      δ ^ (-(d : ℝ) - (n : ℝ)) *
        iteratedFDerivSupNorm n (Metric.ball 0 5) ((unitBump d).normed volume) := by
  rcases lt_or_ge δ ‖w‖ with hw | hw
  · rw [iteratedFDeriv_mollifyKernel_eq_zero_of_lt_norm hδ n hw, norm_zero]
    exact mul_nonneg (Real.rpow_nonneg hδ.le _) (iteratedFDerivSupNorm_nonneg _ _ _)
  · have hρn : ContDiff ℝ n ((unitBump d).normed volume) :=
      (unitBump d).contDiff_normed (μ := volume) (n := (n : ℕ∞))
    have hcomp := iteratedFDeriv_comp_const_smul (𝕜 := ℝ) (i := n) δ⁻¹ hρn
    have hcomp_cd : ContDiff ℝ n (fun z ↦ (unitBump d).normed volume (δ⁻¹ • z)) :=
      hρn.comp (contDiff_id.const_smul δ⁻¹)
    have hsm : iteratedFDeriv ℝ n (mollifyKernel d δ) w =
        (δ ^ (-(d : ℝ)) * (δ⁻¹) ^ n) •
          iteratedFDeriv ℝ n ((unitBump d).normed volume) (δ⁻¹ • w) := by
      have h1 : iteratedFDeriv ℝ n (fun z ↦ δ ^ (-(d : ℝ)) •
          ((unitBump d).normed volume (δ⁻¹ • z))) w =
          δ ^ (-(d : ℝ)) • iteratedFDeriv ℝ n (fun z ↦ (unitBump d).normed volume (δ⁻¹ • z)) w :=
        iteratedFDeriv_const_smul_apply' hcomp_cd.contDiffAt
      rw [show mollifyKernel d δ = fun z ↦ δ ^ (-(d : ℝ)) •
        ((unitBump d).normed volume (δ⁻¹ • z)) from rfl, h1]
      simp only [hcomp, smul_smul]
    have hw5 : δ⁻¹ • w ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 5 := by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hδ).le]
      have hle1 : δ⁻¹ * ‖w‖ ≤ 1 := by
        rw [inv_mul_le_iff₀ hδ]; simpa only [mul_one] using hw
      linarith
    have hρ_bcd : IsBoundedContDiffOn 2 (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 5)
        ((unitBump d).normed volume) :=
      ContDiff.isBoundedContDiffOn_of_isBounded
        ((unitBump d).contDiff_normed (μ := volume) (n := (2 : ℕ∞))) Metric.isBounded_ball
    have hpow_eq : |δ ^ (-(d : ℝ)) * (δ⁻¹) ^ n| = δ ^ (-(d : ℝ) - (n : ℝ)) := by
      rw [abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hδ.le _) (pow_nonneg (inv_pos.mpr hδ).le _)),
        ← Real.rpow_natCast δ⁻¹ n, Real.inv_rpow hδ.le, ← Real.rpow_neg hδ.le,
        ← Real.rpow_add hδ, sub_eq_add_neg]
    rw [hsm, norm_smul, Real.norm_eq_abs, hpow_eq]
    exact mul_le_mul_of_nonneg_left
      (norm_iteratedFDeriv_le_iteratedFDerivSupNorm hρ_bcd hn hw5) (Real.rpow_nonneg hδ.le _)

private lemma integral_iteratedFDeriv_mollifyKernel_eq_zero {d : ℕ} {δ : ℝ} (hδ : 0 < δ)
    {n : ℕ} (hn : n ≠ 0) :
    ∫ w : EuclideanSpace ℝ (Fin d), iteratedFDeriv ℝ n (mollifyKernel d δ) w = 0 := by
  have h1 : (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
      mollifyKernel d δ = fun _ ↦ 1 := by
    ext x
    rw [convolution_def]
    simp only [ContinuousLinearMap.lsmul_apply, one_smul]
    rw [MeasureTheory.integral_sub_left_eq_self (mollifyKernel d δ) volume x,
      integral_mollifyKernel hδ]
  have hconv := (hasCompactSupport_mollifyKernel hδ).iteratedFDeriv_convolution_right (μ := volume)
    (ContinuousLinearMap.lsmul ℝ ℝ)
    (continuous_const : Continuous fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)).locallyIntegrable
    (contDiff_mollifyKernel δ) (le_top : (n : ℕ∞) ≤ ⊤)
  have hzero : iteratedFDeriv ℝ n (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)) 0 = 0 := by
    rw [iteratedFDeriv_const_of_ne hn 1]; simp
  have hev := congrFun hconv 0
  rw [h1, hzero] at hev
  rw [convolution_def] at hev
  have hker : (fun t : EuclideanSpace ℝ (Fin d) ↦
      (ContinuousLinearMap.compContinuousMultilinearMapL ℝ
        (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin d)) ℝ ℝ ∘SL
        ContinuousLinearMap.lsmul ℝ ℝ) (1 : ℝ)
        (iteratedFDeriv ℝ n (mollifyKernel d δ) (0 - t))) =
      fun t ↦ iteratedFDeriv ℝ n (mollifyKernel d δ) (0 - t) := by
    ext t v; simp
  rw [hker] at hev
  have hshift := MeasureTheory.integral_sub_left_eq_self
    (iteratedFDeriv ℝ n (mollifyKernel d δ)) volume 0
  rw [← hshift, ← hev]

private lemma norm_iteratedFDeriv_mollify_le {d : ℕ} {a : ℝ} (ha : a ∈ Set.Ioc (0 : ℝ) 1)
    {δ : ℝ} (hδ : 0 < δ) {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : IsBoundedHolderData a u)
    {n : ℕ} (hn1 : 1 ≤ n) (hn2 : n ≤ 2) (x : EuclideanSpace ℝ (Fin d)) :
    ‖iteratedFDeriv ℝ n (mollify δ u) x‖ ≤
      (bumpKernelConst d / 2) * dataConst a u * δ ^ (a - (n : ℝ)) := by
  have hu_cont := isBoundedHolderData_continuous ha.1 hu
  have hker_int : Integrable (fun w ↦ iteratedFDeriv ℝ n (mollifyKernel d δ) w) volume :=
    ((contDiff_mollifyKernel δ).continuous_iteratedFDeriv
      (by simp)).integrable_of_hasCompactSupport
      ((hasCompactSupport_mollifyKernel hδ).iteratedFDeriv n)
  have hu_ker_int : Integrable
      (fun w ↦ u (x - w) • iteratedFDeriv ℝ n (mollifyKernel d δ) w) volume :=
    hker_int.bdd_smul (supNorm u)
      (hu_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
      (ae_of_all _ fun w ↦ by
        rw [Real.norm_eq_abs]; exact abs_le_supNorm (isBoundedHolderData_iff.mp hu).1 _)
  have hconv := (hasCompactSupport_mollifyKernel hδ).iteratedFDeriv_convolution_right (μ := volume)
    (ContinuousLinearMap.lsmul ℝ ℝ) hu_cont.locallyIntegrable
    (contDiff_mollifyKernel δ) (le_top : (n : ℕ∞) ≤ ⊤)
  have hval : iteratedFDeriv ℝ n (mollify δ u) x =
      ∫ w, (u (x - w) - u x) • iteratedFDeriv ℝ n (mollifyKernel d δ) w := by
    have hev := congrFun hconv x
    rw [convolution_def] at hev
    have h1 : (fun t : EuclideanSpace ℝ (Fin d) ↦
        (ContinuousLinearMap.compContinuousMultilinearMapL ℝ
          (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin d)) ℝ ℝ ∘SL
          ContinuousLinearMap.lsmul ℝ ℝ) (u t)
          (iteratedFDeriv ℝ n (mollifyKernel d δ) (x - t))) =
        fun t ↦ u t • iteratedFDeriv ℝ n (mollifyKernel d δ) (x - t) := by
      ext t v; simp
    rw [h1] at hev
    have hshift := MeasureTheory.integral_sub_left_eq_self
      (fun w ↦ u (x - w) • iteratedFDeriv ℝ n (mollifyKernel d δ) w) volume x
    simp only [sub_sub_cancel] at hshift
    change iteratedFDeriv ℝ n (u ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] mollifyKernel d δ) x = _
    rw [hev, hshift]
    have hux : ∫ w, u x • iteratedFDeriv ℝ n (mollifyKernel d δ) w = 0 := by
      rw [integral_smul, integral_iteratedFDeriv_mollifyKernel_eq_zero hδ (by omega), smul_zero]
    have hux_int : Integrable
        (fun w ↦ u x • iteratedFDeriv ℝ n (mollifyKernel d δ) w) volume :=
      hker_int.smul (u x)
    rw [← sub_zero (∫ w, u (x - w) • iteratedFDeriv ℝ n (mollifyKernel d δ) w), ← hux,
      ← integral_sub hu_ker_int hux_int]
    refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
    dsimp only
    rw [← sub_smul]
  rw [hval]
  set M_n := iteratedFDerivSupNorm n (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 5)
    ((unitBump d).normed volume)
  set B : ℝ := dataConst a u * δ ^ a * (δ ^ (-(d : ℝ) - (n : ℝ)) * M_n)
  have hB0 : 0 ≤ B := mul_nonneg (mul_nonneg (dataConst_nonneg a u) (Real.rpow_nonneg hδ.le _))
    (mul_nonneg (Real.rpow_nonneg hδ.le _) (iteratedFDerivSupNorm_nonneg _ _ _))
  have hpt : ∀ w, ‖(u (x - w) - u x) • iteratedFDeriv ℝ n (mollifyKernel d δ) w‖ ≤
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) δ).indicator (fun _ ↦ B) w := fun w ↦ by
    rcases le_or_gt ‖w‖ δ with hw | hw
    · rw [indicator_of_mem (mem_closedBall_zero_iff.mpr hw), norm_smul, Real.norm_eq_abs]
      have hu_diff : |u (x - w) - u x| ≤ dataConst a u * δ ^ a := by
        have h1 := hu.abs_sub_le_holderModulus ha.1.le (x - w) x
        rw [holderModulus_def, sub_sub_cancel_left, norm_neg] at h1
        exact h1.trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (norm_nonneg _) hw ha.1.le) (dataConst_nonneg a u))
      exact mul_le_mul hu_diff (norm_iteratedFDeriv_mollifyKernel_le hδ hn2 w) (norm_nonneg _)
        (mul_nonneg (dataConst_nonneg a u) (Real.rpow_nonneg hδ.le _))
    · rw [indicator_of_notMem (by simpa [mem_closedBall_zero_iff] using hw),
        iteratedFDeriv_mollifyKernel_eq_zero_of_lt_norm hδ n hw, smul_zero, norm_zero]
  have hint_ind : Integrable
      ((Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) δ).indicator (fun _ ↦ B)) volume :=
    (integrableOn_const (C := B) (hs := measure_closedBall_lt_top.ne)).integrable_indicator
      measurableSet_closedBall
  refine (norm_integral_le_integral_norm _).trans
    ((integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) hint_ind
      (ae_of_all _ hpt)).trans ?_)
  rw [integral_indicator measurableSet_closedBall, setIntegral_const, smul_eq_mul,
    volume.addHaar_real_closedBall (0 : EuclideanSpace ℝ (Fin d)) hδ.le,
    finrank_euclideanSpace_fin]
  have hvol_le : (volume : Measure (EuclideanSpace ℝ (Fin d))).real (Metric.ball 0 1) ≤
      (volume : Measure (EuclideanSpace ℝ (Fin d))).real (Metric.closedBall 0 2) :=
    measureReal_mono
      (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by norm_num)))
      measure_closedBall_lt_top.ne
  have hM_le : M_n ≤ max
      (iteratedFDerivSupNorm 1 (Metric.ball 0 5) ((unitBump d).normed volume))
      (iteratedFDerivSupNorm 2 (Metric.ball 0 5) ((unitBump d).normed volume)) := by
    have : n = 1 ∨ n = 2 := by omega
    rcases this with rfl | rfl <;> [exact le_max_left _ _; exact le_max_right _ _]
  have hbk_half : (volume : Measure (EuclideanSpace ℝ (Fin d))).real (Metric.closedBall 0 2) * M_n ≤
      bumpKernelConst d / 2 := by
    have h2 := bumpKernelConst_ge_volume_mul_derivs d
    have h1 := mul_le_mul_of_nonneg_left hM_le (by positivity :
      0 ≤ (volume : Measure (EuclideanSpace ℝ (Fin d))).real (Metric.closedBall 0 2))
    linarith
  have hpow_comb : δ ^ (d : ℕ) * (dataConst a u * δ ^ a * (δ ^ (-(d : ℝ) - (n : ℝ)) * M_n)) =
      M_n * dataConst a u * δ ^ (a - (n : ℝ)) := by
    rw [← Real.rpow_natCast δ d,
      show δ ^ (d : ℝ) * (dataConst a u * δ ^ a * (δ ^ (-(d : ℝ) - (n : ℝ)) * M_n)) =
        M_n * dataConst a u * (δ ^ (d : ℝ) * (δ ^ a * δ ^ (-(d : ℝ) - (n : ℝ)))) by ring,
      ← Real.rpow_add hδ, ← Real.rpow_add hδ,
      show (d : ℝ) + (a + (-(d : ℝ) - (n : ℝ))) = a - (n : ℝ) by ring]
  calc (δ ^ d * (volume : Measure (EuclideanSpace ℝ (Fin d))).real (Metric.ball 0 1)) * B
      = (volume : Measure (EuclideanSpace ℝ (Fin d))).real (Metric.ball 0 1) *
          (δ ^ (d : ℕ) * B) := by ring
    _ ≤ (volume : Measure (EuclideanSpace ℝ (Fin d))).real (Metric.closedBall 0 2) *
          (M_n * dataConst a u * δ ^ (a - (n : ℝ))) :=
        mul_le_mul hvol_le hpow_comb.le (mul_nonneg (pow_nonneg hδ.le d) hB0) measureReal_nonneg
    _ = ((volume : Measure (EuclideanSpace ℝ (Fin d))).real (Metric.closedBall 0 2) * M_n) *
          (dataConst a u * δ ^ (a - (n : ℝ))) := by ring
    _ ≤ (bumpKernelConst d / 2) * (dataConst a u * δ ^ (a - (n : ℝ))) :=
        mul_le_mul_of_nonneg_right hbk_half
          (mul_nonneg (dataConst_nonneg a u) (Real.rpow_nonneg hδ.le _))
    _ = (bumpKernelConst d / 2) * dataConst a u * δ ^ (a - (n : ℝ)) := by ring

private lemma abs_mollify_firstDiff_le {d : ℕ} {a : ℝ} (ha : a ∈ Set.Ioc (0 : ℝ) 1)
    {δ : ℝ} (hδ : 0 < δ) {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : IsBoundedHolderData a u)
    (x y : EuclideanSpace ℝ (Fin d)) :
    |mollify δ u (x + y) - mollify δ u x| ≤
      (bumpKernelConst d / 2) * dataConst a u * δ ^ (a - 1) * ‖y‖ := by
  have hu_cont := isBoundedHolderData_continuous ha.1 hu
  have hcd : ContDiff ℝ (⊤ : ℕ∞) (mollify δ u) :=
    (hasCompactSupport_mollifyKernel hδ).contDiff_convolution_right _ hu_cont.locallyIntegrable
      (contDiff_mollifyKernel δ)
  have hdiff : Differentiable ℝ (mollify δ u) := hcd.differentiable (by simp)
  have hbd : ∀ z, ‖fderiv ℝ (mollify δ u) z‖ ≤
      (bumpKernelConst d / 2) * dataConst a u * δ ^ (a - 1) := fun z ↦ by
    simpa [norm_iteratedFDeriv_one] using
      norm_iteratedFDeriv_mollify_le ha hδ hu le_rfl (by omega) z
  have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le (fun z _ ↦ hdiff z)
    (fun z _ ↦ hbd z) convex_univ (mem_univ x) (mem_univ (x + y))
  simpa [Real.norm_eq_abs, add_sub_cancel_left] using hmvt

private lemma abs_mollify_symmSecondDiff_le {d : ℕ} {a : ℝ} (ha : a ∈ Set.Ioc (0 : ℝ) 1)
    {δ : ℝ} (hδ : 0 < δ) {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : IsBoundedHolderData a u)
    (x y : EuclideanSpace ℝ (Fin d)) :
    |mollify δ u (x + y) + mollify δ u (x - y) - 2 * mollify δ u x| ≤
      (bumpKernelConst d / 2) * dataConst a u * δ ^ (a - 2) * ‖y‖ ^ 2 := by
  have hu_cont := isBoundedHolderData_continuous ha.1 hu
  have hcd : ContDiff ℝ (⊤ : ℕ∞) (mollify δ u) :=
    (hasCompactSupport_mollifyKernel hδ).contDiff_convolution_right _ hu_cont.locallyIntegrable
      (contDiff_mollifyKernel δ)
  set R : ℝ := 2 * (‖y‖ + 1)
  have hR : 0 < R := by positivity
  have hbcd : IsBoundedContDiffOn 2 (Metric.ball x R) (mollify δ u) :=
    ContDiff.isBoundedContDiffOn_of_isBounded
      ((hasCompactSupport_mollifyKernel hδ).contDiff_convolution_right (n := (2 : ℕ∞)) _
        hu_cont.locallyIntegrable ((contDiff_mollifyKernel δ).of_le (by simp)))
      Metric.isBounded_ball
  have hx : x ∈ Metric.ball x (R / 2) := mem_ball_self (by positivity)
  have hy : ‖y‖ < R / 2 := by dsimp [R]; linarith
  have hp := abs_sub_firstOrderTaylor_le hbcd hx hy
  have hm := abs_sub_firstOrderTaylor_le hbcd hx (y := -y) (by simpa [norm_neg] using hy)
  simp only [← sub_eq_add_neg, inner_neg_right, norm_neg] at hm
  have hM2 : iteratedFDerivSupNorm 2 (Metric.ball x R) (mollify δ u) ≤
      (bumpKernelConst d / 2) * dataConst a u * δ ^ (a - 2) := by
    rw [iteratedFDerivSupNorm_def]
    refine Real.sSup_le ?_ (mul_nonneg (mul_nonneg (by
      have := two_le_bumpKernelConst d; linarith) (dataConst_nonneg a u))
      (Real.rpow_nonneg hδ.le _))
    rintro _ ⟨z, _, rfl⟩
    simpa using norm_iteratedFDeriv_mollify_le ha hδ hu (by omega) le_rfl z
  have hsum : |mollify δ u (x + y) + mollify δ u (x - y) - 2 * mollify δ u x| ≤
      iteratedFDerivSupNorm 2 (Metric.ball x R) (mollify δ u) * ‖y‖ ^ 2 := by
    rw [show mollify δ u (x + y) + mollify δ u (x - y) - 2 * mollify δ u x =
      (mollify δ u (x + y) - mollify δ u x - ⟪∇ (mollify δ u) x, y⟫) +
        (mollify δ u (x - y) - mollify δ u x - -⟪∇ (mollify δ u) x, y⟫) by ring]
    exact (abs_add_le _ _).trans ((add_le_add hp hm).trans_eq (by ring))
  exact hsum.trans (mul_le_mul_of_nonneg_right hM2 (sq_nonneg _))

private lemma abs_discreteNonlocalOp_mollify_le {d : ℕ} (hd : 1 ≤ d) {s p h r a : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) (hp : 2 < p) (ha : a ∈ Set.Ioc (0 : ℝ) 1)
    (hh : h ∈ Set.Ioo (0 : ℝ) 1) (hr : r ∈ Set.Ioc (0 : ℝ) (Real.exp (-1)))
    (hhr : h ≤ (Real.sqrt d / 2) * r) {ω : (Fin d → ℤ) → ℝ}
    (hω : IsSchemeWeightFamily s p h r ω) {u₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu₀ : IsBoundedHolderData a u₀) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (x : EuclideanSpace ℝ (Fin d)) :
    |discreteNonlocalOp ω p h (mollify δ u₀) x| ≤
      ((1 / 2) * (p - 1) * (bumpKernelConst d / 2) ^ (p - 1) * weightSumConst s p d a +
        2 ^ (p - 1) * weightSumConst s p d a) *
        dataConst a u₀ ^ (p - 1) * δ ^ ((a - 1) * (p - 2) + (a - 2)) := by
  have hp0 : 0 < p := by linarith
  have hω_nn : ∀ β : {β : Fin d → ℤ // β ≠ 0}, 0 ≤ ω β.1 :=
    fun β ↦ hω.nonneg hs₁ hp0 hh.1.le hr.1 β.2
  have hω_sum := hω.summable hd hs₀ hs₁ hp0 hh.1 hr.1
  have hmoll := mollify_isBoundedHolderData_and_sub ha hδ0 hu₀
  have hsumm := summable_discreteNonlocalOp (h := h) (by linarith : 1 < p) hω_nn hω_sum
    (fun y ↦ abs_le_supNorm (isBoundedHolderData_iff.mp hmoll.1).1 y) x
  have hspec := weightSumConst_spec hd hs₀ hs₁ hp ha hh hr hhr hω
  let A : Set {β : Fin d → ℤ // β ≠ 0} := {β | ‖gridPoint h β.1‖ < 1}
  let g : {β : Fin d → ℤ // β ≠ 0} → ℝ :=
    fun β ↦ pLaplaceVec p (mollify δ u₀ (x + gridPoint h β.1) - mollify δ u₀ x) * ω β.1
  have hsplit := hsumm.tsum_subtype_add_tsum_subtype_compl (s := A)
  rw [← discreteNonlocalOp_def] at hsplit
  have hsumm_in : Summable fun β : A ↦ g β.1 := hsumm.subtype (fun β ↦ β ∈ A)
  have hsumm_out : Summable fun β : (Aᶜ : Set {β : Fin d → ℤ // β ≠ 0}) ↦ g β.1 :=
    hsumm.subtype (fun β ↦ β ∈ (Aᶜ : Set _))
  let eA : A ≃ A :=
    { toFun := fun β ↦ ⟨⟨-β.1.1, neg_ne_zero.mpr β.1.2⟩, by
        change ‖gridPoint h (-β.1.1)‖ < 1; rw [gridPoint_neg, norm_neg]; exact β.2⟩
      invFun := fun β ↦ ⟨⟨-β.1.1, neg_ne_zero.mpr β.1.2⟩, by
        change ‖gridPoint h (-β.1.1)‖ < 1; rw [gridPoint_neg, norm_neg]; exact β.2⟩
      left_inv := fun β ↦ Subtype.ext (Subtype.ext (neg_neg _))
      right_inv := fun β ↦ Subtype.ext (Subtype.ext (neg_neg _)) }
  have hdouble : 2 * ∑' β : A, g β.1 = ∑' β : A, (g β.1 + g (eA β).1) := by
    have heq : ∑' β : A, g (eA β).1 = ∑' β : A, g β.1 := Equiv.tsum_eq eA (fun β ↦ g β.1)
    have hsumm_eA : Summable fun β : A ↦ g (eA β).1 := (Equiv.summable_iff eA).mpr hsumm_in
    rw [two_mul]
    nth_rw 2 [← heq]
    exact (hsumm_in.tsum_add hsumm_eA).symm
  set Kd := bumpKernelConst d / 2
  have hKd0 : 0 ≤ Kd := by have := two_le_bumpKernelConst d; positivity
  set L := dataConst a u₀
  have hL0 : 0 ≤ L := dataConst_nonneg a u₀
  have hpair_bd : ∀ β : A, |g β.1 + g (eA β).1| ≤
      (p - 1) * Kd ^ (p - 1) * L ^ (p - 1) * δ ^ ((a - 1) * (p - 2) + (a - 2)) *
        (‖gridPoint h β.1.1‖ ^ p * ω β.1.1) := fun β ↦ by
    have hsymm : ω (-β.1.1) = ω β.1.1 :=
      (hω.symm_and_nonneg (by linarith) (by linarith) hh.1.le hr.1 β.1.2).1
    have hge_eq : g (eA β).1 =
        -pLaplaceVec p (mollify δ u₀ x - mollify δ u₀ (x - gridPoint h β.1.1)) * ω β.1.1 := by
      change pLaplaceVec p (mollify δ u₀ (x + gridPoint h (-β.1.1)) - mollify δ u₀ x) *
          ω (-β.1.1) = _
      rw [gridPoint_neg, ← sub_eq_add_neg, hsymm, ← pLaplaceVec_neg, neg_sub]
    rw [hge_eq, show g β.1 + -pLaplaceVec p (mollify δ u₀ x -
        mollify δ u₀ (x - gridPoint h β.1.1)) * ω β.1.1 =
      (pLaplaceVec p (mollify δ u₀ (x + gridPoint h β.1.1) - mollify δ u₀ x) -
        pLaplaceVec p (mollify δ u₀ x - mollify δ u₀ (x - gridPoint h β.1.1))) * ω β.1.1 by ring,
      abs_mul, abs_of_nonneg (hω_nn β.1)]
    have hsub := abs_pLaplaceVec_sub_le_of_two_le hp.le
      (mollify δ u₀ (x + gridPoint h β.1.1) - mollify δ u₀ x)
      (mollify δ u₀ x - mollify δ u₀ (x - gridPoint h β.1.1))
    have hfd1 := abs_mollify_firstDiff_le ha hδ0 hu₀ x (gridPoint h β.1.1)
    have hfd2 : |mollify δ u₀ x - mollify δ u₀ (x - gridPoint h β.1.1)| ≤
        Kd * L * δ ^ (a - 1) * ‖gridPoint h β.1.1‖ := by
      rw [abs_sub_comm]
      simpa [sub_eq_add_neg, norm_neg] using
        abs_mollify_firstDiff_le ha hδ0 hu₀ x (-gridPoint h β.1.1)
    have hmax : max |mollify δ u₀ (x + gridPoint h β.1.1) - mollify δ u₀ x|
        |mollify δ u₀ x - mollify δ u₀ (x - gridPoint h β.1.1)| ≤
        Kd * L * δ ^ (a - 1) * ‖gridPoint h β.1.1‖ := max_le hfd1 hfd2
    have h2diff : |(mollify δ u₀ (x + gridPoint h β.1.1) - mollify δ u₀ x) -
        (mollify δ u₀ x - mollify δ u₀ (x - gridPoint h β.1.1))| ≤
        Kd * L * δ ^ (a - 2) * ‖gridPoint h β.1.1‖ ^ 2 := by
      simpa only [show (mollify δ u₀ (x + gridPoint h β.1.1) - mollify δ u₀ x) -
          (mollify δ u₀ x - mollify δ u₀ (x - gridPoint h β.1.1)) =
          mollify δ u₀ (x + gridPoint h β.1.1) + mollify δ u₀ (x - gridPoint h β.1.1) -
            2 * mollify δ u₀ x by ring] using
        abs_mollify_symmSecondDiff_le ha hδ0 hu₀ x (gridPoint h β.1.1)
    have hrpow_max := Real.rpow_le_rpow (le_max_of_le_left (abs_nonneg _)) hmax
      (by linarith : 0 ≤ p - 2)
    have hcomb := hsub.trans (mul_le_mul (mul_le_mul_of_nonneg_left hrpow_max (by linarith)) h2diff
      (abs_nonneg _) (mul_nonneg (by linarith) (Real.rpow_nonneg (by positivity) _)))
    have h_alg : (p - 1) * (Kd * L * δ ^ (a - 1) * ‖gridPoint h β.1.1‖) ^ (p - 2) *
        (Kd * L * δ ^ (a - 2) * ‖gridPoint h β.1.1‖ ^ 2) =
        (p - 1) * Kd ^ (p - 1) * L ^ (p - 1) * δ ^ ((a - 1) * (p - 2) + (a - 2)) *
          ‖gridPoint h β.1.1‖ ^ p := by
      rw [Real.mul_rpow (mul_nonneg (mul_nonneg hKd0 hL0) (Real.rpow_nonneg hδ0.le _))
          (norm_nonneg _),
        Real.mul_rpow (mul_nonneg hKd0 hL0) (Real.rpow_nonneg hδ0.le _),
        Real.mul_rpow hKd0 hL0, ← Real.rpow_mul hδ0.le]
      have hKd_eq : Kd ^ (p - 2) * Kd = Kd ^ (p - 1) := by
        rcases eq_or_lt_of_le hKd0 with h0 | hpos
        · simp [← h0, (by linarith : p - 2 ≠ 0), (by linarith : p - 1 ≠ 0)]
        · rw [← Real.rpow_add_one hpos.ne']; ring_nf
      have hL_eq : L ^ (p - 2) * L = L ^ (p - 1) := by
        rcases eq_or_lt_of_le hL0 with h0 | hpos
        · simp [← h0, (by linarith : p - 2 ≠ 0), (by linarith : p - 1 ≠ 0)]
        · rw [← Real.rpow_add_one hpos.ne']; ring_nf
      have hnorm_eq : ‖gridPoint h β.1.1‖ ^ (p - 2) * ‖gridPoint h β.1.1‖ ^ 2 =
          ‖gridPoint h β.1.1‖ ^ p := by
        have hgp : gridPoint h β.1.1 ≠ 0 := mt (gridPoint_eq_zero_iff hh.1.ne').mp β.1.2
        have hpos : 0 < ‖gridPoint h β.1.1‖ := norm_pos_iff.mpr hgp
        rw [← Real.rpow_natCast ‖gridPoint h β.1.1‖ 2, ← Real.rpow_add hpos]; ring_nf
      calc (p - 1) * (Kd ^ (p - 2) * L ^ (p - 2) * δ ^ ((a - 1) * (p - 2)) *
            ‖gridPoint h β.1.1‖ ^ (p - 2)) *
            (Kd * L * δ ^ (a - 2) * ‖gridPoint h β.1.1‖ ^ 2)
          = (p - 1) * (Kd ^ (p - 2) * Kd) * (L ^ (p - 2) * L) *
              (δ ^ ((a - 1) * (p - 2)) * δ ^ (a - 2)) *
              (‖gridPoint h β.1.1‖ ^ (p - 2) * ‖gridPoint h β.1.1‖ ^ 2) := by ring
        _ = (p - 1) * Kd ^ (p - 1) * L ^ (p - 1) *
              (δ ^ ((a - 1) * (p - 2)) * δ ^ (a - 2)) * ‖gridPoint h β.1.1‖ ^ p := by
            rw [hKd_eq, hL_eq, hnorm_eq]
        _ = (p - 1) * Kd ^ (p - 1) * L ^ (p - 1) * δ ^ ((a - 1) * (p - 2) + (a - 2)) *
              ‖gridPoint h β.1.1‖ ^ p := by rw [← Real.rpow_add hδ0]
    exact (mul_le_mul_of_nonneg_right (hcomb.trans_eq h_alg) (hω_nn β.1)).trans_eq
      (mul_assoc _ _ _)
  let eIn : A ≃ {α : Fin d → ℤ // α ≠ 0 ∧ ‖gridPoint h α‖ < 1} :=
    { toFun := fun β ↦ ⟨β.1.1, β.1.2, β.2⟩, invFun := fun α ↦ ⟨⟨α.1, α.2.1⟩, α.2.2⟩,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  let eOut : (Aᶜ : Set {β : Fin d → ℤ // β ≠ 0}) ≃
      {α : Fin d → ℤ // α ≠ 0 ∧ 1 ≤ ‖gridPoint h α‖} :=
    { toFun := fun β ↦ ⟨β.1.1, β.1.2, not_lt.mp β.2⟩,
      invFun := fun α ↦ ⟨⟨α.1, α.2.1⟩, not_lt.mpr α.2.2⟩,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  have h_in_sum : |∑' β : A, g β.1| ≤ (1 / 2) * (p - 1) * Kd ^ (p - 1) *
      weightSumConst s p d a * L ^ (p - 1) * δ ^ ((a - 1) * (p - 2) + (a - 2)) := by
    have hsumm_p : Summable fun β : A ↦ ‖gridPoint h β.1.1‖ ^ p * ω β.1.1 := by
      refine (hω_sum.subtype (fun β ↦ β ∈ A)).of_nonneg_of_le
        (fun β ↦ mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (hω_nn β.1))
        (fun β ↦ mul_le_of_le_one_left (hω_nn β.1)
          (Real.rpow_le_one (norm_nonneg _) β.2.le (by linarith)))
    set C₁ := (p - 1) * Kd ^ (p - 1) * L ^ (p - 1) * δ ^ ((a - 1) * (p - 2) + (a - 2))
    have hsumm_pair : Summable fun β : A ↦ g β.1 + g (eA β).1 :=
      hsumm_in.add ((Equiv.summable_iff eA).mpr hsumm_in)
    have h2_le : 2 * |∑' β : A, g β.1| ≤ C₁ * weightSumConst s p d a := by
      rw [show (2 : ℝ) = |2| by norm_num, ← abs_mul, hdouble]
      refine (norm_tsum_le_tsum_norm hsumm_pair.norm).trans ?_
      refine (hsumm_pair.norm.tsum_le_tsum hpair_bd (hsumm_p.mul_left C₁)).trans ?_
      have h_in_eq : (∑' β : A, ‖gridPoint h β.1.1‖ ^ p * ω β.1.1) =
          ∑' α : {α : Fin d → ℤ // α ≠ 0 ∧ ‖gridPoint h α‖ < 1},
            ‖gridPoint h α.1‖ ^ p * ω α.1 :=
        Equiv.tsum_eq eIn (fun α ↦ ‖gridPoint h α.1‖ ^ p * ω α.1)
      rw [tsum_mul_left, h_in_eq]
      exact mul_le_mul_of_nonneg_left hspec.2.2.2.2
        (mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg hKd0 _))
          (Real.rpow_nonneg hL0 _)) (Real.rpow_nonneg hδ0.le _))
    linarith
  have h_out_sum : |∑' β : (Aᶜ : Set {β : Fin d → ℤ // β ≠ 0}), g β.1| ≤
      2 ^ (p - 1) * weightSumConst s p d a * L ^ (p - 1) := by
    have hpt : ∀ β : (Aᶜ : Set {β : Fin d → ℤ // β ≠ 0}),
        ‖g β.1‖ ≤ (2 * L) ^ (p - 1) * ω β.1.1 := fun β ↦ by
      rw [Real.norm_eq_abs, abs_mul, ← Real.norm_eq_abs (pLaplaceVec p _),
        norm_pLaplaceVec (by linarith : 1 < p), Real.norm_eq_abs, abs_of_nonneg (hω_nn β.1)]
      refine mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (abs_nonneg _) ?_ (by linarith))
        (hω_nn β.1)
      have hsup_le : supNorm (mollify δ u₀) ≤ L :=
        (by rw [dataConst_def]; exact le_max_right _ _ :
          supNorm (mollify δ u₀) ≤ dataConst a (mollify δ u₀)).trans hmoll.2.1
      exact (abs_sub _ _).trans (by
        linarith [abs_le_supNorm (isBoundedHolderData_iff.mp hmoll.1).1 (x + gridPoint h β.1.1),
          abs_le_supNorm (isBoundedHolderData_iff.mp hmoll.1).1 x])
    refine (norm_tsum_le_tsum_norm hsumm_out.norm).trans ?_
    refine (hsumm_out.norm.tsum_le_tsum hpt
      ((hω_sum.subtype (fun β ↦ β ∈ (Aᶜ : Set _))).mul_left _)).trans ?_
    have h_out_eq : (∑' β : (Aᶜ : Set {β : Fin d → ℤ // β ≠ 0}), ω β.1.1) =
        ∑' α : {α : Fin d → ℤ // α ≠ 0 ∧ 1 ≤ ‖gridPoint h α‖}, ω α.1 :=
      Equiv.tsum_eq eOut (fun α ↦ ω α.1)
    rw [tsum_mul_left, h_out_eq, Real.mul_rpow (by norm_num) hL0]
    refine (mul_le_mul_of_nonneg_left hspec.2.1
      (mul_nonneg (by positivity) (Real.rpow_nonneg hL0 _))).trans_eq (by ring)
  have hδ_pow_ge : 1 ≤ δ ^ ((a - 1) * (p - 2) + (a - 2)) := by
    refine Real.one_le_rpow_of_pos_of_le_one_of_nonpos hδ0 hδ1 ?_
    nlinarith [ha.1, ha.2]
  have h_out_scaled : 2 ^ (p - 1) * weightSumConst s p d a * L ^ (p - 1) ≤
      2 ^ (p - 1) * weightSumConst s p d a * L ^ (p - 1) * δ ^ ((a - 1) * (p - 2) + (a - 2)) :=
    le_mul_of_one_le_right (mul_nonneg (mul_nonneg (by positivity)
      (weightSumConst_pos s p d a).le) (Real.rpow_nonneg hL0 _)) hδ_pow_ge
  rw [← hsplit]
  refine (abs_add_le _ _).trans ((add_le_add h_in_sum (h_out_sum.trans h_out_scaled)).trans_eq ?_)
  ring

/-- **Temporal Hölder regularity (Eq. (5.8) of Lemma 5.5, `2023-03-04-OrdersMVP.tex:1529-1539`):**
there exists a constant `K > 0` depending only on `(s, p, d, a)` such that for all admissible
scheme parameters `(h, r, τ)`, data `(u₀, f)`, `m + k ≤ N`, and `x`,
`|U^{m+k}(x) - U^m(x)| ≤ K * (dataConst a u₀)^{p / E} * (timeGridPoint τ k)^{a / E} +`
`supNorm f * timeGridPoint τ k`, where `E = 2 + (1 - a) * (p - 2)`. -/
theorem spaceSchemeSol_time_holder {d : ℕ} (hd : 1 ≤ d) {s p a : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) (hp : 2 < p) (ha : a ∈ Set.Ioc (0 : ℝ) 1) :
    ∃ K > (0 : ℝ), ∀ {T h r τ : ℝ} {N : ℕ} {ω : (Fin d → ℤ) → ℝ}
      {u₀ f : EuclideanSpace ℝ (Fin d) → ℝ},
      0 ≤ T → timeGridPoint τ N ≤ T → IsSchemeWeightFamily s p h r ω →
      IsBoundedHolderData a u₀ → IsBoundedHolderData a f →
      IsCFLAdmissible s p d a T u₀ f h r τ →
      ∀ {m : ℕ} (hm : m < N + 1) (k : ℕ) (hmk : m + k < N + 1)
        (x : EuclideanSpace ℝ (Fin d)),
        |spaceSchemeSol ω p h τ N u₀ f ⟨m + k, hmk⟩ x -
          spaceSchemeSol ω p h τ N u₀ f ⟨m, hm⟩ x| ≤
          K * dataConst a u₀ ^ (p / (2 + (1 - a) * (p - 2))) *
            timeGridPoint τ k ^ (a / (2 + (1 - a) * (p - 2))) +
            supNorm f * timeGridPoint τ k := by
  set C_op := (1 / 2) * (p - 1) * (bumpKernelConst d / 2) ^ (p - 1) * weightSumConst s p d a +
    2 ^ (p - 1) * weightSumConst s p d a
  have hbk0 : 0 ≤ bumpKernelConst d := by linarith [two_le_bumpKernelConst d]
  have hws0 : 0 ≤ weightSumConst s p d a := (weightSumConst_pos s p d a).le
  have hC0 : 0 ≤ C_op := add_nonneg
    (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (by linarith))
      (Real.rpow_nonneg (by positivity) _)) hws0)
    (mul_nonneg (Real.rpow_nonneg (by norm_num) _) hws0)
  have hK_pos : 0 < 2 + C_op := by linarith
  refine ⟨2 + C_op, hK_pos, ?_⟩
  intro T h r τ N ω u₀ f hT hTN hω hu₀ hf hcfl m hm k hmk x
  set E : ℝ := 2 + (1 - a) * (p - 2)
  have hE_pos : 0 < E := by nlinarith [ha.1, ha.2]
  set L := dataConst a u₀
  have hL0 : 0 ≤ L := dataConst_nonneg a u₀
  set tk := timeGridPoint τ k
  have htk0 : 0 ≤ tk := by
    dsimp [tk]; rw [timeGridPoint_def]; exact mul_nonneg hcfl.tau_pos.le (Nat.cast_nonneg _)
  rcases eq_or_lt_of_le hL0 with hL_eq | hL_pos
  · have hu₀_zero : u₀ = 0 := by
      ext y; have h := abs_le_supNorm (isBoundedHolderData_iff.mp hu₀).1 y
      have hsup0 : supNorm u₀ ≤ L := by
        change supNorm u₀ ≤ dataConst a u₀; rw [dataConst_def]; exact le_max_right _ _
      rw [← hL_eq] at hsup0; exact abs_nonpos_iff.mp (h.trans hsup0)
    have h0 := spaceSchemeSol_time_scale_le hd hs₀ hs₁ hp ha hT hTN hω hu₀ hf hcfl hm k hmk x
    have htd0 : timeStepDerivConst s p d a u₀ = 0 := by
      rw [hu₀_zero, timeStepDerivConst_zero s (by linarith)]
    rw [htd0, zero_mul, zero_mul, zero_add] at h0
    refine h0.trans ?_
    rw [← hL_eq, Real.zero_rpow (div_pos (by linarith) hE_pos).ne', mul_zero, zero_mul, zero_add]
  · rcases eq_or_lt_of_le htk0 with htk_eq | htk_pos
    · have hk0 : k = 0 := by
        have hmul : tk = (k : ℝ) * τ := by
          change timeGridPoint τ k = (k : ℝ) * τ; rw [timeGridPoint_def]; ring
        have hkt : (k : ℝ) * τ = 0 := hmul.symm.trans htk_eq.symm
        rcases mul_eq_zero.mp hkt with hk | hτ
        · exact_mod_cast hk
        · exact absurd hτ hcfl.tau_pos.ne'
      subst hk0
      have htk_val : tk = 0 := by change timeGridPoint τ 0 = 0; exact timeGridPoint_zero τ
      rw [show (⟨m + 0, hmk⟩ : Fin (N + 1)) = ⟨m, hm⟩ from Fin.ext rfl, sub_self, abs_zero,
        htk_val, mul_zero, add_zero]
      exact mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg hL0 _))
        (Real.rpow_nonneg le_rfl _)
    · by_cases hbig : 1 ≤ L ^ (p - 2) * tk
      · have hbd := spaceSchemeSol_time_diff_le_supNorm_u0 hd hs₀ hs₁ hp ha hT hTN hω hu₀ hf
          hcfl hm k hmk x
        have hrpow1 : 1 ≤ (L ^ (p - 2) * tk) ^ (a / E) :=
          Real.one_le_rpow hbig (div_nonneg ha.1.le hE_pos.le)
        have hid : L * (L ^ (p - 2) * tk) ^ (a / E) = L ^ (p / E) * tk ^ (a / E) := by
          rw [Real.mul_rpow (Real.rpow_nonneg hL0 _) htk0, ← Real.rpow_mul hL0,
            ← mul_assoc]
          nth_rw 1 [← Real.rpow_one L]
          rw [← Real.rpow_add hL_pos]
          congr 2; field_simp [hE_pos.ne']; dsimp [E]; ring
        have h2L : 2 * L ≤ (2 + C_op) * L ^ (p / E) * tk ^ (a / E) := by
          have h1 : 2 * L ≤ 2 * (L ^ (p / E) * tk ^ (a / E)) := by
            simpa [hid] using mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hL0 hrpow1)
              zero_le_two
          have h2 : 2 * (L ^ (p / E) * tk ^ (a / E)) ≤
              (2 + C_op) * (L ^ (p / E) * tk ^ (a / E)) :=
            mul_le_mul_of_nonneg_right (by linarith)
              (mul_nonneg (Real.rpow_nonneg hL0 _) (Real.rpow_nonneg htk0 _))
          exact (h1.trans h2).trans_eq (by ring)
        exact hbd.trans (add_le_add h2L le_rfl)
      · have hlt : L ^ (p - 2) * tk < 1 := not_le.mp hbig
        set δ : ℝ := (L ^ (p - 2) * tk) ^ (1 / E)
        have hδ0 : 0 < δ := Real.rpow_pos_of_pos (mul_pos (Real.rpow_pos_of_pos hL_pos _) htk_pos) _
        have hδ1 : δ ≤ 1 := Real.rpow_le_one (by positivity) hlt.le (by positivity)
        have hmoll := mollify_isBoundedHolderData_and_sub ha hδ0 hu₀
        have hcfl_δ : IsCFLAdmissible s p d a T (mollify δ u₀) f h r τ :=
          hcfl.mono_data hp hT hmoll.2.1 le_rfl
        have hsub1 := spaceSchemeSol_sub_le hd hs₀ hs₁ hp ha hT hTN hω hu₀ hf hmoll.1 hf hcfl
          hcfl_δ ⟨m + k, hmk⟩ x
        have hsub2 := spaceSchemeSol_sub_le hd hs₀ hs₁ hp ha hT hTN hω hmoll.1 hf hu₀ hf hcfl_δ
          hcfl ⟨m, hm⟩ x
        have hsup_sub : supNorm (u₀ - mollify δ u₀) ≤ L * δ ^ a := by
          rw [supNorm_def]; refine ciSup_le fun y ↦ ?_
          simpa only [Pi.sub_apply, abs_sub_comm] using hmoll.2.2 y
        have hsup_sub' : supNorm (mollify δ u₀ - u₀) ≤ L * δ ^ a := by
          simpa only [← neg_sub u₀ (mollify δ u₀), supNorm_neg] using hsup_sub
        simp only [sub_self, supNorm_zero_eq, mul_zero, add_zero] at hsub1 hsub2
        have hop_δ := fun y ↦ abs_discreteNonlocalOp_mollify_le hd hs₀ hs₁ hp ha hcfl.h_mem
          hcfl.r_mem hcfl.h_le hω hu₀ hδ0 hδ1 y
        have hV := spaceSchemeSol_time_diff_le_of_op_bound hd hs₀ hs₁ hp ha hT hTN hω hmoll.1 hf
          hcfl_δ hop_δ hm k hmk x
        have hδa_eq : L * δ ^ a = L ^ (p / E) * tk ^ (a / E) := by
          dsimp [δ]
          rw [← Real.rpow_mul (by positivity), one_div_mul_eq_div,
            Real.mul_rpow (Real.rpow_nonneg hL0 _) htk0, ← Real.rpow_mul hL0, ← mul_assoc]
          nth_rw 1 [← Real.rpow_one L]
          rw [← Real.rpow_add hL_pos]
          congr 2; field_simp [hE_pos.ne']; dsimp [E]; ring
        have hδE_eq : L ^ (p - 1) * δ ^ ((a - 1) * (p - 2) + (a - 2)) * tk =
            L ^ (p / E) * tk ^ (a / E) := by
          have hexp : (a - 1) * (p - 2) + (a - 2) = a - E := by dsimp [E]; ring
          dsimp [δ]
          rw [hexp, ← Real.rpow_mul (by positivity),
            Real.mul_rpow (Real.rpow_nonneg hL0 _) htk0, ← Real.rpow_mul hL0]
          have hL_tot : L ^ (p - 1) * L ^ ((p - 2) * (1 / E * (a - E))) = L ^ (p / E) := by
            rw [← Real.rpow_add hL_pos]
            congr 1; field_simp [hE_pos.ne']; dsimp [E]; ring
          have htk_tot : tk ^ (1 / E * (a - E)) * tk = tk ^ (a / E) := by
            rw [← Real.rpow_add_one htk_pos.ne']
            congr 1; field_simp [hE_pos.ne']; ring
          calc L ^ (p - 1) * (L ^ ((p - 2) * (1 / E * (a - E))) * tk ^ (1 / E * (a - E))) * tk
              = (L ^ (p - 1) * L ^ ((p - 2) * (1 / E * (a - E)))) *
                  (tk ^ (1 / E * (a - E)) * tk) := by ring
            _ = L ^ (p / E) * tk ^ (a / E) := by rw [hL_tot, htk_tot]
        have htri := abs_add_le
          (spaceSchemeSol ω p h τ N u₀ f ⟨m + k, hmk⟩ x -
            spaceSchemeSol ω p h τ N (mollify δ u₀) f ⟨m + k, hmk⟩ x)
          ((spaceSchemeSol ω p h τ N (mollify δ u₀) f ⟨m + k, hmk⟩ x -
              spaceSchemeSol ω p h τ N (mollify δ u₀) f ⟨m, hm⟩ x) +
            (spaceSchemeSol ω p h τ N (mollify δ u₀) f ⟨m, hm⟩ x -
              spaceSchemeSol ω p h τ N u₀ f ⟨m, hm⟩ x))
        have htri2 := abs_add_le
          (spaceSchemeSol ω p h τ N (mollify δ u₀) f ⟨m + k, hmk⟩ x -
            spaceSchemeSol ω p h τ N (mollify δ u₀) f ⟨m, hm⟩ x)
          (spaceSchemeSol ω p h τ N (mollify δ u₀) f ⟨m, hm⟩ x -
            spaceSchemeSol ω p h τ N u₀ f ⟨m, hm⟩ x)
        calc |spaceSchemeSol ω p h τ N u₀ f ⟨m + k, hmk⟩ x -
                spaceSchemeSol ω p h τ N u₀ f ⟨m, hm⟩ x|
            ≤ |spaceSchemeSol ω p h τ N u₀ f ⟨m + k, hmk⟩ x -
                  spaceSchemeSol ω p h τ N (mollify δ u₀) f ⟨m + k, hmk⟩ x| +
                (|spaceSchemeSol ω p h τ N (mollify δ u₀) f ⟨m + k, hmk⟩ x -
                    spaceSchemeSol ω p h τ N (mollify δ u₀) f ⟨m, hm⟩ x| +
                  |spaceSchemeSol ω p h τ N (mollify δ u₀) f ⟨m, hm⟩ x -
                    spaceSchemeSol ω p h τ N u₀ f ⟨m, hm⟩ x|) := by
                refine (htri.trans (add_le_add le_rfl htri2)).trans_eq' ?_; congr 1; ring
          _ ≤ L * δ ^ a + (tk * (C_op * L ^ (p - 1) * δ ^ ((a - 1) * (p - 2) + (a - 2)) +
                  supNorm f) + L * δ ^ a) :=
                add_le_add (hsub1.trans hsup_sub) (add_le_add hV (hsub2.trans hsup_sub'))
          _ = 2 * (L * δ ^ a) + C_op * (L ^ (p - 1) * δ ^ ((a - 1) * (p - 2) + (a - 2)) * tk) +
                supNorm f * tk := by ring
          _ = (2 + C_op) * L ^ (p / E) * tk ^ (a / E) + supNorm f * tk := by
                rw [hδa_eq, hδE_eq]; ring

end TemporalRegularity

/-! ### Section 6: `[Nontrivial]` Positive and Negative Witnesses -/

section RegularityWitnesses

/-- Positive witness: `IsCFLAdmissible`, `IsSpaceSchemeSol`, and non-zero `0 < dataConst 1 u₀`
are satisfied on `[Nontrivial]` `EuclideanSpace ℝ (Fin 2)` for `s = 1/2`, `p = 3`, `a = 1`, `T = 1`,
`u₀ x = max (-1) (min 1 (x 0))`, `f = 0`, `ω = schemeWeightMid`, proving non-vacuity of the
spatial and temporal regularity theorems. -/
theorem exists_isCFLAdmissible_pos :
    ∃ h r τ : ℝ, ∃ u₀ : EuclideanSpace ℝ (Fin 2) → ℝ,
      0 < dataConst 1 u₀ ∧
      IsBoundedHolderData 1 u₀ ∧
      IsCFLAdmissible (1 / 2) 3 2 1 1 u₀ 0 h r τ ∧
      IsSpaceSchemeSol (schemeWeightMid (d := 2) (1 / 2) 3 h r) 3 h τ 1 u₀ 0
        (spaceSchemeSol (schemeWeightMid (d := 2) (1 / 2) 3 h r) 3 h τ 1 u₀ 0) := by
  let u₀ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ max (-1) (min 1 (x 0))
  have hu₀_bd : BddAbove ((fun x ↦ |u₀ x|) '' Set.univ) :=
    ⟨1, by
      rintro _ ⟨x, _, rfl⟩
      dsimp [u₀]
      rw [abs_le]
      exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩⟩
  have hu₀_hw : HolderWith 1 (Real.toNNReal 1) u₀ := by
    rw [Real.toNNReal_one, holderWith_one, lipschitzWith_iff_dist_le_mul]
    intro x y; rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm]
    have hmin : |min (1 : ℝ) (x 0) - min 1 (y 0)| ≤ |x 0 - y 0| := by
      simpa using abs_min_sub_min_le_max (1 : ℝ) (x 0) 1 (y 0)
    have h1 : |u₀ x - u₀ y| ≤ |x 0 - y 0| := by
      simpa [u₀] using (abs_max_sub_max_le_max (-1 : ℝ) (min 1 (x 0)) (-1) (min 1 (y 0))).trans
        (by simpa using hmin)
    exact h1.trans (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) 0)
  have hu₀_data : IsBoundedHolderData 1 u₀ := isBoundedHolderData_iff.mpr ⟨hu₀_bd, 1, hu₀_hw⟩
  have hu₀_pos : 0 < dataConst 1 u₀ := by
    let x₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    have hx₁ : (0 : ℝ) < |u₀ x₁| := by
      have hval : u₀ x₁ = 1 := by simp [u₀, x₁]
      rw [hval]; norm_num
    exact hx₁.trans_le (hu₀_data.abs_le_dataConst x₁)
  let r : ℝ := Real.exp (-1)
  have hr0 : 0 < r := Real.exp_pos _
  let h : ℝ := r / 2
  have hr_lt1 : r < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hh_mem : h ∈ Set.Ioo (0 : ℝ) 1 := ⟨half_pos hr0, by dsimp [h]; linarith⟩
  have hhr : h ≤ (Real.sqrt (2 : ℕ) / 2) * r := by
    have h1 : (1 : ℝ) ≤ Real.sqrt (2 : ℕ) := by
      rw [Nat.cast_ofNat, ← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by norm_num)
    calc h = (1 / 2) * r := by dsimp [h]; ring
      _ ≤ (Real.sqrt (2 : ℕ) / 2) * r :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h1 (by norm_num)) hr0.le
  have hcb_pos : 0 < cflBound (1 / 2) 3 2 1 1 u₀ 0 r :=
    cflBound_pos (by norm_num) 2 1 (by norm_num) u₀ 0 ⟨hr0, le_rfl⟩
  let τ : ℝ := cflBound (1 / 2) 3 2 1 1 u₀ 0 r
  exact ⟨h, r, τ, u₀, hu₀_pos, hu₀_data,
    isCFLAdmissible_iff.mpr ⟨hh_mem, ⟨hr0, le_rfl⟩, hhr, hcb_pos, le_rfl⟩,
    isSpaceSchemeSol_spaceSchemeSol _ _ _ _ _ _ _⟩

/-- Negative witness: `IsCFLAdmissible` rejects `τ > cflBound` even when `h` and `r` satisfy the
spatial and near-`1` guards. -/
theorem exists_not_isCFLAdmissible_neg :
    ∃ h r τ : ℝ, h ∈ Set.Ioo (0 : ℝ) 1 ∧ r ∈ Set.Ioc (0 : ℝ) (Real.exp (-1)) ∧
      h ≤ (Real.sqrt (1 : ℕ) / 2) * r ∧ 0 < τ ∧
      ¬ IsCFLAdmissible (1 / 2) 3 1 (1 / 2) 1 (0 : EuclideanSpace ℝ (Fin 1) → ℝ) 0 h r τ := by
  let r : ℝ := Real.exp (-1)
  have hr0 : 0 < r := Real.exp_pos _
  have hr_lt1 : r < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  let h : ℝ := r / 2
  have hh_mem : h ∈ Set.Ioo (0 : ℝ) 1 := ⟨half_pos hr0, by dsimp [h]; linarith⟩
  have hhr : h ≤ (Real.sqrt (1 : ℕ) / 2) * r := by
    rw [Nat.cast_one, Real.sqrt_one]; dsimp [h]; linarith
  have hcb_pos : 0 < cflBound (1 / 2) 3 1 (1 / 2) 1 (0 : EuclideanSpace ℝ (Fin 1) → ℝ) 0 r :=
    cflBound_pos (by norm_num) 1 (1 / 2) (by norm_num) 0 0 ⟨hr0, le_rfl⟩
  let τ : ℝ := cflBound (1 / 2) 3 1 (1 / 2) 1 (0 : EuclideanSpace ℝ (Fin 1) → ℝ) 0 r + 1
  refine ⟨h, r, τ, hh_mem, ⟨hr0, le_rfl⟩, hhr, by positivity, ?_⟩
  intro hcfl; linarith [hcfl.tau_le]

/-- Negative witness: a perturbed function equal to `0` at `j = 0` and `1` at `j = 1` violates
`IsSpaceSchemeSol` for zero data `(u₀ = 0, f = 0)`. -/
theorem exists_not_isSpaceSchemeSol_neg :
    ∃ U : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ,
      ¬ IsSpaceSchemeSol (schemeWeightMid (d := 1) (1 / 2) 3 (1 / 4) (1 / 3))
        3 (1 / 4) (1 / 8) 1 0 0 U := by
  refine ⟨fun j _ ↦ if j = 0 then 0 else 1, ?_⟩
  intro hsol
  have hstep := (isSpaceSchemeSol_iff.mp hsol).2 0 0
  simp only [Fin.succ_zero_eq_one, Fin.castSucc_zero, one_ne_zero, ↓reduceIte,
    Pi.zero_apply] at hstep
  rw [discreteNonlocalOp_const, add_zero, mul_zero, zero_add] at hstep
  norm_num at hstep

/-- **Counterexample for Lemma 5.4 (`2023-03-04-OrdersMVP.tex:1521-1526`) without joint CFL:**
if `IsCFLAdmissible` is assumed only for `(u₀, f) = (0, 0)` (with `T = τ = cflBound ... 0 0 r`,
`N = 1`, `d = 1`, `s = 1/2`, `p = 3`, `a = 1`, `r = exp (-1)`, `h = r / 4`, `ω = schemeWeightMid`),
then for a sufficiently tall bounded Lipschitz tent `v₀ x = M * max 0 (1 - |x 0| / h)` (where
`M = 3 / (τ * ∑' β ≠ 0, ω β)` and `g = 0`), a single Euler step reverses sign with amplitude
`2 * M > M = supNorm (0 - v₀) + timeGridPoint τ 1 * supNorm (0 - 0)`, refuting continuous
dependence without joint CFL admissibility. -/
theorem not_spaceSchemeSol_sub_le_without_joint_cfl :
    ∃ (h r τ T : ℝ) (v₀ : EuclideanSpace ℝ (Fin 1) → ℝ),
      let ω := schemeWeightMid (d := 1) (1 / 2) 3 h r
      0 ≤ T ∧ timeGridPoint τ 1 ≤ T ∧
        IsSchemeWeightFamily (1 / 2) 3 h r ω ∧
        IsBoundedHolderData (1 : ℝ) (0 : EuclideanSpace ℝ (Fin 1) → ℝ) ∧
        IsBoundedHolderData (1 : ℝ) v₀ ∧
        IsCFLAdmissible (1 / 2) 3 1 1 T 0 0 h r τ ∧
        supNorm ((0 : EuclideanSpace ℝ (Fin 1) → ℝ) - v₀) +
          timeGridPoint τ 1 * supNorm ((0 : EuclideanSpace ℝ (Fin 1) → ℝ) - 0) <
          |spaceSchemeSol ω 3 h τ 1 0 0 1 0 - spaceSchemeSol ω 3 h τ 1 v₀ 0 1 0| := by
  let r : ℝ := Real.exp (-1)
  have hr_pos : 0 < r := Real.exp_pos _
  have hr_lt1 : r < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  let h : ℝ := r / 4
  have hh_pos : 0 < h := by positivity
  have hh_mem : h ∈ Set.Ioo (0 : ℝ) 1 := ⟨hh_pos, by dsimp [h]; linarith⟩
  have hr_mem : r ∈ Set.Ioc (0 : ℝ) (Real.exp (-1)) := ⟨hr_pos, le_rfl⟩
  have hhr : h ≤ (Real.sqrt (1 : ℕ) / 2) * r := by
    rw [Nat.cast_one, Real.sqrt_one]; dsimp [h]; linarith
  let τ : ℝ := cflBound (1 / 2) 3 1 1 0 0 0 r
  have hτ_pos : 0 < τ := cflBound_pos (by norm_num) 1 1 le_rfl 0 0 hr_mem
  let T : ℝ := τ
  have hcfl_eq : cflBound (1 / 2) 3 1 1 T 0 0 r = τ := by
    dsimp [τ]; rw [cflBound_def, cflBound_def, cflConst_def, cflConst_def]
    simp [dataConst_zero_eq]
  have hcfl_u : IsCFLAdmissible (1 / 2) 3 1 1 T 0 0 h r τ :=
    isCFLAdmissible_iff.mpr ⟨hh_mem, hr_mem, hhr, hτ_pos, hcfl_eq.symm.le⟩
  have hT1 : timeGridPoint τ 1 ≤ T := by simp [T, timeGridPoint_def]
  let ω := schemeWeightMid (d := 1) (1 / 2) 3 h r
  have hω : IsSchemeWeightFamily (d := 1) (1 / 2) 3 h r ω :=
    isSchemeWeightFamily_mid (1 / 2) 3 h r
  have hω_nn : ∀ β : {β : Fin 1 → ℤ // β ≠ 0}, 0 ≤ ω β.1 :=
    fun β ↦ hω.nonneg (by norm_num) (by norm_num) hh_pos.le hr_pos β.2
  have hω_sum : Summable fun β : {β : Fin 1 → ℤ // β ≠ 0} ↦ ω β.1 :=
    hω.summable (le_refl 1) (by norm_num) (by norm_num) (by norm_num) hh_pos hr_pos
  let W : ℝ := ∑' β : {β : Fin 1 → ℤ // β ≠ 0}, ω β.1
  have hW_pos : 0 < W := by
    let β₁ : {β : Fin 1 → ℤ // β ≠ 0} :=
      ⟨fun _ ↦ 1, fun h0 ↦ one_ne_zero (congrFun h0 0)⟩
    have hω₁_pos : 0 < ω β₁.1 := by
      have hnorm : 0 < ‖gridPoint h β₁.1‖ :=
        hh_pos.trans_le (le_norm_gridPoint_of_ne_zero hh_pos.le β₁.2)
      dsimp [ω, β₁]
      rw [schemeWeightMid_def]
      split_ifs with h0 hball
      · exfalso; exact absurd (congrFun h0 0) one_ne_zero
      · have h1s : (0 : ℝ) < 1 - 1 / 2 := by norm_num
        positivity
      · rw [tailWeightMid_def]; positivity
    exact hω₁_pos.trans_le (hω_sum.le_tsum β₁ (fun β _ ↦ hω_nn β))
  let M : ℝ := 3 / (τ * W)
  have hM_pos : 0 < M := by positivity
  let v₀ : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ M * max 0 (1 - |x 0| / h)
  have hv₀_0 : v₀ 0 = M := by simp [v₀]
  have hv₀_range : ∀ x, 0 ≤ v₀ x ∧ v₀ x ≤ M := fun x ↦ by
    dsimp [v₀]
    refine ⟨mul_nonneg hM_pos.le (le_max_left _ _), mul_le_of_le_one_right hM_pos.le ?_⟩
    exact max_le zero_le_one (sub_le_self 1 (div_nonneg (abs_nonneg _) hh_pos.le))
  have hv₀_bdd : BddAbove ((fun x ↦ |v₀ x|) '' Set.univ) :=
    ⟨M, by
      rintro _ ⟨x, _, rfl⟩; dsimp only; rw [abs_of_nonneg (hv₀_range x).1]; exact (hv₀_range x).2⟩
  have hv₀_hw : HolderWith (M / h).toNNReal (Real.toNNReal 1) v₀ := by
    rw [Real.toNNReal_one, holderWith_one, lipschitzWith_iff_dist_le_mul]
    intro x y
    rw [Real.coe_toNNReal _ (by positivity), Real.dist_eq, dist_eq_norm]
    have h1 : |max (0 : ℝ) (1 - |x 0| / h) - max 0 (1 - |y 0| / h)| ≤ |x 0 - y 0| / h := by
      have hm := abs_max_sub_max_le_max (0 : ℝ) (1 - |x 0| / h) 0 (1 - |y 0| / h)
      have hmax : max |0 - 0| |(1 - |x 0| / h) - (1 - |y 0| / h)| =
          |(1 - |x 0| / h) - (1 - |y 0| / h)| := by
        rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)]
      rw [hmax, show (1 - |x 0| / h) - (1 - |y 0| / h) = (|y 0| - |x 0|) / h by ring,
        abs_div, abs_of_pos hh_pos, abs_sub_comm (|y 0|) (|x 0|)] at hm
      exact hm.trans (div_le_div_of_nonneg_right (abs_abs_sub_abs_le_abs_sub _ _) hh_pos.le)
    have h2 : |v₀ x - v₀ y| ≤ (M / h) * |x 0 - y 0| := by
      rw [show v₀ x - v₀ y = M * (max 0 (1 - |x 0| / h) - max 0 (1 - |y 0| / h)) by
        dsimp [v₀]; ring, abs_mul, abs_of_pos hM_pos]
      exact (mul_le_mul_of_nonneg_left h1 hM_pos.le).trans_eq (by ring)
    exact h2.trans (mul_le_mul_of_nonneg_left
      (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) 0) (by positivity))
  have hv₀_data : IsBoundedHolderData (1 : ℝ) v₀ :=
    isBoundedHolderData_iff.mpr ⟨hv₀_bdd, (M / h).toNNReal, hv₀_hw⟩
  have hzero_data : IsBoundedHolderData (1 : ℝ) (0 : EuclideanSpace ℝ (Fin 1) → ℝ) :=
    isBoundedHolderData_const 1 0
  have hv₀_grid : ∀ β : {β : Fin 1 → ℤ // β ≠ 0}, v₀ (0 + gridPoint h β.1) = 0 := by
    intro β
    have hne : β.1 0 ≠ 0 := fun h0 ↦ β.2 (funext fun i ↦ by fin_cases i; exact h0)
    have habs_real : (1 : ℝ) ≤ |(β.1 0 : ℝ)| := by exact_mod_cast Int.one_le_abs hne
    have hge_h : h ≤ |gridPoint h β.1 0| := by
      simp only [gridPoint_apply, abs_mul, abs_of_pos hh_pos]
      exact le_mul_of_one_le_right hh_pos.le habs_real
    have hdiv : 1 ≤ |(0 + gridPoint h β.1) 0| / h := by
      rw [zero_add, one_le_div hh_pos]; exact hge_h
    change M * max 0 (1 - |(0 + gridPoint h β.1) 0| / h) = 0
    rw [max_eq_left (by linarith [hdiv]), mul_zero]
  have hop_v0 : discreteNonlocalOp ω 3 h v₀ 0 = -(M ^ 2) * W := by
    rw [discreteNonlocalOp_def]
    have hterm : (fun β : {β : Fin 1 → ℤ // β ≠ 0} ↦
        pLaplaceVec 3 (v₀ (0 + gridPoint h β.1) - v₀ 0) * ω β.1) =
        fun β ↦ -(M ^ 2) * ω β.1 := by
      ext β
      rw [hv₀_grid β, hv₀_0, zero_sub, pLaplaceVec_real_eq, abs_neg, abs_of_pos hM_pos,
        show (3 : ℝ) - 2 = 1 by norm_num, Real.rpow_one]
      ring
    rw [hterm, tsum_mul_left]
  have hU0 : spaceSchemeSol ω 3 h τ 1 0 0 1 0 = 0 := by
    have hsucc := spaceSchemeSol_succ ω 3 h τ 1 0 0 0 0
    have hfn : spaceSchemeSol ω 3 h τ 1 0 0 0 = 0 := funext (spaceSchemeSol_zero _ _ _ _ _ _ _)
    have hconst : discreteNonlocalOp ω 3 h (0 : EuclideanSpace ℝ (Fin 1) → ℝ) 0 = 0 :=
      discreteNonlocalOp_const ω 3 h 0 0
    rw [show (Fin.castSucc (0 : Fin 1) : Fin 2) = 0 from rfl,
      show (Fin.succ (0 : Fin 1) : Fin 2) = 1 from rfl, hfn, hconst] at hsucc
    simpa using hsucc
  have hV0 : spaceSchemeSol ω 3 h τ 1 v₀ 0 1 0 = -2 * M := by
    have hsucc := spaceSchemeSol_succ ω 3 h τ 1 v₀ 0 0 0
    have hfn : spaceSchemeSol ω 3 h τ 1 v₀ 0 0 = v₀ := funext (spaceSchemeSol_zero _ _ _ _ _ _ _)
    rw [show (Fin.castSucc (0 : Fin 1) : Fin 2) = 0 from rfl,
      show (Fin.succ (0 : Fin 1) : Fin 2) = 1 from rfl, hfn, hv₀_0, hop_v0] at hsucc
    simp only [Pi.zero_apply, add_zero] at hsucc
    have hmul : τ * (-(M ^ 2) * W) = -3 * M := by dsimp [M]; field_simp [hτ_pos.ne', hW_pos.ne']
    linarith
  have hsup_uv : supNorm ((0 : EuclideanSpace ℝ (Fin 1) → ℝ) - v₀) ≤ M := by
    rw [supNorm_def]; exact ciSup_le fun x ↦ by
      simp only [Pi.sub_apply, Pi.zero_apply, zero_sub, abs_neg, abs_of_nonneg (hv₀_range x).1]
      exact (hv₀_range x).2
  refine ⟨h, r, τ, T, v₀, hτ_pos.le, hT1, hω, hzero_data, hv₀_data, hcfl_u, ?_⟩
  rw [sub_self, supNorm_zero_eq, mul_zero, add_zero, hU0, hV0, show |(0 : ℝ) - -2 * M| = 2 * M by
    rw [show (0 : ℝ) - -2 * M = 2 * M by ring, abs_of_pos (by positivity)]]
  linarith

end RegularityWitnesses
end Papers.arxiv_2303_02502
end
end
