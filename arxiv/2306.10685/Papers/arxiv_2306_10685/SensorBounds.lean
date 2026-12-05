module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dixi Wang, Cheng Yu, "Learning operators
   for identifying weak solutions to the Navier-Stokes equations", arXiv:2306.10685,
   https://arxiv.org/abs/2306.10685. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Approximation.BarronRidge
public import PaperLib.NumericalAnalysis.Approximation.TrilinearGrid
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2306_10685.Defs

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Topology.Instances.AddCircle.Defs

/-!
# Sensor-Grid Bounds and Depth-2 ReLU Approximation (`arXiv:2306.10685`, Section 4)

This module formalizes Theorem 2.9 (`thm:low bound`, `lop83.tex:796-816`) and Section 4
(`sec:data`, `lop83.tex:1272-1353`) of Dixi Wang and Cheng Yu, *"Learning operators for
identifying weak solutions to the Navier-Stokes equations"* (`arXiv:2306.10685`), under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Non-polynomiality of ReLU and depth-2 ReLU networks with hidden bias**:
   `not_exists_polynomial_eq_relu`, `depth2ReluNet` ($a \mapsto W_2 \sigma(W_1 a + b_1) + b_2$),
   and universal approximation `exists_depth2ReluNet_approx_of_isCompact` on compact subsets of
   $\mathbb{R}^{d_H}$.
2. **3D uniform sensor grid on $[-\pi, \pi]^3$ and trilinear Stokes-basis interpolation**:
   `sensorGridNode`, `stokesBasisLift3D`, `trilinearBasisInterp`, `trilinearBasisErr` with
   explicit $O(m^{-2})$ decay `exists_trilinear_basis_error_bound`, and the projected
   sensor-interpolated initial field `sensorInterpInitH` satisfying `continuous_sensorInterpInitH`
   and `norm_decoderH_sub_sensorInterpInitH_le`.
3. **General Section 4 / Theorem 2.9 sensor-approximation theorem**:
   `exists_dY_pos_projY_sub_lt_of_isCompact`, `exists_sensor_depth2_approx_of_lipschitz`, and
   `exists_sensor_resolution_and_depth2_approx_of_lipschitz`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal InnerProductSpace NNReal Real UnitAddTorus

namespace Papers.arxiv_2306_10685

/-! ### 1. Non-Polynomiality of ReLU and Depth-2 ReLU Networks with Hidden Bias -/

section Depth2ReluNet

/-- `Real.relu` is not equal to any real polynomial function on `ℝ`. -/
theorem not_exists_polynomial_eq_relu :
    ¬ ∃ p : Polynomial ℝ, ∀ x : ℝ, Polynomial.eval x p = Real.relu x := by
  rintro ⟨p, hp⟩
  have hinf : Set.Infinite {x : ℝ | Polynomial.IsRoot p x} := by
    refine Set.Infinite.mono (s := Set.range fun n : ℕ ↦ -(n : ℝ)) ?_ ?_
    · rintro _ ⟨n, rfl⟩
      change Polynomial.eval (-(n : ℝ)) p = 0
      rw [hp, Real.relu_of_nonpos (neg_nonpos.mpr (Nat.cast_nonneg n))]
    · exact Set.infinite_range_of_injective fun a b hab ↦
        Nat.cast_injective (neg_injective hab)
  have hp0 : p = 0 := Polynomial.eq_zero_of_infinite_isRoot p hinf
  have h1 := hp 1
  rw [hp0, Polynomial.eval_zero, Real.relu_of_nonneg zero_le_one] at h1
  exact zero_ne_one h1

/-- Depth-2 (one-hidden-layer) ReLU neural network `a ↦ W₂ σ(W₁ a + b₁) + b₂`
(`lop83.tex:809-815, 1329-1332`, repaired with hidden bias `b₁ : Fin k → ℝ` inside the
activation). -/
def depth2ReluNet (dH dY k : ℕ) (W₁ : Matrix (Fin k) (Fin dH) ℝ) (b₁ : Fin k → ℝ)
    (W₂ : Matrix (Fin dY) (Fin k) ℝ) (b₂ : EuclideanSpace ℝ (Fin dY))
    (a : EuclideanSpace ℝ (Fin dH)) : EuclideanSpace ℝ (Fin dY) :=
  WithLp.toLp 2 fun j ↦
    (∑ r : Fin k, W₂ j r * Real.relu ((∑ l : Fin dH, W₁ r l * a l) + b₁ r)) + b₂ j

/-- Definitional unfolding of `depth2ReluNet`. -/
theorem depth2ReluNet_def (dH dY k : ℕ) (W₁ : Matrix (Fin k) (Fin dH) ℝ) (b₁ : Fin k → ℝ)
    (W₂ : Matrix (Fin dY) (Fin k) ℝ) (b₂ : EuclideanSpace ℝ (Fin dY))
    (a : EuclideanSpace ℝ (Fin dH)) :
    depth2ReluNet dH dY k W₁ b₁ W₂ b₂ a =
      WithLp.toLp 2 fun j ↦
        (∑ r : Fin k, W₂ j r * Real.relu ((∑ l : Fin dH, W₁ r l * a l) + b₁ r)) + b₂ j := by
  rfl

/-- Coordinate evaluation of `depth2ReluNet`. -/
@[simp, grind =]
theorem depth2ReluNet_apply (dH dY k : ℕ) (W₁ : Matrix (Fin k) (Fin dH) ℝ) (b₁ : Fin k → ℝ)
    (W₂ : Matrix (Fin dY) (Fin k) ℝ) (b₂ : EuclideanSpace ℝ (Fin dY))
    (a : EuclideanSpace ℝ (Fin dH)) (j : Fin dY) :
    depth2ReluNet dH dY k W₁ b₁ W₂ b₂ a j =
      (∑ r : Fin k, W₂ j r * Real.relu ((∑ l : Fin dH, W₁ r l * a l) + b₁ r)) + b₂ j := by
  rfl

/-- Continuity of `depth2ReluNet dH dY k W₁ b₁ W₂ b₂`. -/
theorem continuous_depth2ReluNet (dH dY k : ℕ) (W₁ : Matrix (Fin k) (Fin dH) ℝ) (b₁ : Fin k → ℝ)
    (W₂ : Matrix (Fin dY) (Fin k) ℝ) (b₂ : EuclideanSpace ℝ (Fin dY)) :
    Continuous (depth2ReluNet dH dY k W₁ b₁ W₂ b₂) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦ ?_)
  have hsum : Continuous fun a : EuclideanSpace ℝ (Fin dH) ↦
      ∑ r : Fin k, W₂ j r * Real.relu ((∑ l : Fin dH, W₁ r l * a l) + b₁ r) := by
    refine continuous_finsetSum Finset.univ fun r _ ↦ continuous_const.mul ?_
    refine Real.continuous_relu.comp ((continuous_finsetSum Finset.univ fun l _ ↦ ?_).add
      continuous_const)
    exact continuous_const.mul (PiLp.continuous_apply 2 _ l)
  exact hsum.add continuous_const

/-- Multi-output universal approximation theorem on compact sets for depth-2 ReLU networks with
hidden bias (`W₂ σ(W₁ a + b₁) + b₂`). -/
theorem exists_depth2ReluNet_approx_of_isCompact {dH dY : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin dH))} (hK : IsCompact K)
    {φ : EuclideanSpace ℝ (Fin dH) → EuclideanSpace ℝ (Fin dY)} (hφ : ContinuousOn φ K)
    {η : ℝ} (hη : 0 < η) :
    ∃ (k : ℕ), 0 < k ∧ ∃ (W₁ : Matrix (Fin k) (Fin dH) ℝ) (b₁ : Fin k → ℝ)
      (W₂ : Matrix (Fin dY) (Fin k) ℝ) (b₂ : EuclideanSpace ℝ (Fin dY)),
      ∀ a ∈ K, ‖φ a - depth2ReluNet dH dY k W₁ b₁ W₂ b₂ a‖ < η := by
  classical
  let δ : ℝ := η / (Real.sqrt (dY : ℝ) + 1)
  have hden : 0 < Real.sqrt (dY : ℝ) + 1 := by positivity
  have hδ : 0 < δ := div_pos hη hden
  have hcoord : ∀ j : Fin dY,
      ∃ (N : ℕ) (c : Fin N → ℝ) (w : Fin N → EuclideanSpace ℝ (Fin dH))
        (b : Fin N → ℝ) (bias : ℝ),
        ∀ a ∈ K, |(φ a) j - Real.reluRidgeNet c w b bias a| < δ := fun j ↦
    Real.exists_reluRidgeNet_euclidean_abs_sub_lt_of_isCompact hK
      ((PiLp.continuous_apply 2 _ j).comp_continuousOn hφ) hδ
  choose N c w b bias happrox using hcoord
  let ι₀ := Σ j : Fin dY, Fin (N j)
  let ι := Option ι₀
  let k : ℕ := Fintype.card ι
  have hk_pos : 0 < k := Fintype.card_pos_iff.2 ⟨none⟩
  let e : Fin k ≃ ι := (Fintype.equivFin ι).symm
  let W₁ : Matrix (Fin k) (Fin dH) ℝ := fun r l ↦
    match e r with | none => 0 | some p => (w p.1 p.2) l
  let b₁ : Fin k → ℝ := fun r ↦
    match e r with | none => 0 | some p => b p.1 p.2
  let W₂ : Matrix (Fin dY) (Fin k) ℝ := fun j r ↦
    match e r with | none => 0 | some p => if p.1 = j then c p.1 p.2 else 0
  let b₂ : EuclideanSpace ℝ (Fin dY) := WithLp.toLp 2 bias
  refine ⟨k, hk_pos, W₁, b₁, W₂, b₂, fun a ha ↦ ?_⟩
  have heval (j : Fin dY) :
      depth2ReluNet dH dY k W₁ b₁ W₂ b₂ a j =
        Real.reluRidgeNet (c j) (w j) (b j) (bias j) a := by
    rw [depth2ReluNet_apply, Real.reluRidgeNet_def, add_comm]
    change bias j + ∑ r : Fin k, W₂ j r * Real.relu ((∑ l : Fin dH, W₁ r l * a l) + b₁ r) = _
    congr 1
    let g : ι → ℝ := fun o ↦
      match o with
      | none => 0
      | some p => (if p.1 = j then c p.1 p.2 else 0) * Real.relu (⟪w p.1 p.2, a⟫_ℝ + b p.1 p.2)
    have hterm (r : Fin k) :
        W₂ j r * Real.relu ((∑ l : Fin dH, W₁ r l * a l) + b₁ r) = g (e r) := by
      cases h : e r with
      | none => simp [W₂, h, g]
      | some p =>
        have hinner : (∑ l : Fin dH, (w p.1 p.2) l * a l) = ⟪w p.1 p.2, a⟫_ℝ := by
          rw [PiLp.inner_apply]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          simp only [RCLike.inner_apply, conj_trivial, mul_comm]
        simp only [W₁, b₁, W₂, g, h, hinner]
    simp_rw [hterm]
    calc ∑ r : Fin k, g (e r)
        = ∑ o : ι, g o := Fintype.sum_equiv e _ _ fun _ ↦ rfl
      _ = g none + ∑ p : ι₀, g (some p) := Fintype.sum_option g
      _ = ∑ p : ι₀, (if p.1 = j then c p.1 p.2 else 0) *
            Real.relu (⟪w p.1 p.2, a⟫_ℝ + b p.1 p.2) := by simp [g]
      _ = ∑ j' : Fin dY, ∑ i : Fin (N j'), (if j' = j then c j' i else 0) *
            Real.relu (⟪w j' i, a⟫_ℝ + b j' i) := Fintype.sum_sigma _
      _ = ∑ j' : Fin dY, if j' = j then
            ∑ i : Fin (N j'), c j' i * Real.relu (⟪w j' i, a⟫_ℝ + b j' i) else 0 := by
          refine Finset.sum_congr rfl fun j' _ ↦ ?_
          by_cases hjj' : j' = j <;> simp [hjj']
      _ = ∑ i : Fin (N j), c j i * Real.relu (⟪w j i, a⟫_ℝ + b j i) := by
          simp
  have hsq : ‖φ a - depth2ReluNet dH dY k W₁ b₁ W₂ b₂ a‖ ^ 2 ≤ (dY : ℝ) * δ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    calc ∑ j : Fin dY, ‖(φ a - depth2ReluNet dH dY k W₁ b₁ W₂ b₂ a) j‖ ^ 2
        ≤ ∑ _j : Fin dY, δ ^ 2 := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [PiLp.sub_apply, heval j, Real.norm_eq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (happrox j a ha).le 2
      _ = (dY : ℝ) * δ ^ 2 := by simp
  have hle : ‖φ a - depth2ReluNet dH dY k W₁ b₁ W₂ b₂ a‖ ≤ Real.sqrt (dY : ℝ) * δ := by
    have h1 := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (Nat.cast_nonneg dY),
      Real.sqrt_sq hδ.le] at h1
    exact h1
  calc ‖φ a - depth2ReluNet dH dY k W₁ b₁ W₂ b₂ a‖
      ≤ Real.sqrt (dY : ℝ) * δ := hle
    _ < (Real.sqrt (dY : ℝ) + 1) * δ := by nlinarith
    _ = η := mul_div_cancel₀ η hden.ne'

end Depth2ReluNet

/-! ### 2. 3D Uniform Sensor Grid, Trilinear Basis Interpolation, and Lifted Initial Field -/

section SensorGridInterpolation

/-- Uniform 3D sensor grid node on `[-π, π]^3` indexed by `α : Fin 3 → Fin (m + 1)`
(`lop83.tex:797, 1290`). -/
def sensorGridNode (m : ℕ) (α : Fin 3 → Fin (m + 1)) : Fin 3 → ℝ :=
  NumericalAnalysis.tensorGridNode (-Real.pi) Real.pi m α

/-- Definitional unfolding of `sensorGridNode`. -/
theorem sensorGridNode_def (m : ℕ) (α : Fin 3 → Fin (m + 1)) :
    sensorGridNode m α = NumericalAnalysis.tensorGridNode (-Real.pi) Real.pi m α := by rfl

/-- Coordinate evaluation of `sensorGridNode`. -/
@[simp, grind =]
theorem sensorGridNode_apply (m : ℕ) (α : Fin 3 → Fin (m + 1)) (r : Fin 3) :
    sensorGridNode m α r = Real.gridKnot (-Real.pi) Real.pi m (α r) := by
  rw [sensorGridNode_def, NumericalAnalysis.tensorGridNode_apply]

/-- Every sensor grid node lies in `[-π, π]^3` when `1 ≤ m`. -/
theorem sensorGridNode_mem_box {m : ℕ} (hm : 1 ≤ m) (α : Fin 3 → Fin (m + 1)) :
    sensorGridNode m α ∈ NumericalAnalysis.box 3 (-Real.pi) Real.pi :=
  NumericalAnalysis.tensorGridNode_mem_box (by linarith [Real.pi_pos]) hm α

/-- Physical-space $2\pi$-periodic $C^\infty$ representative on $\mathbb{R}^3$ of the `i`-th 3D
Stokes eigenmode (`lop83.tex:797, 1290`). -/
def stokesBasisLift3D (i : ℕ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  UnitAddTorus.stokesEigenbasisSmoothRep 3 (by norm_num) (2 * Real.pi) i
    (UnitAddTorus.toScaledTorus 3 (2 * Real.pi) x)

/-- Definitional unfolding of `stokesBasisLift3D`. -/
theorem stokesBasisLift3D_def (i : ℕ) (x : Fin 3 → ℝ) :
    stokesBasisLift3D i x =
      UnitAddTorus.stokesEigenbasisSmoothRep 3 (by norm_num) (2 * Real.pi) i
        (UnitAddTorus.toScaledTorus 3 (2 * Real.pi) x) := by rfl

/-- Coordinate evaluation of `stokesBasisLift3D`. -/
@[simp, grind =]
theorem stokesBasisLift3D_apply (i : ℕ) (x : Fin 3 → ℝ) (r : Fin 3) :
    stokesBasisLift3D i x r =
      UnitAddTorus.stokesEigenbasisSmoothRep 3 (by norm_num) (2 * Real.pi) i
        (UnitAddTorus.toScaledTorus 3 (2 * Real.pi) x) r := by rfl

/-- Every lifted 3D Stokes eigenmode `stokesBasisLift3D i` is $C^\infty$ on $\mathbb{R}^3$. -/
theorem contDiff_stokesBasisLift3D (i : ℕ) : ContDiff ℝ ∞ (stokesBasisLift3D i) := by
  rw [contDiff_pi]
  intro r
  exact (UnitAddTorus.isSmoothPeriodicTorus_iff 3 (2 * Real.pi) _).1
    (UnitAddTorus.isSmoothPeriodicTorus_stokesEigenbasisSmoothRep 3 (by norm_num)
      Real.two_pi_pos.ne' i r)

/-- Trilinear interpolation $\mathbf{w}_i^m$ of the `i`-th 3D Stokes eigenmode on the uniform
`(m + 1)^3` sensor grid over `[-π, π]^3` (`lop83.tex:797, 1290`). -/
def trilinearBasisInterp (D m : ℕ) (i : Fin D) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  NumericalAnalysis.trilinearGridInterp (-Real.pi) Real.pi m (stokesBasisLift3D i.1) x

/-- Definitional unfolding of `trilinearBasisInterp`. -/
theorem trilinearBasisInterp_def (D m : ℕ) (i : Fin D) (x : Fin 3 → ℝ) :
    trilinearBasisInterp D m i x =
      NumericalAnalysis.trilinearGridInterp (-Real.pi) Real.pi m (stokesBasisLift3D i.1) x := by
  rfl

/-- Exact nodal agreement of `trilinearBasisInterp` at every sensor grid node when `1 ≤ m`. -/
theorem trilinearBasisInterp_apply_sensorGridNode (D : ℕ) {m : ℕ} (hm : 1 ≤ m) (i : Fin D)
    (α : Fin 3 → Fin (m + 1)) :
    trilinearBasisInterp D m i (sensorGridNode m α) = stokesBasisLift3D i.1 (sensorGridNode m α) :=
  NumericalAnalysis.trilinearGridInterp_tensorGridNode (by linarith [Real.pi_pos]) hm
    (stokesBasisLift3D i.1) α

/-- Continuity of `trilinearBasisInterp D m i` on `ℝ^3`. -/
theorem continuous_trilinearBasisInterp (D m : ℕ) (i : Fin D) :
    Continuous (trilinearBasisInterp D m i) := by
  rw [show trilinearBasisInterp D m i =
      NumericalAnalysis.trilinearGridInterp (-Real.pi) Real.pi m (stokesBasisLift3D i.1) from
    funext (trilinearBasisInterp_def D m i)]
  exact NumericalAnalysis.continuous_trilinearGridInterp (-Real.pi) Real.pi m _

/-- Uniform trilinear basis interpolation error $\kappa(D, m)$ on $[-\pi, \pi]^3$
(`lop83.tex:800, 1294`). -/
def trilinearBasisErr (D m : ℕ) : ℝ :=
  sSup {r : ℝ | ∃ i : Fin D, ∃ x ∈ NumericalAnalysis.box 3 (-Real.pi) Real.pi,
    r = ‖stokesBasisLift3D i.1 x - trilinearBasisInterp D m i x‖}

/-- Definitional unfolding of `trilinearBasisErr`. -/
theorem trilinearBasisErr_def (D m : ℕ) :
    trilinearBasisErr D m =
      sSup {r : ℝ | ∃ i : Fin D, ∃ x ∈ NumericalAnalysis.box 3 (-Real.pi) Real.pi,
        r = ‖stokesBasisLift3D i.1 x - trilinearBasisInterp D m i x‖} := by rfl

private lemma bddAbove_trilinearBasisErrSet (D m : ℕ) :
    BddAbove {r : ℝ | ∃ i : Fin D, ∃ x ∈ NumericalAnalysis.box 3 (-Real.pi) Real.pi,
      r = ‖stokesBasisLift3D i.1 x - trilinearBasisInterp D m i x‖} := by
  have hcomp : IsCompact (NumericalAnalysis.box 3 (-Real.pi) Real.pi) :=
    NumericalAnalysis.isCompact_box 3 (-Real.pi) Real.pi
  have hbd_i : ∀ i : Fin D, ∃ M : ℝ, 0 ≤ M ∧
      ∀ x ∈ NumericalAnalysis.box 3 (-Real.pi) Real.pi,
        ‖stokesBasisLift3D i.1 x - trilinearBasisInterp D m i x‖ ≤ M := fun i ↦ by
    have hcont : Continuous fun x : Fin 3 → ℝ ↦
        ‖stokesBasisLift3D i.1 x - trilinearBasisInterp D m i x‖ :=
      ((contDiff_stokesBasisLift3D i.1).continuous.sub
        (continuous_trilinearBasisInterp D m i)).norm
    obtain ⟨M, hM⟩ := (hcomp.image hcont).isBounded.subset_closedBall (0 : ℝ)
    refine ⟨max M 0, le_max_right M 0, fun x hx ↦ ?_⟩
    have hmem := hM ⟨x, hx, rfl⟩
    rw [mem_closedBall, dist_zero_right, Real.norm_of_nonneg (norm_nonneg _)] at hmem
    exact hmem.trans (le_max_left M 0)
  choose M hM0 hM using hbd_i
  refine ⟨∑ i : Fin D, M i, ?_⟩
  rintro r ⟨i, x, hx, rfl⟩
  exact (hM i x hx).trans (Finset.single_le_sum (fun j _ ↦ hM0 j) (Finset.mem_univ i))

/-- Nonnegativity of `trilinearBasisErr D m`. -/
theorem trilinearBasisErr_nonneg (D m : ℕ) : 0 ≤ trilinearBasisErr D m := by
  rw [trilinearBasisErr_def]
  rcases Nat.eq_zero_or_pos D with rfl | hD
  · have hemp : {r : ℝ | ∃ i : Fin 0, ∃ x ∈ NumericalAnalysis.box 3 (-Real.pi) Real.pi,
        r = ‖stokesBasisLift3D i.1 x - trilinearBasisInterp 0 m i x‖} = ∅ := by
      ext r; simp
    rw [hemp, Real.sSup_empty]
  · have hbox0 : (0 : Fin 3 → ℝ) ∈ NumericalAnalysis.box 3 (-Real.pi) Real.pi :=
      NumericalAnalysis.mem_box_iff.2 fun _ ↦
        ⟨by simp only [Pi.zero_apply]; linarith [Real.pi_pos],
         by simp only [Pi.zero_apply]; exact Real.pi_pos.le⟩
    exact (norm_nonneg _).trans
      (le_csSup (bddAbove_trilinearBasisErrSet D m) ⟨⟨0, hD⟩, 0, hbox0, rfl⟩)

/-- Pointwise uniform error bound on `[-π, π]^3` in terms of `trilinearBasisErr D m`. -/
theorem norm_stokesBasisLift3D_sub_trilinearBasisInterp_le (D m : ℕ) (i : Fin D)
    {x : Fin 3 → ℝ} (hx : x ∈ NumericalAnalysis.box 3 (-Real.pi) Real.pi) :
    ‖stokesBasisLift3D i.1 x - trilinearBasisInterp D m i x‖ ≤ trilinearBasisErr D m := by
  rw [trilinearBasisErr_def]
  exact le_csSup (bddAbove_trilinearBasisErrSet D m) ⟨i, x, hx, rfl⟩

/-- Explicit $O(m^{-2})$ decay of `trilinearBasisErr D m` for all `m ≥ 1`. -/
theorem exists_trilinearBasisErr_le_div_sq (D : ℕ) :
    ∃ C_D : ℝ, 0 ≤ C_D ∧ ∀ {m : ℕ}, 1 ≤ m → trilinearBasisErr D m ≤ C_D / (m : ℝ) ^ 2 := by
  have hmode : ∀ i : Fin D, ∃ C : ℝ, 0 ≤ C ∧ ∀ {m : ℕ}, 1 ≤ m →
      ∀ x ∈ NumericalAnalysis.box 3 (-Real.pi) Real.pi,
        ‖stokesBasisLift3D i.1 x - trilinearBasisInterp D m i x‖ ≤ C / (m : ℝ) ^ 2 := fun i ↦
    NumericalAnalysis.exists_bound_norm_sub_trilinearGridInterp_neg_pi_pi
      ((contDiff_stokesBasisLift3D i.1).of_le (by simp))
  choose C hC0 hC using hmode
  refine ⟨∑ i : Fin D, C i, Finset.sum_nonneg fun i _ ↦ hC0 i, fun {m} hm ↦ ?_⟩
  rw [trilinearBasisErr_def]
  rcases Nat.eq_zero_or_pos D with rfl | hD
  · have hemp : {r : ℝ | ∃ i : Fin 0, ∃ x ∈ NumericalAnalysis.box 3 (-Real.pi) Real.pi,
        r = ‖stokesBasisLift3D i.1 x - trilinearBasisInterp 0 m i x‖} = ∅ := by
      ext r; simp
    rw [hemp, Real.sSup_empty]
    positivity
  · have hbox0 : (0 : Fin 3 → ℝ) ∈ NumericalAnalysis.box 3 (-Real.pi) Real.pi :=
      NumericalAnalysis.mem_box_iff.2 fun _ ↦
        ⟨by simp only [Pi.zero_apply]; linarith [Real.pi_pos],
         by simp only [Pi.zero_apply]; exact Real.pi_pos.le⟩
    refine csSup_le ⟨_, ⟨⟨0, hD⟩, 0, hbox0, rfl⟩⟩ ?_
    rintro r ⟨i, x, hx, rfl⟩
    have hCi : C i ≤ ∑ j : Fin D, C j :=
      Finset.single_le_sum (fun j _ ↦ hC0 j) (Finset.mem_univ i)
    exact (hC i hm x hx).trans (div_le_div_of_nonneg_right hCi (sq_nonneg (m : ℝ)))

/-- Vanishing of `trilinearBasisErr D m` as `m → ∞`. -/
theorem tendsto_trilinearBasisErr (D : ℕ) :
    Tendsto (trilinearBasisErr D) atTop (𝓝 0) := by
  obtain ⟨C_D, hC0, hC⟩ := exists_trilinearBasisErr_le_div_sq D
  refine squeeze_zero' (Eventually.of_forall fun m ↦ trilinearBasisErr_nonneg D m)
    (eventually_atTop.2 ⟨1, fun m hm ↦ hC hm⟩) ?_
  have hinv : Tendsto (fun m : ℕ ↦ ((m : ℝ) ^ 2)⁻¹) atTop (𝓝 0) :=
    (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop
      |>.inv_tendsto_atTop
  simpa [div_eq_mul_inv] using hinv.const_mul C_D

/-- Packaged Section 4 trilinear Stokes-basis error bound (`lop83.tex:798-802, 1292-1296`):
existence of `κ : ℕ → ℝ` satisfying nonnegativity, uniform approximation on `[-π, π]^3`,
and `O(m⁻²)` decay `κ m ≤ C_D / m²` (hence `κ m → 0`). -/
theorem exists_trilinear_basis_error_bound (D : ℕ) :
    ∃ κ : ℕ → ℝ,
      (∀ m, 1 ≤ m → 0 ≤ κ m) ∧
      (∀ m, 1 ≤ m → ∀ i : Fin D, ∀ x ∈ NumericalAnalysis.box 3 (-Real.pi) Real.pi,
        ‖stokesBasisLift3D i.1 x - trilinearBasisInterp D m i x‖ ≤ κ m) ∧
      (∃ C_D : ℝ, 0 ≤ C_D ∧ ∀ m, 1 ≤ m → κ m ≤ C_D / (m : ℝ) ^ 2) ∧
      Tendsto κ atTop (𝓝 0) := by
  obtain ⟨C_D, hC0, hC⟩ := exists_trilinearBasisErr_le_div_sq D
  exact ⟨trilinearBasisErr D, fun m _ ↦ trilinearBasisErr_nonneg D m,
    fun m _ i _ hx ↦ norm_stokesBasisLift3D_sub_trilinearBasisInterp_le D m i hx,
    ⟨C_D, hC0, fun m hm ↦ hC hm⟩, tendsto_trilinearBasisErr D⟩

private def negPiPiRep (z : UnitAddTorus (Fin 3)) : Fin 3 → ℝ :=
  fun r ↦ 2 * Real.pi * ((AddCircle.measurableEquivIoc (T := (1 : ℝ)) (-1 / 2) (z r) : ℝ))

private lemma negPiPiRep_mem_box (z : UnitAddTorus (Fin 3)) :
    negPiPiRep z ∈ NumericalAnalysis.box 3 (-Real.pi) Real.pi := by
  rw [NumericalAnalysis.mem_box_iff]
  intro r
  have hmem := (AddCircle.measurableEquivIoc (T := (1 : ℝ)) (-1 / 2) (z r)).2
  have h1 : (-1 / 2 : ℝ) < (AddCircle.measurableEquivIoc (T := (1 : ℝ)) (-1 / 2) (z r) : ℝ) :=
    hmem.1
  have h2 : (AddCircle.measurableEquivIoc (T := (1 : ℝ)) (-1 / 2) (z r) : ℝ) ≤ 1 / 2 := by
    linarith [hmem.2]
  have hpi := Real.pi_pos
  exact ⟨by dsimp [negPiPiRep]; nlinarith, by dsimp [negPiPiRep]; nlinarith⟩

private lemma toScaledTorus_negPiPiRep (z : UnitAddTorus (Fin 3)) :
    UnitAddTorus.toScaledTorus 3 (2 * Real.pi) (negPiPiRep z) = z := by
  funext r
  rw [UnitAddTorus.toScaledTorus_apply]
  dsimp [negPiPiRep]
  rw [mul_div_cancel_left₀ _ Real.two_pi_pos.ne']
  exact AddCircle.coe_equivIoc (p := (1 : ℝ)) (a := (-1 / 2 : ℝ)) (y := z r)

private lemma measurable_negPiPiRep : Measurable negPiPiRep := by
  refine Measurable.of_eval fun r ↦ measurable_const.mul ?_
  exact measurable_subtype_coe.comp
    ((AddCircle.measurableEquivIoc (T := (1 : ℝ)) (-1 / 2)).measurable.comp (measurable_pi_apply r))

private lemma memLp_comp_negPiPiRep {f : (Fin 3 → ℝ) → ℝ} (hf : Continuous f) :
    MemLp (fun z : UnitAddTorus (Fin 3) ↦ f (negPiPiRep z)) 2
      (UnitAddTorus.periodicBoxMeasure 3 (2 * Real.pi)) := by
  have hcomp : IsCompact (NumericalAnalysis.box 3 (-Real.pi) Real.pi) :=
    NumericalAnalysis.isCompact_box 3 (-Real.pi) Real.pi
  obtain ⟨M, hM⟩ := (hcomp.image hf.norm).isBounded.subset_closedBall (0 : ℝ)
  refine MemLp.of_bound (hf.measurable.comp measurable_negPiPiRep).aestronglyMeasurable (max M 0) ?_
  refine Eventually.of_forall fun z ↦ ?_
  have hmem := hM ⟨negPiPiRep z, negPiPiRep_mem_box z, rfl⟩
  rw [mem_closedBall, dist_zero_right, Real.norm_of_nonneg (norm_nonneg _)] at hmem
  exact hmem.trans (le_max_left M 0)

/-- Lift of the `i`-th trilinear Stokes basis interpolant `trilinearBasisInterp D m i` from
`[-π, π]^3` into `PeriodicVecL2 3 (2 * π)`. -/
def trilinearBasisL2 (D m : ℕ) (i : Fin D) : UnitAddTorus.PeriodicVecL2 3 (2 * Real.pi) :=
  WithLp.toLp 2 fun r : Fin 3 ↦
    (memLp_comp_negPiPiRep ((continuous_apply r).comp (continuous_trilinearBasisInterp D m i))).toLp
      (fun z ↦ trilinearBasisInterp D m i (negPiPiRep z) r)

/-- Sensor-interpolated initial velocity field $\mathbf{u}_0^m = \sum_{i=1}^D a_i \mathbf{w}_i^m$
in `PeriodicVecL2 3 (2 * π)` (`lop83.tex:1299`). -/
def sensorInterpVecL2 (D m : ℕ) (a : EuclideanSpace ℝ (Fin D)) :
    UnitAddTorus.PeriodicVecL2 3 (2 * Real.pi) :=
  ∑ i : Fin D, a i • trilinearBasisL2 D m i

/-- Definitional unfolding of `sensorInterpVecL2`. -/
theorem sensorInterpVecL2_def (D m : ℕ) (a : EuclideanSpace ℝ (Fin D)) :
    sensorInterpVecL2 D m a = ∑ i : Fin D, a i • trilinearBasisL2 D m i := by rfl

/-- Continuity of `sensorInterpVecL2 D m` in the mode coordinates `a : EuclideanSpace ℝ (Fin D)`.
-/
theorem continuous_sensorInterpVecL2 (D m : ℕ) : Continuous (sensorInterpVecL2 D m) := by
  rw [show sensorInterpVecL2 D m = fun a ↦ ∑ i : Fin D, a i • trilinearBasisL2 D m i from
    funext (sensorInterpVecL2_def D m)]
  refine continuous_finsetSum Finset.univ fun i _ ↦ ?_
  exact (PiLp.continuous_apply 2 _ i).smul continuous_const

/-- Projected sensor-interpolated initial condition in `H 3` constrained to `closedBall 0 R`,
obtained by orthogonal projection onto `H 3` followed by `radialBallProj R`. -/
def sensorInterpInitH (D m : ℕ) (R : ℝ) (a : EuclideanSpace ℝ (Fin D)) : H 3 :=
  radialBallProj R
    ((UnitAddTorus.periodicSolenoidalL2Submodule 3 (2 * Real.pi)).orthogonalProjectionOnto
      (sensorInterpVecL2 D m a))

/-- Definitional unfolding of `sensorInterpInitH`. -/
theorem sensorInterpInitH_def (D m : ℕ) (R : ℝ) (a : EuclideanSpace ℝ (Fin D)) :
    sensorInterpInitH D m R a =
      radialBallProj R
        ((UnitAddTorus.periodicSolenoidalL2Submodule 3 (2 * Real.pi)).orthogonalProjectionOnto
          (sensorInterpVecL2 D m a)) := by rfl

/-- Continuity of `sensorInterpInitH D m R` when `0 ≤ R`. -/
theorem continuous_sensorInterpInitH (D m : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    Continuous (sensorInterpInitH D m R) := by
  let P := (UnitAddTorus.periodicSolenoidalL2Submodule 3 (2 * Real.pi)).orthogonalProjectionOnto
  have heq : sensorInterpInitH D m R = radialBallProj R ∘ P ∘ sensorInterpVecL2 D m := by
    funext a; exact sensorInterpInitH_def D m R a
  rw [heq]
  exact (lipschitzWith_radialBallProj hR).continuous.comp
    (P.continuous.comp (continuous_sensorInterpVecL2 D m))

/-- `sensorInterpInitH D m R a` always lies in `closedBall (0 : H 3) R` when `0 ≤ R`. -/
theorem sensorInterpInitH_mem_closedBall (D m : ℕ) {R : ℝ} (hR : 0 ≤ R)
    (a : EuclideanSpace ℝ (Fin D)) :
    sensorInterpInitH D m R a ∈ Metric.closedBall (0 : H 3) R :=
  radialBallProj_mem_closedBall hR _

/-- Explicit positive prefactor $C_1(D, R) = \sqrt{3 (2\pi)^3} \, R \sqrt{D}$ controlling the
$H$-norm sensor interpolation error (`lop83.tex:807, 1306`). -/
def sensorErrConst (D : ℕ) (R : ℝ) : ℝ :=
  Real.sqrt (3 * (2 * Real.pi) ^ 3) * R * Real.sqrt (D : ℝ)

/-- Definitional unfolding of `sensorErrConst`. -/
theorem sensorErrConst_def (D : ℕ) (R : ℝ) :
    sensorErrConst D R = Real.sqrt (3 * (2 * Real.pi) ^ 3) * R * Real.sqrt (D : ℝ) := by rfl

/-- Positivity of `sensorErrConst D R` when `1 ≤ D` and `0 < R`. -/
theorem sensorErrConst_pos {D : ℕ} (hD : 1 ≤ D) {R : ℝ} (hR : 0 < R) :
    0 < sensorErrConst D R := by
  rw [sensorErrConst_def]
  have hpi : 0 < 3 * (2 * Real.pi) ^ 3 := by positivity
  have hDpos : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  exact mul_pos (mul_pos (Real.sqrt_pos.mpr hpi) hR) (Real.sqrt_pos.mpr hDpos)

private lemma norm_lp_le_of_ae_abs_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {u : Lp ℝ 2 μ} {C : ℝ}
    (hae : ∀ᵐ z ∂μ, |u z| ≤ C) :
    ‖u‖ ^ 2 ≤ C ^ 2 * μ.real Set.univ := by
  have hnorm_sq : ‖u‖ ^ 2 = ∫ z, (u z) ^ 2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    exact integral_congr_ae (Eventually.of_forall fun z ↦ by simp [sq])
  have hle : ∀ᵐ z ∂μ, (u z) ^ 2 ≤ C ^ 2 := by
    filter_upwards [hae] with z hz
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hz 2
  have hint : Integrable (fun z ↦ (u z) ^ 2) μ := by
    have hmem : MemLp (u : α → ℝ) 2 μ := Lp.memLp u
    simpa [sq] using hmem.integrable_sq
  rw [hnorm_sq]
  calc ∫ z, (u z) ^ 2 ∂μ
      ≤ ∫ _z, C ^ 2 ∂μ := integral_mono_ae hint (integrable_const (C ^ 2)) hle
    _ = C ^ 2 * μ.real Set.univ := by rw [integral_const, smul_eq_mul, mul_comm]

private lemma norm_stokesEigenbasis_sub_trilinearBasisL2_le (D m : ℕ) (i : Fin D) :
    ‖(UnitAddTorus.stokesEigenbasis 3 (by norm_num) (2 * Real.pi) i.1).1 -
        trilinearBasisL2 D m i‖ ≤
      Real.sqrt (3 * (2 * Real.pi) ^ 3) * trilinearBasisErr D m := by
  have hκ0 : 0 ≤ trilinearBasisErr D m := trilinearBasisErr_nonneg D m
  have hcomp_sq (r : Fin 3) :
      ‖((UnitAddTorus.stokesEigenbasis 3 (by norm_num) (2 * Real.pi) i.1).1 -
          trilinearBasisL2 D m i).ofLp r‖ ^ 2 ≤
        (trilinearBasisErr D m) ^ 2 * (2 * Real.pi) ^ 3 := by
    have hae1 := UnitAddTorus.stokesEigenbasis_comp_ae_eq_smoothRep 3 (by norm_num)
      (2 * Real.pi) i.1 r
    have hae2 := (memLp_comp_negPiPiRep
      ((continuous_apply r).comp (continuous_trilinearBasisInterp D m i))).coeFn_toLp
    have hae_sub := Lp.coeFn_sub
      ((UnitAddTorus.stokesEigenbasis 3 (by norm_num) (2 * Real.pi) i.1).1.ofLp r)
      ((trilinearBasisL2 D m i).ofLp r)
    have hbound : ∀ᵐ z ∂(UnitAddTorus.periodicBoxMeasure 3 (2 * Real.pi)),
        |(((UnitAddTorus.stokesEigenbasis 3 (by norm_num) (2 * Real.pi) i.1).1 -
            trilinearBasisL2 D m i).ofLp r : UnitAddTorus (Fin 3) → ℝ) z| ≤
          trilinearBasisErr D m := by
      filter_upwards [hae1, hae2, hae_sub] with z hz1 hz2 hzsub
      have hsub :
          (((UnitAddTorus.stokesEigenbasis 3 (by norm_num) (2 * Real.pi) i.1).1 -
              trilinearBasisL2 D m i).ofLp r : UnitAddTorus (Fin 3) → ℝ) z =
            stokesBasisLift3D i.1 (negPiPiRep z) r -
              trilinearBasisInterp D m i (negPiPiRep z) r := by
        rw [PiLp.sub_apply, hzsub, Pi.sub_apply, ← UnitAddTorus.PeriodicSolenoidalL2.comp_def,
          hz1, stokesBasisLift3D_apply, toScaledTorus_negPiPiRep z]
        exact congrArg (_ - ·) hz2
      rw [hsub]
      calc |stokesBasisLift3D i.1 (negPiPiRep z) r -
              trilinearBasisInterp D m i (negPiPiRep z) r|
          = ‖(stokesBasisLift3D i.1 (negPiPiRep z) -
              trilinearBasisInterp D m i (negPiPiRep z)) r‖ := by
            rw [Pi.sub_apply, Real.norm_eq_abs]
        _ ≤ ‖stokesBasisLift3D i.1 (negPiPiRep z) -
              trilinearBasisInterp D m i (negPiPiRep z)‖ := norm_le_pi_norm _ r
        _ ≤ trilinearBasisErr D m :=
            norm_stokesBasisLift3D_sub_trilinearBasisInterp_le D m i (negPiPiRep_mem_box z)
    have hlp := norm_lp_le_of_ae_abs_le hbound
    rwa [UnitAddTorus.periodicBoxMeasure_real_univ 3 Real.two_pi_pos.le] at hlp
  have hsq : ‖(UnitAddTorus.stokesEigenbasis 3 (by norm_num) (2 * Real.pi) i.1).1 -
        trilinearBasisL2 D m i‖ ^ 2 ≤
      3 * (2 * Real.pi) ^ 3 * (trilinearBasisErr D m) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    calc ∑ r : Fin 3, ‖((UnitAddTorus.stokesEigenbasis 3 (by norm_num) (2 * Real.pi) i.1).1 -
            trilinearBasisL2 D m i).ofLp r‖ ^ 2
        ≤ ∑ _r : Fin 3, (trilinearBasisErr D m) ^ 2 * (2 * Real.pi) ^ 3 :=
          Finset.sum_le_sum fun r _ ↦ hcomp_sq r
      _ = 3 * (2 * Real.pi) ^ 3 * (trilinearBasisErr D m) ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            Nat.cast_ofNat]
          ring
  have hrt := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (by positivity), Real.sqrt_sq hκ0] at hrt
  exact hrt

/-- `H`-norm error bound between the exact low-dimensional initial field `decoderH 3 _ D a` and
its projected sensor-grid interpolant `sensorInterpInitH D m R a` (`lop83.tex:1305-1306`) over
the full Assumption 2.4–2.5 ball `closedBall (0 : EuclideanSpace ℝ (Fin D)) R`. -/
theorem norm_decoderH_sub_sensorInterpInitH_le {D : ℕ} (m : ℕ) {R : ℝ} (hR : 0 ≤ R)
    {a : EuclideanSpace ℝ (Fin D)}
    (ha : a ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin D)) R) :
    ‖decoderH 3 (by norm_num) D a - sensorInterpInitH D m R a‖ ≤
      sensorErrConst D R * trilinearBasisErr D m := by
  have ha_norm : ‖a‖ ≤ R := by simpa [mem_closedBall, dist_zero_right] using ha
  have hu0_ball : decoderH 3 (by norm_num) D a ∈ Metric.closedBall (0 : H 3) R := by
    rw [mem_closedBall, dist_zero_right, norm_decoderH]
    exact ha_norm
  let U := UnitAddTorus.periodicSolenoidalL2Submodule 3 (2 * Real.pi)
  let P : UnitAddTorus.PeriodicVecL2 3 (2 * Real.pi) →L[ℝ] H 3 := U.orthogonalProjectionOnto
  have hstep1 :
      ‖decoderH 3 (by norm_num) D a - sensorInterpInitH D m R a‖ ≤
        ‖decoderH 3 (by norm_num) D a - P (sensorInterpVecL2 D m a)‖ := by
    rw [sensorInterpInitH_def]
    have hfix : radialBallProj R (decoderH 3 (by norm_num) D a) =
        decoderH 3 (by norm_num) D a := radialBallProj_of_mem_closedBall hu0_ball
    have hlip := (lipschitzWith_radialBallProj (E := H 3) hR).dist_le_mul
      (decoderH 3 (by norm_num) D a) (P (sensorInterpVecL2 D m a))
    rw [hfix, NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm] at hlip
    exact hlip
  have hstep2 :
      ‖decoderH 3 (by norm_num) D a - P (sensorInterpVecL2 D m a)‖ ≤
        ‖(decoderH 3 (by norm_num) D a).1 - sensorInterpVecL2 D m a‖ := by
    have hPfix : P (decoderH 3 (by norm_num) D a).1 = decoderH 3 (by norm_num) D a :=
      Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (decoderH 3 (by norm_num) D a)
    have hsubP : decoderH 3 (by norm_num) D a - P (sensorInterpVecL2 D m a) =
        P ((decoderH 3 (by norm_num) D a).1 - sensorInterpVecL2 D m a) := by
      rw [P.map_sub, hPfix]
    have hPle : ‖P‖ ≤ 1 := Submodule.orthogonalProjectionOnto_norm_le U
    rw [hsubP]
    exact (P.le_opNorm _).trans
      ((mul_le_mul_of_nonneg_right hPle (norm_nonneg _)).trans_eq (one_mul _))
  have hval_eq : (decoderH 3 (by norm_num) D a).1 - sensorInterpVecL2 D m a =
      ∑ i : Fin D, a i •
        ((UnitAddTorus.stokesEigenbasis 3 (by norm_num) (2 * Real.pi) i.1).1 -
          trilinearBasisL2 D m i) := by
    rw [decoderH_def, sensorInterpVecL2_def, Submodule.coe_sum]
    simp_rw [Submodule.coe_smul, ← Finset.sum_sub_distrib, ← smul_sub]
  have hsum_abs : ∑ i : Fin D, |a i| ≤ Real.sqrt (D : ℝ) * R := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin D))
      (fun _ ↦ (1 : ℝ)) (fun i ↦ |a i|)
    have hsq_sum : ∑ i : Fin D, |a i| ^ 2 = ‖a‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Real.norm_eq_abs]
    have hsq_le : (∑ i : Fin D, |a i|) ^ 2 ≤ (Real.sqrt (D : ℝ) * R) ^ 2 := by
      calc (∑ i : Fin D, |a i|) ^ 2
          = (∑ i : Fin D, (1 : ℝ) * |a i|) ^ 2 := by simp
        _ ≤ (∑ _i : Fin D, (1 : ℝ) ^ 2) * (∑ i : Fin D, |a i| ^ 2) := hcs
        _ = (D : ℝ) * ‖a‖ ^ 2 := by rw [hsq_sum]; simp
        _ ≤ (D : ℝ) * R ^ 2 :=
            mul_le_mul_of_nonneg_left
              (sq_le_sq' (by linarith [norm_nonneg a]) ha_norm) (Nat.cast_nonneg D)
        _ = (Real.sqrt (D : ℝ) * R) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg D)]
    have hrt := Real.sqrt_le_sqrt hsq_le
    rwa [Real.sqrt_sq (Finset.sum_nonneg fun i _ ↦ abs_nonneg _),
      Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) hR)] at hrt
  have hstep3 :
      ‖(decoderH 3 (by norm_num) D a).1 - sensorInterpVecL2 D m a‖ ≤
        sensorErrConst D R * trilinearBasisErr D m := by
    have hκ0 : 0 ≤ trilinearBasisErr D m := trilinearBasisErr_nonneg D m
    rw [hval_eq]
    calc ‖∑ i : Fin D, a i •
            ((UnitAddTorus.stokesEigenbasis 3 (by norm_num) (2 * Real.pi) i.1).1 -
              trilinearBasisL2 D m i)‖
        ≤ ∑ i : Fin D, ‖a i •
            ((UnitAddTorus.stokesEigenbasis 3 (by norm_num) (2 * Real.pi) i.1).1 -
              trilinearBasisL2 D m i)‖ := norm_sum_le _ _
      _ = ∑ i : Fin D, |a i| *
            ‖(UnitAddTorus.stokesEigenbasis 3 (by norm_num) (2 * Real.pi) i.1).1 -
              trilinearBasisL2 D m i‖ := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ∑ i : Fin D, |a i| *
            (Real.sqrt (3 * (2 * Real.pi) ^ 3) * trilinearBasisErr D m) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          exact mul_le_mul_of_nonneg_left (norm_stokesEigenbasis_sub_trilinearBasisL2_le D m i)
            (abs_nonneg _)
      _ = (∑ i : Fin D, |a i|) *
            (Real.sqrt (3 * (2 * Real.pi) ^ 3) * trilinearBasisErr D m) := by
          rw [← Finset.sum_mul]
      _ ≤ (Real.sqrt (D : ℝ) * R) *
            (Real.sqrt (3 * (2 * Real.pi) ^ 3) * trilinearBasisErr D m) :=
          mul_le_mul_of_nonneg_right hsum_abs (by positivity)
      _ = sensorErrConst D R * trilinearBasisErr D m := by
          rw [sensorErrConst_def]; ring
  exact hstep1.trans (hstep2.trans hstep3)

end SensorGridInterpolation

/-! ### 3. General Section 4 / Theorem 2.9 Sensor-Approximation Theorem -/

section SensorApproximation

private lemma projY_sub (d : ℕ) (hd : 2 ≤ d) (T : ℝ) (hT : 0 < T) (dY : ℕ) (y₁ y₂ : Y d T) :
    projY d hd T hT dY y₁ - projY d hd T hT dY y₂ = projY d hd T hT dY (y₁ - y₂) := by
  have henc : encoderY d hd T hT dY y₁ - encoderY d hd T hT dY y₂ =
      encoderY d hd T hT dY (y₁ - y₂) := by
    ext i; simp [encoderY_apply, inner_sub_left]
  rw [projY_def, projY_def, projY_def, ← henc, decoderY_def, decoderY_def, decoderY_def,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [PiLp.sub_apply, sub_smul]

/-- Uniform convergence of the output Hilbert-basis projection `projY d hd T hT dY` on any compact
subset `K ⊆ Y d T` (`lop83.tex:1341-1345`). -/
theorem exists_dY_pos_projY_sub_lt_of_isCompact {d : ℕ} (hd : 2 ≤ d) {T : ℝ} (hT : 0 < T)
    {K : Set (Y d T)} (hK : IsCompact K) {η : ℝ} (hη : 0 < η) :
    ∃ dY : ℕ, 0 < dY ∧ ∀ y ∈ K, ‖y - projY d hd T hT dY y‖ < η := by
  obtain ⟨F, hFcov⟩ := hK.elim_finite_subcover (fun z : Y d T ↦ Metric.ball z (η / 2))
    (fun _ ↦ Metric.isOpen_ball)
    (fun y _ ↦ Set.mem_iUnion.2 ⟨y, Metric.mem_ball_self (half_pos hη)⟩)
  have hev_z : ∀ z ∈ F, ∀ᶠ dY in atTop, ‖z - projY d hd T hT dY z‖ < η / 2 := fun z _ ↦ by
    have hball : Metric.ball z (η / 2) ∈ 𝓝 z := Metric.ball_mem_nhds z (half_pos hη)
    filter_upwards [(tendsto_projY d hd T hT z) hball] with dY hdY
    simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hdY
  have hall : ∀ᶠ dY in atTop, (1 ≤ dY) ∧ ∀ z ∈ F, ‖z - projY d hd T hT dY z‖ < η / 2 :=
    (eventually_ge_atTop 1).and (F.eventually_all.2 hev_z)
  obtain ⟨dY, hdY1, hdYF⟩ := hall.exists
  refine ⟨dY, hdY1, fun y hy ↦ ?_⟩
  obtain ⟨z, hzF, hyz⟩ := Set.mem_iUnion₂.1 (hFcov hy)
  rw [Metric.mem_ball, dist_eq_norm] at hyz
  have hdiff : (y - projY d hd T hT dY y) - (z - projY d hd T hT dY z) =
      (y - z) - projY d hd T hT dY (y - z) := by
    rw [← projY_sub d hd T hT dY y z]
    abel
  have h1 : ‖(y - projY d hd T hT dY y) - (z - projY d hd T hT dY z)‖ ≤ ‖y - z‖ := by
    rw [hdiff]
    exact norm_sub_projY_le d hd T hT dY (y - z)
  have htri : ‖y - projY d hd T hT dY y‖ ≤
      ‖(y - projY d hd T hT dY y) - (z - projY d hd T hT dY z)‖ +
        ‖z - projY d hd T hT dY z‖ := norm_le_norm_sub_add _ _
  linarith [hdYF z hzF]

/-- **General Section 4 / Theorem 2.9 sensor-approximation theorem** (`thm:low bound`,
`lop83.tex:805-816, 1299-1353`): for any `LΨ`-Lipschitz solution operator `Ψ : H 3 → Y 3 T` on
`closedBall (0 : H 3) R`, any accuracy `ε > 0`, and any sensor grid resolution `m` satisfying
`sensorErrConst D R * LΨ * trilinearBasisErr D m < ε / 2`, there exist `dY > 0` and a depth-2
ReLU neural network `W₂ σ(W₁ · + b₁) + b₂` approximating `Ψ u₀` to within `ε` uniformly over
all low-dimensional initial fields `u₀ = decoderH 3 _ D a` on the full Assumption 2.4–2.5 ball
`a ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin D)) R`. -/
theorem exists_sensor_depth2_approx_of_lipschitz {T : ℝ} (hT : 0 < T)
    {D : ℕ} {R : ℝ} (hR : 0 < R)
    {Ψ : H 3 → Y 3 T} {LΨ : ℝ≥0}
    (hΨ : LipschitzOnWith LΨ Ψ (Metric.closedBall (0 : H 3) R))
    {ε : ℝ} (hε : 0 < ε) {m : ℕ}
    (hgrid : sensorErrConst D R * (LΨ : ℝ) * trilinearBasisErr D m < ε / 2) :
    ∃ (dY : ℕ), 0 < dY ∧
      ∃ (k : ℕ), 0 < k ∧ ∃ (W₁ : Matrix (Fin k) (Fin D) ℝ) (b₁ : Fin k → ℝ)
        (W₂ : Matrix (Fin dY) (Fin k) ℝ) (b₂ : EuclideanSpace ℝ (Fin dY)),
        ∀ a ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin D)) R,
          let u₀ : H 3 := decoderH 3 (by norm_num) D a
          ‖Ψ u₀ - decoderY 3 (by norm_num) T hT dY
            (depth2ReluNet D dY k W₁ b₁ W₂ b₂ (encoderH 3 (by norm_num) D u₀))‖ < ε := by
  let K : Set (EuclideanSpace ℝ (Fin D)) := Metric.closedBall (0 : EuclideanSpace ℝ (Fin D)) R
  have hK : IsCompact K := isCompact_closedBall 0 R
  have hK_ball : ∀ a ∈ K, decoderH 3 (by norm_num) D a ∈ Metric.closedBall (0 : H 3) R := by
    intro a ha
    rw [mem_closedBall, dist_zero_right, norm_decoderH]
    simpa [K, mem_closedBall, dist_zero_right] using ha
  have hKH : IsCompact (decoderH 3 (by norm_num) D '' K) :=
    hK.image (lipschitzWith_decoderH 3 (by norm_num) D).continuous
  have hKH_sub : decoderH 3 (by norm_num) D '' K ⊆ Metric.closedBall (0 : H 3) R := by
    rintro _ ⟨a, ha, rfl⟩; exact hK_ball a ha
  have hKY : IsCompact (Ψ '' (decoderH 3 (by norm_num) D '' K)) :=
    hKH.image_of_continuousOn (hΨ.continuousOn.mono hKH_sub)
  obtain ⟨dY, hdY_pos, hdY_bd⟩ :=
    exists_dY_pos_projY_sub_lt_of_isCompact (by norm_num) hT hKY (half_pos hε)
  let φ_m : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin dY) :=
    fun a ↦ encoderY 3 (by norm_num) T hT dY (Ψ (sensorInterpInitH D m R a))
  have hφm_cont : Continuous φ_m := by
    have hΨ_comp : Continuous fun a : EuclideanSpace ℝ (Fin D) ↦
        Ψ (sensorInterpInitH D m R a) :=
      hΨ.continuousOn.comp_continuous (continuous_sensorInterpInitH D m hR.le)
        (fun a ↦ sensorInterpInitH_mem_closedBall D m hR.le a)
    exact (lipschitzWith_encoderY 3 (by norm_num) T hT dY).continuous.comp hΨ_comp
  let η : ℝ := ε / 2 - sensorErrConst D R * (LΨ : ℝ) * trilinearBasisErr D m
  have hη : 0 < η := sub_pos.mpr hgrid
  obtain ⟨k, hk_pos, W₁, b₁, W₂, b₂, hnet⟩ :=
    exists_depth2ReluNet_approx_of_isCompact hK hφm_cont.continuousOn hη
  refine ⟨dY, hdY_pos, k, hk_pos, W₁, b₁, W₂, b₂, fun a ha ↦ ?_⟩
  intro u₀
  have henc_u0 : encoderH 3 (by norm_num) D u₀ = a := encoderH_decoderH 3 (by norm_num) D a
  rw [henc_u0]
  have h1 : ‖encoderY 3 (by norm_num) T hT dY (Ψ u₀) - φ_m a‖ ≤
      sensorErrConst D R * (LΨ : ℝ) * trilinearBasisErr D m := by
    dsimp [φ_m]
    have he := (lipschitzWith_encoderY 3 (by norm_num) T hT dY).dist_le_mul
      (Ψ u₀) (Ψ (sensorInterpInitH D m R a))
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm] at he
    have hl := hΨ.dist_le_mul u₀ (hK_ball a ha) (sensorInterpInitH D m R a)
      (sensorInterpInitH_mem_closedBall D m hR.le a)
    rw [dist_eq_norm, dist_eq_norm] at hl
    have hs := norm_decoderH_sub_sensorInterpInitH_le m hR.le ha
    calc ‖encoderY 3 (by norm_num) T hT dY (Ψ u₀) -
            encoderY 3 (by norm_num) T hT dY (Ψ (sensorInterpInitH D m R a))‖
        ≤ ‖Ψ u₀ - Ψ (sensorInterpInitH D m R a)‖ := he
      _ ≤ (LΨ : ℝ) * ‖u₀ - sensorInterpInitH D m R a‖ := hl
      _ ≤ (LΨ : ℝ) * (sensorErrConst D R * trilinearBasisErr D m) :=
          mul_le_mul_of_nonneg_left hs LΨ.coe_nonneg
      _ = sensorErrConst D R * (LΨ : ℝ) * trilinearBasisErr D m := by ring
  have h2 : ‖encoderY 3 (by norm_num) T hT dY (Ψ u₀) -
      depth2ReluNet D dY k W₁ b₁ W₂ b₂ a‖ < ε / 2 := by
    have htri := norm_sub_le_norm_sub_add_norm_sub
      (encoderY 3 (by norm_num) T hT dY (Ψ u₀)) (φ_m a) (depth2ReluNet D dY k W₁ b₁ W₂ b₂ a)
    have hnet_a := hnet a ha
    dsimp only [η] at hnet_a
    linarith
  have h3 : ‖projY 3 (by norm_num) T hT dY (Ψ u₀) -
      decoderY 3 (by norm_num) T hT dY (depth2ReluNet D dY k W₁ b₁ W₂ b₂ a)‖ < ε / 2 := by
    rw [projY_def]
    have hd := (lipschitzWith_decoderY 3 (by norm_num) T hT dY).dist_le_mul
      (encoderY 3 (by norm_num) T hT dY (Ψ u₀)) (depth2ReluNet D dY k W₁ b₁ W₂ b₂ a)
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm] at hd
    exact hd.trans_lt h2
  have h4 : ‖Ψ u₀ - projY 3 (by norm_num) T hT dY (Ψ u₀)‖ < ε / 2 :=
    hdY_bd (Ψ u₀) ⟨u₀, ⟨a, ha, rfl⟩, rfl⟩
  have htri := norm_sub_le_norm_sub_add_norm_sub (Ψ u₀)
    (projY 3 (by norm_num) T hT dY (Ψ u₀))
    (decoderY 3 (by norm_num) T hT dY (depth2ReluNet D dY k W₁ b₁ W₂ b₂ a))
  linarith

/-- Existence of a threshold sensor resolution `m₀ ≥ 1` above which the Section 4 / Theorem 2.9
grid condition and full-ball depth-2 ReLU approximation hold for any `LΨ`-Lipschitz operator on
`closedBall (0 : H 3) R`. -/
theorem exists_sensor_resolution_and_depth2_approx_of_lipschitz {T : ℝ} (hT : 0 < T)
    {D : ℕ} {R : ℝ} (hR : 0 < R)
    {Ψ : H 3 → Y 3 T} {LΨ : ℝ≥0}
    (hΨ : LipschitzOnWith LΨ Ψ (Metric.closedBall (0 : H 3) R))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ m, m₀ ≤ m →
      sensorErrConst D R * (LΨ : ℝ) * trilinearBasisErr D m < ε / 2 ∧
      ∃ (dY : ℕ), 0 < dY ∧
        ∃ (k : ℕ), 0 < k ∧ ∃ (W₁ : Matrix (Fin k) (Fin D) ℝ) (b₁ : Fin k → ℝ)
          (W₂ : Matrix (Fin dY) (Fin k) ℝ) (b₂ : EuclideanSpace ℝ (Fin dY)),
          ∀ a ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin D)) R,
            let u₀ : H 3 := decoderH 3 (by norm_num) D a
            ‖Ψ u₀ - decoderY 3 (by norm_num) T hT dY
              (depth2ReluNet D dY k W₁ b₁ W₂ b₂ (encoderH 3 (by norm_num) D u₀))‖ < ε := by
  have ht : Tendsto (fun m ↦ sensorErrConst D R * (LΨ : ℝ) * trilinearBasisErr D m)
      atTop (𝓝 0) := by
    simpa [mul_zero] using (tendsto_trilinearBasisErr D).const_mul (sensorErrConst D R * (LΨ : ℝ))
  have hev : ∀ᶠ m in atTop,
      sensorErrConst D R * (LΨ : ℝ) * trilinearBasisErr D m < ε / 2 :=
    ht.eventually (gt_mem_nhds (half_pos hε))
  obtain ⟨m₁, hm₁⟩ := eventually_atTop.1 hev
  refine ⟨max m₁ 1, le_max_right m₁ 1, fun m hm ↦ ?_⟩
  have hgrid : sensorErrConst D R * (LΨ : ℝ) * trilinearBasisErr D m < ε / 2 :=
    hm₁ m ((le_max_left m₁ 1).trans hm)
  exact ⟨hgrid, exists_sensor_depth2_approx_of_lipschitz hT hR hΨ hε hgrid⟩

end SensorApproximation

end Papers.arxiv_2306_10685
