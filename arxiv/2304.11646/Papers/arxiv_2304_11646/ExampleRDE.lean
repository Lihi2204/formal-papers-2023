module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Cellarosi, Zachary Selk, "Rough
   Paths above Weierstrass Functions", arXiv:2304.11646, https://arxiv.org/abs/2304.11646, DOI:
   https://doi.org/10.5802/crmath.635. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.RoughPath.LinearRDESmooth
public import Papers.arxiv_2304_11646.SineAndPlanarWitness

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Linear Rough Differential Equations above Weierstrass Functions and the 2×2 Planar Example

Formalization of Section 4 ("An Example", lines 559–582, Equations `\label{ex:2x2-matrix}` and
`\label{RDE}`, and Figure 2 `\label{fig:three-SDE-approximations}`) of `arXiv:2304.11646`
(`main.tex`).

We construct the canonical Euclidean rough-integral contraction `euclidRoughContraction`, identify
`Papers.arxiv_2304_11646.smoothRoughPathLift` with `RoughPath.smoothRoughPathLift`, prove
general uniform and geometric-rate approximation theorems for Banach-space linear RDEs driven by
$d$-dimensional Weierstrass functions and their smooth partial sums $W_N$ (in both $(b, \alpha)$
and $(a, b)$ parameterizations), and instantiate Section 4's non-commutative $2 \times 2$ linear
system $M(Y) = \begin{pmatrix} 0 & Y_2/3 \\ Y_1/2 & 0 \end{pmatrix}$ with initial condition
$(Y_1(0), Y_2(0)) = (1, 0)$, verifying the explicit $C^1$ ODE equivalence at $N = 4, 8, 12$ and
geometric-rate convergence to the limiting RDE solution.

## Main declarations

- **Euclidean contraction and smooth rough-path bridge**: `euclidRoughContraction`,
  `euclidRoughContraction_euclidOuterProdCLM`, `smoothIteratedIntegral_eq_intervalIntegral`,
  `smoothRoughPathLift_horizon_eq`, `weierstrassHolderRoughPathTrunc`,
  `weierstrassHolderRoughPathAB`, `weierstrassHolderRoughPathABTrunc`.
- **General Weierstrass linear RDE approximation theory**:
  `tendstoUniformly_linearRDESolution_weierstrass`,
  `tendstoUniformly_linearRDESolution_weierstrassAB`.
- **Section 4 planar $2 \times 2$ example (`\label{ex:2x2-matrix}`, Figure 2)**:
  `figTwoMatrix`, `figTwoDirMatrix`, `figTwoCommutator_ne_zero`, `figTwoVectorField`,
  `figTwoVectorField_eq_toEuclideanLin`, `figTwoInit`, `figOneHolderRoughPathTrunc`,
  `figTwoRDESolution`, `figTwoRDEApprox`, `figTwoRDEApprox_ode`, `tendstoUniformly_figTwoRDEApprox`,
  `exists_norm_figTwoRDESolution_sub_approx_le_geom`, `figTwo_figure2_witness`.

## Source correspondence

- Sec. 4 general RDE approximation theory (lines 559–560 & 571–576):
  `euclidRoughContraction`, `smoothRoughPathLift_horizon_eq`,
  `tendstoUniformly_linearRDESolution_weierstrass`,
  `tendstoUniformly_linearRDESolution_weierstrassAB`.
- Eq. (`\label{ex:2x2-matrix}`, lines 561–567): `figTwoMatrix`, `figTwoDirMatrix`,
  `figTwoCommutator_ne_zero`, `figTwoVectorField`, `figTwoVectorField_eq_toEuclideanLin`.
- Eq. (`\label{RDE}`, lines 569–576) & Fig. 2 (`\label{fig:three-SDE-approximations}`,
  lines 577–582, $N = 4, 8, 12$, $(Y_1(0), Y_2(0)) = (1, 0)$): `figTwoInit`,
  `figOneHolderRoughPathTrunc`, `figTwoRDESolution`, `figTwoRDEApprox`, `figTwoRDEApprox_ode`,
  `tendstoUniformly_figTwoRDEApprox`, `exists_norm_figTwoRDESolution_sub_approx_le_geom`,
  `figTwo_figure2_witness`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped ENNReal NNReal Matrix.Norms.Elementwise Topology

namespace Papers.arxiv_2304_11646

open PaperLib RoughPath

/-! ### 1. Euclidean rough-integral contraction and smooth rough-path bridge -/

section ContractionAndBridge

private lemma euclideanSpace_eq_sum_single {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) :
    u = ∑ i : Fin d, (u.ofLp i) • EuclideanSpace.single i (1 : ℝ) := by
  ext k
  simp [Finset.sum_apply, Pi.single_apply]

/-- Canonical contraction $\Lambda : (\mathbb{R}^d \toL[\mathbb{R}] \mathbb{R}^d \toL[\mathbb{R}] E)
\toL[\mathbb{R}] (\mathbb{R}^{d \times d} \toL[\mathbb{R}] E)$ sending $\Phi$ to
$M \mapsto \sum_{i, j} M_{i, j} \bullet \Phi(e_i, e_j)$, inverting `euclidOuterProdCLM d` on
rank-one outer products $u \otimes v$. -/
noncomputable def euclidRoughContraction (d : ℕ) (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] :
    (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] E) →L[ℝ]
      (Matrix (Fin d) (Fin d) ℝ →L[ℝ] E) :=
  let _ : NormedAddCommGroup (EuclideanSpace ℝ (Fin d) →L[ℝ] E) :=
    ContinuousLinearMap.toNormedAddCommGroup
  let _ : NormedSpace ℝ (EuclideanSpace ℝ (Fin d) →L[ℝ] E) :=
    ContinuousLinearMap.toNormedSpace
  let _ : NormedAddCommGroup (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] E) :=
    ContinuousLinearMap.toNormedAddCommGroup
  let _ : NormedSpace ℝ (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] E) :=
    ContinuousLinearMap.toNormedSpace
  let _ : NormedAddCommGroup (Matrix (Fin d) (Fin d) ℝ →L[ℝ] E) :=
    ContinuousLinearMap.toNormedAddCommGroup
  let _ : NormedSpace ℝ (Matrix (Fin d) (Fin d) ℝ →L[ℝ] E) :=
    ContinuousLinearMap.toNormedSpace
  let innerBound : ∀ (Φ : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] E)
      (M : Matrix (Fin d) (Fin d) ℝ),
      ‖∑ i : Fin d, ∑ j : Fin d, M i j • Φ (EuclideanSpace.single i 1)
          (EuclideanSpace.single j 1)‖ ≤ ((d : ℝ) ^ 2 * ‖Φ‖) * ‖M‖ := fun Φ M ↦ by
    refine (norm_sum_le _ _).trans ?_
    calc
      ∑ i : Fin d, ‖∑ j : Fin d, M i j • Φ (EuclideanSpace.single i 1)
          (EuclideanSpace.single j 1)‖
          ≤ ∑ i : Fin d, ∑ j : Fin d, ‖M i j • Φ (EuclideanSpace.single i 1)
              (EuclideanSpace.single j 1)‖ :=
            Finset.sum_le_sum fun i _ ↦ norm_sum_le _ _
      _ ≤ ∑ _i : Fin d, ∑ _j : Fin d, ‖Φ‖ * ‖M‖ := by
            refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
            rw [norm_smul, Real.norm_eq_abs]
            have hMij : |M i j| ≤ ‖M‖ := (norm_le_pi_norm (M i) j).trans (norm_le_pi_norm M i)
            have hΦij : ‖Φ (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)‖ ≤ ‖Φ‖ := by
              have h1 := (Φ (EuclideanSpace.single i 1)).le_opNorm (EuclideanSpace.single j 1)
              have h2 := Φ.le_opNorm (EuclideanSpace.single i 1)
              have hsingle : ∀ k : Fin d, ‖EuclideanSpace.single k (1 : ℝ)‖ = 1 := fun k ↦ by simp
              rw [hsingle j] at h1
              rw [hsingle i] at h2
              nlinarith
            exact (mul_le_mul hMij hΦij (norm_nonneg _) (norm_nonneg M)).trans_eq (mul_comm _ _)
      _ = ((d : ℝ) ^ 2 * ‖Φ‖) * ‖M‖ := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
  let inner : (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] E) →
      (Matrix (Fin d) (Fin d) ℝ →L[ℝ] E) := fun Φ ↦
    LinearMap.mkContinuous
      ({ toFun := fun M ↦ ∑ i : Fin d, ∑ j : Fin d,
           M i j • Φ (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
         map_add' := fun M₁ M₂ ↦ by
           simp only [Matrix.add_apply, add_smul, Finset.sum_add_distrib]
         map_smul' := fun c M ↦ by
           simp only [RingHom.id_apply, Matrix.smul_apply, smul_eq_mul, mul_smul,
             Finset.smul_sum] } : Matrix (Fin d) (Fin d) ℝ →ₗ[ℝ] E)
      ((d : ℝ) ^ 2 * ‖Φ‖) (innerBound Φ)
  LinearMap.mkContinuous
    ({ toFun := inner
       map_add' := fun Φ₁ Φ₂ ↦ by
         ext M
         change (∑ i : Fin d, ∑ j : Fin d, M i j •
             (Φ₁ + Φ₂) (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) =
           (∑ i : Fin d, ∑ j : Fin d, M i j •
             Φ₁ (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) +
           (∑ i : Fin d, ∑ j : Fin d, M i j •
             Φ₂ (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))
         simp only [add_apply, smul_add, Finset.sum_add_distrib]
       map_smul' := fun c Φ ↦ by
         ext M
         change (∑ i : Fin d, ∑ j : Fin d, M i j •
             (c • Φ) (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) =
           c • (∑ i : Fin d, ∑ j : Fin d, M i j •
             Φ (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))
         simp only [smul_apply, smul_comm _ c, Finset.smul_sum] } :
      (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] E) →ₗ[ℝ]
        (Matrix (Fin d) (Fin d) ℝ →L[ℝ] E))
    ((d : ℝ) ^ 2) fun Φ ↦
      ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun M ↦
        (innerBound Φ M).trans_eq (by ring)

theorem euclidRoughContraction_def (d : ℕ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Φ : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] E)
    (M : Matrix (Fin d) (Fin d) ℝ) :
    euclidRoughContraction d E Φ M = ∑ i : Fin d, ∑ j : Fin d,
      M i j • Φ (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := rfl

@[simp, grind =]
theorem euclidRoughContraction_apply (d : ℕ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Φ : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] E)
    (M : Matrix (Fin d) (Fin d) ℝ) :
    euclidRoughContraction d E Φ M = ∑ i : Fin d, ∑ j : Fin d,
      M i j • Φ (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := rfl

/-- Exact contraction identity `euclidRoughContraction d E Φ (euclidOuterProdCLM d u v) = Φ u v`
required by `RoughPath.roughIntegral` and `RoughPath.linearRDESolution`. -/
@[grind =]
theorem euclidRoughContraction_euclidOuterProdCLM (d : ℕ) (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Φ : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] E)
    (u v : EuclideanSpace ℝ (Fin d)) :
    euclidRoughContraction d E Φ (euclidOuterProdCLM d u v) = Φ u v := by
  rw [euclidRoughContraction_apply]
  conv_rhs => rw [euclideanSpace_eq_sum_single u, euclideanSpace_eq_sum_single v]
  simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
    euclidOuterProdCLM_apply, mul_smul]
  rw [Finset.sum_comm]
  simp only [Finset.smul_sum, smul_comm (v.ofLp _)]

private noncomputable def matrixEntryCLM (d : ℕ) (i j : Fin d) :
    Matrix (Fin d) (Fin d) ℝ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    ({ toFun := fun M ↦ M i j
       map_add' := fun _ _ ↦ rfl
       map_smul' := fun _ _ ↦ rfl } : Matrix (Fin d) (Fin d) ℝ →ₗ[ℝ] ℝ)
    1 fun M ↦ by
      rw [one_mul, Real.norm_eq_abs]
      exact (norm_le_pi_norm (M i) j).trans (norm_le_pi_norm M i)

/-- Identification of the entrywise `smoothIteratedIntegral` from `RoughPathGeometric` with the
Bochner integral of `euclidOuterProdCLM d (f r - f s) (deriv f r)` used by
`RoughPath.smoothRoughPathLift`. -/
theorem smoothIteratedIntegral_eq_intervalIntegral {d : ℕ} {f : ℝ → EuclideanSpace ℝ (Fin d)}
    (hf : ContDiff ℝ 1 f) (s t : ℝ) :
    smoothIteratedIntegral d f s t =
      ∫ r in s..t, euclidOuterProdCLM d (f r - f s) (deriv f r) := by
  have hcont : Continuous (fun r ↦ euclidOuterProdCLM d (f r - f s) (deriv f r)) :=
    ((euclidOuterProdCLM d).continuous.comp (hf.continuous.sub continuous_const)).clm_apply
      hf.continuous_deriv_one
  ext i j
  rw [smoothIteratedIntegral_apply]
  have hcomm := (matrixEntryCLM d i j).intervalIntegral_comp_comm
    (hcont.intervalIntegrable (μ := MeasureTheory.volume) s t)
  change _ = matrixEntryCLM d i j (∫ r in s..t, euclidOuterProdCLM d (f r - f s) (deriv f r))
  erw [← hcomm]
  refine intervalIntegral.integral_congr fun r _ ↦ ?_
  change (f r - f s).ofLp i * deriv (fun u ↦ (f u).ofLp j) r =
    (f r - f s).ofLp i * (deriv f r).ofLp j
  have hderiv : deriv (fun u ↦ (f u).ofLp j) r = (deriv f r).ofLp j :=
    ((EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp_hasDerivAt r
      (hf.differentiable one_ne_zero r).hasDerivAt).deriv
  rw [hderiv]

/-- Exact equality between the underlying Banach-product rough path of
`RoughPath.smoothRoughPathLift` and `Papers.arxiv_2304_11646.smoothRoughPathLift` on $[0, T]$. -/
theorem smoothRoughPathLift_horizon_eq {d : ℕ} {α : ℝ≥0} {T : ℝ} (hT : 0 ≤ T)
    (hα : (α : ℝ) ≤ 1) {f : ℝ → EuclideanSpace ℝ (Fin d)} (hf : ContDiff ℝ 1 f) :
    (RoughPath.smoothRoughPathLift hT hα (euclidOuterProdCLM d) hf).1 =
      smoothRoughPathLift d α T hT hα f hf := by
  ext st : 2
  · rfl
  · exact (smoothIteratedIntegral_eq_intervalIntegral hf st.1 st.2).symm

end ContractionAndBridge

/-! ### 2. General linear RDE approximation theory for Weierstrass drivers -/

section GeneralWeierstrassRDE

section TruncatedDrivers

variable (d : ℕ) (b : Fin d → ℕ) (α : Fin d → ℝ) (γ : ℝ≥0) (hγ1 : (γ : ℝ) ≤ 1) (N : ℕ)

/-- Smooth $\gamma$-Hölder rough-path lift of the truncated $(b, \alpha)$-Weierstrass signal
$W_N$ bundled as a `RoughPath.HolderRoughPath` on $[0, 1]$. -/
noncomputable def weierstrassHolderRoughPathTrunc :
    HolderRoughPath (euclidOuterProdCLM d) γ (Set.Icc (0 : ℝ) 1) :=
  RoughPath.smoothRoughPathLift zero_le_one hγ1 (euclidOuterProdCLM d)
    ((contDiff_weierstrassVecTrunc d b α N).of_le (by simp))

theorem weierstrassHolderRoughPathTrunc_def :
    weierstrassHolderRoughPathTrunc d b α γ hγ1 N =
      RoughPath.smoothRoughPathLift zero_le_one hγ1 (euclidOuterProdCLM d)
        ((contDiff_weierstrassVecTrunc d b α N).of_le (by simp)) := rfl

theorem val_weierstrassHolderRoughPathTrunc :
    (weierstrassHolderRoughPathTrunc d b α γ hγ1 N).1 = weierstrassRoughPathTrunc d b α γ hγ1 N :=
  smoothRoughPathLift_horizon_eq zero_le_one hγ1 _

@[simp, grind =]
theorem fst_weierstrassHolderRoughPathTrunc_apply
    (st : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1) :
    (weierstrassHolderRoughPathTrunc d b α γ hγ1 N).1.1 st =
      weierstrassVecTrunc d b α N st.2 - weierstrassVecTrunc d b α N st.1 := by
  rw [val_weierstrassHolderRoughPathTrunc, fst_weierstrassRoughPathTrunc_apply]

@[simp, grind =]
theorem snd_weierstrassHolderRoughPathTrunc_apply
    (st : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1) :
    (weierstrassHolderRoughPathTrunc d b α γ hγ1 N).1.2 st =
      weierstrassIteratedMatrixTrunc d b α N st := by
  rw [val_weierstrassHolderRoughPathTrunc, snd_weierstrassRoughPathTrunc_apply]

end TruncatedDrivers

section ABDrivers

/-- Smooth $\gamma$-Hölder rough-path lift of the truncated $(a, b)$-Weierstrass signal
$W_N$ bundled as a `RoughPath.HolderRoughPath` on $[0, 1]$. -/
noncomputable def weierstrassHolderRoughPathABTrunc (d : ℕ) (a : Fin d → ℝ) (b : Fin d → ℕ)
    (γ : ℝ≥0) (hγ1 : (γ : ℝ) ≤ 1) (N : ℕ) :
    HolderRoughPath (euclidOuterProdCLM d) γ (Set.Icc (0 : ℝ) 1) :=
  RoughPath.smoothRoughPathLift zero_le_one hγ1 (euclidOuterProdCLM d)
    ((contDiff_weierstrassVecABTrunc d a b N).of_le (by simp))

theorem val_weierstrassHolderRoughPathABTrunc (d : ℕ) (a : Fin d → ℝ) (b : Fin d → ℕ)
    (γ : ℝ≥0) (hγ1 : (γ : ℝ) ≤ 1) (N : ℕ) :
    (weierstrassHolderRoughPathABTrunc d a b γ hγ1 N).1 =
      weierstrassRoughPathABTrunc d a b γ hγ1 N :=
  smoothRoughPathLift_horizon_eq zero_le_one hγ1 _

/-- Limiting $(a, b)$-parameterized cosine Weierstrass rough path bundled as a
`RoughPath.HolderRoughPath` on $[0, 1]$. -/
noncomputable def weierstrassHolderRoughPathAB (d : ℕ) {a : Fin d → ℝ} {b : Fin d → ℕ}
    (ha0 : ∀ i : Fin d, 0 < a i) (ha1 : ∀ i : Fin d, a i < 1) (hb : ∀ i : Fin d, 2 ≤ b i)
    (hab : ∀ i : Fin d, 1 < a i * (b i : ℝ)) {γ : ℝ≥0} (hγ0 : 0 < (γ : ℝ))
    (hγ : ∀ i : Fin d, (γ : ℝ) < -Real.log (a i) / Real.log (b i : ℝ)) :
    HolderRoughPath (euclidOuterProdCLM d) γ (Set.Icc (0 : ℝ) 1) :=
  (isRoughPathAbove_weierstrassVecAB ha0 ha1 hb hab hγ0 hγ).toHolderRoughPath

end ABDrivers

/-- General linear RDE approximation theorem for $(b, \alpha)$-Weierstrass drivers: for any
$d \ge 1$, $b_i \ge 2$, $\alpha_i \in (1/3, 1)$, $\gamma \in (1/3, \min_i \alpha_i)$, Banach space
$E$, bounded linear vector field $L : E \toL[\mathbb{R}] (\mathbb{R}^d \toL[\mathbb{R}] E)$, and
initial value $y_0 \in E$, the classical $C^1$ ODE solutions $Y_N'(t) = L(Y_N(t))(W_N'(t))$ on
$[0, 1]$ coincide with `RoughPath.linearRDESolution` driven by $\mathbf{W}_N$ and converge uniformly
with geometric rate $\le C' \rho^N$ to `RoughPath.linearRDESolution` driven by $\mathbf{W}$. -/
theorem tendstoUniformly_linearRDESolution_weierstrass (d : ℕ) [NeZero d] {b : Fin d → ℕ}
    {α : Fin d → ℝ} (hb : ∀ i, 2 ≤ b i) (hα : ∀ i, 0 < α i ∧ α i < 1) {γ : ℝ≥0}
    (hγ_third : 1 / 3 < (γ : ℝ)) (hγ : ∀ i, (γ : ℝ) < α i)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (L : E →L[ℝ] (EuclideanSpace ℝ (Fin d) →L[ℝ] E)) (y₀ : E) :
    have hγ0 : 0 < (γ : ℝ) := by linarith
    have hγ1 : (γ : ℝ) ≤ 1 := (hγ 0).le.trans (hα 0).2.le
    let X : HolderRoughPath (euclidOuterProdCLM d) γ (Set.Icc (0 : ℝ) 1) :=
      weierstrassHolderRoughPath d hb hα hγ0 hγ
    let XN : ℕ → HolderRoughPath (euclidOuterProdCLM d) γ (Set.Icc (0 : ℝ) 1) :=
      weierstrassHolderRoughPathTrunc d b α γ hγ1
    let Λ := euclidRoughContraction d E
    let hΛ := euclidRoughContraction_euclidOuterProdCLM d E
    let Y := linearRDESolution zero_le_one X Λ hΛ hγ_third L y₀
    let YN : ∀ N : ℕ, ControlledPath γ 0 1 zero_le_one (XN N).1.1 E :=
      fun N ↦ linearRDESolution zero_le_one (XN N) Λ hΛ hγ_third L y₀
    IsLinearRDESolution zero_le_one X Λ L y₀ Y ∧
    (∀ N : ℕ, ∃ yN : ℝ → E, ContDiff ℝ 1 yN ∧ yN 0 = y₀ ∧
      (∀ t : Set.Icc (0 : ℝ) 1, yN t = (YN N).path t) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        deriv yN t = L (yN t) (deriv (weierstrassVecTrunc d b α N) t))) ∧
    TendstoUniformly (fun N t ↦ (YN N).path t) (fun t ↦ Y.path t) Filter.atTop ∧
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∃ C' : ℝ, 0 ≤ C' ∧ ∀ (N : ℕ) (t : Set.Icc (0 : ℝ) 1),
      ‖Y.path t - (YN N).path t‖ ≤ C' * ρ ^ N := by
  intro hγ0 hγ1 X XN Λ hΛ Y YN
  obtain ⟨ρ, hρ0, hρ1, C, hC, hgeom⟩ :=
    exists_norm_weierstrassRoughPath_sub_trunc_le_geom_of_lt d hb hα hγ0 hγ
  have hrate : ∀ N : ℕ, ‖X.1 - (XN N).1‖ ≤ C * ρ ^ N := fun N ↦ by
    simpa only [X, XN, val_weierstrassHolderRoughPath, val_weierstrassHolderRoughPathTrunc]
      using hgeom N
  obtain ⟨C', hC', hRDE_geom⟩ := exists_norm_linearRDESolution_path_sub_le_geom zero_le_one X XN Λ
    hΛ hγ_third L y₀ hC.le hρ0.le hρ1.le hrate
  have hX_conv : Filter.Tendsto (fun N ↦ (XN N).1) Filter.atTop (𝓝 X.1) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have htend0 : Filter.Tendsto (fun N : ℕ ↦ C * ρ ^ N) Filter.atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0.le hρ1).const_mul C
    exact squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun N ↦ (norm_sub_rev (XN N).1 X.1).trans_le (hrate N)) htend0
  refine ⟨linearRDESolution_spec zero_le_one X Λ hΛ hγ_third L y₀, fun N ↦ ?_,
    tendstoUniformly_linearRDESolution_path_of_tendsto zero_le_one Λ hΛ hγ_third L hX_conv
      tendsto_const_nhds,
    ρ, hρ0, hρ1, C', hC', hRDE_geom⟩
  exact RoughPath.exists_contDiff_ode_extension_linearRDESolution zero_le_one hγ_third hγ1 (XN N)
    ((contDiff_weierstrassVecTrunc d b α N).of_le (by simp))
    (fun s t ↦ rfl)
    (fun s t ↦ rfl)
    Λ hΛ L y₀

/-- General linear RDE approximation theorem in the $(a, b)$ Weierstrass parameterization. -/
theorem tendstoUniformly_linearRDESolution_weierstrassAB (d : ℕ) [NeZero d] {a : Fin d → ℝ}
    {b : Fin d → ℕ} (ha0 : ∀ i, 0 < a i) (ha1 : ∀ i, a i < 1) (hb : ∀ i, 2 ≤ b i)
    (hab : ∀ i, 1 < a i * (b i : ℝ)) {γ : ℝ≥0} (hγ_third : 1 / 3 < (γ : ℝ))
    (hγ : ∀ i, (γ : ℝ) < -Real.log (a i) / Real.log (b i : ℝ))
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (L : E →L[ℝ] (EuclideanSpace ℝ (Fin d) →L[ℝ] E)) (y₀ : E) :
    have hγ1 : (γ : ℝ) ≤ 1 :=
      (hγ 0).le.trans ((weierstrassVec_param_equiv ha0 ha1 hb hab).1 0).2.le
    let X : HolderRoughPath (euclidOuterProdCLM d) γ (Set.Icc (0 : ℝ) 1) :=
      weierstrassHolderRoughPathAB d ha0 ha1 hb hab (by linarith) hγ
    let XN : ℕ → HolderRoughPath (euclidOuterProdCLM d) γ (Set.Icc (0 : ℝ) 1) :=
      weierstrassHolderRoughPathABTrunc d a b γ hγ1
    let Λ := euclidRoughContraction d E
    let hΛ := euclidRoughContraction_euclidOuterProdCLM d E
    let Y := linearRDESolution zero_le_one X Λ hΛ hγ_third L y₀
    let YN : ∀ N : ℕ, ControlledPath γ 0 1 zero_le_one (XN N).1.1 E :=
      fun N ↦ linearRDESolution zero_le_one (XN N) Λ hΛ hγ_third L y₀
    IsLinearRDESolution zero_le_one X Λ L y₀ Y ∧
    (∀ N : ℕ, ∃ yN : ℝ → E, ContDiff ℝ 1 yN ∧ yN 0 = y₀ ∧
      (∀ t : Set.Icc (0 : ℝ) 1, yN t = (YN N).path t) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        deriv yN t = L (yN t) (deriv (weierstrassVecABTrunc d a b N) t))) ∧
    TendstoUniformly (fun N t ↦ (YN N).path t) (fun t ↦ Y.path t) Filter.atTop ∧
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∃ C' : ℝ, 0 ≤ C' ∧ ∀ (N : ℕ) (t : Set.Icc (0 : ℝ) 1),
      ‖Y.path t - (YN N).path t‖ ≤ C' * ρ ^ N := by
  intro hγ1 X XN Λ hΛ Y YN
  have hparam := weierstrassVec_param_equiv ha0 ha1 hb hab
  let α : Fin d → ℝ := fun i ↦ -Real.log (a i) / Real.log (b i : ℝ)
  have hγ0 : 0 < (γ : ℝ) := by linarith
  obtain ⟨hRP_AB, hmem, hconv, -, ρ, hρ0, hρ1, C, hC, hbound⟩ :=
    weierstrassRoughPathAB_mem_closureSmoothRoughPathSet d ha0 ha1 hb hab hγ_third hγ
  have hrate : ∀ N : ℕ, ‖X.1 - (XN N).1‖ ≤ C * ρ ^ N := fun N ↦ by
    simpa only [X, XN, weierstrassHolderRoughPathAB, IsRoughPathAbove.val_toHolderRoughPath,
      val_weierstrassHolderRoughPathABTrunc] using hbound N
  obtain ⟨C', hC', hRDE_geom⟩ := exists_norm_linearRDESolution_path_sub_le_geom zero_le_one X XN Λ
    hΛ hγ_third L y₀ hC.le hρ0.le hρ1.le hrate
  have hX_conv : Filter.Tendsto (fun N ↦ (XN N).1) Filter.atTop (𝓝 X.1) := by
    simpa only [X, XN, weierstrassHolderRoughPathAB, IsRoughPathAbove.val_toHolderRoughPath,
      val_weierstrassHolderRoughPathABTrunc] using hconv
  refine ⟨linearRDESolution_spec zero_le_one X Λ hΛ hγ_third L y₀, fun N ↦ ?_,
    tendstoUniformly_linearRDESolution_path_of_tendsto zero_le_one Λ hΛ hγ_third L hX_conv
      tendsto_const_nhds,
    ρ, hρ0, hρ1, C', hC', hRDE_geom⟩
  exact RoughPath.exists_contDiff_ode_extension_linearRDESolution zero_le_one hγ_third hγ1 (XN N)
    ((contDiff_weierstrassVecABTrunc d a b N).of_le (by simp))
    (fun s t ↦ rfl)
    (fun s t ↦ rfl)
    Λ hΛ L y₀

end GeneralWeierstrassRDE

/-! ### 3. Section 4 planar $2 \times 2$ non-commutative linear RDE example -/

section PlanarExample

/-- Matrix $M(Y) = \begin{pmatrix} 0 & Y_2/3 \\ Y_1/2 & 0 \end{pmatrix}$ of Section 4. -/
noncomputable def figTwoMatrix (Y : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, Y.ofLp 1 / 3; Y.ofLp 0 / 2, 0]

theorem figTwoMatrix_def (Y : EuclideanSpace ℝ (Fin 2)) :
    figTwoMatrix Y = !![0, Y.ofLp 1 / 3; Y.ofLp 0 / 2, 0] := rfl

@[simp, grind =]
theorem figTwoMatrix_zero_zero (Y : EuclideanSpace ℝ (Fin 2)) : figTwoMatrix Y 0 0 = 0 := rfl

@[simp, grind =]
theorem figTwoMatrix_zero_one (Y : EuclideanSpace ℝ (Fin 2)) :
    figTwoMatrix Y 0 1 = Y.ofLp 1 / 3 := rfl

@[simp, grind =]
theorem figTwoMatrix_one_zero (Y : EuclideanSpace ℝ (Fin 2)) :
    figTwoMatrix Y 1 0 = Y.ofLp 0 / 2 := rfl

@[simp, grind =]
theorem figTwoMatrix_one_one (Y : EuclideanSpace ℝ (Fin 2)) : figTwoMatrix Y 1 1 = 0 := rfl

/-- Directional coefficient matrices $A_0 = \begin{pmatrix} 0 & 0 \\ 1/2 & 0 \end{pmatrix}$ and
$A_1 = \begin{pmatrix} 0 & 1/3 \\ 0 & 0 \end{pmatrix}$ decomposing
$M(Y)\,\mathrm{d}W = A_0 Y\,\mathrm{d}W^1 + A_1 Y\,\mathrm{d}W^2$. -/
noncomputable def figTwoDirMatrix : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ :=
  ![!![0, 0; 1 / 2, 0], !![0, 1 / 3; 0, 0]]

@[simp, grind =]
theorem figTwoDirMatrix_zero : figTwoDirMatrix 0 = !![0, 0; 1 / 2, 0] := rfl

@[simp, grind =]
theorem figTwoDirMatrix_one : figTwoDirMatrix 1 = !![0, 1 / 3; 0, 0] := rfl

/-- Non-commutativity of Section 4's $2 \times 2$ linear RDE: $[A_0, A_1] \ne 0$. -/
theorem figTwoCommutator_ne_zero :
    figTwoDirMatrix 0 * figTwoDirMatrix 1 - figTwoDirMatrix 1 * figTwoDirMatrix 0 ≠ 0 := by
  intro h
  have h00 := congrFun (congrFun h 0) 0
  simp [figTwoDirMatrix] at h00

/-- Bounded linear vector field $Y \mapsto (v \mapsto M(Y) v)$ on $\mathbb{R}^2$ defining
Section 4's RDE. -/
noncomputable def figTwoVectorField :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :=
  let bilin : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin 2) :=
    LinearMap.mk₂ ℝ
      (fun Y v ↦ WithLp.toLp 2 (Matrix.mulVec (figTwoMatrix Y) v.ofLp))
      (fun Y₁ Y₂ v ↦ by
        ext i; fin_cases i <;> simp [dotProduct, Fin.sum_univ_two, figTwoMatrix] <;> ring)
      (fun c Y v ↦ by
        ext i; fin_cases i <;> simp [dotProduct, Fin.sum_univ_two, figTwoMatrix] <;> ring)
      (fun Y v₁ v₂ ↦ by
        ext i; fin_cases i <;> simp [dotProduct, Fin.sum_univ_two, figTwoMatrix] <;> ring)
      (fun c Y v ↦ by
        ext i; fin_cases i <;> simp [dotProduct, Fin.sum_univ_two, figTwoMatrix] <;> ring)
  LinearMap.mkContinuous₂ bilin 1 fun Y v ↦ by
    have hsq : ‖bilin Y v‖ ^ 2 ≤ (‖Y‖ * ‖v‖) ^ 2 := by
      rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, bilin, LinearMap.mk₂_apply,
        WithLp.ofLp_toLp, Matrix.mulVec, dotProduct, figTwoMatrix, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        zero_mul, add_zero, zero_add]
      nlinarith [sq_nonneg (Y.ofLp 0 * v.ofLp 0), sq_nonneg (Y.ofLp 0 * v.ofLp 1),
        sq_nonneg (Y.ofLp 1 * v.ofLp 0), sq_nonneg (Y.ofLp 1 * v.ofLp 1)]
    have hnn : 0 ≤ ‖Y‖ * ‖v‖ := mul_nonneg (norm_nonneg Y) (norm_nonneg v)
    simpa only [one_mul] using (sq_le_sq₀ (norm_nonneg _) hnn).mp hsq

theorem figTwoVectorField_eq_toEuclideanLin (Y v : EuclideanSpace ℝ (Fin 2)) :
    figTwoVectorField Y v = Matrix.toEuclideanLin (figTwoMatrix Y) v := by
  ext i
  fin_cases i <;>
    simp [figTwoVectorField, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

@[simp, grind =]
theorem figTwoVectorField_apply_zero (Y v : EuclideanSpace ℝ (Fin 2)) :
    (figTwoVectorField Y v).ofLp 0 = (Y.ofLp 1 / 3) * v.ofLp 1 := by
  simp [figTwoVectorField, figTwoMatrix, dotProduct, Fin.sum_univ_two]

@[simp, grind =]
theorem figTwoVectorField_apply_one (Y v : EuclideanSpace ℝ (Fin 2)) :
    (figTwoVectorField Y v).ofLp 1 = (Y.ofLp 0 / 2) * v.ofLp 0 := by
  simp [figTwoVectorField, figTwoMatrix, dotProduct, Fin.sum_univ_two]

theorem figTwoVectorField_single (Y : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    figTwoVectorField Y (EuclideanSpace.single i 1) =
      Matrix.toEuclideanLin (figTwoDirMatrix i) Y := by
  fin_cases i <;> ext k <;> fin_cases k <;>
    simp [figTwoDirMatrix, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two] <;> ring

/-- Initial condition $Y(0) = (1, 0)$ of Figure 2. -/
noncomputable def figTwoInit : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1

theorem figTwoInit_def : figTwoInit = EuclideanSpace.single 0 1 := rfl

@[simp, grind =]
theorem figTwoInit_zero : figTwoInit.ofLp 0 = 1 := by simp [figTwoInit]

@[simp, grind =]
theorem figTwoInit_one : figTwoInit.ofLp 1 = 0 := by simp [figTwoInit]

/-- Truncated planar Weierstrass rough path $\mathbf{W}_N$ at Figure 1–2 parameters
$(b_1, a_1; b_2, a_2) = (2, 18/25; 3, 3/5)$ and exponent $\gamma = 2/5 \in (1/3, 1/2]$. -/
noncomputable def figOneHolderRoughPathTrunc (N : ℕ) :
    HolderRoughPath (euclidOuterProdCLM 2) (2 / 5) (Set.Icc (0 : ℝ) 1) :=
  weierstrassHolderRoughPathTrunc 2 figOneBases figOneExponents (2 / 5) (by norm_num) N

theorem val_figOneHolderRoughPathTrunc (N : ℕ) :
    (figOneHolderRoughPathTrunc N).1 =
      weierstrassRoughPathTrunc 2 figOneBases figOneExponents (2 / 5) (by norm_num) N :=
  val_weierstrassHolderRoughPathTrunc 2 figOneBases figOneExponents (2 / 5) (by norm_num) N

private lemma two_fifths_gt_third : (1 / 3 : ℝ) < ((2 / 5 : ℝ≥0) : ℝ) := by norm_num

/-- Unique global solution $Y$ on $[0, 1]$ of the rough differential equation
$\mathrm{d}Y = M(Y)\,\mathrm{d}\mathbf{W}$ with $Y(0) = (1, 0)$. -/
noncomputable def figTwoRDESolution :
    ControlledPath (2 / 5) 0 1 zero_le_one figOneHolderRoughPath.1.1 (EuclideanSpace ℝ (Fin 2)) :=
  linearRDESolution zero_le_one figOneHolderRoughPath
    (euclidRoughContraction 2 (EuclideanSpace ℝ (Fin 2)))
    (euclidRoughContraction_euclidOuterProdCLM 2 (EuclideanSpace ℝ (Fin 2)))
    (by norm_num) figTwoVectorField figTwoInit

/-- $N$-th smooth ODE/RDE approximation $Y_N$ on $[0, 1]$ driven by the truncated planar
Weierstrass path $W_N$ with $Y_N(0) = (1, 0)$ (plotted for $N = 4, 8, 12$ in Figure 2). -/
noncomputable def figTwoRDEApprox (N : ℕ) :
    ControlledPath (2 / 5) 0 1 zero_le_one (figOneHolderRoughPathTrunc N).1.1
      (EuclideanSpace ℝ (Fin 2)) :=
  linearRDESolution zero_le_one (figOneHolderRoughPathTrunc N)
    (euclidRoughContraction 2 (EuclideanSpace ℝ (Fin 2)))
    (euclidRoughContraction_euclidOuterProdCLM 2 (EuclideanSpace ℝ (Fin 2)))
    (by norm_num) figTwoVectorField figTwoInit

theorem isLinearRDESolution_figTwoRDESolution :
    IsLinearRDESolution zero_le_one figOneHolderRoughPath
      (euclidRoughContraction 2 (EuclideanSpace ℝ (Fin 2))) figTwoVectorField figTwoInit
      figTwoRDESolution :=
  linearRDESolution_spec zero_le_one figOneHolderRoughPath
    (euclidRoughContraction 2 (EuclideanSpace ℝ (Fin 2)))
    (euclidRoughContraction_euclidOuterProdCLM 2 (EuclideanSpace ℝ (Fin 2)))
    two_fifths_gt_third figTwoVectorField figTwoInit

@[simp, grind =]
theorem figTwoRDESolution_zero :
    figTwoRDESolution.path (controlledBasepoint zero_le_one) = figTwoInit :=
  linearRDESolution_path_basepoint zero_le_one figOneHolderRoughPath
    (euclidRoughContraction 2 (EuclideanSpace ℝ (Fin 2)))
    (euclidRoughContraction_euclidOuterProdCLM 2 (EuclideanSpace ℝ (Fin 2)))
    two_fifths_gt_third figTwoVectorField figTwoInit

@[simp, grind =]
theorem figTwoRDEApprox_zero (N : ℕ) :
    (figTwoRDEApprox N).path (controlledBasepoint zero_le_one) = figTwoInit :=
  linearRDESolution_path_basepoint zero_le_one (figOneHolderRoughPathTrunc N)
    (euclidRoughContraction 2 (EuclideanSpace ℝ (Fin 2)))
    (euclidRoughContraction_euclidOuterProdCLM 2 (EuclideanSpace ℝ (Fin 2)))
    two_fifths_gt_third figTwoVectorField figTwoInit

private lemma deriv_weierstrassVecTrunc_ofLp (d : ℕ) (b : Fin d → ℕ) (α : Fin d → ℝ) (N : ℕ)
    (r : ℝ) (i : Fin d) :
    (deriv (weierstrassVecTrunc d b α N) r).ofLp i =
      deriv (weierstrassCosTrunc (b i) (α i) N) r := by
  have hdiff := (contDiff_weierstrassVecTrunc d b α N).differentiable (by simp) r
  have h1 : deriv (fun u ↦ (weierstrassVecTrunc d b α N u).ofLp i) r =
      (deriv (weierstrassVecTrunc d b α N) r).ofLp i :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt r hdiff.hasDerivAt).deriv
  rw [← h1]
  congr 1

/-- Classical $C^1$ ODE characterization of `figTwoRDEApprox N`: for every $N \in \mathbb{N}$,
`figTwoRDEApprox N` extends to a global $y_N \in C^1(\mathbb{R}, \mathbb{R}^2)$ satisfying
$(y_N)_1(0) = 1$, $(y_N)_2(0) = 0$, and on $[0, 1]$ the coupled system
$y_{1,N}'(t) = \frac{1}{3} y_{2,N}(t) (W_{b_2, \alpha_2, N})'(t)$ and
$y_{2,N}'(t) = \frac{1}{2} y_{1,N}(t) (W_{b_1, \alpha_1, N})'(t)$. -/
theorem figTwoRDEApprox_ode (N : ℕ) :
    ∃ yN : ℝ → EuclideanSpace ℝ (Fin 2),
      ContDiff ℝ 1 yN ∧
      (yN 0).ofLp 0 = 1 ∧ (yN 0).ofLp 1 = 0 ∧
      (∀ t : Set.Icc (0 : ℝ) 1, yN t = (figTwoRDEApprox N).path t) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        deriv yN t = Matrix.toEuclideanLin (figTwoMatrix (yN t))
          (deriv (weierstrassVecTrunc 2 figOneBases figOneExponents N) t)) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        deriv (fun u ↦ (yN u).ofLp 0) t =
          ((yN t).ofLp 1 / 3) * deriv (weierstrassCosTrunc 3 (figOneExponents 1) N) t ∧
        deriv (fun u ↦ (yN u).ofLp 1) t =
          ((yN t).ofLp 0 / 2) * deriv (weierstrassCosTrunc 2 (figOneExponents 0) N) t) := by
  obtain ⟨yN, hyN, hy0, hpath, hode⟩ :=
    RoughPath.exists_contDiff_ode_extension_linearRDESolution zero_le_one
    two_fifths_gt_third (by norm_num) (figOneHolderRoughPathTrunc N)
    ((contDiff_weierstrassVecTrunc 2 figOneBases figOneExponents N).of_le (by simp))
    (fun s t ↦ rfl) (fun s t ↦ rfl)
    (euclidRoughContraction 2 (EuclideanSpace ℝ (Fin 2)))
    (euclidRoughContraction_euclidOuterProdCLM 2 (EuclideanSpace ℝ (Fin 2)))
    figTwoVectorField figTwoInit
  refine ⟨yN, hyN, by rw [hy0, figTwoInit_zero], by rw [hy0, figTwoInit_one], hpath,
    fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · rw [hode t ht, figTwoVectorField_eq_toEuclideanLin]
  · have hcoord : ∀ j : Fin 2,
        deriv (fun u ↦ (yN u).ofLp j) t = (deriv yN t).ofLp j := fun j ↦
      ((EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp_hasDerivAt t
        (hyN.differentiable one_ne_zero t).hasDerivAt).deriv
    rw [hcoord 0, hcoord 1, hode t ht, figTwoVectorField_apply_zero, figTwoVectorField_apply_one,
      deriv_weierstrassVecTrunc_ofLp, deriv_weierstrassVecTrunc_ofLp,
      figOneBases_one, figOneBases_zero]
    exact ⟨rfl, rfl⟩

/-- Uniform convergence on $[0, 1]$ of the smooth approximations `figTwoRDEApprox N` to
`figTwoRDESolution` as $N \to \infty$. -/
theorem tendstoUniformly_figTwoRDEApprox :
    TendstoUniformly (fun N t ↦ (figTwoRDEApprox N).path t)
      (fun t ↦ figTwoRDESolution.path t) Filter.atTop := by
  have hmain := tendstoUniformly_linearRDESolution_weierstrass 2 two_le_figOneBases
    figOneExponents_pos_and_lt_one two_fifths_gt_third two_fifths_lt_figOneExponents
    figTwoVectorField figTwoInit
  exact hmain.2.2.1

/-- Quantitative geometric convergence rate $\|Y(t) - Y_N(t)\| \le C' \rho^N$ uniformly for
$t \in [0, 1]$ between `figTwoRDESolution` and `figTwoRDEApprox N`. -/
theorem exists_norm_figTwoRDESolution_sub_approx_le_geom :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∃ C' : ℝ, 0 ≤ C' ∧ ∀ (N : ℕ) (t : Set.Icc (0 : ℝ) 1),
      ‖figTwoRDESolution.path t - (figTwoRDEApprox N).path t‖ ≤ C' * ρ ^ N := by
  have hmain := tendstoUniformly_linearRDESolution_weierstrass 2 two_le_figOneBases
    figOneExponents_pos_and_lt_one two_fifths_gt_third two_fifths_lt_figOneExponents
    figTwoVectorField figTwoInit
  exact hmain.2.2.2

/-- Complete bundled Section 4 witness (`\label{ex:2x2-matrix}`, and Figure 2
`\label{fig:three-SDE-approximations}`): verifies non-commutativity $[A_0, A_1] \ne 0$, unique RDE
solution `figTwoRDESolution` at $(b_1, a_1; b_2, a_2) = (2, 18/25; 3, 3/5)$ with initial condition
$(1, 0)$, the explicit $C^1$ ODE equations for the Figure 2 approximations at $N = 4, 8, 12$ (and
all $N \in \mathbb{N}$), uniform convergence, and geometric rate $\le C' \rho^N$. -/
theorem figTwo_figure2_witness :
    (figTwoDirMatrix 0 * figTwoDirMatrix 1 - figTwoDirMatrix 1 * figTwoDirMatrix 0 ≠ 0) ∧
    IsLinearRDESolution zero_le_one figOneHolderRoughPath
      (euclidRoughContraction 2 (EuclideanSpace ℝ (Fin 2))) figTwoVectorField figTwoInit
      figTwoRDESolution ∧
    (∀ t ∈ ({4, 8, 12} : Finset ℕ), ∃ yN : ℝ → EuclideanSpace ℝ (Fin 2),
      ContDiff ℝ 1 yN ∧ (yN 0).ofLp 0 = 1 ∧ (yN 0).ofLp 1 = 0 ∧
      (∀ s : Set.Icc (0 : ℝ) 1, yN s = (figTwoRDEApprox t).path s) ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 1,
        deriv (fun u ↦ (yN u).ofLp 0) s =
          ((yN s).ofLp 1 / 3) * deriv (weierstrassCosTrunc 3 (figOneExponents 1) t) s ∧
        deriv (fun u ↦ (yN u).ofLp 1) s =
          ((yN s).ofLp 0 / 2) * deriv (weierstrassCosTrunc 2 (figOneExponents 0) t) s)) ∧
    TendstoUniformly (fun N t ↦ (figTwoRDEApprox N).path t)
      (fun t ↦ figTwoRDESolution.path t) Filter.atTop ∧
    (∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∃ C' : ℝ, 0 ≤ C' ∧ ∀ (N : ℕ) (s : Set.Icc (0 : ℝ) 1),
      ‖figTwoRDESolution.path s - (figTwoRDEApprox N).path s‖ ≤ C' * ρ ^ N) := by
  refine ⟨figTwoCommutator_ne_zero, isLinearRDESolution_figTwoRDESolution, fun N _ ↦ ?_,
    tendstoUniformly_figTwoRDEApprox, exists_norm_figTwoRDESolution_sub_approx_le_geom⟩
  obtain ⟨yN, hyN, hy0, hy1, hpath, _, hsys⟩ := figTwoRDEApprox_ode N
  exact ⟨yN, hyN, hy0, hy1, hpath, hsys⟩

end PlanarExample

end Papers.arxiv_2304_11646
