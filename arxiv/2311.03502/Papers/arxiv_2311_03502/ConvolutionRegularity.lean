module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. Jameson Graber, Ellie Matter, Rafael
   Morales, Lindsay North, "Cluster formation in iterated Mean Field Games", arXiv:2311.03502,
   https://arxiv.org/abs/2311.03502. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: P. Jameson Graber, Ellie Matter, Rafael Morales,
and Lindsay North, "Cluster formation in iterated Mean Field Games", arXiv:2311.03502 (v1),
https://arxiv.org/abs/2311.03502. Original paper copyright (c) 2023 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2311_03502/README.md.
-/

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2311_03502.BumpPotential
public import Papers.arxiv_2311_03502.Discretization
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.KantorovichRubinstein

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Regularity and Jacobians of Best-Response and One-Dimensional Equilibrium Maps

This module formalizes Section 3.1 (Proposition 3.1) and the regularity/Jacobian structure of the
one-dimensional convolution coupling in Section 3.2 of Graber, Matter, Morales, and North
(`arXiv:2311.03502v1`):

1. **Differentiability and positive definiteness of $Dy_t^\mu(x)$ (Proposition 3.1)**:
   For any regular terminal coupling `HasRegularFinalCost G` in arbitrary dimension `d` and
   `0 < t` with `t * λ₁(G) < 1`, `bestResponse G t m` is $C^1$, satisfies
   `(I + t D²_{yy} G(y_t^m(x), m)) Dy_t^m(x) = I`, and has symmetric positive-definite Jacobian
   matrix `bestResponseJacMatrix G t m x`.
2. **One-dimensional convolution coupling $G(y, \mu) = \int \varphi(y - z)\,d\mu(z)$
   (Eqs. 471, 548)**:
   We define `convolutionCost φ`, establish its spatial $C^2$ regularity, compute its first and
   second spatial derivatives, verify `HasRegularFinalCost (convolutionCost φ)` under global
   bounds on `φ'` and `φ''`, and instantiate it on `bumpPotential`
   (`hasRegularFinalCost_bumpPotential`).
3. **$C^2$ regularity and implicit Jacobian $A D\tilde{E}_n^t(\mathbf{x}) = I$ (Eqs. 521–588)**:
   We define the uniform 1D discrete equilibrium map `discreteEquilibrium1D`, establish its
   fixed-point equation `y_j + (t / n) ∑_k φ'(y_j - y_k) = x_j` and global Lipschitz continuity,
   prove its $C^2$ regularity via the inverse function theorem on `phiMap1D`, and derive the
   implicit Jacobian identity `dphiMap1D φ t (Ẽ_n^t(x)) ∘ D(Ẽ_n^t)(x) = I` with
   $A = I + \frac{t}{n} B$.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology Matrix ENNReal NNReal ContDiff

namespace Papers.arxiv_2311_03502

/-! ### 1. Differentiability and Positive Definiteness of `Dy_t^μ(x)` (Proposition 3.1) -/

section BestResponseDerivative

variable {d : ℕ} {G : EuclideanSpace ℝ (Fin d) → W1Space d → ℝ}

/-- Stationarity map `F_m(y) = y + t • gradG G y m` whose inverse is `bestResponse G t m`. -/
def bestResponseInvMap (G : EuclideanSpace ℝ (Fin d) → W1Space d → ℝ)
    (t : ℝ) (m : W1Space d) (y : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  y + t • gradG G y m

theorem contDiff_gradG (hG : HasRegularFinalCost G) (m : W1Space d) :
    ContDiff ℝ 1 (fun y ↦ gradG G y m) := by
  have h1 : ContDiff ℝ 1 (fderiv ℝ (fun z ↦ G z m)) :=
    (hG.contDiff_left m).fderiv_right (by norm_num)
  exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.contDiff.comp h1

theorem contDiff_bestResponseInvMap (hG : HasRegularFinalCost G) (t : ℝ) (m : W1Space d) :
    ContDiff ℝ 1 (bestResponseInvMap G t m) :=
  contDiff_id.add ((contDiff_gradG hG m).const_smul t)

theorem hasFDerivAt_bestResponseInvMap (hG : HasRegularFinalCost G) (t : ℝ) (m : W1Space d)
    (y : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (bestResponseInvMap G t m)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) +
        t • fderiv ℝ (fun z ↦ gradG G z m) y) y := by
  have hg : HasFDerivAt (fun z ↦ gradG G z m) (fderiv ℝ (fun z ↦ gradG G z m) y) y :=
    ((contDiff_gradG hG m).differentiable one_ne_zero).differentiableAt.hasFDerivAt
  exact (hasFDerivAt_id y).add (hg.const_smul t)

theorem fderiv_bestResponseInvMap (hG : HasRegularFinalCost G) (t : ℝ) (m : W1Space d)
    (y : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (bestResponseInvMap G t m) y =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) +
        t • fderiv ℝ (fun z ↦ gradG G z m) y :=
  (hasFDerivAt_bestResponseInvMap hG t m y).fderiv

/-- Strong positivity `⟪v, DF_m(y) v⟫ ≥ (1 - t λ₁(G)) ‖v‖²` of the differential of
`bestResponseInvMap G t m`. -/
theorem inner_fderiv_bestResponseInvMap_ge (hG : HasRegularFinalCost G)
    {t : ℝ} (ht_pos : 0 < t) (_ht_lam : t * hG.hypomonotoneConst < 1)
    (m : W1Space d) (y v : EuclideanSpace ℝ (Fin d)) :
    (1 - t * hG.hypomonotoneConst) * ‖v‖ ^ 2 ≤
      inner ℝ v (fderiv ℝ (bestResponseInvMap G t m) y v) := by
  rw [fderiv_bestResponseInvMap hG t m y]
  simp only [add_apply, ContinuousLinearMap.coe_id', id_eq,
    smul_apply, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq]
  have hhyp := hG.inner_hess_add_nonneg y m v
  have hmul : 0 ≤ t * (inner ℝ v (fderiv ℝ (fun z ↦ gradG G z m) y v) +
      hG.hypomonotoneConst * ‖v‖ ^ 2) :=
    mul_nonneg ht_pos.le hhyp
  linarith

/-- Symmetry of the Hessian operator `fderiv ℝ (fun z ↦ gradG G z m) y` with respect to the
Euclidean inner product. -/
theorem inner_fderiv_gradG_symm (hG : HasRegularFinalCost G) (m : W1Space d)
    (y u v : EuclideanSpace ℝ (Fin d)) :
    inner ℝ (fderiv ℝ (fun z ↦ gradG G z m) y u) v =
      inner ℝ u (fderiv ℝ (fun z ↦ gradG G z m) y v) := by
  have h2 : ContDiffAt ℝ 2 (fun z ↦ G z m) y := (hG.contDiff_left m).contDiffAt
  have hsymm := h2.isSymmSndFDerivAt (by simp)
  have hdiff1 : DifferentiableAt ℝ (fderiv ℝ (fun z ↦ G z m)) y :=
    ((hG.contDiff_left m).fderiv_right (by norm_num) |>.differentiable one_ne_zero).differentiableAt
  let toE : (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.toContinuousLinearMap
  have hfg : fderiv ℝ (fun z ↦ gradG G z m) y =
      toE.comp (fderiv ℝ (fderiv ℝ (fun z ↦ G z m)) y) :=
    (toE.hasFDerivAt.comp y hdiff1.hasFDerivAt).fderiv
  rw [hfg, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  change inner ℝ ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm
      (fderiv ℝ (fderiv ℝ (fun z ↦ G z m)) y u)) v =
    inner ℝ u ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm
      (fderiv ℝ (fderiv ℝ (fun z ↦ G z m)) y v))
  rw [InnerProductSpace.toDual_symm_apply, real_inner_comm, InnerProductSpace.toDual_symm_apply]
  exact hsymm.eq u v

/-- Convert a linear operator on `EuclideanSpace ℝ (Fin n)` whose quadratic form is strictly
positive on nonzero vectors into a `ContinuousLinearEquiv`. -/
noncomputable def invertibleOfInnerPos {n : ℕ}
    (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (hpos : ∀ v : EuclideanSpace ℝ (Fin n), v ≠ 0 → 0 < inner ℝ v (L v)) :
    EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) := by
  have hinj : Function.Injective L.toLinearMap := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    by_contra hv0
    have h1 := hpos v hv0
    have h2 : L v = 0 := LinearMap.mem_ker.mp hv
    rw [h2, inner_zero_right] at h1
    exact lt_irrefl 0 h1
  have hbij : Function.Bijective L.toLinearMap :=
    ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  exact LinearEquiv.toContinuousLinearEquiv (LinearEquiv.ofBijective L.toLinearMap hbij)

/-- **Proposition 3.1 (Part 1)**: `bestResponse G t m` is $C^1$ on `EuclideanSpace ℝ (Fin d)`. -/
theorem contDiff_bestResponse (hG : HasRegularFinalCost G)
    {t : ℝ} (ht_pos : 0 < t) (ht_lam : t * hG.hypomonotoneConst < 1)
    (m : W1Space d) :
    ContDiff ℝ 1 (bestResponse G t m) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  let y := bestResponse G t m x
  let L := fderiv ℝ (bestResponseInvMap G t m) y
  have hLpos : ∀ v : EuclideanSpace ℝ (Fin d), v ≠ 0 → 0 < inner ℝ v (L v) := by
    intro v hv
    have h1 := inner_fderiv_bestResponseInvMap_ge hG ht_pos ht_lam m y v
    have h2 : 0 < (1 - t * hG.hypomonotoneConst) * ‖v‖ ^ 2 :=
      mul_pos (sub_pos.mpr ht_lam) (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hv))
    exact h2.trans_le h1
  let e : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
    invertibleOfInnerPos L hLpos
  have hf_cd : ContDiffAt ℝ 1 (bestResponseInvMap G t m) y :=
    (contDiff_bestResponseInvMap hG t m).contDiffAt
  have hf_deriv : HasFDerivAt (bestResponseInvMap G t m) (e : _ →L[ℝ] _) y :=
    (contDiff_bestResponseInvMap hG t m).differentiable one_ne_zero |>.differentiableAt.hasFDerivAt
  have hf_strict : HasStrictFDerivAt (bestResponseInvMap G t m) (e : _ →L[ℝ] _) y :=
    hf_cd.hasStrictFDerivAt hf_deriv one_ne_zero
  have hinv_cd : ContDiffAt ℝ 1 (hf_cd.localInverse hf_deriv one_ne_zero)
      (bestResponseInvMap G t m y) :=
    hf_cd.to_localInverse hf_deriv one_ne_zero
  have hxy : bestResponseInvMap G t m y = x := bestResponse_spec hG ht_pos ht_lam m x
  rw [hxy] at hinv_cd
  refine hinv_cd.congr_of_eventuallyEq ?_
  have hnhds : ∀ᶠ z in 𝓝 x,
      hf_cd.localInverse hf_deriv one_ne_zero z = bestResponse G t m z := by
    have hopen := hf_strict.eventually_right_inverse
    rw [hxy] at hopen
    filter_upwards [hopen] with z hz
    have hspec : bestResponseInvMap G t m (hf_cd.localInverse hf_deriv one_ne_zero z) = z := hz
    exact eq_bestResponse_of_critPt hG ht_pos ht_lam m hspec
  exact hnhds.mono fun z hz ↦ hz.symm

/-- **Proposition 3.1 (Part 2 — Eq. 491)**: implicit derivative identity
`(I + t D_y(gradG G (bestResponse G t m x) m)) ∘ Dy_t^m(x) = I`. -/
theorem fderiv_bestResponse_comp_eq_id (hG : HasRegularFinalCost G)
    {t : ℝ} (ht_pos : 0 < t) (ht_lam : t * hG.hypomonotoneConst < 1)
    (m : W1Space d) (x : EuclideanSpace ℝ (Fin d)) :
    (fderiv ℝ (bestResponseInvMap G t m) (bestResponse G t m x)).comp
        (fderiv ℝ (bestResponse G t m) x) =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) := by
  have hcomp : bestResponseInvMap G t m ∘ bestResponse G t m = id := by
    ext z i
    exact congrArg (fun w : EuclideanSpace ℝ (Fin d) ↦ w i)
      (bestResponse_spec hG ht_pos ht_lam m z)
  have hd1 : DifferentiableAt ℝ (bestResponseInvMap G t m) (bestResponse G t m x) :=
    ((contDiff_bestResponseInvMap hG t m).differentiable one_ne_zero).differentiableAt
  have hd2 : DifferentiableAt ℝ (bestResponse G t m) x :=
    ((contDiff_bestResponse hG ht_pos ht_lam m).differentiable one_ne_zero).differentiableAt
  rw [← fderiv_comp x hd1 hd2, hcomp, fderiv_id]

/-- Jacobian matrix `Dy_t^m(x)` in standard `Fin d` coordinates. -/
def bestResponseJacMatrix (G : EuclideanSpace ℝ (Fin d) → W1Space d → ℝ)
    (t : ℝ) (m : W1Space d) (x : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  LinearMap.toMatrix'
    ((WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).toLinearMap.comp
      ((fderiv ℝ (bestResponse G t m) x).toLinearMap.comp
        (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.toLinearMap))

/-- **Proposition 3.1 (Part 3 — symmetry)**: the Jacobian matrix `Dy_t^m(x)` is symmetric. -/
theorem isSymm_bestResponseJacMatrix (hG : HasRegularFinalCost G)
    {t : ℝ} (ht_pos : 0 < t) (ht_lam : t * hG.hypomonotoneConst < 1)
    (m : W1Space d) (x : EuclideanSpace ℝ (Fin d)) :
    (bestResponseJacMatrix G t m x).IsSymm := by
  let y := bestResponse G t m x
  let A := fderiv ℝ (bestResponseInvMap G t m) y
  let D := fderiv ℝ (bestResponse G t m) x
  have hAD : A.comp D = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) :=
    fderiv_bestResponse_comp_eq_id hG ht_pos ht_lam m x
  have hAsymm : ∀ u v : EuclideanSpace ℝ (Fin d), inner ℝ (A u) v = inner ℝ u (A v) := by
    intro u v
    dsimp [A]
    rw [fderiv_bestResponseInvMap hG t m y]
    simp only [add_apply, ContinuousLinearMap.coe_id', id_eq,
      smul_apply, inner_add_left, inner_add_right, inner_smul_left,
      inner_smul_right, RCLike.conj_to_real]
    rw [inner_fderiv_gradG_symm hG m y u v]
  have hDsymm : ∀ u v : EuclideanSpace ℝ (Fin d), inner ℝ (D u) v = inner ℝ u (D v) := by
    intro u v
    have h1 : A (D u) = u := by
      have := congrArg (fun f ↦ f u) hAD
      simpa using this
    have h2 : A (D v) = v := by
      have := congrArg (fun f ↦ f v) hAD
      simpa using this
    calc inner ℝ (D u) v
        = inner ℝ (D u) (A (D v)) := by rw [h2]
      _ = inner ℝ (A (D u)) (D v) := (hAsymm (D u) (D v)).symm
      _ = inner ℝ u (D v) := by rw [h1]
  ext i j
  simp only [Matrix.transpose_apply, bestResponseJacMatrix, LinearMap.toMatrix'_apply,
    LinearMap.comp_apply, LinearEquiv.coe_coe, ContinuousLinearMap.coe_coe]
  let ei := EuclideanSpace.single i (1 : ℝ)
  let ej := EuclideanSpace.single j (1 : ℝ)
  have hei : (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm (Pi.single i (1 : ℝ)) = ei := rfl
  have hej : (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm (Pi.single j (1 : ℝ)) = ej := rfl
  rw [hei, hej]
  have hi : (D ej).ofLp i = inner ℝ ei (D ej) := by
    simp [ei, EuclideanSpace.inner_single_left]
  have hj : (D ei).ofLp j = inner ℝ ej (D ei) := by
    simp [ej, EuclideanSpace.inner_single_left]
  change (D ei).ofLp j = (D ej).ofLp i
  rw [hj, hi, real_inner_comm, hDsymm]

/-- **Proposition 3.1 (Part 4 — positive definiteness)**: the Jacobian matrix `Dy_t^m(x)` is
symmetric positive definite (`Matrix.PosDef`). -/
theorem posDef_bestResponseJacMatrix (hG : HasRegularFinalCost G)
    {t : ℝ} (ht_pos : 0 < t) (ht_lam : t * hG.hypomonotoneConst < 1)
    (m : W1Space d) (x : EuclideanSpace ℝ (Fin d)) :
    (bestResponseJacMatrix G t m x).PosDef := by
  let y := bestResponse G t m x
  let A := fderiv ℝ (bestResponseInvMap G t m) y
  let D := fderiv ℝ (bestResponse G t m) x
  have hAD : A.comp D = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) :=
    fderiv_bestResponse_comp_eq_id hG ht_pos ht_lam m x
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨isSymm_bestResponseJacMatrix hG ht_pos ht_lam m x, fun v hv ↦ ?_⟩
  let w : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 v
  have hw0 : w ≠ 0 := by
    intro h0
    apply hv
    ext i
    exact congrArg (fun z : EuclideanSpace ℝ (Fin d) ↦ z i) h0
  let u : EuclideanSpace ℝ (Fin d) := D w
  have hu_eq : A u = w := by
    have := congrArg (fun f ↦ f w) hAD
    simpa [u] using this
  have hu0 : u ≠ 0 := by
    intro h0
    apply hw0
    rw [← hu_eq, h0, map_zero]
  have hinner_pos : 0 < inner ℝ u (A u) := by
    have h1 := inner_fderiv_bestResponseInvMap_ge hG ht_pos ht_lam m y u
    have h2 : 0 < (1 - t * hG.hypomonotoneConst) * ‖u‖ ^ 2 :=
      mul_pos (sub_pos.mpr ht_lam) (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hu0))
    exact h2.trans_le h1
  have hquad : star v ⬝ᵥ (bestResponseJacMatrix G t m x).mulVec v = inner ℝ w (D w) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [bestResponseJacMatrix, w, LinearMap.toMatrix'_mulVec, LinearMap.comp_apply,
      LinearEquiv.coe_coe, ContinuousLinearMap.coe_coe, WithLp.linearEquiv_apply,
      WithLp.linearEquiv_symm_apply, star_trivial, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  rw [hquad]
  have hcomm : inner ℝ w (D w) = inner ℝ u (A u) := by
    change inner ℝ w u = inner ℝ u (A u)
    rw [← hu_eq, real_inner_comm]
  rwa [hcomm]

end BestResponseDerivative

/-! ### 2. One-Dimensional Convolution Coupling and `C^2` Regularity of `Ẽ_n^t` -/

section OneDimConvolution

private lemma contDiff_deriv_of_succ {n : ℕ} {φ : ℝ → ℝ} (hφ : ContDiff ℝ (n + 1) φ) :
    ContDiff ℝ n (deriv φ) := by
  have h1 : ContDiff ℝ n (fun x : ℝ ↦ fderiv ℝ φ x 1) :=
    (hφ.fderiv_right (by norm_num)).clm_apply contDiff_const
  have heq : (fun x : ℝ ↦ fderiv ℝ φ x 1) = deriv φ := by
    ext x
    rw [fderiv_eq_smul_deriv]
    simp
  rwa [heq] at h1

/-- Canonical scalar projection `EuclideanSpace ℝ (Fin 1) → ℝ`. -/
def toScalar1D (x : EuclideanSpace ℝ (Fin 1)) : ℝ := x 0

/-- Canonical embedding `ℝ → EuclideanSpace ℝ (Fin 1)`. -/
def ofScalar1D (a : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 (fun _ : Fin 1 ↦ a)

@[simp] theorem toScalar1D_ofScalar1D (a : ℝ) : toScalar1D (ofScalar1D a) = a := rfl

@[simp] theorem ofScalar1D_toScalar1D (x : EuclideanSpace ℝ (Fin 1)) :
    ofScalar1D (toScalar1D x) = x := by
  ext i
  rw [Subsingleton.elim i 0]
  rfl

@[simp] theorem toScalar1D_add (x y : EuclideanSpace ℝ (Fin 1)) :
    toScalar1D (x + y) = toScalar1D x + toScalar1D y := rfl

@[simp] theorem toScalar1D_sub (x y : EuclideanSpace ℝ (Fin 1)) :
    toScalar1D (x - y) = toScalar1D x - toScalar1D y := rfl

theorem norm_eq_abs_toScalar1D (x : EuclideanSpace ℝ (Fin 1)) :
    ‖x‖ = |toScalar1D x| := by
  have hsq : ‖x‖ ^ 2 = |toScalar1D x| ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [toScalar1D]
  have h := congrArg Real.sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (abs_nonneg _)] at h

/-- Continuous linear map `EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ` given by `toScalar1D`. -/
def toScalar1DCLM : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).comp
    (WithLp.linearEquiv 2 ℝ (Fin 1 → ℝ)).toContinuousLinearMap

@[simp] theorem toScalar1DCLM_apply (x : EuclideanSpace ℝ (Fin 1)) :
    toScalar1DCLM x = toScalar1D x := rfl

/-- Pairwise convolution terminal coupling `G(y, m) = ∫ φ(y - z) dm(z)` on `ℝ` (Eq. 471). -/
def convolutionCost (φ : ℝ → ℝ) (y : EuclideanSpace ℝ (Fin 1)) (m : W1Space 1) : ℝ :=
  ∫ z : EuclideanSpace ℝ (Fin 1), φ (toScalar1D y - toScalar1D z)
    ∂((m : ProbabilityMeasure (EuclideanSpace ℝ (Fin 1))) :
      Measure (EuclideanSpace ℝ (Fin 1)))

theorem convolutionCost_def (φ : ℝ → ℝ) (y : EuclideanSpace ℝ (Fin 1)) (m : W1Space 1) :
    convolutionCost φ y m =
      ∫ z : EuclideanSpace ℝ (Fin 1), φ (toScalar1D y - toScalar1D z)
        ∂((m : ProbabilityMeasure (EuclideanSpace ℝ (Fin 1))) :
          Measure (EuclideanSpace ℝ (Fin 1))) :=
  rfl

/-- Convert `x : EuclideanSpace ℝ (Fin n)` into an `n`-tuple of `1`-dimensional particles. -/
def toParticles1D {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    Fin n → EuclideanSpace ℝ (Fin 1) :=
  fun j ↦ ofScalar1D (x j)

/-- Convert an `n`-tuple of `1`-dimensional particles into `EuclideanSpace ℝ (Fin n)`. -/
def ofParticles1D {n : ℕ} (z : Fin n → EuclideanSpace ℝ (Fin 1)) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun j ↦ toScalar1D (z j))

@[simp] theorem ofParticles1D_toParticles1D {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    ofParticles1D (toParticles1D x) = x := by
  ext j
  rfl

@[simp] theorem toParticles1D_ofParticles1D {n : ℕ} (z : Fin n → EuclideanSpace ℝ (Fin 1)) :
    toParticles1D (ofParticles1D z) = z := by
  ext j i
  rw [Subsingleton.elim i 0]
  rfl

theorem dist_toParticles1D_le_norm {n : ℕ} (x x' : EuclideanSpace ℝ (Fin n)) :
    dist (toParticles1D x) (toParticles1D x') ≤ ‖x - x'‖ := by
  rw [dist_eq_norm, pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  intro j
  have h1 : ‖(toParticles1D x - toParticles1D x') j‖ = |(x - x') j| := by
    change ‖toParticles1D x j - toParticles1D x' j‖ = |(x - x') j|
    rw [norm_eq_abs_toScalar1D]
    rfl
  rw [h1]
  exact PiLp.norm_apply_le (x - x') j

theorem norm_ofParticles1D_sub_le {n : ℕ} (z z' : Fin n → EuclideanSpace ℝ (Fin 1)) :
    ‖ofParticles1D z - ofParticles1D z'‖ ≤ √n * dist z z' := by
  have hsq : ‖ofParticles1D z - ofParticles1D z'‖ ^ 2 ≤ (√n * dist z z') ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    calc ∑ j : Fin n, (ofParticles1D z j - ofParticles1D z' j) ^ 2
        = ∑ j : Fin n, ‖z j - z' j‖ ^ 2 := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [norm_eq_abs_toScalar1D, sq_abs]
            rfl
      _ ≤ ∑ _j : Fin n, dist z z' ^ 2 := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            rw [dist_eq_norm]
            exact sq_le_sq.mpr (by
              rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)]
              exact norm_le_pi_norm (z - z') j)
      _ = (n : ℝ) * dist z z' ^ 2 := by simp
  nlinarith [norm_nonneg (ofParticles1D z - ofParticles1D z'),
    mul_nonneg (Real.sqrt_nonneg n) (dist_nonneg (x := z) (y := z'))]

/-- Evaluation of `convolutionCost φ` on a uniform empirical measure `uniformW1 (toParticles1D x)`
(Eq. 548): `g(y, x) = n⁻¹ ∑_k φ(y - x_k)`. -/
theorem convolutionCost_uniformW1 {n : ℕ} [NeZero n] (φ : ℝ → ℝ) (y : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    convolutionCost φ (ofScalar1D y) (uniformW1 (toParticles1D x)) =
      (n : ℝ)⁻¹ * ∑ k : Fin n, φ (y - x k) := by
  rw [convolutionCost_def, coe_measure_uniformW1, uniformProbMeasure_def,
    integral_finiteProbMeasure (toParticles1D x) isWeightVec_uniform.1]
  simp only [Fintype.card_fin, toScalar1D_ofScalar1D, toParticles1D, smul_eq_mul,
    ← Finset.mul_sum]

private lemma lipschitzWith_of_abs_deriv_le {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ x : ℝ, |deriv f x| ≤ M) :
    LipschitzWith ⟨M, hM0⟩ f :=
  lipschitzWith_of_nnNorm_deriv_le hf fun x ↦ by
    change (‖deriv f x‖₊ : ℝ) ≤ M
    rw [coe_nnNorm, Real.norm_eq_abs]
    exact hM x

private lemma integrable_comp_sub_of_abs_deriv_le {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ x : ℝ, |deriv f x| ≤ M)
    (m : W1Space 1) (u : ℝ) :
    Integrable (fun z : EuclideanSpace ℝ (Fin 1) ↦ f (u - toScalar1D z))
      ((m : ProbabilityMeasure (EuclideanSpace ℝ (Fin 1))) :
        Measure (EuclideanSpace ℝ (Fin 1))) := by
  have hlip_f : LipschitzWith ⟨M, hM0⟩ f := lipschitzWith_of_abs_deriv_le hf hM0 hM
  have hlin : LipschitzWith 1 (fun z : EuclideanSpace ℝ (Fin 1) ↦ u - toScalar1D z) := by
    refine LipschitzWith.of_dist_le_mul fun z z' ↦ ?_
    rw [Real.dist_eq, dist_eq_norm, norm_eq_abs_toScalar1D, NNReal.coe_one, one_mul]
    have : (u - toScalar1D z) - (u - toScalar1D z') = -(toScalar1D (z - z')) := by simp
    rw [this, abs_neg]
  have hlip_u : LipschitzWith ⟨M, hM0⟩ (fun z : EuclideanSpace ℝ (Fin 1) ↦ f (u - toScalar1D z)) :=
    mul_one (⟨M, hM0⟩ : ℝ≥0) ▸ hlip_f.comp hlin
  exact (TauCeti.WassersteinSpace.hasFiniteMoment m).integrable_of_lipschitzWith hlip_u

private lemma abs_integral_sub_integral_le_of_lipschitz {f : ℝ → ℝ}
    (hf : Differentiable ℝ f) {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ x : ℝ, |deriv f x| ≤ M)
    (m m' : W1Space 1) :
    |∫ z : EuclideanSpace ℝ (Fin 1), f (toScalar1D z)
        ∂((m : ProbabilityMeasure (EuclideanSpace ℝ (Fin 1))) :
          Measure (EuclideanSpace ℝ (Fin 1))) -
      ∫ z : EuclideanSpace ℝ (Fin 1), f (toScalar1D z)
        ∂((m' : ProbabilityMeasure (EuclideanSpace ℝ (Fin 1))) :
          Measure (EuclideanSpace ℝ (Fin 1)))| ≤ M * dist m m' := by
  let μ := ((m : ProbabilityMeasure (EuclideanSpace ℝ (Fin 1))) :
    Measure (EuclideanSpace ℝ (Fin 1)))
  let ν := ((m' : ProbabilityMeasure (EuclideanSpace ℝ (Fin 1))) :
    Measure (EuclideanSpace ℝ (Fin 1)))
  have hμ_prob : IsProbabilityMeasure μ := (m : ProbabilityMeasure (EuclideanSpace ℝ (Fin 1))).2
  have hν_prob : IsProbabilityMeasure ν := (m' : ProbabilityMeasure (EuclideanSpace ℝ (Fin 1))).2
  have hlip_f : LipschitzWith ⟨M, hM0⟩ f := lipschitzWith_of_abs_deriv_le hf hM0 hM
  have hlip_comp : LipschitzWith ⟨M, hM0⟩
      (fun z : EuclideanSpace ℝ (Fin 1) ↦ f (toScalar1D z)) := by
    refine LipschitzWith.of_dist_le_mul fun z z' ↦ ?_
    rw [Real.dist_eq, dist_eq_norm, norm_eq_abs_toScalar1D]
    exact hlip_f.dist_le_mul (toScalar1D z) (toScalar1D z')
  by_cases hM_zero : M = 0
  · subst hM_zero
    have hconst : ∀ z : EuclideanSpace ℝ (Fin 1), f (toScalar1D z) = f 0 := by
      intro z
      have h0 := hlip_f.dist_le_mul (toScalar1D z) 0
      change dist (f (toScalar1D z)) (f 0) ≤ 0 * dist (toScalar1D z) 0 at h0
      simp only [zero_mul, dist_le_zero] at h0
      exact h0
    simp [hconst, integral_const]
  · have hM_pos : 0 < M := lt_of_le_of_ne hM0 (Ne.symm hM_zero)
    let g : EuclideanSpace ℝ (Fin 1) → ℝ := fun z ↦ M⁻¹ * f (toScalar1D z)
    have hlip_g : LipschitzWith 1 g := by
      refine LipschitzWith.of_dist_le_mul fun z z' ↦ ?_
      rw [Real.dist_eq, NNReal.coe_one, one_mul]
      have h1 : M⁻¹ * f (toScalar1D z) - M⁻¹ * f (toScalar1D z') =
          M⁻¹ * (f (toScalar1D z) - f (toScalar1D z')) := by ring
      rw [h1, abs_mul, abs_of_pos (inv_pos.mpr hM_pos)]
      calc M⁻¹ * |f (toScalar1D z) - f (toScalar1D z')|
          ≤ M⁻¹ * (M * dist z z') :=
            mul_le_mul_of_nonneg_left (hlip_comp.dist_le_mul z z') (inv_nonneg.mpr hM0)
        _ = dist z z' := by field_simp [hM_pos.ne']
    have hint1 : Integrable g μ :=
      ((TauCeti.WassersteinSpace.hasFiniteMoment m).integrable_of_lipschitzWith hlip_comp).const_mul
        M⁻¹
    have hint2 : Integrable g ν :=
      ((TauCeti.WassersteinSpace.hasFiniteMoment m').integrable_of_lipschitzWith
        hlip_comp).const_mul M⁻¹
    have hfin1 : TauCeti.wassersteinEDist 1 μ ν ≠ ⊤ := by
      rw [← TauCeti.WassersteinSpace.edist_def]
      exact edist_ne_top m m'
    have hfin2 : TauCeti.wassersteinEDist 1 ν μ ≠ ⊤ := by
      rw [← TauCeti.WassersteinSpace.edist_def]
      exact edist_ne_top m' m
    have hbound1 : ∫ z, g z ∂μ - ∫ z, g z ∂ν ≤ dist m m' := by
      have hkr := TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one
        (μ := μ) (ν := ν) hlip_g hint1 hint2
      rw [TauCeti.WassersteinSpace.dist_def]
      by_cases hnonneg : 0 ≤ ∫ z, g z ∂μ - ∫ z, g z ∂ν
      · exact (ENNReal.ofReal_le_iff_le_toReal hfin1).mp hkr
      · push Not at hnonneg
        exact hnonneg.le.trans ENNReal.toReal_nonneg
    have hbound2 : ∫ z, g z ∂ν - ∫ z, g z ∂μ ≤ dist m m' := by
      have hkr := TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one
        (μ := ν) (ν := μ) hlip_g hint2 hint1
      rw [dist_comm, TauCeti.WassersteinSpace.dist_def]
      by_cases hnonneg : 0 ≤ ∫ z, g z ∂ν - ∫ z, g z ∂μ
      · exact (ENNReal.ofReal_le_iff_le_toReal hfin2).mp hkr
      · push Not at hnonneg
        exact hnonneg.le.trans ENNReal.toReal_nonneg
    have hdiff : ∫ z, g z ∂μ - ∫ z, g z ∂ν =
        M⁻¹ * (∫ z, f (toScalar1D z) ∂μ - ∫ z, f (toScalar1D z) ∂ν) := by
      simp only [g, integral_const_mul]
      ring
    have hdiff' : ∫ z, g z ∂ν - ∫ z, g z ∂μ =
        -(M⁻¹ * (∫ z, f (toScalar1D z) ∂μ - ∫ z, f (toScalar1D z) ∂ν)) := by
      linarith
    rw [hdiff] at hbound1
    rw [hdiff'] at hbound2
    have habs : |M⁻¹ * (∫ z, f (toScalar1D z) ∂μ - ∫ z, f (toScalar1D z) ∂ν)| ≤ dist m m' :=
      abs_le.mpr ⟨by linarith, hbound1⟩
    rw [abs_mul, abs_of_pos (inv_pos.mpr hM_pos)] at habs
    change |∫ z, f (toScalar1D z) ∂μ - ∫ z, f (toScalar1D z) ∂ν| ≤ M * dist m m'
    calc |∫ z, f (toScalar1D z) ∂μ - ∫ z, f (toScalar1D z) ∂ν|
        = M * (M⁻¹ * |∫ z, f (toScalar1D z) ∂μ - ∫ z, f (toScalar1D z) ∂ν|) := by
          field_simp [hM_pos.ne']
      _ ≤ M * dist m m' := mul_le_mul_of_nonneg_left habs hM0

private lemma hasDerivAt_integral_comp_sub {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    (hf'_cont : Continuous (deriv f))
    {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ x : ℝ, |deriv f x| ≤ M)
    (m : W1Space 1) (u : ℝ) :
    HasDerivAt
      (fun v : ℝ ↦ ∫ z : EuclideanSpace ℝ (Fin 1), f (v - toScalar1D z)
        ∂((m : ProbabilityMeasure (EuclideanSpace ℝ (Fin 1))) :
          Measure (EuclideanSpace ℝ (Fin 1))))
      (∫ z : EuclideanSpace ℝ (Fin 1), deriv f (u - toScalar1D z)
        ∂((m : ProbabilityMeasure (EuclideanSpace ℝ (Fin 1))) :
          Measure (EuclideanSpace ℝ (Fin 1))))
      u := by
  let μ := ((m : ProbabilityMeasure (EuclideanSpace ℝ (Fin 1))) :
    Measure (EuclideanSpace ℝ (Fin 1)))
  have : IsProbabilityMeasure μ := (m : ProbabilityMeasure (EuclideanSpace ℝ (Fin 1))).2
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds u zero_lt_one)
    (Eventually.of_forall fun v ↦
      ((hf.continuous.comp (continuous_const.sub toScalar1DCLM.continuous)).aestronglyMeasurable :
        AEStronglyMeasurable (fun z : EuclideanSpace ℝ (Fin 1) ↦ f (v - toScalar1D z)) μ))
    (integrable_comp_sub_of_abs_deriv_le hf hM0 hM m u)
    ((hf'_cont.comp (continuous_const.sub toScalar1DCLM.continuous)).aestronglyMeasurable)
    (ae_of_all _ fun z v _ ↦ by
      simpa [Real.norm_eq_abs] using hM (v - toScalar1D z))
    (integrable_const M)
    (ae_of_all _ fun z v _ ↦ by
      have hd1 : HasDerivAt (fun w : ℝ ↦ w - toScalar1D z) 1 v :=
        (hasDerivAt_id v).sub_const _
      have hd0 := hf.differentiableAt.hasDerivAt.comp v hd1
      change HasDerivAt (fun w : ℝ ↦ f (w - toScalar1D z)) (deriv f (v - toScalar1D z) * 1) v at hd0
      rw [mul_one] at hd0
      exact hd0)).2

/-- `convolutionCost φ · m` is `C^2` whenever `φ` is `C^2` with globally bounded `φ'` and `φ''`. -/
theorem contDiff_convolutionCost_left {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ)
    {M₁ : ℝ} (hM₁0 : 0 ≤ M₁) (hM₁ : ∀ x : ℝ, |deriv φ x| ≤ M₁)
    {M₂ : ℝ} (hM₂0 : 0 ≤ M₂) (hM₂ : ∀ x : ℝ, |deriv (deriv φ) x| ≤ M₂)
    (m : W1Space 1) :
    ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin 1) ↦ convolutionCost φ y m) := by
  let μ := ((m : ProbabilityMeasure (EuclideanSpace ℝ (Fin 1))) :
    Measure (EuclideanSpace ℝ (Fin 1)))
  have : IsProbabilityMeasure μ := (m : ProbabilityMeasure (EuclideanSpace ℝ (Fin 1))).2
  have hφ' : ContDiff ℝ 1 (deriv φ) := contDiff_deriv_of_succ hφ
  have hφ'' : ContDiff ℝ 0 (deriv (deriv φ)) := contDiff_deriv_of_succ hφ'
  let g : ℝ → ℝ := fun u ↦ ∫ z : EuclideanSpace ℝ (Fin 1), φ (u - toScalar1D z) ∂μ
  let g₁ : ℝ → ℝ := fun u ↦ ∫ z : EuclideanSpace ℝ (Fin 1), deriv φ (u - toScalar1D z) ∂μ
  let g₂ : ℝ → ℝ := fun u ↦ ∫ z : EuclideanSpace ℝ (Fin 1), deriv (deriv φ) (u - toScalar1D z) ∂μ
  have hg_deriv : ∀ u : ℝ, HasDerivAt g (g₁ u) u :=
    hasDerivAt_integral_comp_sub (hφ.differentiable (by decide))
      hφ'.continuous hM₁0 hM₁ m
  have hg₁_deriv : ∀ u : ℝ, HasDerivAt g₁ (g₂ u) u :=
    hasDerivAt_integral_comp_sub (hφ'.differentiable one_ne_zero)
      hφ''.continuous hM₂0 hM₂ m
  have hg₂_cont : Continuous g₂ := by
    refine continuous_of_dominated
      (fun u ↦ (hφ''.continuous.comp (continuous_const.sub
        toScalar1DCLM.continuous)).aestronglyMeasurable)
      (fun u ↦ ae_of_all _ fun z ↦ by
        simpa [Real.norm_eq_abs] using hM₂ (u - toScalar1D z))
      (integrable_const M₂)
      (ae_of_all _ fun z ↦ hφ''.continuous.comp (continuous_id.sub continuous_const))
  have hg₁_cd : ContDiff ℝ 1 g₁ := by
    rw [show (1 : WithTop ℕ∞) = (0 : ℕ) + 1 from rfl, contDiff_succ_iff_deriv]
    refine ⟨fun u ↦ (hg₁_deriv u).differentiableAt, fun h ↦ by simp at h, ?_⟩
    have h2 : deriv g₁ = g₂ := funext fun v ↦ (hg₁_deriv v).deriv
    rw [h2]
    exact contDiff_zero.mpr hg₂_cont
  have hg_cd2 : ContDiff ℝ 2 g := by
    rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 from rfl, contDiff_succ_iff_deriv]
    refine ⟨fun u ↦ (hg_deriv u).differentiableAt, fun h ↦ by simp at h, ?_⟩
    have h1 : deriv g = g₁ := funext fun v ↦ (hg_deriv v).deriv
    rwa [h1]
  exact hg_cd2.comp toScalar1DCLM.contDiff

/-- First spatial derivative of `convolutionCost φ` in coordinates:
`gradG (convolutionCost φ) y m 0 = ∫ z, deriv φ (y 0 - z 0) dm(z)`. -/
theorem gradG_convolutionCost_apply {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ)
    {M₁ : ℝ} (hM₁0 : 0 ≤ M₁) (hM₁ : ∀ x : ℝ, |deriv φ x| ≤ M₁)
    (y : EuclideanSpace ℝ (Fin 1)) (m : W1Space 1) :
    gradG (convolutionCost φ) y m 0 =
      ∫ z : EuclideanSpace ℝ (Fin 1), deriv φ (toScalar1D y - toScalar1D z)
        ∂((m : ProbabilityMeasure (EuclideanSpace ℝ (Fin 1))) :
          Measure (EuclideanSpace ℝ (Fin 1))) := by
  let μ := ((m : ProbabilityMeasure (EuclideanSpace ℝ (Fin 1))) :
    Measure (EuclideanSpace ℝ (Fin 1)))
  have hφ' : ContDiff ℝ 1 (deriv φ) := contDiff_deriv_of_succ hφ
  let g : ℝ → ℝ := fun u ↦ ∫ z : EuclideanSpace ℝ (Fin 1), φ (u - toScalar1D z) ∂μ
  let g₁ : ℝ → ℝ := fun u ↦ ∫ z : EuclideanSpace ℝ (Fin 1), deriv φ (u - toScalar1D z) ∂μ
  have hg : HasDerivAt g (g₁ (toScalar1D y)) (toScalar1D y) :=
    hasDerivAt_integral_comp_sub (hφ.differentiable (by decide))
      hφ'.continuous hM₁0 hM₁ m (toScalar1D y)
  have hcomp : (fun w : EuclideanSpace ℝ (Fin 1) ↦ convolutionCost φ w m) = g ∘ toScalar1DCLM := rfl
  have hfderiv : fderiv ℝ (fun w : EuclideanSpace ℝ (Fin 1) ↦ convolutionCost φ w m) y =
      (ContinuousLinearMap.toSpanSingleton ℝ (g₁ (toScalar1D y))).comp toScalar1DCLM := by
    rw [hcomp]
    exact (hg.hasFDerivAt.comp y toScalar1DCLM.hasFDerivAt).fderiv
  have hev : fderiv ℝ (fun w : EuclideanSpace ℝ (Fin 1) ↦ convolutionCost φ w m) y
      (ofScalar1D 1) = g₁ (toScalar1D y) := by
    rw [hfderiv]
    simp
  have hinner := inner_gradG (convolutionCost φ) y (ofScalar1D 1) m
  rw [hev] at hinner
  simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, ofScalar1D] using hinner

/-- Second spatial derivative of `convolutionCost φ` in coordinates:
`(fderiv ℝ (fun z ↦ gradG (convolutionCost φ) z m) y v) 0 =
  (∫ z, deriv (deriv φ) (y 0 - z 0) dm(z)) * v 0`. -/
theorem fderiv_gradG_convolutionCost_apply {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ)
    {M₁ : ℝ} (hM₁0 : 0 ≤ M₁) (hM₁ : ∀ x : ℝ, |deriv φ x| ≤ M₁)
    {M₂ : ℝ} (hM₂0 : 0 ≤ M₂) (hM₂ : ∀ x : ℝ, |deriv (deriv φ) x| ≤ M₂)
    (y v : EuclideanSpace ℝ (Fin 1)) (m : W1Space 1) :
    (fderiv ℝ (fun z ↦ gradG (convolutionCost φ) z m) y v) 0 =
      (∫ z : EuclideanSpace ℝ (Fin 1), deriv (deriv φ) (toScalar1D y - toScalar1D z)
        ∂((m : ProbabilityMeasure (EuclideanSpace ℝ (Fin 1))) :
          Measure (EuclideanSpace ℝ (Fin 1)))) * v 0 := by
  let μ := ((m : ProbabilityMeasure (EuclideanSpace ℝ (Fin 1))) :
    Measure (EuclideanSpace ℝ (Fin 1)))
  have hφ' : ContDiff ℝ 1 (deriv φ) := contDiff_deriv_of_succ hφ
  have hφ'' : ContDiff ℝ 0 (deriv (deriv φ)) := contDiff_deriv_of_succ hφ'
  let g₁ : ℝ → ℝ := fun u ↦ ∫ z : EuclideanSpace ℝ (Fin 1), deriv φ (u - toScalar1D z) ∂μ
  let g₂ : ℝ → ℝ := fun u ↦ ∫ z : EuclideanSpace ℝ (Fin 1), deriv (deriv φ) (u - toScalar1D z) ∂μ
  have hg₁ : HasDerivAt g₁ (g₂ (toScalar1D y)) (toScalar1D y) :=
    hasDerivAt_integral_comp_sub (hφ'.differentiable one_ne_zero)
      hφ''.continuous hM₂0 hM₂ m (toScalar1D y)
  have hcomp : (fun w : EuclideanSpace ℝ (Fin 1) ↦ gradG (convolutionCost φ) w m 0) =
      g₁ ∘ toScalar1DCLM := by
    ext w
    exact gradG_convolutionCost_apply hφ hM₁0 hM₁ w m
  have hdiff : DifferentiableAt ℝ (fun z ↦ gradG (convolutionCost φ) z m) y := by
    have hcd := contDiff_convolutionCost_left hφ hM₁0 hM₁ hM₂0 hM₂ m
    have h1 : Differentiable ℝ (fun z ↦ fderiv ℝ (fun w ↦ convolutionCost φ w m) z) :=
      (hcd.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero
    exact ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1))).symm.differentiable.comp
      h1).differentiableAt
  have hfderiv0 : fderiv ℝ (fun w : EuclideanSpace ℝ (Fin 1) ↦ gradG (convolutionCost φ) w m 0) y =
      (ContinuousLinearMap.toSpanSingleton ℝ (g₂ (toScalar1D y))).comp toScalar1DCLM := by
    rw [hcomp]
    exact (hg₁.hasFDerivAt.comp y toScalar1DCLM.hasFDerivAt).fderiv
  have hfderiv_proj :
      fderiv ℝ (fun w : EuclideanSpace ℝ (Fin 1) ↦ gradG (convolutionCost φ) w m 0) y =
      toScalar1DCLM.comp (fderiv ℝ (fun z ↦ gradG (convolutionCost φ) z m) y) :=
    (toScalar1DCLM.hasFDerivAt.comp y hdiff.hasFDerivAt).fderiv
  have hev := congrArg (fun L : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ ↦ L v)
    (hfderiv_proj.symm.trans hfderiv0)
  simpa [g₂, toScalar1D, mul_comm] using hev

/-- Verification of Assumption 1.1 for any `C^2` convolution potential `φ`
with globally bounded first and second derivatives and lower bound `-lam₁ ≤ φ''`. -/
theorem hasRegularFinalCost_convolutionCost {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ)
    {M₁ : ℝ} (hM₁0 : 0 ≤ M₁) (hM₁ : ∀ x : ℝ, |deriv φ x| ≤ M₁)
    {M₂ : ℝ} (hM₂0 : 0 ≤ M₂) (hM₂ : ∀ x : ℝ, |deriv (deriv φ) x| ≤ M₂)
    {lam₁ : ℝ} (hlam₁0 : 0 ≤ lam₁) (hlam₁ : ∀ x : ℝ, -lam₁ ≤ deriv (deriv φ) x) :
    HasRegularFinalCost (convolutionCost φ) where
  continuous_uncurry := by
    rw [continuous_iff_continuousAt]
    intro ⟨y₀, m₀⟩
    rw [Metric.continuousAt_iff]
    intro ε hε
    let L : ℝ := 2 * M₁ + 1
    have hL : 0 < L := by linarith
    refine ⟨ε / L, div_pos hε hL, fun ⟨y, m⟩ hdist ↦ ?_⟩
    rw [Prod.dist_eq, max_lt_iff] at hdist
    let μ := ((m : ProbabilityMeasure (EuclideanSpace ℝ (Fin 1))) :
      Measure (EuclideanSpace ℝ (Fin 1)))
    have hμ_prob : IsProbabilityMeasure μ := (m : ProbabilityMeasure (EuclideanSpace ℝ (Fin 1))).2
    have hlip_φ : LipschitzWith ⟨M₁, hM₁0⟩ φ :=
      lipschitzWith_of_abs_deriv_le (hφ.differentiable (by decide)) hM₁0 hM₁
    have h1 : |convolutionCost φ y m - convolutionCost φ y₀ m| ≤ M₁ * dist y y₀ := by
      rw [convolutionCost_def, convolutionCost_def,
        ← integral_sub
          (integrable_comp_sub_of_abs_deriv_le (hφ.differentiable (by decide)) hM₁0 hM₁ m _)
          (integrable_comp_sub_of_abs_deriv_le (hφ.differentiable (by decide)) hM₁0 hM₁ m _)]
      calc |∫ z, (φ (toScalar1D y - toScalar1D z) - φ (toScalar1D y₀ - toScalar1D z)) ∂μ|
          ≤ ∫ z, |φ (toScalar1D y - toScalar1D z) - φ (toScalar1D y₀ - toScalar1D z)| ∂μ :=
            abs_integral_le_integral_abs
        _ ≤ ∫ _z : EuclideanSpace ℝ (Fin 1), M₁ * dist y y₀ ∂μ := by
            refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _)
              (integrable_const _) (ae_of_all _ fun z ↦ ?_)
            have hd := hlip_φ.dist_le_mul (toScalar1D y - toScalar1D z)
              (toScalar1D y₀ - toScalar1D z)
            rw [Real.dist_eq, Real.dist_eq] at hd
            have hsub : (toScalar1D y - toScalar1D z) - (toScalar1D y₀ - toScalar1D z) =
                toScalar1D (y - y₀) := by simp
            rw [hsub, ← norm_eq_abs_toScalar1D, ← dist_eq_norm] at hd
            exact hd
        _ = M₁ * dist y y₀ := by simp [integral_const]
    have h2 : |convolutionCost φ y₀ m - convolutionCost φ y₀ m₀| ≤ M₁ * dist m m₀ := by
      let f₀ : ℝ → ℝ := fun u ↦ φ (toScalar1D y₀ - u)
      have hf₀_diff : Differentiable ℝ f₀ :=
        (hφ.differentiable (by decide)).comp (differentiable_const _ |>.sub differentiable_id)
      have hf₀_bound : ∀ u : ℝ, |deriv f₀ u| ≤ M₁ := by
        intro u
        have hd : HasDerivAt f₀ (-deriv φ (toScalar1D y₀ - u)) u := by
          have hd1 : HasDerivAt (fun v : ℝ ↦ toScalar1D y₀ - v) (-1) u := by
            simpa using (hasDerivAt_id u).const_sub (toScalar1D y₀)
          have hd0 := ((hφ.differentiable (by decide)).differentiableAt.hasDerivAt.comp u hd1)
          change HasDerivAt f₀ (deriv φ (toScalar1D y₀ - u) * (-1)) u at hd0
          simpa using hd0
        rw [hd.deriv, abs_neg]
        exact hM₁ _
      exact abs_integral_sub_integral_le_of_lipschitz hf₀_diff hM₁0 hf₀_bound m m₀
    rw [Real.dist_eq]
    calc |convolutionCost φ y m - convolutionCost φ y₀ m₀|
        ≤ |convolutionCost φ y m - convolutionCost φ y₀ m| +
            |convolutionCost φ y₀ m - convolutionCost φ y₀ m₀| := abs_sub_le _ _ _
      _ ≤ M₁ * dist y y₀ + M₁ * dist m m₀ := add_le_add h1 h2
      _ ≤ M₁ * (ε / L) + M₁ * (ε / L) := by
          gcongr
          · exact hdist.1.le
          · exact hdist.2.le
      _ < L * (ε / L) := by
          have hεL : 0 < ε / L := div_pos hε hL
          dsimp [L]
          nlinarith
      _ = ε := mul_div_cancel₀ ε hL.ne'
  contDiff_left := contDiff_convolutionCost_left hφ hM₁0 hM₁ hM₂0 hM₂
  exists_lipschitz_grad := by
    have hφ' : ContDiff ℝ 1 (deriv φ) := contDiff_deriv_of_succ hφ
    refine ⟨M₂, hM₂0, fun x m m' ↦ ?_⟩
    rw [norm_eq_abs_toScalar1D, toScalar1D_sub]
    change |gradG (convolutionCost φ) x m 0 - gradG (convolutionCost φ) x m' 0| ≤ M₂ * dist m m'
    rw [gradG_convolutionCost_apply hφ hM₁0 hM₁ x m,
      gradG_convolutionCost_apply hφ hM₁0 hM₁ x m']
    let fₓ : ℝ → ℝ := fun u ↦ deriv φ (toScalar1D x - u)
    have hfₓ_diff : Differentiable ℝ fₓ :=
      (hφ'.differentiable one_ne_zero).comp
        (differentiable_const _ |>.sub differentiable_id)
    have hfₓ_bound : ∀ u : ℝ, |deriv fₓ u| ≤ M₂ := by
      intro u
      have hd : HasDerivAt fₓ (-deriv (deriv φ) (toScalar1D x - u)) u := by
        have hd1 : HasDerivAt (fun v : ℝ ↦ toScalar1D x - v) (-1) u := by
          simpa using (hasDerivAt_id u).const_sub (toScalar1D x)
        have hd0 := ((hφ'.differentiable one_ne_zero).differentiableAt.hasDerivAt.comp u hd1)
        change HasDerivAt fₓ (deriv (deriv φ) (toScalar1D x - u) * (-1)) u at hd0
        simpa using hd0
      rw [hd.deriv, abs_neg]
      exact hM₂ _
    exact abs_integral_sub_integral_le_of_lipschitz hfₓ_diff hM₂0 hfₓ_bound m m'
  exists_bounded_grad := by
    refine ⟨M₁, hM₁0, fun x m ↦ ?_⟩
    let μ := ((m : ProbabilityMeasure (EuclideanSpace ℝ (Fin 1))) :
      Measure (EuclideanSpace ℝ (Fin 1)))
    have hμ_prob : IsProbabilityMeasure μ := (m : ProbabilityMeasure (EuclideanSpace ℝ (Fin 1))).2
    rw [norm_eq_abs_toScalar1D]
    change |gradG (convolutionCost φ) x m 0| ≤ M₁
    rw [gradG_convolutionCost_apply hφ hM₁0 hM₁ x m]
    calc |∫ z, deriv φ (toScalar1D x - toScalar1D z) ∂μ|
        ≤ ∫ z, |deriv φ (toScalar1D x - toScalar1D z)| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ _z : EuclideanSpace ℝ (Fin 1), M₁ ∂μ :=
          integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _)
            (integrable_const M₁) (ae_of_all _ fun z ↦ hM₁ _)
      _ = M₁ := by simp [integral_const]
  exists_bounded_hessian := by
    refine ⟨M₂, hM₂0, fun x m ↦ ?_⟩
    let μ := ((m : ProbabilityMeasure (EuclideanSpace ℝ (Fin 1))) :
      Measure (EuclideanSpace ℝ (Fin 1)))
    have hμ_prob : IsProbabilityMeasure μ := (m : ProbabilityMeasure (EuclideanSpace ℝ (Fin 1))).2
    refine ContinuousLinearMap.opNorm_le_bound _ hM₂0 fun v ↦ ?_
    rw [norm_eq_abs_toScalar1D, norm_eq_abs_toScalar1D]
    change |(fderiv ℝ (fun z ↦ gradG (convolutionCost φ) z m) x v) 0| ≤ M₂ * |toScalar1D v|
    rw [fderiv_gradG_convolutionCost_apply hφ hM₁0 hM₁ hM₂0 hM₂ x v m, abs_mul]
    have hint_le : |∫ z, deriv (deriv φ) (toScalar1D x - toScalar1D z) ∂μ| ≤ M₂ := by
      calc |∫ z, deriv (deriv φ) (toScalar1D x - toScalar1D z) ∂μ|
          ≤ ∫ z, |deriv (deriv φ) (toScalar1D x - toScalar1D z)| ∂μ := abs_integral_le_integral_abs
        _ ≤ ∫ _z : EuclideanSpace ℝ (Fin 1), M₂ ∂μ :=
            integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _)
              (integrable_const M₂) (ae_of_all _ fun z ↦ hM₂ _)
        _ = M₂ := by simp [integral_const]
    exact mul_le_mul_of_nonneg_right hint_le (abs_nonneg _)
  exists_hypomonotone_hessian := by
    have hφ' : ContDiff ℝ 1 (deriv φ) := contDiff_deriv_of_succ hφ
    have hφ'' : ContDiff ℝ 0 (deriv (deriv φ)) := contDiff_deriv_of_succ hφ'
    refine ⟨lam₁, hlam₁0, fun x m v ↦ ?_⟩
    let μ := ((m : ProbabilityMeasure (EuclideanSpace ℝ (Fin 1))) :
      Measure (EuclideanSpace ℝ (Fin 1)))
    have hμ_prob : IsProbabilityMeasure μ := (m : ProbabilityMeasure (EuclideanSpace ℝ (Fin 1))).2
    have hinner : inner ℝ v (fderiv ℝ (fun z ↦ gradG (convolutionCost φ) z m) x v) =
        (∫ z, deriv (deriv φ) (toScalar1D x - toScalar1D z) ∂μ) * (v 0) ^ 2 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [Fin.sum_univ_one, dotProduct, star_trivial,
        fderiv_gradG_convolutionCost_apply hφ hM₁0 hM₁ hM₂0 hM₂ x v m]
      ring
    have hnorm : ‖v‖ ^ 2 = (v 0) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]
    have hint_int : Integrable
        (fun z : EuclideanSpace ℝ (Fin 1) ↦ deriv (deriv φ) (toScalar1D x - toScalar1D z)) μ :=
      Integrable.of_bound
        ((hφ''.continuous.comp
          (continuous_const.sub toScalar1DCLM.continuous)).aestronglyMeasurable)
        M₂ (ae_of_all _ fun z ↦ by simpa [Real.norm_eq_abs] using hM₂ _)
    have hint_ge : -lam₁ ≤ ∫ z, deriv (deriv φ) (toScalar1D x - toScalar1D z) ∂μ := by
      calc -lam₁
          = ∫ _z : EuclideanSpace ℝ (Fin 1), (-lam₁) ∂μ := by simp [integral_const]
        _ ≤ ∫ z, deriv (deriv φ) (toScalar1D x - toScalar1D z) ∂μ :=
            integral_mono (integrable_const _) hint_int fun z ↦ hlam₁ _
    rw [hinner, hnorm]
    nlinarith [sq_nonneg (v 0)]

/-- Instantiation of `HasRegularFinalCost` on `bumpPotential`. -/
theorem hasRegularFinalCost_bumpPotential :
    HasRegularFinalCost (convolutionCost bumpPotential) := by
  obtain ⟨M₁, hM₁0, hM₁⟩ := exists_abs_deriv_bumpPotential_le
  obtain ⟨M₂, hM₂0, hM₂⟩ := exists_abs_deriv_deriv_bumpPotential_le
  exact hasRegularFinalCost_convolutionCost contDiff_bumpPotential
    hM₁0 hM₁ hM₂0 hM₂ hM₂0 fun x ↦ (abs_le.mp (hM₂ x)).1

end OneDimConvolution

/-! ### 3. `C^2` Regularity and Implicit Jacobian of `discreteEquilibrium1D` -/

section DiscreteEquilibrium1D

private lemma contDiff_deriv_of_succ' {n : ℕ} {φ : ℝ → ℝ} (hφ : ContDiff ℝ (n + 1) φ) :
    ContDiff ℝ n (deriv φ) := by
  have h1 : ContDiff ℝ n (fun x : ℝ ↦ fderiv ℝ φ x 1) :=
    (hφ.fderiv_right (by norm_num)).clm_apply contDiff_const
  have heq : (fun x : ℝ ↦ fderiv ℝ φ x 1) = deriv φ := by
    ext x
    rw [fderiv_eq_smul_deriv]
    simp
  rwa [heq] at h1

/-- Uniform weight vector `w_j = 1 / n` on `Fin n`. -/
def uniformWeights (n : ℕ) : Fin n → ℝ :=
  fun _ ↦ (Fintype.card (Fin n) : ℝ)⁻¹

/-- One-dimensional uniform discrete equilibrium map `\tilde{E}_n^t : \mathbb{R}^n \to \mathbb{R}^n`
(`EuclideanSpace ℝ (Fin n)`). -/
def discreteEquilibrium1D {n : ℕ} [NeZero n]
    (G : EuclideanSpace ℝ (Fin 1) → W1Space 1 → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  ofParticles1D (discreteEquilibriumMap G t (uniformWeights n) isWeightVec_uniform
    (toParticles1D x))

/-- Fixed-point characterization (Eq. 522) for `discreteEquilibrium1D (convolutionCost φ) t`:
`y = discreteEquilibrium1D (convolutionCost φ) t x` iff
`y_j + (t / n) ∑_k φ'(y_j - y_k) = x_j` for all `j : Fin n`. -/
theorem discreteEquilibrium1D_spec {n : ℕ} [NeZero n] {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ)
    {M₁ : ℝ} (hM₁0 : 0 ≤ M₁) (hM₁ : ∀ x : ℝ, |deriv φ x| ≤ M₁)
    (hG : HasRegularFinalCost (convolutionCost φ))
    {t : ℝ} (ht_pos : 0 < t) (ht : t * (hG.hypomonotoneConst + hG.lipConst) < 1)
    (x y : EuclideanSpace ℝ (Fin n)) :
    y = discreteEquilibrium1D (convolutionCost φ) t x ↔
      ∀ j : Fin n, y j + (t / n) * ∑ k : Fin n, deriv φ (y j - y k) = x j := by
  have ht_lam := time_mul_hypomonotoneConst_lt_one hG ht_pos ht
  have hemp : empiricalW1 (toParticles1D y) (uniformWeights n) isWeightVec_uniform =
      uniformW1 (toParticles1D y) := rfl
  have hgrad_coord : ∀ j : Fin n,
      (t • gradG (convolutionCost φ) (ofScalar1D (y j)) (uniformW1 (toParticles1D y))) 0 =
        (t / n) * ∑ k : Fin n, deriv φ (y j - y k) := by
    intro j
    rw [PiLp.smul_apply, smul_eq_mul,
      gradG_convolutionCost_apply hφ hM₁0 hM₁ (ofScalar1D (y j)) (uniformW1 (toParticles1D y)),
      coe_measure_uniformW1, uniformProbMeasure_def,
      integral_finiteProbMeasure (toParticles1D y) isWeightVec_uniform.1]
    simp only [Fintype.card_fin, toScalar1D_ofScalar1D, toParticles1D, smul_eq_mul,
      ← Finset.mul_sum]
    ring
  constructor
  · rintro rfl j
    have hfix := discreteOperator_discreteEquilibriumMap hG ht_pos ht
      (uniformWeights n) isWeightVec_uniform (toParticles1D x)
    have hfix_j := congrFun hfix j
    change bestResponse (convolutionCost φ) t
        (empiricalW1 (discreteEquilibriumMap (convolutionCost φ) t (uniformWeights n)
          isWeightVec_uniform (toParticles1D x)) (uniformWeights n) isWeightVec_uniform)
        (toParticles1D x j) =
      discreteEquilibriumMap (convolutionCost φ) t (uniformWeights n)
        isWeightVec_uniform (toParticles1D x) j at hfix_j
    have hspec := bestResponse_spec hG ht_pos ht_lam
      (empiricalW1 (discreteEquilibriumMap (convolutionCost φ) t (uniformWeights n)
        isWeightVec_uniform (toParticles1D x)) (uniformWeights n) isWeightVec_uniform)
      (toParticles1D x j)
    rw [hfix_j] at hspec
    have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) hspec
    have hy_eq : toParticles1D (discreteEquilibrium1D (convolutionCost φ) t x) =
        discreteEquilibriumMap (convolutionCost φ) t (uniformWeights n)
          isWeightVec_uniform (toParticles1D x) :=
      toParticles1D_ofParticles1D _
    rw [← hy_eq, hemp] at h0
    have h0' : discreteEquilibrium1D (convolutionCost φ) t x j +
        (t • gradG (convolutionCost φ)
          (ofScalar1D (discreteEquilibrium1D (convolutionCost φ) t x j))
          (uniformW1 (toParticles1D (discreteEquilibrium1D (convolutionCost φ) t x)))) 0 = x j := h0
    rwa [hgrad_coord j] at h0'
  · intro heq
    have hfix : discreteOperator (convolutionCost φ) t (uniformWeights n) isWeightVec_uniform
        (toParticles1D x) (toParticles1D y) = toParticles1D y := by
      funext j
      change bestResponse (convolutionCost φ) t
        (empiricalW1 (toParticles1D y) (uniformWeights n) isWeightVec_uniform)
        (toParticles1D x j) = toParticles1D y j
      refine Eq.symm (eq_bestResponse_of_critPt hG ht_pos ht_lam
        (empiricalW1 (toParticles1D y) (uniformWeights n) isWeightVec_uniform) ?_)
      ext i
      rw [Subsingleton.elim i 0, hemp]
      simp only [toParticles1D, ofScalar1D, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      change y j + (t • gradG (convolutionCost φ) (ofScalar1D (y j))
        (uniformW1 (toParticles1D y))) 0 = x j
      rw [hgrad_coord j]
      exact heq j
    have heq_map := eq_discreteEquilibriumMap_of_isFixedPt hG ht_pos ht
      (uniformWeights n) isWeightVec_uniform (toParticles1D x) (toParticles1D y) hfix
    have := congrArg ofParticles1D heq_map
    simpa [discreteEquilibrium1D] using this

/-- Global Lipschitz continuity of `discreteEquilibrium1D` on `EuclideanSpace ℝ (Fin n)`. -/
theorem lipschitzWith_discreteEquilibrium1D {n : ℕ} [NeZero n]
    {G : EuclideanSpace ℝ (Fin 1) → W1Space 1 → ℝ} (hG : HasRegularFinalCost G)
    {t : ℝ} (ht_pos : 0 < t) (ht : t * (hG.hypomonotoneConst + hG.lipConst) < 1) :
    ∃ K : ℝ≥0, LipschitzWith K (discreteEquilibrium1D G t :
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) := by
  have ht_lam := time_mul_hypomonotoneConst_lt_one hG ht_pos ht
  let L0 : ℝ := √n * ((1 - t * hG.hypomonotoneConst)⁻¹ / (1 - contractionFactor hG t))
  have hL0 : 0 ≤ L0 := by
    have h1 : 0 < 1 - t * hG.hypomonotoneConst := sub_pos.mpr ht_lam
    have h2 : 0 < 1 - contractionFactor hG t := sub_pos.mpr (contractionFactor_lt_one hG ht_pos ht)
    positivity
  refine ⟨⟨L0, hL0⟩, LipschitzWith.of_dist_le_mul fun x x' ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm]
  let z := discreteEquilibriumMap G t (uniformWeights n) isWeightVec_uniform (toParticles1D x)
  let z' := discreteEquilibriumMap G t (uniformWeights n) isWeightVec_uniform (toParticles1D x')
  have hc := contractingWith_discreteOperator hG ht_pos ht (uniformWeights n) isWeightVec_uniform
    (toParticles1D x)
  have hc' := contractingWith_discreteOperator hG ht_pos ht (uniformWeights n) isWeightVec_uniform
    (toParticles1D x')
  have hz : z = hc.fixedPoint (discreteOperator G t (uniformWeights n) isWeightVec_uniform
      (toParticles1D x)) :=
    (eq_discreteEquilibriumMap_of_isFixedPt hG ht_pos ht (uniformWeights n) isWeightVec_uniform
      (toParticles1D x) _ hc.fixedPoint_isFixedPt).symm
  have hz' : z' = hc'.fixedPoint (discreteOperator G t (uniformWeights n) isWeightVec_uniform
      (toParticles1D x')) :=
    (eq_discreteEquilibriumMap_of_isFixedPt hG ht_pos ht (uniformWeights n) isWeightVec_uniform
      (toParticles1D x') _ hc'.fixedPoint_isFixedPt).symm
  have hdist_z : dist z z' ≤
      ((1 - t * hG.hypomonotoneConst)⁻¹ / (1 - contractionFactor hG t)) * ‖x - x'‖ := by
    rw [hz, hz']
    calc dist (hc.fixedPoint _) (hc'.fixedPoint _)
        ≤ ((1 - t * hG.hypomonotoneConst)⁻¹ * dist (toParticles1D x) (toParticles1D x')) /
            (1 - contractionFactor hG t) :=
          hc.fixedPoint_lipschitz_in_map hc' fun w ↦ by
            rw [dist_eq_norm, pi_norm_le_iff_of_nonneg (by positivity)]
            intro j
            rw [Pi.sub_apply, ← dist_eq_norm]
            change dist (bestResponse G t (empiricalW1 w (uniformWeights n) isWeightVec_uniform)
              (toParticles1D x j)) (bestResponse G t
              (empiricalW1 w (uniformWeights n) isWeightVec_uniform) (toParticles1D x' j)) ≤ _
            exact ((lipschitzWith_bestResponse hG ht_pos ht_lam
              (empiricalW1 w (uniformWeights n) isWeightVec_uniform)).dist_le_mul
              (toParticles1D x j) (toParticles1D x' j)).trans
              (mul_le_mul_of_nonneg_left (dist_le_pi_dist (toParticles1D x) (toParticles1D x') j)
                (inv_nonneg.mpr (sub_pos.mpr ht_lam).le))
      _ ≤ ((1 - t * hG.hypomonotoneConst)⁻¹ * ‖x - x'‖) /
            (1 - contractionFactor hG t) :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (dist_toParticles1D_le_norm x x')
              (inv_nonneg.mpr (sub_pos.mpr ht_lam).le))
            (sub_pos.mpr (contractionFactor_lt_one hG ht_pos ht)).le
      _ = ((1 - t * hG.hypomonotoneConst)⁻¹ / (1 - contractionFactor hG t)) * ‖x - x'‖ := by
          ring
  calc ‖discreteEquilibrium1D G t x - discreteEquilibrium1D G t x'‖
      ≤ √n * dist z z' := norm_ofParticles1D_sub_le z z'
    _ ≤ √n * (((1 - t * hG.hypomonotoneConst)⁻¹ / (1 - contractionFactor hG t)) * ‖x - x'‖) :=
        mul_le_mul_of_nonneg_left hdist_z (Real.sqrt_nonneg n)
    _ = L0 * ‖x - x'‖ := by dsimp [L0]; ring

/-- Inverse map `Φ(y)_j = y_j + (t / n) ∑_k φ'(y_j - y_k)` of `discreteEquilibrium1D` (Eq. 522). -/
def phiMap1D {n : ℕ} (φ : ℝ → ℝ) (t : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun j : Fin n ↦ y j + (t / n) * ∑ k : Fin n, deriv φ (y j - y k)

@[simp] theorem phiMap1D_apply {n : ℕ} (φ : ℝ → ℝ) (t : ℝ) (y : EuclideanSpace ℝ (Fin n))
    (j : Fin n) :
    phiMap1D φ t y j = y j + (t / n) * ∑ k : Fin n, deriv φ (y j - y k) :=
  rfl

/-- Cluster Hessian matrix `B(y)` in Eq. (580)–(586):
`B(y)_{j,j} = ∑_{k ≠ j} φ''(y_j - y_k)` and `B(y)_{j,k} = -φ''(y_j - y_k)` for `j ≠ k`. -/
def clusterHessianB {n : ℕ} (φ : ℝ → ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun j k ↦
    if j = k then ∑ l ∈ Finset.univ.erase j, deriv (deriv φ) (y j - y l)
    else -deriv (deriv φ) (y j - y k)

/-- Matrix `A(y) = I + (t / n) B(y)` in Eq. (538) and Eq. (586). -/
def jacMatrixA {n : ℕ} (φ : ℝ → ℝ) (t : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ :=
  1 + (t / n) • clusterHessianB φ y

/-- Linear differential `DΦ(y)` on `EuclideanSpace ℝ (Fin n)`
corresponding to `jacMatrixA φ t y`. -/
def dphiMap1D {n : ℕ} (φ : ℝ → ℝ) (t : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toContinuousLinearMap.comp
    ((Matrix.toLin' (jacMatrixA φ t y)).toContinuousLinearMap.comp
      (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).toContinuousLinearMap)

theorem dphiMap1D_apply {n : ℕ} (φ : ℝ → ℝ) (t : ℝ) (y v : EuclideanSpace ℝ (Fin n))
    (j : Fin n) :
    dphiMap1D φ t y v j =
      v j + (t / n) * ∑ k : Fin n, deriv (deriv φ) (y j - y k) * (v j - v k) := by
  simp only [dphiMap1D, ContinuousLinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply, jacMatrixA,
    Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
  change v j + (t / n) * ((clusterHessianB φ y).mulVec (WithLp.ofLp v) j) = _
  congr 2
  simp only [clusterHessianB, Matrix.mulVec, dotProduct]
  rw [← Finset.add_sum_erase (Finset.univ : Finset (Fin n)) _ (Finset.mem_univ j),
    ← Finset.add_sum_erase (Finset.univ : Finset (Fin n)) _ (Finset.mem_univ j)]
  simp only [↓reduceIte, sub_self]
  rw [Finset.sum_mul, mul_zero, zero_add, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hjk : j ≠ k := (Finset.mem_erase.mp hk).1.symm
  simp only [hjk, ↓reduceIte, neg_mul]
  rw [← sub_eq_add_neg, ← mul_sub]

theorem contDiff_phiMap1D {n : ℕ} {φ : ℝ → ℝ} (hφ : ContDiff ℝ 3 φ) (t : ℝ) :
    ContDiff ℝ 2 (phiMap1D φ t : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) := by
  have hφ' : ContDiff ℝ 2 (deriv φ) := contDiff_deriv_of_succ' hφ
  have hcoord : ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin n) ↦
      fun j : Fin n ↦ y j + (t / n) * ∑ k : Fin n, deriv φ (y j - y k)) := by
    rw [contDiff_pi]
    intro j
    have hyj : ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin n) ↦ y j) :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j).comp
        (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).toContinuousLinearMap).contDiff
    have hsum : ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin n) ↦
        ∑ k : Fin n, deriv φ (y j - y k)) := by
      refine ContDiff.sum fun k _ ↦ ?_
      have hyk : ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin n) ↦ y k) :=
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) k).comp
          (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).toContinuousLinearMap).contDiff
      exact hφ'.comp (hyj.sub hyk)
    exact hyj.add (hsum.const_smul (t / n))
  exact (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toContinuousLinearMap.contDiff.comp hcoord

theorem hasFDerivAt_phiMap1D {n : ℕ} {φ : ℝ → ℝ} (hφ : ContDiff ℝ 3 φ) (t : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (phiMap1D φ t) (dphiMap1D φ t y) y := by
  have hφ' : ContDiff ℝ 2 (deriv φ) := contDiff_deriv_of_succ' hφ
  have hφ'' : Differentiable ℝ (deriv φ) := hφ'.differentiable (by decide)
  let projJ (j : Fin n) : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j).comp
      (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).toContinuousLinearMap
  have hsplit : (phiMap1D φ t : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =
      fun z ↦ z + (t / n) • ∑ j : Fin n, ∑ k : Fin n,
        (deriv φ (z j - z k)) • EuclideanSpace.single j (1 : ℝ) := by
    ext z i
    change phiMap1D φ t z i = z i + (t / n) *
      ((∑ j : Fin n, ∑ k : Fin n,
        (deriv φ (z j - z k)) • EuclideanSpace.single j (1 : ℝ)).ofLp i)
    simp only [phiMap1D_apply, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply,
      smul_eq_mul, PiLp.single_apply, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hterm : ∀ j k : Fin n,
      HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦
          (deriv φ (z j - z k)) • EuclideanSpace.single j (1 : ℝ))
        ((deriv (deriv φ) (y j - y k) • (projJ j - projJ k)).smulRight
          (EuclideanSpace.single j (1 : ℝ))) y := by
    intro j k
    exact ((hφ''.differentiableAt.hasDerivAt).comp_hasFDerivAt y
      ((projJ j).hasFDerivAt.sub (projJ k).hasFDerivAt)).smul_const _
  have hsum := HasFDerivAt.fun_sum (u := Finset.univ) fun j _ ↦
    HasFDerivAt.fun_sum (u := Finset.univ) fun k _ ↦ hterm j k
  convert (hasFDerivAt_id y).add (hsum.const_smul (t / n)) using 1
  · exact hsplit
  · ext v i
    rw [dphiMap1D_apply]
    simp only [add_apply, ContinuousLinearMap.id_apply, smul_apply, sum_apply,
      ContinuousLinearMap.smulRight_apply, sub_apply, smul_eq_mul, PiLp.add_apply,
      PiLp.smul_apply, WithLp.ofLp_sum, WithLp.ofLp_smul, PiLp.ofLp_single,
      Finset.sum_apply, Pi.smul_apply, add_right_inj, mul_eq_mul_left_iff,
      div_eq_zero_iff, Nat.cast_eq_zero]
    left
    simp only [Pi.single_apply, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rfl

/-- Coercivity `⟪v, DΦ(y) v⟫ ≥ (1 - t lam₁) ‖v‖²` when `φ''` is even and bounded below
by `-lam₁`. -/
theorem inner_dphiMap1D_ge {n : ℕ} [NeZero n] {φ : ℝ → ℝ} (heven : Function.Even φ)
    (hφ : ContDiff ℝ 3 φ) {lam₁ : ℝ} (hlam₁0 : 0 ≤ lam₁)
    (hlam₁ : ∀ u : ℝ, -lam₁ ≤ deriv (deriv φ) u)
    {t : ℝ} (ht_pos : 0 < t)
    (y v : EuclideanSpace ℝ (Fin n)) :
    (1 - t * lam₁) * ‖v‖ ^ 2 ≤ inner ℝ v (dphiMap1D φ t y v) := by
  have hφ' : ContDiff ℝ 2 (deriv φ) := contDiff_deriv_of_succ' hφ
  have heven'' : ∀ u : ℝ, deriv (deriv φ) (-u) = deriv (deriv φ) u := by
    intro u
    have h1 : deriv φ = fun z ↦ -deriv φ (-z) := by
      ext z
      have hd : HasDerivAt (fun w ↦ φ (-w)) (-deriv φ (-z)) z := by
        have hd0 := ((hφ.differentiable (by decide)).differentiableAt.hasDerivAt.comp z
          (hasDerivAt_neg z))
        change HasDerivAt (fun w ↦ φ (-w)) (deriv φ (-z) * (-1)) z at hd0
        simpa using hd0
      have heq : (fun w ↦ φ (-w)) = φ := funext fun w ↦ heven w
      rw [heq] at hd
      linarith [hd.deriv]
    have h2 : HasDerivAt (fun z ↦ -deriv φ (-z)) (deriv (deriv φ) (-u)) u := by
      have hd1 : HasDerivAt (fun z ↦ deriv φ (-z)) (-deriv (deriv φ) (-u)) u := by
        have hd0 := ((hφ'.differentiable (by decide)).differentiableAt.hasDerivAt.comp
          u (hasDerivAt_neg u))
        change HasDerivAt (fun z ↦ deriv φ (-z)) (deriv (deriv φ) (-u) * (-1)) u at hd0
        simpa using hd0
      have hd1' := hd1.neg
      change HasDerivAt (fun z ↦ -deriv φ (-z)) (-(-deriv (deriv φ) (-u))) u at hd1'
      simpa using hd1'
    rw [← h1] at h2
    exact h2.deriv.symm
  have hsymm_sum :
      ∑ j : Fin n, ∑ k : Fin n, deriv (deriv φ) (y j - y k) * (v j - v k) * v j =
      (1 / 2 : ℝ) * ∑ j : Fin n, ∑ k : Fin n, deriv (deriv φ) (y j - y k) * (v j - v k) ^ 2 := by
    have hswap :
        ∑ j : Fin n, ∑ k : Fin n, deriv (deriv φ) (y j - y k) * (v j - v k) * v j =
        ∑ j : Fin n, ∑ k : Fin n, deriv (deriv φ) (y j - y k) * (v k - v j) * v k := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      have hneg : y k - y j = -(y j - y k) := by ring
      rw [hneg, heven'']
    have hadd :
        (∑ j : Fin n, ∑ k : Fin n, deriv (deriv φ) (y j - y k) * (v j - v k) * v j) +
        (∑ j : Fin n, ∑ k : Fin n, deriv (deriv φ) (y j - y k) * (v j - v k) * v j) =
        ∑ j : Fin n, ∑ k : Fin n, deriv (deriv φ) (y j - y k) * (v j - v k) ^ 2 := by
      conv_lhs =>
        arg 2
        rw [hswap]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    linarith
  have hquad_nonneg :
      0 ≤ ∑ j : Fin n, ∑ k : Fin n,
        (deriv (deriv φ) (y j - y k) + lam₁) * (v j - v k) ^ 2 := by
    refine Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun k _ ↦ ?_
    exact mul_nonneg (by linarith [hlam₁ (y j - y k)]) (sq_nonneg _)
  have hdiff_sq :
      ∑ j : Fin n, ∑ k : Fin n, (v j - v k) ^ 2 ≤ 2 * (n : ℝ) * ‖v‖ ^ 2 := by
    have hrow : ∀ j : Fin n, ∑ k : Fin n, (v j - v k) ^ 2 =
        (n : ℝ) * v j ^ 2 - 2 * v j * ∑ k : Fin n, v k + ∑ k : Fin n, v k ^ 2 := by
      intro j
      calc ∑ k : Fin n, (v j - v k) ^ 2
          = ∑ k : Fin n, (v j ^ 2 - 2 * v j * v k + v k ^ 2) :=
            Finset.sum_congr rfl fun k _ ↦ by ring
        _ = (∑ _k : Fin n, v j ^ 2) - (∑ k : Fin n, 2 * v j * v k) + ∑ k : Fin n, v k ^ 2 := by
            rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
        _ = (n : ℝ) * v j ^ 2 - 2 * v j * ∑ k : Fin n, v k + ∑ k : Fin n, v k ^ 2 := by
            simp [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    have hid : ∑ j : Fin n, ∑ k : Fin n, (v j - v k) ^ 2 =
        2 * (n : ℝ) * ‖v‖ ^ 2 - 2 * (∑ j : Fin n, v j) ^ 2 := by
      simp_rw [hrow]
      rw [EuclideanSpace.real_norm_sq_eq]
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul, sq]
      ring
    linarith [sq_nonneg (∑ j : Fin n, v j)]
  have hlower_sum :
      -lam₁ * (2 * (n : ℝ) * ‖v‖ ^ 2) ≤
        ∑ j : Fin n, ∑ k : Fin n, deriv (deriv φ) (y j - y k) * (v j - v k) ^ 2 := by
    have hexp :
        ∑ j : Fin n, ∑ k : Fin n,
          (deriv (deriv φ) (y j - y k) + lam₁) * (v j - v k) ^ 2 =
        (∑ j : Fin n, ∑ k : Fin n, deriv (deriv φ) (y j - y k) * (v j - v k) ^ 2) +
          lam₁ * ∑ j : Fin n, ∑ k : Fin n, (v j - v k) ^ 2 := by
      simp only [add_mul, Finset.sum_add_distrib, Finset.mul_sum]
    have hlam_bound :
        lam₁ * ∑ j : Fin n, ∑ k : Fin n, (v j - v k) ^ 2 ≤ lam₁ * (2 * (n : ℝ) * ‖v‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hdiff_sq hlam₁0
    linarith
  have hinner_eq :
      inner ℝ v (dphiMap1D φ t y v) =
        ‖v‖ ^ 2 + (t / n) *
          ∑ j : Fin n, ∑ k : Fin n, deriv (deriv φ) (y j - y k) * (v j - v k) * v j := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.real_norm_sq_eq]
    simp only [dotProduct, star_trivial, dphiMap1D_apply, add_mul, Finset.sum_add_distrib,
      Finset.mul_sum, Finset.sum_mul, mul_assoc]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ (sq _).symm
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have htn_nonneg : 0 ≤ t / n := div_nonneg ht_pos.le hn_pos.le
  rw [hinner_eq, hsymm_sum]
  have h1 : (t / n) * (-lam₁ * (n : ℝ) * ‖v‖ ^ 2) ≤
      (t / n) * ((1 / 2 : ℝ) * ∑ j : Fin n, ∑ k : Fin n,
        deriv (deriv φ) (y j - y k) * (v j - v k) ^ 2) :=
    mul_le_mul_of_nonneg_left (by linarith) htn_nonneg
  have h2 : (t / n) * (-lam₁ * (n : ℝ) * ‖v‖ ^ 2) = -t * lam₁ * ‖v‖ ^ 2 := by
    field_simp [hn_pos.ne']
  linarith

/-- **$C^2$ regularity of $\tilde{E}_n^t$ (Theorem 3.10 proof, line 854)**: via the inverse
function theorem on `phiMap1D φ t`, `discreteEquilibrium1D (convolutionCost φ) t` is `ContDiff ℝ 2`
on `EuclideanSpace ℝ (Fin n)`. -/
theorem contDiff_discreteEquilibrium1D {n : ℕ} [NeZero n] {φ : ℝ → ℝ}
    (heven : Function.Even φ) (hφ : ContDiff ℝ 3 φ)
    {M₁ : ℝ} (hM₁0 : 0 ≤ M₁) (hM₁ : ∀ x : ℝ, |deriv φ x| ≤ M₁)
    {lam₁ : ℝ} (hlam₁0 : 0 ≤ lam₁) (hlam₁ : ∀ u : ℝ, -lam₁ ≤ deriv (deriv φ) u)
    (hG : HasRegularFinalCost (convolutionCost φ))
    {t : ℝ} (ht_pos : 0 < t) (ht : t * (hG.hypomonotoneConst + hG.lipConst) < 1)
    (ht_lam₁ : t * lam₁ < 1) :
    ContDiff ℝ 2 (discreteEquilibrium1D (convolutionCost φ) t :
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  let y := discreteEquilibrium1D (convolutionCost φ) t x
  let L := dphiMap1D φ t y
  have hLpos : ∀ v : EuclideanSpace ℝ (Fin n), v ≠ 0 → 0 < inner ℝ v (L v) := by
    intro v hv
    have h1 := inner_dphiMap1D_ge heven hφ hlam₁0 hlam₁ ht_pos y v
    have h2 : 0 < (1 - t * lam₁) * ‖v‖ ^ 2 :=
      mul_pos (sub_pos.mpr ht_lam₁) (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hv))
    exact h2.trans_le h1
  let e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    invertibleOfInnerPos L hLpos
  have hf_cd : ContDiffAt ℝ 2 (phiMap1D φ t) y :=
    (contDiff_phiMap1D hφ t).contDiffAt
  have hf_deriv : HasFDerivAt (phiMap1D φ t) (e : _ →L[ℝ] _) y :=
    hasFDerivAt_phiMap1D hφ t y
  have hinv_cd : ContDiffAt ℝ 2 (hf_cd.localInverse hf_deriv (by decide))
      (phiMap1D φ t y) :=
    hf_cd.to_localInverse hf_deriv (by decide)
  have hxy : phiMap1D φ t y = x := by
    ext j
    exact (discreteEquilibrium1D_spec (hφ.of_le (by decide)) hM₁0 hM₁ hG ht_pos ht x y).mp rfl j
  rw [hxy] at hinv_cd
  obtain ⟨K, hK⟩ := lipschitzWith_discreteEquilibrium1D (n := n) hG ht_pos ht
  have hcont_E : ContinuousAt (discreteEquilibrium1D (convolutionCost φ) t :
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) x :=
    hK.continuous.continuousAt
  refine hinv_cd.congr_of_eventuallyEq ?_
  let ph := hf_cd.toOpenPartialHomeomorph (phiMap1D φ t) hf_deriv (by decide)
  have hsrc : ph.source ∈ 𝓝 y :=
    ph.open_source.mem_nhds (hf_cd.mem_toOpenPartialHomeomorph_source hf_deriv (by decide))
  have hpre : ∀ᶠ z in 𝓝 x, discreteEquilibrium1D (convolutionCost φ) t z ∈ ph.source :=
    hcont_E hsrc
  filter_upwards [hpre] with z hz
  have hleft : ph.symm (phiMap1D φ t (discreteEquilibrium1D (convolutionCost φ) t z)) =
      discreteEquilibrium1D (convolutionCost φ) t z :=
    ph.left_inv hz
  have hphi_z : phiMap1D φ t (discreteEquilibrium1D (convolutionCost φ) t z) = z := by
    ext j
    exact (discreteEquilibrium1D_spec (hφ.of_le (by decide)) hM₁0 hM₁ hG ht_pos ht z _).mp rfl j
  rw [hphi_z] at hleft
  exact hleft.symm

/-- **Implicit Jacobian identity `A(Ẽ(x)) DẼ(x) = I` (Eq. 538 & Eq. 586)**:
`dphiMap1D φ t (discreteEquilibrium1D (convolutionCost φ) t x) ∘ D(discreteEquilibrium1D ...) x`
equals `ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))`. -/
theorem dphiMap1D_comp_fderiv_discreteEquilibrium1D {n : ℕ} [NeZero n] {φ : ℝ → ℝ}
    (heven : Function.Even φ) (hφ : ContDiff ℝ 3 φ)
    {M₁ : ℝ} (hM₁0 : 0 ≤ M₁) (hM₁ : ∀ x : ℝ, |deriv φ x| ≤ M₁)
    {lam₁ : ℝ} (hlam₁0 : 0 ≤ lam₁) (hlam₁ : ∀ u : ℝ, -lam₁ ≤ deriv (deriv φ) u)
    (hG : HasRegularFinalCost (convolutionCost φ))
    {t : ℝ} (ht_pos : 0 < t) (ht : t * (hG.hypomonotoneConst + hG.lipConst) < 1)
    (ht_lam₁ : t * lam₁ < 1) (x : EuclideanSpace ℝ (Fin n)) :
    (dphiMap1D φ t (discreteEquilibrium1D (convolutionCost φ) t x)).comp
        (fderiv ℝ (discreteEquilibrium1D (convolutionCost φ) t :
          EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) x) =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) := by
  have hcomp : (phiMap1D φ t : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) ∘
      (discreteEquilibrium1D (convolutionCost φ) t) = id := by
    ext z j
    exact (discreteEquilibrium1D_spec (hφ.of_le (by decide)) hM₁0 hM₁ hG ht_pos ht z _).mp rfl j
  have hcd :=
    contDiff_discreteEquilibrium1D (n := n) heven hφ hM₁0 hM₁ hlam₁0 hlam₁ hG ht_pos ht ht_lam₁
  have hd2 : DifferentiableAt ℝ (discreteEquilibrium1D (convolutionCost φ) t :
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) x :=
    (hcd.differentiable (by decide)).differentiableAt
  have hd1 := hasFDerivAt_phiMap1D hφ t (discreteEquilibrium1D (convolutionCost φ) t x)
  have hchain := hd1.comp x hd2.hasFDerivAt
  rw [hcomp] at hchain
  exact (hasFDerivAt_id x).unique hchain |>.symm

end DiscreteEquilibrium1D

end Papers.arxiv_2311_03502
