module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Frachon, Erik Nilsson, Sara Zahedi,
   "Divergence-free cut finite element methods for Stokes flow", arXiv:2304.14230 (v1),
   https://arxiv.org/abs/2304.14230, DOI: https://doi.org/10.1007/s10543-024-01040-x. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteElement.RaviartThomas
public import Papers.arxiv_2304_14230.CutMesh

import TauCeti.MeasureTheory.Integral.Bochner.Basic

/-!
# Conforming and Non-Conforming CutFEM Spaces and Discrete 2D de Rham Complex

This module defines the discrete finite element spaces and discrete differential operators from
Section 2.3 and Section 4.1.2 of Frachon, Nilsson, and Zahedi (`arXiv:2304.14230v1`) on a
`CutMesh2D`:

1. **Polynomial evaluation and regularity**: `evalPoly2`, `evalVecPoly2`, smoothness
   (`ContDiff ℝ 2`), compatibility with `MvPolynomial.pderiv` and `FiniteElement.polyDiv`, and
   membership in `Module.polyFunSubmodule Vec2 k`.
2. **Finite element spaces (`Section 2.3`, `Section 4.1.2`)**:
   * `HDivFamily` (`\mathbf{RT}_k` and `\mathbf{BDM}_k`), `pressureDegree` (`\hat{k}`), and
     `localVelocitySubmodule` (`\mathbf{V}_k(T)`).
   * `BrokenPolySpace M deg`: broken discontinuous pressure space `Q_{\hat{k},h}` (`eq. (17)`).
   * `VorticitySpace M k`: `H^1(\Omega_{\mathcal{T}_h})`-conforming piecewise polynomial space
     `W_{k+1,h}` (`eq. (15)`).
   * `VelocitySpace M k fam`: `\mathbf{H}^{\mathrm{div}}(\Omega_{\mathcal{T}_h})`-conforming
     velocity space `\mathbf{V}_{k,h}` (`eq. (16)`).
   * `ZeroMeanPressureSpace M deg`: zero-mean subspace `Q_{\hat{k},h}^0` (`\label{eq:defQ0}`).
   * `ZeroFluxVelocitySpace M bdryOmega bdryNormal k fam`: zero-boundary-flux subspace
     `\mathbf{V}_{k,h}^0` (`eq. (19)`).
   * `BoundaryLagrangeSpace M tildeK`: cut-element boundary multiplier space
     `Q_{\tilde{k},h}^{\partial\Omega}` (`eq. (36)`).
3. **Discrete 2D de Rham sequence (`Remark 1`, `Section 4.2`)**:
   `discreteDiv : VelocitySpace M k fam →ₗ[ℝ] BrokenPolySpace M (pressureDegree fam k)`,
   `discreteCurl : VorticitySpace M k →ₗ[ℝ] VelocitySpace M k fam`,
   `discreteDiv_discreteCurl` (`\mathrm{div}(\mathrm{curl}\,w_h) = 0`), and
   `mem_zeroFluxVelocitySpace_of_discreteDiv_eq_zero`.

## Main declarations

* `HDivFamily`, `pressureDegree`, `localVelocitySubmodule`.
* `evalPoly2`, `evalVecPoly2`, `evalPoly2_mem_polyFunSubmodule`, `evalPoly2_polyDiv_eq_div2D`.
* `BrokenPolySpace`, `brokenConstPoly`, `VorticitySpace`, `VelocitySpace`,
  `brokenOmegaIntegral`, `ZeroMeanPressureSpace`, `bdryVelocityNormalFlux`,
  `ZeroFluxVelocitySpace`, `BoundaryLagrangeSpace`, `bdryConstLagrange`.
* `discreteDiv`, `polyCurlScalar2D`, `polyDiv_polyCurlScalar2D`, `discreteCurl`,
  `discreteDiv_discreteCurl`, `mem_zeroFluxVelocitySpace_of_discreteDiv_eq_zero`.

## Source correspondence

* `Mesh.tex` (`\label{sec:spaces}`, eqs. `(15)`–`(19)`):
  `HDivFamily`, `pressureDegree`, `BrokenPolySpace`, `VorticitySpace`, `VelocitySpace`,
  `ZeroMeanPressureSpace`, `ZeroFluxVelocitySpace`.
* `NumericalMethods.tex` (`\label{sec:method_vort}` eq. `(36)`, `Remark 1`, `Section 4.2`):
  `BoundaryLagrangeSpace`, `discreteDiv`, `discreteCurl`, `discreteDiv_discreteCurl`,
  `mem_zeroFluxVelocitySpace_of_discreteDiv_eq_zero`.
-/

public section

namespace Papers.arxiv_2304_14230

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

/-! ### 1. Local Velocity Families and Polynomial Evaluation on `Vec2` -/

/-- Choice of `\mathbf{H}^{\mathrm{div}}`-conforming velocity family (`\mathbf{RT}_k` or
`\mathbf{BDM}_k`, Section 2.3). -/
inductive HDivFamily
  | RT
  | BDM
  deriving DecidableEq, Repr

/-- Associated pressure polynomial degree `\hat{k}` (`Mesh.tex:100-101`):
`\hat{k} = k` for `\mathbf{RT}_k`, and `\hat{k} = k - 1` for `\mathbf{BDM}_k`. -/
def pressureDegree : HDivFamily → ℕ → ℕ
  | .RT, k => k
  | .BDM, k => k - 1

@[simp] lemma pressureDegree_rt (k : ℕ) : pressureDegree .RT k = k := by rw [pressureDegree]

@[simp] lemma pressureDegree_bdm (k : ℕ) : pressureDegree .BDM k = k - 1 := by rw [pressureDegree]

/-- Local vector polynomial space `\mathbf{V}_k(T)` on `\mathbb{R}^2` built on
`FiniteElement.localRTSpace` and `FiniteElement.localBDMSpace`. -/
noncomputable def localVelocitySubmodule :
    HDivFamily → ℕ → Submodule ℝ (Fin 2 → MvPolynomial (Fin 2) ℝ)
  | .RT, k => FiniteElement.localRTSpace 2 k
  | .BDM, k => FiniteElement.localBDMSpace 2 k

@[simp] lemma localVelocitySubmodule_rt (k : ℕ) :
    localVelocitySubmodule .RT k = FiniteElement.localRTSpace 2 k := by
  rw [localVelocitySubmodule]

@[simp] lemma localVelocitySubmodule_bdm (k : ℕ) :
    localVelocitySubmodule .BDM k = FiniteElement.localBDMSpace 2 k := by
  rw [localVelocitySubmodule]

/-- Evaluate a bivariate polynomial `p \in \mathbb{R}[X_0, X_1]` at `x \in Vec2`. -/
noncomputable def evalPoly2 (p : MvPolynomial (Fin 2) ℝ) (x : Vec2) : ℝ :=
  MvPolynomial.eval x.ofLp p

/-- Evaluate a 2-component polynomial vector field at `x \in Vec2`. -/
noncomputable def evalVecPoly2 (v : Fin 2 → MvPolynomial (Fin 2) ℝ) (x : Vec2) : Vec2 :=
  WithLp.toLp 2 (fun i ↦ evalPoly2 (v i) x)

lemma evalPoly2_def (p : MvPolynomial (Fin 2) ℝ) (x : Vec2) :
    evalPoly2 p x = MvPolynomial.eval x.ofLp p := by rw [evalPoly2]

lemma evalVecPoly2_def (v : Fin 2 → MvPolynomial (Fin 2) ℝ) (x : Vec2) :
    evalVecPoly2 v x = WithLp.toLp 2 (fun i ↦ evalPoly2 (v i) x) := by rw [evalVecPoly2]

@[simp] lemma evalVecPoly2_apply (v : Fin 2 → MvPolynomial (Fin 2) ℝ) (x : Vec2) (i : Fin 2) :
    evalVecPoly2 v x i = evalPoly2 (v i) x := by rw [evalVecPoly2]

@[simp] lemma evalPoly2_zero (x : Vec2) : evalPoly2 0 x = 0 := by
  simp [evalPoly2_def]

@[simp] lemma evalPoly2_one (x : Vec2) : evalPoly2 1 x = 1 := by
  simp [evalPoly2_def]

@[simp] lemma evalPoly2_C (a : ℝ) (x : Vec2) : evalPoly2 (MvPolynomial.C a) x = a := by
  simp [evalPoly2_def]

@[simp] lemma evalPoly2_add (p q : MvPolynomial (Fin 2) ℝ) (x : Vec2) :
    evalPoly2 (p + q) x = evalPoly2 p x + evalPoly2 q x := by
  simp [evalPoly2_def]

@[simp] lemma evalPoly2_sub (p q : MvPolynomial (Fin 2) ℝ) (x : Vec2) :
    evalPoly2 (p - q) x = evalPoly2 p x - evalPoly2 q x := by
  simp [evalPoly2_def]

@[simp] lemma evalPoly2_neg (p : MvPolynomial (Fin 2) ℝ) (x : Vec2) :
    evalPoly2 (-p) x = -evalPoly2 p x := by
  simp [evalPoly2_def]

@[simp] lemma evalPoly2_smul (c : ℝ) (p : MvPolynomial (Fin 2) ℝ) (x : Vec2) :
    evalPoly2 (c • p) x = c * evalPoly2 p x := by
  simp [evalPoly2_def]

@[simp] lemma evalPoly2_mul (p q : MvPolynomial (Fin 2) ℝ) (x : Vec2) :
    evalPoly2 (p * q) x = evalPoly2 p x * evalPoly2 q x := by
  simp [evalPoly2_def]

/-- Polynomial evaluation `evalPoly2 p` belongs to `Module.polyFunSubmodule Vec2 k` whenever
`p` has total degree at most `k`. -/
theorem evalPoly2_mem_polyFunSubmodule {k : ℕ} {p : MvPolynomial (Fin 2) ℝ}
    (hp : p ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℝ k) :
    evalPoly2 p ∈ Module.polyFunSubmodule Vec2 k :=
  (Module.mem_polyFunSubmodule_euclidean_iff).mpr ⟨p, hp, fun _ ↦ evalPoly2_def p _⟩

/-- Every bivariate polynomial evaluates to a `C^2` function on `Vec2`. -/
theorem evalPoly2_contDiff (p : MvPolynomial (Fin 2) ℝ) :
    ContDiff ℝ 2 (evalPoly2 p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    have heq : evalPoly2 (MvPolynomial.C a) = fun _ ↦ a := by ext x; simp
    rw [heq]; exact contDiff_const
  | add p q hp hq =>
    have heq : evalPoly2 (p + q) = fun x ↦ evalPoly2 p x + evalPoly2 q x := by ext x; simp
    rw [heq]; exact hp.add hq
  | mul_X p j hp =>
    have heq : evalPoly2 (p * MvPolynomial.X j) = fun x ↦ evalPoly2 p x * x j := by
      ext x; simp [evalPoly2_def]
    rw [heq]
    exact hp.mul (EuclideanSpace.proj j : Vec2 →L[ℝ] ℝ).contDiff

theorem evalPoly2_differentiable (p : MvPolynomial (Fin 2) ℝ) :
    Differentiable ℝ (evalPoly2 p) :=
  (evalPoly2_contDiff p).differentiable (by norm_num)

theorem evalPoly2_continuous (p : MvPolynomial (Fin 2) ℝ) :
    Continuous (evalPoly2 p) :=
  (evalPoly2_differentiable p).continuous

theorem evalVecPoly2_continuous (v : Fin 2 → MvPolynomial (Fin 2) ℝ) :
    Continuous (evalVecPoly2 v) := by
  have heq : evalVecPoly2 v =
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm ∘
        fun x i ↦ evalPoly2 (v i) x := by
    ext x i; rfl
  rw [heq]
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.continuous.comp
    (continuous_pi fun i ↦ evalPoly2_continuous (v i))

/-- Compatibility of formal polynomial partial differentiation `MvPolynomial.pderiv` with
`partialDeriv2` on `Vec2`. -/
theorem evalPoly2_pderiv (p : MvPolynomial (Fin 2) ℝ) (i : Fin 2) (x : Vec2) :
    evalPoly2 (MvPolynomial.pderiv i p) x = partialDeriv2 i (evalPoly2 p) x := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    have heq : evalPoly2 (MvPolynomial.C a) = fun _ ↦ a := by ext y; simp
    simp [partialDeriv2_def, heq]
  | add p q hp hq =>
    have heq : evalPoly2 (p + q) = fun y ↦ evalPoly2 p y + evalPoly2 q y := by ext y; simp
    simp only [map_add, evalPoly2_add] at hp hq ⊢
    rw [hp, hq, heq]
    have hadd : (fun y ↦ evalPoly2 p y + evalPoly2 q y) = evalPoly2 p + evalPoly2 q := rfl
    simp [partialDeriv2_def, hadd,
      fderiv_add (evalPoly2_differentiable p).differentiableAt
        (evalPoly2_differentiable q).differentiableAt]
  | mul_X p j hp =>
    have heq : evalPoly2 (p * MvPolynomial.X j) =
        evalPoly2 p * (EuclideanSpace.proj j : Vec2 →L[ℝ] ℝ) := by
      ext y; simp [evalPoly2_def]
    rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, evalPoly2_add, evalPoly2_mul, evalPoly2_mul,
      hp, heq]
    conv_rhs => rw [partialDeriv2_def]
    rw [fderiv_mul (x := x) (evalPoly2_differentiable p).differentiableAt
      (EuclideanSpace.proj j : Vec2 →L[ℝ] ℝ).differentiable.differentiableAt]
    simp only [evalPoly2_def, MvPolynomial.eval_X, add_apply, smul_apply, smul_eq_mul,
      ContinuousLinearMap.fderiv, partialDeriv2_def]
    fin_cases i <;> fin_cases j <;> simp <;> ring

/-- Pointwise identity `evalPoly2 (FiniteElement.polyDiv v) x = div2D (evalVecPoly2 v) x`. -/
theorem evalPoly2_polyDiv_eq_div2D (v : Fin 2 → MvPolynomial (Fin 2) ℝ) (x : Vec2) :
    evalPoly2 (FiniteElement.polyDiv v) x = div2D (evalVecPoly2 v) x := by
  rw [FiniteElement.polyDiv_apply, Fin.sum_univ_two, evalPoly2_add, evalPoly2_pderiv,
    evalPoly2_pderiv, div2D_def]
  simp

/-! ### 2. Broken, Conforming, and `H(div)`-Conforming CutFEM Spaces -/

/-- Broken discontinuous piecewise polynomial space `Q_{\hat{k},h} = \bigoplus_{T \in \mathcal{T}_h}
Q_{\hat{k}}(T)` (`eq. (17)`). -/
noncomputable def BrokenPolySpace (M : CutMesh2D) (deg : ℕ) :
    Submodule ℝ (Affine.Triangle ℝ Vec2 → MvPolynomial (Fin 2) ℝ) :=
  Submodule.pi (M.activeElems : Set (Affine.Triangle ℝ Vec2)) fun _ ↦
    MvPolynomial.restrictTotalDegree (Fin 2) ℝ deg

lemma mem_brokenPolySpace_iff {M : CutMesh2D} {deg : ℕ}
    {q : Affine.Triangle ℝ Vec2 → MvPolynomial (Fin 2) ℝ} :
    q ∈ BrokenPolySpace M deg ↔
      ∀ T ∈ M.activeElems, q T ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℝ deg := by
  rw [BrokenPolySpace]; exact Submodule.mem_pi

/-- Global constant function `c` in `Q_{\hat{k},h}` (supported on `\mathcal{T}_h`). -/
noncomputable def brokenConstPoly (M : CutMesh2D) (deg : ℕ) (c : ℝ) :
    BrokenPolySpace M deg := by
  classical
  exact ⟨fun T ↦ if T ∈ M.activeElems then MvPolynomial.C c else 0, fun T _ ↦ by
    dsimp only
    split_ifs
    · exact (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr
        ((MvPolynomial.totalDegree_C c).le.trans (Nat.zero_le deg))
    · exact Submodule.zero_mem _⟩

lemma brokenConstPoly_apply_of_mem {M : CutMesh2D} {deg : ℕ} (c : ℝ)
    {T : Affine.Triangle ℝ Vec2} (hT : T ∈ M.activeElems) :
    (brokenConstPoly M deg c).1 T = MvPolynomial.C c := by
  classical
  rw [brokenConstPoly]
  dsimp only
  exact ite_eq_left_iff.mpr fun hnot ↦ absurd hT hnot

/-- Continuous piecewise polynomial vorticity space `W_{k+1,h} \subset H^1(\Omega_{\mathcal{T}_h})`
of degree `\le k + 1` (`eq. (15)`), enforcing continuity across every interior edge
`F \in \mathcal{E}_h`. -/
noncomputable def VorticitySpace (M : CutMesh2D) (k : ℕ) :
    Submodule ℝ (Affine.Triangle ℝ Vec2 → MvPolynomial (Fin 2) ℝ) where
  carrier := {w |
    (∀ T ∈ M.activeElems, w T ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℝ (k + 1)) ∧
    (∀ e ∈ M.intEdges, ∀ x ∈ segment ℝ e.p0 e.p1,
      evalPoly2 (w e.posElem) x = evalPoly2 (w e.negElem) x)}
  zero_mem' := ⟨fun _ _ ↦ Submodule.zero_mem _, fun _ _ _ _ ↦ by simp⟩
  add_mem' {w₁ w₂} hw₁ hw₂ := ⟨
    fun T hT ↦ Submodule.add_mem _ (hw₁.1 T hT) (hw₂.1 T hT),
    fun e he x hx ↦ by
      simp only [Pi.add_apply, evalPoly2_add]
      rw [hw₁.2 e he x hx, hw₂.2 e he x hx]⟩
  smul_mem' c {w} hw := ⟨
    fun T hT ↦ Submodule.smul_mem _ c (hw.1 T hT),
    fun e he x hx ↦ by
      simp only [Pi.smul_apply, evalPoly2_smul]
      rw [hw.2 e he x hx]⟩

/-- `\mathbf{H}^{\mathrm{div}}(\Omega_{\mathcal{T}_h})`-conforming finite element velocity space
`\mathbf{V}_{k,h}` (`eq. (16)`): elementwise `\mathbf{RT}_k` or `\mathbf{BDM}_k` with continuous
normal trace `\mathbf{v}|_{T^+} \cdot \mathbf{n}_F = \mathbf{v}|_{T^-} \cdot \mathbf{n}_F` across
every interior edge `F \in \mathcal{E}_h`. -/
noncomputable def VelocitySpace (M : CutMesh2D) (k : ℕ) (fam : HDivFamily) :
    Submodule ℝ (Affine.Triangle ℝ Vec2 → Fin 2 → MvPolynomial (Fin 2) ℝ) where
  carrier := {v |
    (∀ T ∈ M.activeElems, v T ∈ localVelocitySubmodule fam k) ∧
    (∀ e ∈ M.intEdges, ∀ x ∈ segment ℝ e.p0 e.p1,
      ⟪evalVecPoly2 (v e.posElem) x, e.normal⟫_ℝ =
        ⟪evalVecPoly2 (v e.negElem) x, e.normal⟫_ℝ)}
  zero_mem' := ⟨fun _ _ ↦ Submodule.zero_mem _,
    fun _ _ _ _ ↦ by simp [inner_vec2_eq]⟩
  add_mem' {v₁ v₂} hv₁ hv₂ := ⟨
    fun T hT ↦ Submodule.add_mem _ (hv₁.1 T hT) (hv₂.1 T hT),
    fun e he x hx ↦ by
      have h1 := hv₁.2 e he x hx
      have h2 := hv₂.2 e he x hx
      simp only [inner_vec2_eq, evalVecPoly2_apply, Pi.add_apply, evalPoly2_add] at h1 h2 ⊢
      linarith⟩
  smul_mem' c {v} hv := ⟨
    fun T hT ↦ Submodule.smul_mem _ c (hv.1 T hT),
    fun e he x hx ↦ by
      have h1 := hv.2 e he x hx
      simp only [inner_vec2_eq, evalVecPoly2_apply, Pi.smul_apply, evalPoly2_smul] at h1 ⊢
      calc c * evalPoly2 (v e.posElem 0) x * e.normal 0 +
              c * evalPoly2 (v e.posElem 1) x * e.normal 1
          = c * (evalPoly2 (v e.posElem 0) x * e.normal 0 +
              evalPoly2 (v e.posElem 1) x * e.normal 1) := by ring
        _ = c * (evalPoly2 (v e.negElem 0) x * e.normal 0 +
              evalPoly2 (v e.negElem 1) x * e.normal 1) := by rw [h1]
        _ = c * evalPoly2 (v e.negElem 0) x * e.normal 0 +
              c * evalPoly2 (v e.negElem 1) x * e.normal 1 := by ring⟩

private lemma evalPoly2_integrableOn_inter (M : CutMesh2D) (T : Affine.Triangle ℝ Vec2)
    (p : MvPolynomial (Fin 2) ℝ) :
    IntegrableOn (evalPoly2 p) (T.closedInterior ∩ M.omega) :=
  ((evalPoly2_continuous p).continuousOn.integrableOn_compact
    (FiniteElement.isCompact_closedInterior T)).mono_set Set.inter_subset_left

/-- Physical `\Omega`-integral `\int_\Omega q_h\,\mathrm{d}x` of a broken polynomial function
`q_h \in Q_{\hat{k},h}` as a linear functional. -/
noncomputable def brokenOmegaIntegral {M : CutMesh2D} {deg : ℕ} :
    BrokenPolySpace M deg →ₗ[ℝ] ℝ where
  toFun q := ∑ T ∈ M.activeElems, ∫ x in T.closedInterior ∩ M.omega, evalPoly2 (q.1 T) x
  map_add' q₁ q₂ := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    have heq : evalPoly2 ((q₁ + q₂).1 T) =
        fun x ↦ evalPoly2 (q₁.1 T) x + evalPoly2 (q₂.1 T) x := by ext x; simp
    rw [heq]
    exact integral_add (evalPoly2_integrableOn_inter M T (q₁.1 T))
      (evalPoly2_integrableOn_inter M T (q₂.1 T))
  map_smul' c q := by
    simp only [RingHom.id_apply, smul_eq_mul]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    have heq : evalPoly2 ((c • q).1 T) = fun x ↦ c * evalPoly2 (q.1 T) x := by ext x; simp
    rw [heq, integral_const_mul]

lemma brokenOmegaIntegral_apply {M : CutMesh2D} {deg : ℕ} (q : BrokenPolySpace M deg) :
    brokenOmegaIntegral q =
      ∑ T ∈ M.activeElems, ∫ x in T.closedInterior ∩ M.omega, evalPoly2 (q.1 T) x := by
  rw [brokenOmegaIntegral]; rfl

/-- Integrating the constant broken polynomial `c` over `\Omega` yields `c \cdot |\Omega|`. -/
theorem brokenOmegaIntegral_brokenConstPoly (M : CutMesh2D) (deg : ℕ) (c : ℝ) :
    brokenOmegaIntegral (brokenConstPoly M deg c) = c * volume.real M.omega := by
  have hact : volume (activeDomain M.activeElems) < ⊤ := by
    rw [activeDomain_def]
    exact measure_biUnion_lt_top M.activeElems.finite_toSet fun T _ ↦
      (FiniteElement.isCompact_closedInterior T).measure_lt_top
  have hlt : volume M.omega < ⊤ :=
    lt_of_le_of_lt (measure_mono M.omega_subset_activeDomain) hact
  have hint_c : IntegrableOn (fun _ : Vec2 ↦ c) M.omega := integrableOn_const hlt.ne
  rw [brokenOmegaIntegral_apply]
  have hsum : ∑ T ∈ M.activeElems,
      ∫ x in T.closedInterior ∩ M.omega, evalPoly2 ((brokenConstPoly M deg c).1 T) x =
      ∑ T ∈ M.activeElems, ∫ x in T.closedInterior ∩ M.omega, c := by
    refine Finset.sum_congr rfl fun T hT ↦ ?_
    rw [brokenConstPoly_apply_of_mem c hT]
    simp
  rw [hsum, ← M.integral_omega_eq_sum hint_c, setIntegral_const, smul_eq_mul, mul_comm]

/-- Zero-mean pressure subspace `Q_{\hat{k},h}^0 = \{q_h \in Q_{\hat{k},h} : \int_\Omega q_h = 0\}`
(`eq. (18)`, `\label{eq:defQ0}`). -/
noncomputable def ZeroMeanPressureSpace (M : CutMesh2D) (deg : ℕ) :
    Submodule ℝ (BrokenPolySpace M deg) :=
  LinearMap.ker brokenOmegaIntegral

lemma mem_zeroMeanPressureSpace_iff {M : CutMesh2D} {deg : ℕ} {q : BrokenPolySpace M deg} :
    q ∈ ZeroMeanPressureSpace M deg ↔ brokenOmegaIntegral q = 0 :=
  LinearMap.mem_ker

private lemma integrableOn_inner_evalVecPoly2_bdryNormal
    {M : CutMesh2D} {bdryOmega : Set Vec2} {bdryNormal : Vec2 → Vec2}
    (hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal)
    {T : Affine.Triangle ℝ Vec2} (hT : T ∈ M.cutElems) (p : Fin 2 → MvPolynomial (Fin 2) ℝ) :
    IntegrableOn (fun x ↦ ⟪evalVecPoly2 p x, bdryNormal x⟫_ℝ)
      (T.closedInterior ∩ bdryOmega) μHE[1] := by
  obtain ⟨B, hB_bound⟩ := (FiniteElement.isCompact_closedInterior T).exists_bound_of_continuousOn
    (evalVecPoly2_continuous p).continuousOn
  have hn_meas : AEStronglyMeasurable bdryNormal
      (μHE[1].restrict (T.closedInterior ∩ bdryOmega)) :=
    hB.normal_aestronglyMeasurable.mono_measure
      (Measure.restrict_mono Set.inter_subset_right le_rfl)
  have hn0 : AEStronglyMeasurable (fun x ↦ bdryNormal x 0)
      (μHE[1].restrict (T.closedInterior ∩ bdryOmega)) :=
    (EuclideanSpace.proj 0 : Vec2 →L[ℝ] ℝ).continuous.comp_aestronglyMeasurable hn_meas
  have hn1 : AEStronglyMeasurable (fun x ↦ bdryNormal x 1)
      (μHE[1].restrict (T.closedInterior ∩ bdryOmega)) :=
    (EuclideanSpace.proj 1 : Vec2 →L[ℝ] ℝ).continuous.comp_aestronglyMeasurable hn_meas
  have hae_meas : AEStronglyMeasurable (fun x ↦ ⟪evalVecPoly2 p x, bdryNormal x⟫_ℝ)
      (μHE[1].restrict (T.closedInterior ∩ bdryOmega)) := by
    have heq : (fun x ↦ ⟪evalVecPoly2 p x, bdryNormal x⟫_ℝ) =
        fun x ↦ evalPoly2 (p 0) x * bdryNormal x 0 + evalPoly2 (p 1) x * bdryNormal x 1 := by
      ext x; rw [inner_vec2_eq, evalVecPoly2_apply, evalVecPoly2_apply]
    rw [heq]
    exact ((evalPoly2_continuous (p 0)).aestronglyMeasurable.mul hn0).add
      ((evalPoly2_continuous (p 1)).aestronglyMeasurable.mul hn1)
  refine (integrableOn_const (C := B) (hB.cell_lt_top T hT).ne).mono' hae_meas ?_
  refine (ae_restrict_iff' ((FiniteElement.isCompact_closedInterior T).measurableSet.inter
    hB.bdry_measurable)).mpr (Eventually.of_forall fun x hx ↦ ?_)
  calc ‖⟪evalVecPoly2 p x, bdryNormal x⟫_ℝ‖
      ≤ ‖evalVecPoly2 p x‖ * ‖bdryNormal x‖ := norm_inner_le_norm _ _
    _ ≤ B * 1 := mul_le_mul (hB_bound x hx.1) (by rw [hB.normal_unit x hx.2])
        (norm_nonneg _) (le_trans (norm_nonneg _) (hB_bound x hx.1))
    _ = B := mul_one B

/-- Boundary normal flux `\int_{\partial\Omega} \mathbf{v}_h \cdot \mathbf{n}` of a velocity
field `\mathbf{v}_h \in \mathbf{V}_{k,h}` as a linear functional. -/
noncomputable def bdryVelocityNormalFlux {M : CutMesh2D} {bdryOmega : Set Vec2}
    {bdryNormal : Vec2 → Vec2} (hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal)
    {k : ℕ} {fam : HDivFamily} :
    VelocitySpace M k fam →ₗ[ℝ] ℝ where
  toFun v := ∑ T ∈ M.cutElems,
    bdryCellInner bdryOmega T (fun x ↦ ⟪evalVecPoly2 (v.1 T) x, bdryNormal x⟫_ℝ) (fun _ ↦ 1)
  map_add' v₁ v₂ := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun T hT ↦ ?_
    rw [bdryCellInner_def, bdryCellInner_def, bdryCellInner_def]
    simp only [mul_one]
    have heq : (fun x ↦ ⟪evalVecPoly2 ((v₁ + v₂).1 T) x, bdryNormal x⟫_ℝ) =
        fun x ↦ ⟪evalVecPoly2 (v₁.1 T) x, bdryNormal x⟫_ℝ +
          ⟪evalVecPoly2 (v₂.1 T) x, bdryNormal x⟫_ℝ := by
      ext x
      simp only [inner_vec2_eq, evalVecPoly2_apply, Submodule.coe_add, Pi.add_apply, evalPoly2_add]
      ring
    rw [heq]
    exact integral_add
      (integrableOn_inner_evalVecPoly2_bdryNormal hB hT (v₁.1 T))
      (integrableOn_inner_evalVecPoly2_bdryNormal hB hT (v₂.1 T))
  map_smul' c v := by
    simp only [RingHom.id_apply, smul_eq_mul]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    rw [bdryCellInner_def, bdryCellInner_def]
    simp only [mul_one]
    have heq : (fun x ↦ ⟪evalVecPoly2 ((c • v).1 T) x, bdryNormal x⟫_ℝ) =
        fun x ↦ c * ⟪evalVecPoly2 (v.1 T) x, bdryNormal x⟫_ℝ := by
      ext x
      simp only [inner_vec2_eq, evalVecPoly2_apply, SetLike.val_smul, Pi.smul_apply, evalPoly2_smul]
      ring
    rw [heq, integral_const_mul]

lemma bdryVelocityNormalFlux_apply {M : CutMesh2D} {bdryOmega : Set Vec2}
    {bdryNormal : Vec2 → Vec2} (hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal)
    {k : ℕ} {fam : HDivFamily} (v : VelocitySpace M k fam) :
    bdryVelocityNormalFlux hB v = ∑ T ∈ M.cutElems,
      bdryCellInner bdryOmega T
        (fun x ↦ ⟪evalVecPoly2 (v.1 T) x, bdryNormal x⟫_ℝ) (fun _ ↦ 1) := by
  rw [bdryVelocityNormalFlux]; rfl

/-- Zero-boundary-flux velocity subspace `\mathbf{V}_{k,h}^0 = \{\mathbf{v}_h \in \mathbf{V}_{k,h}
: \int_{\partial\Omega} \mathbf{v}_h \cdot \mathbf{n} = 0\}` (`eq. (19)`). -/
noncomputable def ZeroFluxVelocitySpace {M : CutMesh2D} {bdryOmega : Set Vec2}
    {bdryNormal : Vec2 → Vec2} (hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal)
    (k : ℕ) (fam : HDivFamily) :
    Submodule ℝ (VelocitySpace M k fam) :=
  LinearMap.ker (bdryVelocityNormalFlux hB)

lemma mem_zeroFluxVelocitySpace_iff {M : CutMesh2D} {bdryOmega : Set Vec2}
    {bdryNormal : Vec2 → Vec2} {hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal}
    {k : ℕ} {fam : HDivFamily} {v : VelocitySpace M k fam} :
    v ∈ ZeroFluxVelocitySpace hB k fam ↔ bdryVelocityNormalFlux hB v = 0 :=
  LinearMap.mem_ker

/-- Boundary Lagrange multiplier space
`Q_{\tilde{k},h}^{\partial\Omega} = \bigoplus_{T \in \mathcal{G}_h} Q_{\tilde{k}}(T)`
(`Section 4.1.2`, eq. `(36)`). -/
noncomputable def BoundaryLagrangeSpace (M : CutMesh2D) (tildeK : ℕ) :
    Submodule ℝ (Affine.Triangle ℝ Vec2 → MvPolynomial (Fin 2) ℝ) :=
  Submodule.pi (M.cutElems : Set (Affine.Triangle ℝ Vec2)) fun _ ↦
    MvPolynomial.restrictTotalDegree (Fin 2) ℝ tildeK

/-- Constant function `c` in the boundary Lagrange multiplier space
`Q_{\tilde{k},h}^{\partial\Omega}`. -/
noncomputable def bdryConstLagrange (M : CutMesh2D) (tildeK : ℕ) (c : ℝ) :
    BoundaryLagrangeSpace M tildeK := by
  classical
  exact ⟨fun T ↦ if T ∈ M.cutElems then MvPolynomial.C c else 0, fun T _ ↦ by
    dsimp only
    split_ifs
    · exact (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr
        ((MvPolynomial.totalDegree_C c).le.trans (Nat.zero_le tildeK))
    · exact Submodule.zero_mem _⟩

lemma bdryConstLagrange_apply_of_mem {M : CutMesh2D} {tildeK : ℕ} (c : ℝ)
    {T : Affine.Triangle ℝ Vec2} (hT : T ∈ M.cutElems) :
    (bdryConstLagrange M tildeK c).1 T = MvPolynomial.C c := by
  classical
  rw [bdryConstLagrange]
  dsimp only
  exact ite_eq_left_iff.mpr fun hnot ↦ absurd hT hnot

/-! ### 3. Discrete 2D de Rham Sequence and Broken Divergence Theorem -/

/-- Elementwise polynomial divergence `\mathrm{div} : \mathbf{V}_{k,h} \to Q_{\hat{k},h}`
(`Remark 1`, line 149). -/
noncomputable def discreteDiv {M : CutMesh2D} {k : ℕ} {fam : HDivFamily} :
    VelocitySpace M k fam →ₗ[ℝ] BrokenPolySpace M (pressureDegree fam k) where
  toFun v := ⟨fun T ↦ FiniteElement.polyDiv (v.1 T), fun T hT ↦ by
    have hvT := v.2.1 T hT
    cases fam with
    | RT =>
      simpa [pressureDegree, localVelocitySubmodule] using
        FiniteElement.polyDiv_mem_restrictTotalDegree_of_mem_localRTSpace hvT
    | BDM =>
      simpa [pressureDegree, localVelocitySubmodule] using
        FiniteElement.polyDiv_mem_restrictTotalDegree_pred_of_mem_localBDMSpace hvT⟩
  map_add' v₁ v₂ := by
    apply Subtype.ext; funext T
    exact map_add FiniteElement.polyDiv (v₁.1 T) (v₂.1 T)
  map_smul' c v := by
    apply Subtype.ext; funext T
    exact map_smul FiniteElement.polyDiv c (v.1 T)

lemma discreteDiv_apply {M : CutMesh2D} {k : ℕ} {fam : HDivFamily}
    (v : VelocitySpace M k fam) (T : Affine.Triangle ℝ Vec2) :
    (discreteDiv v).1 T = FiniteElement.polyDiv (v.1 T) := by
  rw [discreteDiv]; rfl

/-- Polynomial 2D scalar-to-vector curl `\mathrm{curl}\,w = (-\partial_2 w, \partial_1 w)^T`. -/
noncomputable def polyCurlScalar2D :
    MvPolynomial (Fin 2) ℝ →ₗ[ℝ] (Fin 2 → MvPolynomial (Fin 2) ℝ) where
  toFun w := ![-MvPolynomial.pderiv 1 w, MvPolynomial.pderiv 0 w]
  map_add' w₁ w₂ := by
    funext i; fin_cases i <;> simp [map_add, add_comm]
  map_smul' c w := by
    funext i; fin_cases i <;> simp

private lemma polyCurlScalar2D_mem_localBDMSpace {k : ℕ} {w : MvPolynomial (Fin 2) ℝ}
    (hw : w ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℝ (k + 1)) :
    polyCurlScalar2D w ∈ FiniteElement.localBDMSpace 2 k := by
  have hd0 : MvPolynomial.pderiv 0 w ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℝ k := by
    have h := FiniteElement.pderiv_mem_restrictTotalDegree_pred_of_mem_localBDMSpace
      (d := 2) (k := k + 1) (v := fun _ ↦ w)
      (FiniteElement.mem_localBDMSpace_iff.mpr fun _ ↦
        (MvPolynomial.mem_restrictTotalDegree _ _ _).mp hw) 0 0
    simpa using h
  have hd1 : MvPolynomial.pderiv 1 w ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℝ k := by
    have h := FiniteElement.pderiv_mem_restrictTotalDegree_pred_of_mem_localBDMSpace
      (d := 2) (k := k + 1) (v := fun _ ↦ w)
      (FiniteElement.mem_localBDMSpace_iff.mpr fun _ ↦
        (MvPolynomial.mem_restrictTotalDegree _ _ _).mp hw) 0 1
    simpa using h
  refine FiniteElement.mem_localBDMSpace_iff.mpr fun i ↦ ?_
  rw [polyCurlScalar2D, LinearMap.coe_mk, AddHom.coe_mk]
  fin_cases i
  · exact (MvPolynomial.mem_restrictTotalDegree _ _ _).mp (Submodule.neg_mem _ hd1)
  · exact (MvPolynomial.mem_restrictTotalDegree _ _ _).mp hd0

/-- Exactness of the polynomial 2D de Rham sequence (`Remark 1`, line 149):
`\mathrm{div}(\mathrm{curl}\,w) = 0` for every scalar polynomial `w`. -/
theorem polyDiv_polyCurlScalar2D (w : MvPolynomial (Fin 2) ℝ) :
    FiniteElement.polyDiv (polyCurlScalar2D w) = 0 := by
  simp only [FiniteElement.polyDiv_apply, Fin.sum_univ_two, polyCurlScalar2D, LinearMap.coe_mk,
    AddHom.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, map_neg]
  rw [MvPolynomial.pderiv_comm 0 1 w]
  ring

private lemma inner_evalVecPoly2_polyCurlScalar2D_normal (p : MvPolynomial (Fin 2) ℝ)
    (e : MeshEdge2D) (t : ℝ) :
    ⟪evalVecPoly2 (polyCurlScalar2D p) (e.p0 + t • (e.p1 - e.p0)), e.normal⟫_ℝ =
      -(e.length)⁻¹ * deriv (fun s : ℝ ↦ evalPoly2 p (e.p0 + s • (e.p1 - e.p0))) t := by
  let γ : ℝ → Vec2 := fun s ↦ e.p0 + s • (e.p1 - e.p0)
  have hγ_hasDeriv : HasDerivAt γ (e.p1 - e.p0) t := by
    simpa [γ] using (hasDerivAt_id t).smul_const (e.p1 - e.p0) |>.const_add e.p0
  have hcomp : HasDerivAt (fun s ↦ evalPoly2 p (γ s))
      ((fderiv ℝ (evalPoly2 p) (γ t)) (e.p1 - e.p0)) t :=
    (evalPoly2_differentiable p).differentiableAt.hasFDerivAt.comp_hasDerivAt t hγ_hasDeriv
  have hbasis : e.p1 - e.p0 =
      (e.p1 0 - e.p0 0) • EuclideanSpace.single 0 1 +
      (e.p1 1 - e.p0 1) • EuclideanSpace.single 1 1 := by
    ext i; fin_cases i <;> simp
  have hfderiv_expand : (fderiv ℝ (evalPoly2 p) (γ t)) (e.p1 - e.p0) =
      (e.p1 0 - e.p0 0) * partialDeriv2 0 (evalPoly2 p) (γ t) +
      (e.p1 1 - e.p0 1) * partialDeriv2 1 (evalPoly2 p) (γ t) := by
    rw [hbasis, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      partialDeriv2_def, partialDeriv2_def]
  rw [hcomp.deriv, hfderiv_expand]
  simp only [inner_vec2_eq, evalVecPoly2_apply, polyCurlScalar2D, LinearMap.coe_mk, AddHom.coe_mk,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, evalPoly2_neg,
    evalPoly2_pderiv, MeshEdge2D.normal_zero, MeshEdge2D.normal_one, MeshEdge2D.tangent_def,
    PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
  change (-partialDeriv2 1 (evalPoly2 p) (γ t)) * (e.length⁻¹ * (e.p1 1 - e.p0 1)) +
      partialDeriv2 0 (evalPoly2 p) (γ t) * -(e.length⁻¹ * (e.p1 0 - e.p0 0)) =
    -e.length⁻¹ * ((e.p1 0 - e.p0 0) * partialDeriv2 0 (evalPoly2 p) (γ t) +
      (e.p1 1 - e.p0 1) * partialDeriv2 1 (evalPoly2 p) (γ t))
  ring

/-- Discrete 2D scalar-to-vector curl `\mathrm{curl} : W_{k+1,h} \to \mathbf{V}_{k,h}`
(`Remark 1`, line 149: `\mathrm{curl}(W_{k+1,h}) \subset \mathbf{V}_{k,h}`). -/
noncomputable def discreteCurl {M : CutMesh2D} {k : ℕ} {fam : HDivFamily} :
    VorticitySpace M k →ₗ[ℝ] VelocitySpace M k fam where
  toFun w := ⟨fun T ↦ polyCurlScalar2D (w.1 T),
    ⟨fun T hT ↦ by
      have hbdm := polyCurlScalar2D_mem_localBDMSpace (w.2.1 T hT)
      cases fam with
      | BDM => exact hbdm
      | RT => exact FiniteElement.localBDMSpace_le_localRTSpace 2 k hbdm,
     fun e he x hx ↦ by
      rw [segment_eq_image] at hx
      rcases hx with ⟨t, ht_mem, rfl⟩
      let γ : ℝ → Vec2 := fun s ↦ e.p0 + s • (e.p1 - e.p0)
      have hγt : (fun θ : ℝ ↦ (1 - θ) • e.p0 + θ • e.p1) t = γ t := by dsimp only [γ]; module
      rw [hγt]
      let fPos : ℝ → ℝ := fun s ↦ evalPoly2 (w.1 e.posElem) (γ s)
      let fNeg : ℝ → ℝ := fun s ↦ evalPoly2 (w.1 e.negElem) (γ s)
      have hγ_contDiff : ContDiff ℝ 2 γ :=
        contDiff_const.add (contDiff_id.smul contDiff_const)
      have hPos_smooth : ContDiff ℝ 2 fPos := (evalPoly2_contDiff (w.1 e.posElem)).comp hγ_contDiff
      have hNeg_smooth : ContDiff ℝ 2 fNeg := (evalPoly2_contDiff (w.1 e.negElem)).comp hγ_contDiff
      have hEqOn : Set.EqOn fPos fNeg (Set.Ioo (0 : ℝ) 1) := by
        intro s hs
        have hγs : γ s ∈ segment ℝ e.p0 e.p1 := by
          rw [segment_eq_image]
          refine ⟨s, Set.Ioo_subset_Icc_self hs, ?_⟩
          dsimp only [γ]; module
        exact w.2.2 e he (γ s) hγs
      have hDerivEqOn : Set.EqOn (deriv fPos) (deriv fNeg) (Set.Ioo (0 : ℝ) 1) := by
        intro s hs
        exact (Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hs) hEqOn).deriv_eq
      have hDerivEqCl : Set.EqOn (deriv fPos) (deriv fNeg) (Set.Icc (0 : ℝ) 1) := by
        rw [← closure_Ioo (zero_ne_one (α := ℝ))]
        exact hDerivEqOn.closure
          (hPos_smooth.continuous_deriv (by norm_num))
          (hNeg_smooth.continuous_deriv (by norm_num))
      have hdt := hDerivEqCl ht_mem
      rw [inner_evalVecPoly2_polyCurlScalar2D_normal (w.1 e.posElem) e t,
        inner_evalVecPoly2_polyCurlScalar2D_normal (w.1 e.negElem) e t]
      exact congrArg (fun d ↦ -(e.length)⁻¹ * d) hdt⟩⟩
  map_add' w₁ w₂ := by
    apply Subtype.ext; funext T
    exact map_add polyCurlScalar2D (w₁.1 T) (w₂.1 T)
  map_smul' c w := by
    apply Subtype.ext; funext T
    exact map_smul polyCurlScalar2D c (w.1 T)

/-- Exactness of the discrete 2D de Rham complex (`Remark 1`, line 149):
`\mathrm{div}(\mathrm{curl}\,w_h) = 0` in `Q_{\hat{k},h}` for every `w_h \in W_{k+1,h}`. -/
theorem discreteDiv_discreteCurl {M : CutMesh2D} {k : ℕ} {fam : HDivFamily}
    (w : VorticitySpace M k) :
    discreteDiv (discreteCurl (fam := fam) w) = 0 := by
  apply Subtype.ext; funext T
  exact polyDiv_polyCurlScalar2D (w.1 T)

/-- Any pointwise divergence-free field `\mathbf{u}_h \in \mathbf{V}_{k,h}` satisfies
`\int_{\partial\Omega} \mathbf{u}_h \cdot \mathbf{n} = \int_\Omega \mathrm{div}\,\mathbf{u}_h = 0`
and hence lies in `\mathbf{V}_{k,h}^0` (`NumericalMethods.tex:253`). -/
theorem mem_zeroFluxVelocitySpace_of_discreteDiv_eq_zero
    {M : CutMesh2D} {bdryOmega : Set Vec2} {bdryNormal : Vec2 → Vec2}
    {hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal}
    {k : ℕ} {fam : HDivFamily} {u : VelocitySpace M k fam}
    (hIBP : brokenOmegaIntegral (discreteDiv u) = bdryVelocityNormalFlux hB u)
    (hu : discreteDiv u = 0) :
    u ∈ ZeroFluxVelocitySpace hB k fam := by
  rw [mem_zeroFluxVelocitySpace_iff, ← hIBP, hu, map_zero]

@[simp] lemma evalVecPoly2_zero (x : Vec2) : evalVecPoly2 0 x = 0 := by
  ext i; simp

@[simp] lemma evalVecPoly2_add (u v : Fin 2 → MvPolynomial (Fin 2) ℝ) (x : Vec2) :
    evalVecPoly2 (u + v) x = evalVecPoly2 u x + evalVecPoly2 v x := by
  ext i; simp

@[simp] lemma evalVecPoly2_sub (u v : Fin 2 → MvPolynomial (Fin 2) ℝ) (x : Vec2) :
    evalVecPoly2 (u - v) x = evalVecPoly2 u x - evalVecPoly2 v x := by
  ext i; simp

@[simp] lemma evalVecPoly2_neg (u : Fin 2 → MvPolynomial (Fin 2) ℝ) (x : Vec2) :
    evalVecPoly2 (-u) x = -evalVecPoly2 u x := by
  ext i; simp

@[simp] lemma evalVecPoly2_smul (c : ℝ) (u : Fin 2 → MvPolynomial (Fin 2) ℝ) (x : Vec2) :
    evalVecPoly2 (c • u) x = c • evalVecPoly2 u x := by
  ext i; simp [smul_eq_mul]

lemma evalVecPoly2_contDiff (v : Fin 2 → MvPolynomial (Fin 2) ℝ) :
    ContDiff ℝ 2 (evalVecPoly2 v) := by
  have heq : evalVecPoly2 v =
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm ∘
        fun x i ↦ evalPoly2 (v i) x := by
    ext x i; rfl
  rw [heq]
  refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.contDiff.comp ?_
  rw [contDiff_pi]
  intro i
  exact evalPoly2_contDiff (v i)

lemma evalVecPoly2_differentiable (v : Fin 2 → MvPolynomial (Fin 2) ℝ) :
    Differentiable ℝ (evalVecPoly2 v) :=
  (evalVecPoly2_contDiff v).differentiable (by norm_num)

lemma mem_vorticitySpace_iff {M : CutMesh2D} {k : ℕ}
    {w : Affine.Triangle ℝ Vec2 → MvPolynomial (Fin 2) ℝ} :
    w ∈ VorticitySpace M k ↔
      (∀ T ∈ M.activeElems, w T ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℝ (k + 1)) ∧
      (∀ e ∈ M.intEdges, ∀ x ∈ segment ℝ e.p0 e.p1,
        evalPoly2 (w e.posElem) x = evalPoly2 (w e.negElem) x) := Iff.rfl

lemma mem_velocitySpace_iff {M : CutMesh2D} {k : ℕ} {fam : HDivFamily}
    {v : Affine.Triangle ℝ Vec2 → Fin 2 → MvPolynomial (Fin 2) ℝ} :
    v ∈ VelocitySpace M k fam ↔
      (∀ T ∈ M.activeElems, v T ∈ localVelocitySubmodule fam k) ∧
      (∀ e ∈ M.intEdges, ∀ x ∈ segment ℝ e.p0 e.p1,
        ⟪evalVecPoly2 (v e.posElem) x, e.normal⟫_ℝ =
          ⟪evalVecPoly2 (v e.negElem) x, e.normal⟫_ℝ) := Iff.rfl

lemma mem_boundaryLagrangeSpace_iff {M : CutMesh2D} {tildeK : ℕ}
    {xi : Affine.Triangle ℝ Vec2 → MvPolynomial (Fin 2) ℝ} :
    xi ∈ BoundaryLagrangeSpace M tildeK ↔
      ∀ T ∈ M.cutElems, xi T ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℝ tildeK := by
  rw [BoundaryLagrangeSpace]; exact Submodule.mem_pi

@[simp] lemma polyCurlScalar2D_apply_zero (w : MvPolynomial (Fin 2) ℝ) :
    polyCurlScalar2D w 0 = -MvPolynomial.pderiv 1 w := by
  rw [polyCurlScalar2D]; rfl

@[simp] lemma polyCurlScalar2D_apply_one (w : MvPolynomial (Fin 2) ℝ) :
    polyCurlScalar2D w 1 = MvPolynomial.pderiv 0 w := by
  rw [polyCurlScalar2D]; rfl

lemma evalVecPoly2_polyCurlScalar2D (w : MvPolynomial (Fin 2) ℝ) (x : Vec2) :
    evalVecPoly2 (polyCurlScalar2D w) x = curlScalar2D (evalPoly2 w) x := by
  ext i
  fin_cases i
  · simp [evalPoly2_pderiv]
  · simp [evalPoly2_pderiv]

lemma discreteCurl_apply {M : CutMesh2D} {k : ℕ} {fam : HDivFamily}
    (w : VorticitySpace M k) (T : Affine.Triangle ℝ Vec2) :
    (discreteCurl (fam := fam) w).1 T = polyCurlScalar2D (w.1 T) := by
  rw [discreteCurl]; rfl

lemma evalPoly2_discreteDiv_apply {M : CutMesh2D} {k : ℕ} {fam : HDivFamily}
    (v : VelocitySpace M k fam) (T : Affine.Triangle ℝ Vec2) (x : Vec2) :
    evalPoly2 ((discreteDiv v).1 T) x = div2D (evalVecPoly2 (v.1 T)) x := by
  rw [discreteDiv_apply, evalPoly2_polyDiv_eq_div2D]

lemma brokenPolySpace_zero_apply {M : CutMesh2D} {deg : ℕ} (T : Affine.Triangle ℝ Vec2) :
    (0 : BrokenPolySpace M deg).1 T = 0 := rfl

lemma brokenPolySpace_add_apply {M : CutMesh2D} {deg : ℕ}
    (p q : BrokenPolySpace M deg) (T : Affine.Triangle ℝ Vec2) :
    (p + q).1 T = p.1 T + q.1 T := rfl

lemma brokenPolySpace_sub_apply {M : CutMesh2D} {deg : ℕ}
    (p q : BrokenPolySpace M deg) (T : Affine.Triangle ℝ Vec2) :
    (p - q).1 T = p.1 T - q.1 T := rfl

lemma brokenPolySpace_neg_apply {M : CutMesh2D} {deg : ℕ}
    (p : BrokenPolySpace M deg) (T : Affine.Triangle ℝ Vec2) :
    (-p).1 T = -p.1 T := rfl

lemma brokenPolySpace_smul_apply {M : CutMesh2D} {deg : ℕ}
    (c : ℝ) (p : BrokenPolySpace M deg) (T : Affine.Triangle ℝ Vec2) :
    (c • p).1 T = c • p.1 T := rfl

lemma vorticitySpace_zero_apply {M : CutMesh2D} {k : ℕ} (T : Affine.Triangle ℝ Vec2) :
    (0 : VorticitySpace M k).1 T = 0 := rfl

lemma vorticitySpace_add_apply {M : CutMesh2D} {k : ℕ}
    (w₁ w₂ : VorticitySpace M k) (T : Affine.Triangle ℝ Vec2) :
    (w₁ + w₂).1 T = w₁.1 T + w₂.1 T := rfl

lemma vorticitySpace_sub_apply {M : CutMesh2D} {k : ℕ}
    (w₁ w₂ : VorticitySpace M k) (T : Affine.Triangle ℝ Vec2) :
    (w₁ - w₂).1 T = w₁.1 T - w₂.1 T := rfl

lemma vorticitySpace_neg_apply {M : CutMesh2D} {k : ℕ}
    (w : VorticitySpace M k) (T : Affine.Triangle ℝ Vec2) :
    (-w).1 T = -w.1 T := rfl

lemma vorticitySpace_smul_apply {M : CutMesh2D} {k : ℕ}
    (c : ℝ) (w : VorticitySpace M k) (T : Affine.Triangle ℝ Vec2) :
    (c • w).1 T = c • w.1 T := rfl

lemma velocitySpace_zero_apply {M : CutMesh2D} {k : ℕ} {fam : HDivFamily}
    (T : Affine.Triangle ℝ Vec2) :
    (0 : VelocitySpace M k fam).1 T = 0 := rfl

lemma velocitySpace_add_apply {M : CutMesh2D} {k : ℕ} {fam : HDivFamily}
    (u v : VelocitySpace M k fam) (T : Affine.Triangle ℝ Vec2) :
    (u + v).1 T = u.1 T + v.1 T := rfl

lemma velocitySpace_sub_apply {M : CutMesh2D} {k : ℕ} {fam : HDivFamily}
    (u v : VelocitySpace M k fam) (T : Affine.Triangle ℝ Vec2) :
    (u - v).1 T = u.1 T - v.1 T := rfl

lemma velocitySpace_neg_apply {M : CutMesh2D} {k : ℕ} {fam : HDivFamily}
    (u : VelocitySpace M k fam) (T : Affine.Triangle ℝ Vec2) :
    (-u).1 T = -u.1 T := rfl

lemma velocitySpace_smul_apply {M : CutMesh2D} {k : ℕ} {fam : HDivFamily}
    (c : ℝ) (u : VelocitySpace M k fam) (T : Affine.Triangle ℝ Vec2) :
    (c • u).1 T = c • u.1 T := rfl

lemma boundaryLagrangeSpace_zero_apply {M : CutMesh2D} {tildeK : ℕ}
    (T : Affine.Triangle ℝ Vec2) :
    (0 : BoundaryLagrangeSpace M tildeK).1 T = 0 := rfl

lemma boundaryLagrangeSpace_add_apply {M : CutMesh2D} {tildeK : ℕ}
    (xi chi : BoundaryLagrangeSpace M tildeK) (T : Affine.Triangle ℝ Vec2) :
    (xi + chi).1 T = xi.1 T + chi.1 T := rfl

lemma boundaryLagrangeSpace_sub_apply {M : CutMesh2D} {tildeK : ℕ}
    (xi chi : BoundaryLagrangeSpace M tildeK) (T : Affine.Triangle ℝ Vec2) :
    (xi - chi).1 T = xi.1 T - chi.1 T := rfl

lemma boundaryLagrangeSpace_neg_apply {M : CutMesh2D} {tildeK : ℕ}
    (xi : BoundaryLagrangeSpace M tildeK) (T : Affine.Triangle ℝ Vec2) :
    (-xi).1 T = -xi.1 T := rfl

lemma boundaryLagrangeSpace_smul_apply {M : CutMesh2D} {tildeK : ℕ}
    (c : ℝ) (xi : BoundaryLagrangeSpace M tildeK) (T : Affine.Triangle ℝ Vec2) :
    (c • xi).1 T = c • xi.1 T := rfl

lemma zeroMeanPressureSpace_add_val {M : CutMesh2D} {deg : ℕ}
    (p q : ZeroMeanPressureSpace M deg) : (p + q).1 = p.1 + q.1 := rfl

lemma zeroMeanPressureSpace_sub_val {M : CutMesh2D} {deg : ℕ}
    (p q : ZeroMeanPressureSpace M deg) : (p - q).1 = p.1 - q.1 := rfl

lemma zeroMeanPressureSpace_neg_val {M : CutMesh2D} {deg : ℕ}
    (p : ZeroMeanPressureSpace M deg) : (-p).1 = -p.1 := rfl

lemma zeroMeanPressureSpace_smul_val {M : CutMesh2D} {deg : ℕ}
    (c : ℝ) (p : ZeroMeanPressureSpace M deg) : (c • p).1 = c • p.1 := rfl

lemma zeroFluxVelocitySpace_add_val {M : CutMesh2D} {bdryOmega : Set Vec2}
    {bdryNormal : Vec2 → Vec2} {hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal}
    {k : ℕ} {fam : HDivFamily} (u v : ZeroFluxVelocitySpace hB k fam) :
    (u + v).1 = u.1 + v.1 := rfl

lemma zeroFluxVelocitySpace_sub_val {M : CutMesh2D} {bdryOmega : Set Vec2}
    {bdryNormal : Vec2 → Vec2} {hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal}
    {k : ℕ} {fam : HDivFamily} (u v : ZeroFluxVelocitySpace hB k fam) :
    (u - v).1 = u.1 - v.1 := rfl

lemma zeroFluxVelocitySpace_neg_val {M : CutMesh2D} {bdryOmega : Set Vec2}
    {bdryNormal : Vec2 → Vec2} {hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal}
    {k : ℕ} {fam : HDivFamily} (u : ZeroFluxVelocitySpace hB k fam) :
    (-u).1 = -u.1 := rfl

lemma zeroFluxVelocitySpace_smul_val {M : CutMesh2D} {bdryOmega : Set Vec2}
    {bdryNormal : Vec2 → Vec2} {hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal}
    {k : ℕ} {fam : HDivFamily} (c : ℝ) (u : ZeroFluxVelocitySpace hB k fam) :
    (c • u).1 = c • u.1 := rfl

/-- If a discrete velocity field `\mathbf{v}_h \in \mathbf{V}_{k,h}` agrees on each cut boundary
cell `T \cap \partial\Omega` with a continuous vector field `\mathbf{w}`, then its boundary normal
flux equals the global Hausdorff boundary integral `\int_{\partial\Omega} \mathbf{w} \cdot
\mathbf{n}\,\mathrm{d}s`. -/
theorem bdryVelocityNormalFlux_eq_setIntegral {M : CutMesh2D} {bdryOmega : Set Vec2}
    {bdryNormal : Vec2 → Vec2} (hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal)
    {k : ℕ} {fam : HDivFamily} (v : VelocitySpace M k fam) {w : Vec2 → Vec2}
    (hw_cont : Continuous w)
    (hw_eq : ∀ T ∈ M.cutElems, ∀ x ∈ T.closedInterior ∩ bdryOmega,
      evalVecPoly2 (v.1 T) x = w x) :
    bdryVelocityNormalFlux hB v =
      ∫ x in bdryOmega, ⟪w x, bdryNormal x⟫_ℝ ∂μHE[1] := by
  have hsub : ⋃ T ∈ M.cutElems, (T.closedInterior ∩ bdryOmega) ⊆ bdryOmega :=
    iUnion₂_subset fun _ _ ↦ Set.inter_subset_right
  have hae_eq : bdryOmega =ᵐ[μHE[1]] ⋃ T ∈ M.cutElems, (T.closedInterior ∩ bdryOmega) := by
    rw [Filter.eventuallyEqSet_iff]
    refine measure_mono_null (fun x hx ↦ ?_) hB.cover_ae
    by_cases hx_b : x ∈ bdryOmega
    · exact ⟨hx_b, fun hx_u ↦ hx (iff_of_true hx_b hx_u)⟩
    · exact False.elim (hx (iff_of_false hx_b fun hx_u ↦ hx_b (hsub hx_u)))
  rw [bdryVelocityNormalFlux_apply]
  have hsum : (∑ T ∈ M.cutElems,
      bdryCellInner bdryOmega T (fun x ↦ ⟪evalVecPoly2 (v.1 T) x, bdryNormal x⟫_ℝ) (fun _ ↦ 1)) =
      ∑ T ∈ M.cutElems,
        ∫ x in T.closedInterior ∩ bdryOmega, ⟪w x, bdryNormal x⟫_ℝ ∂μHE[1] := by
    refine Finset.sum_congr rfl fun T hT ↦ ?_
    rw [bdryCellInner_def]
    refine setIntegral_congr_fun
      ((FiniteElement.isCompact_closedInterior T).measurableSet.inter hB.bdry_measurable)
      fun x hx ↦ ?_
    rw [hw_eq T hT x hx, mul_one]
  rw [hsum, setIntegral_congr_set hae_eq]
  symm
  refine TauCeti.MeasureTheory.integral_biUnion_finset₀ M.cutElems ?_ ?_ ?_
  · intro T₁ hT₁ T₂ hT₂ hne
    exact hB.cell_pairwise_aeDisjoint T₁ hT₁ T₂ hT₂ hne
  · intro T _
    exact ((FiniteElement.isCompact_closedInterior T).measurableSet.inter
      hB.bdry_measurable).nullMeasurableSet
  · rw [integrableOn_finset_iUnion]
    intro T hT
    obtain ⟨B, hB_bound⟩ :=
      (FiniteElement.isCompact_closedInterior T).exists_bound_of_continuousOn hw_cont.continuousOn
    have hn_meas : AEStronglyMeasurable bdryNormal
        (μHE[1].restrict (T.closedInterior ∩ bdryOmega)) :=
      hB.normal_aestronglyMeasurable.mono_measure
        (Measure.restrict_mono Set.inter_subset_right le_rfl)
    have hn0 : AEStronglyMeasurable (fun x ↦ bdryNormal x 0)
        (μHE[1].restrict (T.closedInterior ∩ bdryOmega)) :=
      (EuclideanSpace.proj 0 : Vec2 →L[ℝ] ℝ).continuous.comp_aestronglyMeasurable hn_meas
    have hn1 : AEStronglyMeasurable (fun x ↦ bdryNormal x 1)
        (μHE[1].restrict (T.closedInterior ∩ bdryOmega)) :=
      (EuclideanSpace.proj 1 : Vec2 →L[ℝ] ℝ).continuous.comp_aestronglyMeasurable hn_meas
    have hw0 : AEStronglyMeasurable (fun x ↦ w x 0)
        (μHE[1].restrict (T.closedInterior ∩ bdryOmega)) :=
      ((EuclideanSpace.proj 0 : Vec2 →L[ℝ] ℝ).continuous.comp hw_cont).aestronglyMeasurable
    have hw1 : AEStronglyMeasurable (fun x ↦ w x 1)
        (μHE[1].restrict (T.closedInterior ∩ bdryOmega)) :=
      ((EuclideanSpace.proj 1 : Vec2 →L[ℝ] ℝ).continuous.comp hw_cont).aestronglyMeasurable
    have hmeas : AEStronglyMeasurable (fun x ↦ ⟪w x, bdryNormal x⟫_ℝ)
        (μHE[1].restrict (T.closedInterior ∩ bdryOmega)) := by
      have heq : (fun x ↦ ⟪w x, bdryNormal x⟫_ℝ) =
          fun x ↦ w x 0 * bdryNormal x 0 + w x 1 * bdryNormal x 1 := by
        ext x; exact inner_vec2_eq _ _
      rw [heq]
      exact (hw0.mul hn0).add (hw1.mul hn1)
    refine (integrableOn_const (C := B) (hB.cell_lt_top T hT).ne).mono' hmeas ?_
    refine (ae_restrict_iff' ((FiniteElement.isCompact_closedInterior T).measurableSet.inter
      hB.bdry_measurable)).mpr (Eventually.of_forall fun x hx ↦ ?_)
    calc ‖⟪w x, bdryNormal x⟫_ℝ‖
        ≤ ‖w x‖ * ‖bdryNormal x‖ := norm_inner_le_norm _ _
      _ ≤ B * 1 := mul_le_mul (hB_bound x hx.1) (by rw [hB.normal_unit x hx.2])
          (norm_nonneg _) (le_trans (norm_nonneg _) (hB_bound x hx.1))
      _ = B := mul_one B

end Papers.arxiv_2304_14230
