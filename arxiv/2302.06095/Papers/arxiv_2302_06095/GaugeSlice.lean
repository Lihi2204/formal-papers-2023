module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. N. Storchak, "On the geometric
   representation of the path integral reduction Jacobian in the path integral for interacting
   systems: The case of dependent coordinates in the description of reduced motion on the orbit
   space", arXiv:2302.06095 (v1), https://arxiv.org/abs/2302.06095. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Complex.Basic
public import Papers.arxiv_2302_06095.LieAdjoint
import PaperLib.Analysis.Matrix.LogDet
import PaperLib.Analysis.ODE.ParametricLinear
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic

/-!
# Partial-Derivative Calculus, Principal-Bundle Gauge Slice, and Core Geometric Objects

This module defines the coordinate partial-derivative API (`pderiv`), the principal-bundle
gauge-fixing chart `GaugeSlice`, and all core Section 2, Section 3, Section 4, and Appendix A
geometric tensors and operators of `arXiv:2302.06095v1`, proved under standard Lean axioms.

## Main declarations

- **Coordinates**: `Idx`, `BundleIdx`, `CoordSpace`, `coordP`, `coordV`, `mkCoord`.
- **Partial derivatives**: `pderiv`, `pderiv_comm`, `contDiffOn_pderiv`, `pderiv_matrix_inv`,
  `contDiffOn_matrix_inv_entry`, `pderiv_log_det_posDef`, `contDiffOn_log_det_posDef`.
- **Gauge slice**: `GaugeSlice`, `fullDomain`, `isOpen_fullDomain`.
- **Metrics and projectors**: `metricFull`, `metricFullInv`, `killingV`, `killingFull`,
  `orbitMetricP`, `orbitMetricV`, `orbitMetric`, `orbitMetricInv`, `chiGrad`, `chiGradFull`,
  `fpMatrix`, `fpMatrixInv`, `lambdaMat`, `lambdaFull`, `projN`, `projPi`, `chiTranspose`,
  `chiChiTranspose`, `projPPerpP`, `projPPerp`, `horizMetric`, `horizMetricInv`,
  `adaptedMetric`, `adaptedMetricPseudoInv`.
- **Connection, curvature, and operators**: `mechConn`, `twistedMechConn`, `mechCurv`,
  `twistedMechCurv`, `logDetOrbit`, `sigmaDeriv`, `sigmaDeriv2`, `horizChristoffelLower`,
  `horizChristoffel`, `meanCurvNormalP`, `meanCurvNormalV`, `horizLaplacian`, `sigmaGradSq`,
  `reducedJacobianTilde`, `reducedJacobian`, `reducedLaplacian`, `reducedKolmogorovOp`,
  `reducedHamiltonian`.

## Source correspondence

- `main.tex` (`arXiv:2302.06095v1`):
  Section 2 (lines 96–465), Section 3 (lines 471–601), Section 4 (lines 1462–1479),
  Appendix A (lines 1484–1638).

## Formalization notes

- `main.tex` lines 318, 357, 385: `metric2c` omits $P_\perp$ and $\det P_\perp = 0$ (`O3Errata`).
-/

public section

noncomputable section

namespace Papers.arxiv_2302_06095

open scoped ContDiff Manifold Matrix
open Filter Matrix Topology

/-! ### Index and coordinate spaces -/

/-- Combined horizontal coordinate index $\tilde A = (A, a)$ on $\mathcal P \times \mathcal V$. -/
abbrev Idx (nP nV : ℕ) : Type := Fin nP ⊕ Fin nV

/-- Full principal-bundle coordinate index $\mathscr A = (A, a, \alpha)$. -/
abbrev BundleIdx (nP nV nG : ℕ) : Type := Idx nP nV ⊕ Fin nG

/-- Local coordinate space $\mathbb R^{n_{\mathcal P}} \times \mathbb R^{n_{\mathcal V}}$. -/
abbrev CoordSpace (nP nV : ℕ) : Type := Idx nP nV → ℝ

/-- Projection of `CoordSpace nP nV` onto its $\mathcal P$-coordinates $Q^A$. -/
def coordP {nP nV : ℕ} (x : CoordSpace nP nV) : Fin nP → ℝ := fun A ↦ x (Sum.inl A)

/-- Defining formula for `coordP`. -/
theorem coordP_def {nP nV : ℕ} (x : CoordSpace nP nV) :
    coordP x = fun A ↦ x (Sum.inl A) := by ext A; rw [coordP]

/-- Coordinate evaluation of `coordP`. -/
@[simp] theorem coordP_apply {nP nV : ℕ} (x : CoordSpace nP nV) (A : Fin nP) :
    coordP x A = x (Sum.inl A) := by rw [coordP]

/-- Projection of `CoordSpace nP nV` onto its $\mathcal V$-coordinates $f^a$. -/
def coordV {nP nV : ℕ} (x : CoordSpace nP nV) : Fin nV → ℝ := fun a ↦ x (Sum.inr a)

/-- Defining formula for `coordV`. -/
theorem coordV_def {nP nV : ℕ} (x : CoordSpace nP nV) :
    coordV x = fun a ↦ x (Sum.inr a) := by ext a; rw [coordV]

/-- Coordinate evaluation of `coordV`. -/
@[simp] theorem coordV_apply {nP nV : ℕ} (x : CoordSpace nP nV) (a : Fin nV) :
    coordV x a = x (Sum.inr a) := by rw [coordV]

/-- Combine $\mathcal P$-coordinates $Q$ and $\mathcal V$-coordinates $f$ into `CoordSpace`. -/
def mkCoord {nP nV : ℕ} (Q : Fin nP → ℝ) (f : Fin nV → ℝ) : CoordSpace nP nV := Sum.elim Q f

/-- Defining formula for `mkCoord`. -/
theorem mkCoord_def {nP nV : ℕ} (Q : Fin nP → ℝ) (f : Fin nV → ℝ) :
    mkCoord Q f = Sum.elim Q f := by rw [mkCoord]

/-- Evaluation of `mkCoord` on a $\mathcal P$-index. -/
@[simp] theorem mkCoord_inl {nP nV : ℕ} (Q : Fin nP → ℝ) (f : Fin nV → ℝ) (A : Fin nP) :
    mkCoord Q f (Sum.inl A) = Q A := by rw [mkCoord, Sum.elim_inl]

/-- Evaluation of `mkCoord` on a $\mathcal V$-index. -/
@[simp] theorem mkCoord_inr {nP nV : ℕ} (Q : Fin nP → ℝ) (f : Fin nV → ℝ) (a : Fin nV) :
    mkCoord Q f (Sum.inr a) = f a := by rw [mkCoord, Sum.elim_inr]

/-- `coordP` recovers the first component of `mkCoord`. -/
@[simp] theorem coordP_mkCoord {nP nV : ℕ} (Q : Fin nP → ℝ) (f : Fin nV → ℝ) :
    coordP (mkCoord Q f) = Q := by ext A; simp

/-- `coordV` recovers the second component of `mkCoord`. -/
@[simp] theorem coordV_mkCoord {nP nV : ℕ} (Q : Fin nP → ℝ) (f : Fin nV → ℝ) :
    coordV (mkCoord Q f) = f := by ext a; simp

/-- Reassembling `coordP x` and `coordV x` via `mkCoord` recovers `x`. -/
@[simp] theorem mkCoord_coordP_coordV {nP nV : ℕ} (x : CoordSpace nP nV) :
    mkCoord (coordP x) (coordV x) = x := by ext I; cases I <;> simp

private def coordPCLM (nP nV : ℕ) : CoordSpace nP nV →L[ℝ] (Fin nP → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := coordP, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

private def coordVCLM (nP nV : ℕ) : CoordSpace nP nV →L[ℝ] (Fin nV → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := coordV, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

/-- Smoothness of `coordP` to every regularity order. -/
theorem contDiff_coordP {nP nV : ℕ} {m : WithTop ℕ∞} :
    ContDiff ℝ m (coordP (nP := nP) (nV := nV)) := (coordPCLM nP nV).contDiff

/-- Smoothness of `coordV` to every regularity order. -/
theorem contDiff_coordV {nP nV : ℕ} {m : WithTop ℕ∞} :
    ContDiff ℝ m (coordV (nP := nP) (nV := nV)) := (coordVCLM nP nV).contDiff

/-! ### Partial-derivative calculus (`pderiv`) -/

/-- Coordinate partial derivative $\partial_I \varphi(x)$ along `Pi.single I 1`. -/
def pderiv {ι F : Type*} [DecidableEq ι]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (I : ι) (φ : (ι → ℝ) → F) (x : ι → ℝ) : F :=
  fderiv ℝ φ x (Pi.single I 1)

/-- Defining formula for `pderiv`. -/
theorem pderiv_def {ι F : Type*} [DecidableEq ι]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (I : ι) (φ : (ι → ℝ) → F) (x : ι → ℝ) :
    pderiv I φ x = fderiv ℝ φ x (Pi.single I 1) := by rw [pderiv]

/-- Partial derivative of a constant function vanishes. -/
@[simp] theorem pderiv_const {ι F : Type*} [DecidableEq ι]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (I : ι) (c : F) (x : ι → ℝ) :
    pderiv I (fun _ : ι → ℝ ↦ c) x = 0 := by simp [pderiv]

/-- Additivity of `pderiv`. -/
theorem pderiv_add {ι F : Type*} [Finite ι] [DecidableEq ι]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (I : ι) {φ ψ : (ι → ℝ) → F} {x : ι → ℝ}
    (hφ : DifferentiableAt ℝ φ x) (hψ : DifferentiableAt ℝ ψ x) :
    pderiv I (fun y ↦ φ y + ψ y) x = pderiv I φ x + pderiv I ψ x := by
  let _ : Fintype ι := Fintype.ofFinite ι
  rw [pderiv, pderiv, pderiv, fderiv_fun_add hφ hψ]; rfl

/-- Subtraction law for `pderiv`. -/
theorem pderiv_sub {ι F : Type*} [Finite ι] [DecidableEq ι]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (I : ι) {φ ψ : (ι → ℝ) → F} {x : ι → ℝ}
    (hφ : DifferentiableAt ℝ φ x) (hψ : DifferentiableAt ℝ ψ x) :
    pderiv I (fun y ↦ φ y - ψ y) x = pderiv I φ x - pderiv I ψ x := by
  let _ : Fintype ι := Fintype.ofFinite ι
  rw [pderiv, pderiv, pderiv, fderiv_fun_sub hφ hψ]; rfl

/-- Negation law for `pderiv`. -/
theorem pderiv_neg {ι F : Type*} [Finite ι] [DecidableEq ι]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (I : ι) (φ : (ι → ℝ) → F) (x : ι → ℝ) :
    pderiv I (fun y ↦ -φ y) x = -pderiv I φ x := by
  let _ : Fintype ι := Fintype.ofFinite ι
  rw [pderiv, pderiv, fderiv_fun_neg]; rfl

/-- Constant-multiple law for `pderiv`. -/
theorem pderiv_const_mul {ι : Type*} [Finite ι] [DecidableEq ι]
    (I : ι) (c : ℝ) (φ : (ι → ℝ) → ℝ) (x : ι → ℝ) :
    pderiv I (fun y ↦ c * φ y) x = c * pderiv I φ x := by
  let _ : Fintype ι := Fintype.ofFinite ι
  by_cases hc : c = 0
  · subst hc; simp
  · by_cases hφ : DifferentiableAt ℝ φ x
    · rw [pderiv, pderiv, fderiv_const_mul hφ]; rfl
    · have hcφ : ¬ DifferentiableAt ℝ (fun y ↦ c * φ y) x := fun h ↦ hφ <| by
        simpa [← mul_assoc, inv_mul_cancel₀ hc] using h.const_mul c⁻¹
      rw [pderiv, pderiv, fderiv_zero_of_not_differentiableAt hφ,
        fderiv_zero_of_not_differentiableAt hcφ]; simp

/-- Leibniz product rule for `pderiv`. -/
theorem pderiv_mul {ι : Type*} [Finite ι] [DecidableEq ι]
    (I : ι) {φ ψ : (ι → ℝ) → ℝ} {x : ι → ℝ}
    (hφ : DifferentiableAt ℝ φ x) (hψ : DifferentiableAt ℝ ψ x) :
    pderiv I (fun y ↦ φ y * ψ y) x = pderiv I φ x * ψ x + φ x * pderiv I ψ x := by
  let _ : Fintype ι := Fintype.ofFinite ι
  rw [pderiv, pderiv, pderiv, fderiv_fun_mul hφ hψ]
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- Finite-sum rule for `pderiv`. -/
theorem pderiv_sum {ι κ F : Type*} [Finite ι] [DecidableEq ι]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (s : Finset κ) (I : ι)
    {φ : κ → (ι → ℝ) → F} {x : ι → ℝ} (hφ : ∀ k ∈ s, DifferentiableAt ℝ (φ k) x) :
    pderiv I (fun y ↦ ∑ k ∈ s, φ k y) x = ∑ k ∈ s, pderiv I (φ k) x := by
  let _ : Fintype ι := Fintype.ofFinite ι
  classical simp [pderiv, fderiv_fun_sum hφ]

/-- Partial derivative of a coordinate projection is the Kronecker delta. -/
@[simp] theorem pderiv_coord {ι : Type*} [DecidableEq ι] (I J : ι) (x : ι → ℝ) :
    pderiv I (fun y : ι → ℝ ↦ y J) x = if I = J then 1 else 0 := by
  let pr : (ι → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) J
  have h : HasFDerivAt (fun y : ι → ℝ ↦ y J) pr x := pr.hasFDerivAt
  rw [pderiv, h.fderiv]; simp [pr, Pi.single_apply, eq_comm]

/-- Local congruence for `pderiv` under eventual equality near `x`. -/
theorem pderiv_congr_of_eventuallyEq {ι F : Type*} [DecidableEq ι]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (I : ι) {φ ψ : (ι → ℝ) → F} {x : ι → ℝ} (h : φ =ᶠ[𝓝 x] ψ) :
    pderiv I φ x = pderiv I ψ x := by rw [pderiv, pderiv, h.fderiv_eq]

/-- Schwarz symmetry of mixed second partial derivatives for $C^2$ functions. -/
theorem pderiv_comm {ι F : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (I J : ι) {φ : (ι → ℝ) → F} {x : ι → ℝ} (hφ : ContDiffAt ℝ 2 φ x) :
    pderiv I (pderiv J φ) x = pderiv J (pderiv I φ) x := by
  have hsym := hφ.isSymmSndFDerivAt (by norm_num : (minSmoothness ℝ 2 : WithTop ℕ∞) ≤ 2)
  have hfdiff : DifferentiableAt ℝ (fderiv ℝ φ) x :=
    (hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hstep : ∀ K L : ι, pderiv K (pderiv L φ) x =
      fderiv ℝ (fderiv ℝ φ) x (Pi.single K 1) (Pi.single L 1) := fun K L ↦ by
    let ev : ((ι → ℝ) →L[ℝ] F) →L[ℝ] F := ContinuousLinearMap.apply ℝ F (Pi.single L 1)
    have hcomp : pderiv L φ = ev ∘ fderiv ℝ φ := by ext y; rfl
    rw [pderiv, hcomp, fderiv_comp x ev.differentiableAt hfdiff, ev.fderiv]; rfl
  rw [hstep I J, hstep J I]; exact hsym.eq (Pi.single I 1) (Pi.single J 1)

/-- Regularity preservation: a partial derivative of a $C^{n+1}$ map on an open set is $C^n$. -/
theorem contDiffOn_pderiv {ι F : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set (ι → ℝ)} {n : WithTop ℕ∞} {φ : (ι → ℝ) → F}
    (hU : IsOpen U) (hφ : ContDiffOn ℝ (n + 1) φ U) (I : ι) :
    ContDiffOn ℝ n (pderiv I φ) U := by
  let ev : ((ι → ℝ) →L[ℝ] F) →L[ℝ] F := ContinuousLinearMap.apply ℝ F (Pi.single I 1)
  have heq : pderiv I φ = ev ∘ fderiv ℝ φ := by ext y; rfl
  rw [heq]; exact ev.contDiff.comp_contDiffOn (hφ.fderiv_of_isOpen hU le_rfl)

/-- Differentiability at a point of an open set for a $C^n$ map with $n \ne 0$. -/
theorem differentiableAt_of_contDiffOn {ι F : Type*} [Fintype ι]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set (ι → ℝ)} {n : WithTop ℕ∞} {φ : (ι → ℝ) → F} {x : ι → ℝ}
    (hU : IsOpen U) (hn : n ≠ 0) (hφ : ContDiffOn ℝ n φ U) (hx : x ∈ U) :
    DifferentiableAt ℝ φ x :=
  (hφ.differentiableOn hn x hx).differentiableAt (hU.mem_nhds hx)

/-- Partial derivative along a $\mathcal V$-direction of `ψ ∘ coordP` vanishes identically. -/
theorem pderiv_comp_coordP_inr {nP nV : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (a : Fin nV) (ψ : (Fin nP → ℝ) → F) (x : CoordSpace nP nV) :
    pderiv (Sum.inr a) (fun y : CoordSpace nP nV ↦ ψ (coordP y)) x = 0 := by
  let f : CoordSpace nP nV → F := fun y ↦ ψ (coordP y)
  let v : CoordSpace nP nV := Pi.single (Sum.inr a) (1 : ℝ)
  by_cases hf : DifferentiableAt ℝ f x
  · have hγ : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
    have hcomp := hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 hγ (by simp : x = x + (0 : ℝ) • v)
    have hconst : (f ∘ fun t : ℝ ↦ x + t • v) = fun _ ↦ f x := by
      ext t; simp [f, show coordP (x + t • v) = coordP x by ext A; simp [v]]
    rw [hconst] at hcomp; exact hcomp.unique (hasDerivAt_const (0 : ℝ) (f x))
  · rw [pderiv, fderiv_zero_of_not_differentiableAt hf]; rfl

/-- Partial derivative along a $\mathcal P$-direction of `ψ ∘ coordV` vanishes identically. -/
theorem pderiv_comp_coordV_inl {nP nV : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : Fin nP) (ψ : (Fin nV → ℝ) → F) (x : CoordSpace nP nV) :
    pderiv (Sum.inl A) (fun y : CoordSpace nP nV ↦ ψ (coordV y)) x = 0 := by
  let f : CoordSpace nP nV → F := fun y ↦ ψ (coordV y)
  let v : CoordSpace nP nV := Pi.single (Sum.inl A) (1 : ℝ)
  by_cases hf : DifferentiableAt ℝ f x
  · have hγ : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
    have hcomp := hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 hγ (by simp : x = x + (0 : ℝ) • v)
    have hconst : (f ∘ fun t : ℝ ↦ x + t • v) = fun _ ↦ f x := by
      ext t; simp [f, show coordV (x + t • v) = coordV x by ext a; simp [v]]
    rw [hconst] at hcomp; exact hcomp.unique (hasDerivAt_const (0 : ℝ) (f x))
  · rw [pderiv, fderiv_zero_of_not_differentiableAt hf]; rfl

/-- Partial derivative along a $\mathcal P$-direction of `ψ ∘ coordP` equals `pderiv A ψ`. -/
theorem pderiv_comp_coordP_inl {nP nV : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : Fin nP) (ψ : (Fin nP → ℝ) → F) (x : CoordSpace nP nV) :
    pderiv (Sum.inl A) (fun y : CoordSpace nP nV ↦ ψ (coordP y)) x =
      pderiv A ψ (coordP x) := by
  let L := coordPCLM nP nV
  have hLv : L (Pi.single (Sum.inl A) (1 : ℝ)) = Pi.single A (1 : ℝ) := by
    ext B; change coordP (Pi.single (Sum.inl A) (1 : ℝ)) B = _; simp [Pi.single_apply]
  by_cases hψ : DifferentiableAt ℝ ψ (coordP x)
  · have hf : (fun y : CoordSpace nP nV ↦ ψ (coordP y)) = ψ ∘ coordP := rfl
    rw [pderiv, pderiv, hf, (hψ.hasFDerivAt.comp x L.hasFDerivAt).fderiv,
      ContinuousLinearMap.comp_apply, hLv]
  · have hnot : ¬ DifferentiableAt ℝ (fun y : CoordSpace nP nV ↦ ψ (coordP y)) x := fun h ↦ hψ <| by
      let emb : (Fin nP → ℝ) →L[ℝ] CoordSpace nP nV := LinearMap.toContinuousLinearMap
        { toFun := fun Q ↦ mkCoord Q 0
          map_add' := fun _ _ ↦ by ext I; cases I <;> simp
          map_smul' := fun _ _ ↦ by ext I; cases I <;> simp }
      let sec : (Fin nP → ℝ) → CoordSpace nP nV := fun Q ↦ emb Q + mkCoord 0 (coordV x)
      have h' : DifferentiableAt ℝ (fun y ↦ ψ (coordP y)) (sec (coordP x)) := by
        rwa [show sec (coordP x) = x by ext I; cases I <;> simp [sec, emb]]
      have hcomp := h'.comp (coordP x) (emb.differentiableAt.add (differentiableAt_const _))
      rwa [Function.comp_def, show (fun Q ↦ ψ (coordP (sec Q))) = ψ by
        ext Q; congr 1; ext B; simp [sec, emb]] at hcomp
    rw [pderiv, pderiv, fderiv_zero_of_not_differentiableAt hψ,
      fderiv_zero_of_not_differentiableAt hnot]; rfl

/-- Partial derivative along a $\mathcal V$-direction of `ψ ∘ coordV` equals `pderiv a ψ`. -/
theorem pderiv_comp_coordV_inr {nP nV : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (a : Fin nV) (ψ : (Fin nV → ℝ) → F) (x : CoordSpace nP nV) :
    pderiv (Sum.inr a) (fun y : CoordSpace nP nV ↦ ψ (coordV y)) x =
      pderiv a ψ (coordV x) := by
  let L := coordVCLM nP nV
  have hLv : L (Pi.single (Sum.inr a) (1 : ℝ)) = Pi.single a (1 : ℝ) := by
    ext b; change coordV (Pi.single (Sum.inr a) (1 : ℝ)) b = _; simp [Pi.single_apply]
  by_cases hψ : DifferentiableAt ℝ ψ (coordV x)
  · have hf : (fun y : CoordSpace nP nV ↦ ψ (coordV y)) = ψ ∘ coordV := rfl
    rw [pderiv, pderiv, hf, (hψ.hasFDerivAt.comp x L.hasFDerivAt).fderiv,
      ContinuousLinearMap.comp_apply, hLv]
  · have hnot : ¬ DifferentiableAt ℝ (fun y : CoordSpace nP nV ↦ ψ (coordV y)) x := fun h ↦ hψ <| by
      let emb : (Fin nV → ℝ) →L[ℝ] CoordSpace nP nV := LinearMap.toContinuousLinearMap
        { toFun := fun f ↦ mkCoord 0 f
          map_add' := fun _ _ ↦ by ext I; cases I <;> simp
          map_smul' := fun _ _ ↦ by ext I; cases I <;> simp }
      let sec : (Fin nV → ℝ) → CoordSpace nP nV := fun f ↦ emb f + mkCoord (coordP x) 0
      have h' : DifferentiableAt ℝ (fun y ↦ ψ (coordV y)) (sec (coordV x)) := by
        rwa [show sec (coordV x) = x by ext I; cases I <;> simp [sec, emb]]
      have hcomp := h'.comp (coordV x) (emb.differentiableAt.add (differentiableAt_const _))
      rwa [Function.comp_def, show (fun f ↦ ψ (coordV (sec f))) = ψ by
        ext f; congr 1; ext b; simp [sec, emb]] at hcomp
    rw [pderiv, pderiv, fderiv_zero_of_not_differentiableAt hψ,
      fderiv_zero_of_not_differentiableAt hnot]; rfl

/-! ### Matrix inverse and log-determinant partial derivatives -/

section MatrixCalculus

open scoped Matrix.Norms.Operator

private def matrixEntryCLM {m : Type*} [Fintype m] (i j : m) :
    Matrix m m ℝ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A ↦ A i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

private lemma matrix_eq_sum_single {m : Type*} [Fintype m] [DecidableEq m] (A : Matrix m m ℝ) :
    A = ∑ i, ∑ j, A i j • Matrix.single i j (1 : ℝ) := by
  ext i j; simp [Matrix.sum_apply, Matrix.single_apply, ite_and]

private lemma contDiffOn_matrix_of_entries {E m : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype m] {U : Set E} {r : WithTop ℕ∞} {M : E → Matrix m m ℝ}
    (hM : ∀ i j, ContDiffOn ℝ r (fun y ↦ M y i j) U) : ContDiffOn ℝ r M U := by
  classical
  have heq : M = fun y ↦ ∑ i, ∑ j, M y i j • Matrix.single i j (1 : ℝ) := by
    ext y i j; exact congrFun (congrFun (matrix_eq_sum_single (M y)) i) j
  rw [heq]; exact ContDiffOn.sum fun i _ ↦ ContDiffOn.sum fun j _ ↦ (hM i j).smul contDiffOn_const

private lemma hasFDerivAt_matrix_of_entries {E m : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype m] [DecidableEq m] {M : E → Matrix m m ℝ} {x : E}
    (hM : ∀ i j, DifferentiableAt ℝ (fun y ↦ M y i j) x) :
    HasFDerivAt M
      (∑ i, ∑ j, (fderiv ℝ (fun y ↦ M y i j) x).smulRight (Matrix.single i j (1 : ℝ))) x := by
  have h1 : HasFDerivAt (fun y ↦ ∑ i : m, ∑ j : m, M y i j • Matrix.single i j (1 : ℝ))
      (∑ i : m, ∑ j : m,
        (fderiv ℝ (fun y ↦ M y i j) x).smulRight (Matrix.single i j (1 : ℝ))) x :=
    HasFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
      HasFDerivAt.fun_sum (u := Finset.univ) fun j _ ↦
        (hM i j).hasFDerivAt.smul_const (Matrix.single i j (1 : ℝ))
  exact h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ matrix_eq_sum_single (M y))

private lemma sum_smulRight_single_apply {E m : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype m] [DecidableEq m] (M : E → Matrix m m ℝ) (x v : E) (i j : m) :
    ((∑ k, ∑ l, (fderiv ℝ (fun y ↦ M y k l) x).smulRight (Matrix.single k l (1 : ℝ))) v) i j =
      fderiv ℝ (fun y ↦ M y i j) x v := by
  simp [Matrix.sum_apply, Matrix.single_apply, ite_and]

end MatrixCalculus

/-- Smoothness of every entry of a pointwise invertible matrix-valued function. -/
theorem contDiffOn_matrix_inv_entry {ι m : Type*} [Fintype ι] [Fintype m] [DecidableEq m]
    {U : Set (ι → ℝ)} {r : WithTop ℕ∞} {M : (ι → ℝ) → Matrix m m ℝ}
    (hM : ∀ i j, ContDiffOn ℝ r (fun y ↦ M y i j) U)
    (hU : ∀ x ∈ U, IsUnit (M x)) (i j : m) :
    ContDiffOn ℝ r (fun y ↦ (M y)⁻¹ i j) U := by
  open scoped Matrix.Norms.Operator in
  exact (matrixEntryCLM i j).contDiff.comp_contDiffOn
    (Matrix.contDiffOn_inv_isUnit.comp (contDiffOn_matrix_of_entries hM) fun y hy ↦ hU y hy)

/-- Partial derivative of the inverse of an invertible matrix-valued function:
$\partial_I (M^{-1})_{ij} = -\sum_{k,l} (M^{-1})_{ik} (\partial_I M_{kl}) (M^{-1})_{lj}$. -/
theorem pderiv_matrix_inv {ι m : Type*} [Finite ι] [DecidableEq ι]
    [Fintype m] [DecidableEq m] {M : (ι → ℝ) → Matrix m m ℝ} {x : ι → ℝ}
    (hM : ∀ i j, DifferentiableAt ℝ (fun y ↦ M y i j) x)
    (hU : IsUnit (M x)) (I : ι) (i j : m) :
    pderiv I (fun y ↦ (M y)⁻¹ i j) x =
      -∑ k, ∑ l, (M x)⁻¹ i k * pderiv I (fun y ↦ M y k l) x * (M x)⁻¹ l j := by
  open scoped Matrix.Norms.Operator in
  let _ : Fintype ι := Fintype.ofFinite ι
  let DM := ∑ k, ∑ l, (fderiv ℝ (fun y ↦ M y k l) x).smulRight (Matrix.single k l (1 : ℝ))
  have hentry := (matrixEntryCLM i j).hasFDerivAt.comp x
    ((Matrix.hasFDerivAt_inv_of_isUnit hU).comp x (hasFDerivAt_matrix_of_entries hM))
  have hfun : (fun y ↦ (M y)⁻¹ i j) = (matrixEntryCLM i j) ∘ Inv.inv ∘ M := rfl
  rw [pderiv, hfun, hentry.fderiv]
  change (-((M x)⁻¹ * DM (Pi.single I 1) * (M x)⁻¹)) i j = _
  simp only [Matrix.neg_apply, Matrix.mul_apply, neg_inj]
  calc ∑ l, (∑ k, (M x)⁻¹ i k * (DM (Pi.single I 1)) k l) * (M x)⁻¹ l j
      = ∑ l, ∑ k, (M x)⁻¹ i k * pderiv I (fun y ↦ M y k l) x * (M x)⁻¹ l j :=
        Finset.sum_congr rfl fun l _ ↦ by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [sum_smulRight_single_apply, pderiv]
    _ = ∑ k, ∑ l, (M x)⁻¹ i k * pderiv I (fun y ↦ M y k l) x * (M x)⁻¹ l j := Finset.sum_comm

/-- Smoothness of `y ↦ Real.log (M y).det` for a $C^r$ positive-definite matrix-valued map. -/
theorem contDiffOn_log_det_posDef {ι m : Type*} [Fintype ι] [Fintype m] [DecidableEq m]
    {U : Set (ι → ℝ)} {r : WithTop ℕ∞} {M : (ι → ℝ) → Matrix m m ℝ}
    (hM : ∀ i j, ContDiffOn ℝ r (fun y ↦ M y i j) U) (hP : ∀ x ∈ U, (M x).PosDef) :
    ContDiffOn ℝ r (fun y ↦ Real.log (M y).det) U := by
  open scoped Matrix.Norms.Operator in
  exact (Matrix.contDiff_det.comp_contDiffOn (contDiffOn_matrix_of_entries hM)).log
    fun y hy ↦ (hP y hy).det_pos.ne'

/-- Partial derivative of `Real.log (M y).det` at a positive-definite matrix:
$\partial_I \ln \det M = \sum_{i,j} (M^{-1})_{ij} \partial_I M_{ji}$. -/
theorem pderiv_log_det_posDef {ι m : Type*} [Finite ι] [DecidableEq ι]
    [Fintype m] [DecidableEq m] {M : (ι → ℝ) → Matrix m m ℝ} {x : ι → ℝ}
    (hM : ∀ i j, DifferentiableAt ℝ (fun y ↦ M y i j) x) (hP : (M x).PosDef) (I : ι) :
    pderiv I (fun y ↦ Real.log (M y).det) x =
      ∑ i, ∑ j, (M x)⁻¹ i j * pderiv I (fun y ↦ M y j i) x := by
  open scoped Matrix.Norms.Operator in
  let _ : Fintype ι := Fintype.ofFinite ι
  let DM := ∑ k, ∑ l, (fderiv ℝ (fun y ↦ M y k l) x).smulRight (Matrix.single k l (1 : ℝ))
  have hlog := (Matrix.hasFDerivAt_log_det_of_posDef hP).comp x (hasFDerivAt_matrix_of_entries hM)
  have hfun : (fun y ↦ Real.log (M y).det) = (fun A : Matrix m m ℝ ↦ Real.log A.det) ∘ M := rfl
  rw [pderiv, hfun, hlog.fderiv]
  change ((M x)⁻¹ * DM (Pi.single I 1)).trace = _
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [sum_smulRight_single_apply, pderiv]

/-! ### Principal-bundle gauge-fixing chart `GaugeSlice` -/

/-- Local principal-bundle gauge-fixing chart on $\mathcal P \times \mathcal V$ with isometric
right action of `G`, $C^3$ metric $G_{AB}$ on $\mathcal P$, constant positive-definite metric
$G_{ab}$ on $\mathcal V$, $C^3$ Killing fields $K^A_\mu$ and linear generators $(\bar J_\mu)^a_b$,
free action on $\mathcal P$, and $C^3$ gauge constraints $\chi^\alpha$ with invertible
Faddeev–Popov matrix $\Phi^\alpha_\mu$. -/
structure GaugeSlice
    {E_G : Type*} [NormedAddCommGroup E_G] [NormedSpace ℝ E_G] [FiniteDimensional ℝ E_G]
    {H_G : Type*} [TopologicalSpace H_G] (I_G : ModelWithCorners ℝ E_G H_G)
    (G : Type*) [TopologicalSpace G] [ChartedSpace H_G G] [Group G] [LieGroup I_G ∞ G]
    (nP nV nG : ℕ) where
  /-- Basis $\{e_\alpha\}$ of `GroupLieAlgebra I_G G`. -/
  basis : Module.Basis (Fin nG) ℝ (GroupLieAlgebra I_G G)
  /-- Open coordinate domain $U_{\mathcal P} \subseteq \mathbb R^{n_{\mathcal P}}$. -/
  domain : Set (Fin nP → ℝ)
  /-- Openness of `domain`. -/
  isOpen_domain : IsOpen domain
  /-- Riemannian metric tensor $G_{AB}(Q)$ on $\mathcal P$. -/
  metricP : (Fin nP → ℝ) → Matrix (Fin nP) (Fin nP) ℝ
  /-- $C^3$ regularity of `metricP` on `domain`. -/
  contDiffOn_metricP : ∀ A B, ContDiffOn ℝ 3 (fun Q ↦ metricP Q A B) domain
  /-- Positive-definiteness of `metricP` on `domain`. -/
  posDef_metricP : ∀ Q ∈ domain, (metricP Q).PosDef
  /-- Constant positive-definite metric tensor $G_{ab}$ on $\mathcal V$. -/
  metricV : Matrix (Fin nV) (Fin nV) ℝ
  /-- Positive-definiteness of `metricV`. -/
  posDef_metricV : metricV.PosDef
  /-- Fundamental Killing vector fields $K^A_\mu(Q)$ on $\mathcal P$. -/
  killingP : Fin nG → (Fin nP → ℝ) → Fin nP → ℝ
  /-- $C^3$ regularity of `killingP` on `domain`. -/
  contDiffOn_killingP : ∀ μ A, ContDiffOn ℝ 3 (fun Q ↦ killingP μ Q A) domain
  /-- Infinitesimal generators $(\bar J_\mu)^a_b$ of the right action on $\mathcal V$. -/
  repGenV : Fin nG → Matrix (Fin nV) (Fin nV) ℝ
  /-- Killing equation for $G_{AB}$ along $K_\mu$ on `domain`. -/
  killing_metricP : ∀ Q ∈ domain, ∀ μ A B,
    (∑ D, killingP μ Q D * pderiv D (fun Q' ↦ metricP Q' A B) Q) +
    (∑ R, metricP Q R B * pderiv A (fun Q' ↦ killingP μ Q' R) Q) +
    (∑ R, metricP Q A R * pderiv B (fun Q' ↦ killingP μ Q' R) Q) = 0
  /-- Killing equation for the constant metric $G_{ab}$ under `repGenV`. -/
  killing_metricV : ∀ μ, (repGenV μ)ᵀ * metricV + metricV * repGenV μ = 0
  /-- Lie bracket of Killing fields on $\mathcal P$. -/
  killingP_bracket : ∀ Q ∈ domain, ∀ μ ν A,
    ∑ D, (killingP μ Q D * pderiv D (fun Q' ↦ killingP ν Q' A) Q -
      killingP ν Q D * pderiv D (fun Q' ↦ killingP μ Q' A) Q) =
    ∑ σ, structConst basis σ μ ν * killingP σ Q A
  /-- Right-action Lie-algebra anti-homomorphism for `repGenV`. -/
  repGenV_bracket : ∀ μ ν,
    repGenV ν * repGenV μ - repGenV μ * repGenV ν = ∑ σ, structConst basis σ μ ν • repGenV σ
  /-- Positive-definiteness of the $\mathcal P$-orbit metric $\gamma_{\mu\nu}$ on `domain`. -/
  posDef_orbitMetricP : ∀ Q ∈ domain,
    (Matrix.of fun μ ν ↦ ∑ A, ∑ B, killingP μ Q A * metricP Q A B * killingP ν Q B).PosDef
  /-- Gauge-fixing constraint functions $\chi^\alpha(Q)$. -/
  chi : (Fin nP → ℝ) → Fin nG → ℝ
  /-- $C^3$ regularity of `chi` on `domain`. -/
  contDiffOn_chi : ∀ α, ContDiffOn ℝ 3 (fun Q ↦ chi Q α) domain
  /-- Invertibility of the Faddeev–Popov matrix $\Phi^\alpha_\mu(Q)$ on `domain`. -/
  isUnit_fpMatrix : ∀ Q ∈ domain,
    IsUnit (Matrix.of fun α μ ↦ ∑ A, killingP μ Q A * pderiv A (fun Q' ↦ chi Q' α) Q)

section CoreDefinitions

variable {E_G : Type*} [NormedAddCommGroup E_G] [NormedSpace ℝ E_G] [FiniteDimensional ℝ E_G]
  {H_G : Type*} [TopologicalSpace H_G] {I_G : ModelWithCorners ℝ E_G H_G}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H_G G] [Group G] [LieGroup I_G ∞ G]
  {nP nV nG : ℕ}

/-- Product coordinate domain $U_{\mathcal P} \times \mathcal V$. -/
def fullDomain (S : GaugeSlice I_G G nP nV nG) : Set (CoordSpace nP nV) :=
  {x | coordP x ∈ S.domain}

/-- Defining formula for `fullDomain`. -/
theorem fullDomain_def (S : GaugeSlice I_G G nP nV nG) :
    fullDomain S = {x | coordP x ∈ S.domain} := by rw [fullDomain]

/-- Membership characterization of `fullDomain`. -/
@[simp] theorem mem_fullDomain (S : GaugeSlice I_G G nP nV nG) (x : CoordSpace nP nV) :
    x ∈ fullDomain S ↔ coordP x ∈ S.domain := by rw [fullDomain]; rfl

/-- `fullDomain S` is open in `CoordSpace nP nV`. -/
theorem isOpen_fullDomain (S : GaugeSlice I_G G nP nV nG) : IsOpen (fullDomain S) :=
  S.isOpen_domain.preimage (contDiff_coordP (m := 0)).continuous

/-! ### Block metric, Killing fields, and orbit metric -/

/-- Block-diagonal Riemannian metric $G_{\tilde A \tilde B}$ on $\mathcal P \times \mathcal V$. -/
def metricFull (S : GaugeSlice I_G G nP nV nG) (x : CoordSpace nP nV) :
    Matrix (Idx nP nV) (Idx nP nV) ℝ :=
  Matrix.fromBlocks (S.metricP (coordP x)) 0 0 S.metricV

/-- Defining formula for `metricFull`. -/
theorem metricFull_def (S : GaugeSlice I_G G nP nV nG) (x : CoordSpace nP nV) :
    metricFull S x = Matrix.fromBlocks (S.metricP (coordP x)) 0 0 S.metricV := by rw [metricFull]

/-- $\mathcal P\text{–}\mathcal P$ block of `metricFull`. -/
@[simp] theorem metricFull_inl_inl (S : GaugeSlice I_G G nP nV nG) (x : CoordSpace nP nV)
    (A B : Fin nP) : metricFull S x (Sum.inl A) (Sum.inl B) = S.metricP (coordP x) A B := by
  rw [metricFull, Matrix.fromBlocks_apply₁₁]

/-- $\mathcal P\text{–}\mathcal V$ block of `metricFull` vanishes. -/
@[simp] theorem metricFull_inl_inr (S : GaugeSlice I_G G nP nV nG) (x : CoordSpace nP nV)
    (A : Fin nP) (b : Fin nV) : metricFull S x (Sum.inl A) (Sum.inr b) = 0 := by
  rw [metricFull, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]

/-- $\mathcal V\text{–}\mathcal P$ block of `metricFull` vanishes. -/
@[simp] theorem metricFull_inr_inl (S : GaugeSlice I_G G nP nV nG) (x : CoordSpace nP nV)
    (a : Fin nV) (B : Fin nP) : metricFull S x (Sum.inr a) (Sum.inl B) = 0 := by
  rw [metricFull, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]

/-- $\mathcal V\text{–}\mathcal V$ block of `metricFull`. -/
@[simp] theorem metricFull_inr_inr (S : GaugeSlice I_G G nP nV nG) (x : CoordSpace nP nV)
    (a b : Fin nV) : metricFull S x (Sum.inr a) (Sum.inr b) = S.metricV a b := by
  rw [metricFull, Matrix.fromBlocks_apply₂₂]

/-- Symmetry of `metricFull` on `S.domain`. -/
theorem metricFull_symm (S : GaugeSlice I_G G nP nV nG) {x : CoordSpace nP nV}
    (hx : coordP x ∈ S.domain) (I J : Idx nP nV) : metricFull S x I J = metricFull S x J I := by
  cases I with
  | inl A =>
    cases J with
    | inl B =>
      simpa [Matrix.conjTranspose_apply] using
        congrFun (congrFun (S.posDef_metricP (coordP x) hx).isHermitian B) A
    | inr b => simp
  | inr a =>
    cases J with
    | inl B => simp
    | inr b =>
      simpa [Matrix.conjTranspose_apply] using congrFun (congrFun S.posDef_metricV.isHermitian b) a

/-- Block-diagonal inverse Riemannian metric $G^{\tilde A \tilde B}$. -/
def metricFullInv (S : GaugeSlice I_G G nP nV nG) (x : CoordSpace nP nV) :
    Matrix (Idx nP nV) (Idx nP nV) ℝ :=
  Matrix.fromBlocks (S.metricP (coordP x))⁻¹ 0 0 S.metricV⁻¹

/-- Defining formula for `metricFullInv`. -/
theorem metricFullInv_def (S : GaugeSlice I_G G nP nV nG) (x : CoordSpace nP nV) :
    metricFullInv S x = Matrix.fromBlocks (S.metricP (coordP x))⁻¹ 0 0 S.metricV⁻¹ := by
  rw [metricFullInv]

/-- $\mathcal P\text{–}\mathcal P$ block of `metricFullInv`. -/
@[simp] theorem metricFullInv_inl_inl (S : GaugeSlice I_G G nP nV nG) (x : CoordSpace nP nV)
    (A B : Fin nP) : metricFullInv S x (Sum.inl A) (Sum.inl B) = (S.metricP (coordP x))⁻¹ A B := by
  rw [metricFullInv, Matrix.fromBlocks_apply₁₁]

/-- $\mathcal P\text{–}\mathcal V$ block of `metricFullInv` vanishes. -/
@[simp] theorem metricFullInv_inl_inr (S : GaugeSlice I_G G nP nV nG) (x : CoordSpace nP nV)
    (A : Fin nP) (b : Fin nV) : metricFullInv S x (Sum.inl A) (Sum.inr b) = 0 := by
  rw [metricFullInv, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]

/-- $\mathcal V\text{–}\mathcal P$ block of `metricFullInv` vanishes. -/
@[simp] theorem metricFullInv_inr_inl (S : GaugeSlice I_G G nP nV nG) (x : CoordSpace nP nV)
    (a : Fin nV) (B : Fin nP) : metricFullInv S x (Sum.inr a) (Sum.inl B) = 0 := by
  rw [metricFullInv, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]

/-- $\mathcal V\text{–}\mathcal V$ block of `metricFullInv`. -/
@[simp] theorem metricFullInv_inr_inr (S : GaugeSlice I_G G nP nV nG) (x : CoordSpace nP nV)
    (a b : Fin nV) : metricFullInv S x (Sum.inr a) (Sum.inr b) = S.metricV⁻¹ a b := by
  rw [metricFullInv, Matrix.fromBlocks_apply₂₂]

/-- Right-inverse identity `metricFull S x * metricFullInv S x = 1` on `S.domain`. -/
theorem metricFull_mul_metricFullInv (S : GaugeSlice I_G G nP nV nG) {x : CoordSpace nP nV}
    (hx : coordP x ∈ S.domain) : metricFull S x * metricFullInv S x = 1 := by
  have hP := isUnit_iff_ne_zero.mpr (S.posDef_metricP (coordP x) hx).det_pos.ne'
  have hV := isUnit_iff_ne_zero.mpr S.posDef_metricV.det_pos.ne'
  rw [metricFull, metricFullInv, Matrix.fromBlocks_multiply]
  simp [Matrix.mul_nonsing_inv _ hP, Matrix.mul_nonsing_inv _ hV]

/-- Left-inverse identity `metricFullInv S x * metricFull S x = 1` on `S.domain`. -/
theorem metricFullInv_mul_metricFull (S : GaugeSlice I_G G nP nV nG) {x : CoordSpace nP nV}
    (hx : coordP x ∈ S.domain) : metricFullInv S x * metricFull S x = 1 := by
  have hP := isUnit_iff_ne_zero.mpr (S.posDef_metricP (coordP x) hx).det_pos.ne'
  have hV := isUnit_iff_ne_zero.mpr S.posDef_metricV.det_pos.ne'
  rw [metricFull, metricFullInv, Matrix.fromBlocks_multiply]
  simp [Matrix.nonsing_inv_mul _ hP, Matrix.nonsing_inv_mul _ hV]

/-- Symmetry of `metricFullInv` on `S.domain`. -/
theorem metricFullInv_symm (S : GaugeSlice I_G G nP nV nG) {x : CoordSpace nP nV}
    (hx : coordP x ∈ S.domain) (I J : Idx nP nV) :
    metricFullInv S x I J = metricFullInv S x J I := by
  cases I with
  | inl A =>
    cases J with
    | inl B =>
      simpa [Matrix.conjTranspose_apply] using
        congrFun (congrFun (S.posDef_metricP (coordP x) hx).isHermitian.inv B) A
    | inr b => simp
  | inr a =>
    cases J with
    | inl B => simp
    | inr b =>
      simpa [Matrix.conjTranspose_apply] using
        congrFun (congrFun S.posDef_metricV.isHermitian.inv b) a

/-- Linear Killing vector field $K^a_\mu(f) = (\bar J_\mu)^a_b f^b$ on $\mathcal V$. -/
def killingV (S : GaugeSlice I_G G nP nV nG) (μ : Fin nG) (f : Fin nV → ℝ) : Fin nV → ℝ :=
  S.repGenV μ *ᵥ f

/-- Defining formula for `killingV`. -/
theorem killingV_def (S : GaugeSlice I_G G nP nV nG) (μ : Fin nG) (f : Fin nV → ℝ) :
    killingV S μ f = S.repGenV μ *ᵥ f := by rw [killingV]

/-- Component evaluation of `killingV`. -/
@[simp] theorem killingV_apply (S : GaugeSlice I_G G nP nV nG) (μ : Fin nG) (f : Fin nV → ℝ)
    (a : Fin nV) : killingV S μ f a = ∑ b, S.repGenV μ a b * f b := by
  rw [killingV, Matrix.mulVec, dotProduct]

/-- Smoothness of `killingV` components to every regularity order. -/
theorem contDiff_killingV (S : GaugeSlice I_G G nP nV nG) {m : WithTop ℕ∞}
    (μ : Fin nG) (a : Fin nV) : ContDiff ℝ m (fun f ↦ killingV S μ f a) := by
  have heq : (fun f ↦ killingV S μ f a) = fun f ↦ ∑ b, S.repGenV μ a b * f b := by ext f; simp
  rw [heq]
  exact ContDiff.sum fun b _ ↦ contDiff_const.mul (contDiff_apply ℝ (fun _ : Fin nV ↦ ℝ) b)

/-- Partial derivative of `killingV` recovers $(\bar J_\mu)^a_b$. -/
theorem pderiv_killingV (S : GaugeSlice I_G G nP nV nG) (μ : Fin nG)
    (a b : Fin nV) (f : Fin nV → ℝ) :
    pderiv b (fun f' ↦ killingV S μ f' a) f = S.repGenV μ a b := by
  have heq : (fun f' ↦ killingV S μ f' a) = fun f' ↦ ∑ c, S.repGenV μ a c * f' c := by ext f'; simp
  rw [heq, pderiv_sum Finset.univ b
    (fun c _ ↦ (differentiableAt_const _).mul (differentiableAt_apply c f))]
  simp [pderiv_const_mul]

/-- Entrywise Killing relation for $G_{ab}$ on $\mathcal V$. -/
theorem killing_metricV_apply (S : GaugeSlice I_G G nP nV nG) (μ : Fin nG) (a b : Fin nV) :
    (∑ r, S.metricV r b * S.repGenV μ r a) + (∑ r, S.metricV a r * S.repGenV μ r b) = 0 := by
  have h := congrFun (congrFun (S.killing_metricV μ) a) b
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply] at h
  have h1 : (∑ r, S.repGenV μ r a * S.metricV r b) = ∑ r, S.metricV r b * S.repGenV μ r a :=
    Finset.sum_congr rfl fun r _ ↦ mul_comm _ _
  linarith

/-- Combined Killing vector field $K^{\tilde A}_\mu(Q, f)$ on $\mathcal P \times \mathcal V$. -/
def killingFull (S : GaugeSlice I_G G nP nV nG) (μ : Fin nG) (x : CoordSpace nP nV) :
    Idx nP nV → ℝ := Sum.elim (S.killingP μ (coordP x)) (killingV S μ (coordV x))

/-- Defining formula for `killingFull`. -/
theorem killingFull_def (S : GaugeSlice I_G G nP nV nG) (μ : Fin nG) (x : CoordSpace nP nV) :
    killingFull S μ x = Sum.elim (S.killingP μ (coordP x)) (killingV S μ (coordV x)) := by
  rw [killingFull]

/-- $\mathcal P$-component of `killingFull`. -/
@[simp] theorem killingFull_inl (S : GaugeSlice I_G G nP nV nG) (μ : Fin nG) (x : CoordSpace nP nV)
    (A : Fin nP) : killingFull S μ x (Sum.inl A) = S.killingP μ (coordP x) A := by
  rw [killingFull, Sum.elim_inl]

/-- $\mathcal V$-component of `killingFull`. -/
@[simp] theorem killingFull_inr (S : GaugeSlice I_G G nP nV nG) (μ : Fin nG) (x : CoordSpace nP nV)
    (a : Fin nV) : killingFull S μ x (Sum.inr a) = killingV S μ (coordV x) a := by
  rw [killingFull, Sum.elim_inr]

/-- Orbit metric contribution $\gamma_{\mu\nu}(Q) = K^A_\mu G_{AB} K^B_\nu$ from $\mathcal P$. -/
def orbitMetricP (S : GaugeSlice I_G G nP nV nG) (x : CoordSpace nP nV) :
    Matrix (Fin nG) (Fin nG) ℝ :=
  Matrix.of fun μ ν ↦
    ∑ A, ∑ B, S.killingP μ (coordP x) A * S.metricP (coordP x) A B * S.killingP ν (coordP x) B

/-- Defining formula for `orbitMetricP`. -/
theorem orbitMetricP_def (S : GaugeSlice I_G G nP nV nG) (x : CoordSpace nP nV) :
    orbitMetricP S x = Matrix.of fun μ ν ↦
      ∑ A, ∑ B, S.killingP μ (coordP x) A * S.metricP (coordP x) A B *
        S.killingP ν (coordP x) B := by rw [orbitMetricP]

/-- Entry evaluation of `orbitMetricP`. -/
@[simp] theorem orbitMetricP_apply (S : GaugeSlice I_G G nP nV nG) (x : CoordSpace nP nV)
    (μ ν : Fin nG) : orbitMetricP S x μ ν =
      ∑ A, ∑ B, S.killingP μ (coordP x) A * S.metricP (coordP x) A B *
        S.killingP ν (coordP x) B := by rw [orbitMetricP, Matrix.of_apply]

/-- Positive-definiteness of `orbitMetricP` on `S.domain`. -/
theorem posDef_orbitMetricP_at (S : GaugeSlice I_G G nP nV nG) {x : CoordSpace nP nV}
    (hx : coordP x ∈ S.domain) : (orbitMetricP S x).PosDef := S.posDef_orbitMetricP (coordP x) hx

/-- Orbit metric contribution $\gamma'_{\mu\nu}(f) = K^a_\mu G_{ab} K^b_\nu$ from $\mathcal V$. -/
def orbitMetricV (S : GaugeSlice I_G G nP nV nG) (x : CoordSpace nP nV) :
    Matrix (Fin nG) (Fin nG) ℝ :=
  Matrix.of fun μ ν ↦
    ∑ a, ∑ b, killingV S μ (coordV x) a * S.metricV a b * killingV S ν (coordV x) b

/-- Defining formula for `orbitMetricV`. -/
theorem orbitMetricV_def (S : GaugeSlice I_G G nP nV nG) (x : CoordSpace nP nV) :
    orbitMetricV S x = Matrix.of fun μ ν ↦
      ∑ a, ∑ b, killingV S μ (coordV x) a * S.metricV a b * killingV S ν (coordV x) b := by
  rw [orbitMetricV]

/-- Entry evaluation of `orbitMetricV`. -/
@[simp] theorem orbitMetricV_apply (S : GaugeSlice I_G G nP nV nG) (x : CoordSpace nP nV)
    (μ ν : Fin nG) : orbitMetricV S x μ ν =
      ∑ a, ∑ b, killingV S μ (coordV x) a * S.metricV a b * killingV S ν (coordV x) b := by
  rw [orbitMetricV, Matrix.of_apply]

/-- Positive-semidefiniteness of `orbitMetricV` everywhere. -/
theorem posSemidef_orbitMetricV (S : GaugeSlice I_G G nP nV nG) (x : CoordSpace nP nV) :
    (orbitMetricV S x).PosSemidef := by
  let B : Matrix (Fin nV) (Fin nG) ℝ := Matrix.of fun a ν ↦ killingV S ν (coordV x) a
  have heq : orbitMetricV S x = Bᴴ * S.metricV * B := by
    ext μ ν; simp only [orbitMetricV_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, B,
      Matrix.of_apply, star_trivial, Finset.sum_mul]; rw [Finset.sum_comm]
  rw [heq]; exact S.posDef_metricV.posSemidef.conjTranspose_mul_mul_same B

/-- Full orbit metric $d_{\mu\nu}(Q, f) = \gamma_{\mu\nu}(Q) + \gamma'_{\mu\nu}(f)$. -/
def orbitMetric (S : GaugeSlice I_G G nP nV nG) (x : CoordSpace nP nV) :
    Matrix (Fin nG) (Fin nG) ℝ := orbitMetricP S x + orbitMetricV S x

/-- Defining formula for `orbitMetric`. -/
theorem orbitMetric_def (S : GaugeSlice I_G G nP nV nG) (x : CoordSpace nP nV) :
    orbitMetric S x = orbitMetricP S x + orbitMetricV S x := by rw [orbitMetric]

/-- Entry evaluation of `orbitMetric`. -/
@[simp] theorem orbitMetric_apply (S : GaugeSlice I_G G nP nV nG) (x : CoordSpace nP nV)
    (μ ν : Fin nG) : orbitMetric S x μ ν = orbitMetricP S x μ ν + orbitMetricV S x μ ν := by
  rw [orbitMetric, Matrix.add_apply]

/-- Contraction form $d_{\mu\nu} = K^{\tilde A}_\mu G_{\tilde A \tilde B} K^{\tilde B}_\nu$. -/
theorem orbitMetric_eq_sum_killingFull (S : GaugeSlice I_G G nP nV nG) (x : CoordSpace nP nV)
    (μ ν : Fin nG) : orbitMetric S x μ ν =
      ∑ A, ∑ B, killingFull S μ x A * metricFull S x A B * killingFull S ν x B := by
  simp [Fintype.sum_sum_type]

/-- Positive-definiteness of `orbitMetric` on `S.domain`. -/
theorem posDef_orbitMetric (S : GaugeSlice I_G G nP nV nG) {x : CoordSpace nP nV}
    (hx : coordP x ∈ S.domain) : (orbitMetric S x).PosDef :=
  (posDef_orbitMetricP_at S hx).add_posSemidef (posSemidef_orbitMetricV S x)

/-- Invertibility of `orbitMetric` on `S.domain`. -/
theorem isUnit_orbitMetric (S : GaugeSlice I_G G nP nV nG) {x : CoordSpace nP nV}
    (hx : coordP x ∈ S.domain) : IsUnit (orbitMetric S x) := (posDef_orbitMetric S hx).isUnit

/-- Symmetry of `orbitMetric` on `S.domain`. -/
theorem orbitMetric_symm (S : GaugeSlice I_G G nP nV nG) {x : CoordSpace nP nV}
    (hx : coordP x ∈ S.domain) (μ ν : Fin nG) : orbitMetric S x μ ν = orbitMetric S x ν μ := by
  have h := congrFun (congrFun (posDef_orbitMetric S hx).isHermitian ν) μ
  rwa [Matrix.conjTranspose_apply, star_trivial] at h

/-- Inverse orbit metric $d^{\mu\nu}(Q, f) = (d(Q, f)^{-1})^{\mu\nu}$. -/
def orbitMetricInv (S : GaugeSlice I_G G nP nV nG) (x : CoordSpace nP nV) :
    Matrix (Fin nG) (Fin nG) ℝ := (orbitMetric S x)⁻¹

/-- Defining formula for `orbitMetricInv`. -/
theorem orbitMetricInv_def (S : GaugeSlice I_G G nP nV nG) (x : CoordSpace nP nV) :
    orbitMetricInv S x = (orbitMetric S x)⁻¹ := by rw [orbitMetricInv]

/-- Right-inverse identity `orbitMetric S x * orbitMetricInv S x = 1` on `S.domain`. -/
theorem orbitMetric_mul_orbitMetricInv (S : GaugeSlice I_G G nP nV nG) {x : CoordSpace nP nV}
    (hx : coordP x ∈ S.domain) : orbitMetric S x * orbitMetricInv S x = 1 := by
  rw [orbitMetricInv]
  exact Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (posDef_orbitMetric S hx).det_pos.ne')

/-- Left-inverse identity `orbitMetricInv S x * orbitMetric S x = 1` on `S.domain`. -/
theorem orbitMetricInv_mul_orbitMetric (S : GaugeSlice I_G G nP nV nG) {x : CoordSpace nP nV}
    (hx : coordP x ∈ S.domain) : orbitMetricInv S x * orbitMetric S x = 1 := by
  rw [orbitMetricInv]
  exact Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (posDef_orbitMetric S hx).det_pos.ne')

/-- Symmetry of `orbitMetricInv` on `S.domain`. -/
theorem orbitMetricInv_symm (S : GaugeSlice I_G G nP nV nG) {x : CoordSpace nP nV}
    (hx : coordP x ∈ S.domain) (μ ν : Fin nG) :
    orbitMetricInv S x μ ν = orbitMetricInv S x ν μ := by
  have h := congrFun (congrFun (posDef_orbitMetric S hx).isHermitian.inv ν) μ
  rwa [Matrix.conjTranspose_apply, star_trivial, ← orbitMetricInv_def] at h

/-! ### Gauge-fixing gradient, Faddeev–Popov matrix, and projectors -/

/-- Gauge-fixing gradient $\chi^\alpha_A(Q) = \partial_A \chi^\alpha(Q)$. -/
def chiGrad (S : GaugeSlice I_G G nP nV nG) (x : CoordSpace nP nV)
    (α : Fin nG) (A : Fin nP) : ℝ := pderiv (Sum.inl A) (fun y ↦ S.chi (coordP y) α) x

/-- Defining formula for `chiGrad`. -/
theorem chiGrad_def (S : GaugeSlice I_G G nP nV nG) (x : CoordSpace nP nV)
    (α : Fin nG) (A : Fin nP) :
    chiGrad S x α A = pderiv (Sum.inl A) (fun y ↦ S.chi (coordP y) α) x := by rw [chiGrad]

/-- `chiGrad` coincides with the $\mathcal P$-coordinate partial derivative of `S.chi`. -/
theorem chiGrad_eq_pderiv_coordP (S : GaugeSlice I_G G nP nV nG) (x : CoordSpace nP nV)
    (α : Fin nG) (A : Fin nP) : chiGrad S x α A = pderiv A (fun Q ↦ S.chi Q α) (coordP x) := by
  rw [chiGrad]; exact pderiv_comp_coordP_inl A (fun Q ↦ S.chi Q α) x

/-- Zero-extended gauge-fixing gradient $\chi^\alpha_{\tilde A} = (\chi^\alpha_A, 0)$. -/
def chiGradFull (S : GaugeSlice I_G G nP nV nG) (x : CoordSpace nP nV) (α : Fin nG) :
    Idx nP nV → ℝ := Sum.elim (chiGrad S x α) 0

/-- Defining formula for `chiGradFull`. -/
theorem chiGradFull_def (S : GaugeSlice I_G G nP nV nG) (x : CoordSpace nP nV) (α : Fin nG) :
    chiGradFull S x α = Sum.elim (chiGrad S x α) 0 := by rw [chiGradFull]

/-- $\mathcal P$-component of `chiGradFull`. -/
@[simp] theorem chiGradFull_inl (S : GaugeSlice I_G G nP nV nG) (x : CoordSpace nP nV)
    (α : Fin nG) (A : Fin nP) : chiGradFull S x α (Sum.inl A) = chiGrad S x α A := by
  rw [chiGradFull, Sum.elim_inl]

/-- $\mathcal V$-component of `chiGradFull` vanishes. -/
@[simp] theorem chiGradFull_inr (S : GaugeSlice I_G G nP nV nG) (x : CoordSpace nP nV)
    (α : Fin nG) (a : Fin nV) : chiGradFull S x α (Sum.inr a) = 0 := by
  rw [chiGradFull, Sum.elim_inr, Pi.zero_apply]

/-- Faddeev–Popov matrix $\Phi^\alpha_\mu(Q) = \sum_A K^A_\mu(Q) \chi^\alpha_A(Q)$. -/
def fpMatrix (S : GaugeSlice I_G G nP nV nG) (x : CoordSpace nP nV) :
    Matrix (Fin nG) (Fin nG) ℝ :=
  Matrix.of fun α μ ↦ ∑ A, S.killingP μ (coordP x) A * chiGrad S x α A

/-- Defining formula for `fpMatrix`. -/
theorem fpMatrix_def (S : GaugeSlice I_G G nP nV nG) (x : CoordSpace nP nV) :
    fpMatrix S x = Matrix.of fun α μ ↦ ∑ A, S.killingP μ (coordP x) A * chiGrad S x α A := by
  rw [fpMatrix]

/-- Entry evaluation of `fpMatrix`. -/
@[simp] theorem fpMatrix_apply (S : GaugeSlice I_G G nP nV nG) (x : CoordSpace nP nV)
    (α μ : Fin nG) : fpMatrix S x α μ = ∑ A, S.killingP μ (coordP x) A * chiGrad S x α A := by
  rw [fpMatrix, Matrix.of_apply]

/-- Invertibility of `fpMatrix` on `S.domain`. -/
theorem isUnit_fpMatrix_at (S : GaugeSlice I_G G nP nV nG) {x : CoordSpace nP nV}
    (hx : coordP x ∈ S.domain) : IsUnit (fpMatrix S x) := by
  have heq : fpMatrix S x = Matrix.of fun α μ ↦
      ∑ A, S.killingP μ (coordP x) A * pderiv A (fun Q' ↦ S.chi Q' α) (coordP x) := by
    ext α μ; simp [chiGrad_eq_pderiv_coordP]
  rw [heq]; exact S.isUnit_fpMatrix (coordP x) hx

/-- Inverse Faddeev–Popov matrix $(\Phi^{-1})^\nu_\mu(Q)$. -/
def fpMatrixInv (S : GaugeSlice I_G G nP nV nG) (x : CoordSpace nP nV) :
    Matrix (Fin nG) (Fin nG) ℝ := (fpMatrix S x)⁻¹

/-- Defining formula for `fpMatrixInv`. -/
theorem fpMatrixInv_def (S : GaugeSlice I_G G nP nV nG) (x : CoordSpace nP nV) :
    fpMatrixInv S x = (fpMatrix S x)⁻¹ := by rw [fpMatrixInv]

/-- Right-inverse identity `fpMatrix S x * fpMatrixInv S x = 1` on `S.domain`. -/
theorem fpMatrix_mul_fpMatrixInv (S : GaugeSlice I_G G nP nV nG) {x : CoordSpace nP nV}
    (hx : coordP x ∈ S.domain) : fpMatrix S x * fpMatrixInv S x = 1 := by
  rw [fpMatrixInv]
  exact Matrix.mul_nonsing_inv _ ((fpMatrix S x).isUnit_iff_isUnit_det.mp (isUnit_fpMatrix_at S hx))

/-- Left-inverse identity `fpMatrixInv S x * fpMatrix S x = 1` on `S.domain`. -/
theorem fpMatrixInv_mul_fpMatrix (S : GaugeSlice I_G G nP nV nG) {x : CoordSpace nP nV}
    (hx : coordP x ∈ S.domain) : fpMatrixInv S x * fpMatrix S x = 1 := by
  rw [fpMatrixInv]
  exact Matrix.nonsing_inv_mul _ ((fpMatrix S x).isUnit_iff_isUnit_det.mp (isUnit_fpMatrix_at S hx))

/-- Slice-projection dual form $\Lambda^\nu_E = \sum_\mu (\Phi^{-1})^\nu_\mu \chi^\mu_E$. -/
def lambdaMat (S : GaugeSlice I_G G nP nV nG) (x : CoordSpace nP nV)
    (ν : Fin nG) (E : Fin nP) : ℝ := ∑ μ, fpMatrixInv S x ν μ * chiGrad S x μ E

/-- Defining formula for `lambdaMat`. -/
theorem lambdaMat_def (S : GaugeSlice I_G G nP nV nG) (x : CoordSpace nP nV)
    (ν : Fin nG) (E : Fin nP) :
    lambdaMat S x ν E = ∑ μ, fpMatrixInv S x ν μ * chiGrad S x μ E := by rw [lambdaMat]

/-- Zero-extended dual form $\Lambda^\nu_{\tilde E} = (\Lambda^\nu_E, 0)$. -/
def lambdaFull (S : GaugeSlice I_G G nP nV nG) (x : CoordSpace nP nV) (ν : Fin nG) :
    Idx nP nV → ℝ := Sum.elim (lambdaMat S x ν) 0

/-- Defining formula for `lambdaFull`. -/
theorem lambdaFull_def (S : GaugeSlice I_G G nP nV nG) (x : CoordSpace nP nV) (ν : Fin nG) :
    lambdaFull S x ν = Sum.elim (lambdaMat S x ν) 0 := by rw [lambdaFull]

/-- $\mathcal P$-component of `lambdaFull`. -/
@[simp] theorem lambdaFull_inl (S : GaugeSlice I_G G nP nV nG) (x : CoordSpace nP nV)
    (ν : Fin nG) (E : Fin nP) : lambdaFull S x ν (Sum.inl E) = lambdaMat S x ν E := by
  rw [lambdaFull, Sum.elim_inl]

/-- $\mathcal V$-component of `lambdaFull` vanishes. -/
@[simp] theorem lambdaFull_inr (S : GaugeSlice I_G G nP nV nG) (x : CoordSpace nP nV)
    (ν : Fin nG) (a : Fin nV) : lambdaFull S x ν (Sum.inr a) = 0 := by
  rw [lambdaFull, Sum.elim_inr, Pi.zero_apply]

/-- Gauge-slice projector $N^{\tilde A}_{\tilde B} = \delta^{\tilde A}_{\tilde B} -
K^{\tilde A}_\alpha \Lambda^\alpha_{\tilde B}$. -/
def projN (S : GaugeSlice I_G G nP nV nG) (x : CoordSpace nP nV) :
    Matrix (Idx nP nV) (Idx nP nV) ℝ :=
  Matrix.of fun A B ↦ (if A = B then 1 else 0) - ∑ α, killingFull S α x A * lambdaFull S x α B

/-- Defining formula for `projN`. -/
theorem projN_def (S : GaugeSlice I_G G nP nV nG) (x : CoordSpace nP nV) :
    projN S x = Matrix.of fun A B ↦
      (if A = B then 1 else 0) - ∑ α, killingFull S α x A * lambdaFull S x α B := by rw [projN]

/-- Entry evaluation of `projN`. -/
theorem projN_apply (S : GaugeSlice I_G G nP nV nG) (x : CoordSpace nP nV) (A B : Idx nP nV) :
    projN S x A B =
      (if A = B then 1 else 0) - ∑ α, killingFull S α x A * lambdaFull S x α B := by
  rw [projN, Matrix.of_apply]

/-- $\mathcal P\text{–}\mathcal P$ block of `projN`. -/
theorem projN_inl_inl (S : GaugeSlice I_G G nP nV nG) (x : CoordSpace nP nV) (A B : Fin nP) :
    projN S x (Sum.inl A) (Sum.inl B) =
      (if A = B then 1 else 0) - ∑ α, S.killingP α (coordP x) A * lambdaMat S x α B := by
  simp [projN_apply]

/-- $\mathcal P\text{–}\mathcal V$ block of `projN` vanishes: $N^A_b = 0$. -/
@[simp] theorem projN_inl_inr (S : GaugeSlice I_G G nP nV nG) (x : CoordSpace nP nV)
    (A : Fin nP) (b : Fin nV) : projN S x (Sum.inl A) (Sum.inr b) = 0 := by simp [projN_apply]

/-- $\mathcal V\text{–}\mathcal P$ block of `projN`: $N^a_B = -K^a_\alpha \Lambda^\alpha_B$. -/
theorem projN_inr_inl (S : GaugeSlice I_G G nP nV nG) (x : CoordSpace nP nV)
    (a : Fin nV) (B : Fin nP) : projN S x (Sum.inr a) (Sum.inl B) =
      -∑ α, killingV S α (coordV x) a * lambdaMat S x α B := by simp [projN_apply]

/-- $\mathcal V\text{–}\mathcal V$ block of `projN` is the identity: $N^a_b = \delta^a_b$. -/
@[simp] theorem projN_inr_inr (S : GaugeSlice I_G G nP nV nG) (x : CoordSpace nP nV)
    (a b : Fin nV) : projN S x (Sum.inr a) (Sum.inr b) = if a = b then 1 else 0 := by
  simp [projN_apply]

/-- Horizontal projector $\tilde\Pi^{\tilde A}_{\tilde B} = \delta^{\tilde A}_{\tilde B} -
K^{\tilde A}_\alpha d^{\alpha\beta} K^{\tilde D}_\beta G_{\tilde D \tilde B}$. -/
def projPi (S : GaugeSlice I_G G nP nV nG) (x : CoordSpace nP nV) :
    Matrix (Idx nP nV) (Idx nP nV) ℝ :=
  Matrix.of fun A B ↦ (if A = B then 1 else 0) -
    ∑ α, ∑ β, ∑ D,
      killingFull S α x A * orbitMetricInv S x α β * killingFull S β x D * metricFull S x D B

/-- Defining formula for `projPi`. -/
theorem projPi_def (S : GaugeSlice I_G G nP nV nG) (x : CoordSpace nP nV) :
    projPi S x = Matrix.of fun A B ↦ (if A = B then 1 else 0) -
      ∑ α, ∑ β, ∑ D,
        killingFull S α x A * orbitMetricInv S x α β *
          killingFull S β x D * metricFull S x D B := by rw [projPi]

/-- Entry evaluation of `projPi`. -/
theorem projPi_apply (S : GaugeSlice I_G G nP nV nG) (x : CoordSpace nP nV) (A B : Idx nP nV) :
    projPi S x A B = (if A = B then 1 else 0) -
      ∑ α, ∑ β, ∑ D,
        killingFull S α x A * orbitMetricInv S x α β *
          killingFull S β x D * metricFull S x D B := by rw [projPi, Matrix.of_apply]

/-- Raised gauge-constraint transpose $(\chi^\top)^A_\mu = G^{AB} \gamma_{\mu\nu} \chi^\nu_B$. -/
def chiTranspose (S : GaugeSlice I_G G nP nV nG) (x : CoordSpace nP nV)
    (A : Fin nP) (μ : Fin nG) : ℝ :=
  ∑ B, ∑ ν, (S.metricP (coordP x))⁻¹ A B * orbitMetricP S x μ ν * chiGrad S x ν B

/-- Defining formula for `chiTranspose`. -/
theorem chiTranspose_def (S : GaugeSlice I_G G nP nV nG) (x : CoordSpace nP nV)
    (A : Fin nP) (μ : Fin nG) : chiTranspose S x A μ =
      ∑ B, ∑ ν, (S.metricP (coordP x))⁻¹ A B * orbitMetricP S x μ ν * chiGrad S x ν B := by
  rw [chiTranspose]

/-- Constraint Gram matrix $(\chi\chi^\top)^\alpha_\beta = \chi^\alpha_A (\chi^\top)^A_\beta$. -/
def chiChiTranspose (S : GaugeSlice I_G G nP nV nG) (x : CoordSpace nP nV) :
    Matrix (Fin nG) (Fin nG) ℝ :=
  Matrix.of fun α β ↦ ∑ A, chiGrad S x α A * chiTranspose S x A β

/-- Defining formula for `chiChiTranspose`. -/
theorem chiChiTranspose_def (S : GaugeSlice I_G G nP nV nG) (x : CoordSpace nP nV) :
    chiChiTranspose S x = Matrix.of fun α β ↦ ∑ A, chiGrad S x α A * chiTranspose S x A β := by
  rw [chiChiTranspose]

/-- Entry evaluation of `chiChiTranspose`. -/
@[simp] theorem chiChiTranspose_apply (S : GaugeSlice I_G G nP nV nG) (x : CoordSpace nP nV)
    (α β : Fin nG) : chiChiTranspose S x α β = ∑ A, chiGrad S x α A * chiTranspose S x A β := by
  rw [chiChiTranspose, Matrix.of_apply]

/-- Orthogonal projector onto $\ker d\chi \subseteq T\mathcal P$. -/
def projPPerpP (S : GaugeSlice I_G G nP nV nG) (x : CoordSpace nP nV) :
    Matrix (Fin nP) (Fin nP) ℝ :=
  Matrix.of fun A B ↦ (if A = B then 1 else 0) -
    ∑ α, ∑ β, chiGrad S x α B * (chiChiTranspose S x)⁻¹ β α * chiTranspose S x A β

/-- Defining formula for `projPPerpP`. -/
theorem projPPerpP_def (S : GaugeSlice I_G G nP nV nG) (x : CoordSpace nP nV) :
    projPPerpP S x = Matrix.of fun A B ↦ (if A = B then 1 else 0) -
      ∑ α, ∑ β, chiGrad S x α B * (chiChiTranspose S x)⁻¹ β α * chiTranspose S x A β := by
  rw [projPPerpP]

/-- Entry evaluation of `projPPerpP`. -/
theorem projPPerpP_apply (S : GaugeSlice I_G G nP nV nG) (x : CoordSpace nP nV) (A B : Fin nP) :
    projPPerpP S x A B = (if A = B then 1 else 0) -
      ∑ α, ∑ β, chiGrad S x α B * (chiChiTranspose S x)⁻¹ β α * chiTranspose S x A β := by
  rw [projPPerpP, Matrix.of_apply]

/-- Block-diagonal tangent-to-slice projector $(P_\perp)^{\tilde A}_{\tilde B}$. -/
def projPPerp (S : GaugeSlice I_G G nP nV nG) (x : CoordSpace nP nV) :
    Matrix (Idx nP nV) (Idx nP nV) ℝ := Matrix.fromBlocks (projPPerpP S x) 0 0 1

/-- Defining formula for `projPPerp`. -/
theorem projPPerp_def (S : GaugeSlice I_G G nP nV nG) (x : CoordSpace nP nV) :
    projPPerp S x = Matrix.fromBlocks (projPPerpP S x) 0 0 1 := by rw [projPPerp]

/-- $\mathcal P\text{–}\mathcal P$ block of `projPPerp`. -/
@[simp] theorem projPPerp_inl_inl (S : GaugeSlice I_G G nP nV nG) (x : CoordSpace nP nV)
    (A B : Fin nP) : projPPerp S x (Sum.inl A) (Sum.inl B) = projPPerpP S x A B := by
  rw [projPPerp, Matrix.fromBlocks_apply₁₁]

/-- $\mathcal P\text{–}\mathcal V$ block of `projPPerp` vanishes. -/
@[simp] theorem projPPerp_inl_inr (S : GaugeSlice I_G G nP nV nG) (x : CoordSpace nP nV)
    (A : Fin nP) (b : Fin nV) : projPPerp S x (Sum.inl A) (Sum.inr b) = 0 := by
  rw [projPPerp, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]

/-- $\mathcal V\text{–}\mathcal P$ block of `projPPerp` vanishes. -/
@[simp] theorem projPPerp_inr_inl (S : GaugeSlice I_G G nP nV nG) (x : CoordSpace nP nV)
    (a : Fin nV) (B : Fin nP) : projPPerp S x (Sum.inr a) (Sum.inl B) = 0 := by
  rw [projPPerp, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]

/-- $\mathcal V\text{–}\mathcal V$ block of `projPPerp` is the identity. -/
@[simp] theorem projPPerp_inr_inr (S : GaugeSlice I_G G nP nV nG) (x : CoordSpace nP nV)
    (a b : Fin nV) : projPPerp S x (Sum.inr a) (Sum.inr b) = if a = b then 1 else 0 := by
  rw [projPPerp, Matrix.fromBlocks_apply₂₂, Matrix.one_apply]

/-! ### Horizontal metric, pseudoinverse, and adapted bundle metric -/

/-- Horizontal metric tensor $\tilde G^{\mathrm H}_{\tilde A \tilde B}$. -/
def horizMetric (S : GaugeSlice I_G G nP nV nG) (x : CoordSpace nP nV) :
    Matrix (Idx nP nV) (Idx nP nV) ℝ :=
  Matrix.of fun A B ↦ metricFull S x A B -
    ∑ α, ∑ β, ∑ D, ∑ R,
      metricFull S x A D * killingFull S α x D * orbitMetricInv S x α β *
        killingFull S β x R * metricFull S x R B

/-- Defining formula for `horizMetric`. -/
theorem horizMetric_def (S : GaugeSlice I_G G nP nV nG) (x : CoordSpace nP nV) :
    horizMetric S x = Matrix.of fun A B ↦ metricFull S x A B -
      ∑ α, ∑ β, ∑ D, ∑ R,
        metricFull S x A D * killingFull S α x D * orbitMetricInv S x α β *
          killingFull S β x R * metricFull S x R B := by rw [horizMetric]

/-- Entry evaluation of `horizMetric`. -/
theorem horizMetric_apply (S : GaugeSlice I_G G nP nV nG) (x : CoordSpace nP nV)
    (A B : Idx nP nV) : horizMetric S x A B = metricFull S x A B -
      ∑ α, ∑ β, ∑ D, ∑ R,
        metricFull S x A D * killingFull S α x D * orbitMetricInv S x α β *
          killingFull S β x R * metricFull S x R B := by rw [horizMetric, Matrix.of_apply]

/-- Symmetry of `horizMetric` on `S.domain`. -/
theorem horizMetric_symm (S : GaugeSlice I_G G nP nV nG) {x : CoordSpace nP nV}
    (hx : coordP x ∈ S.domain) (A B : Idx nP nV) : horizMetric S x A B = horizMetric S x B A := by
  rw [horizMetric_apply, horizMetric_apply, metricFull_symm S hx A B]
  congr 1; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun β _ ↦ Finset.sum_congr rfl fun α _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun R _ ↦ Finset.sum_congr rfl fun D _ ↦ ?_
  rw [metricFull_symm S hx A D, metricFull_symm S hx R B, orbitMetricInv_symm S hx α β]; ring

/-- Horizontal metric pseudoinverse $h^{\tilde A \tilde B}$ (`projN * metricFullInv * projNᵀ`). -/
def horizMetricInv (S : GaugeSlice I_G G nP nV nG) (x : CoordSpace nP nV) :
    Matrix (Idx nP nV) (Idx nP nV) ℝ := projN S x * metricFullInv S x * (projN S x)ᵀ

/-- Defining formula for `horizMetricInv`. -/
theorem horizMetricInv_def (S : GaugeSlice I_G G nP nV nG) (x : CoordSpace nP nV) :
    horizMetricInv S x = projN S x * metricFullInv S x * (projN S x)ᵀ := by rw [horizMetricInv]

/-- Entry evaluation of `horizMetricInv`. -/
theorem horizMetricInv_apply (S : GaugeSlice I_G G nP nV nG) (x : CoordSpace nP nV)
    (A B : Idx nP nV) : horizMetricInv S x A B =
      ∑ E, ∑ F, projN S x A E * metricFullInv S x E F * projN S x B F := by
  rw [horizMetricInv, Matrix.mul_apply]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]; rw [Finset.sum_comm]

/-- Symmetry of `horizMetricInv` on `S.domain`. -/
theorem horizMetricInv_symm (S : GaugeSlice I_G G nP nV nG) {x : CoordSpace nP nV}
    (hx : coordP x ∈ S.domain) (A B : Idx nP nV) :
    horizMetricInv S x A B = horizMetricInv S x B A := by
  rw [horizMetricInv_apply, horizMetricInv_apply, Finset.sum_comm]
  refine Finset.sum_congr rfl fun F _ ↦ Finset.sum_congr rfl fun E _ ↦ ?_
  rw [metricFullInv_symm S hx E F]; ring

/-- Symmetric adapted-coordinate metric tensor $\tilde G_{\mathcal A \mathcal B}(Q^*, \tilde f, a)$
with right-invariant group-frame matrix `uBar` and $P_\perp$ in both off-diagonal blocks. -/
def adaptedMetric (S : GaugeSlice I_G G nP nV nG) (x : CoordSpace nP nV)
    (uBar : Matrix (Fin nG) (Fin nG) ℝ) :
    Matrix (BundleIdx nP nV nG) (BundleIdx nP nV nG) ℝ :=
  let topRight : Matrix (Idx nP nV) (Fin nG) ℝ := Matrix.of fun I α ↦
    ∑ C, ∑ D, ∑ ν, projPPerp S x C I * metricFull S x C D * killingFull S ν x D * uBar ν α
  Matrix.fromBlocks ((projPPerp S x)ᵀ * metricFull S x * projPPerp S x) topRight topRightᵀ
    (uBarᵀ * orbitMetric S x * uBar)

/-- Defining formula for `adaptedMetric`. -/
theorem adaptedMetric_def (S : GaugeSlice I_G G nP nV nG) (x : CoordSpace nP nV)
    (uBar : Matrix (Fin nG) (Fin nG) ℝ) :
    adaptedMetric S x uBar = Matrix.fromBlocks
      ((projPPerp S x)ᵀ * metricFull S x * projPPerp S x)
      (Matrix.of fun I α ↦
        ∑ C, ∑ D, ∑ ν, projPPerp S x C I * metricFull S x C D * killingFull S ν x D * uBar ν α)
      (Matrix.of fun I α ↦
        ∑ C, ∑ D, ∑ ν, projPPerp S x C I * metricFull S x C D * killingFull S ν x D * uBar ν α)ᵀ
      (uBarᵀ * orbitMetric S x * uBar) := by rw [adaptedMetric]

/-- Horizontal–horizontal block of `adaptedMetric`. -/
@[simp] theorem adaptedMetric_inl_inl (S : GaugeSlice I_G G nP nV nG) (x : CoordSpace nP nV)
    (uBar : Matrix (Fin nG) (Fin nG) ℝ) (I J : Idx nP nV) :
    adaptedMetric S x uBar (Sum.inl I) (Sum.inl J) =
      ((projPPerp S x)ᵀ * metricFull S x * projPPerp S x) I J := by
  rw [adaptedMetric, Matrix.fromBlocks_apply₁₁]

/-- Horizontal–vertical block of `adaptedMetric`. -/
@[simp] theorem adaptedMetric_inl_inr (S : GaugeSlice I_G G nP nV nG) (x : CoordSpace nP nV)
    (uBar : Matrix (Fin nG) (Fin nG) ℝ) (I : Idx nP nV) (α : Fin nG) :
    adaptedMetric S x uBar (Sum.inl I) (Sum.inr α) =
      ∑ C, ∑ D, ∑ ν, projPPerp S x C I * metricFull S x C D * killingFull S ν x D * uBar ν α := by
  rw [adaptedMetric, Matrix.fromBlocks_apply₁₂, Matrix.of_apply]

/-- Vertical–horizontal block of `adaptedMetric`. -/
@[simp] theorem adaptedMetric_inr_inl (S : GaugeSlice I_G G nP nV nG) (x : CoordSpace nP nV)
    (uBar : Matrix (Fin nG) (Fin nG) ℝ) (β : Fin nG) (J : Idx nP nV) :
    adaptedMetric S x uBar (Sum.inr β) (Sum.inl J) =
      ∑ C, ∑ D, ∑ ν, projPPerp S x C J * metricFull S x C D * killingFull S ν x D * uBar ν β := by
  rw [adaptedMetric, Matrix.fromBlocks_apply₂₁, Matrix.transpose_apply, Matrix.of_apply]

/-- Vertical–vertical block of `adaptedMetric`. -/
@[simp] theorem adaptedMetric_inr_inr (S : GaugeSlice I_G G nP nV nG) (x : CoordSpace nP nV)
    (uBar : Matrix (Fin nG) (Fin nG) ℝ) (α β : Fin nG) :
    adaptedMetric S x uBar (Sum.inr α) (Sum.inr β) =
      (uBarᵀ * orbitMetric S x * uBar) α β := by rw [adaptedMetric, Matrix.fromBlocks_apply₂₂]

/-- Pseudoinverse $\tilde G^{\mathcal A \mathcal B}(Q^*, \tilde f, a)$ to `adaptedMetric`. -/
def adaptedMetricPseudoInv (S : GaugeSlice I_G G nP nV nG) (x : CoordSpace nP nV)
    (vBar : Matrix (Fin nG) (Fin nG) ℝ) :
    Matrix (BundleIdx nP nV nG) (BundleIdx nP nV nG) ℝ :=
  let topRight : Matrix (Idx nP nV) (Fin nG) ℝ := Matrix.of fun I α ↦
    ∑ E, ∑ F, ∑ μ, projN S x I E * metricFullInv S x E F * lambdaFull S x μ F * vBar α μ
  let botRight : Matrix (Fin nG) (Fin nG) ℝ := Matrix.of fun β α ↦
    ∑ E, ∑ F, ∑ μ, ∑ ν,
      metricFullInv S x E F * lambdaFull S x μ E * lambdaFull S x ν F * vBar β μ * vBar α ν
  Matrix.fromBlocks (horizMetricInv S x) topRight topRightᵀ botRight

/-- Defining formula for `adaptedMetricPseudoInv`. -/
theorem adaptedMetricPseudoInv_def (S : GaugeSlice I_G G nP nV nG) (x : CoordSpace nP nV)
    (vBar : Matrix (Fin nG) (Fin nG) ℝ) :
    adaptedMetricPseudoInv S x vBar = Matrix.fromBlocks (horizMetricInv S x)
      (Matrix.of fun I α ↦
        ∑ E, ∑ F, ∑ μ, projN S x I E * metricFullInv S x E F * lambdaFull S x μ F * vBar α μ)
      (Matrix.of fun I α ↦
        ∑ E, ∑ F, ∑ μ, projN S x I E * metricFullInv S x E F * lambdaFull S x μ F * vBar α μ)ᵀ
      (Matrix.of fun β α ↦
        ∑ E, ∑ F, ∑ μ, ∑ ν,
          metricFullInv S x E F * lambdaFull S x μ E * lambdaFull S x ν F *
            vBar β μ * vBar α ν) := by rw [adaptedMetricPseudoInv]

/-- Horizontal–horizontal block of `adaptedMetricPseudoInv`. -/
@[simp] theorem adaptedMetricPseudoInv_inl_inl (S : GaugeSlice I_G G nP nV nG)
    (x : CoordSpace nP nV) (vBar : Matrix (Fin nG) (Fin nG) ℝ) (I J : Idx nP nV) :
    adaptedMetricPseudoInv S x vBar (Sum.inl I) (Sum.inl J) = horizMetricInv S x I J := by
  rw [adaptedMetricPseudoInv, Matrix.fromBlocks_apply₁₁]

/-- Horizontal–vertical block of `adaptedMetricPseudoInv`. -/
@[simp] theorem adaptedMetricPseudoInv_inl_inr (S : GaugeSlice I_G G nP nV nG)
    (x : CoordSpace nP nV) (vBar : Matrix (Fin nG) (Fin nG) ℝ) (I : Idx nP nV) (α : Fin nG) :
    adaptedMetricPseudoInv S x vBar (Sum.inl I) (Sum.inr α) =
      ∑ E, ∑ F, ∑ μ, projN S x I E * metricFullInv S x E F * lambdaFull S x μ F * vBar α μ := by
  rw [adaptedMetricPseudoInv, Matrix.fromBlocks_apply₁₂, Matrix.of_apply]

/-- Vertical–horizontal block of `adaptedMetricPseudoInv`. -/
@[simp] theorem adaptedMetricPseudoInv_inr_inl (S : GaugeSlice I_G G nP nV nG)
    (x : CoordSpace nP nV) (vBar : Matrix (Fin nG) (Fin nG) ℝ) (β : Fin nG) (J : Idx nP nV) :
    adaptedMetricPseudoInv S x vBar (Sum.inr β) (Sum.inl J) =
      ∑ E, ∑ F, ∑ μ, projN S x J E * metricFullInv S x E F * lambdaFull S x μ F * vBar β μ := by
  rw [adaptedMetricPseudoInv, Matrix.fromBlocks_apply₂₁, Matrix.transpose_apply, Matrix.of_apply]

/-- Vertical–vertical block of `adaptedMetricPseudoInv`. -/
@[simp] theorem adaptedMetricPseudoInv_inr_inr (S : GaugeSlice I_G G nP nV nG)
    (x : CoordSpace nP nV) (vBar : Matrix (Fin nG) (Fin nG) ℝ) (β α : Fin nG) :
    adaptedMetricPseudoInv S x vBar (Sum.inr β) (Sum.inr α) =
      ∑ E, ∑ F, ∑ μ, ∑ ν,
        metricFullInv S x E F * lambdaFull S x μ E * lambdaFull S x ν F * vBar β μ * vBar α ν := by
  rw [adaptedMetricPseudoInv, Matrix.fromBlocks_apply₂₂, Matrix.of_apply]

/-! ### Mechanical connection, curvature, and log-determinant $\sigma$ -/

/-- Mechanical connection 1-form $\mathscr A^\mu_{\tilde P} =
d^{\mu\nu} K^{\tilde R}_\nu G_{\tilde R \tilde P}$. -/
def mechConn (S : GaugeSlice I_G G nP nV nG) (x : CoordSpace nP nV)
    (μ : Fin nG) (P : Idx nP nV) : ℝ :=
  ∑ ν, ∑ R, orbitMetricInv S x μ ν * killingFull S ν x R * metricFull S x R P

/-- Defining formula for `mechConn`. -/
theorem mechConn_def (S : GaugeSlice I_G G nP nV nG) (x : CoordSpace nP nV)
    (μ : Fin nG) (P : Idx nP nV) : mechConn S x μ P =
      ∑ ν, ∑ R, orbitMetricInv S x μ ν * killingFull S ν x R * metricFull S x R P := by
  rw [mechConn]

/-- Adjoint-twisted mechanical connection $\tilde{\mathscr A}^\alpha_{\tilde P}(x, a) =
\bar\rho^\alpha_\mu(a) \mathscr A^\mu_{\tilde P}(x)$. -/
def twistedMechConn (S : GaugeSlice I_G G nP nV nG) (x : CoordSpace nP nV) (a : G)
    (α : Fin nG) (P : Idx nP nV) : ℝ := ∑ μ, adMatrixInv S.basis a α μ * mechConn S x μ P

/-- Defining formula for `twistedMechConn`. -/
theorem twistedMechConn_def (S : GaugeSlice I_G G nP nV nG) (x : CoordSpace nP nV) (a : G)
    (α : Fin nG) (P : Idx nP nV) :
    twistedMechConn S x a α P = ∑ μ, adMatrixInv S.basis a α μ * mechConn S x μ P := by
  rw [twistedMechConn]

/-- Curvature 2-form of the mechanical connection $\mathscr F^\mu_{\tilde S \tilde P}$. -/
def mechCurv (S : GaugeSlice I_G G nP nV nG) (x : CoordSpace nP nV)
    (μ : Fin nG) (S_idx P : Idx nP nV) : ℝ :=
  pderiv S_idx (fun y ↦ mechConn S y μ P) x - pderiv P (fun y ↦ mechConn S y μ S_idx) x +
  ∑ ν, ∑ σ, structConst S.basis μ ν σ * mechConn S x ν S_idx * mechConn S x σ P

/-- Defining formula for `mechCurv`. -/
theorem mechCurv_def (S : GaugeSlice I_G G nP nV nG) (x : CoordSpace nP nV)
    (μ : Fin nG) (S_idx P : Idx nP nV) : mechCurv S x μ S_idx P =
      pderiv S_idx (fun y ↦ mechConn S y μ P) x - pderiv P (fun y ↦ mechConn S y μ S_idx) x +
      ∑ ν, ∑ σ, structConst S.basis μ ν σ * mechConn S x ν S_idx * mechConn S x σ P := by
  rw [mechCurv]

/-- Antisymmetry of `mechCurv` in its horizontal indices. -/
theorem mechCurv_antisymm (S : GaugeSlice I_G G nP nV nG) (x : CoordSpace nP nV)
    (μ : Fin nG) (S_idx P : Idx nP nV) : mechCurv S x μ S_idx P = -mechCurv S x μ P S_idx := by
  rw [mechCurv_def, mechCurv_def]
  have hsum : (∑ ν, ∑ σ, structConst S.basis μ ν σ * mechConn S x ν S_idx * mechConn S x σ P) =
      -∑ ν, ∑ σ, structConst S.basis μ ν σ * mechConn S x ν P * mechConn S x σ S_idx := by
    rw [← Finset.sum_neg_distrib, Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun ν _ ↦ by rw [structConst_antisymm S.basis μ ν σ]; ring
  linarith

/-- Adjoint-twisted mechanical curvature $\tilde{\mathscr F}^\alpha_{\tilde S \tilde P}(x, a)$. -/
def twistedMechCurv (S : GaugeSlice I_G G nP nV nG) (x : CoordSpace nP nV) (a : G)
    (α : Fin nG) (S_idx P : Idx nP nV) : ℝ :=
  pderiv S_idx (fun y ↦ twistedMechConn S y a α P) x -
  pderiv P (fun y ↦ twistedMechConn S y a α S_idx) x +
  ∑ ν, ∑ σ, structConst S.basis α ν σ *
    twistedMechConn S x a ν S_idx * twistedMechConn S x a σ P

/-- Defining formula for `twistedMechCurv`. -/
theorem twistedMechCurv_def (S : GaugeSlice I_G G nP nV nG) (x : CoordSpace nP nV) (a : G)
    (α : Fin nG) (S_idx P : Idx nP nV) : twistedMechCurv S x a α S_idx P =
      pderiv S_idx (fun y ↦ twistedMechConn S y a α P) x -
      pderiv P (fun y ↦ twistedMechConn S y a α S_idx) x +
      ∑ ν, ∑ σ, structConst S.basis α ν σ *
        twistedMechConn S x a ν S_idx * twistedMechConn S x a σ P := by rw [twistedMechCurv]

/-- Antisymmetry of `twistedMechCurv` in its horizontal indices. -/
theorem twistedMechCurv_antisymm (S : GaugeSlice I_G G nP nV nG) (x : CoordSpace nP nV) (a : G)
    (α : Fin nG) (S_idx P : Idx nP nV) :
    twistedMechCurv S x a α S_idx P = -twistedMechCurv S x a α P S_idx := by
  rw [twistedMechCurv_def, twistedMechCurv_def]
  have hsum :
      (∑ ν, ∑ σ, structConst S.basis α ν σ *
        twistedMechConn S x a ν S_idx * twistedMechConn S x a σ P) =
      -∑ ν, ∑ σ, structConst S.basis α ν σ *
        twistedMechConn S x a ν P * twistedMechConn S x a σ S_idx := by
    rw [← Finset.sum_neg_distrib, Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun ν _ ↦ by rw [structConst_antisymm S.basis α ν σ]; ring
  linarith

/-- Orbit-volume log-determinant $\sigma(Q^*, \tilde f) = \ln \det d_{\mu\nu}(Q^*, \tilde f)$. -/
def logDetOrbit (S : GaugeSlice I_G G nP nV nG) (x : CoordSpace nP nV) : ℝ :=
  Real.log (orbitMetric S x).det

/-- Defining formula for `logDetOrbit`. -/
theorem logDetOrbit_def (S : GaugeSlice I_G G nP nV nG) (x : CoordSpace nP nV) :
    logDetOrbit S x = Real.log (orbitMetric S x).det := by rw [logDetOrbit]

/-- First partial derivative $\sigma_{\tilde A} = \partial_{\tilde A} \sigma$. -/
def sigmaDeriv (S : GaugeSlice I_G G nP nV nG) (x : CoordSpace nP nV) (A : Idx nP nV) : ℝ :=
  pderiv A (logDetOrbit S) x

/-- Defining formula for `sigmaDeriv`. -/
theorem sigmaDeriv_def (S : GaugeSlice I_G G nP nV nG) (x : CoordSpace nP nV) (A : Idx nP nV) :
    sigmaDeriv S x A = pderiv A (logDetOrbit S) x := by rw [sigmaDeriv]

/-- Second partial derivative $\sigma_{\tilde A \tilde B}$ of $\sigma$. -/
def sigmaDeriv2 (S : GaugeSlice I_G G nP nV nG) (x : CoordSpace nP nV)
    (A B : Idx nP nV) : ℝ := pderiv A (fun y ↦ sigmaDeriv S y B) x

/-- Defining formula for `sigmaDeriv2`. -/
theorem sigmaDeriv2_def (S : GaugeSlice I_G G nP nV nG) (x : CoordSpace nP nV)
    (A B : Idx nP nV) : sigmaDeriv2 S x A B = pderiv A (fun y ↦ sigmaDeriv S y B) x := by
  rw [sigmaDeriv2]

/-! ### Horizontal Christoffel symbols, Laplacian, Jacobian, and reduced operators -/

/-- First-kind horizontal Christoffel ${}^{\mathrm H}\tilde\Gamma_{\tilde I \tilde J \tilde K}$. -/
def horizChristoffelLower (S : GaugeSlice I_G G nP nV nG) (x : CoordSpace nP nV)
    (I J K : Idx nP nV) : ℝ := (1 / 2 : ℝ) * (pderiv I (fun y ↦ horizMetric S y J K) x +
  pderiv J (fun y ↦ horizMetric S y I K) x - pderiv K (fun y ↦ horizMetric S y I J) x)

/-- Defining formula for `horizChristoffelLower`. -/
theorem horizChristoffelLower_def (S : GaugeSlice I_G G nP nV nG) (x : CoordSpace nP nV)
    (I J K : Idx nP nV) : horizChristoffelLower S x I J K = (1 / 2 : ℝ) *
      (pderiv I (fun y ↦ horizMetric S y J K) x + pderiv J (fun y ↦ horizMetric S y I K) x -
        pderiv K (fun y ↦ horizMetric S y I J) x) := by rw [horizChristoffelLower]

/-- Symmetry of `horizChristoffelLower` in its first two indices on `S.domain`. -/
theorem horizChristoffelLower_symm (S : GaugeSlice I_G G nP nV nG) {x : CoordSpace nP nV}
    (hx : coordP x ∈ S.domain) (I J K : Idx nP nV) :
    horizChristoffelLower S x I J K = horizChristoffelLower S x J I K := by
  rw [horizChristoffelLower_def, horizChristoffelLower_def]
  have hev : (fun y ↦ horizMetric S y I J) =ᶠ[𝓝 x] fun y ↦ horizMetric S y J I := by
    filter_upwards [(isOpen_fullDomain S).mem_nhds hx] with y hy
    exact horizMetric_symm S hy I J
  rw [pderiv_congr_of_eventuallyEq K hev]; ring

/-- Horizontal Christoffel symbol of the second kind (raised with `horizMetricInv`). -/
def horizChristoffel (S : GaugeSlice I_G G nP nV nG) (x : CoordSpace nP nV)
    (R I J : Idx nP nV) : ℝ := ∑ C, horizMetricInv S x R C * horizChristoffelLower S x I J C

/-- Defining formula for `horizChristoffel`. -/
theorem horizChristoffel_def (S : GaugeSlice I_G G nP nV nG) (x : CoordSpace nP nV)
    (R I J : Idx nP nV) :
    horizChristoffel S x R I J = ∑ C, horizMetricInv S x R C * horizChristoffelLower S x I J C := by
  rw [horizChristoffel]

/-- Symmetry of `horizChristoffel` in its two lower indices on `S.domain`. -/
theorem horizChristoffel_symm (S : GaugeSlice I_G G nP nV nG) {x : CoordSpace nP nV}
    (hx : coordP x ∈ S.domain) (R I J : Idx nP nV) :
    horizChristoffel S x R I J = horizChristoffel S x R J I := by
  rw [horizChristoffel_def, horizChristoffel_def]
  exact Finset.sum_congr rfl fun C _ ↦ by rw [horizChristoffelLower_symm S hx I J C]

/-- $\mathcal P$-component $j^A_{\mathrm I}$ of the mean curvature normal of the orbit space. -/
def meanCurvNormalP (S : GaugeSlice I_G G nP nV nG) (x : CoordSpace nP nV) (A : Fin nP) : ℝ :=
  (1 / 2 : ℝ) * ∑ B : Fin nP, ∑ M : Fin nP,
    horizMetricInv S x (Sum.inl B) (Sum.inl M) *
      pderiv (Sum.inl M) (fun y ↦ projN S y (Sum.inl A) (Sum.inl B)) x +
  (1 / 2 : ℝ) * ∑ B : Idx nP nV, ∑ M : Idx nP nV,
    horizMetricInv S x B M * horizChristoffel S x (Sum.inl A) B M -
  (1 / 2 : ℝ) * ∑ B : Idx nP nV, ∑ M : Idx nP nV, ∑ C : Fin nP,
    horizMetricInv S x B M * projN S x (Sum.inl A) (Sum.inl C) *
      horizChristoffel S x (Sum.inl C) B M

/-- Defining formula for `meanCurvNormalP`. -/
theorem meanCurvNormalP_def (S : GaugeSlice I_G G nP nV nG) (x : CoordSpace nP nV) (A : Fin nP) :
    meanCurvNormalP S x A =
      (1 / 2 : ℝ) * ∑ B : Fin nP, ∑ M : Fin nP,
        horizMetricInv S x (Sum.inl B) (Sum.inl M) *
          pderiv (Sum.inl M) (fun y ↦ projN S y (Sum.inl A) (Sum.inl B)) x +
      (1 / 2 : ℝ) * ∑ B : Idx nP nV, ∑ M : Idx nP nV,
        horizMetricInv S x B M * horizChristoffel S x (Sum.inl A) B M -
      (1 / 2 : ℝ) * ∑ B : Idx nP nV, ∑ M : Idx nP nV, ∑ C : Fin nP,
        horizMetricInv S x B M * projN S x (Sum.inl A) (Sum.inl C) *
          horizChristoffel S x (Sum.inl C) B M := by rw [meanCurvNormalP]

/-- $\mathcal V$-component $j^a_{\mathrm I}$ of the mean curvature normal of the orbit space. -/
def meanCurvNormalV (S : GaugeSlice I_G G nP nV nG) (x : CoordSpace nP nV) (a : Fin nV) : ℝ :=
  -(1 / 2 : ℝ) * ∑ C : Fin nP, ∑ B : Fin nP, ∑ M : Fin nP,
    projN S x (Sum.inr a) (Sum.inl C) * horizMetricInv S x (Sum.inl B) (Sum.inl M) *
      pderiv (Sum.inl M) (fun y ↦ projN S y (Sum.inl C) (Sum.inl B)) x -
  (1 / 2 : ℝ) * ∑ C : Fin nP, ∑ B : Idx nP nV, ∑ M : Idx nP nV,
    projN S x (Sum.inr a) (Sum.inl C) * horizMetricInv S x B M *
      horizChristoffel S x (Sum.inl C) B M

/-- Defining formula for `meanCurvNormalV`. -/
theorem meanCurvNormalV_def (S : GaugeSlice I_G G nP nV nG) (x : CoordSpace nP nV) (a : Fin nV) :
    meanCurvNormalV S x a =
      -(1 / 2 : ℝ) * ∑ C : Fin nP, ∑ B : Fin nP, ∑ M : Fin nP,
        projN S x (Sum.inr a) (Sum.inl C) * horizMetricInv S x (Sum.inl B) (Sum.inl M) *
          pderiv (Sum.inl M) (fun y ↦ projN S y (Sum.inl C) (Sum.inl B)) x -
      (1 / 2 : ℝ) * ∑ C : Fin nP, ∑ B : Idx nP nV, ∑ M : Idx nP nV,
        projN S x (Sum.inr a) (Sum.inl C) * horizMetricInv S x B M *
          horizChristoffel S x (Sum.inl C) B M := by rw [meanCurvNormalV]

/-- Horizontal Laplace–Beltrami operator $\triangle^{\mathrm H}_{\tilde\Sigma} \varphi$. -/
def horizLaplacian (S : GaugeSlice I_G G nP nV nG)
    (φ : CoordSpace nP nV → ℝ) (x : CoordSpace nP nV) : ℝ :=
  ∑ A, ∑ B, horizMetricInv S x A B * pderiv A (pderiv B φ) x -
  ∑ B, ∑ M, ∑ R, horizMetricInv S x B M * horizChristoffel S x R B M * pderiv R φ x

/-- Defining formula for `horizLaplacian`. -/
theorem horizLaplacian_def (S : GaugeSlice I_G G nP nV nG)
    (φ : CoordSpace nP nV → ℝ) (x : CoordSpace nP nV) : horizLaplacian S φ x =
      ∑ A, ∑ B, horizMetricInv S x A B * pderiv A (pderiv B φ) x -
      ∑ B, ∑ M, ∑ R, horizMetricInv S x B M * horizChristoffel S x R B M * pderiv R φ x := by
  rw [horizLaplacian]

/-- Squared horizontal gradient $\langle \partial\sigma, \partial\sigma \rangle_{\tilde\Sigma}$. -/
def sigmaGradSq (S : GaugeSlice I_G G nP nV nG) (x : CoordSpace nP nV) : ℝ :=
  ∑ A, ∑ B, horizMetricInv S x A B * sigmaDeriv S x A * sigmaDeriv S x B

/-- Defining formula for `sigmaGradSq`. -/
theorem sigmaGradSq_def (S : GaugeSlice I_G G nP nV nG) (x : CoordSpace nP nV) :
    sigmaGradSq S x = ∑ A, ∑ B, horizMetricInv S x A B * sigmaDeriv S x A * sigmaDeriv S x B := by
  rw [sigmaGradSq]

/-- Geometric reduction-Jacobian quantity $\tilde J$. -/
def reducedJacobianTilde (S : GaugeSlice I_G G nP nV nG) (x : CoordSpace nP nV) : ℝ :=
  horizLaplacian S (logDetOrbit S) x + (1 / 4 : ℝ) * sigmaGradSq S x

/-- Defining formula for `reducedJacobianTilde`. -/
theorem reducedJacobianTilde_def (S : GaugeSlice I_G G nP nV nG) (x : CoordSpace nP nV) :
    reducedJacobianTilde S x =
      horizLaplacian S (logDetOrbit S) x + (1 / 4 : ℝ) * sigmaGradSq S x := by
  rw [reducedJacobianTilde]

/-- Reduction-Jacobian integrand $J = -\frac18 \mu^2 \kappa \tilde J$. -/
def reducedJacobian (S : GaugeSlice I_G G nP nV nG) (μSq κ : ℝ) (x : CoordSpace nP nV) : ℝ :=
  -(1 / 8 : ℝ) * μSq * κ * reducedJacobianTilde S x

/-- Defining formula for `reducedJacobian`. -/
theorem reducedJacobian_def (S : GaugeSlice I_G G nP nV nG) (μSq κ : ℝ)
    (x : CoordSpace nP nV) :
    reducedJacobian S μSq κ x = -(1 / 8 : ℝ) * μSq * κ * reducedJacobianTilde S x := by
  rw [reducedJacobian]

/-- Reduced drift-corrected Laplacian $\tilde\triangle_{\tilde\Sigma} \varphi$. -/
def reducedLaplacian (S : GaugeSlice I_G G nP nV nG)
    (φ : CoordSpace nP nV → ℝ) (x : CoordSpace nP nV) : ℝ :=
  horizLaplacian S φ x + 2 * ∑ A : Fin nP, meanCurvNormalP S x A * pderiv (Sum.inl A) φ x +
  2 * ∑ a : Fin nV, meanCurvNormalV S x a * pderiv (Sum.inr a) φ x

/-- Defining formula for `reducedLaplacian`. -/
theorem reducedLaplacian_def (S : GaugeSlice I_G G nP nV nG)
    (φ : CoordSpace nP nV → ℝ) (x : CoordSpace nP nV) : reducedLaplacian S φ x =
      horizLaplacian S φ x + 2 * ∑ A : Fin nP, meanCurvNormalP S x A * pderiv (Sum.inl A) φ x +
      2 * ∑ a : Fin nV, meanCurvNormalV S x a * pderiv (Sum.inr a) φ x := by rw [reducedLaplacian]

/-- Reduced forward Kolmogorov operator $\hat H_\kappa \psi$. -/
def reducedKolmogorovOp (S : GaugeSlice I_G G nP nV nG) (hbar m : ℝ) (κ : ℂ)
    (V ψ : CoordSpace nP nV → ℝ) (x : CoordSpace nP nV) : ℂ :=
  ((hbar : ℂ) * κ / (2 * (m : ℂ))) * (reducedLaplacian S ψ x : ℂ) -
  ((hbar : ℂ) * κ / (8 * (m : ℂ))) * (reducedJacobianTilde S x : ℂ) * (ψ x : ℂ) +
  (1 / ((hbar : ℂ) * κ)) * (V x : ℂ) * (ψ x : ℂ)

/-- Defining formula for `reducedKolmogorovOp`. -/
theorem reducedKolmogorovOp_def (S : GaugeSlice I_G G nP nV nG) (hbar m : ℝ) (κ : ℂ)
    (V ψ : CoordSpace nP nV → ℝ) (x : CoordSpace nP nV) :
    reducedKolmogorovOp S hbar m κ V ψ x =
      ((hbar : ℂ) * κ / (2 * (m : ℂ))) * (reducedLaplacian S ψ x : ℂ) -
      ((hbar : ℂ) * κ / (8 * (m : ℂ))) * (reducedJacobianTilde S x : ℂ) * (ψ x : ℂ) +
      (1 / ((hbar : ℂ) * κ)) * (V x : ℂ) * (ψ x : ℂ) := by rw [reducedKolmogorovOp]

/-- Reduced Schrödinger Hamiltonian operator $\hat H_{\tilde\Sigma} \psi$. -/
def reducedHamiltonian (S : GaugeSlice I_G G nP nV nG) (hbar m : ℝ)
    (V ψ : CoordSpace nP nV → ℝ) (x : CoordSpace nP nV) : ℝ :=
  -(hbar ^ 2 / (2 * m)) * reducedLaplacian S ψ x +
  (hbar ^ 2 / (8 * m)) * reducedJacobianTilde S x * ψ x + V x * ψ x

/-- Defining formula for `reducedHamiltonian`. -/
theorem reducedHamiltonian_def (S : GaugeSlice I_G G nP nV nG) (hbar m : ℝ)
    (V ψ : CoordSpace nP nV → ℝ) (x : CoordSpace nP nV) :
    reducedHamiltonian S hbar m V ψ x =
      -(hbar ^ 2 / (2 * m)) * reducedLaplacian S ψ x +
      (hbar ^ 2 / (8 * m)) * reducedJacobianTilde S x * ψ x + V x * ψ x := by
  rw [reducedHamiltonian]

/-- At $\kappa = i$, $-\frac{\hbar}{\kappa} \hat H_\kappa$ yields $\hat H_{\tilde\Sigma}$. -/
theorem reducedHamiltonian_eq_kolmogorov_at_I (S : GaugeSlice I_G G nP nV nG)
    {hbar m : ℝ} (hhbar : hbar ≠ 0) (V ψ : CoordSpace nP nV → ℝ) (x : CoordSpace nP nV) :
    (reducedHamiltonian S hbar m V ψ x : ℂ) =
      -((hbar : ℂ) / Complex.I) * reducedKolmogorovOp S hbar m Complex.I V ψ x := by
  have hhC : (hbar : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hhbar
  have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
  rw [reducedHamiltonian_def, reducedKolmogorovOp_def]; push_cast
  by_cases hm : (m : ℂ) = 0
  · simp only [hm, mul_zero, div_zero, zero_mul, neg_zero, sub_zero, zero_add]
    field_simp [hhC, hI]; simp
  · field_simp [hhC, hI, hm]; ring_nf; simp [Complex.I_sq]; ring

end CoreDefinitions

end Papers.arxiv_2302_06095

end
