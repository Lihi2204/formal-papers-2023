module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Doyon, Friedrich Hübner, Takato
   Yoshimura, "Generalised $T\bar{T}$-deformations of classical free particles",
   arXiv:2312.14855 (v1), https://arxiv.org/abs/2312.14855. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Calculus.GlobalInverse.Basic
public import Papers.arxiv_2312_14855.Basic
public import TauCeti.Geometry.Symplectic.Hamiltonian.Basic
public import TauCeti.Geometry.Symplectic.StandardCompatible
public import TauCeti.Geometry.Symplectic.SymplecticTransport

import PaperLib.Analysis.Calculus.GlobalInverse.HadamardLevy
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.ParametricFDeriv
import TauCeti.Geometry.Symplectic.Darboux.Basis
import TauCeti.Geometry.Symplectic.Hamiltonian.Standard

/-!
# Scattering Diffeomorphisms, Symplecticity, and Asymptotic Trajectories

This module formalizes the global $C^1$ scattering diffeomorphism $\omega : (\mathbf{y},
\boldsymbol{\theta}) \mapsto (\mathbf{x}, \mathbf{p})$, its linear symplectomorphism property and
canonical Poisson brackets, Hamilton's equations and trajectory uniqueness for $H_\psi$, and exact
large-time linear separation (`Theorem \ref{thetrajectoriesfull}` and `Theorem \ref{thsummary}a`)
for Doyon–Hübner–Yoshimura (`arXiv:2312.14855v1`), under standard Lean axioms.

## Main declarations

- `yOfXThetaDiffeo`, `xOfYThetaDiffeo`, `pOfXThetaDiffeo`, `thetaOfXPDiffeo`
- `jointYDiffeo`, `jointPDiffeo`, `scatteringMap`, `asymptoticY`, `asymptoticTheta`
- `isSymplectomorphism_fderivEquiv_scatteringMap`, `det_fderivEquiv_scatteringMap`
- `poissonBracket_asymptoticY_asymptoticTheta`, `poissonBracket_asymptoticY_asymptoticY`,
  `poissonBracket_asymptoticTheta_asymptoticTheta`
- `freeFlow`, `trajectory`, `hamiltonian`, `hasDerivAt_trajectory_hamiltonianVectorField`,
  `hasDerivAt_comp_trajectory_eq_poissonBracket`, `hasDerivAt_trajectory_fst_eq_poissonBracket`,
  `hasDerivAt_trajectory_snd_eq_poissonBracket`,
  `eq_trajectory_of_hasDerivAt_hamiltonianVectorField`
- `distinctMomentumSet`, `separationTime`, `trajectory_eq_asymptotic_of_separationTime`,
  `trajectories_full`

## Source correspondence

- `main.tex`, Section 2.1 (`Theorem \ref{thsummary}a, b`) and
  Section 4.1 (`Theorem \ref{thetrajectoriesfull}`, `\eqref{xipiasymp}`,
  `\eqref{ythetacanonical}`).

## Formalization notes

None.
-/

public section
noncomputable section
namespace Papers.arxiv_2312_14855
open Filter Function MeasureTheory Set
open scoped ContDiff Gradient InnerProductSpace NNReal Topology

/-! ### 1. Global $C^1$ Diffeomorphisms, Symplecticity, and Canonical Brackets -/

section DiffeomorphismsAndSymplectic
variable {N : ℕ}
private abbrev projV (i : Fin N) : V N →L[ℝ] ℝ := EuclideanSpace.proj i

theorem isContDiffDiffeomorph_cbaY_and_lip (P : BethePotential) (θ : V N) :
    IsContDiffDiffeomorph ℝ 1 (fun x ↦ cbaY P x θ) ∧
      ∀ x₁ x₂ : V N, ‖x₁ - x₂‖ ≤ ‖cbaY P x₁ θ - cbaY P x₂ θ‖ := by
  simpa using isContDiffDiffeomorph_and_norm_sub_le_of_norm_fderiv_symm_le (𝕜 := ℝ) (n := 1)
    (f := fun x ↦ cbaY P x θ) (e := fun x ↦ gaudinEquiv P x θ) le_rfl
    ((contDiff_cbaY P).comp (contDiff_id.prodMk contDiff_const))
    (fun x ↦ by rw [coe_gaudinEquiv, fderiv_cbaY_left])
    (fun x ↦ norm_gaudinEquiv_symm_le_one P x θ)

theorem isContDiffDiffeomorph_cbaP_and_lip (P : BethePotential) (x : V N) :
    IsContDiffDiffeomorph ℝ 1 (fun θ ↦ cbaP P x θ) ∧
      ∀ θ₁ θ₂ : V N, ‖θ₁ - θ₂‖ ≤ ‖cbaP P x θ₁ - cbaP P x θ₂‖ := by
  simpa using isContDiffDiffeomorph_and_norm_sub_le_of_norm_fderiv_symm_le (𝕜 := ℝ) (n := 1)
    (f := fun θ ↦ cbaP P x θ) (e := fun θ ↦ gaudinEquiv P x θ) le_rfl
    ((contDiff_cbaP P).comp (contDiff_const.prodMk contDiff_id))
    (fun θ ↦ by rw [coe_gaudinEquiv, fderiv_cbaP_right])
    (fun θ ↦ norm_gaudinEquiv_symm_le_one P x θ)

/-- Forward map $x \mapsto \mathrm{cbaY}(x, \theta)$ as a bundled $C^1$ diffeomorphism of $V_N$. -/
def yOfXThetaDiffeo (P : BethePotential) (θ : V N) : ContDiffDiffeomorph ℝ 1 (V N) (V N) :=
  (isContDiffDiffeomorph_cbaY_and_lip P θ).1.toContDiffDiffeomorph

@[simp] lemma coe_yOfXThetaDiffeo (P : BethePotential) (θ : V N) :
    ⇑(yOfXThetaDiffeo P θ) = fun x ↦ cbaY P x θ := by rfl

/-- Inverse map $y \mapsto x(y, \theta)$ solving `\eqref{cba1}` as a $C^1$ diffeomorphism of $V_N$.
-/
def xOfYThetaDiffeo (P : BethePotential) (θ : V N) : ContDiffDiffeomorph ℝ 1 (V N) (V N) :=
  (yOfXThetaDiffeo P θ).symm

@[simp] lemma cbaY_xOfYThetaDiffeo (P : BethePotential) (θ y : V N) :
    cbaY P (xOfYThetaDiffeo P θ y) θ = y := (yOfXThetaDiffeo P θ).apply_symm_apply y

@[simp] lemma xOfYThetaDiffeo_cbaY (P : BethePotential) (θ x : V N) :
    xOfYThetaDiffeo P θ (cbaY P x θ) = x := (yOfXThetaDiffeo P θ).symm_apply_apply x

@[simp] lemma xOfYThetaDiffeo_symm_eq (P : BethePotential) (θ : V N) :
    ⇑(xOfYThetaDiffeo P θ).symm = fun x ↦ cbaY P x θ := by rfl

theorem norm_xOfYThetaDiffeo_sub_le (P : BethePotential) (θ y₁ y₂ : V N) :
    ‖xOfYThetaDiffeo P θ y₁ - xOfYThetaDiffeo P θ y₂‖ ≤ ‖y₁ - y₂‖ := by
  simpa using (isContDiffDiffeomorph_cbaY_and_lip P θ).2
    (xOfYThetaDiffeo P θ y₁) (xOfYThetaDiffeo P θ y₂)

/-- Forward map $\theta \mapsto \mathrm{cbaP}(x, \theta)$ as a bundled $C^1$ diffeomorphism of
$V_N$. -/
def pOfXThetaDiffeo (P : BethePotential) (x : V N) : ContDiffDiffeomorph ℝ 1 (V N) (V N) :=
  (isContDiffDiffeomorph_cbaP_and_lip P x).1.toContDiffDiffeomorph

@[simp] lemma coe_pOfXThetaDiffeo (P : BethePotential) (x : V N) :
    ⇑(pOfXThetaDiffeo P x) = fun θ ↦ cbaP P x θ := by rfl

/-- Inverse map $p \mapsto \theta(x, p)$ solving `\eqref{cba2}` as a $C^1$ diffeomorphism of $V_N$.
-/
def thetaOfXPDiffeo (P : BethePotential) (x : V N) : ContDiffDiffeomorph ℝ 1 (V N) (V N) :=
  (pOfXThetaDiffeo P x).symm

@[simp] lemma cbaP_thetaOfXPDiffeo (P : BethePotential) (x p : V N) :
    cbaP P x (thetaOfXPDiffeo P x p) = p := (pOfXThetaDiffeo P x).apply_symm_apply p

@[simp] lemma thetaOfXPDiffeo_cbaP (P : BethePotential) (x θ : V N) :
    thetaOfXPDiffeo P x (cbaP P x θ) = θ := (pOfXThetaDiffeo P x).symm_apply_apply θ

@[simp] lemma thetaOfXPDiffeo_symm_eq (P : BethePotential) (x : V N) :
    ⇑(thetaOfXPDiffeo P x).symm = fun θ ↦ cbaP P x θ := by rfl

theorem norm_thetaOfXPDiffeo_sub_le (P : BethePotential) (x p₁ p₂ : V N) :
    ‖thetaOfXPDiffeo P x p₁ - thetaOfXPDiffeo P x p₂‖ ≤ ‖p₁ - p₂‖ := by
  simpa using (isContDiffDiffeomorph_cbaP_and_lip P x).2
    (thetaOfXPDiffeo P x p₁) (thetaOfXPDiffeo P x p₂)

private def fderivProdTriangularRight {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (A : E ≃L[ℝ] E) (B : F →L[ℝ] E) :
    (E × F) ≃L[ℝ] (E × F) where
  toFun w := (A w.1 + B w.2, w.2); invFun w := (A.symm (w.1 - B w.2), w.2)
  left_inv w := by ext <;> simp
  right_inv w := by ext <;> simp
  map_add' _ _ := by refine Prod.ext ?_ rfl; simp; abel
  map_smul' _ _ := by refine Prod.ext ?_ rfl; simp [smul_add]
  continuous_toFun := ((A.continuous.comp continuous_fst).add
    (B.continuous.comp continuous_snd)).prodMk continuous_snd
  continuous_invFun := (A.symm.continuous.comp
    (continuous_fst.sub (B.continuous.comp continuous_snd))).prodMk continuous_snd

private def fderivProdTriangularLeft {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (A : E →L[ℝ] F) (B : F ≃L[ℝ] F) :
    (E × F) ≃L[ℝ] (E × F) where
  toFun w := (w.1, A w.1 + B w.2); invFun w := (w.1, B.symm (w.2 - A w.1))
  left_inv w := by ext <;> simp
  right_inv w := by ext <;> simp
  map_add' _ _ := by refine Prod.ext rfl ?_; simp; abel
  map_smul' _ _ := by refine Prod.ext rfl ?_; simp [smul_add]
  continuous_toFun := continuous_fst.prodMk
    ((A.continuous.comp continuous_fst).add (B.continuous.comp continuous_snd))
  continuous_invFun := continuous_fst.prodMk
    (B.symm.continuous.comp (continuous_snd.sub (A.continuous.comp continuous_fst)))

private lemma continuous_inv_of_lip {fwd inv : V N → V N → V N}
    (hfwd_cont : ∀ a, Continuous (fun b ↦ fwd a b)) (hinv_fwd : ∀ a b, inv (fwd a b) b = a)
    (hfwd_inv : ∀ y b, fwd (inv y b) b = y)
    (hlip : ∀ b y₁ y₂, ‖inv y₁ b - inv y₂ b‖ ≤ ‖y₁ - y₂‖) :
    Continuous (fun u : V N × V N ↦ inv u.1 u.2) := by
  refine continuous_iff_continuousAt.2 fun u₀ ↦ Metric.continuousAt_iff.2 fun δ hδ ↦ ?_
  obtain ⟨ρ, hρ, hball⟩ := Metric.continuousAt_iff.1
    (hfwd_cont (inv u₀.1 u₀.2)).continuousAt (δ / 2) (half_pos hδ)
  refine ⟨min (δ / 2) ρ, lt_min (half_pos hδ) hρ, fun u hu ↦ ?_⟩
  have h1 : dist u.1 u₀.1 < δ / 2 := (le_max_left _ _ |>.trans_lt (by simpa [Prod.dist_eq] using
    hu)).trans_le (min_le_left _ _)
  have h2 : dist u.2 u₀.2 < ρ := (le_max_right _ _ |>.trans_lt (by simpa [Prod.dist_eq] using
    hu)).trans_le (min_le_right _ _)
  have hl := hlip u.2 u.1 (fwd (inv u₀.1 u₀.2) u.2); rw [hinv_fwd] at hl
  have htri : ‖u.1 - fwd (inv u₀.1 u₀.2) u.2‖ ≤ ‖u.1 - u₀.1‖ + ‖u₀.1 - fwd (inv u₀.1 u₀.2) u.2‖ :=
    norm_sub_le_norm_sub_add_norm_sub u.1 u₀.1 _
  have hball' : ‖u₀.1 - fwd (inv u₀.1 u₀.2) u.2‖ < δ / 2 := by
    have := hball h2; rwa [hfwd_inv, dist_comm, dist_eq_norm] at this
  rw [dist_eq_norm] at h1 ⊢; linarith

private lemma continuous_jointY_inv (P : BethePotential) (N : ℕ) :
    Continuous (fun u : V N × V N ↦ (xOfYThetaDiffeo P u.2 u.1, u.2)) :=
  (continuous_inv_of_lip (N := N) (fwd := fun x θ ↦ cbaY P x θ)
    (inv := fun y θ ↦ xOfYThetaDiffeo P θ y)
    (fun _ ↦ (contDiff_cbaY P).continuous.comp (continuous_const.prodMk continuous_id))
    (fun x θ ↦ xOfYThetaDiffeo_cbaY P θ x) (fun y θ ↦ cbaY_xOfYThetaDiffeo P θ y)
    (fun θ y₁ y₂ ↦ norm_xOfYThetaDiffeo_sub_le P θ y₁ y₂)).prodMk continuous_snd

private lemma continuous_jointP_inv (P : BethePotential) (N : ℕ) :
    Continuous (fun z : V N × V N ↦ (z.1, thetaOfXPDiffeo P z.1 z.2)) := by
  have hc : Continuous (fun u : V N × V N ↦ thetaOfXPDiffeo P u.2 u.1) :=
    continuous_inv_of_lip (N := N) (fwd := fun θ x ↦ cbaP P x θ)
      (inv := fun p x ↦ thetaOfXPDiffeo P x p)
      (fun _ ↦ (contDiff_cbaP P).continuous.comp (continuous_id.prodMk continuous_const))
      (fun θ x ↦ thetaOfXPDiffeo_cbaP P x θ) (fun p x ↦ cbaP_thetaOfXPDiffeo P x p)
      (fun x p₁ p₂ ↦ norm_thetaOfXPDiffeo_sub_le P x p₁ p₂)
  simpa only [Function.comp_def, Prod.fst_swap, Prod.snd_swap] using
    continuous_fst.prodMk (hc.comp continuous_swap)

/-- Joint $C^1$ diffeomorphism $(x, \theta) \mapsto (\mathrm{cbaY}(x, \theta), \theta)$. -/
def jointYDiffeo (P : BethePotential) (N : ℕ) :
    ContDiffDiffeomorph ℝ 1 (V N × V N) (V N × V N) where
  toFun z := (cbaY P z.1 z.2, z.2); invFun u := (xOfYThetaDiffeo P u.2 u.1, u.2)
  left_inv z := by ext <;> simp
  right_inv u := by ext <;> simp
  continuous_toFun := ((contDiff_cbaY P).prodMk contDiff_snd).continuous
  continuous_invFun := by exact continuous_jointY_inv P N
  contDiff_toFun := (contDiff_cbaY P).prodMk contDiff_snd
  contDiff_invFun := by
    let e : (V N × V N) ≃ₜ (V N × V N) :=
      { toFun := fun z ↦ (cbaY P z.1 z.2, z.2), invFun := fun u ↦ (xOfYThetaDiffeo P u.2 u.1, u.2),
        left_inv := (fun z ↦ by ext <;> simp), right_inv := (fun u ↦ by ext <;> simp),
        continuous_toFun := ((contDiff_cbaY P).prodMk contDiff_snd).continuous,
        continuous_invFun := continuous_jointY_inv P N }
    refine e.contDiff_symm_of_isInvertible_fderiv ((contDiff_cbaY P).prodMk contDiff_snd) fun z ↦ ?_
    have hdiff : DifferentiableAt ℝ (fun p : V N × V N ↦ cbaY P p.1 p.2) z :=
      ((contDiff_cbaY P).differentiable one_ne_zero) z
    refine ⟨fderivProdTriangularRight (gaudinEquiv P z.1 z.2)
      (fderiv ℝ (fun θ' ↦ cbaY P z.1 θ') z.2), ?_⟩
    change _ = fderiv ℝ (fun p : V N × V N ↦ (cbaY P p.1 p.2, p.2)) z
    rw [(hdiff.hasFDerivAt.prodMk hasFDerivAt_snd).fderiv]
    refine ContinuousLinearMap.ext fun ⟨v₁, v₂⟩ ↦ Prod.ext ?_ rfl
    simp [fderivProdTriangularRight,
      TauCeti.fderiv_apply_eq_fderiv_slice_left_add_fderiv_slice_right hdiff, fderiv_cbaY_left]

/-- Joint $C^1$ diffeomorphism $(x, \theta) \mapsto (x, \mathrm{cbaP}(x, \theta))$. -/
def jointPDiffeo (P : BethePotential) (N : ℕ) :
    ContDiffDiffeomorph ℝ 1 (V N × V N) (V N × V N) where
  toFun z := (z.1, cbaP P z.1 z.2); invFun z := (z.1, thetaOfXPDiffeo P z.1 z.2)
  left_inv z := by ext <;> simp
  right_inv z := by ext <;> simp
  continuous_toFun := (contDiff_fst.prodMk (contDiff_cbaP P)).continuous
  continuous_invFun := by exact continuous_jointP_inv P N
  contDiff_toFun := contDiff_fst.prodMk (contDiff_cbaP P)
  contDiff_invFun := by
    let e : (V N × V N) ≃ₜ (V N × V N) :=
      { toFun := fun z ↦ (z.1, cbaP P z.1 z.2), invFun := fun z ↦ (z.1, thetaOfXPDiffeo P z.1 z.2),
        left_inv := (fun z ↦ by ext <;> simp), right_inv := (fun z ↦ by ext <;> simp),
        continuous_toFun := (contDiff_fst.prodMk (contDiff_cbaP P)).continuous,
        continuous_invFun := continuous_jointP_inv P N }
    refine e.contDiff_symm_of_isInvertible_fderiv (contDiff_fst.prodMk (contDiff_cbaP P)) fun z ↦ ?_
    have hdiff : DifferentiableAt ℝ (fun p : V N × V N ↦ cbaP P p.1 p.2) z :=
      ((contDiff_cbaP P).differentiable one_ne_zero) z
    refine ⟨fderivProdTriangularLeft (fderiv ℝ (fun x' ↦ cbaP P x' z.2) z.1)
      (gaudinEquiv P z.1 z.2), ?_⟩
    change _ = fderiv ℝ (fun p : V N × V N ↦ (p.1, cbaP P p.1 p.2)) z
    rw [(hasFDerivAt_fst.prodMk hdiff.hasFDerivAt).fderiv]
    refine ContinuousLinearMap.ext fun ⟨v₁, v₂⟩ ↦ Prod.ext rfl ?_
    simp [fderivProdTriangularLeft,
      TauCeti.fderiv_apply_eq_fderiv_slice_left_add_fderiv_slice_right hdiff, fderiv_cbaP_right]

/-- The scattering map (wave operator) $\omega : (\mathbf{y}, \boldsymbol{\theta}) \mapsto
(\mathbf{x}, \mathbf{p})$ as a global $C^1$ diffeomorphism of $V_N \times V_N$. -/
def scatteringMap (P : BethePotential) (N : ℕ) :
    ContDiffDiffeomorph ℝ 1 (V N × V N) (V N × V N) :=
  (jointYDiffeo P N).symm.trans (jointPDiffeo P N)

theorem scatteringMap_apply (P : BethePotential) (N : ℕ) (y θ : V N) :
    scatteringMap P N (y, θ) = (xOfYThetaDiffeo P θ y, cbaP P (xOfYThetaDiffeo P θ y) θ) := by
  rw [scatteringMap, ContDiffDiffeomorph.trans_apply]; rfl

theorem scatteringMap_symm_apply (P : BethePotential) (N : ℕ) (x p : V N) :
    (scatteringMap P N).symm (x, p) =
      (cbaY P x (thetaOfXPDiffeo P x p), thetaOfXPDiffeo P x p) := by
  rw [scatteringMap, ContDiffDiffeomorph.symm_trans_apply]; rfl

/-- The asymptotic impact-parameter coordinate $\mathbf{y}(\mathbf{x}, \mathbf{p})$. -/
def asymptoticY (P : BethePotential) (z : V N × V N) : V N := ((scatteringMap P N).symm z).1

lemma asymptoticY_def (P : BethePotential) :
    asymptoticY (N := N) P = fun z ↦ ((scatteringMap P N).symm z).1 := by rfl

@[grind =] lemma asymptoticY_apply (P : BethePotential) (z : V N × V N) :
    asymptoticY P z = cbaY P z.1 (thetaOfXPDiffeo P z.1 z.2) := by
  rw [asymptoticY_def]; simpa using congrArg Prod.fst (scatteringMap_symm_apply P N z.1 z.2)

/-- The asymptotic momentum coordinate $\boldsymbol{\theta}(\mathbf{x}, \mathbf{p})$. -/
def asymptoticTheta (P : BethePotential) (z : V N × V N) : V N := ((scatteringMap P N).symm z).2

lemma asymptoticTheta_def (P : BethePotential) :
    asymptoticTheta (N := N) P = fun z ↦ ((scatteringMap P N).symm z).2 := by rfl

@[grind =] lemma asymptoticTheta_apply (P : BethePotential) (z : V N × V N) :
    asymptoticTheta P z = thetaOfXPDiffeo P z.1 z.2 := by
  rw [asymptoticTheta_def]; simpa using congrArg Prod.snd (scatteringMap_symm_apply P N z.1 z.2)

theorem contDiff_asymptoticY (P : BethePotential) : ContDiff ℝ 1 (asymptoticY P (N := N)) :=
  contDiff_fst.comp (scatteringMap P N).contDiff_symm

theorem contDiff_asymptoticTheta (P : BethePotential) :
    ContDiff ℝ 1 (asymptoticTheta P (N := N)) := contDiff_snd.comp (scatteringMap P N).contDiff_symm

@[simp] theorem cbaY_asymptoticTheta (P : BethePotential) (z : V N × V N) :
    cbaY P z.1 (asymptoticTheta P z) = asymptoticY P z := by
  rw [asymptoticTheta_apply, asymptoticY_apply]

@[simp] theorem cbaP_asymptoticTheta (P : BethePotential) (z : V N × V N) :
    cbaP P z.1 (asymptoticTheta P z) = z.2 := by simp [asymptoticTheta_apply]

@[simp] theorem asymptoticY_scatteringMap (P : BethePotential) (u : V N × V N) :
    asymptoticY P (scatteringMap P N u) = u.1 :=
  congrArg Prod.fst ((scatteringMap P N).symm_apply_apply u)

@[simp] theorem asymptoticTheta_scatteringMap (P : BethePotential) (u : V N × V N) :
    asymptoticTheta P (scatteringMap P N u) = u.2 :=
  congrArg Prod.snd ((scatteringMap P N).symm_apply_apply u)

@[simp] theorem scatteringMap_permV (P : BethePotential) (σ : Equiv.Perm (Fin N)) (y θ : V N) :
    scatteringMap P N (permV σ y, permV σ θ) =
      (permV σ (scatteringMap P N (y, θ)).1, permV σ (scatteringMap P N (y, θ)).2) := by
  have hx : xOfYThetaDiffeo P (permV σ θ) (permV σ y) = permV σ (xOfYThetaDiffeo P θ y) :=
    (yOfXThetaDiffeo P (permV σ θ)).injective (by simp)
  ext <;> simp [scatteringMap_apply, hx]

@[simp] theorem asymptoticY_permV (P : BethePotential) (σ : Equiv.Perm (Fin N)) (x p : V N) :
    asymptoticY P (permV σ x, permV σ p) = permV σ (asymptoticY P (x, p)) := by
  have h := scatteringMap_permV P σ (asymptoticY P (x, p)) (asymptoticTheta P (x, p))
  rw [show (asymptoticY P (x, p), asymptoticTheta P (x, p)) = (scatteringMap P N).symm (x, p)
    from rfl, (scatteringMap P N).apply_symm_apply] at h
  rw [← h, asymptoticY_scatteringMap]

@[simp] theorem asymptoticTheta_permV (P : BethePotential) (σ : Equiv.Perm (Fin N)) (x p : V N) :
    asymptoticTheta P (permV σ x, permV σ p) = permV σ (asymptoticTheta P (x, p)) := by
  have h := scatteringMap_permV P σ (asymptoticY P (x, p)) (asymptoticTheta P (x, p))
  rw [show (asymptoticY P (x, p), asymptoticTheta P (x, p)) = (scatteringMap P N).symm (x, p)
    from rfl, (scatteringMap P N).apply_symm_apply] at h
  rw [← h, asymptoticTheta_scatteringMap]

/-- The differential $D\omega(u)$ of the scattering map is a linear symplectomorphism for the
standard symplectic form on $V_N \times V_N$. -/
theorem isSymplectomorphism_fderivEquiv_scatteringMap (P : BethePotential) (u : V N × V N) :
    TauCeti.SymplecticForm.IsSymplectomorphism
      (TauCeti.stdSymplecticForm (V := V N)) (TauCeti.stdSymplecticForm (V := V N))
      (((scatteringMap P N).fderivEquiv le_rfl u).toLinearEquiv) := by
  rw [TauCeti.SymplecticForm.isSymplectomorphism_iff]; intro v₁ v₂
  let x : V N := (scatteringMap P N u).1; let θ : V N := u.2
  let A : V N →L[ℝ] V N := fderiv ℝ (fun x' ↦ cbaP P x' θ) x
  let D : V N →L[ℝ] V N := fderiv ℝ (fun θ' ↦ cbaY P x θ') θ
  have hA_diff : DifferentiableAt ℝ (fun x' ↦ cbaP P x' θ) x :=
    ((contDiff_cbaP P).comp (contDiff_id.prodMk contDiff_const)).differentiable one_ne_zero x
  have hD_diff : DifferentiableAt ℝ (fun θ' ↦ cbaY P x θ') θ :=
    ((contDiff_cbaY P).comp (contDiff_const.prodMk contDiff_id)).differentiable one_ne_zero θ
  have hA_symm : (A : V N →ₗ[ℝ] V N).IsSymmetric :=
    TauCeti.isSymmetric_of_hasFDerivAt_gradient (f := fun x' ↦ generatingPhi P x' θ)
      (Eventually.of_forall fun x' ↦ ((contDiff_generatingPhi P).comp
        (contDiff_id.prodMk contDiff_const)).differentiable (by norm_num) x')
      (by convert hA_diff.hasFDerivAt using 1; funext x'; exact gradient_generatingPhi_left P x' θ)
  have hD_symm : (D : V N →ₗ[ℝ] V N).IsSymmetric :=
    TauCeti.isSymmetric_of_hasFDerivAt_gradient (f := fun θ' ↦ generatingPhi P x θ')
      (Eventually.of_forall fun θ' ↦ ((contDiff_generatingPhi P).comp
        (contDiff_const.prodMk contDiff_id)).differentiable (by norm_num) θ')
      (by convert hD_diff.hasFDerivAt using 1; funext θ'; exact gradient_generatingPhi_right P x θ')
  have hω_diff := ((scatteringMap P N).contDiff.differentiable one_ne_zero) u
  have hfst_fd : HasFDerivAt (fun u' ↦ (scatteringMap P N u').1)
      ((ContinuousLinearMap.fst ℝ (V N) (V N)).comp (fderiv ℝ (scatteringMap P N) u)) u :=
    hasFDerivAt_fst.comp u hω_diff.hasFDerivAt
  have hsnd_fd : HasFDerivAt (fun u' ↦ (scatteringMap P N u').2)
      ((ContinuousLinearMap.snd ℝ (V N) (V N)).comp (fderiv ℝ (scatteringMap P N) u)) u :=
    hasFDerivAt_snd.comp u hω_diff.hasFDerivAt
  have hy_fd : HasFDerivAt (fun u' : V N × V N ↦ cbaY P (scatteringMap P N u').1 u'.2)
      ((gaudinLin P x θ).comp ((ContinuousLinearMap.fst ℝ (V N) (V N)).comp
        (fderiv ℝ (scatteringMap P N) u)) + D.comp (ContinuousLinearMap.snd ℝ (V N) (V N))) u := by
    refine (((contDiff_cbaY P).differentiable one_ne_zero (x, θ)).hasFDerivAt.comp u
      (hfst_fd.prodMk hasFDerivAt_snd)).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, add_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']
    rw [TauCeti.fderiv_apply_eq_fderiv_slice_left_add_fderiv_slice_right
      ((contDiff_cbaY P).differentiable one_ne_zero (x, θ)), fderiv_cbaY_left]
  have hp_fd : HasFDerivAt (fun u' : V N × V N ↦ cbaP P (scatteringMap P N u').1 u'.2)
      (A.comp ((ContinuousLinearMap.fst ℝ (V N) (V N)).comp (fderiv ℝ (scatteringMap P N) u)) +
        (gaudinLin P x θ).comp (ContinuousLinearMap.snd ℝ (V N) (V N))) u := by
    refine (((contDiff_cbaP P).differentiable one_ne_zero (x, θ)).hasFDerivAt.comp u
      (hfst_fd.prodMk hasFDerivAt_snd)).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, add_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']
    rw [TauCeti.fderiv_apply_eq_fderiv_slice_left_add_fderiv_slice_right
      ((contDiff_cbaP P).differentiable one_ne_zero (x, θ)), fderiv_cbaP_right]
  have hy_id : ∀ v : V N × V N, gaudinLin P x θ ((fderiv ℝ (scatteringMap P N) u v).1) +
      D v.2 = v.1 := fun v ↦ by
    have h := congrArg (fun L : V N × V N →L[ℝ] V N ↦ L v) (hy_fd.unique
      (by simpa [show (fun u' : V N × V N ↦ cbaY P (scatteringMap P N u').1 u'.2) =
        fun u' ↦ u'.1 from funext fun ⟨_, _⟩ ↦ by simp [scatteringMap_apply]]
          using hasFDerivAt_fst))
    simp only [add_apply, ContinuousLinearMap.comp_apply] at h
    exact h.trans (by simp [ContinuousLinearMap.coe_fst'])
  have hp_id : ∀ v : V N × V N, (fderiv ℝ (scatteringMap P N) u v).2 =
      A ((fderiv ℝ (scatteringMap P N) u v).1) + gaudinLin P x θ v.2 := fun v ↦ by
    have h := congrArg (fun L : V N × V N →L[ℝ] V N ↦ L v) (hp_fd.unique
      (by simpa [show (fun u' : V N × V N ↦ (scatteringMap P N u').2) =
        fun u' ↦ cbaP P (scatteringMap P N u').1 u'.2 from
          funext fun ⟨_, _⟩ ↦ by simp [scatteringMap_apply]] using hsnd_fd))
    simp only [add_apply, ContinuousLinearMap.comp_apply] at h
    exact (by simp [ContinuousLinearMap.coe_snd'] : (fderiv ℝ (scatteringMap P N) u v).2 =
      ContinuousLinearMap.snd ℝ (V N) (V N) ((fderiv ℝ (scatteringMap P N) u) v)).trans h.symm
  let dx₁ := (fderiv ℝ (scatteringMap P N) u v₁).1; let dx₂ := (fderiv ℝ (scatteringMap P N) u v₂).1
  have h1 : ⟪dx₁, A dx₂⟫_ℝ = ⟪A dx₁, dx₂⟫_ℝ := (hA_symm dx₁ dx₂).symm
  have h2 : ⟪D v₁.2, v₂.2⟫_ℝ = ⟪v₁.2, D v₂.2⟫_ℝ := hD_symm v₁.2 v₂.2
  have h3 : ⟪dx₁, gaudinLin P x θ v₂.2⟫_ℝ = ⟪gaudinLin P x θ dx₁, v₂.2⟫_ℝ :=
    (gaudinLin_isSymmetric P x θ dx₁ v₂.2).symm
  have h4 : ⟪gaudinLin P x θ v₁.2, dx₂⟫_ℝ = ⟪v₁.2, gaudinLin P x θ dx₂⟫_ℝ :=
    gaudinLin_isSymmetric P x θ v₁.2 dx₂
  simp only [ContinuousLinearEquiv.coe_toLinearEquiv, ContDiffDiffeomorph.fderivEquiv_apply,
    TauCeti.stdSymplecticForm_apply, hp_id v₁, hp_id v₂]
  change ⟪dx₁, A dx₂ + gaudinLin P x θ v₂.2⟫_ℝ - ⟪A dx₁ + gaudinLin P x θ v₁.2, dx₂⟫_ℝ =
    ⟪v₁.1, v₂.2⟫_ℝ - ⟪v₁.2, v₂.1⟫_ℝ
  rw [inner_add_right, inner_add_left, h1, h3, h4, eq_sub_of_add_eq (hy_id v₁),
    eq_sub_of_add_eq (hy_id v₂), inner_sub_left, inner_sub_right, h2]; ring

theorem isSymplectomorphism_fderivEquiv_scatteringMap_symm (P : BethePotential) (z : V N × V N) :
    TauCeti.SymplecticForm.IsSymplectomorphism
      (TauCeti.stdSymplecticForm (V := V N)) (TauCeti.stdSymplecticForm (V := V N))
      ((((scatteringMap P N).symm).fderivEquiv le_rfl z).toLinearEquiv) := by
  let u := (scatteringMap P N).symm z
  have h := (isSymplectomorphism_fderivEquiv_scatteringMap P u).symm
  have heq : (((scatteringMap P N).symm).fderivEquiv le_rfl z).toLinearEquiv =
      ((scatteringMap P N).fderivEquiv le_rfl u).toLinearEquiv.symm := by
    refine LinearEquiv.ext fun v ↦ ?_; apply ((scatteringMap P N).fderivEquiv le_rfl u).injective
    have hc := DFunLike.congr_fun ((scatteringMap P N).fderiv_comp_fderiv_symm le_rfl u) v
    have hsym : scatteringMap P N u = z := (scatteringMap P N).apply_symm_apply z
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, hsym] at hc
    simpa [ContDiffDiffeomorph.fderivEquiv_apply] using hc
  rwa [heq]

theorem det_fderivEquiv_scatteringMap (P : BethePotential) (u : V N × V N) :
    LinearMap.det ((((scatteringMap P N).fderivEquiv le_rfl u).toLinearEquiv :
      (V N × V N) →ₗ[ℝ] (V N × V N))) = 1 :=
  (isSymplectomorphism_fderivEquiv_scatteringMap P u).det_eq_one

/-- Pullback formula for canonical Poisson brackets along $\omega^{-1}$. -/
theorem poissonBracket_pullback_eq (P : BethePotential) {F G : V N × V N → ℝ}
    {f₁ f₂ g₁ g₂ : V N × V N → V N} (z : V N × V N)
    (hF : ∀ u, HasFDerivAt F ((innerSL ℝ (f₁ u)).coprod (innerSL ℝ (f₂ u))) u)
    (hG : ∀ u, HasFDerivAt G ((innerSL ℝ (g₁ u)).coprod (innerSL ℝ (g₂ u))) u) :
    (TauCeti.stdSymplecticForm (V := V N)).poissonBracket
        (F ∘ (scatteringMap P N).symm) (G ∘ (scatteringMap P N).symm) z =
      ⟪f₁ ((scatteringMap P N).symm z), g₂ ((scatteringMap P N).symm z)⟫_ℝ -
        ⟪f₂ ((scatteringMap P N).symm z), g₁ ((scatteringMap P N).symm z)⟫_ℝ := by
  set Φ := (scatteringMap P N).symm; set L : (V N × V N) ≃L[ℝ] (V N × V N) := Φ.fderivEquiv le_rfl z
  have hsymp := isSymplectomorphism_fderivEquiv_scatteringMap_symm P z
  have hX (H : V N × V N → ℝ) (hH : Differentiable ℝ H) :
      (TauCeti.stdSymplecticForm (V := V N)).hamiltonianVectorField (H ∘ Φ) z =
        L.symm ((TauCeti.stdSymplecticForm (V := V N)).hamiltonianVectorField H (Φ z)) := by
    symm; rw [TauCeti.SymplecticForm.eq_hamiltonianVectorField_iff]; intro v
    have h1 : TauCeti.stdSymplecticForm
        (L.symm ((TauCeti.stdSymplecticForm (V := V N)).hamiltonianVectorField H (Φ z))) v =
        TauCeti.stdSymplecticForm
          ((TauCeti.stdSymplecticForm (V := V N)).hamiltonianVectorField H (Φ z)) (L v) := by
      simpa only [L, Φ, ContinuousLinearEquiv.coe_toLinearEquiv,
        ContinuousLinearEquiv.apply_symm_apply] using (hsymp.apply (L.symm
          ((TauCeti.stdSymplecticForm (V := V N)).hamiltonianVectorField H (Φ z))) v).symm
    rw [h1, TauCeti.SymplecticForm.apply_hamiltonianVectorField,
      ((hH (Φ z)).hasFDerivAt.comp z ((Φ.differentiable le_rfl z).hasFDerivAt)).fderiv]; rfl
  rw [TauCeti.SymplecticForm.poissonBracket_def,
    hX F (fun u ↦ (hF u).differentiableAt), hX G (fun u ↦ (hG u).differentiableAt)]
  change TauCeti.stdSymplecticForm (L.toLinearEquiv.symm _) (L.toLinearEquiv.symm _) = _
  rw [hsymp.symm.apply ((TauCeti.stdSymplecticForm (V := V N)).hamiltonianVectorField F (Φ z))
      ((TauCeti.stdSymplecticForm (V := V N)).hamiltonianVectorField G (Φ z)),
    ← TauCeti.SymplecticForm.poissonBracket_def,
    TauCeti.stdSymplecticForm_poissonBracket (hF (Φ z)) (hG (Φ z))]

private lemma hasFDerivAt_coord_fst (i : Fin N) (u : V N × V N) :
    HasFDerivAt (fun w : V N × V N ↦ w.1 i)
      ((innerSL ℝ (EuclideanSpace.single i (1 : ℝ))).coprod (innerSL ℝ (0 : V N))) u :=
  ((projV i).comp (ContinuousLinearMap.fst ℝ (V N) (V N))).hasFDerivAt.congr_fderiv
    (ContinuousLinearMap.ext fun ⟨v₁, v₂⟩ ↦ by simp [projV, EuclideanSpace.inner_single_left])

private lemma hasFDerivAt_coord_snd (i : Fin N) (u : V N × V N) :
    HasFDerivAt (fun w : V N × V N ↦ w.2 i)
      ((innerSL ℝ (0 : V N)).coprod (innerSL ℝ (EuclideanSpace.single i (1 : ℝ)))) u :=
  ((projV i).comp (ContinuousLinearMap.snd ℝ (V N) (V N))).hasFDerivAt.congr_fderiv
    (ContinuousLinearMap.ext fun ⟨v₁, v₂⟩ ↦ by simp [projV, EuclideanSpace.inner_single_left])

@[simp] theorem poissonBracket_asymptoticY_asymptoticTheta (P : BethePotential) (i j : Fin N)
    (z : V N × V N) :
    (TauCeti.stdSymplecticForm (V := V N)).poissonBracket
        (fun w ↦ asymptoticY P w i) (fun w ↦ asymptoticTheta P w j) z =
      if i = j then 1 else 0 := by
  rw [asymptoticY_def, asymptoticTheta_def, show (fun w : V N × V N ↦ ((scatteringMap P N).symm w).1
    i) = (fun u : V N × V N ↦ u.1 i) ∘ (scatteringMap P N).symm from rfl,
    show (fun w : V N × V N ↦ ((scatteringMap P N).symm w).2 j) =
      (fun u : V N × V N ↦ u.2 j) ∘ (scatteringMap P N).symm from rfl,
    poissonBracket_pullback_eq P z (hasFDerivAt_coord_fst i) (hasFDerivAt_coord_snd j)]
  simp [EuclideanSpace.inner_single_left, PiLp.single_apply, eq_comm]

@[simp] theorem poissonBracket_asymptoticY_asymptoticY (P : BethePotential) (i j : Fin N)
    (z : V N × V N) :
    (TauCeti.stdSymplecticForm (V := V N)).poissonBracket
        (fun w ↦ asymptoticY P w i) (fun w ↦ asymptoticY P w j) z = 0 := by
  rw [asymptoticY_def, show (fun w : V N × V N ↦ ((scatteringMap P N).symm w).1 i) =
    (fun u : V N × V N ↦ u.1 i) ∘ (scatteringMap P N).symm from rfl,
    show (fun w : V N × V N ↦ ((scatteringMap P N).symm w).1 j) =
      (fun u : V N × V N ↦ u.1 j) ∘ (scatteringMap P N).symm from rfl,
    poissonBracket_pullback_eq P z (hasFDerivAt_coord_fst i) (hasFDerivAt_coord_fst j)]; simp

@[simp] theorem poissonBracket_asymptoticTheta_asymptoticTheta (P : BethePotential) (i j : Fin N)
    (z : V N × V N) :
    (TauCeti.stdSymplecticForm (V := V N)).poissonBracket
        (fun w ↦ asymptoticTheta P w i) (fun w ↦ asymptoticTheta P w j) z = 0 := by
  rw [asymptoticTheta_def, show (fun w : V N × V N ↦ ((scatteringMap P N).symm w).2 i) =
    (fun u : V N × V N ↦ u.2 i) ∘ (scatteringMap P N).symm from rfl,
    show (fun w : V N × V N ↦ ((scatteringMap P N).symm w).2 j) =
      (fun u : V N × V N ↦ u.2 j) ∘ (scatteringMap P N).symm from rfl,
    poissonBracket_pullback_eq P z (hasFDerivAt_coord_snd i) (hasFDerivAt_coord_snd j)]; simp
end DiffeomorphismsAndSymplectic

/-! ### 2. Hamiltonian Dynamics, Uniqueness, and Asymptotic Separation -/

section HamiltonianAndSeparation
variable {N : ℕ}
private abbrev projV' (i : Fin N) : V N →L[ℝ] ℝ := EuclideanSpace.proj i

/-- The free-particle flow $\tau_t(\mathbf{y}, \boldsymbol{\theta}) = (\mathbf{y} +
t\boldsymbol{\theta}, \boldsymbol{\theta})$. -/
def freeFlow (t : ℝ) (u : V N × V N) : V N × V N := (u.1 + t • u.2, u.2)

lemma freeFlow_def (t : ℝ) (u : V N × V N) : freeFlow t u = (u.1 + t • u.2, u.2) := by rfl

@[grind =] lemma freeFlow_apply (t : ℝ) (u : V N × V N) :
    freeFlow t u = (u.1 + t • u.2, u.2) := by rfl

@[simp] lemma freeFlow_zero (u : V N × V N) : freeFlow 0 u = u := by simp [freeFlow_apply]

lemma freeFlow_add (s t : ℝ) (u : V N × V N) : freeFlow (s + t) u = freeFlow s (freeFlow t u) := by
  ext <;> simp [freeFlow_apply, add_smul]; abel

private lemma hasDerivAt_freeFlow (u : V N × V N) (t : ℝ) :
    HasDerivAt (fun s ↦ freeFlow s u) (u.2, 0) t := by
  change HasDerivAt (fun s ↦ (u.1 + s • u.2, u.2)) (u.2, 0) t
  exact ((((hasDerivAt_id t).smul_const u.2).const_add u.1).congr_deriv (by simp)).prodMk
    (hasDerivAt_const t u.2)

/-- Semiclassical Bethe trajectory $(\mathbf{x}(t), \mathbf{p}(t)) = \omega(\tau_t(\mathbf{y},
\boldsymbol{\theta}))$. -/
def trajectory (P : BethePotential) (u : V N × V N) (t : ℝ) : V N × V N :=
  scatteringMap P N (freeFlow t u)

lemma trajectory_def (P : BethePotential) (u : V N × V N) (t : ℝ) :
    trajectory P u t = scatteringMap P N (freeFlow t u) := by rfl

@[simp] lemma trajectory_zero (P : BethePotential) (u : V N × V N) :
    trajectory P u 0 = scatteringMap P N u := by simp [trajectory_def]

theorem contDiff_trajectory (P : BethePotential) (u : V N × V N) :
    ContDiff ℝ 1 (trajectory P u) := (scatteringMap P N).contDiff.comp
  ((contDiff_const.add (contDiff_id.smul contDiff_const)).prodMk contDiff_const)

@[simp] theorem asymptoticY_trajectory (P : BethePotential) (u : V N × V N) (t : ℝ) :
    asymptoticY P (trajectory P u t) = u.1 + t • u.2 := by simp [trajectory_def, freeFlow_apply]

@[simp] theorem asymptoticTheta_trajectory (P : BethePotential) (u : V N × V N) (t : ℝ) :
    asymptoticTheta P (trajectory P u t) = u.2 := by simp [trajectory_def, freeFlow_apply]

@[simp] theorem cbaY_trajectory (P : BethePotential) (u : V N × V N) (t : ℝ) :
    cbaY P (trajectory P u t).1 u.2 = u.1 + t • u.2 := by
  have h := cbaY_asymptoticTheta P (trajectory P u t)
  rwa [asymptoticY_trajectory, asymptoticTheta_trajectory] at h

@[simp] theorem cbaP_trajectory (P : BethePotential) (u : V N × V N) (t : ℝ) :
    cbaP P (trajectory P u t).1 u.2 = (trajectory P u t).2 := by
  have h := cbaP_asymptoticTheta P (trajectory P u t)
  rwa [asymptoticTheta_trajectory] at h

/-- The deformed Hamiltonian $H_\psi(\mathbf{x}, \mathbf{p}) = \frac{1}{2} \sum_{i=1}^N
\theta_i(\mathbf{x}, \mathbf{p})^2$. -/
def hamiltonian (P : BethePotential) (z : V N × V N) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : Fin N, (asymptoticTheta P z i) ^ 2

lemma hamiltonian_def (P : BethePotential) : hamiltonian (N := N) P = fun z ↦
    (1 / 2 : ℝ) * ∑ i : Fin N, (asymptoticTheta P z i) ^ 2 := by rfl

@[grind =] lemma hamiltonian_apply (P : BethePotential) (z : V N × V N) :
    hamiltonian P z = (1 / 2 : ℝ) * ∑ i : Fin N, (asymptoticTheta P z i) ^ 2 := by rfl

theorem contDiff_hamiltonian (P : BethePotential) : ContDiff ℝ 1 (hamiltonian P (N := N)) :=
  contDiff_const.mul
    (ContDiff.sum fun i _ ↦ ((projV' i).contDiff.comp (contDiff_asymptoticTheta P)).pow 2)

@[simp] theorem hamiltonian_permV (P : BethePotential) (σ : Equiv.Perm (Fin N)) (x p : V N) :
    hamiltonian P (permV σ x, permV σ p) = hamiltonian P (x, p) := by
  simp only [hamiltonian_apply, asymptoticTheta_permV, permV_apply]
  congr 1; exact Equiv.sum_comp σ fun i ↦ (asymptoticTheta P (x, p) i) ^ 2

@[simp] theorem hamiltonian_trajectory (P : BethePotential) (u : V N × V N) (t : ℝ) :
    hamiltonian P (trajectory P u t) = (1 / 2 : ℝ) * ∑ i : Fin N, (u.2 i) ^ 2 := by
  rw [hamiltonian_apply, asymptoticTheta_trajectory]

private def freeKinetic (N : ℕ) (u : V N × V N) : ℝ := (1 / 2 : ℝ) * ∑ i : Fin N, (u.2 i) ^ 2

private lemma hamiltonian_eq_freeKinetic_comp (P : BethePotential) :
    hamiltonian P = freeKinetic N ∘ (scatteringMap P N).symm :=
  funext fun z ↦ by
    rw [hamiltonian_apply, Function.comp_apply, freeKinetic, asymptoticTheta_def]

private lemma hasFDerivAt_freeKinetic (u : V N × V N) :
    HasFDerivAt (freeKinetic N) ((innerSL ℝ (0 : V N)).coprod (innerSL ℝ u.2)) u := by
  have hd : HasFDerivAt (freeKinetic N) ((1 / 2 : ℝ) • ∑ i : Fin N, (2 * u.2 i) •
      ((projV' i).comp (ContinuousLinearMap.snd ℝ (V N) (V N)))) u := by
    refine (HasFDerivAt.fun_sum fun i _ ↦ ?_).const_mul (1 / 2 : ℝ)
    simpa [pow_two] using
      ((projV' i).comp (ContinuousLinearMap.snd ℝ (V N) (V N))).hasFDerivAt.pow 2
  refine hd.congr_fderiv (ContinuousLinearMap.ext fun ⟨v₁, v₂⟩ ↦ ?_)
  simp only [smul_apply, sum_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd',
    projV', EuclideanSpace.coe_proj, ContinuousLinearMap.coprod_apply, innerSL_apply_apply,
    inner_zero_left, zero_add, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, smul_eq_mul,
    Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring

theorem hamiltonianVectorField_hamiltonian_scatteringMap (P : BethePotential)
    (u : V N × V N) :
    (TauCeti.stdSymplecticForm (V := V N)).hamiltonianVectorField
        (hamiltonian P) (scatteringMap P N u) = fderiv ℝ (scatteringMap P N) u (u.2, 0) := by
  rw [hamiltonian_eq_freeKinetic_comp P]
  set Φ := (scatteringMap P N).symm
  set L : (V N × V N) ≃L[ℝ] (V N × V N) := Φ.fderivEquiv le_rfl (scatteringMap P N u)
  have hsymp := isSymplectomorphism_fderivEquiv_scatteringMap_symm P (scatteringMap P N u)
  have hLsymm : L.symm (u.2, 0) = (scatteringMap P N).fderivEquiv le_rfl u (u.2, 0) := by
    apply L.injective
    have hc := DFunLike.congr_fun ((scatteringMap P N).fderiv_symm_comp_fderiv le_rfl u) (u.2, 0)
    simpa [L, Φ, ContDiffDiffeomorph.fderivEquiv_apply] using hc.symm
  have hX0 : (TauCeti.stdSymplecticForm (V := V N)).hamiltonianVectorField
      (freeKinetic N) u = (u.2, 0) := by simpa [neg_zero] using
    TauCeti.stdSymplecticForm_hamiltonianVectorField (hasFDerivAt_freeKinetic u)
  symm; rw [TauCeti.SymplecticForm.eq_hamiltonianVectorField_iff]; intro v
  change TauCeti.stdSymplecticForm ((scatteringMap P N).fderivEquiv le_rfl u (u.2, 0)) v = _
  rw [← hLsymm]
  have h1 : TauCeti.stdSymplecticForm (L.symm (u.2, 0)) v =
      TauCeti.stdSymplecticForm (u.2, 0) (L v) := by
    simpa only [L, Φ, ContinuousLinearEquiv.coe_toLinearEquiv,
      ContinuousLinearEquiv.apply_symm_apply] using (hsymp.apply (L.symm (u.2, 0)) v).symm
  rw [h1, ← hX0, TauCeti.SymplecticForm.apply_hamiltonianVectorField,
    ((hasFDerivAt_freeKinetic _).differentiableAt.hasFDerivAt.comp (scatteringMap P N u)
      ((Φ.differentiable le_rfl (scatteringMap P N u)).hasFDerivAt)).fderiv,
    show Φ (scatteringMap P N u) = u from (scatteringMap P N).symm_apply_apply u]; rfl

theorem poissonBracket_asymptoticY_hamiltonian (P : BethePotential) (i : Fin N)
    (z : V N × V N) :
    (TauCeti.stdSymplecticForm (V := V N)).poissonBracket
        (fun w ↦ asymptoticY P w i) (hamiltonian P) z = asymptoticTheta P z i := by
  rw [asymptoticY_def, show (fun w : V N × V N ↦ ((scatteringMap P N).symm w).1 i) =
    (fun u : V N × V N ↦ u.1 i) ∘ (scatteringMap P N).symm from rfl,
    hamiltonian_eq_freeKinetic_comp P,
    poissonBracket_pullback_eq P z (hasFDerivAt_coord_fst i) hasFDerivAt_freeKinetic]
  simp [EuclideanSpace.inner_single_left, asymptoticTheta_def]

theorem poissonBracket_asymptoticTheta_hamiltonian (P : BethePotential) (i : Fin N)
    (z : V N × V N) :
    (TauCeti.stdSymplecticForm (V := V N)).poissonBracket
        (fun w ↦ asymptoticTheta P w i) (hamiltonian P) z = 0 := by
  rw [asymptoticTheta_def, show (fun w : V N × V N ↦ ((scatteringMap P N).symm w).2 i) =
    (fun u : V N × V N ↦ u.2 i) ∘ (scatteringMap P N).symm from rfl,
    hamiltonian_eq_freeKinetic_comp P, poissonBracket_pullback_eq P z
    (hasFDerivAt_coord_snd i) hasFDerivAt_freeKinetic]; simp

/-- The trajectory $t \mapsto \omega(\tau_t(\mathbf{y}, \boldsymbol{\theta}))$ solves
Hamilton's equations for $H_\psi$ on $\mathbb{R}$. -/
theorem hasDerivAt_trajectory_hamiltonianVectorField (P : BethePotential)
    (u : V N × V N) (t : ℝ) :
    HasDerivAt (trajectory P u) ((TauCeti.stdSymplecticForm (V := V N)).hamiltonianVectorField
      (hamiltonian P) (trajectory P u t)) t := by
  rw [trajectory_def, hamiltonianVectorField_hamiltonian_scatteringMap]
  exact ((scatteringMap P N).differentiable le_rfl (freeFlow t u)).hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_freeFlow u t)

/-- Evolution of any $C^1$ observable $F$ along `trajectory P u` via the canonical Poisson
bracket: $\frac{\mathrm{d}}{\mathrm{d}t} F(\mathbf{x}(t), \mathbf{p}(t)) = \{F, H_\psi\}$. -/
theorem hasDerivAt_comp_trajectory_eq_poissonBracket (P : BethePotential) (u : V N × V N)
    (t : ℝ) {F : V N × V N → ℝ} (hF : DifferentiableAt ℝ F (trajectory P u t)) :
    HasDerivAt (fun s ↦ F (trajectory P u s))
      ((TauCeti.stdSymplecticForm (V := V N)).poissonBracket
        F (hamiltonian P) (trajectory P u t)) t := by
  rw [TauCeti.SymplecticForm.poissonBracket_eq_fderiv]
  exact hF.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_trajectory_hamiltonianVectorField P u t)

/-- Coordinate Hamilton equation for particle positions (`Theorem \ref{thsummary}b`):
$\dot{x}_i(t) = \{x_i, H_\psi\}(\mathbf{x}(t), \mathbf{p}(t))$. -/
theorem hasDerivAt_trajectory_fst_eq_poissonBracket (P : BethePotential) (u : V N × V N)
    (t : ℝ) (i : Fin N) :
    HasDerivAt (fun s ↦ (trajectory P u s).1 i)
      ((TauCeti.stdSymplecticForm (V := V N)).poissonBracket
        (fun w ↦ w.1 i) (hamiltonian P) (trajectory P u t)) t :=
  hasDerivAt_comp_trajectory_eq_poissonBracket P u t
    ((projV' i).comp (ContinuousLinearMap.fst ℝ (V N) (V N))).differentiableAt

/-- Coordinate Hamilton equation for particle momenta (`Theorem \ref{thsummary}b`):
$\dot{p}_i(t) = \{p_i, H_\psi\}(\mathbf{x}(t), \mathbf{p}(t))$. -/
theorem hasDerivAt_trajectory_snd_eq_poissonBracket (P : BethePotential) (u : V N × V N)
    (t : ℝ) (i : Fin N) :
    HasDerivAt (fun s ↦ (trajectory P u s).2 i)
      ((TauCeti.stdSymplecticForm (V := V N)).poissonBracket
        (fun w ↦ w.2 i) (hamiltonian P) (trajectory P u t)) t :=
  hasDerivAt_comp_trajectory_eq_poissonBracket P u t
    ((projV' i).comp (ContinuousLinearMap.snd ℝ (V N) (V N))).differentiableAt

private lemma hasDerivAt_fst_of_prod {f : ℝ → V N × V N} {v : V N × V N} {t : ℝ}
    (h : HasDerivAt f v t) : HasDerivAt (fun s ↦ (f s).1) v.1 t := by
  convert hasFDerivAt_fst.comp_hasDerivAt t h <;> rfl

private lemma hasDerivAt_snd_of_prod {f : ℝ → V N × V N} {v : V N × V N} {t : ℝ}
    (h : HasDerivAt f v t) : HasDerivAt (fun s ↦ (f s).2) v.2 t := by
  convert hasFDerivAt_snd.comp_hasDerivAt t h <;> rfl

/-- Uniqueness of everywhere-differentiable solutions to Hamilton's equations for $H_\psi$. -/
theorem eq_trajectory_of_hasDerivAt_hamiltonianVectorField (P : BethePotential)
    (u : V N × V N) {γ : ℝ → V N × V N}
    (hγ : ∀ t, HasDerivAt γ ((TauCeti.stdSymplecticForm (V := V N)).hamiltonianVectorField
      (hamiltonian P) (γ t)) t) (h0 : γ 0 = scatteringMap P N u) : γ = trajectory P u := by
  let η : ℝ → V N × V N := (scatteringMap P N).symm ∘ γ; have hη0 : η 0 = u := by simp [η, h0]
  have hη_deriv : ∀ t, HasDerivAt η ((η t).2, 0) t := fun t ↦ by
    have hcomp := ((scatteringMap P N).symm.differentiable le_rfl (γ t)).hasFDerivAt.comp_hasDerivAt
      t (hγ t)
    have hγt : γ t = scatteringMap P N (η t) := ((scatteringMap P N).apply_symm_apply (γ t)).symm
    have hX := hamiltonianVectorField_hamiltonian_scatteringMap P (η t); rw [← hγt] at hX
    have hc := DFunLike.congr_fun ((scatteringMap P N).fderiv_symm_comp_fderiv le_rfl (η t))
      ((η t).2, 0)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, ← hγt] at hc
    rw [hX] at hcomp; rwa [hc] at hcomp
  have hη2 : ∀ t, (η t).2 = u.2 := fun t ↦ by
    have hd : ∀ s, HasDerivAt (fun r ↦ (η r).2) 0 s := fun s ↦ hasDerivAt_snd_of_prod (hη_deriv s)
    simpa [hη0] using is_const_of_deriv_eq_zero (fun s ↦ (hd s).differentiableAt)
      (fun s ↦ (hd s).deriv) t 0
  have hη1 : ∀ t, (η t).1 = u.1 + t • u.2 := fun t ↦ by
    have hd : ∀ s, HasDerivAt (fun r ↦ (η r).1 - r • u.2) 0 s := fun s ↦
      ((by simpa [hη2 s] using hasDerivAt_fst_of_prod (hη_deriv s) :
        HasDerivAt (fun r ↦ (η r).1) u.2 s).fun_sub
        (by simpa using (hasDerivAt_id s).smul_const u.2)).congr_deriv (sub_self _)
    have hc := is_const_of_deriv_eq_zero (fun s ↦ (hd s).differentiableAt)
      (fun s ↦ (hd s).deriv) t 0
    simp only [zero_smul, sub_zero, hη0] at hc; exact eq_add_of_sub_eq hc
  funext t
  have hηt : (scatteringMap P N).symm (γ t) = freeFlow t u := Prod.ext (hη1 t) (hη2 t)
  rw [← (scatteringMap P N).apply_symm_apply (γ t), hηt, trajectory_def]

/-- The locus $\mathbb{R}^{2N}_{\neq}$ of asymptotic configurations with pairwise distinct
momenta. -/
def distinctMomentumSet (N : ℕ) : Set (V N × V N) :=
  {u : V N × V N | ∀ i j : Fin N, i ≠ j → u.2 i ≠ u.2 j}

@[simp] lemma mem_distinctMomentumSet_iff (u : V N × V N) :
    u ∈ distinctMomentumSet N ↔ ∀ i j : Fin N, i ≠ j → u.2 i ≠ u.2 j := by rfl

theorem isOpen_distinctMomentumSet (N : ℕ) : IsOpen (distinctMomentumSet N) := by
  rw [show distinctMomentumSet N =
    ⋂ p : {p : Fin N × Fin N // p.1 ≠ p.2}, {u : V N × V N | u.2 p.1.1 ≠ u.2 p.1.2} by
      ext u; simp [distinctMomentumSet]]
  exact isOpen_iInter_of_finite fun p ↦ (isClosed_eq ((projV' p.1.1).continuous.comp continuous_snd)
    ((projV' p.1.2).continuous.comp continuous_snd)).isOpen_compl

theorem dense_distinctMomentumSet (N : ℕ) : Dense (distinctMomentumSet N) := by
  let U : {p : Fin N × Fin N // p.1 ≠ p.2} → Set (V N) := fun p ↦ {θ : V N | θ p.1.1 ≠ θ p.1.2}
  have hU_open : ∀ p, IsOpen (U p) := fun p ↦
    (isClosed_eq (projV' p.1.1).continuous (projV' p.1.2).continuous).isOpen_compl
  have hU_dense : ∀ p, Dense (U p) := fun p ↦ by
    rw [Metric.dense_iff]; intro θ r hr
    by_cases hne : θ p.1.1 ≠ θ p.1.2
    · exact ⟨θ, Metric.mem_ball_self hr, hne⟩
    · refine ⟨θ + (r / 2) • EuclideanSpace.single p.1.1 1, ?_, ?_⟩
      · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg (by positivity), PiLp.norm_single, norm_one, mul_one]; linarith
      · push Not at hne; intro heq; change (θ + _) p.1.1 = (θ + _) p.1.2 at heq
        simp [p.2.symm] at heq; linarith
  have hS : ∀ s : Finset {p : Fin N × Fin N // p.1 ≠ p.2},
      IsOpen (⋂ p ∈ s, U p) ∧ Dense (⋂ p ∈ s, U p) := fun s ↦ by
    classical
    induction s using Finset.induction_on with
    | empty => simp [isOpen_univ, dense_univ]
    | insert a s _ ih =>
      rw [Finset.set_biInter_insert]
      exact ⟨(hU_open a).inter ih.1, (hU_dense a).inter_of_isOpen_left ih.2 (hU_open a)⟩
  rw [show distinctMomentumSet N = Set.univ ×ˢ (⋂ p, U p) from
    by ext u; simp [distinctMomentumSet, U]]
  exact dense_univ.prod (by simpa using (hS Finset.univ).2)

/-- Upper bound $m(\theta) = \max(|\psi_\theta^+(\theta)|, |\psi_\theta^-(\theta)|)$. -/
def partialThetaBound (P : BethePotential) (θ : ℝ) : ℝ :=
  max |partialThetaPos P θ| |partialThetaNeg P θ|

lemma abs_partialTheta_le (P : BethePotential) (x θ : ℝ) :
    |partialTheta P x θ| ≤ partialThetaBound P θ := by
  have h1 := partialThetaNeg_le_partialTheta P x θ; have h2 := partialTheta_le_partialThetaPos P x θ
  rw [partialThetaBound, abs_le]; constructor <;> linarith [le_max_left |partialThetaPos P θ|
    |partialThetaNeg P θ|, le_max_right |partialThetaPos P θ| |partialThetaNeg P θ|,
    neg_abs_le (partialThetaNeg P θ), le_abs_self (partialThetaPos P θ)]

/-- Sum of two-body shift bounds $M_i(\boldsymbol{\theta}) = \sum_{j \neq i} m(\theta_i -
\theta_j)$. -/
def sumPartialThetaBound (P : BethePotential) (θ : V N) (i : Fin N) : ℝ :=
  ∑ j ∈ Finset.univ.erase i, partialThetaBound P (θ i - θ j)

theorem abs_y_sub_x_add_t_theta_le (P : BethePotential) (u : V N × V N) (t : ℝ) (i : Fin N) :
    |u.1 i - (trajectory P u t).1 i + t * u.2 i| ≤ sumPartialThetaBound P u.2 i := by
  have h := congrArg (fun v : V N ↦ v i) (cbaY_trajectory P u t)
  simp only [cbaY_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h
  rw [show u.1 i - (trajectory P u t).1 i + t * u.2 i = ∑ j ∈ Finset.univ.erase i,
    partialTheta P ((trajectory P u t).1 i - (trajectory P u t).1 j) (u.2 i - u.2 j) by linarith]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun j _ ↦ abs_partialTheta_le P _ _)

/-- Explicit asymptotic separation time $T > 0$ for $(\mathbf{y}, \boldsymbol{\theta}) \in
\mathbb{R}^{2N}_{\neq}$. -/
def separationTime (P : BethePotential) (u : V N × V N) : ℝ :=
  (insert (1 : ℝ) (Finset.univ.image fun p : Fin N × Fin N ↦
    if p.1 = p.2 then 0 else (|u.1 p.1 - u.1 p.2| + sumPartialThetaBound P u.2 p.1 +
      sumPartialThetaBound P u.2 p.2 + P.ε) / |u.2 p.1 - u.2 p.2|)).max'
    (Finset.insert_nonempty _ _)

theorem separationTime_pos (P : BethePotential) (u : V N × V N) : 0 < separationTime P u :=
  lt_of_lt_of_le one_pos (Finset.le_max' _ _ (Finset.mem_insert_self _ _))

/-- Asymptotic directional evaluation $\psi_\theta^{\mathrm{sgn}(s)}(\theta)$. -/
def partialThetaSign (P : BethePotential) (s θ : ℝ) : ℝ :=
  if 0 < s then partialThetaPos P θ else partialThetaNeg P θ

lemma partialThetaSign_def (P : BethePotential) (s θ : ℝ) :
    partialThetaSign P s θ = if 0 < s then partialThetaPos P θ else partialThetaNeg P θ := by rfl

private lemma separation_error_le (P : BethePotential) {u : V N × V N}
    (hu : u ∈ distinctMomentumSet N) {t : ℝ} (ht : separationTime P u ≤ |t|)
    {i j : Fin N} (hij : i ≠ j) :
    |(trajectory P u t).1 i - (trajectory P u t).1 j - (u.2 i - u.2 j) * t| ≤
        |u.1 i - u.1 j| + sumPartialThetaBound P u.2 i + sumPartialThetaBound P u.2 j ∧
      |u.1 i - u.1 j| + sumPartialThetaBound P u.2 i + sumPartialThetaBound P u.2 j + P.ε ≤
        |(u.2 i - u.2 j) * t| := by
  have hle : (|u.1 i - u.1 j| + sumPartialThetaBound P u.2 i +
      sumPartialThetaBound P u.2 j + P.ε) / |u.2 i - u.2 j| ≤ separationTime P u :=
    Finset.le_max' _ _ (Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨(i, j),
      Finset.mem_univ _, by simp [hij]⟩))
  have hbound : |u.1 i - u.1 j| + sumPartialThetaBound P u.2 i +
      sumPartialThetaBound P u.2 j + P.ε ≤ |(u.2 i - u.2 j) * t| := by
    have hdiv := (div_le_iff₀ (abs_pos.2 (sub_ne_zero.2 (mem_distinctMomentumSet_iff u |>.1 hu i j
      hij)))).1 (hle.trans ht)
    rwa [mul_comm |t|, ← abs_mul] at hdiv
  have hi := abs_y_sub_x_add_t_theta_le P u t i; have hj := abs_y_sub_x_add_t_theta_le P u t j
  rw [show (trajectory P u t).1 i - (trajectory P u t).1 j - (u.2 i - u.2 j) * t =
    (u.1 i - u.1 j) - ((u.1 i - (trajectory P u t).1 i + t * u.2 i) -
      (u.1 j - (trajectory P u t).1 j + t * u.2 j)) by ring]
  exact ⟨by linarith [abs_sub (u.1 i - u.1 j) ((u.1 i - (trajectory P u t).1 i + t * u.2 i) -
    (u.1 j - (trajectory P u t).1 j + t * u.2 j)), abs_sub (u.1 i - (trajectory P u t).1 i +
      t * u.2 i) (u.1 j - (trajectory P u t).1 j + t * u.2 j)], hbound⟩

theorem abs_sub_ge_eps_of_separationTime (P : BethePotential) {u : V N × V N}
    (hu : u ∈ distinctMomentumSet N) {t : ℝ} (ht : separationTime P u ≤ |t|)
    {i j : Fin N} (hij : i ≠ j) : P.ε ≤ |(trajectory P u t).1 i - (trajectory P u t).1 j| := by
  obtain ⟨herr, hbound⟩ := separation_error_le P hu ht hij
  set d := (trajectory P u t).1 i - (trajectory P u t).1 j - (u.2 i - u.2 j) * t
  have htri : |(u.2 i - u.2 j) * t| - |d| ≤ |(u.2 i - u.2 j) * t + d| := by
    simpa [abs_neg, sub_neg_eq_add] using abs_sub_abs_le_abs_sub ((u.2 i - u.2 j) * t) (-d)
  rw [show (u.2 i - u.2 j) * t + d = (trajectory P u t).1 i - (trajectory P u t).1 j by
    dsimp [d]; ring] at htri; linarith

theorem sign_sub_eq_of_separationTime (P : BethePotential) {u : V N × V N}
    (hu : u ∈ distinctMomentumSet N) {t : ℝ} (ht : separationTime P u ≤ |t|)
    {i j : Fin N} (hij : i ≠ j) :
    Real.sign ((trajectory P u t).1 i - (trajectory P u t).1 j) =
      Real.sign ((u.2 i - u.2 j) * t) := by
  obtain ⟨herr, hbound⟩ := separation_error_le P hu ht hij
  have ht0 : t ≠ 0 := fun h0 ↦ by rw [h0, abs_zero] at ht; linarith [separationTime_pos P u]
  have herr' := abs_le.1 herr
  have hne := (mem_distinctMomentumSet_iff u).1 hu i j hij
  rcases lt_or_gt_of_ne (mul_ne_zero (sub_ne_zero.2 hne) ht0) with hneg | hpos
  · rw [abs_of_neg hneg] at hbound
    rw [Real.sign_of_neg (by linarith [P.ε_pos]), Real.sign_of_neg hneg]
  · rw [abs_of_pos hpos] at hbound
    rw [Real.sign_of_pos (by linarith [P.ε_pos]), Real.sign_of_pos hpos]

theorem trajectory_snd_eq_of_separationTime (P : BethePotential) {u : V N × V N}
    (hu : u ∈ distinctMomentumSet N) {t : ℝ} (ht : separationTime P u ≤ |t|) :
    (trajectory P u t).2 = u.2 := by
  rw [← cbaP_trajectory P u t]; ext i
  rw [cbaP_apply, Finset.sum_eq_zero (fun j hj ↦ partialX_eq_zero_of_abs_ge P _
    (abs_sub_ge_eps_of_separationTime P hu ht (Finset.ne_of_mem_erase hj).symm)), add_zero]

theorem trajectory_fst_eq_of_separationTime (P : BethePotential) {u : V N × V N}
    (hu : u ∈ distinctMomentumSet N) {t : ℝ} (ht : separationTime P u ≤ |t|) (i : Fin N) :
    (trajectory P u t).1 i = u.1 i + u.2 i * t - ∑ j ∈ Finset.univ.erase i,
      partialThetaSign P ((u.2 i - u.2 j) * t) (u.2 i - u.2 j) := by
  have h := congrArg (fun v : V N ↦ v i) (cbaY_trajectory P u t)
  simp only [cbaY_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h
  have hsum : ∑ j ∈ Finset.univ.erase i,
      partialTheta P ((trajectory P u t).1 i - (trajectory P u t).1 j) (u.2 i - u.2 j) =
      ∑ j ∈ Finset.univ.erase i, partialThetaSign P ((u.2 i - u.2 j) * t) (u.2 i - u.2 j) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hij := (Finset.ne_of_mem_erase hj).symm
    have habs := abs_sub_ge_eps_of_separationTime P hu ht hij
    have hsgn := sign_sub_eq_of_separationTime P hu ht hij
    have ht0 : t ≠ 0 := fun h0 ↦ by rw [h0, abs_zero] at ht; linarith [separationTime_pos P u]
    have hne := (mem_distinctMomentumSet_iff u).1 hu i j hij
    rcases lt_or_gt_of_ne (mul_ne_zero (sub_ne_zero.2 hne) ht0) with hneg | hpos
    · have hlt0 : (trajectory P u t).1 i - (trajectory P u t).1 j < 0 := by
        by_contra hge; rw [Real.sign_of_neg hneg] at hsgn
        simp only [Real.sign] at hsgn; split_ifs at hsgn <;> linarith
      rw [partialTheta_eq_neg P _ (by rw [abs_of_neg hlt0] at habs; linarith)]
      simp [partialThetaSign, not_lt.2 hneg.le]
    · have hgt0 : 0 < (trajectory P u t).1 i - (trajectory P u t).1 j := by
        by_contra hle; rw [Real.sign_of_pos hpos] at hsgn
        simp only [Real.sign] at hsgn; split_ifs at hsgn <;> linarith
      rw [partialTheta_eq_pos P _ (by rwa [abs_of_pos hgt0] at habs)]; simp [partialThetaSign, hpos]
  rw [hsum] at h; linarith

/-- Asymptotic trajectory formula (`\eqref{xipiasymp}`) for `|t| ≥ separationTime P (y, θ)`
and any `X ≥ P.ε` when `(y, θ) ∈ distinctMomentumSet N`. -/
theorem trajectory_eq_asymptotic_of_separationTime (P : BethePotential)
    {y θ : V N} (hu : (y, θ) ∈ distinctMomentumSet N)
    {t : ℝ} (ht : separationTime P (y, θ) ≤ |t|) {X : ℝ} (hX : P.ε ≤ X) (i : Fin N) :
    (trajectory P (y, θ) t).1 i = y i + θ i * t -
      ∑ j ∈ Finset.univ.erase i,
        partialTheta P (Real.sign ((θ i - θ j) * t) * X) (θ i - θ j) ∧
    (trajectory P (y, θ) t).2 i = θ i +
      ∑ j ∈ Finset.univ.erase i,
        partialX P (Real.sign ((θ i - θ j) * t) * X) (θ i - θ j) := by
  have ht0 : t ≠ 0 := fun h0 ↦ by rw [h0, abs_zero] at ht; linarith [separationTime_pos P (y, θ)]
  have hne_mul : ∀ j ∈ Finset.univ.erase i, (θ i - θ j) * t ≠ 0 := fun j hj ↦
    mul_ne_zero (sub_ne_zero.2 ((mem_distinctMomentumSet_iff (y, θ)).1 hu i j
      (Finset.ne_of_mem_erase hj).symm)) ht0
  refine ⟨?_, ?_⟩
  · rw [trajectory_fst_eq_of_separationTime P hu ht i]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rcases lt_or_gt_of_ne (hne_mul j hj) with hneg | hpos
    · rw [Real.sign_of_neg hneg, neg_one_mul, partialTheta_eq_neg P _ (by linarith)]
      simp [partialThetaSign, not_lt.2 hneg.le]
    · rw [Real.sign_of_pos hpos, one_mul, partialTheta_eq_pos P _ hX]
      simp [partialThetaSign, hpos]
  · rw [congrArg (fun v : V N ↦ v i) (trajectory_snd_eq_of_separationTime P hu ht),
      Finset.sum_eq_zero, add_zero]
    intro j hj
    refine partialX_eq_zero_of_abs_ge P (θ i - θ j) ?_
    rcases lt_or_gt_of_ne (hne_mul j hj) with hneg | hpos
    · rw [Real.sign_of_neg hneg, neg_one_mul, abs_neg]
      exact hX.trans (le_abs_self X)
    · rw [Real.sign_of_pos hpos, one_mul]
      exact hX.trans (le_abs_self X)

theorem hasDerivAt_trajectory_of_separationTime (P : BethePotential) {u : V N × V N}
    (hu : u ∈ distinctMomentumSet N) {t : ℝ} (ht : separationTime P u ≤ |t|) :
    HasDerivAt (trajectory P u) (u.2, 0) t := by
  have hfree : HasDerivAt (trajectory P u)
      (fderiv ℝ (scatteringMap P N) (freeFlow t u) (u.2, 0)) t :=
    ((scatteringMap P N).differentiable le_rfl (freeFlow t u)).hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_freeFlow u t)
  set x := (trajectory P u t).1; set v := fderiv ℝ (scatteringMap P N) (freeFlow t u) (u.2, 0)
  have hgaudin : gaudinLin P x u.2 = ContinuousLinearMap.id ℝ (V N) := by
    ext w i; rw [gaudinLin_apply, ContinuousLinearMap.id_apply, Finset.sum_eq_zero fun j hj ↦ by
      rw [mixedDeriv_eq_zero_of_abs_ge P _ (abs_sub_ge_eps_of_separationTime P hu ht
        (Finset.ne_of_mem_erase hj).symm), zero_mul], add_zero]
  have hfst_d := hasDerivAt_fst_of_prod hfree; have hsnd_d := hasDerivAt_snd_of_prod hfree
  have hv1 : v.1 = u.2 := by
    have hy_comp :
        HasDerivAt (fun s ↦ cbaY P (trajectory P u s).1 u.2) (gaudinLin P x u.2 v.1) t := by
      convert (hasFDerivAt_cbaY_left P x u.2).comp_hasDerivAt t hfst_d; rfl
    have heq := hy_comp.unique (by simpa [show (fun s ↦ cbaY P (trajectory P u s).1 u.2) =
      fun s ↦ u.1 + s • u.2 from funext fun s ↦ cbaY_trajectory P u s] using
      (by simpa using ((hasDerivAt_id t).smul_const u.2).const_add u.1 :
        HasDerivAt (fun s : ℝ ↦ u.1 + s • u.2) u.2 t))
    rwa [hgaudin, ContinuousLinearMap.id_apply] at heq
  have hpi : HasFDerivAt (fun x' i ↦ cbaP P x' u.2 i) (ContinuousLinearMap.pi fun i ↦
      (0 : V N →L[ℝ] ℝ) + ∑ j ∈ Finset.univ.erase i, (0 : ℝ) • (projV' i - projV' j)) x := by
    rw [hasFDerivAt_pi]; intro i
    have hd2 := HasFDerivAt.fun_sum (𝕜 := ℝ) (u := Finset.univ.erase i)
      fun j (hj : j ∈ Finset.univ.erase i) ↦ by
        have hda := ((contDiff_partialX_left P (u.2 i - u.2 j)).differentiable
          one_ne_zero (x i - x j)).hasDerivAt
        rw [partialX_deriv_eq_zero_of_abs_ge P _
          (abs_sub_ge_eps_of_separationTime P hu ht (Finset.ne_of_mem_erase hj).symm)] at hda
        exact hda.comp_hasFDerivAt x ((projV' i).hasFDerivAt.fun_sub (projV' j).hasFDerivAt)
    simpa [cbaP_apply] using (hasFDerivAt_const (u.2 i) x).fun_add hd2
  have hv2 : v.2 = 0 := by
    have hd1 := (((EuclideanSpace.equiv (Fin N) ℝ).symm.hasFDerivAt.comp x hpi).comp_hasDerivAt t
      hfst_d).deriv
    rw [show ((⇑(EuclideanSpace.equiv (Fin N) ℝ).symm ∘ fun x' i ↦ (cbaP P x' u.2).ofLp i) ∘
        fun s ↦ (trajectory P u s).1) = fun s ↦ (trajectory P u s).2 from
      funext fun s ↦ cbaP_trajectory P u s] at hd1
    exact hsnd_d.deriv.symm.trans (hd1.trans (by ext i; simp))
  rw [show v = (u.2, 0) from Prod.ext hv1 hv2] at hfree; exact hfree

/-- Complete trajectories and asymptotic linearity theorem for semiclassical Bethe systems:
$\omega$ is a global $C^1$ diffeomorphism of $V_N \times V_N$, the coordinate slices
$\mathbf{y} \mapsto \mathbf{x}$ and $\mathbf{p} \mapsto \boldsymbol{\theta}$ are global $C^1$
diffeomorphisms of $V_N$, trajectories exist uniquely in $C^1(\mathbb{R})$ solving the coordinate
relations, and for $(\mathbf{y}, \boldsymbol{\theta}) \in \mathbb{R}^{2N}_{\neq}$ they become
exact straight lines with constant momenta $\boldsymbol{\theta}$ for $|t| \ge T$. -/
theorem trajectories_full (P : BethePotential) (N : ℕ) :
    IsContDiffDiffeomorph ℝ 1 (scatteringMap P N : V N × V N → V N × V N) ∧
      (∀ θ : V N, IsContDiffDiffeomorph ℝ 1 (xOfYThetaDiffeo P θ : V N → V N)) ∧
      (∀ x : V N, IsContDiffDiffeomorph ℝ 1 (thetaOfXPDiffeo P x : V N → V N)) ∧
      (∀ u : V N × V N, ContDiff ℝ 1 (trajectory P u) ∧
        (∀ t : ℝ, cbaY P (trajectory P u t).1 u.2 = u.1 + t • u.2 ∧
          cbaP P (trajectory P u t).1 u.2 = (trajectory P u t).2) ∧
        ∀ γ : ℝ → V N × V N,
          (∀ t, cbaY P (γ t).1 u.2 = u.1 + t • u.2 ∧ cbaP P (γ t).1 u.2 = (γ t).2) →
          γ = trajectory P u) ∧
      ∀ u ∈ distinctMomentumSet N, ∃ T > 0, ∀ t : ℝ, T ≤ |t| →
        (trajectory P u t).2 = u.2 ∧ HasDerivAt (trajectory P u) (u.2, 0) t ∧
        ∀ i : Fin N, (trajectory P u t).1 i = u.1 i + u.2 i * t - ∑ j ∈ Finset.univ.erase i,
          partialThetaSign P ((u.2 i - u.2 j) * t) (u.2 i - u.2 j) := by
  refine ⟨(scatteringMap P N).isContDiffDiffeomorph,
    fun θ ↦ (xOfYThetaDiffeo P θ).isContDiffDiffeomorph,
    fun x ↦ (thetaOfXPDiffeo P x).isContDiffDiffeomorph,
    fun u ↦ ⟨contDiff_trajectory P u, fun t ↦ ⟨cbaY_trajectory P u t, cbaP_trajectory P u t⟩,
      fun γ hγ ↦ funext fun t ↦ ?_⟩,
    fun u hu ↦ ⟨separationTime P u, separationTime_pos P u, fun t ht ↦
      ⟨trajectory_snd_eq_of_separationTime P hu ht,
        hasDerivAt_trajectory_of_separationTime P hu ht,
        trajectory_fst_eq_of_separationTime P hu ht⟩⟩⟩
  have hx : (γ t).1 = xOfYThetaDiffeo P u.2 (u.1 + t • u.2) := by
    rw [← (hγ t).1, xOfYThetaDiffeo_cbaY]
  have hp : (γ t).2 = cbaP P (xOfYThetaDiffeo P u.2 (u.1 + t • u.2)) u.2 := by
    rw [← hx, (hγ t).2]
  exact Prod.ext (hx.trans (by simp [trajectory_def, freeFlow_apply, scatteringMap_apply]))
    (hp.trans (by simp [trajectory_def, freeFlow_apply, scatteringMap_apply]))

end HamiltonianAndSeparation
end Papers.arxiv_2312_14855
