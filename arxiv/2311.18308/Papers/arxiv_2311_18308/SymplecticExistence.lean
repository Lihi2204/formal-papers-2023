module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yongqian Han, "Symplectic Representation
   and Turbulent Global Solutions of Incompressible Navier-Stokes Equations in $\R^3$",
   arXiv:2311.18308 (arXiv:2311.18308v1), https://arxiv.org/abs/2311.18308. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_18308.SymplecticRep

import PaperLib.Analysis.PDE.LinearizedConvection
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.PDE.FundamentalSolution.Planar.DistributionalLaplacian
import TauCeti.Analysis.PDE.FundamentalSolution.Planar.Holder
import TauCeti.Analysis.PDE.FundamentalSolution.Planar.Potential

/-!
# Physical-Space $(1,2)$-Symplectic Existence for Compactly Supported Divergence-Free Fields

Complements `SymplecticRep` (`arXiv:2311.18308v1`, Section 1, lines 130–165) under standard Lean
axioms by proving global physical-space existence of smooth $(1,2)$-symplectic potentials
$(\varphi, \psi) \in C^\infty(\mathbb{R}^3) \times C^\infty(\mathbb{R}^3)$ along the axis
$A = e_3$ for any smooth compactly supported divergence-free vector field
$u \in C^\infty_c(\mathbb{R}^3; \mathbb{R}^3)$.

Specifically, the vertical component $u_2$ is realized by solving the 2D horizontal Poisson
equation $-\Delta_{x_0, x_1} \psi(x_0, x_1, x_2) = u_2(x_0, x_1, x_2)$ via the planar Newtonian
potential `TauCeti.planarNewtonianKernel` on each horizontal slice $x_2 \in \mathbb{R}$, and the
remaining purely horizontal divergence-free field $w = u - \{(e_3 \times \nabla) \times
\nabla\}\psi$ is realized as $\{e_3 \times \nabla\}\varphi$ via a horizontal path integral
$\varphi(x_0, x_1, x_2) = \int_0^{x_0} w_1(s, x_1, x_2)\,ds - \int_0^{x_1} w_0(0, s, x_2)\,ds$.

## Main declarations

* `Papers.arxiv_2311_18308.exists_symplecticRep12_of_divFree_hasCompactSupport`: physical-space
  existence of $A \neq 0$ and $\varphi, \psi \in C^\infty(\mathbb{R}^3)$ satisfying
  $u = \{A \times \nabla\}\varphi + \{(A \times \nabla) \times \nabla\}\psi$ for any
  divergence-free $u \in C^\infty_c(\mathbb{R}^3; \mathbb{R}^3)$.

## Source correspondence

* Section 1 (`main.tex`, `arXiv:2311.18308v1`, lines 130–165):
  * Equation (1.4) (`Sym-Rep-12`): `exists_symplecticRep12_of_divFree_hasCompactSupport` gives a
    rigorous physical-space existence theorem on $C^\infty_c(\mathbb{R}^3; \mathbb{R}^3)$ avoiding
    the polar-axis $L^1$ Fourier obstruction.

## Formalization Notes

* While Section 1 motivates the $(1,2)$-symplectic representation via the Fourier-space moving
  frame $\{A \times \xi, (A \times \xi) \times \xi\}$, the moving frame degenerates along the
  polar axis $\xi \parallel A$ (`SymplecticRep.not_movingFrame_basis_at_pole`), obstructing
  globally integrable potentials for general $W^{1,1}$ fields. Passing to the planar Newtonian
  potential in physical space yields smooth (though non-integrable) global potentials
  $(\varphi, \psi) \in C^\infty(\mathbb{R}^3)$ for every divergence-free
  $u \in C^\infty_c(\mathbb{R}^3; \mathbb{R}^3)$.
-/

public section

noncomputable section

namespace Papers.arxiv_2311_18308

open EuclideanSpace Filter InnerProductSpace Laplacian MeasureTheory Metric PaperLib.Analysis.PDE
  Set TauCeti TauCeti.PDE
open IncompressibleNavierStokes (Vec3)
open scoped ContDiff Convolution Topology

private lemma contDiff_partialDeriv_vec3_inf {f : Vec3 → ℝ}
    (hf : ContDiff ℝ ∞ f) (i : Fin 3) :
    ContDiff ℝ ∞ (partialDeriv i f) := by
  have hfn : partialDeriv i f = fun x ↦ fderiv ℝ f x (EuclideanSpace.single i 1) :=
    funext fun x ↦ partialDeriv_apply i f x
  rw [hfn]
  have hm : (∞ : WithTop ℕ∞) + 1 ≤ ∞ := by simp
  exact (hf.fderiv_right hm).clm_apply contDiff_const

private lemma contDiff_symplecticOp2_inf (A : Vec3) {ψ : Vec3 → ℝ} (hψ : ContDiff ℝ ∞ ψ) :
    ContDiff ℝ ∞ (symplecticOp2 A ψ) := by
  refine (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 ↦ ℝ).symm.contDiff.comp
    (contDiff_pi.mpr fun i ↦ ?_)
  have hp2 : ∀ j k : Fin 3, ContDiff ℝ ∞ (partialDeriv j (partialDeriv k ψ)) := fun j k ↦
    contDiff_partialDeriv_vec3_inf (contDiff_partialDeriv_vec3_inf hψ k) j
  fin_cases i <;> exact ((contDiff_const.mul (hp2 _ _)).sub
    (contDiff_const.mul (hp2 _ _))).sub
    ((contDiff_const.mul (hp2 _ _)).sub (contDiff_const.mul (hp2 _ _)))

private def sliceToVec3CLM : ℝ × ℂ →L[ℝ] Vec3 where
  toFun p := WithLp.toLp 2 ![p.2.re, p.2.im, p.1]
  map_add' p q := by ext i; fin_cases i <;> simp
  map_smul' c p := by ext i; fin_cases i <;> simp
  cont := by
    refine (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 ↦ ℝ).symm.continuous.comp ?_
    refine continuous_pi fun i ↦ ?_
    fin_cases i
    · exact Complex.continuous_re.comp continuous_snd
    · exact Complex.continuous_im.comp continuous_snd
    · exact continuous_fst

private lemma sliceToVec3CLM_apply (p : ℝ × ℂ) :
    sliceToVec3CLM p = WithLp.toLp 2 ![p.2.re, p.2.im, p.1] := by rfl

private def vec3ToSliceCLM : Vec3 →L[ℝ] ℝ × ℂ where
  toFun x := (x 2, ⟨x 0, x 1⟩)
  map_add' x y := by
    apply Prod.ext
    · simp
    · apply Complex.ext <;> simp
  map_smul' c x := by
    apply Prod.ext
    · simp
    · apply Complex.ext <;> simp
  cont := by
    refine (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.prodMk ?_
    have heq : (fun x : Vec3 ↦ (⟨x 0, x 1⟩ : ℂ)) =
        fun x ↦ Complex.equivRealProdCLM.symm (x 0, x 1) := funext fun x ↦ by
      apply Complex.ext <;> simp [Complex.equivRealProdCLM_symm_apply]
    rw [heq]
    exact Complex.equivRealProdCLM.symm.continuous.comp
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.prodMk
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous)

private lemma sliceToVec3CLM_apply_vec3 (x : Vec3) :
    sliceToVec3CLM (x 2, ⟨x 0, x 1⟩) = x := by
  ext i; fin_cases i <;> rfl

private lemma norm_complex_le_sliceToVec3CLM (z₃ : ℝ) (w : ℂ) :
    ‖w‖ ≤ ‖sliceToVec3CLM (z₃, w)‖ := by
  rw [← sq_le_sq₀ (norm_nonneg w) (norm_nonneg _), ← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply, ← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_three]
  rw [sliceToVec3CLM_apply]
  simp only [RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two]
  nlinarith [sq_nonneg z₃]

private def u₂Slice (u : Vec3 → Vec3) (z₃ : ℝ) (w : ℂ) : ℝ :=
  u (sliceToVec3CLM (z₃, w)) 2

private lemma u₂Slice_eq_zero_of_notMem_closedBall {u : Vec3 → Vec3} {R : ℝ}
    (hball : tsupport u ⊆ closedBall (0 : Vec3) R) (z₃ : ℝ) {w : ℂ}
    (hw : w ∉ closedBall (0 : ℂ) R) :
    u₂Slice u z₃ w = 0 := by
  rw [mem_closedBall_zero_iff, not_le] at hw
  have hnorm : R < ‖sliceToVec3CLM (z₃, w)‖ := hw.trans_le (norm_complex_le_sliceToVec3CLM z₃ w)
  have hnot : sliceToVec3CLM (z₃, w) ∉ tsupport u := fun hmem ↦ by
    have hb := mem_closedBall_zero_iff.mp (hball hmem)
    linarith
  have hzero : u (sliceToVec3CLM (z₃, w)) = 0 := image_eq_zero_of_notMem_tsupport hnot
  simp [u₂Slice, hzero]

private lemma hasFDerivAt_sliceToVec3 (z₃ : ℝ) (w : ℂ) :
    HasFDerivAt (fun y : ℂ ↦ sliceToVec3CLM (z₃, y))
      (sliceToVec3CLM.comp (ContinuousLinearMap.inr ℝ ℝ ℂ)) w := by
  have h : (fun y : ℂ ↦ sliceToVec3CLM (z₃, y)) =
      fun y ↦ sliceToVec3CLM (z₃, 0) +
        (sliceToVec3CLM.comp (ContinuousLinearMap.inr ℝ ℝ ℂ)) y := by
    ext y i
    simp only [sliceToVec3CLM_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
      PiLp.add_apply, PiLp.toLp_apply]
    fin_cases i <;> simp
  rw [h]
  exact (sliceToVec3CLM.comp (ContinuousLinearMap.inr ℝ ℝ ℂ)).hasFDerivAt.const_add
    (sliceToVec3CLM (z₃, 0))

private lemma fderiv_comp_sliceToVec3_one {g : Vec3 → ℝ} {z₃ : ℝ} {w : ℂ}
    (hg : DifferentiableAt ℝ g (sliceToVec3CLM (z₃, w))) :
    fderiv ℝ (fun y : ℂ ↦ g (sliceToVec3CLM (z₃, y))) w 1 =
      partialDeriv 0 g (sliceToVec3CLM (z₃, w)) := by
  have hc := (hg.hasFDerivAt.comp w (hasFDerivAt_sliceToVec3 z₃ w)).fderiv
  change (fderiv ℝ (g ∘ fun y : ℂ ↦ sliceToVec3CLM (z₃, y)) w) 1 = _
  rw [hc, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  have he : sliceToVec3CLM (ContinuousLinearMap.inr ℝ ℝ ℂ (1 : ℂ)) =
      EuclideanSpace.single 0 (1 : ℝ) := by
    ext i
    simp only [ContinuousLinearMap.inr_apply, sliceToVec3CLM_apply, PiLp.toLp_apply]
    fin_cases i <;> simp
  rw [he, partialDeriv_apply]

private lemma fderiv_comp_sliceToVec3_I {g : Vec3 → ℝ} {z₃ : ℝ} {w : ℂ}
    (hg : DifferentiableAt ℝ g (sliceToVec3CLM (z₃, w))) :
    fderiv ℝ (fun y : ℂ ↦ g (sliceToVec3CLM (z₃, y))) w Complex.I =
      partialDeriv 1 g (sliceToVec3CLM (z₃, w)) := by
  have hc := (hg.hasFDerivAt.comp w (hasFDerivAt_sliceToVec3 z₃ w)).fderiv
  change (fderiv ℝ (g ∘ fun y : ℂ ↦ sliceToVec3CLM (z₃, y)) w) Complex.I = _
  rw [hc, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  have he : sliceToVec3CLM (ContinuousLinearMap.inr ℝ ℝ ℂ Complex.I) =
      EuclideanSpace.single 1 (1 : ℝ) := by
    ext i
    simp only [ContinuousLinearMap.inr_apply, sliceToVec3CLM_apply, PiLp.toLp_apply]
    fin_cases i <;> simp
  rw [he, partialDeriv_apply]

private lemma laplacian_slice_eq_partialDeriv {g : Vec3 → ℝ} (hg : ContDiff ℝ ∞ g)
    (z₃ : ℝ) (w₀ : ℂ) :
    Δ (fun w : ℂ ↦ g (sliceToVec3CLM (z₃, w))) w₀ =
      partialDeriv 0 (partialDeriv 0 g) (sliceToVec3CLM (z₃, w₀)) +
        partialDeriv 1 (partialDeriv 1 g) (sliceToVec3CLM (z₃, w₀)) := by
  let f : ℂ → ℝ := fun w ↦ g (sliceToVec3CLM (z₃, w))
  have hf_cd : ContDiff ℝ ∞ f :=
    hg.comp (sliceToVec3CLM.contDiff.comp (contDiff_const.prodMk contDiff_id))
  have hf_diff : DifferentiableAt ℝ (fderiv ℝ f) w₀ :=
    (hf_cd.fderiv_right (m := 1) (by simp)).differentiable one_ne_zero w₀
  rw [TauCeti.laplacian_eq_fderiv_fderiv_apply_one_add_fderiv_fderiv_apply_I hf_diff]
  have h1 : (fun w : ℂ ↦ fderiv ℝ f w 1) =
      fun w ↦ partialDeriv 0 g (sliceToVec3CLM (z₃, w)) := funext fun w ↦
    fderiv_comp_sliceToVec3_one (hg.differentiable (by norm_num) _)
  have hI : (fun w : ℂ ↦ fderiv ℝ f w Complex.I) =
      fun w ↦ partialDeriv 1 g (sliceToVec3CLM (z₃, w)) := funext fun w ↦
    fderiv_comp_sliceToVec3_I (hg.differentiable (by norm_num) _)
  rw [h1, hI,
    fderiv_comp_sliceToVec3_one ((contDiff_partialDeriv_vec3_inf hg 0).differentiable
      (by norm_num) _),
    fderiv_comp_sliceToVec3_I ((contDiff_partialDeriv_vec3_inf hg 1).differentiable
      (by norm_num) _)]

private def psiRep (u : Vec3 → Vec3) (x : Vec3) : ℝ :=
  (TauCeti.planarNewtonianKernel ⋆ u₂Slice u (x 2)) ⟨x 0, x 1⟩

private lemma contDiff_psiRep {u : Vec3 → Vec3} (hu : ContDiff ℝ ∞ u)
    (hc : HasCompactSupport u) : ContDiff ℝ ∞ (psiRep u) := by
  obtain ⟨R₀, hR₀⟩ := hc.isCompact.isBounded.subset_closedBall 0
  let R : ℝ := max R₀ 0
  have hball : tsupport u ⊆ closedBall (0 : Vec3) R :=
    hR₀.trans (closedBall_subset_closedBall (le_max_left R₀ 0))
  have hg_cd : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry (u₂Slice u)) := by
    change ContDiff ℝ (⊤ : ℕ∞)
      (fun p : ℝ × ℂ ↦ (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)) (u (sliceToVec3CLM p)))
    exact (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.comp
      (hu.comp sliceToVec3CLM.contDiff)
  have hconv := contDiffOn_convolution_right_with_param
    (ContinuousLinearMap.lsmul ℝ ℝ) (s := (univ : Set ℝ)) (k := closedBall (0 : ℂ) R)
    isOpen_univ (isCompact_closedBall 0 R)
    (fun z₃ w _ hw ↦ u₂Slice_eq_zero_of_notMem_closedBall hball z₃ hw)
    locallyIntegrable_planarNewtonianKernel hg_cd.contDiffOn
  rw [univ_prod_univ, contDiffOn_univ] at hconv
  exact hconv.comp vec3ToSliceCLM.contDiff

private lemma laplacian_psiRep_slice {u : Vec3 → Vec3} (hu : ContDiff ℝ ∞ u)
    (hc : HasCompactSupport u) (x : Vec3) :
    -(partialDeriv 0 (partialDeriv 0 (psiRep u)) x +
        partialDeriv 1 (partialDeriv 1 (psiRep u)) x) = u x 2 := by
  obtain ⟨R₀, hR₀⟩ := hc.isCompact.isBounded.subset_closedBall 0
  let R : ℝ := max R₀ 0
  have hball : tsupport u ⊆ closedBall (0 : Vec3) R :=
    hR₀.trans (closedBall_subset_closedBall (le_max_left R₀ 0))
  have hslice_eq : (fun w : ℂ ↦ psiRep u (sliceToVec3CLM (x 2, w))) =
      TauCeti.planarNewtonianKernel ⋆ u₂Slice u (x 2) := by
    ext w
    simp only [psiRep, sliceToVec3CLM_apply, PiLp.toLp_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Complex.eta]
  have hslice_cd : ContDiff ℝ 2 (u₂Slice u (x 2)) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.comp
      (hu.comp sliceToVec3CLM.contDiff)).of_le (by norm_num) |>.comp
      (contDiff_const.prodMk contDiff_id)
  have hslice_cs : HasCompactSupport (u₂Slice u (x 2)) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R) fun w hw ↦ by
      by_contra hnot
      exact hw (u₂Slice_eq_zero_of_notMem_closedBall hball (x 2) hnot)
  have hlap := congrFun (TauCeti.laplacian_planarNewtonianKernel_convolution hslice_cd hslice_cs)
    ⟨x 0, x 1⟩
  rw [← hslice_eq, laplacian_slice_eq_partialDeriv (contDiff_psiRep hu hc) (x 2) ⟨x 0, x 1⟩,
    sliceToVec3CLM_apply_vec3 x] at hlap
  have hu2 : u₂Slice u (x 2) ⟨x 0, x 1⟩ = u x 2 := by
    simp only [u₂Slice, sliceToVec3CLM_apply_vec3]
  rw [Pi.neg_apply, hu2] at hlap
  linarith

private lemma symplecticOp2_single2_coord {ψ : Vec3 → ℝ} (x : Vec3) :
    (symplecticOp2 (EuclideanSpace.single 2 1) ψ x 0 =
        partialDeriv 0 (partialDeriv 2 ψ) x) ∧
      (symplecticOp2 (EuclideanSpace.single 2 1) ψ x 1 =
        partialDeriv 1 (partialDeriv 2 ψ) x) ∧
      (symplecticOp2 (EuclideanSpace.single 2 1) ψ x 2 =
        -(partialDeriv 0 (partialDeriv 0 ψ) x +
          partialDeriv 1 (partialDeriv 1 ψ) x)) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [symplecticOp2_apply_zero]
  · simp [symplecticOp2_apply_one]
  · simp [symplecticOp2_apply_two]; ring

private lemma symplecticOp1_single2_coord {φ : Vec3 → ℝ} (x : Vec3) :
    (symplecticOp1 (EuclideanSpace.single 2 1) φ x 0 = -partialDeriv 1 φ x) ∧
      (symplecticOp1 (EuclideanSpace.single 2 1) φ x 1 = partialDeriv 0 φ x) ∧
      (symplecticOp1 (EuclideanSpace.single 2 1) φ x 2 = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [symplecticOp1_apply]
  · simp [symplecticOp1_apply]
  · simp [symplecticOp1_apply]

private lemma contDiff_intervalIntegral_zero {F : Vec3 → ℝ → ℝ} {t : Vec3 → ℝ}
    (hF : ContDiff ℝ ∞ (Function.uncurry F)) (ht : ContDiff ℝ ∞ t) :
    ContDiff ℝ ∞ (fun x : Vec3 ↦ ∫ s in (0 : ℝ)..(t x), F x s) := by
  let G : Vec3 → ℝ → ℝ := fun x τ ↦ F x (t x * τ)
  have hG : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry G) :=
    hF.comp (contDiff_fst.prodMk ((ht.comp contDiff_fst).mul contDiff_snd))
  have hparam : ContDiff ℝ ∞ (fun x : Vec3 ↦ ∫ τ in Ioc (0 : ℝ) 1, G x τ) :=
    ContDiff.parametric_integral (μ := volume) isCompact_Icc Ioc_subset_Icc_self
      (by simp [Real.volume_Ioc]) hG
  have heq : (fun x : Vec3 ↦ ∫ s in (0 : ℝ)..(t x), F x s) =
      fun x : Vec3 ↦ t x * ∫ τ in Ioc (0 : ℝ) 1, G x τ := funext fun x ↦ by
    have hcomp := intervalIntegral.smul_integral_comp_mul_left (fun s ↦ F x s) (a := 0) (b := 1)
      (t x)
    simp only [mul_zero, mul_one, smul_eq_mul, intervalIntegral.integral_of_le zero_le_one] at hcomp
    exact hcomp.symm
  rw [heq]
  exact ht.mul hparam

private lemma partialDeriv_eq_of_hasDerivAt_line {g : Vec3 → ℝ} {x : Vec3} {i : Fin 3}
    {d : ℝ} (hg : DifferentiableAt ℝ g x)
    (hd : HasDerivAt (fun t : ℝ ↦ g (x + t • EuclideanSpace.single i 1)) d 0) :
    partialDeriv i g x = d := by
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • EuclideanSpace.single i (1 : ℝ))
      (EuclideanSpace.single i (1 : ℝ)) 0 :=
    ((hasDerivAt_const (0 : ℝ) x).fun_add
      ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single i (1 : ℝ)))).congr_deriv
      (by simp)
  have hc := (hg.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)).congr_of_eventuallyEq
    (EventuallyEq.of_eq rfl)
  rw [partialDeriv_apply, ← hc.deriv]
  exact hd.deriv

private lemma vec3_add_smul_single_zero (x : Vec3) (t : ℝ) :
    x + t • EuclideanSpace.single 0 (1 : ℝ) = WithLp.toLp 2 ![x 0 + t, x 1, x 2] := by
  ext k; fin_cases k <;> simp

private lemma vec3_add_smul_single_one (x : Vec3) (t : ℝ) :
    x + t • EuclideanSpace.single 1 (1 : ℝ) = WithLp.toLp 2 ![x 0, x 1 + t, x 2] := by
  ext k; fin_cases k <;> simp

private lemma vec3_coord_self (x : Vec3) :
    WithLp.toLp 2 ![x 0, x 1, x 2] = x := by
  ext k; fin_cases k <;> rfl

private lemma partialDeriv_toLp_coord0 {g : Vec3 → ℝ} (hg : Differentiable ℝ g)
    (x₁ x₂ s : ℝ) :
    HasDerivAt (fun r : ℝ ↦ g (WithLp.toLp 2 ![r, x₁, x₂]))
      (partialDeriv 0 g (WithLp.toLp 2 ![s, x₁, x₂])) s := by
  have hline : HasDerivAt (fun r : ℝ ↦ WithLp.toLp 2 ![r, x₁, x₂])
      (EuclideanSpace.single 0 (1 : ℝ)) s := by
    have heq : (fun r : ℝ ↦ WithLp.toLp 2 ![r, x₁, x₂]) =
        fun r ↦ WithLp.toLp 2 ![0, x₁, x₂] + r • EuclideanSpace.single 0 (1 : ℝ) := by
      ext r k; fin_cases k <;> simp
    rw [heq]
    exact ((hasDerivAt_const s (WithLp.toLp 2 ![0, x₁, x₂])).fun_add
      ((hasDerivAt_id s).smul_const (EuclideanSpace.single 0 (1 : ℝ)))).congr_deriv (by simp)
  have hc := ((hg (WithLp.toLp 2 ![s, x₁, x₂])).hasFDerivAt.comp_hasDerivAt s
    hline).congr_of_eventuallyEq (EventuallyEq.of_eq rfl)
  rw [partialDeriv_apply]
  exact hc

private lemma hasFDerivAt_toLp_coord1 {g : Vec3 → ℝ} (hg : Differentiable ℝ g)
    (s x₁ x₂ t : ℝ) :
    HasFDerivAt (fun τ : ℝ ↦ g (WithLp.toLp 2 ![s, x₁ + τ, x₂]))
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
        (partialDeriv 1 g (WithLp.toLp 2 ![s, x₁ + t, x₂]))) t := by
  have hline : HasDerivAt (fun τ : ℝ ↦ WithLp.toLp 2 ![s, x₁ + τ, x₂])
      (EuclideanSpace.single 1 (1 : ℝ)) t := by
    have heq : (fun τ : ℝ ↦ WithLp.toLp 2 ![s, x₁ + τ, x₂]) =
        fun τ ↦ WithLp.toLp 2 ![s, x₁, x₂] + τ • EuclideanSpace.single 1 (1 : ℝ) := by
      ext τ k; fin_cases k <;> simp
    rw [heq]
    exact ((hasDerivAt_const t (WithLp.toLp 2 ![s, x₁, x₂])).fun_add
      ((hasDerivAt_id t).smul_const (EuclideanSpace.single 1 (1 : ℝ)))).congr_deriv (by simp)
  have hc := ((hg (WithLp.toLp 2 ![s, x₁ + t, x₂])).hasFDerivAt.comp_hasDerivAt t
    hline).congr_of_eventuallyEq (EventuallyEq.of_eq rfl)
  rw [partialDeriv_apply]
  exact hc.hasFDerivAt

private lemma hasDerivAt_integral_param_coord1 {w : Vec3 → Vec3} (hw : ContDiff ℝ ∞ w)
    (x : Vec3) :
    HasDerivAt
      (fun t : ℝ ↦ ∫ s in (0 : ℝ)..(x 0), w (WithLp.toLp 2 ![s, x 1 + t, x 2]) 1)
      (∫ s in (0 : ℝ)..(x 0),
        partialDeriv 1 (fun y ↦ w y 1) (WithLp.toLp 2 ![s, x 1, x 2])) 0 := by
  let w₁ : Vec3 → ℝ := fun y ↦ w y 1
  have hw₁_cd : ContDiff ℝ ∞ w₁ := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.comp hw
  have hw₁_diff : Differentiable ℝ w₁ := hw₁_cd.differentiable (by norm_num)
  let F : ℝ → ℝ → ℝ := fun t s ↦ w₁ (WithLp.toLp 2 ![s, x 1 + t, x 2])
  let dF : ℝ → ℝ → ℝ := fun t s ↦ partialDeriv 1 w₁ (WithLp.toLp 2 ![s, x 1 + t, x 2])
  let F' : ℝ → ℝ → ℝ →L[ℝ] ℝ := fun t s ↦ ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (dF t s)
  have hline_cont : Continuous (fun p : ℝ × ℝ ↦ WithLp.toLp 2 ![p.2, x 1 + p.1, x 2]) := by
    refine (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 ↦ ℝ).symm.continuous.comp ?_
    refine continuous_pi fun i ↦ ?_
    fin_cases i
    · exact continuous_snd
    · exact continuous_const.add continuous_fst
    · exact continuous_const
  have hF_cont : Continuous (Function.uncurry F) := hw₁_cd.continuous.comp hline_cont
  have hdF_cont : Continuous (Function.uncurry dF) :=
    (contDiff_partialDeriv_vec3_inf hw₁_cd 1).continuous.comp hline_cont
  have hnorm_cont : Continuous (fun p : ℝ × ℝ ↦ ‖F' p.1 p.2‖) := by
    refine continuous_norm.comp ?_
    exact (ContinuousLinearMap.smulRightL ℝ ℝ ℝ (1 : ℝ →L[ℝ] ℝ)).continuous.comp hdF_cont
  let K : Set (ℝ × ℝ) := closedBall (0 : ℝ) 1 ×ˢ uIcc (0 : ℝ) (x 0)
  have hK : IsCompact K := (isCompact_closedBall 0 1).prod isCompact_uIcc
  obtain ⟨M, hM⟩ := (hK.image hnorm_cont).bddAbove
  have hF_meas : ∀ᶠ t in 𝓝 (0 : ℝ),
      AEStronglyMeasurable (F t) (volume.restrict (uIoc 0 (x 0))) :=
    Eventually.of_forall fun t ↦
      (hF_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable.restrict
  have hF_int : IntervalIntegrable (F 0) volume 0 (x 0) :=
    (hF_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 (x 0)
  have hF'_meas : AEStronglyMeasurable (F' 0) (volume.restrict (uIoc 0 (x 0))) :=
    ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ (1 : ℝ →L[ℝ] ℝ)).continuous.comp
      (hdF_cont.comp (continuous_const.prodMk continuous_id))).aestronglyMeasurable.restrict
  have h_bound : ∀ᵐ s ∂volume.restrict (uIoc 0 (x 0)),
      ∀ t ∈ ball (0 : ℝ) 1, ‖F' t s‖ ≤ M := by
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with s hs t ht
    exact hM ⟨(t, s), ⟨ball_subset_closedBall ht, uIoc_subset_uIcc hs⟩, rfl⟩
  have hbound_int : IntervalIntegrable (fun _ : ℝ ↦ M) volume 0 (x 0) :=
    intervalIntegrable_const
  have h_diff : ∀ᵐ s ∂volume.restrict (uIoc 0 (x 0)),
      ∀ t ∈ ball (0 : ℝ) 1, HasFDerivAt (F · s) (F' t s) t :=
    Eventually.of_forall fun s t _ ↦ hasFDerivAt_toLp_coord1 hw₁_diff s (x 1) (x 2) t
  have hfd := hasFDerivAt_integral_of_dominated_of_fderiv_le''
    (ball_mem_nhds (0 : ℝ) zero_lt_one) hF_meas hF_int hF'_meas h_bound hbound_int h_diff
  have hderiv := hfd.hasDerivAt
  have hF'0_int : IntervalIntegrable (F' 0) volume 0 (x 0) :=
    ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ (1 : ℝ →L[ℝ] ℝ)).continuous.comp
      (hdF_cont.comp (continuous_const.prodMk continuous_id))).intervalIntegrable 0 (x 0)
  have hcomm := ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).intervalIntegral_comp_comm hF'0_int).symm
  have heval : (∫ s in (0 : ℝ)..(x 0), F' 0 s) 1 =
      ∫ s in (0 : ℝ)..(x 0), partialDeriv 1 w₁ (WithLp.toLp 2 ![s, x 1, x 2]) := by
    rw [← ContinuousLinearMap.apply_apply (1 : ℝ) (∫ s in (0 : ℝ)..(x 0), F' 0 s), hcomm]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    simp [F', dF]
  simpa only [heval] using hderiv

private def phiRep (w : Vec3 → Vec3) (x : Vec3) : ℝ :=
  (∫ s in (0 : ℝ)..(x 0), w (WithLp.toLp 2 ![s, x 1, x 2]) 1) -
    (∫ s in (0 : ℝ)..(x 1), w (WithLp.toLp 2 ![0, s, x 2]) 0)

private lemma contDiff_phiRep {w : Vec3 → Vec3} (hw : ContDiff ℝ ∞ w) :
    ContDiff ℝ ∞ (phiRep w) := by
  let F₁ : Vec3 → ℝ → ℝ := fun x s ↦ w (WithLp.toLp 2 ![s, x 1, x 2]) 1
  let F₂ : Vec3 → ℝ → ℝ := fun x s ↦ w (WithLp.toLp 2 ![0, s, x 2]) 0
  have hmap₁ : ContDiff ℝ ∞ (fun p : Vec3 × ℝ ↦ WithLp.toLp 2 ![p.2, p.1 1, p.1 2]) := by
    refine (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 ↦ ℝ).symm.contDiff.comp
      (contDiff_pi.mpr fun i ↦ ?_)
    fin_cases i
    · exact contDiff_snd
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.comp contDiff_fst
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.comp contDiff_fst
  have hmap₂ : ContDiff ℝ ∞ (fun p : Vec3 × ℝ ↦ WithLp.toLp 2 ![0, p.2, p.1 2]) := by
    refine (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 ↦ ℝ).symm.contDiff.comp
      (contDiff_pi.mpr fun i ↦ ?_)
    fin_cases i
    · exact contDiff_const
    · exact contDiff_snd
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.comp contDiff_fst
  have hF₁ : ContDiff ℝ ∞ (Function.uncurry F₁) := by
    change ContDiff ℝ ∞
      (fun p : Vec3 × ℝ ↦
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)) (w (WithLp.toLp 2 ![p.2, p.1 1, p.1 2])))
    exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.comp (hw.comp hmap₁)
  have hF₂ : ContDiff ℝ ∞ (Function.uncurry F₂) := by
    change ContDiff ℝ ∞
      (fun p : Vec3 × ℝ ↦
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)) (w (WithLp.toLp 2 ![0, p.2, p.1 2])))
    exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.comp (hw.comp hmap₂)
  have hI₁ := contDiff_intervalIntegral_zero hF₁
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff
  have hI₂ := contDiff_intervalIntegral_zero hF₂
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff
  exact hI₁.sub hI₂

private lemma partialDeriv0_phiRep {w : Vec3 → Vec3} (hw : ContDiff ℝ ∞ w) (x : Vec3) :
    partialDeriv 0 (phiRep w) x = w x 1 := by
  have hcd := contDiff_phiRep hw
  refine partialDeriv_eq_of_hasDerivAt_line (hcd.differentiable (by norm_num) x) ?_
  have hslice : (fun t : ℝ ↦ phiRep w (x + t • EuclideanSpace.single 0 1)) =
      fun t ↦ (∫ s in (0 : ℝ)..(x 0 + t), w (WithLp.toLp 2 ![s, x 1, x 2]) 1) -
        (∫ s in (0 : ℝ)..(x 1), w (WithLp.toLp 2 ![0, s, x 2]) 0) := by
    ext t
    simp only [phiRep, vec3_add_smul_single_zero, PiLp.toLp_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  rw [hslice]
  have hcont₁ : Continuous (fun s : ℝ ↦ w (WithLp.toLp 2 ![s, x 1, x 2]) 1) := by
    have hmap : Continuous (fun s : ℝ ↦ WithLp.toLp 2 ![s, x 1, x 2]) := by
      refine (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 ↦ ℝ).symm.continuous.comp
        (continuous_pi fun i ↦ ?_)
      fin_cases i
      · exact continuous_id
      · exact continuous_const
      · exact continuous_const
    exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.comp (hw.continuous.comp hmap)
  have hftc := (hcont₁.integral_hasStrictDerivAt 0 (x 0)).hasDerivAt
  have harg : HasDerivAt (fun t : ℝ ↦ x 0 + t) 1 0 :=
    ((hasDerivAt_const (0 : ℝ) (x 0)).fun_add (hasDerivAt_id (0 : ℝ))).congr_deriv (by simp)
  have hcomp : HasDerivAt
      (fun t : ℝ ↦ ∫ s in (0 : ℝ)..(x 0 + t), w (WithLp.toLp 2 ![s, x 1, x 2]) 1)
      (w (WithLp.toLp 2 ![x 0, x 1, x 2]) 1) 0 := by
    change HasDerivAt
      ((fun u : ℝ ↦ ∫ s in (0 : ℝ)..u, w (WithLp.toLp 2 ![s, x 1, x 2]) 1) ∘ fun t ↦ x 0 + t)
      (w (WithLp.toLp 2 ![x 0, x 1, x 2]) 1) 0
    simpa only [mul_one] using hftc.comp_of_eq (0 : ℝ) harg (by simp)
  rw [vec3_coord_self] at hcomp
  exact hcomp.sub_const (∫ s in (0 : ℝ)..(x 1), w (WithLp.toLp 2 ![0, s, x 2]) 0)

private lemma partialDeriv1_phiRep {w : Vec3 → Vec3} (hw : ContDiff ℝ ∞ w)
    (hw_div : ∀ y : Vec3, spatialDiv w y = 0) (hw2 : ∀ y : Vec3, w y 2 = 0) (x : Vec3) :
    partialDeriv 1 (phiRep w) x = -w x 0 := by
  have hcd := contDiff_phiRep hw
  refine partialDeriv_eq_of_hasDerivAt_line (hcd.differentiable (by norm_num) x) ?_
  have hslice : (fun t : ℝ ↦ phiRep w (x + t • EuclideanSpace.single 1 1)) =
      fun t ↦ (∫ s in (0 : ℝ)..(x 0), w (WithLp.toLp 2 ![s, x 1 + t, x 2]) 1) -
        (∫ s in (0 : ℝ)..(x 1 + t), w (WithLp.toLp 2 ![0, s, x 2]) 0) := by
    ext t
    simp only [phiRep, vec3_add_smul_single_one, PiLp.toLp_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  rw [hslice]
  have hd₁ := hasDerivAt_integral_param_coord1 hw x
  have hdiv_coord : ∀ y : Vec3,
      partialDeriv 1 (fun z ↦ w z 1) y = -partialDeriv 0 (fun z ↦ w z 0) y := fun y ↦ by
    have h0 := hw_div y
    rw [spatialDiv_apply, Fin.sum_univ_three] at h0
    have h20 : (fun z : Vec3 ↦ w z 2) = 0 := funext hw2
    have hp2 : partialDeriv 2 (fun z : Vec3 ↦ w z 2) y = 0 := by
      rw [h20]; exact partialDeriv_const 2 0 y
    linarith
  have hcont₀ : Continuous (fun s : ℝ ↦ -partialDeriv 0 (fun z ↦ w z 0)
      (WithLp.toLp 2 ![s, x 1, x 2])) := by
    have hw₀_cd : ContDiff ℝ ∞ (fun z : Vec3 ↦ w z 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.comp hw
    have hmap : Continuous (fun s : ℝ ↦ WithLp.toLp 2 ![s, x 1, x 2]) := by
      refine (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 ↦ ℝ).symm.continuous.comp
        (continuous_pi fun i ↦ ?_)
      fin_cases i <;> [exact continuous_id; exact continuous_const; exact continuous_const]
    exact ((contDiff_partialDeriv_vec3_inf hw₀_cd 0).continuous.comp hmap).neg
  have hftc2 :
      (∫ s in (0 : ℝ)..(x 0), partialDeriv 1 (fun z ↦ w z 1) (WithLp.toLp 2 ![s, x 1, x 2])) =
        -w x 0 - (-w (WithLp.toLp 2 ![0, x 1, x 2]) 0) := by
    simp_rw [hdiv_coord]
    have hw₀_diff : Differentiable ℝ (fun z : Vec3 ↦ w z 0) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.comp hw).differentiable (by norm_num)
    have hderiv_s : ∀ s ∈ uIcc (0 : ℝ) (x 0),
        HasDerivAt (fun r : ℝ ↦ -w (WithLp.toLp 2 ![r, x 1, x 2]) 0)
          (-partialDeriv 0 (fun z ↦ w z 0) (WithLp.toLp 2 ![s, x 1, x 2])) s := fun s _ ↦
      (partialDeriv_toLp_coord0 hw₀_diff (x 1) (x 2) s).neg
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_s
      (hcont₀.intervalIntegrable 0 (x 0))
    simpa only [vec3_coord_self] using hint
  rw [hftc2] at hd₁
  have hcont₂ : Continuous (fun s : ℝ ↦ w (WithLp.toLp 2 ![0, s, x 2]) 0) := by
    have hmap : Continuous (fun s : ℝ ↦ WithLp.toLp 2 ![0, s, x 2]) := by
      refine (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 ↦ ℝ).symm.continuous.comp
        (continuous_pi fun i ↦ ?_)
      fin_cases i <;> [exact continuous_const; exact continuous_id; exact continuous_const]
    exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.comp (hw.continuous.comp hmap)
  have hftc₂ := (hcont₂.integral_hasStrictDerivAt 0 (x 1)).hasDerivAt
  have harg₂ : HasDerivAt (fun t : ℝ ↦ x 1 + t) 1 0 :=
    ((hasDerivAt_const (0 : ℝ) (x 1)).fun_add (hasDerivAt_id (0 : ℝ))).congr_deriv (by simp)
  have hd₂ : HasDerivAt
      (fun t : ℝ ↦ ∫ s in (0 : ℝ)..(x 1 + t), w (WithLp.toLp 2 ![0, s, x 2]) 0)
      (w (WithLp.toLp 2 ![0, x 1, x 2]) 0) 0 := by
    change HasDerivAt
      ((fun u : ℝ ↦ ∫ s in (0 : ℝ)..u, w (WithLp.toLp 2 ![0, s, x 2]) 0) ∘ fun t ↦ x 1 + t)
      (w (WithLp.toLp 2 ![0, x 1, x 2]) 0) 0
    simpa only [mul_one] using hftc₂.comp_of_eq (0 : ℝ) harg₂ (by simp)
  exact (hd₁.fun_sub hd₂).congr_deriv (by ring)

/-- **Physical-space $(1,2)$-symplectic existence on $C^\infty_c(\mathbb{R}^3; \mathbb{R}^3)$:**
every smooth, compactly supported, divergence-free vector field $u : \mathbb{R}^3 \to
\mathbb{R}^3$ admits a nonzero direction $A \in \mathbb{R}^3$ (explicitly $A = e_3$) and smooth
potentials $\varphi, \psi \in C^\infty(\mathbb{R}^3)$ such that
$u(x) = \{A \times \nabla\}\varphi(x) + \{(A \times \nabla) \times \nabla\}\psi(x)$ for all
$x \in \mathbb{R}^3$. -/
theorem exists_symplecticRep12_of_divFree_hasCompactSupport {u : Vec3 → Vec3}
    (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u)
    (hdiv : ∀ x : Vec3, spatialDiv u x = 0) :
    ∃ (A : Vec3) (φ ψ : Vec3 → ℝ),
      A ≠ 0 ∧ ContDiff ℝ ∞ φ ∧ ContDiff ℝ ∞ ψ ∧
      ∀ x : Vec3, u x = symplecticOp1 A φ x + symplecticOp2 A ψ x := by
  let A : Vec3 := EuclideanSpace.single 2 1
  have hA : A ≠ 0 := fun h ↦ by
    have h2 := congrArg (fun v : Vec3 ↦ v 2) h
    simp [A] at h2
  let ψ : Vec3 → ℝ := psiRep u
  have hψ_cd : ContDiff ℝ ∞ ψ := contDiff_psiRep hu hc
  let w : Vec3 → Vec3 := fun x ↦ u x - symplecticOp2 A ψ x
  have hw_cd : ContDiff ℝ ∞ w := hu.sub (contDiff_symplecticOp2_inf A hψ_cd)
  have hw2 : ∀ x : Vec3, w x 2 = 0 := fun x ↦ by
    dsimp only [w]
    rw [PiLp.sub_apply, (symplecticOp2_single2_coord x).2.2, laplacian_psiRep_slice hu hc x,
      sub_self]
  have hw_div : ∀ x : Vec3, spatialDiv w x = 0 := fun x ↦ by
    have hdiv_op2 := spatialDiv_symplecticRep12 A (φ := 0) (ψ := ψ) (x := x)
      contDiff_const.contDiffAt (hψ_cd.of_le (by norm_num)).contDiffAt
    have hop1_0 : symplecticOp1 A (0 : Vec3 → ℝ) = 0 := by
      ext y i; fin_cases i <;> simp [symplecticOp1_apply]
    simp only [hop1_0, Pi.zero_apply, zero_add] at hdiv_op2
    rw [show w = fun y ↦ u y - symplecticOp2 A ψ y from rfl,
      spatialDiv_sub (hu.differentiable (by norm_num) x)
        ((contDiff_symplecticOp2_inf A hψ_cd).differentiable (by norm_num) x),
      hdiv x, hdiv_op2, sub_zero]
  let φ : Vec3 → ℝ := phiRep w
  have hφ_cd : ContDiff ℝ ∞ φ := contDiff_phiRep hw_cd
  refine ⟨A, φ, ψ, hA, hφ_cd, hψ_cd, fun x ↦ ?_⟩
  have h0 : u x 0 = symplecticOp1 A φ x 0 + symplecticOp2 A ψ x 0 := by
    rw [(symplecticOp1_single2_coord x).1, partialDeriv1_phiRep hw_cd hw_div hw2 x, neg_neg]
    dsimp only [w]; rw [PiLp.sub_apply]; ring
  have h1 : u x 1 = symplecticOp1 A φ x 1 + symplecticOp2 A ψ x 1 := by
    rw [(symplecticOp1_single2_coord x).2.1, partialDeriv0_phiRep hw_cd x]
    dsimp only [w]; rw [PiLp.sub_apply]; ring
  have h2 : u x 2 = symplecticOp1 A φ x 2 + symplecticOp2 A ψ x 2 := by
    rw [(symplecticOp1_single2_coord x).2.2, zero_add, (symplecticOp2_single2_coord x).2.2,
      laplacian_psiRep_slice hu hc x]
  ext i; fin_cases i <;> [exact h0; exact h1; exact h2]

end Papers.arxiv_2311_18308

end
