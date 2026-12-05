module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: O. A. Veliev, "On the differential
   operators of odd order with PT-symmetric periodic matrix coefficients", arXiv:2303.08703,
   https://arxiv.org/abs/2303.08703. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_08703.Quasiperiodic
public import Papers.arxiv_2303_08703.FirstOrderSystem
public import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Basic
public import PaperLib.Analysis.UnboundedOperator.WeylSpectrum

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.Bilinear.Holder
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Primitive

/-!
# Resolvent and Spectrum of the Quasiperiodic Differential Operator `T_t`

This module constructs the explicit variation-of-parameters Green's resolvent of the
quasiperiodic unit-interval differential operator `quasiperiodicDiffOp P hP_cont t` on
`L²((0, 1); ℂᵐ)` whenever `det (fundMatrix P lam 1 - e^{it} I) ≠ 0`, and deduces that the
spectrum of `T_t` equals its point spectrum and coincides with the characteristic roots
determined by `floquetMultipliers P lam` and the canonical matrix fundamental solutions
`fundMatrixSol` under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2303.08703».quasiperiodicForcing`,
  `Papers.«arxiv-2303.08703».quasiperiodicForcingCLM`,
  `Papers.«arxiv-2303.08703».quasiperiodicResolventVec`,
  `Papers.«arxiv-2303.08703».quasiperiodicResolventSol`,
  `Papers.«arxiv-2303.08703».quasiperiodicResolvent`: first-order forcing embedding,
  variation-of-parameters Green's trajectory on `[0, 1]`, and bounded resolvent operator on
  `L²((0, 1); ℂᵐ)` when `det (fundMatrix P lam 1 - e^{it} I) ≠ 0`.
* `Papers.«arxiv-2303.08703».isResolventAt_quasiperiodicResolvent`,
  `Papers.«arxiv-2303.08703».mem_resolventSet_quasiperiodicDiffOp_of_det_ne_zero`,
  `Papers.«arxiv-2303.08703».quasiperiodicResolvent_eq_resolvent`: two-sided resolvent proof via
  weak bilinear Leibniz differentiation and first-order homogeneous solution uniqueness.
* `Papers.«arxiv-2303.08703».mem_pointSpectrum_quasiperiodicDiffOp_iff`,
  `Papers.«arxiv-2303.08703».mem_spectrum_quasiperiodicDiffOp_iff`,
  `Papers.«arxiv-2303.08703».spectrum_quasiperiodicDiffOp_eq_pointSpectrum`,
  `Papers.«arxiv-2303.08703».mem_spectrum_quasiperiodicDiffOp_iff_det_fundMatrixSol`,
  `Papers.«arxiv-2303.08703».mem_spectrum_quasiperiodicDiffOp_iff_det_fundMatrixSol_transpose`:
  equality of `T_t.spectrum` and `T_t.pointSpectrum`, and equivalence with `Eq. (8)` and
  `Eq. (11)`.

## Source correspondence

* `main.tex` (`arXiv:2303.08703`, lines 241–254 & 272–280):
  * Characteristic equation `Eq. (8)` and eigenvalue characterization of `σ(T_t)`:
    `Papers.«arxiv-2303.08703».mem_pointSpectrum_quasiperiodicDiffOp_iff`,
    `Papers.«arxiv-2303.08703».mem_spectrum_quasiperiodicDiffOp_iff`,
    `Papers.«arxiv-2303.08703».spectrum_quasiperiodicDiffOp_eq_pointSpectrum`,
    `Papers.«arxiv-2303.08703».mem_spectrum_quasiperiodicDiffOp_iff_det_fundMatrixSol`,
    `Papers.«arxiv-2303.08703».mem_spectrum_quasiperiodicDiffOp_iff_det_fundMatrixSol_transpose`.
  * Monodromy characteristic determinant `Eq. (11)`:
    `Papers.«arxiv-2303.08703».mem_spectrum_quasiperiodicDiffOp_iff`.
-/

public section

noncomputable section

namespace Papers.arxiv_2303_08703

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace Interval Matrix Matrix.Norms.Operator Topology

/-! ### 1. First-Order Forcing Embedding and Bilinear Weak-Product Helpers -/

section ForcingAndHelpers

private def mulVecCLM (N : Type*) [Fintype N] :
    Matrix N N ℂ →L[ℝ] ((N → ℂ) →L[ℝ] (N → ℂ)) :=
  LinearMap.mkContinuous
    { toFun := fun M ↦ M.mulVecLin.toContinuousLinearMap.restrictScalars ℝ
      map_add' := fun M₁ M₂ ↦ by ext v i; simp
      map_smul' := fun c M ↦ by ext v i; simp }
    1 fun M ↦ by
      rw [one_mul]
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg M) fun v ↦ ?_
      exact Matrix.linfty_opNorm_mulVec M v

private lemma continuousOn_memLp_two_of_subset {E : Type*} [NormedAddCommGroup E] {f : ℝ → E}
    (hf : ContinuousOn f (Icc (0 : ℝ) 1)) {K : Set ℝ} (hK : IsCompact K)
    (hK_sub : K ⊆ Ioo (0 : ℝ) 1) : MemLp f 2 (volume.restrict K) :=
  ContinuousOn.memLp_restrict_of_subset_isCompact (hf.mono (hK_sub.trans Ioo_subset_Icc_self))
    hK hK.measurableSet Subset.rfl 2

private lemma continuous_memLp_two_of_isCompact {E : Type*} [NormedAddCommGroup E] {f : ℝ → E}
    (hf : Continuous f) {K : Set ℝ} (hK : IsCompact K) : MemLp f 2 (volume.restrict K) :=
  ContinuousOn.memLp_restrict_of_subset_isCompact hf.continuousOn hK hK.measurableSet Subset.rfl 2

private lemma integral_congr_ae_Ioo_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ℝ → E} (hae : f =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] g) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) : ∫ s in (0 : ℝ)..x, f s = ∫ s in (0 : ℝ)..x, g s := by
  refine intervalIntegral.integral_congr_ae ?_
  have hIoc : f =ᵐ[volume.restrict (Ioc (0 : ℝ) 1)] g := by
    rwa [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
  filter_upwards [(ae_restrict_iff' measurableSet_Ioc).mp hIoc] with s hs hsu
  rw [uIoc_of_le hx.1] at hsu
  exact hs ⟨hsu.1, hsu.2.trans hx.2⟩

private lemma hasWeakLineDerivOn_pi_of_coord {ι : Type*} [Fintype ι] {f f' : ℝ → ι → ℂ}
    (h : ∀ i : ι, TauCeti.HasWeakLineDerivOn volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩
      (fun x ↦ f x i) (fun x ↦ f' x i) 1) :
    TauCeti.HasWeakLineDerivOn volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ f f' 1 := by
  classical
  let e : ι → ℂ →L[ℝ] (ι → ℂ) := fun i ↦
    (LinearMap.single ℝ (fun _ : ι ↦ ℂ) i).toContinuousLinearMap
  have hsum := TauCeti.HasWeakLineDerivOn.sum (Ω := ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩)
    (v := (1 : ℝ)) Finset.univ fun i _ ↦ (h i).clm_comp (e i)
  have hfun : (fun x ↦ ∑ i : ι, e i (f x i)) = f := by
    ext x j; rw [Finset.sum_apply]; simp [e, LinearMap.single_apply]
  have hderiv : (fun x ↦ ∑ i : ι, e i (f' x i)) = f' := by
    ext x j; rw [Finset.sum_apply]; simp [e, LinearMap.single_apply]
  rwa [hfun, hderiv] at hsum

private def projBlockCLM {n m : ℕ} (k : Fin n) : (Fin n × Fin m → ℂ) →L[ℂ] Vec m :=
  { toFun := fun v ↦ WithLp.toLp 2 (fun a ↦ v (k, a))
    map_add' := fun _ _ ↦ by ext a; rfl
    map_smul' := fun _ _ ↦ by ext a; rfl
    cont := LinearMap.continuous_of_finiteDimensional
      ({ toFun := fun v ↦ WithLp.toLp 2 (fun a ↦ v (k, a))
         map_add' := fun _ _ ↦ by ext a; rfl
         map_smul' := fun _ _ ↦ by ext a; rfl } : (Fin n × Fin m → ℂ) →ₗ[ℂ] Vec m) }

private lemma norm_projBlockCLM_le {n m : ℕ} (k : Fin n) (v : Fin n × Fin m → ℂ) :
    ‖projBlockCLM k v‖ ≤ Real.sqrt m * ‖v‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [PiLp.norm_sq_eq_of_L2, mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)]
  calc
    ∑ a : Fin m, ‖projBlockCLM k v a‖ ^ 2 = ∑ a : Fin m, ‖v (k, a)‖ ^ 2 := rfl
    _ ≤ ∑ _a : Fin m, ‖v‖ ^ 2 :=
        Finset.sum_le_sum fun a _ ↦
          pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm v (k, a)) 2
    _ = (m : ℝ) * ‖v‖ ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]

/-- Embedding of `ℂᵐ` into the final `m`-block of first-order companion state vectors
`Fin n × Fin m → ℂ` for the inhomogeneous resolvent ODE. -/
def quasiperiodicForcing {n m : ℕ} (v : Vec m) : Fin n × Fin m → ℂ :=
  fun p ↦ if p.1.val + 1 = n then -((-Complex.I) ^ n * v p.2) else 0

/-- Definitional unfolding of `quasiperiodicForcing`. -/
theorem quasiperiodicForcing_def {n m : ℕ} (v : Vec m) :
    quasiperiodicForcing (n := n) v =
      fun p : Fin n × Fin m ↦ if p.1.val + 1 = n then -((-Complex.I) ^ n * v p.2) else 0 := by
  rfl

/-- Entrywise evaluation of `quasiperiodicForcing`. -/
@[simp, grind =]
theorem quasiperiodicForcing_apply {n m : ℕ} (v : Vec m) (p : Fin n × Fin m) :
    quasiperiodicForcing (n := n) v p =
      if p.1.val + 1 = n then -((-Complex.I) ^ n * v p.2) else 0 := by
  rfl

/-- Bounded linear operator embedding `Vec m` into the inhomogeneous forcing term of the
first-order companion system. -/
def quasiperiodicForcingCLM (n m : ℕ) : Vec m →L[ℂ] (Fin n × Fin m → ℂ) :=
  LinearMap.mkContinuous
    { toFun := quasiperiodicForcing (n := n)
      map_add' := fun u v ↦ by
        ext ⟨k, a⟩; dsimp [quasiperiodicForcing]; split_ifs <;> simp [mul_add, add_comm]
      map_smul' := fun c v ↦ by
        ext ⟨k, a⟩; dsimp [quasiperiodicForcing]; split_ifs <;> simp [mul_left_comm] }
    1 fun v ↦ by
      rw [one_mul, pi_norm_le_iff_of_nonneg (norm_nonneg v)]
      intro ⟨k, a⟩; dsimp [quasiperiodicForcing]; split_ifs
      · rw [norm_neg, norm_mul, norm_pow, norm_neg, Complex.norm_I, one_pow, one_mul]
        exact PiLp.norm_apply_le v a
      · simp [norm_nonneg]

/-- Evaluation of `quasiperiodicForcingCLM`. -/
@[simp, grind =]
theorem quasiperiodicForcingCLM_apply {n m : ℕ} (v : Vec m) (p : Fin n × Fin m) :
    quasiperiodicForcingCLM n m v p = quasiperiodicForcing (n := n) v p := by
  rfl

/-- Operator norm bound `‖quasiperiodicForcingCLM n m‖ ≤ 1`. -/
theorem norm_quasiperiodicForcingCLM_le (n m : ℕ) : ‖quasiperiodicForcingCLM n m‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

end ForcingAndHelpers

/-! ### 2. Variation-of-Parameters Green's State and Resolvent Operator -/

section ResolventConstruction

private lemma neg_I_pow_mul_I_pow_qs (n : ℕ) : Complex.I ^ n * (-Complex.I) ^ n = 1 := by
  rw [← mul_pow]; simp

private lemma integral_const_Ioo_zero_one_bound {m : ℕ}
    (g : Lp (Vec m) 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    ∫ s in Ioo (0 : ℝ) 1, ‖g s‖ ≤ ‖g‖ := by
  have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) 1)) := ⟨by simp⟩
  have h := MeasureTheory.Lp.integral_norm_le_mul_norm g
  have hvol : ((volume.restrict (Ioo (0 : ℝ) 1)) Set.univ ^
      (1 - 1 / (2 : ℝ≥0∞).toReal)).toReal = 1 := by simp
  rwa [hvol, one_mul] at h

/-- First-order variation-of-parameters Green's vector state `W(x)` on `[0, 1]` solving
`W'(x) = companionMat P lam x *ᵥ W(x) + quasiperiodicForcingCLM n m (g x)` with boundary
condition `W(1) = e^{it} • W(0)` when `det (fundMatrix P lam 1 - e^{it} I) ≠ 0`. -/
def quasiperiodicResolventVec {n m : ℕ} (P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ) (t lam : ℂ)
    (g : Lp (Vec m) 2 (volume.restrict (Ioo (0 : ℝ) 1))) (x : ℝ) : Fin n × Fin m → ℂ :=
  let X := fundMatrix P lam
  let Xinv := TauCeti.dysonSeries (-companionMat P lam)
  let Mbc := X 1 - Complex.exp (Complex.I * t) • 1
  let I1 : Fin n × Fin m → ℂ :=
    ∫ s in (0 : ℝ)..1, Xinv s *ᵥ quasiperiodicForcingCLM n m (g s)
  let v0 : Fin n × Fin m → ℂ := -(Mbc⁻¹ *ᵥ (X 1 *ᵥ I1))
  X x *ᵥ (v0 + ∫ s in (0 : ℝ)..x, Xinv s *ᵥ quasiperiodicForcingCLM n m (g s))

/-- Definitional unfolding of `quasiperiodicResolventVec`. -/
theorem quasiperiodicResolventVec_def {n m : ℕ} (P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ)
    (t lam : ℂ) (g : Lp (Vec m) 2 (volume.restrict (Ioo (0 : ℝ) 1))) (x : ℝ) :
    quasiperiodicResolventVec P t lam g x =
      fundMatrix P lam x *ᵥ
        (-((fundMatrix P lam 1 - Complex.exp (Complex.I * t) • 1)⁻¹ *ᵥ
          (fundMatrix P lam 1 *ᵥ ∫ s in (0 : ℝ)..1,
            TauCeti.dysonSeries (-companionMat P lam) s *ᵥ quasiperiodicForcingCLM n m (g s))) +
          ∫ s in (0 : ℝ)..x,
            TauCeti.dysonSeries (-companionMat P lam) s *ᵥ quasiperiodicForcingCLM n m (g s)) := by
  rfl

private lemma continuous_dysonSeries_neg_companionMat {n m : ℕ}
    (P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ) (hP_cont : ∀ k, Continuous (P k)) (lam : ℂ) :
    Continuous (TauCeti.dysonSeries (-companionMat P lam)) :=
  TauCeti.continuous_dysonSeries (continuous_companionMat P lam hP_cont).neg

private lemma memLp_inv_mulVec_forcing {n m : ℕ} (P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ)
    (hP_cont : ∀ k, Continuous (P k)) (lam : ℂ)
    (g : Lp (Vec m) 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    MemLp (fun s ↦ TauCeti.dysonSeries (-companionMat P lam) s *ᵥ
      quasiperiodicForcingCLM n m (g s)) 2 (volume.restrict (Ioo (0 : ℝ) 1)) := by
  let Xinv := TauCeti.dysonSeries (-companionMat P lam)
  have hXinv_cont := continuous_dysonSeries_neg_companionMat P hP_cont lam
  obtain ⟨x₀, _, hx₀⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr zero_le_one)
    hXinv_cont.norm.continuousOn
  let C : ℝ := max ‖Xinv x₀‖ 0
  have hf : MemLp (fun s ↦ quasiperiodicForcingCLM n m (g s)) 2
      (volume.restrict (Ioo (0 : ℝ) 1)) := (quasiperiodicForcingCLM n m).comp_memLp g
  have hXinv_op_cont : Continuous (fun s ↦ mulVecCLM (Fin n × Fin m) (Xinv s)) :=
    (mulVecCLM (Fin n × Fin m)).continuous.comp hXinv_cont
  have hmeas : AEStronglyMeasurable (fun s ↦ Xinv s *ᵥ quasiperiodicForcingCLM n m (g s))
      (volume.restrict (Ioo (0 : ℝ) 1)) :=
    (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := Fin n × Fin m → ℂ)
      (F := Fin n × Fin m → ℂ)).continuous.comp_aestronglyMeasurable₂
      hXinv_op_cont.aestronglyMeasurable hf.aestronglyMeasurable
  refine (Lp.memLp g).of_le_mul (c := C) hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  have hXinv_le : ‖Xinv s‖ ≤ C := (hx₀ (Ioo_subset_Icc_self hs)).trans (le_max_left _ _)
  refine (Matrix.linfty_opNorm_mulVec _ _).trans (mul_le_mul hXinv_le ?_ (norm_nonneg _)
    (le_max_right _ _))
  exact ((quasiperiodicForcingCLM n m).le_opNorm (g s)).trans
    (mul_le_of_le_one_left (norm_nonneg _) (norm_quasiperiodicForcingCLM_le n m))

private lemma integrableOn_inv_mulVec_forcing {n m : ℕ}
    (P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ) (hP_cont : ∀ k, Continuous (P k)) (lam : ℂ)
    (g : Lp (Vec m) 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    IntegrableOn (fun s ↦ TauCeti.dysonSeries (-companionMat P lam) s *ᵥ
      quasiperiodicForcingCLM n m (g s)) (Ioo (0 : ℝ) 1) volume := by
  have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) 1)) := ⟨by simp⟩
  exact (memLp_inv_mulVec_forcing P hP_cont lam g).integrable one_le_two

/-- Continuity of `quasiperiodicResolventVec P t lam g` on `[0, 1]`. -/
theorem continuousOn_quasiperiodicResolventVec {n m : ℕ}
    (P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ) (hP_cont : ∀ k, Continuous (P k)) (t lam : ℂ)
    (g : Lp (Vec m) 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    ContinuousOn (quasiperiodicResolventVec P t lam g) (Icc (0 : ℝ) 1) := by
  have hprim : ContinuousOn (fun x ↦ ∫ s in (0 : ℝ)..x,
      TauCeti.dysonSeries (-companionMat P lam) s *ᵥ quasiperiodicForcingCLM n m (g s))
      (Icc (0 : ℝ) 1) :=
    TauCeti.intervalIntegral.continuousOn_primitive_interval_of_integrableOn_Ioo
      (integrableOn_inv_mulVec_forcing P hP_cont lam g) (left_mem_Icc.mpr zero_le_one)
  have hX_op : ContinuousOn (fun x ↦ mulVecCLM (Fin n × Fin m) (fundMatrix P lam x))
      (Icc (0 : ℝ) 1) :=
    ((mulVecCLM (Fin n × Fin m)).continuous.comp (continuous_fundMatrix P lam hP_cont)).continuousOn
  exact (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := Fin n × Fin m → ℂ)
    (F := Fin n × Fin m → ℂ)).continuous.comp_continuousOn
    (hX_op.prodMk (continuousOn_const.add hprim))

/-- Boundary value of `quasiperiodicResolventVec` at `x = 1`: `W(1) = e^{it} • W(0)` when
`det (fundMatrix P lam 1 - e^{it} I) ≠ 0`. -/
theorem quasiperiodicResolventVec_one {n m : ℕ} (P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ)
    (t lam : ℂ) (hdet : (fundMatrix P lam 1 - Complex.exp (Complex.I * t) • 1).det ≠ 0)
    (g : Lp (Vec m) 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    quasiperiodicResolventVec P t lam g 1 =
      Complex.exp (Complex.I * t) • quasiperiodicResolventVec P t lam g 0 := by
  let X := fundMatrix P lam
  let Xinv := TauCeti.dysonSeries (-companionMat P lam)
  let Mbc := X 1 - Complex.exp (Complex.I * t) • 1
  let I1 : Fin n × Fin m → ℂ :=
    ∫ s in (0 : ℝ)..1, Xinv s *ᵥ quasiperiodicForcingCLM n m (g s)
  let v0 : Fin n × Fin m → ℂ := -(Mbc⁻¹ *ᵥ (X 1 *ᵥ I1))
  have hunit : IsUnit Mbc.det := isUnit_iff_ne_zero.mpr hdet
  have hMbc_v0 : Mbc *ᵥ v0 = -(X 1 *ᵥ I1) := by
    dsimp only [v0]
    rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv Mbc hunit,
      Matrix.one_mulVec]
  have hMbc_expand : Mbc *ᵥ v0 = X 1 *ᵥ v0 - Complex.exp (Complex.I * t) • v0 := by
    dsimp only [Mbc]; rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
  have hW1 : quasiperiodicResolventVec P t lam g 1 = X 1 *ᵥ (v0 + I1) := by rfl
  have hW0 : quasiperiodicResolventVec P t lam g 0 = v0 := by
    dsimp only [v0, Mbc, X, Xinv, I1]
    simp [quasiperiodicResolventVec_def, fundMatrix_zero]
  rw [hW1, hW0, Matrix.mulVec_add]
  ext p
  have hp := congrFun (hMbc_expand.symm.trans hMbc_v0) p
  simp only [Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Pi.add_apply] at hp ⊢
  linear_combination hp

/-- Weak derivative of `quasiperiodicResolventVec P t lam g` on `(0, 1)`. -/
theorem hasWeakLineDerivOn_quasiperiodicResolventVec {n m : ℕ}
    (P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ) (hP_cont : ∀ k, Continuous (P k)) (t lam : ℂ)
    (g : Lp (Vec m) 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    TauCeti.HasWeakLineDerivOn volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩
      (quasiperiodicResolventVec P t lam g)
      (fun x ↦ companionMat P lam x *ᵥ quasiperiodicResolventVec P t lam g x +
        quasiperiodicForcingCLM n m (g x)) 1 := by
  let Xinv := TauCeti.dysonSeries (-companionMat P lam)
  let h : ℝ → Fin n × Fin m → ℂ := fun s ↦ Xinv s *ᵥ quasiperiodicForcingCLM n m (g s)
  let v0 : Fin n × Fin m → ℂ :=
    -((fundMatrix P lam 1 - Complex.exp (Complex.I * t) • 1)⁻¹ *ᵥ
      (fundMatrix P lam 1 *ᵥ ∫ s in (0 : ℝ)..1, h s))
  let V : ℝ → Fin n × Fin m → ℂ := fun x ↦ v0 + ∫ s in (0 : ℝ)..x, h s
  let LX : ℝ → ((Fin n × Fin m → ℂ) →L[ℝ] (Fin n × Fin m → ℂ)) :=
    fun x ↦ mulVecCLM (Fin n × Fin m) (fundMatrix P lam x)
  let LX' : ℝ → ((Fin n × Fin m → ℂ) →L[ℝ] (Fin n × Fin m → ℂ)) :=
    fun x ↦ mulVecCLM (Fin n × Fin m) (companionMat P lam x * fundMatrix P lam x)
  have hLX_cont : Continuous LX :=
    (mulVecCLM (Fin n × Fin m)).continuous.comp (continuous_fundMatrix P lam hP_cont)
  have hLX'_cont : Continuous LX' := (mulVecCLM (Fin n × Fin m)).continuous.comp
    ((continuous_companionMat P lam hP_cont).mul (continuous_fundMatrix P lam hP_cont))
  have hLX_weak : TauCeti.HasWeakLineDerivOn volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ LX LX' 1 := by
    refine TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt
      (hLX_cont.locallyIntegrable.locallyIntegrableOn _)
      (hLX'_cont.locallyIntegrable.locallyIntegrableOn _) fun x _ ↦ ?_
    have hd := ((mulVecCLM (Fin n × Fin m)).hasFDerivAt.comp_hasDerivAt x
      (hasDerivAt_fundMatrix P lam hP_cont x)).hasFDerivAt.hasLineDerivAt (1 : ℝ)
    rwa [ContinuousLinearMap.toSpanSingleton_apply, one_smul] at hd
  have hint : IntegrableOn h (Ioo (0 : ℝ) 1) volume :=
    integrableOn_inv_mulVec_forcing P hP_cont lam g
  have hV_cont : ContinuousOn V (Icc (0 : ℝ) 1) :=
    continuousOn_const.add
      (TauCeti.intervalIntegral.continuousOn_primitive_interval_of_integrableOn_Ioo
        hint (left_mem_Icc.mpr zero_le_one))
  have hV_weak : TauCeti.HasWeakLineDerivOn volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ V h 1 :=
    ((TauCeti.hasWeakLineDerivOn_const (μ := volume) (Ω := ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩)
      (v := (1 : ℝ)) v0).add (TauCeti.hasWeakLineDerivOn_intervalIntegral_left hint)).congr_ae_deriv
      (EventuallyEq.of_eq (zero_add h))
  have : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨one_le_two⟩
  let B := ContinuousLinearMap.id ℝ ((Fin n × Fin m → ℂ) →L[ℝ] (Fin n × Fin m → ℂ))
  have hbilin := hLX_weak.bilin_of_memLp B (p := 2) (p' := 2) (q := 2) (q' := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ENNReal.inv_two_add_inv_two.le ENNReal.inv_two_add_inv_two.le
    ENNReal.inv_two_add_inv_two.le hV_weak
    (fun K hK _ ↦ continuous_memLp_two_of_isCompact hLX_cont hK)
    (fun K hK _ ↦ continuous_memLp_two_of_isCompact hLX'_cont hK)
    (fun K hK hK_sub ↦ continuousOn_memLp_two_of_subset hV_cont hK hK_sub)
    (fun K _ hK_sub ↦ (memLp_inv_mulVec_forcing P hP_cont lam g).mono_measure
      (Measure.restrict_mono hK_sub le_rfl))
  have hderiv_eq : (fun x ↦ B (LX' x) (V x) + B (LX x) (h x)) =
      fun x ↦ companionMat P lam x *ᵥ quasiperiodicResolventVec P t lam g x +
        quasiperiodicForcingCLM n m (g x) := by
    ext x p
    have hinv : fundMatrix P lam x * Xinv x = 1 := by
      rw [fundMatrix_def]
      exact TauCeti.dysonSeriesLeft_mul_dysonSeries_neg (continuous_companionMat P lam hP_cont) x
    have h1 : (companionMat P lam x * fundMatrix P lam x) *ᵥ V x =
        companionMat P lam x *ᵥ (fundMatrix P lam x *ᵥ V x) := (Matrix.mulVec_mulVec _ _ _).symm
    have h2 : fundMatrix P lam x *ᵥ h x = quasiperiodicForcingCLM n m (g x) := by
      dsimp only [h]; rw [Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]
    change ((companionMat P lam x * fundMatrix P lam x) *ᵥ V x +
      fundMatrix P lam x *ᵥ h x) p = _
    rw [h1, h2]; rfl
  exact hderiv_eq ▸ hbilin

/-- Zero-th `Vec m` block of `quasiperiodicResolventVec`, serving as the continuous `[0, 1]`
representative of `(lam • I - T_t)⁻¹ g`. -/
def quasiperiodicResolventSol {n m : ℕ} (P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ) (hn : 0 < n)
    (t lam : ℂ) (g : Lp (Vec m) 2 (volume.restrict (Ioo (0 : ℝ) 1))) (x : ℝ) : Vec m :=
  WithLp.toLp 2 (fun a ↦ quasiperiodicResolventVec P t lam g x (⟨0, hn⟩, a))

/-- Definitional unfolding of `quasiperiodicResolventSol`. -/
theorem quasiperiodicResolventSol_def {n m : ℕ} (P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ)
    (hn : 0 < n) (t lam : ℂ) (g : Lp (Vec m) 2 (volume.restrict (Ioo (0 : ℝ) 1))) (x : ℝ) :
    quasiperiodicResolventSol P hn t lam g x =
      WithLp.toLp 2 (fun a ↦ quasiperiodicResolventVec P t lam g x (⟨0, hn⟩, a)) := by
  rfl

private lemma quasiperiodicResolventVec_add {n m : ℕ}
    (P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ) (hP_cont : ∀ k, Continuous (P k)) (t lam : ℂ)
    (g₁ g₂ : Lp (Vec m) 2 (volume.restrict (Ioo (0 : ℝ) 1))) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) :
    quasiperiodicResolventVec P t lam (g₁ + g₂) x =
      quasiperiodicResolventVec P t lam g₁ x + quasiperiodicResolventVec P t lam g₂ x := by
  let Xinv := TauCeti.dysonSeries (-companionMat P lam)
  let h : Lp (Vec m) 2 (volume.restrict (Ioo (0 : ℝ) 1)) → ℝ → Fin n × Fin m → ℂ :=
    fun g s ↦ Xinv s *ᵥ quasiperiodicForcingCLM n m (g s)
  have hint_g : ∀ g, IntegrableOn (h g) (Ioo (0 : ℝ) 1) volume :=
    integrableOn_inv_mulVec_forcing P hP_cont lam
  have hae : h (g₁ + g₂) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] fun s ↦ h g₁ s + h g₂ s := by
    filter_upwards [Lp.coeFn_add g₁ g₂] with s hs
    have hs' : (g₁ + g₂ : Lp (Vec m) 2 (volume.restrict (Ioo (0 : ℝ) 1))) s = g₁ s + g₂ s := hs
    dsimp only [h]; rw [hs', map_add, Matrix.mulVec_add]
  have hint_eq : ∀ {y : ℝ}, y ∈ Icc (0 : ℝ) 1 →
      ∫ s in (0 : ℝ)..y, h (g₁ + g₂) s =
        (∫ s in (0 : ℝ)..y, h g₁ s) + ∫ s in (0 : ℝ)..y, h g₂ s := fun {y} hy ↦ by
    have hi1 : IntervalIntegrable (h g₁) volume 0 y :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hy.1).mpr
        ((hint_g g₁).mono_set (Ioo_subset_Ioo_right hy.2))
    have hi2 : IntervalIntegrable (h g₂) volume 0 y :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hy.1).mpr
        ((hint_g g₂).mono_set (Ioo_subset_Ioo_right hy.2))
    rw [integral_congr_ae_Ioo_Icc hae hy, intervalIntegral.integral_add hi1 hi2]
  simp only [quasiperiodicResolventVec_def]
  change fundMatrix P lam x *ᵥ (-((fundMatrix P lam 1 - Complex.exp (Complex.I * t) • 1)⁻¹ *ᵥ
    (fundMatrix P lam 1 *ᵥ ∫ s in (0 : ℝ)..1, h (g₁ + g₂) s)) +
    ∫ s in (0 : ℝ)..x, h (g₁ + g₂) s) = _
  rw [hint_eq (right_mem_Icc.mpr zero_le_one), hint_eq hx]
  dsimp only [h, Xinv]
  simp only [Matrix.mulVec_add, Matrix.mulVec_neg, neg_add_rev]
  abel

private lemma quasiperiodicResolventVec_smul {n m : ℕ}
    (P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ) (t lam : ℂ)
    (c : ℂ) (g : Lp (Vec m) 2 (volume.restrict (Ioo (0 : ℝ) 1))) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) :
    quasiperiodicResolventVec P t lam (c • g) x =
      c • quasiperiodicResolventVec P t lam g x := by
  let Xinv := TauCeti.dysonSeries (-companionMat P lam)
  let h : Lp (Vec m) 2 (volume.restrict (Ioo (0 : ℝ) 1)) → ℝ → Fin n × Fin m → ℂ :=
    fun g s ↦ Xinv s *ᵥ quasiperiodicForcingCLM n m (g s)
  have hae : h (c • g) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] fun s ↦ c • h g s := by
    filter_upwards [Lp.coeFn_smul c g] with s hs
    have hs' : (c • g : Lp (Vec m) 2 (volume.restrict (Ioo (0 : ℝ) 1))) s = c • g s := hs
    dsimp only [h]; rw [hs', map_smul, Matrix.mulVec_smul]
  have hint_eq : ∀ {y : ℝ}, y ∈ Icc (0 : ℝ) 1 →
      ∫ s in (0 : ℝ)..y, h (c • g) s = c • ∫ s in (0 : ℝ)..y, h g s := fun {y} hy ↦ by
    rw [integral_congr_ae_Ioo_Icc hae hy, intervalIntegral.integral_smul]
  simp only [quasiperiodicResolventVec_def]
  change fundMatrix P lam x *ᵥ (-((fundMatrix P lam 1 - Complex.exp (Complex.I * t) • 1)⁻¹ *ᵥ
    (fundMatrix P lam 1 *ᵥ ∫ s in (0 : ℝ)..1, h (c • g) s)) +
    ∫ s in (0 : ℝ)..x, h (c • g) s) = _
  rw [hint_eq (right_mem_Icc.mpr zero_le_one), hint_eq hx]
  dsimp only [h, Xinv]
  rw [Matrix.mulVec_smul, Matrix.mulVec_smul, ← smul_neg, ← smul_add, Matrix.mulVec_smul]

private lemma exists_quasiperiodicResolventSol_bound {n m : ℕ}
    (P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ) (hn : 0 < n) (hP_cont : ∀ k, Continuous (P k))
    (t lam : ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (g : Lp (Vec m) 2 (volume.restrict (Ioo (0 : ℝ) 1))) (x : ℝ),
        x ∈ Icc (0 : ℝ) 1 → ‖quasiperiodicResolventSol P hn t lam g x‖ ≤ C * ‖g‖ := by
  let X := fundMatrix P lam
  let Xinv := TauCeti.dysonSeries (-companionMat P lam)
  let Mbc := X 1 - Complex.exp (Complex.I * t) • 1
  obtain ⟨x₁, _, hx₁⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr zero_le_one)
    (continuous_fundMatrix P lam hP_cont).norm.continuousOn
  obtain ⟨x₂, _, hx₂⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr zero_le_one)
    (continuous_dysonSeries_neg_companionMat P hP_cont lam).norm.continuousOn
  let CX : ℝ := max ‖X x₁‖ 0
  let Cinv : ℝ := max ‖Xinv x₂‖ 0
  let CM : ℝ := ‖Mbc⁻¹‖
  let C : ℝ := Real.sqrt m * (CX * (CM * (CX * Cinv) + Cinv))
  refine ⟨C, by positivity, fun g x hx ↦ ?_⟩
  have hInt_bound : ∀ y ∈ Icc (0 : ℝ) 1,
      ‖∫ s in (0 : ℝ)..y, Xinv s *ᵥ quasiperiodicForcingCLM n m (g s)‖ ≤ Cinv * ‖g‖ := by
    intro y hy
    refine (intervalIntegral.norm_integral_le_integral_norm hy.1).trans ?_
    rw [intervalIntegral.integral_of_le hy.1]
    have hint_Ioc : IntegrableOn (fun s ↦ Xinv s *ᵥ quasiperiodicForcingCLM n m (g s))
        (Ioc (0 : ℝ) 1) volume := by
      rw [integrableOn_congr_set_ae Ioo_ae_eq_Ioc.symm]
      exact integrableOn_inv_mulVec_forcing P hP_cont lam g
    have hint_rhs : IntegrableOn (fun s ↦ Cinv * ‖g s‖) (Ioc (0 : ℝ) 1) volume := by
      rw [integrableOn_congr_set_ae Ioo_ae_eq_Ioc.symm]
      have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) 1)) := ⟨by simp⟩
      exact ((Lp.memLp g).integrable one_le_two).norm.const_mul Cinv
    have hle_Ioc : ∫ s in Ioc (0 : ℝ) y, ‖Xinv s *ᵥ quasiperiodicForcingCLM n m (g s)‖ ≤
        ∫ s in Ioc (0 : ℝ) 1, Cinv * ‖g s‖ := by
      refine (setIntegral_mono_set hint_Ioc.norm (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (Eventually.of_forall fun _ hx ↦ Ioc_subset_Ioc_right hy.2 hx)).trans
        (setIntegral_mono_ae_restrict hint_Ioc.norm hint_rhs ?_)
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      have hs_inv : ‖Xinv s‖ ≤ Cinv := (hx₂ (Ioc_subset_Icc_self hs)).trans (le_max_left _ _)
      refine (Matrix.linfty_opNorm_mulVec _ _).trans (mul_le_mul hs_inv ?_ (norm_nonneg _)
        (le_max_right _ _))
      exact ((quasiperiodicForcingCLM n m).le_opNorm (g s)).trans
        (mul_le_of_le_one_left (norm_nonneg _) (norm_quasiperiodicForcingCLM_le n m))
    calc
      ∫ s in Ioc (0 : ℝ) y, ‖Xinv s *ᵥ quasiperiodicForcingCLM n m (g s)‖
          ≤ ∫ s in Ioc (0 : ℝ) 1, Cinv * ‖g s‖ := hle_Ioc
      _ = ∫ s in Ioo (0 : ℝ) 1, Cinv * ‖g s‖ :=
          setIntegral_congr_set (f := fun s ↦ Cinv * ‖g s‖) Ioo_ae_eq_Ioc.symm
      _ = Cinv * ∫ s in Ioo (0 : ℝ) 1, ‖g s‖ := integral_const_mul _ _
      _ ≤ Cinv * ‖g‖ :=
          mul_le_mul_of_nonneg_left (integral_const_Ioo_zero_one_bound g) (le_max_right _ _)
  have hX1 : ‖X 1‖ ≤ CX := (hx₁ (right_mem_Icc.mpr zero_le_one)).trans (le_max_left _ _)
  have hXx : ‖X x‖ ≤ CX := (hx₁ hx).trans (le_max_left _ _)
  have hI1 := hInt_bound 1 (right_mem_Icc.mpr zero_le_one)
  have hv0 : ‖-(Mbc⁻¹ *ᵥ (X 1 *ᵥ ∫ s in (0 : ℝ)..1,
      Xinv s *ᵥ quasiperiodicForcingCLM n m (g s)))‖ ≤ CM * (CX * (Cinv * ‖g‖)) := by
    rw [norm_neg]
    refine (Matrix.linfty_opNorm_mulVec _ _).trans (mul_le_mul_of_nonneg_left
      ((Matrix.linfty_opNorm_mulVec _ _).trans (mul_le_mul hX1 hI1 (norm_nonneg _)
        (le_max_right _ _))) (norm_nonneg _))
  have hW : ‖quasiperiodicResolventVec P t lam g x‖ ≤
      CX * (CM * (CX * Cinv) + Cinv) * ‖g‖ := by
    rw [quasiperiodicResolventVec_def]
    calc
      ‖X x *ᵥ _‖ ≤ ‖X x‖ * ‖_‖ := Matrix.linfty_opNorm_mulVec _ _
      _ ≤ CX * (‖-(Mbc⁻¹ *ᵥ _)‖ + ‖∫ s in (0 : ℝ)..x, _‖) :=
          mul_le_mul hXx (norm_add_le _ _) (norm_nonneg _) (le_max_right _ _)
      _ ≤ CX * (CM * (CX * (Cinv * ‖g‖)) + Cinv * ‖g‖) :=
          mul_le_mul_of_nonneg_left (add_le_add hv0 (hInt_bound x hx)) (le_max_right _ _)
      _ = CX * (CM * (CX * Cinv) + Cinv) * ‖g‖ := by ring
  change ‖projBlockCLM ⟨0, hn⟩ (quasiperiodicResolventVec P t lam g x)‖ ≤ C * ‖g‖
  calc
    ‖projBlockCLM ⟨0, hn⟩ (quasiperiodicResolventVec P t lam g x)‖
        ≤ Real.sqrt m * ‖quasiperiodicResolventVec P t lam g x‖ := norm_projBlockCLM_le _ _
    _ ≤ Real.sqrt m * (CX * (CM * (CX * Cinv) + Cinv) * ‖g‖) :=
        mul_le_mul_of_nonneg_left hW (Real.sqrt_nonneg m)
    _ = C * ‖g‖ := by ring

private lemma memLp_quasiperiodicResolventSol {n m : ℕ}
    (P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ) (hn : 0 < n) (hP_cont : ∀ k, Continuous (P k))
    (t lam : ℂ) (g : Lp (Vec m) 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    MemLp (quasiperiodicResolventSol P hn t lam g) 2 (volume.restrict (Ioo (0 : ℝ) 1)) := by
  have hcont : ContinuousOn (quasiperiodicResolventSol P hn t lam g) (Icc (0 : ℝ) 1) :=
    (projBlockCLM ⟨0, hn⟩).continuous.comp_continuousOn
      (continuousOn_quasiperiodicResolventVec P hP_cont t lam g)
  exact ContinuousOn.memLp_restrict_of_subset_isCompact hcont isCompact_Icc measurableSet_Ioo
    Ioo_subset_Icc_self 2

/-- Bounded linear resolvent operator `(lam • I - T_t)⁻¹` on `L²((0, 1); ℂᵐ)` constructed via
variation of parameters. -/
def quasiperiodicResolvent {n m : ℕ} (P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ) (hn : 0 < n)
    (hP_cont : ∀ k, Continuous (P k)) (t lam : ℂ) :
    Lp (Vec m) 2 (volume.restrict (Ioo (0 : ℝ) 1)) →L[ℂ]
      Lp (Vec m) 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
  let C := (exists_quasiperiodicResolventSol_bound P hn hP_cont t lam).choose
  let hC := (exists_quasiperiodicResolventSol_bound P hn hP_cont t lam).choose_spec
  LinearMap.mkContinuous
    { toFun := fun g ↦ (memLp_quasiperiodicResolventSol P hn hP_cont t lam g).toLp
        (quasiperiodicResolventSol P hn t lam g)
      map_add' := fun g₁ g₂ ↦ by
        rw [← MemLp.toLp_add]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
        have hadd := quasiperiodicResolventVec_add P hP_cont t lam g₁ g₂ (Ioo_subset_Icc_self hx)
        ext a; simp [quasiperiodicResolventSol_def, hadd]
      map_smul' := fun c g ↦ by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
        have hsm := quasiperiodicResolventVec_smul P t lam c g (Ioo_subset_Icc_self hx)
        ext a; simp [quasiperiodicResolventSol_def, hsm] }
    C fun g ↦ by
      have hmem := memLp_quasiperiodicResolventSol P hn hP_cont t lam g
      have hle := hmem.norm_toLp_le_measureReal_rpow_mul (p := 2) (by norm_num) (by simp)
        ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun x hx ↦
          hC.2 g x (Ioo_subset_Icc_self hx)))
      have hvol : volume.real (Ioo (0 : ℝ) 1) ^ (2 : ℝ≥0∞).toReal⁻¹ = 1 := by
        simp [measureReal_def]
      rw [hvol, one_mul] at hle
      exact hle

/-- Almost-everywhere agreement of `quasiperiodicResolvent P hn hP_cont t lam g` with the
variation-of-parameters solution `quasiperiodicResolventSol P hn t lam g` on `(0, 1)`. -/
theorem coeFn_quasiperiodicResolvent_ae {n m : ℕ} (P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ)
    (hn : 0 < n) (hP_cont : ∀ k, Continuous (P k)) (t lam : ℂ)
    (g : Lp (Vec m) 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    (quasiperiodicResolvent P hn hP_cont t lam g : ℝ → Vec m) =ᵐ[
        volume.restrict (Ioo (0 : ℝ) 1)]
      quasiperiodicResolventSol P hn t lam g :=
  (memLp_quasiperiodicResolventSol P hn hP_cont t lam g).coeFn_toLp

/-- Range containment `quasiperiodicResolvent ... g ∈ (quasiperiodicDiffOp P hP_cont t).domain`
and right-inverse identity `(lam • I - T_t) (quasiperiodicResolvent ... g) = g` when
`det (fundMatrix P lam 1 - e^{it} I) ≠ 0`. -/
theorem quasiperiodicResolvent_mem_domain_and_smul_sub {n m : ℕ}
    (P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ) (hn : 0 < n) (hP_cont : ∀ k, Continuous (P k))
    (t lam : ℂ) (hdet : (fundMatrix P lam 1 - Complex.exp (Complex.I * t) • 1).det ≠ 0)
    (g : Lp (Vec m) 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    ∃ hg : quasiperiodicResolvent P hn hP_cont t lam g ∈ (quasiperiodicDiffOp P hP_cont t).domain,
      lam • quasiperiodicResolvent P hn hP_cont t lam g -
        quasiperiodicDiffOp P hP_cont t ⟨quasiperiodicResolvent P hn hP_cont t lam g, hg⟩ = g := by
  let W := quasiperiodicResolventVec P t lam g
  let v : Fin n → ℝ → Vec m := fun k x ↦ projBlockCLM k (W x)
  let w_last : ℝ → Vec m := fun x ↦
    projBlockCLM ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
      (companionMat P lam x *ᵥ W x + quasiperiodicForcingCLM n m (g x))
  let d_fn : Fin (n + 1) → ℝ → Vec m := fun k ↦
    if hk : k.val < n then v ⟨k.val, hk⟩ else w_last
  have hW_cont : ContinuousOn W (Icc (0 : ℝ) 1) :=
    continuousOn_quasiperiodicResolventVec P hP_cont t lam g
  have hv_cont : ∀ k : Fin n, ContinuousOn (v k) (Icc (0 : ℝ) 1) := fun k ↦
    (projBlockCLM k).continuous.comp_continuousOn hW_cont
  have hmem_fn : ∀ k : Fin (n + 1),
      MemLp (d_fn k) 2 (volume.restrict (Ioo (0 : ℝ) 1)) := fun k ↦ by
    dsimp only [d_fn]
    split_ifs with hk
    · exact ContinuousOn.memLp_restrict_of_subset_isCompact (hv_cont ⟨k.val, hk⟩)
        isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self 2
    · have h1_cont : ContinuousOn (fun x ↦
          projBlockCLM ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ (companionMat P lam x *ᵥ W x))
          (Icc (0 : ℝ) 1) :=
        (projBlockCLM ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩).continuous.comp_continuousOn
          ((isBoundedBilinearMap_apply (𝕜 := ℝ) (E := Fin n × Fin m → ℂ)
            (F := Fin n × Fin m → ℂ)).continuous.comp_continuousOn
            (((mulVecCLM (Fin n × Fin m)).continuous.comp
              (continuous_companionMat P lam hP_cont)).continuousOn.prodMk hW_cont))
      have h1_mem : MemLp (fun x ↦
          projBlockCLM ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ (companionMat P lam x *ᵥ W x)) 2
          (volume.restrict (Ioo (0 : ℝ) 1)) :=
        ContinuousOn.memLp_restrict_of_subset_isCompact h1_cont isCompact_Icc
          measurableSet_Ioo Ioo_subset_Icc_self 2
      have h2_mem := ((projBlockCLM ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩).comp
        (quasiperiodicForcingCLM n m)).comp_memLp g
      exact (h1_mem.add h2_mem).ae_eq (Eventually.of_forall fun x ↦ by simp [w_last])
  let d : Fin (n + 1) → Lp (Vec m) 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
    fun k ↦ (hmem_fn k).toLp (d_fn k)
  have hd0 : d 0 = quasiperiodicResolvent P hn hP_cont t lam g := by
    apply Lp.ext
    refine (hmem_fn 0).coeFn_toLp.trans ?_
    have hd0_fn : d_fn 0 = quasiperiodicResolventSol P hn t lam g := by
      dsimp only [d_fn]; split_ifs with hk
      · rfl
      · exact absurd hn hk
    exact hd0_fn ▸ (coeFn_quasiperiodicResolvent_ae P hn hP_cont t lam g).symm
  have hW_weak := hasWeakLineDerivOn_quasiperiodicResolventVec P hP_cont t lam g
  have hd_weak_fn : ∀ k : Fin n,
      TauCeti.HasWeakLineDerivOn volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩
        (d_fn k.castSucc) (d_fn k.succ) 1 := fun k ↦ by
    have hk_proj : TauCeti.HasWeakLineDerivOn volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩
        (fun x ↦ projBlockCLM k (W x))
        (fun x ↦ projBlockCLM k
          (companionMat P lam x *ᵥ W x + quasiperiodicForcingCLM n m (g x))) 1 :=
      hW_weak.clm_comp ((projBlockCLM k).restrictScalars ℝ)
    have hcast_eq : d_fn k.castSucc = fun x ↦ projBlockCLM k (W x) := by
      dsimp only [d_fn]; split_ifs with hk
      · rfl
      · exact absurd k.isLt hk
    have hsucc_eq : d_fn k.succ = fun x ↦
        projBlockCLM k (companionMat P lam x *ᵥ W x + quasiperiodicForcingCLM n m (g x)) := by
      funext x
      dsimp only [d_fn]
      split_ifs with hk
      · ext a
        have hk' : k.val + 1 < n := by simpa only [Fin.val_succ] using hk
        change W x (⟨k.val + 1, hk'⟩, a) =
          (companionMat P lam x *ᵥ W x) (k, a) + quasiperiodicForcingCLM n m (g x) (k, a)
        rw [companionMat_mulVec_of_lt P lam x (W x) hk' a,
          quasiperiodicForcingCLM_apply, quasiperiodicForcing_apply]
        dsimp only
        split_ifs with heq
        · omega
        · rw [add_zero]
      · have hkeq : k.val + 1 = n := by simp only [Fin.val_succ] at hk; omega
        have hk_idx : k = ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ := Fin.ext (by dsimp; omega)
        simp [w_last, hk_idx]
    rwa [hcast_eq, hsucc_eq]
  have hd_weak : ∀ k : Fin n, TauCeti.HasWeakLineDerivOn volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩
      (d k.castSucc) (d k.succ) 1 := fun k ↦
    ((hd_weak_fn k).congr_ae (hmem_fn k.castSucc).coeFn_toLp.symm).congr_ae_deriv
      (hmem_fn k.succ).coeFn_toLp.symm
  have hv_ae : ∀ k : Fin n,
      (d k.castSucc : ℝ → Vec m) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] v k := fun k ↦ by
    have hk_eq : d_fn k.castSucc = v k := by
      dsimp only [d_fn]; split_ifs with hk
      · rfl
      · exact absurd k.isLt hk
    exact hk_eq ▸ (hmem_fn k.castSucc).coeFn_toLp
  have hv_bc : ∀ k : Fin n, v k 1 = Complex.exp (Complex.I * t) • v k 0 := fun k ↦ by
    dsimp only [v, W]
    rw [quasiperiodicResolventVec_one P t lam hdet g, map_smul]
  have hdom : quasiperiodicResolvent P hn hP_cont t lam g ∈
      (quasiperiodicDiffOp P hP_cont t).domain := by
    rw [quasiperiodicDiffOp_domain, mem_quasiperiodicDomain_iff, memQuasiperiodicDomain_iff]
    exact ⟨d, hd0, hd_weak, v, hv_cont, hv_ae, hv_bc⟩
  refine ⟨hdom, ?_⟩
  apply Lp.ext
  let u := quasiperiodicResolvent P hn hP_cont t lam g
  let u' : quasiperiodicDomain n m t := ⟨u, quasiperiodicDiffOp_domain P hP_cont t ▸ hdom⟩
  have hwd : ∀ k : Fin (n + 1), (quasiperiodicWeakDeriv n m t k u' : ℝ → Vec m) =ᵐ[
      volume.restrict (Ioo (0 : ℝ) 1)] d_fn k := fun k ↦ by
    rw [quasiperiodicWeakDeriv_eq u' hd0 hd_weak k]; exact (hmem_fn k).coeFn_toLp
  have hu_ae : (u : ℝ → Vec m) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] v ⟨0, hn⟩ := by
    have h0 := hwd 0
    have hd0_fn : d_fn 0 = v ⟨0, hn⟩ := by
      dsimp only [d_fn]; split_ifs with hk
      · rfl
      · exact absurd hn hk
    rwa [quasiperiodicWeakDeriv_zero, hd0_fn] at h0
  filter_upwards [Lp.coeFn_sub (lam • u) (quasiperiodicDiffOp P hP_cont t ⟨u, hdom⟩),
    Lp.coeFn_smul lam u, coeFn_quasiperiodicDiffOp_ae P hP_cont t ⟨u, hdom⟩, hu_ae,
    ae_all_iff.2 hwd] with x hsub hsmul hop hux hdx
  rw [hsub, Pi.sub_apply, hsmul, Pi.smul_apply, hop]
  ext a
  have h_last_val : (d_fn ⟨n, Nat.lt_succ_self n⟩ x) a = w_last x a := by
    dsimp only [d_fn]; split_ifs with hk
    · omega
    · rfl
  have h_cast_val : ∀ (r : Fin n) (b : Fin m), (d_fn r.castSucc x) b = v r x b := fun r b ↦ by
    dsimp only [d_fn]; split_ifs with hk
    · rfl
    · exact absurd r.isLt hk
  have hn_eq : (⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ : Fin n).val + 1 = n := Nat.sub_add_cancel hn
  rw [PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, PiLp.smul_apply,
    show (quasiperiodicWeakDeriv n m t ⟨n, Nat.lt_succ_self n⟩ u' : ℝ → Vec m) x a =
      w_last x a from (congrArg (fun z : Vec m ↦ z a) (hdx ⟨n, Nat.lt_succ_self n⟩)).trans
        h_last_val]
  have hsum_coord :
      (∑ r : Fin n, Complex.I ^ (r : ℕ) • matCLM (P r.rev x)
        ((quasiperiodicWeakDeriv n m t r.castSucc u' : ℝ → Vec m) x)) a =
      ∑ r : Fin n, Complex.I ^ (r : ℕ) * ∑ b : Fin m, P r.rev x a b * W x (r, b) := by
    rw [show (∑ r : Fin n, Complex.I ^ (r : ℕ) • matCLM (P r.rev x)
          ((quasiperiodicWeakDeriv n m t r.castSucc u' : ℝ → Vec m) x)) a =
        ∑ r : Fin n, (Complex.I ^ (r : ℕ) • matCLM (P r.rev x)
          ((quasiperiodicWeakDeriv n m t r.castSucc u' : ℝ → Vec m) x)) a from
      map_sum (EuclideanSpace.proj (𝕜 := ℂ) a) _ Finset.univ]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [PiLp.smul_apply, smul_eq_mul, matCLM_apply_coord]
    congr 1
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have hr := congrArg (fun z : Vec m ↦ z b) (hdx r.castSucc)
    rw [h_cast_val r b] at hr; rw [hr]; rfl
  rw [hsum_coord, show u x a = W x (⟨0, hn⟩, a) from congrArg (fun z : Vec m ↦ z a) hux]
  dsimp only [w_last, projBlockCLM]
  change lam * W x (⟨0, hn⟩, a) -
      (Complex.I ^ n * (companionMat P lam x *ᵥ W x + quasiperiodicForcingCLM n m (g x))
        (⟨n - 1, Nat.sub_lt hn zero_lt_one⟩, a) +
      ∑ r : Fin n, Complex.I ^ (r : ℕ) * ∑ b : Fin m, P r.rev x a b * W x (r, b)) = g x a
  rw [Pi.add_apply, companionMat_mulVec_of_eq P lam x (W x) hn_eq a,
    quasiperiodicForcingCLM_apply, quasiperiodicForcing_apply, hn_eq, ite_eq_left rfl]
  calc
    lam * W x (⟨0, hn⟩, a) -
      (Complex.I ^ n * ((-Complex.I) ^ n * (lam * W x (⟨0, hn⟩, a) -
        ∑ r : Fin n, Complex.I ^ (r : ℕ) * ∑ b : Fin m, P r.rev x a b * W x (r, b)) +
        -((-Complex.I) ^ n * g x a)) +
      ∑ r : Fin n, Complex.I ^ (r : ℕ) * ∑ b : Fin m, P r.rev x a b * W x (r, b))
      = lam * W x (⟨0, hn⟩, a) -
        ((Complex.I ^ n * (-Complex.I) ^ n) * (lam * W x (⟨0, hn⟩, a) -
          ∑ r : Fin n, Complex.I ^ (r : ℕ) * ∑ b : Fin m, P r.rev x a b * W x (r, b)) -
          (Complex.I ^ n * (-Complex.I) ^ n) * g x a +
        ∑ r : Fin n, Complex.I ^ (r : ℕ) * ∑ b : Fin m, P r.rev x a b * W x (r, b)) := by ring
    _ = g x a := by rw [neg_I_pow_mul_I_pow_qs n]; ring

end ResolventConstruction

/-! ### 3. Eigenpair Uniqueness, Resolvent Set, and Spectral Characterization -/

section SpectralCharacterization

private lemma eq_fundMatrix_mulVec_of_quasiperiodicDiffOp_eq_smul {n m : ℕ}
    (P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ) (hn : 0 < n) (hP_cont : ∀ k, Continuous (P k))
    (t lam : ℂ) (z : (quasiperiodicDiffOp P hP_cont t).domain)
    (hz : quasiperiodicDiffOp P hP_cont t z =
      lam • (z : Lp (Vec m) 2 (volume.restrict (Ioo (0 : ℝ) 1)))) :
    let z' : quasiperiodicDomain n m t := ⟨z.1, quasiperiodicDiffOp_domain P hP_cont t ▸ z.2⟩
    let V0 : Fin n × Fin m → ℂ := fun p ↦ quasiperiodicRep n m t p.1 z' 0 p.2
    (fundMatrix P lam 1 - Complex.exp (Complex.I * t) • 1) *ᵥ V0 = 0 ∧
      ((z.1 : ℝ → Vec m) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
        fun x ↦ WithLp.toLp 2 (fun a ↦ (fundMatrix P lam x *ᵥ V0) (⟨0, hn⟩, a))) := by
  intro z' V0
  let v : Fin n → ℝ → Vec m := fun k ↦ quasiperiodicRep n m t k z'
  have hv_cont : ∀ k : Fin n, ContinuousOn (v k) (Icc 0 1) :=
    fun k ↦ continuousOn_quasiperiodicRep n m t k z'
  have hv_ae : ∀ k : Fin n,
      (quasiperiodicWeakDeriv n m t k.castSucc z' : ℝ → Vec m) =ᵐ[
        volume.restrict (Ioo (0 : ℝ) 1)] v k :=
    fun k ↦ quasiperiodicWeakDeriv_ae_eq_quasiperiodicRep n m t k z'
  let w_n : ℝ → Vec m := fun x ↦ (-Complex.I) ^ n •
    (lam • v ⟨0, hn⟩ x - ∑ r : Fin n, Complex.I ^ (r : ℕ) • matCLM (P r.rev x) (v r x))
  have hwn_ae :
      (quasiperiodicWeakDeriv n m t ⟨n, Nat.lt_succ_self n⟩ z' : ℝ → Vec m) =ᵐ[
        volume.restrict (Ioo (0 : ℝ) 1)] w_n := by
    have h0 : (z.1 : ℝ → Vec m) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] v ⟨0, hn⟩ := by
      have h0' := hv_ae ⟨0, hn⟩
      rwa [show (⟨0, hn⟩ : Fin n).castSucc = 0 from rfl, quasiperiodicWeakDeriv_zero] at h0'
    have h2 : (quasiperiodicDiffOp P hP_cont t z : ℝ → Vec m) =ᵐ[
        volume.restrict (Ioo (0 : ℝ) 1)] fun x ↦ lam • z.1 x := by
      rw [hz]; exact Lp.coeFn_smul lam z.1
    filter_upwards [coeFn_quasiperiodicDiffOp_ae P hP_cont t z, h2, h0,
      ae_all_iff.2 hv_ae] with x hx1 hx2 hx0 hxr
    have hx_eq : Complex.I ^ n •
        (quasiperiodicWeakDeriv n m t ⟨n, Nat.lt_succ_self n⟩ z' : ℝ → Vec m) x +
        ∑ r : Fin n, Complex.I ^ (r : ℕ) • matCLM (P r.rev x) (v r x) = lam • v ⟨0, hn⟩ x := by
      rw [← hx0, ← hx2, hx1]
      exact congrArg (_ + ·) (Finset.sum_congr rfl fun r _ ↦ by rw [hxr r])
    ext a
    have heq := congrArg (fun u : Vec m ↦ u a) (eq_sub_of_add_eq hx_eq)
    rw [PiLp.smul_apply, smul_eq_mul] at heq
    change (quasiperiodicWeakDeriv n m t ⟨n, Nat.lt_succ_self n⟩ z' : ℝ → Vec m) x a =
      ((-Complex.I) ^ n • (lam • v ⟨0, hn⟩ x -
        ∑ r : Fin n, Complex.I ^ (r : ℕ) • matCLM (P r.rev x) (v r x))) a
    rw [PiLp.smul_apply, smul_eq_mul, ← heq, ← mul_assoc, mul_comm ((-Complex.I) ^ n),
      neg_I_pow_mul_I_pow_qs n, one_mul]
  let V : ℝ → Fin n × Fin m → ℂ := fun x p ↦ v p.1 x p.2
  have hV_cont : ContinuousOn V (Icc (0 : ℝ) 1) := continuousOn_pi.mpr fun ⟨k, a⟩ ↦
    ((EuclideanSpace.proj (𝕜 := ℂ) a).continuous).comp_continuousOn (hv_cont k)
  have hV_weak : TauCeti.HasWeakLineDerivOn volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩
      V (fun x ↦ companionMat P lam x *ᵥ V x) 1 := by
    refine hasWeakLineDerivOn_pi_of_coord fun ⟨k, a⟩ ↦ ?_
    have hw_k := quasiperiodicWeakDeriv_hasWeakLineDerivOn n m t z' k
    let hproj : Vec m →L[ℝ] ℂ := (EuclideanSpace.proj (𝕜 := ℂ) a).restrictScalars ℝ
    by_cases hk : k.val + 1 < n
    · have hw_v := ((hw_k.congr_ae (hv_ae k)).congr_ae_deriv
        ((show k.succ = (⟨k.val + 1, hk⟩ : Fin n).castSucc from rfl) ▸
          hv_ae ⟨k.val + 1, hk⟩)).clm_comp hproj
      refine hw_v.congr_ae_deriv (Eventually.of_forall fun x ↦ ?_)
      change v ⟨k.val + 1, hk⟩ x a = (companionMat P lam x *ᵥ V x) (k, a)
      rw [companionMat_mulVec_of_lt P lam x (V x) hk a]
    · have hkeq : k.val + 1 = n := by omega
      have hk_succ : k.succ = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hkeq
      have hw_v := ((hw_k.congr_ae (hv_ae k)).congr_ae_deriv
        (hk_succ ▸ hwn_ae)).clm_comp hproj
      refine hw_v.congr_ae_deriv (Eventually.of_forall fun x ↦ ?_)
      change w_n x a = (companionMat P lam x *ᵥ V x) (k, a)
      rw [companionMat_mulVec_of_eq P lam x (V x) hkeq a]
      simp [w_n, V, Matrix.mulVec, dotProduct]
  let Xinv := TauCeti.dysonSeries (-companionMat P lam)
  let LXinv : ℝ → ((Fin n × Fin m → ℂ) →L[ℝ] (Fin n × Fin m → ℂ)) :=
    fun x ↦ mulVecCLM (Fin n × Fin m) (Xinv x)
  let LXinv' : ℝ → ((Fin n × Fin m → ℂ) →L[ℝ] (Fin n × Fin m → ℂ)) :=
    fun x ↦ mulVecCLM (Fin n × Fin m) (Xinv x * (-companionMat P lam x))
  have hXinv_cont := continuous_dysonSeries_neg_companionMat P hP_cont lam
  have hLXinv_cont : Continuous LXinv := (mulVecCLM (Fin n × Fin m)).continuous.comp hXinv_cont
  have hLXinv'_cont : Continuous LXinv' := (mulVecCLM (Fin n × Fin m)).continuous.comp
    (hXinv_cont.mul (continuous_companionMat P lam hP_cont).neg)
  have hLXinv_weak :
      TauCeti.HasWeakLineDerivOn volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ LXinv LXinv' 1 := by
    refine TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt
      (hLXinv_cont.locallyIntegrable.locallyIntegrableOn _)
      (hLXinv'_cont.locallyIntegrable.locallyIntegrableOn _) fun x _ ↦ ?_
    have hd := ((mulVecCLM (Fin n × Fin m)).hasFDerivAt.comp_hasDerivAt x
      (TauCeti.hasDerivAt_dysonSeries (continuous_companionMat P lam hP_cont).neg x)
      ).hasFDerivAt.hasLineDerivAt (1 : ℝ)
    rwa [ContinuousLinearMap.toSpanSingleton_apply, one_smul] at hd
  have hAV_cont : ContinuousOn (fun x ↦ companionMat P lam x *ᵥ V x) (Icc (0 : ℝ) 1) :=
    (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := Fin n × Fin m → ℂ)
      (F := Fin n × Fin m → ℂ)).continuous.comp_continuousOn
      (((mulVecCLM (Fin n × Fin m)).continuous.comp
        (continuous_companionMat P lam hP_cont)).continuousOn.prodMk hV_cont)
  have : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨one_le_two⟩
  let B := ContinuousLinearMap.id ℝ ((Fin n × Fin m → ℂ) →L[ℝ] (Fin n × Fin m → ℂ))
  have hbilin := (hLXinv_weak.bilin_of_memLp B (p := 2) (p' := 2) (q := 2) (q' := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ENNReal.inv_two_add_inv_two.le ENNReal.inv_two_add_inv_two.le
    ENNReal.inv_two_add_inv_two.le hV_weak
    (fun K hK _ ↦ continuous_memLp_two_of_isCompact hLXinv_cont hK)
    (fun K hK _ ↦ continuous_memLp_two_of_isCompact hLXinv'_cont hK)
    (fun K hK hK_sub ↦ continuousOn_memLp_two_of_subset hV_cont hK hK_sub)
    (fun K hK hK_sub ↦ continuousOn_memLp_two_of_subset hAV_cont hK hK_sub)).congr_ae_deriv
    (Eventually.of_forall fun x ↦ by
      change (Xinv x * (-companionMat P lam x)) *ᵥ V x +
        Xinv x *ᵥ (companionMat P lam x *ᵥ V x) = 0
      rw [Matrix.mul_neg, Matrix.neg_mulVec, Matrix.mulVec_mulVec, neg_add_cancel])
  obtain ⟨c, hc_ae⟩ := hbilin.exists_ae_eq_const
  have hc_eq : EqOn (fun x ↦ Xinv x *ᵥ V x) (fun _ ↦ c) (Icc (0 : ℝ) 1) := by
    have hprod_cont : ContinuousOn (fun x ↦ Xinv x *ᵥ V x) (Icc (0 : ℝ) 1) :=
      (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := Fin n × Fin m → ℂ)
        (F := Fin n × Fin m → ℂ)).continuous.comp_continuousOn
        (hLXinv_cont.continuousOn.prodMk hV_cont)
    rw [restrict_Ioo_eq_restrict_Icc] at hc_ae
    exact Measure.eqOn_Icc_of_ae_eq volume zero_ne_one hc_ae hprod_cont continuousOn_const
  have hV_eq : ∀ x ∈ Icc (0 : ℝ) 1, V x = fundMatrix P lam x *ᵥ V0 := by
    have hc0 : V 0 = c := by
      have h0 := hc_eq (left_mem_Icc.mpr zero_le_one)
      have hinv0 : Xinv 0 = 1 := TauCeti.dysonSeries_zero (-companionMat P lam)
      simpa [hinv0] using h0
    intro x hx
    have hx_inv : Xinv x *ᵥ V x = V 0 := (hc_eq hx).trans hc0.symm
    have hleft : fundMatrix P lam x * Xinv x = 1 := by
      rw [fundMatrix_def]
      exact TauCeti.dysonSeriesLeft_mul_dysonSeries_neg (continuous_companionMat P lam hP_cont) x
    calc
      V x = (fundMatrix P lam x * Xinv x) *ᵥ V x := by rw [hleft, Matrix.one_mulVec]
      _ = fundMatrix P lam x *ᵥ (Xinv x *ᵥ V x) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = fundMatrix P lam x *ᵥ V0 := by rw [hx_inv]
  refine ⟨?_, ?_⟩
  · have hV1 : V 1 = Complex.exp (Complex.I * t) • V 0 := by
      ext ⟨k, a⟩; exact congrArg (fun u : Vec m ↦ u a) (quasiperiodicRep_one n m t k z')
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      ← hV_eq 1 (right_mem_Icc.mpr zero_le_one), hV1, sub_self]
  · have h0_ae : (z.1 : ℝ → Vec m) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] v ⟨0, hn⟩ := by
      have h0' := hv_ae ⟨0, hn⟩
      rwa [show (⟨0, hn⟩ : Fin n).castSucc = 0 from rfl, quasiperiodicWeakDeriv_zero] at h0'
    filter_upwards [h0_ae, ae_restrict_mem measurableSet_Ioo] with x hx hx_mem
    rw [hx]; ext a
    exact congrFun (hV_eq x (Ioo_subset_Icc_self hx_mem)) (⟨0, hn⟩, a)

/-- Left-inverse identity `quasiperiodicResolvent P hn hP_cont t lam (lam • x - T_t x) = x` for
`x ∈ D(T_t)` when `det (fundMatrix P lam 1 - e^{it} I) ≠ 0`. -/
theorem apply_smul_sub_quasiperiodicResolvent {n m : ℕ}
    (P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ) (hn : 0 < n) (hP_cont : ∀ k, Continuous (P k))
    (t lam : ℂ) (hdet : (fundMatrix P lam 1 - Complex.exp (Complex.I * t) • 1).det ≠ 0)
    (x : (quasiperiodicDiffOp P hP_cont t).domain) :
    quasiperiodicResolvent P hn hP_cont t lam
        (lam • (x : Lp (Vec m) 2 (volume.restrict (Ioo (0 : ℝ) 1))) -
          quasiperiodicDiffOp P hP_cont t x) =
      (x : Lp (Vec m) 2 (volume.restrict (Ioo (0 : ℝ) 1))) := by
  let T := quasiperiodicDiffOp P hP_cont t
  let R := quasiperiodicResolvent P hn hP_cont t lam
  let y := lam • (x : Lp (Vec m) 2 (volume.restrict (Ioo (0 : ℝ) 1))) - T x
  obtain ⟨hy_dom, hy_right⟩ :=
    quasiperiodicResolvent_mem_domain_and_smul_sub P hn hP_cont t lam hdet y
  let z : T.domain := ⟨R y, hy_dom⟩ - x
  have hz_eq : T z = lam • (z : Lp (Vec m) 2 (volume.restrict (Ioo (0 : ℝ) 1))) := by
    have hsub : T z = T ⟨R y, hy_dom⟩ - T x := LinearPMap.map_sub T ⟨R y, hy_dom⟩ x
    have h1 : T ⟨R y, hy_dom⟩ = lam • R y - y :=
      (sub_eq_of_eq_add' (eq_add_of_sub_eq hy_right)).symm
    rw [hsub, h1]
    dsimp only [y]
    rw [Submodule.coe_sub, smul_sub]
    abel
  obtain ⟨hbc, hae⟩ :=
    eq_fundMatrix_mulVec_of_quasiperiodicDiffOp_eq_smul P hn hP_cont t lam z hz_eq
  let Mbc := fundMatrix P lam 1 - Complex.exp (Complex.I * t) • 1
  have hunit : IsUnit Mbc.det := isUnit_iff_ne_zero.mpr hdet
  have hV0 : (fun p : Fin n × Fin m ↦
      quasiperiodicRep n m t p.1
        ⟨z.1, quasiperiodicDiffOp_domain P hP_cont t ▸ z.2⟩ 0 p.2) = 0 := by
    calc
      _ = (Mbc⁻¹ * Mbc) *ᵥ _ := by
          rw [Matrix.nonsing_inv_mul Mbc hunit, Matrix.one_mulVec]
      _ = Mbc⁻¹ *ᵥ (Mbc *ᵥ _) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [hbc, Matrix.mulVec_zero]
  have hz0 : (z : Lp (Vec m) 2 (volume.restrict (Ioo (0 : ℝ) 1))) = 0 := by
    apply Lp.ext
    refine hae.trans ?_
    filter_upwards [Lp.coeFn_zero (Vec m) 2 (volume.restrict (Ioo (0 : ℝ) 1))] with s hs0
    rw [hs0, hV0, Matrix.mulVec_zero]; ext a; rfl
  exact sub_eq_zero.mp hz0

/-- Resolvent predicate `IsResolventAt (quasiperiodicDiffOp P hP_cont t) lam R` for the
variation-of-parameters operator `quasiperiodicResolvent P hn hP_cont t lam` when
`det (fundMatrix P lam 1 - e^{it} I) ≠ 0`. -/
theorem isResolventAt_quasiperiodicResolvent {n m : ℕ}
    (P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ) (hn : 0 < n) (hP_cont : ∀ k, Continuous (P k))
    (t lam : ℂ) (hdet : (fundMatrix P lam 1 - Complex.exp (Complex.I * t) • 1).det ≠ 0) :
    LinearPMap.IsResolventAt (quasiperiodicDiffOp P hP_cont t) lam
      (quasiperiodicResolvent P hn hP_cont t lam) where
  mem_domain g := (quasiperiodicResolvent_mem_domain_and_smul_sub P hn hP_cont t lam hdet g).1
  smul_sub_apply g :=
    (quasiperiodicResolvent_mem_domain_and_smul_sub P hn hP_cont t lam hdet g).2
  apply_smul_sub x := apply_smul_sub_quasiperiodicResolvent P hn hP_cont t lam hdet x

/-- Non-vanishing of `det (fundMatrix P lam 1 - e^{it} I)` places `lam` in the resolvent set of
`quasiperiodicDiffOp P hP_cont t`. -/
theorem mem_resolventSet_quasiperiodicDiffOp_of_det_ne_zero {n m : ℕ}
    (P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ) (hn : 0 < n) (hP_cont : ∀ k, Continuous (P k))
    (t lam : ℂ) (hdet : (fundMatrix P lam 1 - Complex.exp (Complex.I * t) • 1).det ≠ 0) :
    lam ∈ (quasiperiodicDiffOp P hP_cont t).resolventSet :=
  (isResolventAt_quasiperiodicResolvent P hn hP_cont t lam hdet).mem_resolventSet

/-- Identification of the canonical resolvent `(quasiperiodicDiffOp P hP_cont t).resolvent lam` with
`quasiperiodicResolvent P hn hP_cont t lam` when `det (fundMatrix P lam 1 - e^{it} I) ≠ 0`. -/
theorem quasiperiodicResolvent_eq_resolvent {n m : ℕ}
    (P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ) (hn : 0 < n) (hP_cont : ∀ k, Continuous (P k))
    (t lam : ℂ) (hdet : (fundMatrix P lam 1 - Complex.exp (Complex.I * t) • 1).det ≠ 0) :
    quasiperiodicResolvent P hn hP_cont t lam =
      (quasiperiodicDiffOp P hP_cont t).resolvent lam :=
  ((quasiperiodicDiffOp P hP_cont t).resolvent_eq_of_isResolventAt
    (isResolventAt_quasiperiodicResolvent P hn hP_cont t lam hdet)).symm

private theorem isEigenpair_of_det_sub_eq_zero {n m : ℕ}
    (P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ) (hn : 0 < n) (hP_cont : ∀ k, Continuous (P k))
    (t lam : ℂ) (hdet : (fundMatrix P lam 1 - Complex.exp (Complex.I * t) • 1).det = 0) :
    lam ∈ (quasiperiodicDiffOp P hP_cont t).pointSpectrum := by
  obtain ⟨v, hv_ne, hv_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hv_monodromy : fundMatrix P lam 1 *ᵥ v = Complex.exp (Complex.I * t) • v := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hv_ker
    exact hv_ker
  let ySol := (solSubmoduleEquiv P hn hP_cont lam).symm v
  let y : ℝ → Vec m := ySol.1
  have hy_ode : IsODESolution P lam y := mem_solSubmodule_iff.mp ySol.2
  have hy_ne : y ≠ 0 := fun hy0 ↦ hv_ne <| by
    have hv_eq : solSubmoduleEquiv P hn hP_cont lam ySol = v :=
      (solSubmoduleEquiv P hn hP_cont lam).apply_symm_apply v
    have hySol0 : ySol = 0 := Subtype.ext hy0
    rw [← hv_eq, hySol0, map_zero]
  have hjet1 : jetVec (n := n) y 1 = Complex.exp (Complex.I * t) • jetVec (n := n) y 0 := by
    rw [jetVec_solSubmoduleEquiv_symm, hv_monodromy, jetVec_solSubmoduleEquiv_symm,
      fundMatrix_zero, Matrix.one_mulVec]
  have hy_cont_k : ∀ k : Fin (n + 1), Continuous (iteratedDeriv (k : ℕ) y) := fun k ↦
    (contDiff_of_isODESolution hn hP_cont hy_ode).continuous_iteratedDeriv k.val
      (by exact_mod_cast Nat.le_of_lt_succ k.isLt)
  have hmem_k : ∀ k : Fin (n + 1),
      MemLp (iteratedDeriv (k : ℕ) y) 2 (volume.restrict (Ioo (0 : ℝ) 1)) := fun k ↦
    ContinuousOn.memLp_restrict_of_subset_isCompact (hy_cont_k k).continuousOn isCompact_Icc
      measurableSet_Ioo Ioo_subset_Icc_self 2
  let d : Fin (n + 1) → Lp (Vec m) 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
    fun k ↦ (hmem_k k).toLp (iteratedDeriv (k : ℕ) y)
  have hd_weak : ∀ k : Fin n, TauCeti.HasWeakLineDerivOn volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩
      (d k.castSucc) (d k.succ) 1 := fun k ↦ by
    have hweak : TauCeti.HasWeakLineDerivOn volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩
        (iteratedDeriv (k : ℕ) y) (iteratedDeriv (k.val + 1) y) 1 := by
      refine TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt
        ((hy_cont_k k.castSucc).locallyIntegrable.locallyIntegrableOn _)
        ((hy_cont_k k.succ).locallyIntegrable.locallyIntegrableOn _) fun x _ ↦ ?_
      rw [iteratedDeriv_succ]
      simpa using ((isODESolution_iff.mp hy_ode).1 k x).hasDerivAt.hasFDerivAt.hasLineDerivAt 1
    exact (hweak.congr_ae (hmem_k k.castSucc).coeFn_toLp.symm).congr_ae_deriv
      (hmem_k k.succ).coeFn_toLp.symm
  have hdom : d 0 ∈ (quasiperiodicDiffOp P hP_cont t).domain := by
    rw [quasiperiodicDiffOp_domain, mem_quasiperiodicDomain_iff, memQuasiperiodicDomain_iff]
    refine ⟨d, rfl, hd_weak, fun k ↦ iteratedDeriv (k : ℕ) y,
      fun k ↦ (hy_cont_k k.castSucc).continuousOn, fun k ↦ (hmem_k k.castSucc).coeFn_toLp,
      fun k ↦ ?_⟩
    ext a; simpa [jetVec_apply] using congrFun hjet1 (k, a)
  have h0_coe : (d 0 : ℝ → Vec m) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] iteratedDeriv 0 y :=
    (hmem_k 0).coeFn_toLp
  have h0_ae : (d 0 : ℝ → Vec m) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] y := by
    filter_upwards [h0_coe] with x hx; simpa [iteratedDeriv_zero] using hx
  have hf_ne : d 0 ≠ 0 := fun h0 ↦ hy_ne <| eq_zero_of_isODESolution_ae_eq_zero_Ioo hn hP_cont
    hy_ode (by
      filter_upwards [h0_ae, h0 ▸ Lp.coeFn_zero (Vec m) 2 (volume.restrict (Ioo (0 : ℝ) 1))] with
        x hx hx0; exact hx.symm.trans hx0)
  refine LinearPMap.mem_pointSpectrum_iff.mpr ⟨⟨d 0, hdom⟩, hf_ne, ?_⟩
  apply Lp.ext
  let u' : quasiperiodicDomain n m t := ⟨d 0, quasiperiodicDiffOp_domain P hP_cont t ▸ hdom⟩
  have hwd : ∀ k : Fin (n + 1), (quasiperiodicWeakDeriv n m t k u' : ℝ → Vec m) =ᵐ[
      volume.restrict (Ioo (0 : ℝ) 1)] iteratedDeriv (k : ℕ) y := fun k ↦ by
    rw [quasiperiodicWeakDeriv_eq u' rfl hd_weak k]; exact (hmem_k k).coeFn_toLp
  filter_upwards [coeFn_quasiperiodicDiffOp_ae P hP_cont t ⟨d 0, hdom⟩, ae_all_iff.2 hwd,
    Lp.coeFn_smul lam (d 0), h0_ae] with x hx1 hdx hsmul hyx
  rw [hx1, hsmul, Pi.smul_apply, hyx]
  have h_ode := (isODESolution_iff.mp hy_ode).2 x
  rw [diffExpr_def] at h_ode
  rw [← h_ode]
  congr 1
  · rw [hdx ⟨n, Nat.lt_succ_self n⟩]
  · refine Finset.sum_congr rfl fun r _ ↦ ?_
    simpa only [Fin.val_castSucc] using
      congrArg (fun w ↦ Complex.I ^ (r : ℕ) • matCLM (P r.rev x) w) (hdx r.castSucc)

/-- Point-spectrum characterization of the quasiperiodic differential operator `T_t`:
`lam ∈ T_t.pointSpectrum` if and only if `exp(i t) ∈ floquetMultipliers P lam`. -/
theorem mem_pointSpectrum_quasiperiodicDiffOp_iff {n m : ℕ}
    (P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ) (hn : 0 < n) (hP_cont : ∀ k, Continuous (P k))
    (t lam : ℂ) :
    lam ∈ (quasiperiodicDiffOp P hP_cont t).pointSpectrum ↔
      Complex.exp (Complex.I * t) ∈ floquetMultipliers P lam := by
  rw [mem_floquetMultipliers_iff]
  constructor
  · intro hpt
    by_contra hdet
    exact (LinearPMap.mem_spectrum_iff _ _).mp
      ((quasiperiodicDiffOp P hP_cont t).pointSpectrum_subset_spectrum hpt)
      (mem_resolventSet_quasiperiodicDiffOp_of_det_ne_zero P hn hP_cont t lam hdet)
  · exact isEigenpair_of_det_sub_eq_zero P hn hP_cont t lam

/-- Spectrum characterization of the quasiperiodic differential operator `T_t`:
`lam ∈ T_t.spectrum` if and only if `det (fundMatrix P lam 1 - exp(i t) • 1) = 0`. -/
theorem mem_spectrum_quasiperiodicDiffOp_iff {n m : ℕ}
    (P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ) (hn : 0 < n) (hP_cont : ∀ k, Continuous (P k))
    (t lam : ℂ) :
    lam ∈ (quasiperiodicDiffOp P hP_cont t).spectrum ↔
      (fundMatrix P lam 1 - Complex.exp (Complex.I * t) • 1).det = 0 := by
  constructor
  · intro hspec
    by_contra hdet
    exact (LinearPMap.mem_spectrum_iff _ _).mp hspec
      (mem_resolventSet_quasiperiodicDiffOp_of_det_ne_zero P hn hP_cont t lam hdet)
  · intro hdet
    exact (quasiperiodicDiffOp P hP_cont t).pointSpectrum_subset_spectrum
      (isEigenpair_of_det_sub_eq_zero P hn hP_cont t lam hdet)

/-- The spectrum of the quasiperiodic differential operator `T_t` consists entirely of eigenvalues:
`T_t.spectrum = T_t.pointSpectrum`. -/
theorem spectrum_quasiperiodicDiffOp_eq_pointSpectrum {n m : ℕ}
    (P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ) (hn : 0 < n) (hP_cont : ∀ k, Continuous (P k))
    (t : ℂ) :
    (quasiperiodicDiffOp P hP_cont t).spectrum =
      (quasiperiodicDiffOp P hP_cont t).pointSpectrum := by
  ext lam
  rw [mem_spectrum_quasiperiodicDiffOp_iff P hn hP_cont t lam,
    mem_pointSpectrum_quasiperiodicDiffOp_iff P hn hP_cont t lam, mem_floquetMultipliers_iff]

/-- Characteristic-determinant characterization of `T_t.spectrum` in terms of the canonical
`m × m` matrix fundamental solutions `fundMatrixSol`. -/
theorem mem_spectrum_quasiperiodicDiffOp_iff_det_fundMatrixSol {n m : ℕ}
    (P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ) (hn : 0 < n) (hP_cont : ∀ k, Continuous (P k))
    (t lam : ℂ) :
    lam ∈ (quasiperiodicDiffOp P hP_cont t).spectrum ↔
      (Matrix.of fun νa jb : Fin n × Fin m ↦
        (iteratedDeriv (νa.1 : ℕ) (fundMatrixSol P lam jb.1) 1 -
          Complex.exp (Complex.I * t) •
            iteratedDeriv (νa.1 : ℕ) (fundMatrixSol P lam jb.1) 0) νa.2 jb.2).det = 0 := by
  rw [mem_spectrum_quasiperiodicDiffOp_iff P hn hP_cont t lam,
    det_fundMatrixSol_eq_det_fundMatrix_sub P hP_cont lam (Complex.exp (Complex.I * t))]

/-- Transpose-indexed characteristic-determinant characterization of `T_t.spectrum` in terms of
the canonical `m × m` matrix fundamental solutions `fundMatrixSol`. -/
theorem mem_spectrum_quasiperiodicDiffOp_iff_det_fundMatrixSol_transpose {n m : ℕ}
    (P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ) (hn : 0 < n) (hP_cont : ∀ k, Continuous (P k))
    (t lam : ℂ) :
    lam ∈ (quasiperiodicDiffOp P hP_cont t).spectrum ↔
      (Matrix.of fun jb νa : Fin n × Fin m ↦
        (iteratedDeriv (νa.1 : ℕ) (fundMatrixSol P lam jb.1) 1 -
          Complex.exp (Complex.I * t) •
            iteratedDeriv (νa.1 : ℕ) (fundMatrixSol P lam jb.1) 0) νa.2 jb.2).det = 0 := by
  rw [mem_spectrum_quasiperiodicDiffOp_iff P hn hP_cont t lam,
    det_fundMatrixSol_transpose_eq_det_fundMatrix_sub P hP_cont lam (Complex.exp (Complex.I * t))]

end SpectralCharacterization

end Papers.arxiv_2303_08703

end
