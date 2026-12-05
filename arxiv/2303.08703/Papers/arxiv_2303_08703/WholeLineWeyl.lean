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

public import Papers.arxiv_2303_08703.WholeLineMaximal
public import Papers.arxiv_2303_08703.QuasiperiodicSpectrum

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import TauCeti.Analysis.Sobolev.WeakDeriv.Bilinear.Holder
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Primitive

/-!
# Whole-Line Eigenfunction Regularity and Cutoff Weyl Sequences for `T`

This module proves two foundational spectral ingredients for the whole-line differential operator
`diffOp` on `L²(ℝ; ℂᵐ)` with continuous `1`-periodic coefficients under standard Lean axioms:

1. **Whole-line eigenfunction regularity**: every `w ∈ (diffOp P hP_cont hP_per).domain` solving
   `diffOp P hP_cont hP_per w = lam • w` agrees almost everywhere on `ℝ` with a classical global
   ODE solution `y ∈ solSubmodule P lam`.
2. **Smooth cutoff Weyl sequence**: whenever `e^{it} ∈ floquetMultipliers P lam` for some real
   quasimomentum `t : ℝ`, rescaled compactly supported bump cutoffs `x ↦ b₀ (x / K) • y x` of a
   nontrivial Bloch solution violate bounded invertibility of `lam • I - T`, proving
   `lam ∈ (diffOp P hP_cont hP_per).spectrum`.

## Main declarations

* `Papers.«arxiv-2303.08703».exists_isODESolution_of_diffOp_eq_smul`: a.e. classical regularity of
  whole-line `L²(ℝ; ℂᵐ)` eigenfunctions of `diffOp`.
* `Papers.«arxiv-2303.08703».mem_diffOp_spectrum_of_exists_multiplier`: Weyl-sequence spectral
  inclusion from a unit-circle Floquet multiplier.

## Source correspondence

* `main.tex` (`arXiv:2303.08703`, lines 221–240 & 280–287):
  * Inclusion `⋃_{t ∈ [0, 2π)} σ(T_t) ⊆ σ(T)` (`Eq. (7)`):
    `Papers.«arxiv-2303.08703».mem_diffOp_spectrum_of_exists_multiplier`.
-/

public section

noncomputable section

namespace Papers.arxiv_2303_08703

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace Interval Matrix Matrix.Norms.Operator NNReal Topology

/-! ### 1. Whole-Line Eigenfunction Regularity -/

section EigenfunctionRegularity

private lemma neg_I_pow_mul_I_pow_wl (n : ℕ) : Complex.I ^ n * (-Complex.I) ^ n = 1 := by
  rw [← mul_pow]; simp

private lemma norm_exp_I_mul_ofReal_weyl (t : ℝ) :
    ‖Complex.exp (Complex.I * (t : ℂ))‖ = 1 := by
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

private def mulVecRealCLM_weyl (N : Type*) [Fintype N] :
    Matrix N N ℂ →L[ℝ] ((N → ℂ) →L[ℝ] (N → ℂ)) :=
  LinearMap.mkContinuous
    { toFun := fun M ↦ M.mulVecLin.toContinuousLinearMap.restrictScalars ℝ
      map_add' := fun _ _ ↦ by ext v i; simp
      map_smul' := fun _ _ ↦ by ext v i; simp }
    1 fun M ↦ by
      rw [one_mul]
      exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg M) (Matrix.linfty_opNorm_mulVec M)

private lemma continuous_memLp_two_of_isCompact_weyl {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} (hf : Continuous f) {K : Set ℝ} (hK : IsCompact K) :
    MemLp f 2 (volume.restrict K) :=
  ContinuousOn.memLp_restrict_of_subset_isCompact hf.continuousOn hK hK.measurableSet Subset.rfl 2

private lemma hasWeakLineDerivOn_pi_of_coord_weyl {Ω : Opens ℝ} {ι : Type*} [Fintype ι]
    {f f' : ℝ → ι → ℂ}
    (h : ∀ i : ι, TauCeti.HasWeakLineDerivOn volume Ω (fun x ↦ f x i) (fun x ↦ f' x i) 1) :
    TauCeti.HasWeakLineDerivOn volume Ω f f' 1 := by
  classical
  let e : ι → ℂ →L[ℝ] (ι → ℂ) := fun i ↦
    (LinearMap.single ℝ (fun _ : ι ↦ ℂ) i).toContinuousLinearMap
  have hsum := TauCeti.HasWeakLineDerivOn.sum (Ω := Ω) (v := (1 : ℝ)) Finset.univ
    fun i _ ↦ (h i).clm_comp (e i)
  have hfun : (fun x ↦ ∑ i : ι, e i (f x i)) = f := by
    ext x j; rw [Finset.sum_apply]; simp [e, LinearMap.single_apply]
  have hderiv : (fun x ↦ ∑ i : ι, e i (f' x i)) = f' := by
    ext x j; rw [Finset.sum_apply]; simp [e, LinearMap.single_apply]
  rwa [hfun, hderiv] at hsum

private lemma restrict_top_volume_eq_weyl :
    (volume : Measure ℝ).restrict ((⊤ : Opens ℝ) : Set ℝ) = volume := by
  rw [Opens.coe_top, Measure.restrict_univ]

private lemma continuous_primitive_of_lp {m : ℕ} (g : Lp (Vec m) 2 (volume : Measure ℝ))
    (c : Vec m) : Continuous (fun x : ℝ ↦ c + ∫ s in (0 : ℝ)..x, (g : ℝ → Vec m) s) := by
  refine continuous_const.add (continuous_iff_continuousAt.mpr fun x ↦ ?_)
  let a : ℝ := |x| + 1
  have : IsFiniteMeasure (volume.restrict (Ioo (-a) a)) := ⟨by simp⟩
  have hint : IntegrableOn (g : ℝ → Vec m) (Ioo (-a) a) volume :=
    ((Lp.memLp g).mono_measure Measure.restrict_le_self).integrable one_le_two
  have hcont : ContinuousOn (fun t : ℝ ↦ ∫ s in (0 : ℝ)..t, (g : ℝ → Vec m) s) (Icc (-a) a) :=
    TauCeti.intervalIntegral.continuousOn_primitive_interval_of_integrableOn_Ioo hint
      ⟨by dsimp [a]; linarith [abs_nonneg x], by dsimp [a]; linarith [abs_nonneg x]⟩
  exact hcont.continuousAt
    (Icc_mem_nhds (by dsimp [a]; linarith [neg_abs_le x]) (by dsimp [a]; linarith [le_abs_self x]))

/-- Every `L²(ℝ; ℂᵐ)` eigenfunction `w ∈ (diffOp P hP_cont hP_per).domain` satisfying
`diffOp P hP_cont hP_per w = lam • w` (`0 < n`) agrees almost everywhere on `ℝ` with a classical
global solution `y ∈ solSubmodule P lam`. -/
theorem exists_isODESolution_of_diffOp_eq_smul {n m : ℕ}
    (P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ) (hn : 0 < n)
    (hP_cont : ∀ k, Continuous (P k)) (hP_per : ∀ k, Function.Periodic (P k) 1)
    {lam : ℂ} (w : (diffOp P hP_cont hP_per).domain)
    (hw : diffOp P hP_cont hP_per w = lam • (w : Lp (Vec m) 2 (volume : Measure ℝ))) :
    ∃ y ∈ solSubmodule P lam, (w : Lp (Vec m) 2 (volume : Measure ℝ)) =ᵐ[volume] y := by
  let u : wholeLineSobolevSubmodule n m := ⟨w.1, diffOp_domain P hP_cont hP_per ▸ w.2⟩
  choose c hc_ae using fun k : Fin n ↦
    (wholeLineWeakDeriv_hasWeakLineDerivOn n m u k).exists_ae_eq_add_intervalIntegral_top 0
  let v : Fin n → ℝ → Vec m := fun k x ↦
    c k + ∫ s in (0 : ℝ)..x, (wholeLineWeakDeriv n m k.succ u : ℝ → Vec m) s
  have hv_cont : ∀ k : Fin n, Continuous (v k) := fun k ↦
    continuous_primitive_of_lp (wholeLineWeakDeriv n m k.succ u) (c k)
  have h0_ae : (w.1 : ℝ → Vec m) =ᵐ[volume] v ⟨0, hn⟩ := by
    have h0' := hc_ae ⟨0, hn⟩
    rwa [show (⟨0, hn⟩ : Fin n).castSucc = 0 from rfl, wholeLineWeakDeriv_zero] at h0'
  let w_n : ℝ → Vec m := fun x ↦ (-Complex.I) ^ n •
    (lam • v ⟨0, hn⟩ x - ∑ r : Fin n, Complex.I ^ (r : ℕ) • matCLM (P r.rev x) (v r x))
  have hwn_ae : (wholeLineWeakDeriv n m ⟨n, Nat.lt_succ_self n⟩ u : ℝ → Vec m) =ᵐ[volume] w_n := by
    have h2 : (diffOp P hP_cont hP_per w : ℝ → Vec m) =ᵐ[volume] fun x ↦ lam • w.1 x :=
      hw ▸ Lp.coeFn_smul lam w.1
    filter_upwards [coeFn_diffOp_ae P hP_cont hP_per w, h2, h0_ae, ae_all_iff.2 hc_ae] with
      x hx1 hx2 hx0 hxr
    have hx_eq : Complex.I ^ n • (wholeLineWeakDeriv n m ⟨n, Nat.lt_succ_self n⟩ u : ℝ → Vec m) x +
        ∑ r : Fin n, Complex.I ^ (r : ℕ) • matCLM (P r.rev x) (v r x) = lam • v ⟨0, hn⟩ x := by
      rw [← hx0, ← hx2, hx1]
      exact congrArg (_ + ·) (Finset.sum_congr rfl fun r _ ↦ by rw [hxr r])
    ext a
    have heq := congrArg (fun z : Vec m ↦ z a) (eq_sub_of_add_eq hx_eq)
    rw [PiLp.smul_apply, smul_eq_mul] at heq
    change (wholeLineWeakDeriv n m ⟨n, Nat.lt_succ_self n⟩ u : ℝ → Vec m) x a =
      ((-Complex.I) ^ n • (lam • v ⟨0, hn⟩ x -
        ∑ r : Fin n, Complex.I ^ (r : ℕ) • matCLM (P r.rev x) (v r x))) a
    rw [PiLp.smul_apply, smul_eq_mul, ← heq, ← mul_assoc, mul_comm ((-Complex.I) ^ n),
      neg_I_pow_mul_I_pow_wl n, one_mul]
  let V : ℝ → Fin n × Fin m → ℂ := fun x p ↦ v p.1 x p.2
  have hV_cont : Continuous V := continuous_pi fun ⟨k, a⟩ ↦
    ((EuclideanSpace.proj (𝕜 := ℂ) a).continuous).comp (hv_cont k)
  have hV_weak : TauCeti.HasWeakLineDerivOn volume ⊤ V (fun x ↦ companionMat P lam x *ᵥ V x) 1 := by
    refine hasWeakLineDerivOn_pi_of_coord_weyl fun ⟨k, a⟩ ↦ ?_
    have hw_k := wholeLineWeakDeriv_hasWeakLineDerivOn n m u k
    let hproj : Vec m →L[ℝ] ℂ := (EuclideanSpace.proj (𝕜 := ℂ) a).restrictScalars ℝ
    have h1_ae : (wholeLineWeakDeriv n m k.castSucc u : ℝ → Vec m) =ᵐ[
        volume.restrict (⊤ : Opens ℝ)] v k :=
      (hc_ae k).filter_mono (ae_mono restrict_top_volume_eq_weyl.le)
    by_cases hk : k.val + 1 < n
    · have h2_ae : (wholeLineWeakDeriv n m k.succ u : ℝ → Vec m) =ᵐ[
          volume.restrict (⊤ : Opens ℝ)] v ⟨k.val + 1, hk⟩ := by
        rw [show k.succ = (⟨k.val + 1, hk⟩ : Fin n).castSucc from rfl]
        exact (hc_ae ⟨k.val + 1, hk⟩).filter_mono (ae_mono restrict_top_volume_eq_weyl.le)
      refine (((hw_k.congr_ae h1_ae).congr_ae_deriv h2_ae).clm_comp hproj).congr_ae_deriv
        (Eventually.of_forall fun x ↦ ?_)
      change v ⟨k.val + 1, hk⟩ x a = (companionMat P lam x *ᵥ V x) (k, a)
      rw [companionMat_mulVec_of_lt P lam x (V x) hk a]
    · have hkeq : k.val + 1 = n := by omega
      have h2_ae : (wholeLineWeakDeriv n m k.succ u : ℝ → Vec m) =ᵐ[
          volume.restrict (⊤ : Opens ℝ)] w_n := by
        rw [show k.succ = ⟨n, Nat.lt_succ_self n⟩ from Fin.ext hkeq]
        exact hwn_ae.filter_mono (ae_mono restrict_top_volume_eq_weyl.le)
      refine (((hw_k.congr_ae h1_ae).congr_ae_deriv h2_ae).clm_comp hproj).congr_ae_deriv
        (Eventually.of_forall fun x ↦ ?_)
      change w_n x a = (companionMat P lam x *ᵥ V x) (k, a)
      rw [companionMat_mulVec_of_eq P lam x (V x) hkeq a]
      simp [w_n, V, Matrix.mulVec, dotProduct]
  let Xinv := TauCeti.dysonSeries (-companionMat P lam)
  let LXinv := fun x ↦ mulVecRealCLM_weyl (Fin n × Fin m) (Xinv x)
  let LXinv' := fun x ↦ mulVecRealCLM_weyl (Fin n × Fin m) (Xinv x * (-companionMat P lam x))
  have hXinv_cont : Continuous Xinv :=
    TauCeti.continuous_dysonSeries (continuous_companionMat P lam hP_cont).neg
  have hLXinv_cont : Continuous LXinv :=
    (mulVecRealCLM_weyl (Fin n × Fin m)).continuous.comp hXinv_cont
  have hLXinv'_cont : Continuous LXinv' := (mulVecRealCLM_weyl (Fin n × Fin m)).continuous.comp
    (hXinv_cont.mul (continuous_companionMat P lam hP_cont).neg)
  have hAV_cont : Continuous (fun x ↦ companionMat P lam x *ᵥ V x) :=
    (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := Fin n × Fin m → ℂ)
      (F := Fin n × Fin m → ℂ)).continuous.comp
      (((mulVecRealCLM_weyl (Fin n × Fin m)).continuous.comp
        (continuous_companionMat P lam hP_cont)).prodMk hV_cont)
  have hV_eq : ∀ x : ℝ, V x = fundMatrix P lam x *ᵥ V 0 := fun x ↦ by
    let a : ℝ := |x| + 1
    let Ωa : Opens ℝ := ⟨Ioo (-a) a, isOpen_Ioo⟩
    have hLXinv_weak : TauCeti.HasWeakLineDerivOn volume Ωa LXinv LXinv' 1 := by
      refine TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt
        (hLXinv_cont.locallyIntegrable.locallyIntegrableOn _)
        (hLXinv'_cont.locallyIntegrable.locallyIntegrableOn _) fun s _ ↦ ?_
      have hd := ((mulVecRealCLM_weyl (Fin n × Fin m)).hasFDerivAt.comp_hasDerivAt s
        (TauCeti.hasDerivAt_dysonSeries (continuous_companionMat P lam hP_cont).neg s)
        ).hasFDerivAt.hasLineDerivAt (1 : ℝ)
      rwa [ContinuousLinearMap.toSpanSingleton_apply, one_smul] at hd
    have : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨one_le_two⟩
    let B := ContinuousLinearMap.id ℝ ((Fin n × Fin m → ℂ) →L[ℝ] (Fin n × Fin m → ℂ))
    have hbilin := (hLXinv_weak.bilin_of_memLp B (p := 2) (p' := 2) (q := 2) (q' := 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      ENNReal.inv_two_add_inv_two.le ENNReal.inv_two_add_inv_two.le
      ENNReal.inv_two_add_inv_two.le (hV_weak.mono le_top)
      (fun K hK _ ↦ continuous_memLp_two_of_isCompact_weyl hLXinv_cont hK)
      (fun K hK _ ↦ continuous_memLp_two_of_isCompact_weyl hLXinv'_cont hK)
      (fun K hK _ ↦ continuous_memLp_two_of_isCompact_weyl hV_cont hK)
      (fun K hK _ ↦ continuous_memLp_two_of_isCompact_weyl hAV_cont hK)).congr_ae_deriv
      (Eventually.of_forall fun s ↦ by
        change (Xinv s * (-companionMat P lam s)) *ᵥ V s +
          Xinv s *ᵥ (companionMat P lam s *ᵥ V s) = 0
        rw [Matrix.mul_neg, Matrix.neg_mulVec, Matrix.mulVec_mulVec, neg_add_cancel])
    obtain ⟨c₀, hc₀_ae⟩ := hbilin.exists_ae_eq_const
    have hprod_cont : Continuous (fun s ↦ Xinv s *ᵥ V s) :=
      (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := Fin n × Fin m → ℂ)
        (F := Fin n × Fin m → ℂ)).continuous.comp (hLXinv_cont.prodMk hV_cont)
    rw [restrict_Ioo_eq_restrict_Icc] at hc₀_ae
    have hc₀_eq : EqOn (fun s ↦ Xinv s *ᵥ V s) (fun _ ↦ c₀) (Icc (-a) a) :=
      Measure.eqOn_Icc_of_ae_eq volume (by dsimp [a]; linarith [abs_nonneg x]) hc₀_ae
        hprod_cont.continuousOn continuousOn_const
    have h0 : Xinv 0 *ᵥ V 0 = c₀ := @hc₀_eq 0
      ⟨by dsimp [a]; linarith [abs_nonneg x], by dsimp [a]; linarith [abs_nonneg x]⟩
    rw [show Xinv 0 = 1 from TauCeti.dysonSeries_zero (-companionMat P lam),
      Matrix.one_mulVec] at h0
    have hx_inv : Xinv x *ᵥ V x = V 0 := (@hc₀_eq x
      ⟨by dsimp [a]; linarith [neg_abs_le x], by dsimp [a]; linarith [le_abs_self x]⟩).trans h0.symm
    have hleft : fundMatrix P lam x * Xinv x = 1 := by
      rw [fundMatrix_def]
      exact TauCeti.dysonSeriesLeft_mul_dysonSeries_neg (continuous_companionMat P lam hP_cont) x
    rw [← hx_inv, Matrix.mulVec_mulVec, hleft, Matrix.one_mulVec]
  let ySol := (solSubmoduleEquiv P hn hP_cont lam).symm (V 0)
  refine ⟨ySol.1, ySol.2, ?_⟩
  filter_upwards [h0_ae] with x hx
  rw [hx]; dsimp only [ySol]; rw [solSubmoduleEquiv_symm_apply]
  ext a; exact congrFun (hV_eq x) (⟨0, hn⟩, a)

end EigenfunctionRegularity

/-! ### 2. Smooth Cutoff Weyl Sequence -/

section CutoffWeylSequence

private lemma iteratedDeriv_real_smul {m : ℕ} (r : ℕ) {φ : ℝ → ℝ} {y : ℝ → Vec m} {x : ℝ}
    (hφ : ContDiffAt ℝ r φ x) (hy : ContDiffAt ℝ r y x) :
    iteratedDeriv r (fun s ↦ φ s • y s) x =
      φ x • iteratedDeriv r y x +
        ∑ i ∈ Finset.range r,
          r.choose (i + 1) • iteratedDeriv (i + 1) φ x • iteratedDeriv (r - (i + 1)) y x := by
  have hleib := iteratedDerivWithin_smul (𝕜 := ℝ) (𝔸 := ℝ) (F := Vec m) (n := r) (s := univ)
    (x := x) (mem_univ x) uniqueDiffOn_univ (contDiffWithinAt_univ.mpr hφ)
    (contDiffWithinAt_univ.mpr hy)
  simp only [iteratedDerivWithin_univ] at hleib
  change iteratedDeriv r (φ • y) x = _
  rw [hleib, Finset.sum_range_succ']
  simp only [Nat.choose_zero_right, iteratedDeriv_zero, Nat.sub_zero, one_smul, add_comm]

private lemma periodic_norm_iteratedDeriv_of_quasiperiodic {m : ℕ} {t : ℝ} {y : ℝ → Vec m}
    (hy : ∀ x : ℝ, y (x + 1) = Complex.exp (Complex.I * (t : ℂ)) • y x) (r : ℕ) :
    Function.Periodic (fun x ↦ ‖iteratedDeriv r y x‖) 1 := fun x ↦ by
  have hderiv : iteratedDeriv r y (x + 1) =
      Complex.exp (Complex.I * (t : ℂ)) • iteratedDeriv r y x := by
    rw [← congrFun (iteratedDeriv_comp_add_const r y 1) x, funext hy,
      iteratedDeriv_fun_const_smul_field]
  dsimp only; rw [hderiv, norm_smul, norm_exp_I_mul_ofReal_weyl, one_mul]

private lemma exists_quasiperiodic_jet_bound {n m : ℕ} {y : ℝ → Vec m} (hy : ContDiff ℝ n y)
    {t : ℝ} (hq : ∀ x : ℝ, y (x + 1) = Complex.exp (Complex.I * (t : ℂ)) • y x) :
    ∃ Y : ℝ, 0 ≤ Y ∧ ∀ r ≤ n, ∀ x : ℝ, ‖iteratedDeriv r y x‖ ≤ Y := by
  have h_r : ∀ r : Fin (n + 1), ∃ Y_r : ℝ, 0 ≤ Y_r ∧ ∀ x : ℝ, ‖iteratedDeriv r.val y x‖ ≤ Y_r :=
    fun r ↦ by
      have hcont : Continuous (fun x : ℝ ↦ ‖iteratedDeriv r.val y x‖) :=
        (hy.continuous_iteratedDeriv r.val (by exact_mod_cast Nat.le_of_lt_succ r.isLt)).norm
      obtain ⟨x₀, _, hx₀⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one)
        hcont.continuousOn
      have hper := periodic_norm_iteratedDeriv_of_quasiperiodic hq r.val
      refine ⟨max ‖iteratedDeriv r.val y x₀‖ 0, le_max_right _ _, fun x ↦ ?_⟩
      have hfx : ‖iteratedDeriv r.val y x‖ = ‖iteratedDeriv r.val y (Int.fract x)‖ := by
        rw [Int.fract, ← hper.sub_int_mul_eq ⌊x⌋, mul_one]
      exact hfx ▸ (hx₀ ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩).trans (le_max_left _ _)
  choose Y_r hY_nonneg hY_le using h_r
  refine ⟨∑ r : Fin (n + 1), Y_r r, Finset.sum_nonneg fun r _ ↦ hY_nonneg r, fun r hr x ↦ ?_⟩
  let r' : Fin (n + 1) := ⟨r, Nat.lt_succ_of_le hr⟩
  exact (hY_le r' x).trans (Finset.single_le_sum (fun j _ ↦ hY_nonneg j) (Finset.mem_univ r'))

private lemma integral_Ioo_zero_one_norm_sq_pos {n m : ℕ}
    {P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ} (hn : 0 < n) (hP_cont : ∀ k, Continuous (P k))
    {lam : ℂ} {y : ℝ → Vec m} (hy : IsODESolution P lam y) (hy_ne : y ≠ 0) :
    0 < ∫ x in Ioo (0 : ℝ) 1, ‖y x‖ ^ 2 := by
  have hy_cont : Continuous y := by simpa using ((isODESolution_iff.mp hy).1 ⟨0, hn⟩).continuous
  have hint : IntegrableOn (fun x : ℝ ↦ ‖y x‖ ^ 2) (Ioo (0 : ℝ) 1) volume :=
    (hy_cont.norm.pow 2).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  refine lt_of_le_of_ne (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _)
    fun hzero ↦ hy_ne ?_
  have hae_sq : (fun x : ℝ ↦ ‖y x‖ ^ 2) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _) hint).mp
      hzero.symm
  refine eq_zero_of_isODESolution_ae_eq_zero_Ioo hn hP_cont hy ?_
  filter_upwards [hae_sq] with x hx using norm_eq_zero.mp (sq_eq_zero_iff.mp hx)

/-- Any spectral parameter `lam` admitting a unit-circle Floquet multiplier
`exp(i t) ∈ floquetMultipliers P lam` (`t : ℝ`, `0 < n`) belongs to the whole-line spectrum
`(diffOp P hP_cont hP_per).spectrum`. -/
theorem mem_diffOp_spectrum_of_exists_multiplier {n m : ℕ}
    (P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ) (hn : 0 < n)
    (hP_cont : ∀ k, Continuous (P k)) (hP_per : ∀ k, Function.Periodic (P k) 1)
    {lam : ℂ} (hmult : ∃ t : ℝ, Complex.exp (Complex.I * (t : ℂ)) ∈ floquetMultipliers P lam) :
    lam ∈ (diffOp P hP_cont hP_per).spectrum := by
  obtain ⟨t, ht⟩ := hmult
  obtain ⟨y, hy_mem, hy_ne, hy_qper⟩ :=
    (mem_floquetMultipliers_iff_exists_quasiperiodic_sol hn hP_cont hP_per).mp ht
  have hy_ode : IsODESolution P lam y := mem_solSubmodule_iff.mp hy_mem
  have hy_smooth : ContDiff ℝ n y := contDiff_of_isODESolution hn hP_cont hy_ode
  obtain ⟨Y, hY_nonneg, hY_bound⟩ := exists_quasiperiodic_jet_bound hy_smooth hy_qper
  obtain ⟨M_P, hMP_nonneg, hMP_bound⟩ := exists_coeff_norm_le P hP_cont hP_per
  have hc₀ : 0 < ∫ x in Ioo (0 : ℝ) 1, ‖y x‖ ^ 2 :=
    integral_Ioo_zero_one_norm_sq_pos hn hP_cont hy_ode hy_ne
  let b₀ : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  have hb₀_smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) b₀ := b₀.contDiff
  have hB_r : ∀ r : Fin (n + 1),
      ∃ B_r : ℝ, 0 ≤ B_r ∧ ∀ x : ℝ, ‖iteratedDeriv r.val b₀ x‖ ≤ B_r := fun r ↦ by
    have hcont : Continuous (fun x : ℝ ↦ ‖iteratedDeriv r.val b₀ x‖) :=
      (hb₀_smooth.continuous_iteratedDeriv r.val (by simp)).norm
    obtain ⟨x₀, _, hx₀⟩ := (isCompact_Icc (a := -2) (b := 2)).exists_isMaxOn
      (nonempty_Icc.mpr (by norm_num)) hcont.continuousOn
    refine ⟨max ‖iteratedDeriv r.val b₀ x₀‖ 0, le_max_right _ _, fun x ↦ ?_⟩
    by_cases hx : x ∈ Icc (-2 : ℝ) 2
    · exact (hx₀ hx).trans (le_max_left _ _)
    · have hgt : 2 < |x| := not_le.mp fun hle ↦ hx (abs_le.mp hle)
      have hzero : ∀ᶠ z in 𝓝 x, b₀ z = 0 := by
        filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hgt] with z hz
        exact b₀.zero_of_le_dist (by simpa [Real.dist_eq] using hz.le)
      have hd0 : iteratedDeriv r.val b₀ x = 0 :=
        (Filter.EventuallyEq.iteratedDeriv_eq r.val hzero).trans (by
          rw [@iteratedDeriv_const ℝ _ ℝ _ _ r.val 0 x]; split_ifs <;> rfl)
      rw [hd0, norm_zero]
      exact le_max_right _ _
  choose B_r hB_nonneg hB_le using hB_r
  let B : ℝ := ∑ r : Fin (n + 1), B_r r
  have hB_bound : ∀ r ≤ n, ∀ x : ℝ, ‖iteratedDeriv r b₀ x‖ ≤ B := fun r hr x ↦ by
    let r' : Fin (n + 1) := ⟨r, Nat.lt_succ_of_le hr⟩
    exact (hB_le r' x).trans (Finset.single_le_sum (fun j _ ↦ hB_nonneg j) (Finset.mem_univ r'))
  let C_rem : ℝ :=
    (∑ i ∈ Finset.range n, (n.choose (i + 1) : ℝ) * B * Y) +
      M_P * ∑ r : Fin n, ∑ i ∈ Finset.range r.val, (r.val.choose (i + 1) : ℝ) * B * Y
  rw [LinearPMap.mem_spectrum_iff]
  intro hres
  let R := (diffOp P hP_cont hP_per).resolvent lam
  obtain ⟨K₀, hK₀⟩ :=
    exists_nat_gt ((‖R‖ ^ 2 * (4 * C_rem ^ 2)) / ∫ x in Ioo (0 : ℝ) 1, ‖y x‖ ^ 2)
  let K : ℕ := K₀ + 1
  have hK1 : 1 ≤ K := by omega
  have hK_pos : (0 : ℝ) < K := by positivity
  let φ : ℝ → ℝ := fun x ↦ b₀ ((K : ℝ)⁻¹ * x)
  have hφ_smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ :=
    hb₀_smooth.comp (contDiff_const.mul contDiff_id)
  have hφ_supp : HasCompactSupport φ := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_Icc (a := -(2 * (K : ℝ))) (b := 2 * (K : ℝ))) fun x hx ↦ ?_
    have hmem : (K : ℝ)⁻¹ * x ∈ Function.support b₀ := by simpa [φ] using hx
    rw [b₀.support_eq, Metric.mem_ball, Real.dist_eq, sub_zero, abs_mul,
      abs_of_pos (inv_pos.mpr hK_pos)] at hmem
    have hmul : |x| < 2 * (K : ℝ) := by
      calc
        |x| = (K : ℝ) * ((K : ℝ)⁻¹ * |x|) := by field_simp [hK_pos.ne']
        _ < (K : ℝ) * 2 := mul_lt_mul_of_pos_left hmem hK_pos
        _ = 2 * (K : ℝ) := mul_comm _ _
    exact ⟨by linarith [neg_abs_le x], by linarith [le_abs_self x]⟩
  have hφ_deriv : ∀ j x,
      iteratedDeriv j φ x = (K : ℝ)⁻¹ ^ j * iteratedDeriv j b₀ ((K : ℝ)⁻¹ * x) := fun j x ↦ by
    have hb₀_j : ContDiff ℝ (j : ℕ∞) b₀ := hb₀_smooth.of_le (WithTop.coe_le_coe.mpr le_top)
    simpa only [φ, smul_eq_mul] using congrFun (iteratedDeriv_comp_const_mul hb₀_j (K : ℝ)⁻¹) x
  let uK : ℝ → Vec m := fun x ↦ φ x • y x
  have huK_smooth : ContDiff ℝ n uK :=
    (hφ_smooth.of_le (WithTop.coe_le_coe.mpr le_top)).smul hy_smooth
  have huK_supp : HasCompactSupport uK :=
    HasCompactSupport.of_support_subset_isCompact
      (isCompact_Icc (a := -(2 * (K : ℝ))) (b := 2 * (K : ℝ))) fun x hx ↦ by
        have hφx : φ x ≠ 0 := fun h0 ↦ hx (by simp [uK, h0])
        have hmem : (K : ℝ)⁻¹ * x ∈ Function.support b₀ := hφx
        rw [b₀.support_eq, Metric.mem_ball, Real.dist_eq, sub_zero, abs_mul,
          abs_of_pos (inv_pos.mpr hK_pos)] at hmem
        have hmul : |x| < 2 * (K : ℝ) := by
          calc
            |x| = (K : ℝ) * ((K : ℝ)⁻¹ * |x|) := by field_simp [hK_pos.ne']
            _ < (K : ℝ) * 2 := mul_lt_mul_of_pos_left hmem hK_pos
            _ = 2 * (K : ℝ) := mul_comm _ _
        exact ⟨by linarith [neg_abs_le x], by linarith [le_abs_self x]⟩
  have huK_mem : MemLp uK 2 (volume : Measure ℝ) :=
    (huK_smooth.continuous_iteratedDeriv 0 (by simp)).memLp_of_hasCompactSupport huK_supp
  let UK : Lp (Vec m) 2 (volume : Measure ℝ) := huK_mem.toLp uK
  have hUK_dom : UK ∈ (diffOp P hP_cont hP_per).domain := by
    rw [diffOp_domain, mem_wholeLineSobolevSubmodule_iff]
    exact mem_wholeLineSobolev_of_contDiff_hasCompactSupport huK_smooth huK_supp huK_mem.coeFn_toLp
  let WK : Lp (Vec m) 2 (volume : Measure ℝ) := lam • UK - diffOp P hP_cont hP_per ⟨UK, hUK_dom⟩
  let remK : ℝ → Vec m := fun x ↦ lam • uK x - diffExpr P uK x
  have hWK_ae : (WK : ℝ → Vec m) =ᵐ[volume] remK := by
    have hdiff := diffOp_apply_of_contDiff_hasCompactSupport P hP_cont hP_per huK_smooth huK_supp
      huK_mem.coeFn_toLp
    filter_upwards [Lp.coeFn_sub (lam • UK) (diffOp P hP_cont hP_per ⟨UK, hUK_dom⟩),
      Lp.coeFn_smul lam UK, huK_mem.coeFn_toLp, hdiff] with x hsub hsm hu hx_diff
    rw [hsub, Pi.sub_apply, hsm, Pi.smul_apply, hu, hx_diff]
  have hrem_mem : MemLp remK 2 (volume : Measure ℝ) := (Lp.memLp WK).ae_eq hWK_ae
  have hrem_eq : ∀ x : ℝ, remK x =
      -(Complex.I ^ n • ∑ i ∈ Finset.range n,
          (n.choose (i + 1) : ℝ) • iteratedDeriv (i + 1) φ x • iteratedDeriv (n - (i + 1)) y x) -
        ∑ r : Fin n, Complex.I ^ (r : ℕ) • matCLM (P r.rev x)
          (∑ i ∈ Finset.range r.val,
            (r.val.choose (i + 1) : ℝ) • iteratedDeriv (i + 1) φ x •
              iteratedDeriv (r.val - (i + 1)) y x) := fun x ↦ by
    have hφ_at : ∀ r ≤ n, ContDiffAt ℝ r φ x := fun r _ ↦
      (hφ_smooth.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt
    have hy_at : ∀ r ≤ n, ContDiffAt ℝ r y x := fun r hr ↦
      (hy_smooth.of_le (by exact_mod_cast hr)).contDiffAt
    have hdiff_uK : diffExpr P uK x = φ x • diffExpr P y x +
        (Complex.I ^ n • ∑ i ∈ Finset.range n,
          (n.choose (i + 1) : ℝ) • iteratedDeriv (i + 1) φ x • iteratedDeriv (n - (i + 1)) y x) +
        ∑ r : Fin n, Complex.I ^ (r : ℕ) • matCLM (P r.rev x)
          (∑ i ∈ Finset.range r.val,
            (r.val.choose (i + 1) : ℝ) • iteratedDeriv (i + 1) φ x •
              iteratedDeriv (r.val - (i + 1)) y x) := by
      rw [diffExpr_def, iteratedDeriv_real_smul n (hφ_at n le_rfl) (hy_at n le_rfl), smul_add,
        smul_comm (Complex.I ^ n) (φ x)]
      have hsum_r : ∑ r : Fin n, Complex.I ^ (r : ℕ) •
          matCLM (P r.rev x) (iteratedDeriv (r : ℕ) uK x) =
          (φ x • ∑ r : Fin n, Complex.I ^ (r : ℕ) •
            matCLM (P r.rev x) (iteratedDeriv (r : ℕ) y x)) +
          ∑ r : Fin n, Complex.I ^ (r : ℕ) • matCLM (P r.rev x)
            (∑ i ∈ Finset.range r.val,
              (r.val.choose (i + 1) : ℝ) • iteratedDeriv (i + 1) φ x •
                iteratedDeriv (r.val - (i + 1)) y x) := by
        rw [Finset.smul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        have hmap_real : ∀ (c : ℝ) (v : Vec m),
            matCLM (P r.rev x) (c • v) = c • matCLM (P r.rev x) v :=
          fun c v ↦ (matCLM (P r.rev x)).map_smul_of_tower c v
        rw [iteratedDeriv_real_smul r.val (hφ_at r.val r.isLt.le) (hy_at r.val r.isLt.le),
          map_add, hmap_real, smul_add, smul_comm (Complex.I ^ (r : ℕ)) (φ x)]
        simp only [Nat.cast_smul_eq_nsmul]
      rw [hsum_r, diffExpr_def, smul_add]
      simp only [Nat.cast_smul_eq_nsmul]
      abel
    have hy_ode_x : diffExpr P y x = lam • y x := (isODESolution_iff.mp hy_ode).2 x
    dsimp only [remK]; rw [hdiff_uK, hy_ode_x]
    have hsm : lam • (φ x • y x) = φ x • (lam • y x) := by
      simp [smul_comm lam (φ x)]
    rw [hsm]; abel
  have hrem_supp : ∀ x : ℝ, x ∉ Icc (-(2 * (K : ℝ))) (2 * (K : ℝ)) → remK x = 0 := fun x hx ↦ by
    have hgt : 2 * (K : ℝ) < |x| := not_le.mp fun hle ↦ hx (abs_le.mp hle)
    have h0_nhd : ∀ᶠ z in 𝓝 x, φ z = 0 := by
      filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hgt] with z hz
      have hle_b : b₀.rOut ≤ dist ((K : ℝ)⁻¹ * z) 0 := by
        rw [Real.dist_eq, sub_zero, abs_mul, abs_of_pos (inv_pos.mpr hK_pos)]
        change (2 : ℝ) ≤ (K : ℝ)⁻¹ * |z|
        rw [← div_eq_inv_mul, le_div_iff₀ hK_pos]
        exact hz.le
      exact b₀.zero_of_le_dist hle_b
    have hd0 : ∀ j, iteratedDeriv j φ x = 0 := fun j ↦
      (Filter.EventuallyEq.iteratedDeriv_eq j h0_nhd).trans (by
        rw [@iteratedDeriv_const ℝ _ ℝ _ _ j 0 x]; split_ifs <;> rfl)
    rw [hrem_eq x]
    simp [hd0]
  have hrem_le : ∀ x : ℝ, ‖remK x‖ ≤ C_rem / (K : ℝ) := fun x ↦ by
    have hterm_le : ∀ r ≤ n, ∀ i ∈ Finset.range r,
        ‖(r.choose (i + 1) : ℝ) • iteratedDeriv (i + 1) φ x •
          iteratedDeriv (r - (i + 1)) y x‖ ≤
          ((r.choose (i + 1) : ℝ) * B * Y) / (K : ℝ) := fun r hr i hi ↦ by
      have hi_lt : i < r := Finset.mem_range.mp hi
      have hsub_le : r - (i + 1) ≤ n := (Nat.sub_le _ _).trans hr
      have hi_le : i + 1 ≤ n := (Nat.succ_le_of_lt hi_lt).trans hr
      have hinv_pow : (K : ℝ)⁻¹ ^ (i + 1) ≤ (K : ℝ)⁻¹ := by
        rw [pow_succ]
        exact mul_le_of_le_one_left (inv_nonneg.mpr hK_pos.le)
          (pow_le_one₀ (inv_nonneg.mpr hK_pos.le) (inv_le_one_of_one_le₀ (by exact_mod_cast hK1)))
      have hφi : ‖iteratedDeriv (i + 1) φ x‖ ≤ B / (K : ℝ) := by
        rw [hφ_deriv, norm_mul, norm_pow, norm_inv, Real.norm_natCast]
        calc
          (K : ℝ)⁻¹ ^ (i + 1) * ‖iteratedDeriv (i + 1) b₀ ((K : ℝ)⁻¹ * x)‖
              ≤ (K : ℝ)⁻¹ * B := mul_le_mul hinv_pow (hB_bound (i + 1) hi_le _)
                  (norm_nonneg _) (inv_nonneg.mpr hK_pos.le)
          _ = B / (K : ℝ) := by rw [inv_mul_eq_div]
      have hB_nonneg : 0 ≤ B := Finset.sum_nonneg fun j _ ↦ hB_nonneg j
      calc
        ‖(r.choose (i + 1) : ℝ) • iteratedDeriv (i + 1) φ x •
            iteratedDeriv (r - (i + 1)) y x‖
            = (r.choose (i + 1) : ℝ) * ‖iteratedDeriv (i + 1) φ x‖ *
                ‖iteratedDeriv (r - (i + 1)) y x‖ := by
              rw [norm_smul, norm_smul, Real.norm_natCast, mul_assoc]
        _ ≤ (r.choose (i + 1) : ℝ) * (B / (K : ℝ)) * Y :=
            mul_le_mul
              (mul_le_mul_of_nonneg_left hφi (Nat.cast_nonneg _))
              (hY_bound (r - (i + 1)) hsub_le x) (norm_nonneg _) (by positivity)
        _ = ((r.choose (i + 1) : ℝ) * B * Y) / (K : ℝ) := by ring
    rw [hrem_eq x, sub_eq_add_neg]
    refine (norm_add_le _ _).trans ?_
    rw [norm_neg, norm_neg, norm_smul, norm_pow, Complex.norm_I, one_pow, one_mul]
    have h1 : ‖∑ i ∈ Finset.range n, (n.choose (i + 1) : ℝ) •
        iteratedDeriv (i + 1) φ x • iteratedDeriv (n - (i + 1)) y x‖ ≤
        (∑ i ∈ Finset.range n, (n.choose (i + 1) : ℝ) * B * Y) / (K : ℝ) := by
      rw [Finset.sum_div]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi ↦ hterm_le n le_rfl i hi)
    have h2 : ‖∑ r : Fin n, Complex.I ^ (r : ℕ) • matCLM (P r.rev x)
        (∑ i ∈ Finset.range r.val, (r.val.choose (i + 1) : ℝ) •
          iteratedDeriv (i + 1) φ x • iteratedDeriv (r.val - (i + 1)) y x)‖ ≤
        (M_P * ∑ r : Fin n, ∑ i ∈ Finset.range r.val,
          (r.val.choose (i + 1) : ℝ) * B * Y) / (K : ℝ) := by
      rw [Finset.mul_sum, Finset.sum_div]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ ↦ ?_)
      rw [norm_smul, norm_pow, Complex.norm_I, one_pow, one_mul, Finset.mul_sum, Finset.sum_div]
      calc
        ‖matCLM (P r.rev x) (∑ i ∈ Finset.range r.val,
            (r.val.choose (i + 1) : ℝ) • iteratedDeriv (i + 1) φ x •
              iteratedDeriv (r.val - (i + 1)) y x)‖
            ≤ M_P * ‖∑ i ∈ Finset.range r.val, (r.val.choose (i + 1) : ℝ) •
                iteratedDeriv (i + 1) φ x • iteratedDeriv (r.val - (i + 1)) y x‖ :=
              (matCLM (P r.rev x)).le_of_opNorm_le (hMP_bound r.rev x) _
        _ ≤ M_P * ∑ i ∈ Finset.range r.val, ((r.val.choose (i + 1) : ℝ) * B * Y) / (K : ℝ) :=
            mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
              (Finset.sum_le_sum fun i hi ↦ hterm_le r.val r.isLt.le i hi)) hMP_nonneg
        _ = ∑ i ∈ Finset.range r.val, (M_P * ((r.val.choose (i + 1) : ℝ) * B * Y)) / (K : ℝ) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
    exact (add_le_add h1 h2).trans_eq (by dsimp only [C_rem]; rw [add_div])
  have hWK_norm_sq : ‖WK‖ ^ 2 ≤ (4 * C_rem ^ 2) / K := by
    rw [show WK = (Lp.memLp WK).toLp (WK : ℝ → Vec m) from (Lp.toLp_coeFn WK (Lp.memLp WK)).symm,
      (Lp.memLp WK).norm_toLp_sq]
    have hEq_int : ∫ x : ℝ, ‖(WK : ℝ → Vec m) x‖ ^ 2 = ∫ x : ℝ, ‖remK x‖ ^ 2 :=
      integral_congr_ae (by filter_upwards [hWK_ae] with x hx; rw [hx])
    rw [hEq_int]
    let IK := Icc (-(2 * (K : ℝ))) (2 * (K : ℝ))
    have hind : (fun x : ℝ ↦ ‖remK x‖ ^ 2) = IK.indicator (fun x ↦ ‖remK x‖ ^ 2) := by
      ext x
      by_cases hx : x ∈ IK
      · rw [indicator_of_mem hx]
      · rw [indicator_of_notMem hx, hrem_supp x hx, norm_zero, sq, mul_zero]
    have hrem_int : IntegrableOn (fun x : ℝ ↦ ‖remK x‖ ^ 2) IK volume :=
      ((memLp_two_iff_integrable_sq_norm hrem_mem.aestronglyMeasurable).mp hrem_mem).integrableOn
    have hIK_vol : volume.real IK = 4 * (K : ℝ) := by
      simp only [IK, Measure.real, Real.volume_Icc, sub_neg_eq_add]
      rw [ENNReal.toReal_ofReal (by positivity)]; ring
    rw [hind, integral_indicator measurableSet_Icc]
    calc
      ∫ x in IK, ‖remK x‖ ^ 2 ≤ ∫ _x in IK, (C_rem / K) ^ 2 :=
          setIntegral_mono_on hrem_int (integrableOn_const (by simp [IK])) measurableSet_Icc
            fun x _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hrem_le x) 2
      _ = 4 * (K : ℝ) * (C_rem / K) ^ 2 := by rw [setIntegral_const, hIK_vol]; simp
      _ = (4 * C_rem ^ 2) / K := by field_simp [hK_pos.ne']
  have hUK_norm_sq : ∫ x in Ioo (0 : ℝ) 1, ‖y x‖ ^ 2 ≤ ‖UK‖ ^ 2 := by
    rw [show UK = huK_mem.toLp uK from rfl, huK_mem.norm_toLp_sq]
    have huK_int : Integrable (fun x : ℝ ↦ ‖uK x‖ ^ 2) volume :=
      (memLp_two_iff_integrable_sq_norm huK_mem.aestronglyMeasurable).mp huK_mem
    have heq_Ioo : ∫ x in Ioo (0 : ℝ) 1, ‖y x‖ ^ 2 = ∫ x in Ioo (0 : ℝ) 1, ‖uK x‖ ^ 2 := by
      refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
      have hx0 : 0 < x := hx.1
      have hφ1 : φ x = 1 := b₀.one_of_mem_closedBall (by
        rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
        exact (mul_le_of_le_one_left hx0.le
          (inv_le_one_of_one_le₀ (by exact_mod_cast hK1))).trans hx.2.le)
      simp [uK, hφ1]
    rw [heq_Ioo]
    exact setIntegral_le_integral huK_int (Eventually.of_forall fun _ ↦ sq_nonneg _)
  have hR_UK : R WK = UK := LinearPMap.resolvent_smul_sub_apply hres ⟨UK, hUK_dom⟩
  have hR_le : ‖UK‖ ^ 2 ≤ ‖R‖ ^ 2 * ‖WK‖ ^ 2 :=
    (pow_le_pow_left₀ (norm_nonneg _) (hR_UK ▸ R.le_opNorm WK) 2).trans_eq (mul_pow _ _ _)
  have hc₀_le : ∫ x in Ioo (0 : ℝ) 1, ‖y x‖ ^ 2 ≤ (‖R‖ ^ 2 * (4 * C_rem ^ 2)) / K :=
    hUK_norm_sq.trans <| hR_le.trans <|
      (mul_le_mul_of_nonneg_left hWK_norm_sq (sq_nonneg _)).trans_eq (mul_div_assoc _ _ _).symm
  have hK_le : (K : ℝ) ≤ (‖R‖ ^ 2 * (4 * C_rem ^ 2)) / ∫ x in Ioo (0 : ℝ) 1, ‖y x‖ ^ 2 := by
    rw [le_div_iff₀ hc₀, mul_comm]; exact (le_div_iff₀ hK_pos).mp hc₀_le
  have hK_gt : (K₀ : ℝ) < K := by dsimp [K]; push_cast; linarith
  linarith

end CutoffWeylSequence

end Papers.arxiv_2303_08703

end
