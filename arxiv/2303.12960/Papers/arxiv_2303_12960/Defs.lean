module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piotr Hajłasz, Armin Schikorra, "On the
   Gromov non-embedding theorem", arXiv:2303.12960, https://arxiv.org/abs/2303.12960, DOI:
   https://doi.org/10.1090/proc/17688. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Calculus.DifferentialForm.AltAlgebra
public import PaperLib.Geometry.SubRiemannian.CayleyHeisenberg.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Topology.MetricSpace.Holder
public import TauCeti.Analysis.Calculus.DifferentialForm.Basic
public import TauCeti.Analysis.Calculus.DifferentialForm.Regularity
public import TauCeti.Analysis.Calculus.DifferentialForm.Wedge
public import TauCeti.Analysis.Holder.Little
public import TauCeti.Analysis.Normed.Module.Alternating.Wedge.Specializations

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Shared Definitions for Hajłasz–Schikorra, "On the Gromov non-embedding theorem"

This module defines the basic analytic and geometric objects used throughout the formalization
of Hajłasz–Schikorra (`arXiv:2303.12960`):
* local Hölder seminorms `[f]_{γ, U}` and `[f]_{γ, ε, U}`;
* standard mollifiers `φ ∈ C_c^∞(𝔹^m)` and their rescalings `φ_ε` and convolutions `f_ε`;
* pullbacks `f^* κ` and top-degree integrals of differential forms on `EuclideanSpace ℝ (Fin k)`;
* the standard symplectic 2-form `ω` on `ℝ^{2n}`, the standard contact 1-form `α` on `ℝ^{2n+1}`,
  the identity `dα = 4 π^* ω`, and the Heisenberg vertical phase `φ(p, q)` on `CRHeisenberg n`.
-/

public section

noncomputable section

open MeasureTheory Metric Set Topology Filter
open scoped ContDiff NNReal

namespace Papers.arxiv_2303_12960

/-! ### Hölder Seminorms -/

section HolderSeminorms

variable {m : ℕ} {X : Type*} [PseudoMetricSpace X]

/-- Global `γ`-Hölder seminorm `[f]_{γ, U}` of `f` on `U ⊆ ℝ^m`. -/
def holderSeminorm (γ : ℝ) (U : Set (EuclideanSpace ℝ (Fin m)))
    (f : EuclideanSpace ℝ (Fin m) → X) : ℝ :=
  sSup {r : ℝ | ∃ x ∈ U, ∃ y ∈ U, x ≠ y ∧ r = dist (f x) (f y) / ‖x - y‖ ^ γ}

/-- Definition unfolding lemma for `holderSeminorm`. -/
theorem holderSeminorm_def (γ : ℝ) (U : Set (EuclideanSpace ℝ (Fin m)))
    (f : EuclideanSpace ℝ (Fin m) → X) :
    holderSeminorm γ U f =
      sSup {r : ℝ | ∃ x ∈ U, ∃ y ∈ U, x ≠ y ∧ r = dist (f x) (f y) / ‖x - y‖ ^ γ} := by
  rfl

/-- Local `γ`-Hölder seminorm `[f]_{γ, ε, U}` at scale `ε` on `U ⊆ ℝ^m`. -/
def localHolderSeminorm (γ ε : ℝ) (U : Set (EuclideanSpace ℝ (Fin m)))
    (f : EuclideanSpace ℝ (Fin m) → X) : ℝ :=
  sSup {r : ℝ | ∃ x ∈ U, ∃ y ∈ U,
    0 < ‖x - y‖ ∧ ‖x - y‖ ≤ ε ∧ r = dist (f x) (f y) / ‖x - y‖ ^ γ}

/-- Definition unfolding lemma for `localHolderSeminorm`. -/
theorem localHolderSeminorm_def (γ ε : ℝ) (U : Set (EuclideanSpace ℝ (Fin m)))
    (f : EuclideanSpace ℝ (Fin m) → X) :
    localHolderSeminorm γ ε U f =
      sSup {r : ℝ | ∃ x ∈ U, ∃ y ∈ U,
        0 < ‖x - y‖ ∧ ‖x - y‖ ≤ ε ∧ r = dist (f x) (f y) / ‖x - y‖ ^ γ} := by
  rfl

/-- The local Hölder seminorm is always nonnegative. -/
theorem localHolderSeminorm_nonneg (γ ε : ℝ) (U : Set (EuclideanSpace ℝ (Fin m)))
    (f : EuclideanSpace ℝ (Fin m) → X) :
    0 ≤ localHolderSeminorm γ ε U f := by
  rw [localHolderSeminorm_def]
  apply Real.sSup_nonneg
  rintro r ⟨x, _, y, _, hpos, _, rfl⟩
  exact div_nonneg dist_nonneg (Real.rpow_nonneg hpos.le γ)

/-- Upper bound for `localHolderSeminorm` from a pointwise difference-quotient bound. -/
theorem localHolderSeminorm_le_of_forall {γ ε M : ℝ} {U : Set (EuclideanSpace ℝ (Fin m))}
    {f : EuclideanSpace ℝ (Fin m) → X} (hM : 0 ≤ M)
    (h : ∀ x ∈ U, ∀ y ∈ U, 0 < ‖x - y‖ → ‖x - y‖ ≤ ε → dist (f x) (f y) ≤ M * ‖x - y‖ ^ γ) :
    localHolderSeminorm γ ε U f ≤ M := by
  rw [localHolderSeminorm_def]
  apply Real.sSup_le _ hM
  rintro r ⟨x, hx, y, hy, hpos, hle, rfl⟩
  exact (div_le_iff₀ (Real.rpow_pos_of_pos hpos γ)).2 (h x hx y hy hpos hle)

/-- A `HolderOnWith C γ f U` map has local Hölder seminorm bounded by `C`. -/
theorem localHolderSeminorm_le_of_holderOnWith {C γ : ℝ≥0} {ε : ℝ}
    {U : Set (EuclideanSpace ℝ (Fin m))} {f : EuclideanSpace ℝ (Fin m) → X}
    (hf : HolderOnWith C γ f U) :
    localHolderSeminorm (γ : ℝ) ε U f ≤ C := by
  refine localHolderSeminorm_le_of_forall C.coe_nonneg fun x hx y hy _ _ ↦ ?_
  have h := hf.dist_le hx hy
  simpa only [dist_eq_norm] using h

/-- Difference bound in terms of `localHolderSeminorm` for a `HolderOnWith` map. -/
theorem dist_le_localHolderSeminorm {C γ : ℝ≥0} {ε : ℝ}
    {U : Set (EuclideanSpace ℝ (Fin m))} {f : EuclideanSpace ℝ (Fin m) → X}
    (hf : HolderOnWith C γ f U) {x y : EuclideanSpace ℝ (Fin m)}
    (hx : x ∈ U) (hy : y ∈ U) (hxy : ‖x - y‖ ≤ ε) :
    dist (f x) (f y) ≤ localHolderSeminorm (γ : ℝ) ε U f * ‖x - y‖ ^ (γ : ℝ) := by
  by_cases heq : x = y
  · subst heq
    rw [dist_self]
    exact mul_nonneg (localHolderSeminorm_nonneg _ _ _ _) (Real.rpow_nonneg (norm_nonneg _) _)
  · have hpos : 0 < ‖x - y‖ := norm_sub_pos_iff.2 heq
    have hbdd : BddAbove {r : ℝ | ∃ a ∈ U, ∃ b ∈ U,
        0 < ‖a - b‖ ∧ ‖a - b‖ ≤ ε ∧ r = dist (f a) (f b) / ‖a - b‖ ^ (γ : ℝ)} := by
      refine ⟨(C : ℝ), ?_⟩
      rintro r ⟨a, ha, b, hb, hpos', _, rfl⟩
      rw [div_le_iff₀ (Real.rpow_pos_of_pos hpos' _)]
      simpa only [dist_eq_norm] using hf.dist_le ha hb
    have hmem : dist (f x) (f y) / ‖x - y‖ ^ (γ : ℝ) ∈
        {r : ℝ | ∃ a ∈ U, ∃ b ∈ U,
          0 < ‖a - b‖ ∧ ‖a - b‖ ≤ ε ∧ r = dist (f a) (f b) / ‖a - b‖ ^ (γ : ℝ)} :=
      ⟨x, hx, y, hy, hpos, hxy, rfl⟩
    have hle := le_csSup hbdd hmem
    rw [← localHolderSeminorm_def] at hle
    exact (div_le_iff₀ (Real.rpow_pos_of_pos hpos _)).1 hle

/-- If `f` is globally little `γ`-Hölder, then its local `γ`-Hölder seminorm tends to `0`
along any sequence of scales tending to `0`. -/
theorem tendsto_localHolderSeminorm_zero_of_memLittleHolder {γ : ℝ≥0}
    {U : Set (EuclideanSpace ℝ (Fin m))} {f : EuclideanSpace ℝ (Fin m) → X}
    (hf : TauCeti.MemLittleHolder γ f) {ι : Type*} {l : Filter ι} {s : ι → ℝ}
    (hs : Tendsto s l (𝓝 0)) :
    Tendsto (fun i ↦ localHolderSeminorm (γ : ℝ) (s i) U f) l (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro η hη
  obtain ⟨δ, hδ, hδf⟩ := (TauCeti.memLittleHolder_iff.1 hf) (η / 2) (half_pos hη)
  have hev : ∀ᶠ i in l, |s i| < δ := by
    have := (Metric.tendsto_nhds.1 hs) δ hδ
    filter_upwards [this] with i hi
    simpa [Real.dist_eq] using hi
  filter_upwards [hev] with i hi
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (localHolderSeminorm_nonneg _ _ _ _)]
  have hle : localHolderSeminorm (γ : ℝ) (s i) U f ≤ η / 2 := by
    refine localHolderSeminorm_le_of_forall (half_pos hη).le fun x _ y _ _ hxy ↦ ?_
    have hd : dist x y < δ := by
      rw [dist_eq_norm]
      exact hxy.trans_lt ((le_abs_self _).trans_lt hi)
    simpa only [dist_eq_norm] using hδf x y hd
  linarith

end HolderSeminorms

/-! ### Standard Mollifiers and Convolution -/

section Mollifier

/-- A standard mollifier on `ℝ^m`: smooth, nonnegative, compactly supported inside the open
unit ball `B(0, 1)`, and having integral `1`. -/
def IsStandardMollifier {m : ℕ} (φ : EuclideanSpace ℝ (Fin m) → ℝ) : Prop :=
  ContDiff ℝ ∞ φ ∧ tsupport φ ⊆ Metric.ball 0 1 ∧ (∀ x, 0 ≤ φ x) ∧ ∫ x, φ x = 1

/-- Definition unfolding lemma for `IsStandardMollifier`. -/
theorem isStandardMollifier_def {m : ℕ} (φ : EuclideanSpace ℝ (Fin m) → ℝ) :
    IsStandardMollifier φ ↔
      ContDiff ℝ ∞ φ ∧ tsupport φ ⊆ Metric.ball 0 1 ∧ (∀ x, 0 ≤ φ x) ∧ ∫ x, φ x = 1 := by
  rfl

/-- Every `ℝ^m` admits a standard mollifier (constructed from `ContDiffBump.normed`). -/
theorem exists_isStandardMollifier (m : ℕ) :
    ∃ φ : EuclideanSpace ℝ (Fin m) → ℝ, IsStandardMollifier φ := by
  let b : ContDiffBump (0 : EuclideanSpace ℝ (Fin m)) :=
    ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  refine ⟨b.normed volume, b.contDiff_normed, ?_, fun x ↦ ?_, b.integral_normed⟩
  · calc tsupport (b.normed volume)
        = closedBall 0 b.rOut := b.tsupport_normed_eq
      _ ⊆ ball 0 1 := closedBall_subset_ball (by change (1 / 2 : ℝ) < 1; norm_num)
  · rw [b.normed_def]
    exact div_nonneg (b.nonneg' x) (integral_nonneg fun y ↦ b.nonneg' y)

/-- A standard mollifier has compact support. -/
theorem IsStandardMollifier.hasCompactSupport {m : ℕ} {φ : EuclideanSpace ℝ (Fin m) → ℝ}
    (hφ : IsStandardMollifier φ) : HasCompactSupport φ := by
  rw [HasCompactSupport]
  exact (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin m)) 1).of_isClosed_subset
    (isClosed_tsupport φ) (hφ.2.1.trans ball_subset_closedBall)

/-- Rescaled mollifier `φ_ε(x) = ε^{-m} φ(x / ε)`. -/
def mollifierScale {m : ℕ} (φ : EuclideanSpace ℝ (Fin m) → ℝ) (ε : ℝ)
    (x : EuclideanSpace ℝ (Fin m)) : ℝ :=
  ε ^ (-(m : ℝ)) * φ (ε⁻¹ • x)

/-- Evaluation lemma for `mollifierScale`. -/
@[simp]
theorem mollifierScale_apply {m : ℕ} (φ : EuclideanSpace ℝ (Fin m) → ℝ) (ε : ℝ)
    (x : EuclideanSpace ℝ (Fin m)) :
    mollifierScale φ ε x = ε ^ (-(m : ℝ)) * φ (ε⁻¹ • x) := by
  rfl

/-- Mollification `f_ε(x) = ∫ z, φ_ε(z) • f(x - z) dz`. -/
def mollify {m : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (φ : EuclideanSpace ℝ (Fin m) → ℝ) (ε : ℝ)
    (f : EuclideanSpace ℝ (Fin m) → F) (x : EuclideanSpace ℝ (Fin m)) : F :=
  ∫ z, mollifierScale φ ε z • f (x - z)

/-- Evaluation lemma for `mollify`. -/
@[simp]
theorem mollify_apply {m : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (φ : EuclideanSpace ℝ (Fin m) → ℝ) (ε : ℝ)
    (f : EuclideanSpace ℝ (Fin m) → F) (x : EuclideanSpace ℝ (Fin m)) :
    mollify φ ε f x = ∫ z, mollifierScale φ ε z • f (x - z) := by
  rfl

/-- Nonnegativity of `mollifierScale` for `ε > 0`. -/
theorem mollifierScale_nonneg {m : ℕ} {φ : EuclideanSpace ℝ (Fin m) → ℝ}
    (hφ : IsStandardMollifier φ) {ε : ℝ} (hε : 0 < ε) (x : EuclideanSpace ℝ (Fin m)) :
    0 ≤ mollifierScale φ ε x := by
  rw [mollifierScale_apply]
  exact mul_nonneg (Real.rpow_nonneg hε.le _) (hφ.2.2.1 _)

/-- Smoothness of `mollifierScale`. -/
theorem contDiff_mollifierScale {m : ℕ} {φ : EuclideanSpace ℝ (Fin m) → ℝ}
    (hφ : IsStandardMollifier φ) (ε : ℝ) :
    ContDiff ℝ ∞ (mollifierScale φ ε) := by
  have hsmul : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin m) ↦ ε⁻¹ • x) :=
    contDiff_id.const_smul ε⁻¹
  exact contDiff_const.mul (hφ.1.comp hsmul)

/-- Support of `mollifierScale φ ε` is contained in `ball 0 ε`. -/
theorem tsupport_mollifierScale_subset {m : ℕ} {φ : EuclideanSpace ℝ (Fin m) → ℝ}
    (hφ : IsStandardMollifier φ) {ε : ℝ} (hε : 0 < ε) :
    tsupport (mollifierScale φ ε) ⊆ Metric.ball 0 ε := by
  intro x hx
  have h1 : x ∈ tsupport (fun y : EuclideanSpace ℝ (Fin m) ↦ φ (ε⁻¹ • y)) :=
    tsupport_mul_subset_right (f := fun _ : EuclideanSpace ℝ (Fin m) ↦ ε ^ (-(m : ℝ))) hx
  have h2 : ε⁻¹ • x ∈ tsupport φ := by
    have hcont : Continuous (fun y : EuclideanSpace ℝ (Fin m) ↦ ε⁻¹ • y) :=
      continuous_const_smul ε⁻¹
    have hsub : tsupport (fun y : EuclideanSpace ℝ (Fin m) ↦ φ (ε⁻¹ • y)) ⊆
        (fun y : EuclideanSpace ℝ (Fin m) ↦ ε⁻¹ • y) ⁻¹' tsupport φ :=
      closure_minimal (fun y hy ↦ subset_tsupport φ hy)
        ((isClosed_tsupport φ).preimage hcont)
    exact hsub h1
  have h3 : ε⁻¹ • x ∈ Metric.ball 0 1 := hφ.2.1 h2
  rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hε] at h3
  rw [mem_ball_zero_iff]
  exact ((inv_mul_lt_iff₀ hε).1 h3).trans_eq (mul_one ε)

/-- Compact support of `mollifierScale φ ε` for `ε > 0`. -/
theorem hasCompactSupport_mollifierScale {m : ℕ} {φ : EuclideanSpace ℝ (Fin m) → ℝ}
    (hφ : IsStandardMollifier φ) {ε : ℝ} (hε : 0 < ε) :
    HasCompactSupport (mollifierScale φ ε) :=
  (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin m)) ε).of_isClosed_subset
    (isClosed_tsupport _) ((tsupport_mollifierScale_subset hφ hε).trans ball_subset_closedBall)

/-- The integral of `mollifierScale φ ε` equals `1` for `ε > 0`. -/
theorem integral_mollifierScale {m : ℕ} {φ : EuclideanSpace ℝ (Fin m) → ℝ}
    (hφ : IsStandardMollifier φ) {ε : ℝ} (hε : 0 < ε) :
    ∫ z, mollifierScale φ ε z = 1 := by
  simp only [mollifierScale_apply, integral_const_mul]
  rw [Measure.integral_comp_smul]
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin m)) = m := by simp
  rw [hdim, hφ.2.2.2, smul_eq_mul, mul_one, Real.rpow_neg hε.le, Real.rpow_natCast,
    abs_of_pos (inv_pos.2 (pow_pos (inv_pos.2 hε) m)), inv_pow, inv_inv,
    inv_mul_cancel₀ (pow_ne_zero m hε.ne')]

end Mollifier

/-! ### Pullback and Integration of Differential Forms on Euclidean Space -/

section DifferentialForms

/-- Pullback `(f^* κ)_x = κ_{f(x)} ∘ (Df_x)^k` of a `k`-form `κ` on `ℝ^d` along `f : ℝ^m → ℝ^d`. -/
def formPullback {m d k : ℕ}
    (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d))
    (κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) [⋀^Fin k]→L[ℝ] ℝ)
    (x : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin m) [⋀^Fin k]→L[ℝ] ℝ :=
  (κ (f x)).compContinuousLinearMap (fderiv ℝ f x)

/-- Evaluation lemma for `formPullback`. -/
@[simp]
theorem formPullback_apply {m d k : ℕ}
    (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d))
    (κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) [⋀^Fin k]→L[ℝ] ℝ)
    (x : EuclideanSpace ℝ (Fin m)) :
    formPullback f κ x = (κ (f x)).compContinuousLinearMap (fderiv ℝ f x) := by
  rfl

/-- Vector evaluation lemma for `formPullback`. -/
theorem formPullback_apply_vec {m d k : ℕ}
    (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d))
    (κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) [⋀^Fin k]→L[ℝ] ℝ)
    (x : EuclideanSpace ℝ (Fin m)) (v : Fin k → EuclideanSpace ℝ (Fin m)) :
    formPullback f κ x v = κ (f x) (fun i ↦ fderiv ℝ f x (v i)) := by
  rfl

/-- Pullback of the zero form is zero. -/
@[simp]
theorem formPullback_zero {m d k : ℕ}
    (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d)) :
    formPullback f (0 : EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) [⋀^Fin k]→L[ℝ] ℝ) = 0 := by
  ext x v; simp

/-- Pullback preserves sums of forms. -/
@[simp]
theorem formPullback_add {m d k : ℕ}
    (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d))
    (κ₁ κ₂ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) [⋀^Fin k]→L[ℝ] ℝ) :
    formPullback f (κ₁ + κ₂) = formPullback f κ₁ + formPullback f κ₂ := by
  ext x v; simp

/-- Pullback preserves scalar multiplication by a function. -/
theorem formPullback_smul_fun {m d k : ℕ}
    (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d))
    (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) [⋀^Fin k]→L[ℝ] ℝ) (x) :
    formPullback f (fun y ↦ g y • κ y) x = g (f x) • formPullback f κ x := by
  ext v; simp

/-- Pullback commutes with the wedge product. -/
theorem formPullback_wedge {m d k l : ℕ}
    (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d))
    (κ₁ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) [⋀^Fin k]→L[ℝ] ℝ)
    (κ₂ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) [⋀^Fin l]→L[ℝ] ℝ) (x) :
    formPullback f (fun y ↦ (κ₁ y).wedge (κ₂ y)) x =
      (formPullback f κ₁ x).wedge (formPullback f κ₂ x) := by
  simp only [formPullback_apply]
  exact (ContinuousAlternatingMap.wedge_compContinuousLinearMap (fderiv ℝ f x) _ _).symm

/-- Pullback commutes with `domDomCongr`. -/
theorem formPullback_domDomCongr {m d a b : ℕ} (h : a = b)
    (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d))
    (κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) [⋀^Fin a]→L[ℝ] ℝ) (x) :
    formPullback f (fun y ↦ (κ y).domDomCongr (finCongr h)) x =
      (formPullback f κ x).domDomCongr (finCongr h) := by
  ext v
  simp [ContinuousAlternatingMap.domDomCongr_apply, Function.comp_assoc]

/-- Pullback commutes with exterior differentiation (`d(f^* κ) = f^*(dκ)`). -/
theorem extDeriv_formPullback {m d k : ℕ}
    {f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d)}
    {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) [⋀^Fin k]→L[ℝ] ℝ}
    {x : EuclideanSpace ℝ (Fin m)}
    (hf : ContDiffAt ℝ 2 f x) (hκ : DifferentiableAt ℝ κ (f x)) :
    extDeriv (formPullback f κ) x = formPullback f (extDeriv κ) x := by
  have heq : formPullback f κ = fun y ↦ (κ (f y)).compContinuousLinearMap (fderiv ℝ f y) := by
    ext y v; rfl
  rw [heq, formPullback_apply]
  exact extDeriv_pullback (𝕜 := ℝ) (r := (2 : WithTop ℕ∞)) hκ hf (by simp)

/-- Pullback of a smooth form by a smooth map is smooth. -/
theorem contDiff_formPullback {m d k : ℕ} {r : ℕ∞}
    {f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d)}
    {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) [⋀^Fin k]→L[ℝ] ℝ}
    (hf : ContDiff ℝ (r + 1) f) (hκ : ContDiff ℝ r κ) :
    ContDiff ℝ r (formPullback f κ) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  exact (hf.contDiffAt).differentialForm_pullback hκ.contDiffAt

/-- Functoriality of pullback `(g ∘ f)^* κ = f^* (g^* κ)`. -/
theorem formPullback_comp {m₁ m₂ d k : ℕ}
    {f : EuclideanSpace ℝ (Fin m₁) → EuclideanSpace ℝ (Fin m₂)}
    {g : EuclideanSpace ℝ (Fin m₂) → EuclideanSpace ℝ (Fin d)}
    (κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) [⋀^Fin k]→L[ℝ] ℝ)
    {x : EuclideanSpace ℝ (Fin m₁)}
    (hg : DifferentiableAt ℝ g (f x)) (hf : DifferentiableAt ℝ f x) :
    formPullback (g ∘ f) κ x = formPullback f (formPullback g κ) x := by
  ext v
  simp [fderiv_comp x hg hf]

/-- Pointwise operator-norm bound for a pulled-back `k`-form. -/
theorem norm_formPullback_le {m d k : ℕ}
    (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d))
    (κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) [⋀^Fin k]→L[ℝ] ℝ)
    (x : EuclideanSpace ℝ (Fin m)) :
    ‖formPullback f κ x‖ ≤ ‖κ (f x)‖ * ‖fderiv ℝ f x‖ ^ k := by
  rw [formPullback_apply]
  refine ContinuousAlternatingMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  calc ‖(κ (f x)).compContinuousLinearMap (fderiv ℝ f x) v‖
      = ‖κ (f x) (fun i ↦ fderiv ℝ f x (v i))‖ := rfl
    _ ≤ ‖κ (f x)‖ * ∏ i : Fin k, ‖fderiv ℝ f x (v i)‖ := (κ (f x)).le_opNorm _
    _ ≤ ‖κ (f x)‖ * ∏ i : Fin k, (‖fderiv ℝ f x‖ * ‖v i‖) := by
        gcongr with i
        exact (fderiv ℝ f x).le_opNorm (v i)
    _ = ‖κ (f x)‖ * ‖fderiv ℝ f x‖ ^ k * ∏ i : Fin k, ‖v i‖ := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          mul_assoc]

/-- Integral of a top-degree `k`-form on a subset `s ⊆ ℝ^k` against the standard orientation. -/
def formIntegralOn {k : ℕ} (s : Set (EuclideanSpace ℝ (Fin k)))
    (η : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k) [⋀^Fin k]→L[ℝ] ℝ) : ℝ :=
  ∫ x in s, η x (EuclideanSpace.basisFun (Fin k) ℝ)

/-- Definition unfolding lemma for `formIntegralOn`. -/
theorem formIntegralOn_def {k : ℕ} (s : Set (EuclideanSpace ℝ (Fin k)))
    (η : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k) [⋀^Fin k]→L[ℝ] ℝ) :
    formIntegralOn s η = ∫ x in s, η x (EuclideanSpace.basisFun (Fin k) ℝ) := by
  rfl

/-- Congruence for `formIntegralOn`. -/
theorem formIntegralOn_congr {k : ℕ} {s : Set (EuclideanSpace ℝ (Fin k))}
    (hs : MeasurableSet s)
    {η₁ η₂ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k) [⋀^Fin k]→L[ℝ] ℝ}
    (h : ∀ x ∈ s, η₁ x = η₂ x) :
    formIntegralOn s η₁ = formIntegralOn s η₂ := by
  rw [formIntegralOn_def, formIntegralOn_def]
  exact setIntegral_congr_fun hs fun x hx ↦ by rw [h x hx]

end DifferentialForms

/-! ### Symplectic Form on `ℝ^{2n}`, Contact Form on `ℝ^{2n+1}`, and Heisenberg Phase -/

section HeisenbergGeometry

/-- Index of the `x_j`-coordinate in `ℝ^{2n+1}`, matching `CRHeisenberg.coordIdxEquiv`. -/
def heisXIdx (n : ℕ) (j : Fin n) : Fin (2 * n + 1) :=
  CRHeisenberg.coordIdxEquiv n (Sum.inl (Sum.inl j))

/-- Index of the `y_j`-coordinate in `ℝ^{2n+1}`, matching `CRHeisenberg.coordIdxEquiv`. -/
def heisYIdx (n : ℕ) (j : Fin n) : Fin (2 * n + 1) :=
  CRHeisenberg.coordIdxEquiv n (Sum.inl (Sum.inr j))

/-- Index of the vertical `t`-coordinate in `ℝ^{2n+1}` (`Fin.last (2 * n)`). -/
def heisTIdx (n : ℕ) : Fin (2 * n + 1) :=
  CRHeisenberg.coordIdxEquiv n (Sum.inr ())

/-- `heisTIdx n` is `Fin.last (2 * n)`. -/
@[simp]
theorem heisTIdx_eq_last (n : ℕ) : heisTIdx n = Fin.last (2 * n) :=
  CRHeisenberg.coordIdxEquiv_inr n

/-- `heisXIdx n j` is distinct from `Fin.last (2 * n)`. -/
theorem heisXIdx_ne_last (n : ℕ) (j : Fin n) : heisXIdx n j ≠ Fin.last (2 * n) := by
  rw [← heisTIdx_eq_last]
  intro h
  have := (CRHeisenberg.coordIdxEquiv n).injective h
  cases this

/-- `heisYIdx n j` is distinct from `Fin.last (2 * n)`. -/
theorem heisYIdx_ne_last (n : ℕ) (j : Fin n) : heisYIdx n j ≠ Fin.last (2 * n) := by
  rw [← heisTIdx_eq_last]
  intro h
  have := (CRHeisenberg.coordIdxEquiv n).injective h
  cases this

/-- Horizontal index equivalence `Fin n ⊕ Fin n ≃ Fin (2 * n)`. -/
def sympIdxEquiv (n : ℕ) : Fin n ⊕ Fin n ≃ Fin (2 * n) :=
  finSumFinEquiv.trans (finCongr (by omega))

/-- Index of `x_j` in `ℝ^{2n}`. -/
def sympXIdx (n : ℕ) (j : Fin n) : Fin (2 * n) :=
  sympIdxEquiv n (Sum.inl j)

/-- Index of `y_j` in `ℝ^{2n}`. -/
def sympYIdx (n : ℕ) (j : Fin n) : Fin (2 * n) :=
  sympIdxEquiv n (Sum.inr j)

/-- Numerical value of `sympXIdx n j`. -/
@[simp]
theorem sympXIdx_val (n : ℕ) (j : Fin n) : (sympXIdx n j).val = j.val := by
  simp [sympXIdx, sympIdxEquiv, finSumFinEquiv]

/-- Numerical value of `sympYIdx n j`. -/
@[simp]
theorem sympYIdx_val (n : ℕ) (j : Fin n) : (sympYIdx n j).val = n + j.val := by
  simp [sympYIdx, sympIdxEquiv, finSumFinEquiv]
  omega

/-- Orthogonal projection `π : ℝ^{2n+1} → ℝ^{2n}`, `(x, y, t) ↦ (x, y)`. -/
def heisProj (n : ℕ) :
    EuclideanSpace ℝ (Fin (2 * n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (2 * n)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ WithLp.toLp 2 (fun i : Fin (2 * n) ↦
        v (CRHeisenberg.coordIdxEquiv n (Sum.inl ((sympIdxEquiv n).symm i))))
      map_add' := fun u v ↦ by ext i; simp
      map_smul' := fun c v ↦ by ext i; simp }

/-- Evaluation of `heisProj`. -/
@[simp]
theorem heisProj_apply (n : ℕ) (v : EuclideanSpace ℝ (Fin (2 * n + 1))) (i : Fin (2 * n)) :
    heisProj n v i = v (CRHeisenberg.coordIdxEquiv n (Sum.inl ((sympIdxEquiv n).symm i))) := by
  rfl

/-- Evaluation of `heisProj` on `sympXIdx`. -/
theorem heisProj_sympXIdx (n : ℕ) (v : EuclideanSpace ℝ (Fin (2 * n + 1))) (j : Fin n) :
    heisProj n v (sympXIdx n j) = v (heisXIdx n j) := by
  simp [heisProj_apply, sympXIdx, heisXIdx]

/-- Evaluation of `heisProj` on `sympYIdx`. -/
theorem heisProj_sympYIdx (n : ℕ) (v : EuclideanSpace ℝ (Fin (2 * n + 1))) (j : Fin n) :
    heisProj n v (sympYIdx n j) = v (heisYIdx n j) := by
  simp [heisProj_apply, sympYIdx, heisYIdx]

/-- Inclusion `ι : ℝ^{2n} → ℝ^{2n+1}`, `(x, y) ↦ (x, y, 0)`. -/
def heisIncl (n : ℕ) :
    EuclideanSpace ℝ (Fin (2 * n)) →L[ℝ] EuclideanSpace ℝ (Fin (2 * n + 1)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ WithLp.toLp 2 (fun i : Fin (2 * n + 1) ↦
        match (CRHeisenberg.coordIdxEquiv n).symm i with
        | Sum.inl s => v (sympIdxEquiv n s)
        | Sum.inr () => 0)
      map_add' := fun u v ↦ by
        ext i; simp only [PiLp.add_apply]
        cases h : (CRHeisenberg.coordIdxEquiv n).symm i <;> simp
      map_smul' := fun c v ↦ by
        ext i; simp only [PiLp.smul_apply]
        cases h : (CRHeisenberg.coordIdxEquiv n).symm i <;> simp }

/-- Evaluation of `heisIncl` on horizontal indices. -/
@[simp]
theorem heisIncl_apply_inl (n : ℕ) (v : EuclideanSpace ℝ (Fin (2 * n))) (s : Fin n ⊕ Fin n) :
    heisIncl n v (CRHeisenberg.coordIdxEquiv n (Sum.inl s)) = v (sympIdxEquiv n s) := by
  change (match (CRHeisenberg.coordIdxEquiv n).symm
      (CRHeisenberg.coordIdxEquiv n (Sum.inl s)) with
    | Sum.inl s' => v (sympIdxEquiv n s')
    | Sum.inr () => 0) = v (sympIdxEquiv n s)
  simp

/-- Evaluation of `heisIncl` on the vertical index. -/
@[simp]
theorem heisIncl_apply_last (n : ℕ) (v : EuclideanSpace ℝ (Fin (2 * n))) :
    heisIncl n v (Fin.last (2 * n)) = 0 := by
  rw [← heisTIdx_eq_last]
  change (match (CRHeisenberg.coordIdxEquiv n).symm
      (CRHeisenberg.coordIdxEquiv n (Sum.inr ())) with
    | Sum.inl s' => v (sympIdxEquiv n s')
    | Sum.inr () => 0) = 0
  simp

/-- `heisProj ∘ heisIncl = id`. -/
@[simp]
theorem heisProj_heisIncl (n : ℕ) (v : EuclideanSpace ℝ (Fin (2 * n))) :
    heisProj n (heisIncl n v) = v := by
  ext i; simp

/-- The vertical unit basis vector `e_t = ∂_t ∈ ℝ^{2n+1}`. -/
def heisVertVec (n : ℕ) : EuclideanSpace ℝ (Fin (2 * n + 1)) :=
  EuclideanSpace.single (Fin.last (2 * n)) 1

/-- Coordinate evaluation of `heisVertVec`. -/
@[simp]
theorem heisVertVec_apply (n : ℕ) (i : Fin (2 * n + 1)) :
    heisVertVec n i = if i = Fin.last (2 * n) then 1 else 0 := by
  simp [heisVertVec, PiLp.single_apply]

/-- `heisProj` annihilates the vertical basis vector `e_t`. -/
@[simp]
theorem heisProj_heisVertVec (n : ℕ) : heisProj n (heisVertVec n) = 0 := by
  ext i
  have hne : CRHeisenberg.coordIdxEquiv n (Sum.inl ((sympIdxEquiv n).symm i)) ≠
      Fin.last (2 * n) := by
    rw [← heisTIdx_eq_last]
    intro h
    have := (CRHeisenberg.coordIdxEquiv n).injective h
    cases this
  simp [heisProj_apply, hne]

/-- Decomposition of any vector in `ℝ^{2n+1}` into horizontal and vertical parts. -/
theorem heis_vec_decomp (n : ℕ) (v : EuclideanSpace ℝ (Fin (2 * n + 1))) :
    v = heisIncl n (heisProj n v) + v (Fin.last (2 * n)) • heisVertVec n := by
  ext i
  obtain ⟨idx, rfl⟩ := (CRHeisenberg.coordIdxEquiv n).surjective i
  rcases idx with s | ⟨⟩
  · have hne : CRHeisenberg.coordIdxEquiv n (Sum.inl s) ≠ Fin.last (2 * n) := by
      rw [← heisTIdx_eq_last]
      intro h; have := (CRHeisenberg.coordIdxEquiv n).injective h; cases this
    simp [hne]
  · change v (heisTIdx n) =
      (heisIncl n (heisProj n v) + v (Fin.last (2 * n)) • heisVertVec n) (heisTIdx n)
    simp

/-- Coordinate 1-form `dx_i` on `ℝ^d`. -/
def coordOneForm {d : ℕ} (i : Fin d) :
    EuclideanSpace ℝ (Fin d) [⋀^Fin 1]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ (EuclideanSpace ℝ (Fin d)) ℝ (0 : Fin 1)
    (EuclideanSpace.proj i)

/-- Evaluation of `coordOneForm`. -/
@[simp]
theorem coordOneForm_apply {d : ℕ} (i : Fin d)
    (v : Fin 1 → EuclideanSpace ℝ (Fin d)) :
    coordOneForm i v = v 0 i := by
  rfl

/-- Standard symplectic 2-form `ω = ∑_{j=0}^{n-1} dx_j ∧ dy_j` on `ℝ^{2n}`. -/
def symplecticForm (n : ℕ) :
    EuclideanSpace ℝ (Fin (2 * n)) [⋀^Fin 2]→L[ℝ] ℝ :=
  ∑ j : Fin n, (coordOneForm (sympXIdx n j)).wedge (coordOneForm (sympYIdx n j))

/-- Evaluation of `symplecticForm` on a pair of vectors. -/
theorem symplecticForm_apply_pair (n : ℕ) (v w : EuclideanSpace ℝ (Fin (2 * n))) :
    symplecticForm n ![v, w] =
      ∑ j : Fin n, (v (sympXIdx n j) * w (sympYIdx n j) -
        w (sympXIdx n j) * v (sympYIdx n j)) := by
  simp [symplecticForm, ContinuousAlternatingMap.wedge_apply_one_one]

/-- Standard contact 1-form `α = dt + 2 ∑_{j=0}^{n-1} (x_j dy_j - y_j dx_j)` on `ℝ^{2n+1}`. -/
def contactForm (n : ℕ) (p : EuclideanSpace ℝ (Fin (2 * n + 1))) :
    EuclideanSpace ℝ (Fin (2 * n + 1)) [⋀^Fin 1]→L[ℝ] ℝ :=
  coordOneForm (heisTIdx n) +
    (2 : ℝ) • ∑ j : Fin n,
      (p (heisXIdx n j) • coordOneForm (heisYIdx n j) -
        p (heisYIdx n j) • coordOneForm (heisXIdx n j))

/-- Evaluation of `contactForm` on a vector `v`. -/
@[simp]
theorem contactForm_apply (n : ℕ) (p : EuclideanSpace ℝ (Fin (2 * n + 1)))
    (v : Fin 1 → EuclideanSpace ℝ (Fin (2 * n + 1))) :
    contactForm n p v =
      v 0 (heisTIdx n) +
        2 * ∑ j : Fin n,
          (p (heisXIdx n j) * v 0 (heisYIdx n j) -
            p (heisYIdx n j) * v 0 (heisXIdx n j)) := by
  simp [contactForm, smul_eq_mul]

/-- Evaluating `contactForm n p` on the vertical basis vector `e_t` yields `1`. -/
theorem contactForm_apply_vertVec (n : ℕ) (p : EuclideanSpace ℝ (Fin (2 * n + 1))) :
    contactForm n p ![heisVertVec n] = 1 := by
  simp [contactForm_apply, heisXIdx_ne_last, heisYIdx_ne_last]

/-- `contactForm n` is smooth (`C^∞`). -/
theorem contDiff_contactForm (n : ℕ) : ContDiff ℝ ∞ (contactForm n) := by
  let L : EuclideanSpace ℝ (Fin (2 * n + 1)) →L[ℝ]
      EuclideanSpace ℝ (Fin (2 * n + 1)) [⋀^Fin 1]→L[ℝ] ℝ :=
    (2 : ℝ) • ∑ j : Fin n,
      ((EuclideanSpace.proj (heisXIdx n j)).smulRight (coordOneForm (heisYIdx n j)) -
        (EuclideanSpace.proj (heisYIdx n j)).smulRight (coordOneForm (heisXIdx n j)))
  have hfun : contactForm n = fun p ↦ coordOneForm (heisTIdx n) + L p := by
    ext p v
    simp [L, contactForm, EuclideanSpace.proj]
  rw [hfun]
  exact contDiff_const.add L.contDiff

/-- Exterior derivative of the standard contact 1-form: `dα = 4 π^* ω`. -/
theorem extDeriv_contactForm (n : ℕ) (p : EuclideanSpace ℝ (Fin (2 * n + 1))) :
    extDeriv (contactForm n) p =
      (4 : ℝ) • (symplecticForm n).compContinuousLinearMap (heisProj n) := by
  ext v
  have hv : v = ![v 0, v 1] := by
    ext i; fin_cases i <;> rfl
  rw [hv]
  have hdiff : DifferentiableAt ℝ (contactForm n) p :=
    (contDiff_contactForm n).differentiable (by simp) p
  rw [TauCeti.extDeriv_apply_pair_of_differentiableAt hdiff (v 0) (v 1)]
  have hlin (w u : EuclideanSpace ℝ (Fin (2 * n + 1))) :
      fderiv ℝ (fun y ↦ contactForm n y (fun _ ↦ w)) p u =
        2 * ∑ j : Fin n,
          (u (heisXIdx n j) * w (heisYIdx n j) - u (heisYIdx n j) * w (heisXIdx n j)) := by
    let L : EuclideanSpace ℝ (Fin (2 * n + 1)) →L[ℝ] ℝ :=
      (2 : ℝ) • ∑ j : Fin n,
        (w (heisYIdx n j) • EuclideanSpace.proj (heisXIdx n j) -
          w (heisXIdx n j) • EuclideanSpace.proj (heisYIdx n j))
    have hfun : (fun y ↦ contactForm n y (fun _ ↦ w)) = fun y ↦ w (heisTIdx n) + L y := by
      ext y
      simp only [contactForm_apply, L, FunLike.coe_smul, Pi.smul_apply, FunLike.coe_sum,
        Finset.sum_apply, FunLike.coe_sub, Pi.sub_apply, EuclideanSpace.proj, PiLp.proj_apply,
        smul_eq_mul]
      congr 1
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hfun]
    have hhas : HasFDerivAt (fun y ↦ w (heisTIdx n) + L y) L p :=
      ((hasFDerivAt_const _ p).add L.hasFDerivAt).congr_fderiv (by simp)
    rw [hhas.fderiv]
    simp only [L, FunLike.coe_smul, Pi.smul_apply, FunLike.coe_sum, Finset.sum_apply,
      FunLike.coe_sub, Pi.sub_apply, EuclideanSpace.proj, PiLp.proj_apply, smul_eq_mul]
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hlin (v 1) (v 0), hlin (v 0) (v 1)]
  have hcomp : (heisProj n ∘ ![v 0, v 1]) = ![heisProj n (v 0), heisProj n (v 1)] := by
    ext i; fin_cases i <;> rfl
  simp only [ContinuousAlternatingMap.smul_apply,
    ContinuousAlternatingMap.compContinuousLinearMap_apply, hcomp, symplecticForm_apply_pair,
    smul_eq_mul, heisProj_sympXIdx, heisProj_sympYIdx]
  rw [← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- The Heisenberg vertical phase `φ(p, q) = (q⁻¹ * p).vert` from eq. (2) of the paper. -/
def heisPhase {n : ℕ} (p q : CRHeisenberg n) : ℝ :=
  (q⁻¹ * p).vert

/-- Definition unfolding lemma for `heisPhase`. -/
theorem heisPhase_def {n : ℕ} (p q : CRHeisenberg n) :
    heisPhase p q = (q⁻¹ * p).vert := by
  rfl

/-- Explicit coordinate formula matching eq. (2):
`φ(p, q) = t - t' + 2 ∑_j (x'_j y_j - x_j y'_j)`. -/
theorem heisPhase_eq_sum {n : ℕ} (p q : CRHeisenberg n) :
    heisPhase p q =
      CRHeisenberg.euclidCoords n p (heisTIdx n) -
        CRHeisenberg.euclidCoords n q (heisTIdx n) +
        2 * ∑ j : Fin n,
          (CRHeisenberg.euclidCoords n q (heisXIdx n j) *
            CRHeisenberg.euclidCoords n p (heisYIdx n j) -
          CRHeisenberg.euclidCoords n p (heisXIdx n j) *
            CRHeisenberg.euclidCoords n q (heisYIdx n j)) := by
  rw [heisPhase_def, CRHeisenberg.mul_vert_eq_sum]
  simp only [CRHeisenberg.inv_vert, CRHeisenberg.inv_horiz, PiLp.neg_apply, Complex.neg_re,
    Complex.neg_im, CRHeisenberg.euclidCoords_apply, heisTIdx, heisXIdx, heisYIdx,
    CRHeisenberg.coords_vert, CRHeisenberg.coords_re, CRHeisenberg.coords_im]
  have hsum : ∑ j : Fin n,
      (-(q.horiz j).im * (p.horiz j).re - -(q.horiz j).re * (p.horiz j).im) =
      ∑ j : Fin n, ((q.horiz j).re * (p.horiz j).im - (p.horiz j).re * (q.horiz j).im) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hsum]
  ring

/-- `|φ(p, q)| ≤ d_K(p, q)^2`. -/
theorem abs_heisPhase_le_dist_sq {n : ℕ} (p q : CRHeisenberg n) :
    |heisPhase p q| ≤ dist p q ^ 2 := by
  rw [heisPhase_def, dist_comm, CRHeisenberg.dist_def]
  exact CRHeisenberg.abs_vert_le_sq_koranyiNorm (q⁻¹ * p)

/-- The horizontal projection norm `‖π(p) - π(q)‖` equals `‖(q⁻¹ * p).horiz‖`. -/
private theorem norm_heisProj_sub_eq_horiz {n : ℕ} (p q : CRHeisenberg n) :
    ‖heisProj n (CRHeisenberg.euclidCoords n p) -
        heisProj n (CRHeisenberg.euclidCoords n q)‖ = ‖(q⁻¹ * p).horiz‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq, ← (sympIdxEquiv n).sum_comp, Fintype.sum_sum_type]
  simp only [PiLp.sub_apply, heisProj_apply, Equiv.symm_apply_apply,
    CRHeisenberg.euclidCoords_apply, CRHeisenberg.coords_re, CRHeisenberg.coords_im,
    Real.norm_eq_abs, sq_abs]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [CRHeisenberg.mul_horiz, CRHeisenberg.inv_horiz, PiLp.add_apply, PiLp.neg_apply,
    Complex.norm_def, Real.sq_sqrt (Complex.normSq_nonneg _), Complex.normSq_apply]
  simp only [Complex.add_re, Complex.neg_re, Complex.add_im, Complex.neg_im]
  ring

/-- **Equation (1) identity** (`main.tex:355-357`):
`d_K(p, q) = (|π(p) - π(q)|^4 + |φ(p, q)|^2)^{1/4}`. -/
theorem dist_koranyi_eq {n : ℕ} (p q : CRHeisenberg n) :
    dist p q =
      (‖heisProj n (CRHeisenberg.euclidCoords n p) -
          heisProj n (CRHeisenberg.euclidCoords n q)‖ ^ 4 +
        |heisPhase p q| ^ 2) ^ (1 / 4 : ℝ) := by
  rw [dist_comm, CRHeisenberg.dist_def, CRHeisenberg.koranyiNorm_eq_rpow,
    norm_heisProj_sub_eq_horiz, heisPhase_def, sq_abs]

/-- **Equation (1) two-sided comparison** (`main.tex:357-360`):
`(1/2) * (|π(p) - π(q)| + |φ(p, q)|^{1/2}) ≤ d_K(p, q) ≤ |π(p) - π(q)| + |φ(p, q)|^{1/2}`. -/
theorem dist_koranyi_equiv {n : ℕ} (p q : CRHeisenberg n) :
    (1 / 2 : ℝ) *
      (‖heisProj n (CRHeisenberg.euclidCoords n p) -
          heisProj n (CRHeisenberg.euclidCoords n q)‖ +
        |heisPhase p q| ^ (1 / 2 : ℝ)) ≤ dist p q ∧
    dist p q ≤
      ‖heisProj n (CRHeisenberg.euclidCoords n p) -
          heisProj n (CRHeisenberg.euclidCoords n q)‖ +
        |heisPhase p q| ^ (1 / 2 : ℝ) := by
  set a : ℝ := ‖heisProj n (CRHeisenberg.euclidCoords n p) -
      heisProj n (CRHeisenberg.euclidCoords n q)‖
  set b : ℝ := |heisPhase p q| ^ (1 / 2 : ℝ)
  have ha : 0 ≤ a := norm_nonneg _
  have hb : 0 ≤ b := Real.rpow_nonneg (abs_nonneg _) _
  have hb4 : b ^ 4 = |heisPhase p q| ^ 2 := by
    dsimp only [b]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]
    norm_num
  have hd : dist p q = (a ^ 4 + b ^ 4) ^ (1 / 4 : ℝ) := by
    rw [dist_koranyi_eq, hb4]
  rw [hd]
  have h14 : (0 : ℝ) ≤ 1 / 4 := by norm_num
  constructor
  · have hle : ((1 / 2 : ℝ) * (a + b)) ^ 4 ≤ a ^ 4 + b ^ 4 := by
      have h1 : (a + b) ^ 4 ≤ 8 * (a ^ 4 + b ^ 4) := by
        nlinarith [sq_nonneg (a - b), sq_nonneg (a ^ 2 - b ^ 2)]
      have h2 : ((1 / 2 : ℝ) * (a + b)) ^ 4 = (a + b) ^ 4 / 16 := by ring
      have h3 : 0 ≤ a ^ 4 + b ^ 4 := by positivity
      linarith
    calc (1 / 2 : ℝ) * (a + b)
        = (((1 / 2 : ℝ) * (a + b)) ^ 4) ^ (1 / 4 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
      _ ≤ (a ^ 4 + b ^ 4) ^ (1 / 4 : ℝ) :=
            Real.rpow_le_rpow (by positivity) hle h14
  · have hle : a ^ 4 + b ^ 4 ≤ (a + b) ^ 4 := by
      have hdiff : (a + b) ^ 4 - (a ^ 4 + b ^ 4) =
          4 * a ^ 3 * b + 6 * a ^ 2 * b ^ 2 + 4 * a * b ^ 3 := by ring
      have hpos : 0 ≤ 4 * a ^ 3 * b + 6 * a ^ 2 * b ^ 2 + 4 * a * b ^ 3 := by positivity
      linarith
    calc (a ^ 4 + b ^ 4) ^ (1 / 4 : ℝ)
        ≤ ((a + b) ^ 4) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by positivity) hle h14
      _ = a + b := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num

end HeisenbergGeometry

end Papers.arxiv_2303_12960
