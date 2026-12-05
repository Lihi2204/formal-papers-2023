module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Christian Offen, Sina Ober-Blöbaum, "Learning of discrete models of variational PDEs from data",
arXiv:2308.05082v2, https://arxiv.org/abs/2308.05082v2, DOI: https://doi.org/10.1063/5.0172287.
Original paper copyright (c) 2023 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.Analysis.Calculus.ContDiff.Operations

import Mathlib.Algebra.Ring.Periodic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Normed.Group.Completeness
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Filter.Defs
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.Separation.Hausdorff

/-!
# The `C^1` Torus Banach Space `TorusC1`

This module constructs the Banach space `TorusC1 T₀ b E` of bi-periodic `C^1` fields
`ℝ × ℝ → E` equipped with the exact `C^1` supremum norm `‖u‖_W = sup ‖u‖ + sup ‖Du‖`, and proves
completeness (`CompleteSpace`) whenever `E` is complete
(`Appendix.tex` `\label{sec:ProofPalaisTW}`).

## Main declarations

- `Papers.arxiv_2308_05082.TorusC1`: structure of bi-periodic `C^1` fields on the 2-torus.
- `Papers.arxiv_2308_05082.TorusC1.dt`, `Papers.arxiv_2308_05082.TorusC1.dx`:
  partial time and spatial derivatives with periodicity and 1D `deriv` characterizations.
- `Papers.arxiv_2308_05082.TorusC1.c0Norm`, `Papers.arxiv_2308_05082.TorusC1.c1DerivNorm`,
  `Papers.arxiv_2308_05082.TorusC1.norm_eq_sup_fundamentalDomain`: `C^1` Banach norm and
  completeness (`CompleteSpace`).

## Source correspondence

* `Appendix.tex`, `\label{sec:ProofPalaisTW}` (lines 299–325), establishing completeness of
  `W = C^1(X, ℝ^d)` under `‖·‖_W`.

## Formalization Notes

None.
-/


@[expose] public section

open Filter Set TopologicalSpace
open scoped Topology Interval

namespace Papers.arxiv_2308_05082

private lemma exists_mem_Icc_periodic {T : ℝ} (hT : 0 < T) (t : ℝ) :
    ∃ r ∈ Set.Icc (0 : ℝ) T, ∃ k : ℤ, t = r + k * T := by
  let k : ℤ := ⌊t / T⌋
  refine ⟨t - k * T, ?_, k, by ring⟩
  have h1 : (k : ℝ) ≤ t / T := Int.floor_le (t / T)
  have h2 : t / T < (k : ℝ) + 1 := Int.lt_floor_add_one (t / T)
  exact ⟨by have := (le_div_iff₀ hT).mp h1; linarith,
    by have := (div_lt_iff₀ hT).mp h2; linarith⟩

private lemma image_biperiodic_eq_Icc {α : Type*} {T₀ b : ℝ} (hT₀ : 0 < T₀) (hb : 0 < b)
    {g : ℝ × ℝ → α}
    (hper₁ : ∀ t x, g (t + T₀, x) = g (t, x))
    (hper₂ : ∀ t x, g (t, x + b) = g (t, x)) :
    Set.range g = g '' (Set.Icc 0 T₀ ×ˢ Set.Icc 0 b) := by
  have hper₁z : ∀ (k : ℤ) t x, g (t + k * T₀, x) = g (t, x) := fun k t x ↦ by
    have hp : Function.Periodic (fun s ↦ g (s, x)) T₀ := fun s ↦ hper₁ s x
    simpa [zsmul_eq_mul] using hp.int_mul k t
  have hper₂z : ∀ (k : ℤ) t x, g (t, x + k * b) = g (t, x) := fun k t x ↦ by
    have hp : Function.Periodic (fun y ↦ g (t, y)) b := fun y ↦ hper₂ t y
    simpa [zsmul_eq_mul] using hp.int_mul k x
  ext y
  constructor
  · rintro ⟨⟨t, x⟩, rfl⟩
    obtain ⟨r₁, hr₁, k₁, rfl⟩ := exists_mem_Icc_periodic hT₀ t
    obtain ⟨r₂, hr₂, k₂, rfl⟩ := exists_mem_Icc_periodic hb x
    refine ⟨(r₁, r₂), ⟨hr₁, hr₂⟩, ?_⟩
    rw [hper₁z k₁ r₁ _, hper₂z k₂ r₁ r₂]
  · rintro ⟨p, _, rfl⟩
    exact ⟨p, rfl⟩

private lemma bddAbove_range_norm_biperiodic {F : Type*} [SeminormedAddCommGroup F]
    {T₀ b : ℝ} (hT₀ : 0 < T₀) (hb : 0 < b) {g : ℝ × ℝ → F} (hg : Continuous g)
    (hper₁ : ∀ t x, g (t + T₀, x) = g (t, x))
    (hper₂ : ∀ t x, g (t, x + b) = g (t, x)) :
    BddAbove (Set.range fun p : ℝ × ℝ ↦ ‖g p‖) := by
  have himg : Set.range (fun p ↦ ‖g p‖) = (fun p ↦ ‖g p‖) '' (Set.Icc 0 T₀ ×ˢ Set.Icc 0 b) :=
    image_biperiodic_eq_Icc hT₀ hb
      (fun t x ↦ by simp [hper₁ t x]) (fun t x ↦ by simp [hper₂ t x])
  rw [himg]
  exact ((isCompact_Icc.prod isCompact_Icc).image hg.norm).bddAbove

private lemma fderiv_biperiodic_fst {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T₀ : ℝ} {u : ℝ × ℝ → E} (hper₁ : ∀ t x, u (t + T₀, x) = u (t, x)) (t x : ℝ) :
    fderiv ℝ u (t + T₀, x) = fderiv ℝ u (t, x) := by
  have heq : (fun p : ℝ × ℝ ↦ u (p + (T₀, 0))) = u := by
    ext ⟨s, y⟩; simpa using hper₁ s y
  have hshift := fderiv_comp_add_right (𝕜 := ℝ) (f := u) (x := (t, x)) (T₀, 0)
  rw [heq] at hshift
  simpa using hshift.symm

private lemma fderiv_biperiodic_snd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {b : ℝ} {u : ℝ × ℝ → E} (hper₂ : ∀ t x, u (t, x + b) = u (t, x)) (t x : ℝ) :
    fderiv ℝ u (t, x + b) = fderiv ℝ u (t, x) := by
  have heq : (fun p : ℝ × ℝ ↦ u (p + (0, b))) = u := by
    ext ⟨s, y⟩; simpa using hper₂ s y
  have hshift := fderiv_comp_add_right (𝕜 := ℝ) (f := u) (x := (t, x)) (0, b)
  rw [heq] at hshift
  simpa using hshift.symm

/-- The Banach space `C^1(X, E)` of bi-periodic `C^1` functions on the torus
`X = ([0, T₀]/∼) × ([0, b]/∼)` with values in a real normed space `E`, represented by `C^1`
functions `u : ℝ × ℝ → E` periodic of period `T₀` in the first coordinate and `b` in the second. -/
structure TorusC1 (T₀ b : ℝ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  /-- The underlying `C^1` bi-periodic function `ℝ × ℝ → E`. -/
  toFun : ℝ × ℝ → E
  /-- Continuous differentiability (`C^1`) on `ℝ × ℝ`. -/
  contDiff : ContDiff ℝ 1 toFun
  /-- Periodicity of period `T₀` in the first (time) variable. -/
  periodic_fst : ∀ t x : ℝ, toFun (t + T₀, x) = toFun (t, x)
  /-- Periodicity of period `b` in the second (space) variable. -/
  periodic_snd : ∀ t x : ℝ, toFun (t, x + b) = toFun (t, x)

instance {T₀ b : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    FunLike (TorusC1 T₀ b E) (ℝ × ℝ) E where
  coe u := u.toFun
  coe_injective u v h := by cases u; cases v; cases h; rfl

namespace TorusC1

variable {T₀ b : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

@[ext] theorem ext {u v : TorusC1 T₀ b E} (h : ∀ p, u p = v p) : u = v :=
  DFunLike.ext u v h

/-- Coercion of `TorusC1` agrees with `toFun`. -/
@[simp] theorem coe_mk (f : ℝ × ℝ → E) (hc hp₁ hp₂) :
    ((⟨f, hc, hp₁, hp₂⟩ : TorusC1 T₀ b E) : ℝ × ℝ → E) = f := rfl

@[simp] theorem periodic_fst_apply (u : TorusC1 T₀ b E) (t x : ℝ) :
    u (t + T₀, x) = u (t, x) := u.periodic_fst t x

@[simp] theorem periodic_snd_apply (u : TorusC1 T₀ b E) (t x : ℝ) :
    u (t, x + b) = u (t, x) := u.periodic_snd t x

/-- Continuous differentiability implies continuity for `u : TorusC1 T₀ b E`. -/
theorem continuous (u : TorusC1 T₀ b E) : Continuous u := u.contDiff.continuous

/-- Continuous differentiability implies everywhere differentiability for `u : TorusC1 T₀ b E`. -/
theorem differentiable (u : TorusC1 T₀ b E) : Differentiable ℝ (u : ℝ × ℝ → E) :=
  u.contDiff.differentiable one_ne_zero

/-- The Fréchet derivative `p ↦ Du(p)` is continuous on `ℝ × ℝ`. -/
theorem continuous_fderiv (u : TorusC1 T₀ b E) : Continuous (fderiv ℝ (u : ℝ × ℝ → E)) :=
  u.contDiff.continuous_fderiv one_ne_zero

/-- Periodicity of `Du` in the first variable. -/
theorem fderiv_periodic_fst (u : TorusC1 T₀ b E) (t x : ℝ) :
    fderiv ℝ (u : ℝ × ℝ → E) (t + T₀, x) = fderiv ℝ (u : ℝ × ℝ → E) (t, x) :=
  fderiv_biperiodic_fst u.periodic_fst t x

/-- Periodicity of `Du` in the second variable. -/
theorem fderiv_periodic_snd (u : TorusC1 T₀ b E) (t x : ℝ) :
    fderiv ℝ (u : ℝ × ℝ → E) (t, x + b) = fderiv ℝ (u : ℝ × ℝ → E) (t, x) :=
  fderiv_biperiodic_snd u.periodic_snd t x

/-- Partial time derivative `∂_t u(t, x) = Du(t, x) (1, 0)`. -/
noncomputable def dt (u : TorusC1 T₀ b E) (p : ℝ × ℝ) : E :=
  fderiv ℝ (u : ℝ × ℝ → E) p (1, 0)

theorem dt_def (u : TorusC1 T₀ b E) (p : ℝ × ℝ) :
    u.dt p = fderiv ℝ (u : ℝ × ℝ → E) p (1, 0) := rfl

/-- Temporal `T₀`-periodicity of the partial time derivative `u.dt`. -/
theorem dt_periodic_fst (u : TorusC1 T₀ b E) (t x : ℝ) : u.dt (t + T₀, x) = u.dt (t, x) := by
  simp only [dt_def, u.fderiv_periodic_fst]

/-- Spatial `b`-periodicity of the partial time derivative `u.dt`. -/
theorem dt_periodic_snd (u : TorusC1 T₀ b E) (t x : ℝ) : u.dt (t, x + b) = u.dt (t, x) := by
  simp only [dt_def, u.fderiv_periodic_snd]

/-- Partial spatial derivative `∂_x u(t, x) = Du(t, x) (0, 1)`. -/
noncomputable def dx (u : TorusC1 T₀ b E) (p : ℝ × ℝ) : E :=
  fderiv ℝ (u : ℝ × ℝ → E) p (0, 1)

theorem dx_def (u : TorusC1 T₀ b E) (p : ℝ × ℝ) :
    u.dx p = fderiv ℝ (u : ℝ × ℝ → E) p (0, 1) := rfl

/-- Temporal `T₀`-periodicity of the partial spatial derivative `u.dx`. -/
theorem dx_periodic_fst (u : TorusC1 T₀ b E) (t x : ℝ) : u.dx (t + T₀, x) = u.dx (t, x) := by
  simp only [dx_def, u.fderiv_periodic_fst]

/-- Spatial `b`-periodicity of the partial spatial derivative `u.dx`. -/
theorem dx_periodic_snd (u : TorusC1 T₀ b E) (t x : ℝ) : u.dx (t, x + b) = u.dx (t, x) := by
  simp only [dx_def, u.fderiv_periodic_snd]

/-- The partial time derivative `u.dt (t, x)` equals the 1D derivative `deriv (s ↦ u(s, x)) t`. -/
theorem dt_eq_deriv (u : TorusC1 T₀ b E) (t x : ℝ) :
    u.dt (t, x) = deriv (fun s ↦ u (s, x)) t := by
  have h1 : HasFDerivAt (fun s : ℝ ↦ (s, x)) (ContinuousLinearMap.inl ℝ ℝ ℝ) t :=
    (hasFDerivAt_id t).prodMk (hasFDerivAt_const x t)
  have h2 : HasFDerivAt (fun s : ℝ ↦ u (s, x))
      ((fderiv ℝ (u : ℝ × ℝ → E) (t, x)).comp (ContinuousLinearMap.inl ℝ ℝ ℝ)) t :=
    (u.differentiable (t, x)).hasFDerivAt.comp t h1
  simpa [dt, ContinuousLinearMap.inl_apply] using h2.hasDerivAt.deriv.symm

/-- The partial spatial derivative `u.dx (t, x)` equals the 1D derivative
`deriv (y ↦ u(t, y)) x`. -/
theorem dx_eq_deriv (u : TorusC1 T₀ b E) (t x : ℝ) :
    u.dx (t, x) = deriv (fun y ↦ u (t, y)) x := by
  have h1 : HasFDerivAt (fun y : ℝ ↦ (t, y)) (ContinuousLinearMap.inr ℝ ℝ ℝ) x :=
    (hasFDerivAt_const t x).prodMk (hasFDerivAt_id x)
  have h2 : HasFDerivAt (fun y : ℝ ↦ u (t, y))
      ((fderiv ℝ (u : ℝ × ℝ → E) (t, x)).comp (ContinuousLinearMap.inr ℝ ℝ ℝ)) x :=
    (u.differentiable (t, x)).hasFDerivAt.comp x h1
  simpa [dx, ContinuousLinearMap.inr_apply] using h2.hasDerivAt.deriv.symm

instance : Zero (TorusC1 T₀ b E) where
  zero := ⟨fun _ ↦ 0, contDiff_const, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

instance : Add (TorusC1 T₀ b E) where
  add u v := ⟨fun p ↦ u p + v p, u.contDiff.add v.contDiff,
    fun t x ↦ by simp, fun t x ↦ by simp⟩

instance : Neg (TorusC1 T₀ b E) where
  neg u := ⟨fun p ↦ -u p, u.contDiff.neg, fun t x ↦ by simp, fun t x ↦ by simp⟩

instance : Sub (TorusC1 T₀ b E) where
  sub u v := ⟨fun p ↦ u p - v p, u.contDiff.sub v.contDiff,
    fun t x ↦ by simp, fun t x ↦ by simp⟩

instance : SMul ℕ (TorusC1 T₀ b E) where
  smul n u :=
    { toFun := fun p ↦ n • u p
      contDiff := by
        have hfun : (fun p ↦ n • u p) = fun p ↦ (n : ℝ) • u p :=
          funext fun p ↦ (Nat.cast_smul_eq_nsmul ℝ n (u p)).symm
        rw [hfun]
        exact contDiff_const.smul u.contDiff
      periodic_fst := fun t x ↦ by simp
      periodic_snd := fun t x ↦ by simp }

instance : SMul ℤ (TorusC1 T₀ b E) where
  smul z u :=
    { toFun := fun p ↦ z • u p
      contDiff := by
        have hfun : (fun p ↦ z • u p) = fun p ↦ (z : ℝ) • u p :=
          funext fun p ↦ (Int.cast_smul_eq_zsmul ℝ z (u p)).symm
        rw [hfun]
        exact contDiff_const.smul u.contDiff
      periodic_fst := fun t x ↦ by simp
      periodic_snd := fun t x ↦ by simp }

instance : SMul ℝ (TorusC1 T₀ b E) where
  smul a u := ⟨fun p ↦ a • u p, contDiff_const.smul u.contDiff,
    fun t x ↦ by simp, fun t x ↦ by simp⟩

@[simp] theorem zero_apply (p : ℝ × ℝ) : ((0 : TorusC1 T₀ b E) : ℝ × ℝ → E) p = 0 := rfl
@[simp] theorem add_apply (u v : TorusC1 T₀ b E) (p : ℝ × ℝ) : (u + v) p = u p + v p := rfl
@[simp] theorem neg_apply (u : TorusC1 T₀ b E) (p : ℝ × ℝ) : (-u) p = -u p := rfl
@[simp] theorem sub_apply (u v : TorusC1 T₀ b E) (p : ℝ × ℝ) : (u - v) p = u p - v p := rfl
@[simp] theorem smul_apply (a : ℝ) (u : TorusC1 T₀ b E) (p : ℝ × ℝ) : (a • u) p = a • u p := rfl

instance : AddCommGroup (TorusC1 T₀ b E) :=
  DFunLike.coe_injective.addCommGroup (⇑·) rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance : Module ℝ (TorusC1 T₀ b E) :=
  DFunLike.coe_injective.module ℝ
    { toFun := (⇑·), map_zero' := rfl, map_add' := fun _ _ ↦ rfl } (fun _ _ ↦ rfl)

/-- The `C^0` seminorm `sup_{p ∈ ℝ × ℝ} ‖u(p)‖` of a bi-periodic `C^1` function. -/
noncomputable def c0Norm (u : TorusC1 T₀ b E) : ℝ :=
  ⨆ p : ℝ × ℝ, ‖u p‖

theorem c0Norm_def (u : TorusC1 T₀ b E) : u.c0Norm = ⨆ p : ℝ × ℝ, ‖u p‖ := rfl

/-- The `C^1` derivative seminorm `sup_{p ∈ ℝ × ℝ} ‖Du(p)‖` of a bi-periodic `C^1` function. -/
noncomputable def c1DerivNorm (u : TorusC1 T₀ b E) : ℝ :=
  ⨆ p : ℝ × ℝ, ‖fderiv ℝ (u : ℝ × ℝ → E) p‖

theorem c1DerivNorm_def (u : TorusC1 T₀ b E) :
    u.c1DerivNorm = ⨆ p : ℝ × ℝ, ‖fderiv ℝ (u : ℝ × ℝ → E) p‖ := rfl

/-- The `C^1` Banach norm `‖u‖_W = sup ‖u(t, x)‖ + sup ‖Du(t, x)‖`. -/
noncomputable instance : Norm (TorusC1 T₀ b E) where
  norm u := u.c0Norm + u.c1DerivNorm

theorem norm_def (u : TorusC1 T₀ b E) : ‖u‖ = u.c0Norm + u.c1DerivNorm := rfl

section NormedSpaceStructure

variable [Fact (0 < T₀)] [Fact (0 < b)]

/-- The pointwise norm `‖u(p)‖` of `u : TorusC1 T₀ b E` is bounded above on `ℝ × ℝ`. -/
theorem bddAbove_range_norm (u : TorusC1 T₀ b E) :
    BddAbove (Set.range fun p : ℝ × ℝ ↦ ‖u p‖) :=
  bddAbove_range_norm_biperiodic Fact.out Fact.out u.continuous u.periodic_fst u.periodic_snd

/-- The derivative operator norm `‖Du(p)‖` of `u : TorusC1 T₀ b E` is bounded above on `ℝ × ℝ`. -/
theorem bddAbove_range_fderiv_norm (u : TorusC1 T₀ b E) :
    BddAbove (Set.range fun p : ℝ × ℝ ↦ ‖fderiv ℝ (u : ℝ × ℝ → E) p‖) :=
  bddAbove_range_norm_biperiodic Fact.out Fact.out u.continuous_fderiv
    u.fderiv_periodic_fst u.fderiv_periodic_snd

/-- Pointwise evaluation is bounded by `c0Norm`. -/
theorem norm_apply_le_c0Norm (u : TorusC1 T₀ b E) (p : ℝ × ℝ) : ‖u p‖ ≤ u.c0Norm :=
  le_ciSup u.bddAbove_range_norm p

/-- Pointwise Fréchet derivative norm is bounded by `c1DerivNorm`. -/
theorem norm_fderiv_le_c1DerivNorm (u : TorusC1 T₀ b E) (p : ℝ × ℝ) :
    ‖fderiv ℝ (u : ℝ × ℝ → E) p‖ ≤ u.c1DerivNorm :=
  le_ciSup u.bddAbove_range_fderiv_norm p

/-- Nonnegativity of `c0Norm`. -/
theorem c0Norm_nonneg (u : TorusC1 T₀ b E) : 0 ≤ u.c0Norm :=
  (norm_nonneg (u (0, 0))).trans (u.norm_apply_le_c0Norm (0, 0))

/-- Nonnegativity of `c1DerivNorm`. -/
theorem c1DerivNorm_nonneg (u : TorusC1 T₀ b E) : 0 ≤ u.c1DerivNorm :=
  (norm_nonneg (fderiv ℝ (u : ℝ × ℝ → E) (0, 0))).trans (u.norm_fderiv_le_c1DerivNorm (0, 0))

/-- Pointwise evaluation is bounded by the `C^1` norm `‖u‖`. -/
theorem norm_apply_le_norm (u : TorusC1 T₀ b E) (p : ℝ × ℝ) : ‖u p‖ ≤ ‖u‖ :=
  (u.norm_apply_le_c0Norm p).trans (le_add_of_nonneg_right u.c1DerivNorm_nonneg)

/-- Pointwise Fréchet derivative operator norm is bounded by `‖u‖`. -/
theorem norm_fderiv_le_norm (u : TorusC1 T₀ b E) (p : ℝ × ℝ) :
    ‖fderiv ℝ (u : ℝ × ℝ → E) p‖ ≤ ‖u‖ :=
  (u.norm_fderiv_le_c1DerivNorm p).trans (le_add_of_nonneg_left u.c0Norm_nonneg)

/-- Pointwise partial time derivative `‖u.dt p‖` is bounded by `‖u‖`. -/
theorem norm_dt_le_norm (u : TorusC1 T₀ b E) (p : ℝ × ℝ) : ‖u.dt p‖ ≤ ‖u‖ := by
  calc ‖u.dt p‖ ≤ ‖fderiv ℝ (u : ℝ × ℝ → E) p‖ * ‖((1 : ℝ), (0 : ℝ))‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ = ‖fderiv ℝ (u : ℝ × ℝ → E) p‖ := by simp [Prod.norm_def]
    _ ≤ ‖u‖ := u.norm_fderiv_le_norm p

/-- Pointwise partial spatial derivative `‖u.dx p‖` is bounded by `‖u‖`. -/
theorem norm_dx_le_norm (u : TorusC1 T₀ b E) (p : ℝ × ℝ) : ‖u.dx p‖ ≤ ‖u‖ := by
  calc ‖u.dx p‖ ≤ ‖fderiv ℝ (u : ℝ × ℝ → E) p‖ * ‖((0 : ℝ), (1 : ℝ))‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ = ‖fderiv ℝ (u : ℝ × ℝ → E) p‖ := by simp [Prod.norm_def]
    _ ≤ ‖u‖ := u.norm_fderiv_le_norm p

theorem c0Norm_le_iff (u : TorusC1 T₀ b E) {C : ℝ} (_hC : 0 ≤ C) :
    u.c0Norm ≤ C ↔ ∀ p : ℝ × ℝ, ‖u p‖ ≤ C :=
  ⟨fun h p ↦ (u.norm_apply_le_c0Norm p).trans h, fun h ↦ ciSup_le h⟩

theorem c1DerivNorm_le_iff (u : TorusC1 T₀ b E) {C : ℝ} (_hC : 0 ≤ C) :
    u.c1DerivNorm ≤ C ↔ ∀ p : ℝ × ℝ, ‖fderiv ℝ (u : ℝ × ℝ → E) p‖ ≤ C :=
  ⟨fun h p ↦ (u.norm_fderiv_le_c1DerivNorm p).trans h, fun h ↦ ciSup_le h⟩

private theorem c0Norm_add_le (u v : TorusC1 T₀ b E) : (u + v).c0Norm ≤ u.c0Norm + v.c0Norm := by
  rw [c0Norm_le_iff _ (add_nonneg u.c0Norm_nonneg v.c0Norm_nonneg)]
  intro p
  exact (norm_add_le (u p) (v p)).trans
    (add_le_add (u.norm_apply_le_c0Norm p) (v.norm_apply_le_c0Norm p))

private theorem c1DerivNorm_add_le (u v : TorusC1 T₀ b E) :
    (u + v).c1DerivNorm ≤ u.c1DerivNorm + v.c1DerivNorm := by
  rw [c1DerivNorm_le_iff _ (add_nonneg u.c1DerivNorm_nonneg v.c1DerivNorm_nonneg)]
  intro p
  have hf : fderiv ℝ ((u + v : TorusC1 T₀ b E) : ℝ × ℝ → E) p =
      fderiv ℝ (u : ℝ × ℝ → E) p + fderiv ℝ (v : ℝ × ℝ → E) p :=
    fderiv_add (u.differentiable p) (v.differentiable p)
  rw [hf]
  exact (norm_add_le _ _).trans
    (add_le_add (u.norm_fderiv_le_c1DerivNorm p) (v.norm_fderiv_le_c1DerivNorm p))

private theorem c0Norm_smul (a : ℝ) (u : TorusC1 T₀ b E) :
    (a • u).c0Norm = ‖a‖ * u.c0Norm := by
  refine le_antisymm ?_ ?_
  · rw [c0Norm_le_iff _ (mul_nonneg (norm_nonneg a) u.c0Norm_nonneg)]
    intro p
    simpa [norm_smul] using mul_le_mul_of_nonneg_left (u.norm_apply_le_c0Norm p) (norm_nonneg a)
  · by_cases ha : a = 0
    · simp [ha, c0Norm_nonneg]
    · have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha
      rw [← le_div_iff₀' ha_pos, c0Norm_le_iff _ (div_nonneg (a • u).c0Norm_nonneg ha_pos.le)]
      intro p
      rw [le_div_iff₀' ha_pos, ← norm_smul]
      exact (a • u).norm_apply_le_c0Norm p

private theorem c1DerivNorm_smul (a : ℝ) (u : TorusC1 T₀ b E) :
    (a • u).c1DerivNorm = ‖a‖ * u.c1DerivNorm := by
  have hfd : ∀ p, fderiv ℝ ((a • u : TorusC1 T₀ b E) : ℝ × ℝ → E) p =
      a • fderiv ℝ (u : ℝ × ℝ → E) p := fun p ↦ fderiv_const_smul (u.differentiable p) a
  refine le_antisymm ?_ ?_
  · rw [c1DerivNorm_le_iff _ (mul_nonneg (norm_nonneg a) u.c1DerivNorm_nonneg)]
    intro p; rw [hfd p, norm_smul]
    exact mul_le_mul_of_nonneg_left (u.norm_fderiv_le_c1DerivNorm p) (norm_nonneg a)
  · by_cases ha : a = 0
    · simp [ha, c1DerivNorm_nonneg]
    · have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha
      rw [← le_div_iff₀' ha_pos,
        c1DerivNorm_le_iff _ (div_nonneg (a • u).c1DerivNorm_nonneg ha_pos.le)]
      intro p; rw [le_div_iff₀' ha_pos, ← norm_smul, ← hfd p]
      exact (a • u).norm_fderiv_le_c1DerivNorm p

/-- `NormedSpace.Core` data for `TorusC1 T₀ b E`. -/
lemma normedSpaceCore : NormedSpace.Core ℝ (TorusC1 T₀ b E) where
  norm_nonneg u := add_nonneg u.c0Norm_nonneg u.c1DerivNorm_nonneg
  norm_eq_zero_iff u := by
    constructor
    · intro h
      ext p
      have h0 : ‖u p‖ ≤ 0 := h ▸ u.norm_apply_le_norm p
      exact norm_eq_zero.mp (le_antisymm h0 (norm_nonneg (u p)))
    · intro hu; subst hu
      have h0 : (0 : TorusC1 T₀ b E).c0Norm = 0 := by
        refine le_antisymm ?_ (c0Norm_nonneg _)
        rw [c0Norm_le_iff _ le_rfl]; intro p; simp
      have h1 : (0 : TorusC1 T₀ b E).c1DerivNorm = 0 := by
        refine le_antisymm ?_ (c1DerivNorm_nonneg _)
        rw [c1DerivNorm_le_iff _ le_rfl]; intro p
        change ‖fderiv ℝ (fun _ : ℝ × ℝ ↦ (0 : E)) p‖ ≤ 0; simp
      change (0 : TorusC1 T₀ b E).c0Norm + (0 : TorusC1 T₀ b E).c1DerivNorm = 0
      rw [h0, h1, add_zero]
  norm_smul a u := by
    change (a • u).c0Norm + (a • u).c1DerivNorm = ‖a‖ * (u.c0Norm + u.c1DerivNorm)
    rw [c0Norm_smul, c1DerivNorm_smul]; ring
  norm_triangle u v := by
    change (u + v).c0Norm + (u + v).c1DerivNorm ≤
      (u.c0Norm + u.c1DerivNorm) + (v.c0Norm + v.c1DerivNorm)
    linarith [c0Norm_add_le u v, c1DerivNorm_add_le u v]

/-- `TorusC1 T₀ b E` is a real normed additive commutative group with the `C^1` norm. -/
noncomputable instance : NormedAddCommGroup (TorusC1 T₀ b E) :=
  NormedAddCommGroup.ofCore normedSpaceCore

/-- `TorusC1 T₀ b E` is a real normed space. -/
noncomputable instance : NormedSpace ℝ (TorusC1 T₀ b E) :=
  NormedSpace.ofCore normedSpaceCore

/-- The `C^1` norm on `TorusC1 T₀ b E` equals the sum of the suprema over the compact fundamental
rectangle `[0, T₀] × [0, b]`. -/
theorem norm_eq_sup_fundamentalDomain (u : TorusC1 T₀ b E) :
    ‖u‖ = sSup ((fun p ↦ ‖u p‖) '' (Set.Icc 0 T₀ ×ˢ Set.Icc 0 b)) +
      sSup ((fun p ↦ ‖fderiv ℝ (u : ℝ × ℝ → E) p‖) '' (Set.Icc 0 T₀ ×ˢ Set.Icc 0 b)) := by
  have h1 : Set.range (fun p : ℝ × ℝ ↦ ‖u p‖) =
      (fun p ↦ ‖u p‖) '' (Set.Icc 0 T₀ ×ˢ Set.Icc 0 b) :=
    image_biperiodic_eq_Icc Fact.out Fact.out
      (fun t x ↦ by simp) (fun t x ↦ by simp)
  have h2 : Set.range (fun p : ℝ × ℝ ↦ ‖fderiv ℝ (u : ℝ × ℝ → E) p‖) =
      (fun p ↦ ‖fderiv ℝ (u : ℝ × ℝ → E) p‖) '' (Set.Icc 0 T₀ ×ˢ Set.Icc 0 b) :=
    image_biperiodic_eq_Icc Fact.out Fact.out
      (fun t x ↦ by rw [u.fderiv_periodic_fst]) (fun t x ↦ by rw [u.fderiv_periodic_snd])
  simp only [norm_def, c0Norm, c1DerivNorm, iSup, h1, h2]

/-- **Banach space completeness of `TorusC1 T₀ b E`:**
Whenever `E` is a real Banach space and `T₀, b > 0`, `TorusC1 T₀ b E` is complete in the `C^1`
norm. -/
instance [CompleteSpace E] : CompleteSpace (TorusC1 T₀ b E) := by
  refine Metric.complete_of_cauchySeq_tendsto fun seq hseq ↦ ?_
  rw [Metric.cauchySeq_iff] at hseq
  have hval_cauchy : ∀ p : ℝ × ℝ, CauchySeq (fun n ↦ seq n p) := fun p ↦ by
    rw [Metric.cauchySeq_iff]; intro ε hε
    obtain ⟨N, hN⟩ := hseq ε hε
    exact ⟨N, fun m hm n hn ↦ by
      rw [dist_eq_norm]
      exact lt_of_le_of_lt ((seq m - seq n).norm_apply_le_norm p)
        (by simpa [dist_eq_norm] using hN m hm n hn)⟩
  have hder_cauchy : ∀ p : ℝ × ℝ, CauchySeq (fun n ↦ fderiv ℝ (seq n : ℝ × ℝ → E) p) := fun p ↦ by
    rw [Metric.cauchySeq_iff]; intro ε hε
    obtain ⟨N, hN⟩ := hseq ε hε
    exact ⟨N, fun m hm n hn ↦ by
      rw [dist_eq_norm, ← fderiv_sub ((seq m).differentiable p) ((seq n).differentiable p)]
      exact lt_of_le_of_lt ((seq m - seq n).norm_fderiv_le_norm p)
        (by simpa [dist_eq_norm] using hN m hm n hn)⟩
  let g : ℝ × ℝ → E := fun p ↦ limUnder atTop (fun n ↦ seq n p)
  let g' : ℝ × ℝ → ((ℝ × ℝ) →L[ℝ] E) :=
    fun p ↦ limUnder atTop (fun n ↦ fderiv ℝ (seq n : ℝ × ℝ → E) p)
  have hg_lim : ∀ p, Tendsto (fun n ↦ seq n p) atTop (𝓝 (g p)) := fun p ↦
    (cauchySeq_tendsto_of_complete (hval_cauchy p)).choose_spec |> fun h ↦ by
      simpa [g, h.limUnder_eq] using h
  have hg'_lim : ∀ p, Tendsto (fun n ↦ fderiv ℝ (seq n : ℝ × ℝ → E) p) atTop (𝓝 (g' p)) :=
    fun p ↦ (cauchySeq_tendsto_of_complete (hder_cauchy p)).choose_spec |> fun h ↦ by
      simpa [g', h.limUnder_eq] using h
  have hg_unif : TendstoUniformly (fun n p ↦ seq n p) g atTop := by
    rw [Metric.tendstoUniformly_iff]; intro ε hε
    obtain ⟨N, hN⟩ := hseq (ε / 2) (half_pos hε)
    rw [Filter.eventually_atTop]; refine ⟨N, fun n hn p ↦ ?_⟩
    have hle : dist (seq n p) (g p) ≤ ε / 2 := by
      refine le_of_tendsto ((tendsto_const_nhds (x := seq n p)).dist (hg_lim p)) ?_
      rw [Filter.eventually_atTop]; refine ⟨N, fun m hm ↦ ?_⟩
      rw [dist_eq_norm]
      exact ((seq n - seq m).norm_apply_le_norm p).trans
        (le_of_lt (by simpa [dist_eq_norm] using hN n hn m hm))
    rw [dist_comm]; linarith
  have hg'_unif : TendstoUniformly (fun n p ↦ fderiv ℝ (seq n : ℝ × ℝ → E) p) g' atTop := by
    rw [Metric.tendstoUniformly_iff]; intro ε hε
    obtain ⟨N, hN⟩ := hseq (ε / 2) (half_pos hε)
    rw [Filter.eventually_atTop]; refine ⟨N, fun n hn p ↦ ?_⟩
    have hle : dist (fderiv ℝ (seq n : ℝ × ℝ → E) p) (g' p) ≤ ε / 2 := by
      refine le_of_tendsto
        ((tendsto_const_nhds (x := fderiv ℝ (seq n : ℝ × ℝ → E) p)).dist (hg'_lim p)) ?_
      rw [Filter.eventually_atTop]; refine ⟨N, fun m hm ↦ ?_⟩
      rw [dist_eq_norm, ← fderiv_sub ((seq n).differentiable p) ((seq m).differentiable p)]
      exact ((seq n - seq m).norm_fderiv_le_norm p).trans
        (le_of_lt (by simpa [dist_eq_norm] using hN n hn m hm))
    rw [dist_comm]; linarith
  have hg_fderiv : ∀ p, HasFDerivAt g (g' p) p := fun p ↦
    hasFDerivAt_of_tendstoUniformly hg'_unif
      (fun n q ↦ ((seq n).differentiable q).hasFDerivAt) hg_lim p
  have hg'_cont : Continuous g' :=
    hg'_unif.continuous (Filter.Frequently.of_forall fun n ↦ (seq n).continuous_fderiv)
  have hg_contDiff : ContDiff ℝ 1 g := by
    rw [contDiff_one_iff_fderiv]
    refine ⟨fun p ↦ (hg_fderiv p).differentiableAt, ?_⟩
    have heq : fderiv ℝ g = g' := funext fun p ↦ (hg_fderiv p).fderiv
    rw [heq]; exact hg'_cont
  have hper₁ : ∀ t x, g (t + T₀, x) = g (t, x) := fun t x ↦ by
    have h2 : Tendsto (fun n ↦ seq n (t + T₀, x)) atTop (𝓝 (g (t, x))) := by
      have heq : (fun n ↦ seq n (t + T₀, x)) = fun n ↦ seq n (t, x) :=
        funext fun n ↦ (seq n).periodic_fst t x
      rw [heq]; exact hg_lim (t, x)
    exact tendsto_nhds_unique (hg_lim (t + T₀, x)) h2
  have hper₂ : ∀ t x, g (t, x + b) = g (t, x) := fun t x ↦ by
    have h2 : Tendsto (fun n ↦ seq n (t, x + b)) atTop (𝓝 (g (t, x))) := by
      have heq : (fun n ↦ seq n (t, x + b)) = fun n ↦ seq n (t, x) :=
        funext fun n ↦ (seq n).periodic_snd t x
      rw [heq]; exact hg_lim (t, x)
    exact tendsto_nhds_unique (hg_lim (t, x + b)) h2
  let u : TorusC1 T₀ b E := ⟨g, hg_contDiff, hper₁, hper₂⟩
  refine ⟨u, ?_⟩
  rw [Metric.tendsto_atTop]; intro ε hε
  rw [Metric.tendstoUniformly_iff] at hg_unif hg'_unif
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp (hg_unif (ε / 4) (by linarith))
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp (hg'_unif (ε / 4) (by linarith))
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  rw [dist_eq_norm, norm_def]
  have h0 : (seq n - u).c0Norm ≤ ε / 4 := by
    rw [c0Norm_le_iff _ (by linarith)]; intro p
    have hp := hN₁ n (le_of_max_le_left hn) p
    rw [dist_comm, dist_eq_norm] at hp; exact hp.le
  have h1 : (seq n - u).c1DerivNorm ≤ ε / 4 := by
    rw [c1DerivNorm_le_iff _ (by linarith)]; intro p
    have hfd : fderiv ℝ ((seq n - u : TorusC1 T₀ b E) : ℝ × ℝ → E) p =
        fderiv ℝ (seq n : ℝ × ℝ → E) p - g' p := by
      change fderiv ℝ (fun q ↦ seq n q - u q) p = _
      have hu_eq : (u : ℝ × ℝ → E) = g := rfl
      rw [fderiv_fun_sub ((seq n).differentiable p) (u.differentiable p),
        hu_eq, (hg_fderiv p).fderiv]
    rw [hfd]
    have hp := hN₂ n (le_of_max_le_right hn) p
    rw [dist_comm, dist_eq_norm] at hp; exact hp.le
  linarith

end NormedSpaceStructure

end TorusC1

end Papers.arxiv_2308_05082
