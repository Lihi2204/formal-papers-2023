module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Christian Offen, Sina Ober-Blöbaum, "Learning of discrete models of variational PDEs from data",
arXiv:2308.05082v2, https://arxiv.org/abs/2308.05082v2, DOI: https://doi.org/10.1063/5.0172287.
Original paper copyright (c) 2023 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.Analysis.Normed.Operator.LinearIsometry
public import Papers.arxiv_2308_05082.TorusC1

import Mathlib.Algebra.Ring.Periodic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Topology.UniformSpace.Compact

/-!
# Torus Translations and Circle `C^1` Space

This module constructs the translation linear isometry equivalences `TorusC1.translateLIE` on
`TorusC1 T₀ b E`, proves strong continuity of the travelling-wave shift orbit
`s ↦ TorusC1.translateLIE s (c * s) u`, and defines the `b`-periodic `C^1` circle space
`CircleC1 b E` (`Appendix.tex` `\label{sec:ProofPalaisTW}`).

## Main declarations

- `Papers.arxiv_2308_05082.TorusC1.translateFun`,
  `Papers.arxiv_2308_05082.TorusC1.translateLIE`,
  `Papers.arxiv_2308_05082.TorusC1.translateLIE_apply`,
  `Papers.arxiv_2308_05082.TorusC1.continuous_translateLIE_orbit`:
  spacetime translation isometries and strong orbit continuity on `TorusC1`.
- `Papers.arxiv_2308_05082.CircleC1`: `b`-periodic `C^1` circle function space `ℝ → E`.

## Source correspondence

* `Appendix.tex`, `\label{sec:ProofPalaisTW}` (lines 299–325), strong continuity of torus shifts
  and the reduced circle space `C^1([0, b]/∼, E)`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set TopologicalSpace
open scoped Topology

namespace Papers.arxiv_2308_05082

private lemma exists_mem_Icc_periodic {T : ℝ} (hT : 0 < T) (t : ℝ) :
    ∃ r ∈ Set.Icc (0 : ℝ) T, ∃ k : ℤ, t = r + k * T := by
  let k : ℤ := ⌊t / T⌋
  refine ⟨t - k * T, ?_, k, by ring⟩
  have h1 : (k : ℝ) ≤ t / T := Int.floor_le (t / T)
  have h2 : t / T < (k : ℝ) + 1 := Int.lt_floor_add_one (t / T)
  exact ⟨by have := (le_div_iff₀ hT).mp h1; linarith,
    by have := (div_lt_iff₀ hT).mp h2; linarith⟩

private lemma uniformContinuous_of_biperiodic {F : Type*} [NormedAddCommGroup F]
    {T₀ b : ℝ} (hT₀ : 0 < T₀) (hb : 0 < b) {g : ℝ × ℝ → F} (hg : Continuous g)
    (hper₁ : ∀ t x, g (t + T₀, x) = g (t, x))
    (hper₂ : ∀ t x, g (t, x + b) = g (t, x)) :
    UniformContinuous g := by
  have hper₁z : ∀ (k : ℤ) t x, g (t + k * T₀, x) = g (t, x) := fun k t x ↦ by
    have hp : Function.Periodic (fun s ↦ g (s, x)) T₀ := fun s ↦ hper₁ s x
    simpa [zsmul_eq_mul] using hp.int_mul k t
  have hper₂z : ∀ (k : ℤ) t x, g (t, x + k * b) = g (t, x) := fun k t x ↦ by
    have hp : Function.Periodic (fun y ↦ g (t, y)) b := fun y ↦ hper₂ t y
    simpa [zsmul_eq_mul] using hp.int_mul k x
  let K : Set (ℝ × ℝ) := Set.Icc (-T₀) (2 * T₀) ×ˢ Set.Icc (-b) (2 * b)
  have hucK : UniformContinuousOn g K :=
    (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hg.continuousOn
  rw [Metric.uniformContinuous_iff]
  intro ε hε
  rw [Metric.uniformContinuousOn_iff] at hucK
  obtain ⟨δ₀, hδ₀, hδK⟩ := hucK ε hε
  refine ⟨min δ₀ (min T₀ b), lt_min hδ₀ (lt_min hT₀ hb), fun p q hpq ↦ ?_⟩
  obtain ⟨r₁, hr₁, k₁, hEq₁⟩ := exists_mem_Icc_periodic hT₀ p.1
  obtain ⟨r₂, hr₂, k₂, hEq₂⟩ := exists_mem_Icc_periodic hb p.2
  let p' : ℝ × ℝ := (r₁, r₂)
  let q' : ℝ × ℝ := (q.1 - k₁ * T₀, q.2 - k₂ * b)
  have hp_eq : g p = g p' := by
    have : p = (r₁ + k₁ * T₀, r₂ + k₂ * b) := Prod.ext hEq₁ hEq₂
    rw [this, hper₁z k₁, hper₂z k₂]
  have hq_eq : g q = g q' := by
    have : q = (q'.1 + k₁ * T₀, q'.2 + k₂ * b) := Prod.ext (by simp [q']) (by simp [q'])
    rw [this, hper₁z k₁, hper₂z k₂]
  have hdist : dist p' q' = dist p q := by
    rw [Prod.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq]
    have h1 : p'.1 - q'.1 = p.1 - q.1 := by simp [p', q', hEq₁]; ring
    have h2 : p'.2 - q'.2 = p.2 - q.2 := by simp [p', q', hEq₂]; ring
    rw [h1, h2]
  have hp'K : p' ∈ K :=
    ⟨⟨by linarith [hr₁.1], by linarith [hr₁.2]⟩, ⟨by linarith [hr₂.1], by linarith [hr₂.2]⟩⟩
  have hq'K : q' ∈ K := by
    have hd1 : |p'.1 - q'.1| < T₀ := by
      calc |p'.1 - q'.1| = dist p'.1 q'.1 := (Real.dist_eq _ _).symm
        _ ≤ dist p' q' := le_max_left _ _
        _ = dist p q := hdist
        _ < min δ₀ (min T₀ b) := hpq
        _ ≤ T₀ := (min_le_right _ _).trans (min_le_left _ _)
    have hd2 : |p'.2 - q'.2| < b := by
      calc |p'.2 - q'.2| = dist p'.2 q'.2 := (Real.dist_eq _ _).symm
        _ ≤ dist p' q' := le_max_right _ _
        _ = dist p q := hdist
        _ < min δ₀ (min T₀ b) := hpq
        _ ≤ b := (min_le_right _ _).trans (min_le_right _ _)
    rw [abs_lt] at hd1 hd2
    exact ⟨⟨by linarith [hr₁.1, hd1.2], by linarith [hr₁.2, hd1.1]⟩,
      ⟨by linarith [hr₂.1, hd2.2], by linarith [hr₂.2, hd2.1]⟩⟩
  rw [hp_eq, hq_eq]
  exact hδK p' hp'K q' hq'K (by rw [hdist]; exact lt_of_lt_of_le hpq (min_le_left _ _))

namespace TorusC1

section Translations

variable {T₀ b : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Translation map on `TorusC1 T₀ b E` by `(Δt, Δx)`. -/
def translateFun (Δt Δx : ℝ) (u : TorusC1 T₀ b E) : TorusC1 T₀ b E where
  toFun p := u (p.1 + Δt, p.2 + Δx)
  contDiff := u.contDiff.comp ((contDiff_fst.add contDiff_const).prodMk
    (contDiff_snd.add contDiff_const))
  periodic_fst t x := by
    change u ((t + T₀) + Δt, x + Δx) = u (t + Δt, x + Δx)
    have h : (t + T₀) + Δt = (t + Δt) + T₀ := by ring
    rw [h, u.periodic_fst_apply]
  periodic_snd t x := by
    change u (t + Δt, (x + b) + Δx) = u (t + Δt, x + Δx)
    have h : (x + b) + Δx = (x + Δx) + b := by ring
    rw [h, u.periodic_snd_apply]

@[simp]
theorem translateFun_apply (Δt Δx : ℝ) (u : TorusC1 T₀ b E) (p : ℝ × ℝ) :
    translateFun Δt Δx u p = u (p.1 + Δt, p.2 + Δx) := rfl

section NormedTranslations

variable [Fact (0 < T₀)] [Fact (0 < b)]

/-- Translation by `(Δt, Δx)` defines a linear isometry equivalence on `TorusC1 T₀ b E`. -/
noncomputable def translateLIE (Δt Δx : ℝ) : TorusC1 T₀ b E ≃ₗᵢ[ℝ] TorusC1 T₀ b E where
  toFun := translateFun Δt Δx
  invFun := translateFun (-Δt) (-Δx)
  left_inv u := by ext ⟨t, x⟩; change u (t + -Δt + Δt, x + -Δx + Δx) = u (t, x); simp
  right_inv u := by ext ⟨t, x⟩; change u (t + Δt + -Δt, x + Δx + -Δx) = u (t, x); simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' u := by
    have hfd : ∀ p : ℝ × ℝ, fderiv ℝ (translateFun Δt Δx u : ℝ × ℝ → E) p =
        fderiv ℝ (u : ℝ × ℝ → E) (p + (Δt, Δx)) := fun p ↦
      fderiv_comp_add_right (𝕜 := ℝ) (f := (u : ℝ × ℝ → E)) (x := p) (Δt, Δx)
    have hc0 : (translateFun Δt Δx u).c0Norm = u.c0Norm := by
      refine le_antisymm ?_ ?_
      · rw [c0Norm_le_iff _ u.c0Norm_nonneg]
        intro p; exact u.norm_apply_le_c0Norm (p.1 + Δt, p.2 + Δx)
      · rw [c0Norm_le_iff _ (translateFun Δt Δx u).c0Norm_nonneg]
        intro ⟨t, x⟩
        simpa [translateFun_apply] using
          (translateFun Δt Δx u).norm_apply_le_c0Norm (t - Δt, x - Δx)
    have hc1 : (translateFun Δt Δx u).c1DerivNorm = u.c1DerivNorm := by
      refine le_antisymm ?_ ?_
      · rw [c1DerivNorm_le_iff _ u.c1DerivNorm_nonneg]
        intro p; rw [hfd p]; exact u.norm_fderiv_le_c1DerivNorm (p + (Δt, Δx))
      · rw [c1DerivNorm_le_iff _ (translateFun Δt Δx u).c1DerivNorm_nonneg]
        intro ⟨t, x⟩
        have hle := (translateFun Δt Δx u).norm_fderiv_le_c1DerivNorm (t - Δt, x - Δx)
        rw [hfd] at hle; simpa using hle
    change (translateFun Δt Δx u).c0Norm + (translateFun Δt Δx u).c1DerivNorm =
      u.c0Norm + u.c1DerivNorm
    rw [hc0, hc1]

@[simp]
theorem translateLIE_apply (Δt Δx : ℝ) (u : TorusC1 T₀ b E) (t x : ℝ) :
    translateLIE Δt Δx u (t, x) = u (t + Δt, x + Δx) := rfl

/-- Strong continuity of the shift orbit `s ↦ translateLIE s (c * s) u` in `TorusC1 T₀ b E`. -/
theorem continuous_translateLIE_orbit (c : ℝ) (u : TorusC1 T₀ b E) :
    Continuous (fun s : ℝ ↦ translateLIE s (c * s) u) := by
  have huc0 : UniformContinuous (u : ℝ × ℝ → E) :=
    uniformContinuous_of_biperiodic Fact.out Fact.out u.continuous u.periodic_fst u.periodic_snd
  have huc1 : UniformContinuous (fderiv ℝ (u : ℝ × ℝ → E)) :=
    uniformContinuous_of_biperiodic Fact.out Fact.out u.continuous_fderiv
      u.fderiv_periodic_fst u.fderiv_periodic_snd
  rw [Metric.continuous_iff]; intro s₀ ε hε
  rw [Metric.uniformContinuous_iff] at huc0 huc1
  obtain ⟨δ₀, hδ₀, h0⟩ := huc0 (ε / 4) (by linarith)
  obtain ⟨δ₁, hδ₁, h1⟩ := huc1 (ε / 4) (by linarith)
  let K : ℝ := max 1 |c|
  have hK : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨min δ₀ δ₁ / K, div_pos (lt_min hδ₀ hδ₁) hK, fun s hs ↦ ?_⟩
  rw [dist_eq_norm, norm_def]
  have hshift_dist : ∀ p : ℝ × ℝ,
      dist (p + (s, c * s)) (p + (s₀, c * s₀)) < min δ₀ δ₁ := fun ⟨t, x⟩ ↦ by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    have h1' : |(t + s) - (t + s₀)| = |s - s₀| := by ring_nf
    have h2' : |(x + c * s) - (x + c * s₀)| = |c| * |s - s₀| := by
      have : (x + c * s) - (x + c * s₀) = c * (s - s₀) := by ring
      rw [this, abs_mul]
    rw [Prod.fst_add, Prod.snd_add, Prod.fst_add, Prod.snd_add, h1', h2']
    have hs' : |s - s₀| < min δ₀ δ₁ / K := by simpa [Real.dist_eq] using hs
    have hlt1 : |s - s₀| < min δ₀ δ₁ := by
      have := (lt_div_iff₀ hK).mp hs'; have hK1 : 1 ≤ K := le_max_left _ _
      nlinarith [abs_nonneg (s - s₀)]
    have hlt2 : |c| * |s - s₀| < min δ₀ δ₁ := by
      have := (lt_div_iff₀ hK).mp hs'; have hKc : |c| ≤ K := le_max_right _ _
      nlinarith [abs_nonneg (s - s₀)]
    exact max_lt hlt1 hlt2
  have hc0 : (translateLIE s (c * s) u - translateLIE s₀ (c * s₀) u).c0Norm ≤ ε / 4 := by
    rw [c0Norm_le_iff _ (by linarith)]; intro p
    have hd := h0 (lt_of_lt_of_le (hshift_dist p) (min_le_left _ _))
    rw [dist_eq_norm] at hd
    exact le_of_lt hd
  have hc1 : (translateLIE s (c * s) u - translateLIE s₀ (c * s₀) u).c1DerivNorm ≤ ε / 4 := by
    rw [c1DerivNorm_le_iff _ (by linarith)]; intro p
    have hfd : fderiv ℝ ((translateLIE s (c * s) u - translateLIE s₀ (c * s₀) u :
          TorusC1 T₀ b E) : ℝ × ℝ → E) p =
        fderiv ℝ (u : ℝ × ℝ → E) (p + (s, c * s)) -
          fderiv ℝ (u : ℝ × ℝ → E) (p + (s₀, c * s₀)) := by
      change fderiv ℝ (fun q ↦ translateLIE s (c * s) u q - translateLIE s₀ (c * s₀) u q) p = _
      rw [fderiv_fun_sub ((translateLIE s (c * s) u).differentiable p)
          ((translateLIE s₀ (c * s₀) u).differentiable p)]
      congr 1
      · exact fderiv_comp_add_right (𝕜 := ℝ) (f := (u : ℝ × ℝ → E)) (x := p) (s, c * s)
      · exact fderiv_comp_add_right (𝕜 := ℝ) (f := (u : ℝ × ℝ → E)) (x := p) (s₀, c * s₀)
    rw [hfd]
    have hd := h1 (lt_of_lt_of_le (hshift_dist p) (min_le_right _ _))
    simpa [dist_eq_norm] using hd.le
  linarith

end NormedTranslations

end Translations

end TorusC1

/-- The space `C^1([0, b]/∼, E)` of `b`-periodic `C^1` functions `ℝ → E`. -/
structure CircleC1 (b : ℝ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  /-- The underlying `b`-periodic `C^1` function `ℝ → E`. -/
  toFun : ℝ → E
  /-- Continuous differentiability (`C^1`) on `ℝ`. -/
  contDiff : ContDiff ℝ 1 toFun
  /-- Periodicity of period `b`. -/
  periodic : ∀ ξ : ℝ, toFun (ξ + b) = toFun ξ

instance {b : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    FunLike (CircleC1 b E) ℝ E where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; cases h; rfl

namespace CircleC1

variable {b : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

@[ext] theorem ext {f g : CircleC1 b E} (h : ∀ ξ, f ξ = g ξ) : f = g :=
  DFunLike.ext f g h

@[simp] theorem coe_mk (f : ℝ → E) (hc hp) :
    ((⟨f, hc, hp⟩ : CircleC1 b E) : ℝ → E) = f := rfl

@[simp] theorem periodic_apply (f : CircleC1 b E) (ξ : ℝ) : f (ξ + b) = f ξ :=
  f.periodic ξ

/-- Every `f : CircleC1 b E` is continuous. -/
theorem continuous (f : CircleC1 b E) : Continuous f := f.contDiff.continuous

/-- Every `f : CircleC1 b E` is differentiable over `ℝ`. -/
theorem differentiable (f : CircleC1 b E) : Differentiable ℝ (f : ℝ → E) :=
  f.contDiff.differentiable one_ne_zero

/-- The derivative of `f : CircleC1 b E` is continuous. -/
theorem continuous_deriv (f : CircleC1 b E) : Continuous (deriv (f : ℝ → E)) :=
  f.contDiff.continuous_deriv le_rfl

/-- The derivative of `f : CircleC1 b E` is `b`-periodic. -/
theorem deriv_periodic (f : CircleC1 b E) (ξ : ℝ) :
    deriv (f : ℝ → E) (ξ + b) = deriv (f : ℝ → E) ξ := by
  have heq : (fun s : ℝ ↦ f (s + b)) = f := funext f.periodic
  have h := deriv_comp_add_const (f : ℝ → E) b ξ
  rw [heq] at h
  exact h.symm

instance : Zero (CircleC1 b E) where
  zero := ⟨fun _ ↦ 0, contDiff_const, fun _ ↦ rfl⟩

instance : Add (CircleC1 b E) where
  add f g := ⟨fun ξ ↦ f ξ + g ξ, f.contDiff.add g.contDiff, fun ξ ↦ by simp⟩

instance : Neg (CircleC1 b E) where
  neg f := ⟨fun ξ ↦ -f ξ, f.contDiff.neg, fun ξ ↦ by simp⟩

instance : Sub (CircleC1 b E) where
  sub f g := ⟨fun ξ ↦ f ξ - g ξ, f.contDiff.sub g.contDiff, fun ξ ↦ by simp⟩

instance : SMul ℕ (CircleC1 b E) where
  smul n f :=
    { toFun := fun ξ ↦ n • f ξ
      contDiff := by
        have hfun : (fun ξ ↦ n • f ξ) = fun ξ ↦ (n : ℝ) • f ξ :=
          funext fun ξ ↦ (Nat.cast_smul_eq_nsmul ℝ n (f ξ)).symm
        rw [hfun]; exact contDiff_const.smul f.contDiff
      periodic := fun ξ ↦ by simp }

instance : SMul ℤ (CircleC1 b E) where
  smul z f :=
    { toFun := fun ξ ↦ z • f ξ
      contDiff := by
        have hfun : (fun ξ ↦ z • f ξ) = fun ξ ↦ (z : ℝ) • f ξ :=
          funext fun ξ ↦ (Int.cast_smul_eq_zsmul ℝ z (f ξ)).symm
        rw [hfun]; exact contDiff_const.smul f.contDiff
      periodic := fun ξ ↦ by simp }

instance : SMul ℝ (CircleC1 b E) where
  smul a f := ⟨fun ξ ↦ a • f ξ, contDiff_const.smul f.contDiff, fun ξ ↦ by simp⟩

@[simp] theorem zero_apply (ξ : ℝ) : ((0 : CircleC1 b E) : ℝ → E) ξ = 0 := rfl
@[simp] theorem add_apply (f g : CircleC1 b E) (ξ : ℝ) : (f + g) ξ = f ξ + g ξ := rfl
@[simp] theorem neg_apply (f : CircleC1 b E) (ξ : ℝ) : (-f) ξ = -f ξ := rfl
@[simp] theorem sub_apply (f g : CircleC1 b E) (ξ : ℝ) : (f - g) ξ = f ξ - g ξ := rfl
@[simp] theorem smul_apply (a : ℝ) (f : CircleC1 b E) (ξ : ℝ) : (a • f) ξ = a • f ξ := rfl

instance : AddCommGroup (CircleC1 b E) :=
  DFunLike.coe_injective.addCommGroup (⇑·) rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance : Module ℝ (CircleC1 b E) :=
  DFunLike.coe_injective.module ℝ
    { toFun := (⇑·), map_zero' := rfl, map_add' := fun _ _ ↦ rfl } (fun _ _ ↦ rfl)

end CircleC1

end Papers.arxiv_2308_05082
