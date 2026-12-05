/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lionel Tondji, Ion Necoara, Dirk A. Lorenz,
   "Acceleration and restart for the randomized Bregman-Kaczmarz method", arXiv:2310.17338,
   https://arxiv.org/abs/2310.17338, DOI: https://doi.org/10.1016/j.laa.2024.07.009. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.CoordinateDescent.BlockDecomp
public import PaperLib.Optimization.FirstOrder.BregmanIteration
public import PaperLib.Optimization.FirstOrder.GroupSparse
public import PaperLib.Optimization.VariationalAnalysis.StrongConvexityDuality

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Convex.SubgradientImage

/-!
# Bregman Distances, Fenchel Conjugates, and Sparse Objective Properties

Section 2 (first half) of Tondji, Necoara, and Lorenz, *Acceleration and restart for the randomized
Bregman-Kaczmarz method* (`arXiv:2310.17338`):

- Soft-shrinkage formula (`Real.softThreshold`, `EuclideanSpace.softThreshold`), Bregman distance
  `Optimization.subgradBregmanDiv`, Fenchel-conjugate rewriting, coercivity, and strong-convexity
  quadratic lower bound `D_f^{x*}(x, y) ≥ (σ / 2) ‖x - y‖^2`.
- Sparse $\ell_1 + \frac{1}{2}\|\cdot\|_2^2$ objective `sparseBregmanObj`, exact Fenchel
  conjugate, soft-thresholding gradient, componentwise $1$-smoothness, and Bregman formula.

## Main declarations

- `Papers.arxiv_2310_17338.softThreshold_eq_max_abs_sub_mul_sign`
- `Papers.arxiv_2310_17338.subgradBregmanDiv_eq_fenchelConjugate`,
  `Papers.arxiv_2310_17338.strongConvexOn_subgradBregmanDiv_ge`
- `Papers.arxiv_2310_17338.strongConvexOn_fenchelConjugate_spec`,
  `Papers.arxiv_2310_17338.tendsto_sub_inner_fenchelConjugate_atTop`
- `Papers.arxiv_2310_17338.sparseBregmanObj`,
  `Papers.arxiv_2310_17338.strongConvexOn_sparseBregmanObj`,
  `Papers.arxiv_2310_17338.fenchelConjugate_sparseBregmanObj`,
  `Papers.arxiv_2310_17338.gradient_fenchelConjugate_sparseBregmanObj`,
  `Papers.arxiv_2310_17338.hasBlockLipschitzGrad_fenchelConjugate_sparseBregmanObj`,
  `Papers.arxiv_2310_17338.subgradBregmanDiv_sparseBregmanObj`

## Source correspondence

Corresponds to `arbk_new.tex` (Section 2, lines 225–285):
- Eq. (2.1), Definition 1, Example 1, Eq. (2.4), Eq. (2.5), Eq. (2.2)
-/

@[expose] public section

open Filter MeasureTheory Metric Set Topology
open scoped InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2310_17338

section SoftShrinkageAndBregman

/-- For `0 ≤ lam`, `Real.softThreshold lam t` coincides with the sign-product formula
`max (|t| - lam) 0 * (SignType.sign t : ℝ)`. -/
theorem softThreshold_eq_max_abs_sub_mul_sign {lam : ℝ} (hlam : 0 ≤ lam) (t : ℝ) :
    Real.softThreshold lam t = max (|t| - lam) 0 * ((SignType.sign t : SignType) : ℝ) := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · rw [sign_neg ht, SignType.coe_neg_one, mul_neg_one, abs_of_neg ht]
    rcases le_or_gt t (-lam) with hle | hlt
    · rw [Real.softThreshold_of_le_neg hlam hle, max_eq_left (by linarith)]
      ring
    · rw [Real.softThreshold_of_abs_le (abs_le.mpr ⟨hlt.le, by linarith⟩),
        max_eq_right (by linarith), neg_zero]
  · simp [Real.softThreshold_zero_right_of_nonneg hlam]
  · rw [sign_pos ht, SignType.coe_one, mul_one, abs_of_pos ht]
    rcases le_or_gt lam t with hle | hlt
    · rw [Real.softThreshold_of_ge hlam hle, max_eq_left (by linarith)]
    · rw [Real.softThreshold_of_abs_le (abs_le.mpr ⟨by linarith, hlt.le⟩),
        max_eq_right (by linarith)]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Fenchel-equality rewriting of the subgradient Bregman distance: if
`xStar ∈ Optimization.hilbertSubdiff f x`, then
`D_f^{x*}(x, y) = (f*(x*)).toReal - ⟪xStar, y⟫_ℝ + f y`. -/
theorem subgradBregmanDiv_eq_fenchelConjugate {f : E → ℝ} {x y xStar : E}
    (hx : xStar ∈ Optimization.hilbertSubdiff f x) :
    Optimization.subgradBregmanDiv f xStar y x =
      (TauCeti.fenchelConjugate (innerₗ E) (fun z ↦ (f z : EReal)) xStar).toReal -
        ⟪xStar, y⟫_ℝ + f y := by
  rw [Optimization.hilbertSubdiff_def] at hx
  have hfy := TauCeti.toReal_add_toReal_fenchelConjugate_eq_of_mem_subdifferential (innerₗ E) hx
  simp only [EReal.toReal_coe, innerₗ_apply_apply] at hfy
  rw [Optimization.subgradBregmanDiv_def, inner_sub_right]
  linarith [real_inner_comm xStar x, real_inner_comm xStar y]

/-- Strong convexity lower bound for the Bregman distance: if `StrongConvexOn Set.univ σ f`
and `xStar ∈ Optimization.hilbertSubdiff f x`, then
`(σ / 2) * ‖x - y‖ ^ 2 ≤ D_f^{x*}(x, y)`. -/
theorem strongConvexOn_subgradBregmanDiv_ge {σ : ℝ} {f : E → ℝ}
    (hf : StrongConvexOn Set.univ σ f) {x y xStar : E}
    (hx : xStar ∈ Optimization.hilbertSubdiff f x) :
    (σ / 2) * ‖x - y‖ ^ 2 ≤ Optimization.subgradBregmanDiv f xStar y x := by
  have hsc : VariationalAnalysis.IsStronglyConvexWith σ (fun z ↦ (f z : EReal)) :=
    VariationalAnalysis.isStronglyConvexWith_coe_iff.mpr hf
  rw [Optimization.hilbertSubdiff_def] at hx
  have hpar := hsc.toReal_add_inner_add_sq_le hx (EReal.coe_ne_top (f y))
  simp only [EReal.toReal_coe] at hpar
  rw [Optimization.subgradBregmanDiv_def, norm_sub_rev x y]
  have hcomm := real_inner_comm (y - x) xStar
  linarith

end SoftShrinkageAndBregman

section StrongConvexConjugate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- On a finite-dimensional real inner product space, every global `σ`-strongly convex real
function `f : E → ℝ` (`σ > 0`) is continuous, has nonempty subdifferential everywhere, grows
coercively (`‖x‖ → ∞ ⟹ f x → ∞`), and admits an everywhere-finite differentiable Fenchel
conjugate `f*` with `σ⁻¹`-Lipschitz gradient `∇ f*` satisfying the subgradient inversion equivalence
`x ∈ ∂f(y) ↔ ∇ f*(x) = y`. -/
theorem strongConvexOn_fenchelConjugate_spec {σ : ℝ} (hσ : 0 < σ) {f : E → ℝ}
    (hf : StrongConvexOn Set.univ σ f) :
    let fExt : E → EReal := fun z ↦ (f z : EReal)
    let fStar : E → ℝ := fun w ↦ (TauCeti.fenchelConjugate (innerₗ E) fExt w).toReal
    Continuous f ∧
      (∀ w : E, TauCeti.fenchelConjugate (innerₗ E) fExt w ≠ ⊤) ∧
      (∀ w : E, HasGradientAt fStar (gradient fStar w) w) ∧
      TauCeti.HasLipschitzGrad σ⁻¹ fStar (gradient fStar) ∧
      ConvexOn ℝ Set.univ fStar ∧
      (∀ w y : E, w ∈ Optimization.hilbertSubdiff f y ↔ gradient fStar w = y) ∧
      (∀ R : ℝ, ∃ B : ℝ, ∀ x : E, B ≤ ‖x‖ → R ≤ f x) := by
  intro fExt fStar
  have hconv : ConvexOn ℝ Set.univ f :=
    hf.convexOn (fun r ↦ mul_nonneg (half_pos hσ).le (sq_nonneg r))
  have hcont : Continuous f := continuousOn_univ.mp (hconv.continuousOn isOpen_univ)
  have hprop : VariationalAnalysis.IsProperPotential fExt :=
    ⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩
  have hepi : Convex ℝ {p : E × ℝ | fExt p.1 ≤ p.2} := by
    have h := (TauCeti.convexOn_iff_convex_epigraph_ite (Ω := (Set.univ : Set E)) (u := f)).mp
      hconv
    simpa only [Set.mem_univ, ↓reduceIte] using h
  have hlsc : LowerSemicontinuous fExt :=
    (continuous_coe_real_ereal.comp hcont).lowerSemicontinuous
  have hstr : VariationalAnalysis.IsStronglyConvexWith σ fExt :=
    VariationalAnalysis.isStronglyConvexWith_coe_iff.mpr hf
  obtain ⟨htop, hgrad, hLip, hsing, -, -⟩ :=
    VariationalAnalysis.isStronglyConvexWith_fenchelConjugate_gradient_spec
      hprop hepi hlsc hσ hstr
  have hfStar_conv : ConvexOn ℝ Set.univ fStar := by
    have hbot := TauCeti.fenchelConjugate_ne_bot (innerₗ E) (f := fExt) (x := 0)
      (EReal.coe_ne_top _)
    have hce := TauCeti.convex_epigraph_fenchelConjugate (innerₗ E) fExt
    simpa [fStar, htop] using (TauCeti.convexOn_toReal hce hbot)
  have hinv_iff : ∀ w y : E, w ∈ Optimization.hilbertSubdiff f y ↔ gradient fStar w = y := by
    intro w y
    rw [Optimization.hilbertSubdiff_def]
    have hopInv := VariationalAnalysis.opInv_subdifferential_fenchelConjugate hprop hepi hlsc
    have hrec : w ∈ TauCeti.subdifferential (innerₗ E) fExt y ↔
        y ∈ TauCeti.subdifferential (innerₗ E) (TauCeti.fenchelConjugate (innerₗ E) fExt) w := by
      rw [← hopInv]; rfl
    rw [hrec, hsing w, Set.mem_singleton_iff, eq_comm]
  have hcoerc : ∀ R : ℝ, ∃ B : ℝ, ∀ x : E, B ≤ ‖x‖ → R ≤ f x := by
    obtain ⟨s₀, hs₀⟩ := hconv.exists_forall_add_inner_le isOpen_univ (Set.mem_univ (0 : E))
    have hs₀_sub : s₀ ∈ Optimization.hilbertSubdiff f 0 := by
      rw [Optimization.mem_hilbertSubdiff_iff]
      intro y
      simpa only [sub_zero, real_inner_comm] using hs₀ y (Set.mem_univ y)
    intro R
    let c : ℝ := (2 / σ) * (‖s₀‖ + |R - f 0| + 1)
    refine ⟨max 1 c, fun x hx ↦ ?_⟩
    have hpar := strongConvexOn_subgradBregmanDiv_ge hf hs₀_sub (y := x)
    rw [Optimization.subgradBregmanDiv_def, zero_sub, norm_neg, sub_zero] at hpar
    have hcs : -⟪s₀, x⟫_ℝ ≤ ‖s₀‖ * ‖x‖ := by
      rw [← inner_neg_left]
      exact (real_inner_le_norm (-s₀) x).trans_eq (by rw [norm_neg])
    have hx1 : (1 : ℝ) ≤ ‖x‖ := (le_max_left 1 c).trans hx
    have hxc : c ≤ ‖x‖ := (le_max_right 1 c).trans hx
    have hquad : (σ / 2) * ‖x‖ ^ 2 - ‖s₀‖ * ‖x‖ ≤ f x - f 0 := by linarith
    have hfac : ‖s₀‖ + |R - f 0| + 1 ≤ (σ / 2) * ‖x‖ := by
      have hm := mul_le_mul_of_nonneg_left hxc (by positivity : 0 ≤ σ / 2)
      have hcalc : (σ / 2) * c = ‖s₀‖ + |R - f 0| + 1 := by
        dsimp only [c]; field_simp [hσ.ne']
      linarith
    have hlin : |R - f 0| + 1 ≤ ‖x‖ * ((σ / 2) * ‖x‖ - ‖s₀‖) := by
      have hsub : |R - f 0| + 1 ≤ (σ / 2) * ‖x‖ - ‖s₀‖ := by linarith
      calc |R - f 0| + 1
          ≤ 1 * ((σ / 2) * ‖x‖ - ‖s₀‖) := by linarith
        _ ≤ ‖x‖ * ((σ / 2) * ‖x‖ - ‖s₀‖) :=
            mul_le_mul_of_nonneg_right hx1 (by linarith [abs_nonneg (R - f 0)])
    have hmul_eq : ‖x‖ * ((σ / 2) * ‖x‖ - ‖s₀‖) = (σ / 2) * ‖x‖ ^ 2 - ‖s₀‖ * ‖x‖ := by ring
    linarith [le_abs_self (R - f 0)]
  exact ⟨hcont, htop, hgrad, hLip, hfStar_conv, hinv_iff, hcoerc⟩

/-- Wait-free coercivity helper: if `f : E → ℝ` is `σ`-strongly convex (`σ > 0`) and
`xHat : E` is fixed, then `d ↦ (f*(d)).toReal - ⟪xHat, d⟫_ℝ` is coercive in `d`. -/
theorem tendsto_sub_inner_fenchelConjugate_atTop {σ : ℝ} (hσ : 0 < σ) {f : E → ℝ}
    (hf : StrongConvexOn Set.univ σ f) (xHat : E) (R : ℝ) :
    ∃ B : ℝ, ∀ d : E, B ≤ ‖d‖ →
      R ≤ (TauCeti.fenchelConjugate (innerₗ E) (fun z ↦ (f z : EReal)) d).toReal -
        ⟪xHat, d⟫_ℝ := by
  obtain ⟨hcont, htop, -, -, -, -, -⟩ := strongConvexOn_fenchelConjugate_spec hσ hf
  obtain ⟨M, hM⟩ := (isCompact_closedBall xHat 1).exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨max 1 (R + M), fun d hd ↦ ?_⟩
  have hd_pos : 0 < ‖d‖ := lt_of_lt_of_le zero_lt_one ((le_max_left 1 (R + M)).trans hd)
  let z : E := xHat + (‖d‖⁻¹ : ℝ) • d
  have hz_ball : z ∈ closedBall xHat 1 := by
    simp [z, dist_eq_norm, norm_smul, hd_pos.ne']
  have hfz : f z ≤ M := (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hM z hz_ball)
  have hfy := TauCeti.le_toReal_add_toReal_fenchelConjugate (innerₗ E)
    (EReal.coe_ne_top (f z)) (htop d)
  simp only [EReal.toReal_coe, innerₗ_apply_apply] at hfy
  have hin : ⟪z, d⟫_ℝ = ⟪xHat, d⟫_ℝ + ‖d‖ := by
    simp only [z, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    rw [show ‖d‖⁻¹ * ‖d‖ ^ 2 = ‖d‖ by field_simp [hd_pos.ne']]
  rw [hin] at hfy
  have hd_ge : R + M ≤ ‖d‖ := (le_max_right 1 (R + M)).trans hd
  linarith

end StrongConvexConjugate

section SparseExample

variable {n : ℕ}

/-- Sparse Bregman objective `f(x) = λ ‖x‖₁ + (1 / 2) ‖x‖₂²` on `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def sparseBregmanObj (lam : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Optimization.weightedL1 lam x + (1 / 2 : ℝ) * ‖x‖ ^ 2

/-- Definitional formula for `Papers.arxiv_2310_17338.sparseBregmanObj`. -/
theorem sparseBregmanObj_def (lam : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    sparseBregmanObj lam x = Optimization.weightedL1 lam x + (1 / 2 : ℝ) * ‖x‖ ^ 2 :=
  rfl

/-- Evaluation formula for `Papers.arxiv_2310_17338.sparseBregmanObj`. -/
@[simp, grind =]
theorem sparseBregmanObj_apply (lam : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    sparseBregmanObj lam x = Optimization.weightedL1 lam x + (1 / 2 : ℝ) * ‖x‖ ^ 2 :=
  rfl

/-- `sparseBregmanObj lam` is `1`-strongly convex on `Set.univ` for every `0 ≤ lam`. -/
theorem strongConvexOn_sparseBregmanObj {lam : ℝ} (hlam : 0 ≤ lam) :
    StrongConvexOn Set.univ (1 : ℝ) (sparseBregmanObj lam : EuclideanSpace ℝ (Fin n) → ℝ) := by
  rw [strongConvexOn_iff_convex]
  have hfun : (fun x : EuclideanSpace ℝ (Fin n) ↦ sparseBregmanObj lam x - (1 / 2 : ℝ) * ‖x‖ ^ 2) =
      Optimization.weightedL1 lam := by
    ext x; simp
  rw [hfun]
  exact Optimization.convexOn_weightedL1 hlam

/-- Exact Fenchel conjugate of `sparseBregmanObj lam` for `0 ≤ lam`:
`f*(x*) = (1 / 2) * ‖EuclideanSpace.softThreshold lam x*‖ ^ 2`. -/
theorem fenchelConjugate_sparseBregmanObj {lam : ℝ} (hlam : 0 ≤ lam)
    (xStar : EuclideanSpace ℝ (Fin n)) :
    TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n)))
        (fun z ↦ (sparseBregmanObj lam z : EReal)) xStar =
      (((1 / 2 : ℝ) * ‖EuclideanSpace.softThreshold lam xStar‖ ^ 2 : ℝ) : EReal) := by
  let p : EuclideanSpace ℝ (Fin n) := EuclideanSpace.softThreshold lam xStar
  have hid (z : EuclideanSpace ℝ (Fin n)) :
      ⟪z, xStar⟫_ℝ - sparseBregmanObj lam z =
        (1 / 2 : ℝ) * ‖xStar‖ ^ 2 -
          ((1 / 2 : ℝ) * ‖xStar - z‖ ^ 2 + lam * ∑ j : Fin n, |z j|) := by
    rw [sparseBregmanObj_def, Optimization.weightedL1_def, norm_sub_sq_real]
    rw [real_inner_comm xStar z]
    ring
  have hp_id :
      ⟪p, xStar⟫_ℝ - sparseBregmanObj lam p = (1 / 2 : ℝ) * ‖p‖ ^ 2 := by
    have hmem : (xStar - p) ∈ Optimization.hilbertSubdiff (Optimization.weightedL1 lam) p := by
      rw [Optimization.hilbertSubdiff_def, Optimization.mem_subdifferential_weightedL1_iff hlam]
      refine ⟨fun k ↦ ?_, fun k hk ↦ ?_, fun k hk ↦ ?_⟩
      · simpa only [p, WithLp.ofLp_sub, Pi.sub_apply, EuclideanSpace.softThreshold_apply,
          abs_sub_comm] using Real.abs_softThreshold_sub_self_le hlam (xStar k)
      · have hgt : lam < xStar k := (Real.softThreshold_pos_iff hlam).mp hk
        simp [p, EuclideanSpace.softThreshold_apply, Real.softThreshold_of_ge hlam hgt.le]
      · have hlt : xStar k < -lam := (Real.softThreshold_neg_iff hlam).mp hk
        simp [p, EuclideanSpace.softThreshold_apply, Real.softThreshold_of_le_neg hlam hlt.le]
    have hwl : Optimization.weightedL1 lam ((2 : ℝ) • p) = 2 * Optimization.weightedL1 lam p := by
      simp only [Optimization.weightedL1_def, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
        abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), ← Finset.mul_sum]
      ring
    have heq0 := ((Optimization.mem_hilbertSubdiff_iff).mp hmem) 0
    have heq2 := ((Optimization.mem_hilbertSubdiff_iff).mp hmem) ((2 : ℝ) • p)
    simp only [Optimization.weightedL1_zero, zero_sub, inner_neg_right,
      show (2 : ℝ) • p - p = p by module, hwl] at heq0 heq2
    have hinner_eq : ⟪xStar - p, p⟫_ℝ = Optimization.weightedL1 lam p := by linarith
    have hpc := real_inner_comm p xStar
    rw [inner_sub_left, real_inner_self_eq_norm_sq] at hinner_eq
    rw [sparseBregmanObj_def]
    linarith
  refine le_antisymm (TauCeti.fenchelConjugate_le _ fun z ↦ ?_) ?_
  · rw [← EReal.coe_sub, EReal.coe_le_coe_iff, innerₗ_apply_apply, hid z]
    have hopt := EuclideanSpace.isMinOn_proximal_softThreshold hlam xStar (Set.mem_univ z)
    dsimp only [Set.mem_ofPred_eq] at hopt
    change (1 / 2 : ℝ) * ‖xStar - p‖ ^ 2 + lam * ∑ j : Fin n, |p j| ≤
      (1 / 2 : ℝ) * ‖xStar - z‖ ^ 2 + lam * ∑ j : Fin n, |z j| at hopt
    have hp_val := hid p
    rw [hp_id] at hp_val
    change (1 / 2 : ℝ) * ‖xStar‖ ^ 2 -
        ((1 / 2 : ℝ) * ‖xStar - z‖ ^ 2 + lam * ∑ j : Fin n, |z j|) ≤ (1 / 2 : ℝ) * ‖p‖ ^ 2
    linarith
  · have hsub := TauCeti.sub_le_fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n)))
      (fun z ↦ (sparseBregmanObj lam z : EReal)) p xStar
    rw [innerₗ_apply_apply, ← EReal.coe_sub, hp_id] at hsub
    exact hsub

private lemma sparseBregmanObj_coord_subdiff_ineq {n : ℕ} {lam : ℝ}
    {x xStar : EuclideanSpace ℝ (Fin n)}
    (hxStar : xStar ∈ Optimization.hilbertSubdiff (sparseBregmanObj lam) x)
    (k : Fin n) (t : ℝ) :
    lam * |x k| + (1 / 2 : ℝ) * (x k) ^ 2 + (xStar k) * (t - x k) ≤
      lam * |t| + (1 / 2 : ℝ) * t ^ 2 := by
  let z : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (Function.update (fun j ↦ x j) k t)
  have hz := (Optimization.mem_hilbertSubdiff_iff).mp hxStar z
  simp only [sparseBregmanObj_def, Optimization.weightedL1_def,
    EuclideanSpace.real_norm_sq_eq, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    WithLp.ofLp_sub, Pi.sub_apply] at hz
  have hsum1 : ∑ j : Fin n, |z j| - ∑ j : Fin n, |x j| = |t| - |x k| := by
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single k]
    · simp [z]
    · intro j _ hjk; simp [z, Function.update_of_ne hjk]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  have hsum2 : ∑ j : Fin n, (z j) ^ 2 - ∑ j : Fin n, (x j) ^ 2 = t ^ 2 - (x k) ^ 2 := by
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single k]
    · simp [z]
    · intro j _ hjk; simp [z, Function.update_of_ne hjk]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  have hsum3 : ∑ j : Fin n, (z j - x j) * xStar j = (t - x k) * xStar k := by
    rw [Finset.sum_eq_single k]
    · simp [z]
    · intro j _ hjk; simp [z, Function.update_of_ne hjk]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  have hm1 : lam * ∑ j : Fin n, |z j| - lam * ∑ j : Fin n, |x j| =
      lam * |t| - lam * |x k| := by
    rw [← mul_sub, hsum1, mul_sub]
  linarith

private lemma quad_step_le_nonpos {d u : ℝ} (hu : 0 < u)
    (hbd : ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → ε * u * d ≤ (1 / 2 : ℝ) * ε ^ 2 * u ^ 2) :
    d ≤ 0 := by
  by_contra hlt
  push Not at hlt
  let ε : ℝ := min (1 / 2) (d / (u + 1))
  have hε : 0 < ε := lt_min (by norm_num) (div_pos hlt (by linarith))
  have hsq := hbd ε hε (min_le_left _ _)
  have hεd : ε * u ≤ d := by
    have hle : ε ≤ d / (u + 1) := min_le_right _ _
    calc ε * u
        ≤ (d / (u + 1)) * u := mul_le_mul_of_nonneg_right hle hu.le
      _ = d * (u / (u + 1)) := by ring
      _ ≤ d * 1 := mul_le_mul_of_nonneg_left
          ((div_le_one (by linarith : 0 < u + 1)).mpr (by linarith)) hlt.le
      _ = d := mul_one d
  have h1 : d ≤ (1 / 2 : ℝ) * (ε * u) := by
    have hmul : (ε * u) * d ≤ (ε * u) * ((1 / 2 : ℝ) * (ε * u)) := by nlinarith
    exact le_of_mul_le_mul_left hmul (mul_pos hε hu)
  linarith

/-- Subgradient characterization for `sparseBregmanObj lam`:
`xStar ∈ ∂(sparseBregmanObj lam)(x)` if and only if there exists
`s ∈ ∂(weightedL1 1)(x)` with `xStar = x + lam • s`. -/
theorem mem_hilbertSubdiff_sparseBregmanObj_iff {lam : ℝ} (hlam : 0 ≤ lam)
    (x xStar : EuclideanSpace ℝ (Fin n)) :
    xStar ∈ Optimization.hilbertSubdiff (sparseBregmanObj lam) x ↔
      ∃ s ∈ Optimization.hilbertSubdiff (Optimization.weightedL1 1) x, xStar = x + lam • s := by
  constructor
  · intro hxStar
    have hmem : ∀ z : EuclideanSpace ℝ (Fin n),
        sparseBregmanObj lam x + ⟪xStar, z - x⟫_ℝ ≤ sparseBregmanObj lam z :=
      (Optimization.mem_hilbertSubdiff_iff).mp hxStar
    rcases hlam.eq_or_lt with rfl | hlam_pos
    · obtain ⟨s, hs⟩ := Optimization.exists_mem_subdifferential_weightedL1 zero_le_one x
      refine ⟨s, by rwa [Optimization.hilbertSubdiff_def], ?_⟩
      rw [zero_smul, add_zero]
      have hgrad : HasFDerivAt (sparseBregmanObj 0 : EuclideanSpace ℝ (Fin n) → ℝ)
          (innerSL ℝ x) x := by
        have hsq : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2)
            (innerSL ℝ x) x := by
          have h := ((hasStrictFDerivAt_norm_sq x).hasFDerivAt).const_mul (1 / 2 : ℝ)
          refine h.congr_fderiv ?_
          ext v; simp [innerSL_apply_apply]
        convert hsq using 1
        ext z; simp
      have hd : HasFDerivAt (fun z ↦ sparseBregmanObj 0 z - ⟪xStar, z⟫_ℝ)
          (innerSL ℝ (x - xStar)) x := by
        have h2 := (innerSL ℝ xStar).hasFDerivAt (x := x)
        have hsq := hgrad.sub h2
        refine hsq.congr_fderiv ?_
        ext v; simp [innerSL_apply_apply]
      have hmin : IsLocalMin (fun z ↦ sparseBregmanObj 0 z - ⟪xStar, z⟫_ℝ) x :=
        Eventually.of_forall fun z ↦ by
          have := hmem z
          rw [inner_sub_right] at this
          linarith
      have h0 := hmin.hasFDerivAt_eq_zero hd
      have hnorm : ‖x - xStar‖ ^ 2 = 0 := by
        rw [← real_inner_self_eq_norm_sq, inner_sub_left]
        simpa [innerSL_apply_apply] using DFunLike.congr_fun h0 (x - xStar)
      exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm))).symm
    · let s : EuclideanSpace ℝ (Fin n) := lam⁻¹ • (xStar - x)
      refine ⟨s, ?_, by simp [s, smul_inv_smul₀ hlam_pos.ne']⟩
      rw [Optimization.hilbertSubdiff_def,
        Optimization.mem_subdifferential_weightedL1_iff zero_le_one]
      have hs_eq : ∀ k : Fin n, lam * s k = xStar k - x k := fun k ↦ by
        simp [s, mul_inv_cancel_left₀ hlam_pos.ne']
      have htest := sparseBregmanObj_coord_subdiff_ineq hxStar
      have hquad_nonpos : ∀ d u : ℝ, 0 < u →
          (∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → ε * u * d ≤ (1 / 2 : ℝ) * ε ^ 2 * u ^ 2) →
          d ≤ 0 := fun _ _ hu hbd ↦ quad_step_le_nonpos hu hbd
      refine ⟨fun k ↦ ?_, fun k hk ↦ ?_, fun k hk ↦ ?_⟩
      · rw [abs_le]
        have hsub1 : ∀ ε : ℝ, 0 < ε → xStar k - x k ≤ lam + (1 / 2 : ℝ) * ε := fun ε hε ↦ by
          have hh := htest k (x k + ε)
          have hab : |x k + ε| ≤ |x k| + ε := (abs_add_le _ _).trans_eq (by rw [abs_of_pos hε])
          nlinarith
        have hsub2 : ∀ ε : ℝ, 0 < ε → -(lam + (1 / 2 : ℝ) * ε) ≤ xStar k - x k := fun ε hε ↦ by
          have hh := htest k (x k - ε)
          have hab : |x k - ε| ≤ |x k| + ε :=
            (abs_sub_le (x k) 0 ε).trans_eq (by rw [sub_zero, zero_sub, abs_neg, abs_of_pos hε])
          nlinarith
        have hle1 : lam * s k ≤ lam := by
          rw [hs_eq]
          by_contra hgt
          have hε : 0 < xStar k - x k - lam := by linarith
          linarith [hsub1 (xStar k - x k - lam) hε]
        have hle2 : -lam ≤ lam * s k := by
          rw [hs_eq]
          by_contra hlt
          have hε : 0 < -lam - (xStar k - x k) := by linarith
          linarith [hsub2 (-lam - (xStar k - x k)) hε]
        exact ⟨by nlinarith, by nlinarith⟩
      · have hle1 : lam - (xStar k - x k) ≤ 0 := hquad_nonpos _ (x k) hk fun ε hε hε2 ↦ by
          have ht := htest k ((1 - ε) * x k)
          rw [abs_of_pos hk, abs_of_pos (mul_pos (by linarith) hk)] at ht
          nlinarith
        have hle2 : (xStar k - x k) - lam ≤ 0 := hquad_nonpos _ (x k) hk fun ε hε hε2 ↦ by
          have ht := htest k ((1 + ε) * x k)
          rw [abs_of_pos hk, abs_of_pos (mul_pos (by linarith) hk)] at ht
          nlinarith
        have : lam * s k = lam := by linarith [hs_eq k]
        exact mul_left_cancel₀ hlam_pos.ne' (by linarith)
      · have hle1 : -lam - (xStar k - x k) ≤ 0 := hquad_nonpos _ (-x k) (neg_pos.mpr hk)
            fun ε hε hε2 ↦ by
          have ht := htest k ((1 + ε) * x k)
          rw [abs_of_neg hk, abs_of_neg (mul_neg_of_pos_of_neg (by linarith) hk)] at ht
          nlinarith
        have hle2 : (xStar k - x k) + lam ≤ 0 := hquad_nonpos _ (-x k) (neg_pos.mpr hk)
            fun ε hε hε2 ↦ by
          have ht := htest k ((1 - ε) * x k)
          rw [abs_of_neg hk, abs_of_neg (mul_neg_of_pos_of_neg (by linarith) hk)] at ht
          nlinarith
        have : lam * s k = -lam := by linarith [hs_eq k]
        exact mul_left_cancel₀ hlam_pos.ne' (by linarith)
  · rintro ⟨s, hs, rfl⟩
    rw [Optimization.mem_hilbertSubdiff_iff]
    intro z
    have hs1 := (Optimization.mem_hilbertSubdiff_iff).mp hs z
    have hs_smul : Optimization.weightedL1 lam x + ⟪lam • s, z - x⟫_ℝ ≤
        Optimization.weightedL1 lam z := by
      have hmul := mul_le_mul_of_nonneg_left hs1 hlam
      simp only [Optimization.weightedL1_def, one_mul, real_inner_smul_left] at hmul ⊢
      linarith
    have hsq : (1 / 2 : ℝ) * ‖x‖ ^ 2 + ⟪x, z - x⟫_ℝ ≤ (1 / 2 : ℝ) * ‖z‖ ^ 2 := by
      have h := norm_add_sq_real x (z - x)
      rw [add_sub_cancel] at h
      linarith [sq_nonneg ‖z - x‖]
    simp only [sparseBregmanObj_def, inner_add_left]
    linarith

/-- Explicit gradient and componentwise `1`-Lipschitz gradient of the conjugate of
`sparseBregmanObj lam` for `0 ≤ lam`. -/
theorem gradient_fenchelConjugate_sparseBregmanObj {lam : ℝ} (hlam : 0 ≤ lam) :
    let fStar : EuclideanSpace ℝ (Fin n) → ℝ := fun w ↦
      (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n)))
        (fun z ↦ (sparseBregmanObj lam z : EReal)) w).toReal
    (∀ w : EuclideanSpace ℝ (Fin n),
        fStar w = (1 / 2 : ℝ) * ‖EuclideanSpace.softThreshold lam w‖ ^ 2) ∧
      (∀ w : EuclideanSpace ℝ (Fin n),
        HasGradientAt fStar (EuclideanSpace.softThreshold lam w) w) ∧
      TauCeti.HasLipschitzGrad (1 : ℝ) fStar (EuclideanSpace.softThreshold lam) := by
  intro fStar
  have hfeq : ∀ w, fStar w = (1 / 2 : ℝ) * ‖EuclideanSpace.softThreshold lam w‖ ^ 2 := fun w ↦ by
    dsimp only [fStar]
    rw [fenchelConjugate_sparseBregmanObj hlam w, EReal.toReal_coe]
  have hspec := strongConvexOn_fenchelConjugate_spec (zero_lt_one (α := ℝ))
    (strongConvexOn_sparseBregmanObj hlam (n := n))
  obtain ⟨-, -, hgrad, hLip, -, hinv, -⟩ := hspec
  change ∀ w : EuclideanSpace ℝ (Fin n), HasGradientAt fStar (gradient fStar w) w at hgrad
  change TauCeti.HasLipschitzGrad (1 : ℝ)⁻¹ fStar (gradient fStar) at hLip
  change ∀ w y : EuclideanSpace ℝ (Fin n),
    w ∈ Optimization.hilbertSubdiff (sparseBregmanObj lam) y ↔ gradient fStar w = y at hinv
  have hg_eq : ∀ w : EuclideanSpace ℝ (Fin n),
      gradient fStar w = EuclideanSpace.softThreshold lam w := fun w ↦ by
    rw [← hinv w (EuclideanSpace.softThreshold lam w), mem_hilbertSubdiff_sparseBregmanObj_iff hlam]
    let s : EuclideanSpace ℝ (Fin n) :=
      WithLp.toLp 2 (fun k ↦ if w k > lam then 1 else if w k < -lam then -1
        else if lam = 0 then 0 else w k / lam)
    refine ⟨s, ?_, ?_⟩
    · rw [Optimization.hilbertSubdiff_def,
        Optimization.mem_subdifferential_weightedL1_iff zero_le_one]
      refine ⟨fun k ↦ ?_, fun k hk ↦ ?_, fun k hk ↦ ?_⟩
      · simp only [s]
        split_ifs with h1 h2 h3
        · norm_num
        · norm_num
        · norm_num
        · have hpos : 0 < lam := lt_of_le_of_ne hlam (Ne.symm h3)
          rw [abs_div, abs_of_pos hpos, div_le_one hpos]
          exact abs_le.mpr ⟨by linarith, by linarith⟩
      · have hgt : lam < w k :=
          (Real.softThreshold_pos_iff hlam).mp
            (by simpa [EuclideanSpace.softThreshold_apply] using hk)
        simp [s, hgt]
      · have hlt : w k < -lam :=
          (Real.softThreshold_neg_iff hlam).mp
            (by simpa [EuclideanSpace.softThreshold_apply] using hk)
        simp [s, hlt, not_lt.mpr (by linarith : w k ≤ lam)]
    · ext k
      simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        EuclideanSpace.softThreshold_apply, s]
      split_ifs with h1 h2 h3
      · rw [Real.softThreshold_of_ge hlam h1.le]; ring
      · rw [Real.softThreshold_of_le_neg hlam h2.le]; ring
      · subst h3; simp
      · have hpos : 0 < lam := lt_of_le_of_ne hlam (Ne.symm h3)
        rw [Real.softThreshold_of_abs_le (abs_le.mpr ⟨by linarith, by linarith⟩)]
        field_simp [hpos.ne']
        ring
  refine ⟨hfeq, fun w ↦ by simpa only [hg_eq w] using hgrad w, ?_⟩
  refine ⟨zero_le_one, fun w ↦ ?_, fun w₁ w₂ ↦ ?_⟩
  · simpa only [hg_eq w] using hLip.hasFDerivAt w
  · simpa only [one_mul] using EuclideanSpace.norm_softThreshold_sub_le hlam w₁ w₂

/-- Componentwise Lipschitz gradient with constants `1` for the Fenchel conjugate of
`sparseBregmanObj lam` (`0 ≤ lam`). -/
theorem hasBlockLipschitzGrad_fenchelConjugate_sparseBregmanObj {lam : ℝ} (hlam : 0 ≤ lam) :
    let fStar : EuclideanSpace ℝ (Fin n) → ℝ := fun w ↦
      (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n)))
        (fun z ↦ (sparseBregmanObj lam z : EReal)) w).toReal
    Optimization.HasBlockLipschitzGrad (Optimization.partitionBlockU (id : Fin n → Fin n))
      (fun _ ↦ 1) fStar (EuclideanSpace.softThreshold lam) :=
  Optimization.HasBlockLipschitzGrad.of_hasLipschitzGrad
    (Optimization.isOrthogonalBlockFamily_partition id)
    (gradient_fenchelConjugate_sparseBregmanObj hlam).2.2

/-- Exact Bregman distance formula for `sparseBregmanObj lam`:
for any `xStar = x + lam • s` with `s ∈ ∂(‖·‖₁)(x)`,
`D_f^{x*}(x, y) = (1 / 2) * ‖x - y‖ ^ 2 + lam * (‖y‖₁ - ⟪s, y⟫_ℝ)`. -/
theorem subgradBregmanDiv_sparseBregmanObj {lam : ℝ} (x y s : EuclideanSpace ℝ (Fin n))
    (hs : s ∈ Optimization.hilbertSubdiff (Optimization.weightedL1 1) x) :
    Optimization.subgradBregmanDiv (sparseBregmanObj lam) (x + lam • s) y x =
      (1 / 2 : ℝ) * ‖x - y‖ ^ 2 + lam * (Optimization.weightedL1 1 y - ⟪s, y⟫_ℝ) := by
  have hs_zero : Optimization.weightedL1 1 x = ⟪s, x⟫_ℝ := by
    rw [Optimization.hilbertSubdiff_def,
      Optimization.mem_subdifferential_weightedL1_iff_mul zero_le_one] at hs
    simp only [Optimization.weightedL1_def, one_mul, PiLp.inner_apply, RCLike.inner_apply,
      conj_trivial]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_comm, (hs k).2, one_mul]
  rw [Optimization.subgradBregmanDiv_def, sparseBregmanObj_def, sparseBregmanObj_def,
    Optimization.weightedL1_def, Optimization.weightedL1_def, Optimization.weightedL1_def] at *
  have hin : ⟪x + lam • s, y - x⟫_ℝ = ⟪x, y - x⟫_ℝ + lam * ⟪s, y⟫_ℝ - lam * ⟪s, x⟫_ℝ := by
    rw [inner_add_left, real_inner_smul_left]
    rw [inner_sub_right s y x]
    ring
  have hsq : ‖x - y‖ ^ 2 = ‖y‖ ^ 2 - ‖x‖ ^ 2 - 2 * ⟪x, y - x⟫_ℝ := by
    have h := norm_add_sq_real x (y - x)
    rw [add_sub_cancel, norm_sub_rev y x] at h
    linarith
  simp only [one_mul] at hs_zero ⊢
  have hlam_zero : lam * ∑ k : Fin n, |x k| = lam * ⟪s, x⟫_ℝ := congrArg (lam * ·) hs_zero
  linarith

/-- Specialization of `subgradBregmanDiv_sparseBregmanObj` at `lam = 0`. -/
theorem subgradBregmanDiv_sparseBregmanObj_zero (x y : EuclideanSpace ℝ (Fin n)) :
    Optimization.subgradBregmanDiv (sparseBregmanObj 0) x y x = (1 / 2 : ℝ) * ‖x - y‖ ^ 2 := by
  rw [Optimization.subgradBregmanDiv_def, sparseBregmanObj_def, sparseBregmanObj_def]
  simp only [Optimization.weightedL1_zero_weight]
  have h := norm_add_sq_real x (y - x)
  rw [add_sub_cancel, norm_sub_rev y x] at h
  linarith

end SparseExample

end Papers.arxiv_2310_17338
