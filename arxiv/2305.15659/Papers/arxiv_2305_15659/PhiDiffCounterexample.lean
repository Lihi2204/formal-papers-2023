module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kwangjun Ahn, Ali Jadbabaie, Suvrit Sra,
   "How to escape sharp minima with random perturbations", arXiv:2305.15659 (v3),
   https://arxiv.org/abs/2305.15659v3. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2305_15659.Defs
public import Papers.arxiv_2305_15659.EllipticValley
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Calculus.Gradient

/-!
# Counterexamples for Recorded Discrepancies in the Source Preprint

This module certifies two mathematical discrepancies identified in
`main_ICML.tex` (`arXiv:2305.15659v3`) under all standing assumptions of the paper:

1. In `Lemma 7` (`main_ICML.tex:875`) and its proof (`main_ICML.tex:1184--1192`), the
   non-asymptotic squared difference estimate states
   `‖Φ(x⁺) - Φ(x)‖² ≤ 4 L_{∂Φ}² η² ‖v‖² + 3 L_{∂Φ}² η⁴ ‖∇f(x)‖⁴` using the first-derivative
   spectral-norm bound `L_{∂Φ}` instead of the second-derivative bound `L_{∂²Φ}` on the
   `η⁴ ‖∇f(x)‖⁴` term. Taking `L_{∂Φ}` to be the canonical supremum `sup_{x ∈ B_ζ(X⋆)} ‖∂Φ(x)‖`
   from line 834, `scaledEllipsePhiDiff_counterexample` constructs a rescaled `2D` elliptic valley
   satisfying `LocalMinimaNeighborhood` and `SmoothnessBounds` (with `IsLUB ... sb.boundDPhi`)
   for which the inequality strictly fails for `v = 0` and all sufficiently small `η > 0`. The
   repaired sharp inequality using `sb.boundD2Phi` is proved in `Phi_sub_Phi_estimates`.
2. In `Appendix C` (`main_ICML.tex:1122`), the algebraic step simplifies
   `O(ε³ · ε⁻¹ log(1 / ε))` to `O(ε⁻² log(1 / ε))` with exponent `-2` instead of `+2`.
   `sam_gd_exponent_counterexample` records the algebraic mismatch and shows that `C ε⁻² log(1 / ε)`
   exceeds `√ε / 2` for arbitrarily small `ε > 0`. The corrected bound is `O(ε² log(1 / ε))`, and
   `sam_gd_refinement` proves the sharper `O(ε²)` bound.

## Main declarations

- `Papers.arxiv_2305_15659.scaledEllipsePhiDiff_counterexample`: genuine-carrier counterexample
  refuting Lemma 7 bullet 2 under `LocalMinimaNeighborhood` and `SmoothnessBounds` with canonical
  tight `L_{∂Φ}`.
- `Papers.arxiv_2305_15659.sam_gd_exponent_counterexample`: counterexample to the negative
  exponent simplification `ε³ · ε⁻¹ = ε⁻²` in `Appendix C` (`main_ICML.tex:1122`).

## Source correspondence

- Adjacent-iterate `Φ` difference:
  `main_ICML.tex` (Appendix A.1, line 875, and Appendix D.3, lines 1184--1192,
  `arXiv:2305.15659v3`).
- Stage 2 gradient-descent refinement drift:
  `main_ICML.tex` (Appendix C, line 1122, `arXiv:2305.15659v3`).

## Formalization Notes

- Refutes `main_ICML.tex` lines 875 and 1184--1192 (repaired by `Phi_sub_Phi_estimates`) and line
  1122 (repaired by `sam_gd_refinement`). The full-neighborhood warm-up initialization
  counterexamples for Theorems 1 and 2 live in `WarmupExitCounterexample.lean` and
  `WarmupSAMExitCounterexample.lean`.
-/

open Filter Metric Set Topology
open scoped ContDiff Gradient RealInnerProductSpace

noncomputable section

public section

namespace Papers.arxiv_2305_15659

section PhiDiffCounterexample

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- Rescaled elliptic valley objective `f_c(x) = ellipseLoss (c • x)`. -/
@[expose]
def scaledEllipseLoss (c : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ellipseLoss (c • x)

/-- Unfolding lemma for `scaledEllipseLoss`. -/
theorem scaledEllipseLoss_def (c : ℝ) :
    scaledEllipseLoss c = fun x : EuclideanSpace ℝ (Fin 2) ↦ ellipseLoss (c • x) := rfl

/-- Rescaled negative gradient-flow limit map `Φ_c(x) = c⁻¹ • ellipsePhi (c • x)`. -/
@[expose]
def scaledEllipsePhi (c : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  c⁻¹ • ellipsePhi (c • x)

/-- Unfolding lemma for `scaledEllipsePhi`. -/
theorem scaledEllipsePhi_def (c : ℝ) :
    scaledEllipsePhi c = fun x : EuclideanSpace ℝ (Fin 2) ↦ c⁻¹ • ellipsePhi (c • x) := rfl

/-- Rescaled global-minima ellipse `X⋆_c = {x | c • x ∈ ellipseXStar}`. -/
@[expose]
def scaledEllipseXStar (c : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x : EuclideanSpace ℝ (Fin 2) | c • x ∈ ellipseXStar}

/-- Unfolding lemma for `scaledEllipseXStar`. -/
theorem scaledEllipseXStar_def (c : ℝ) :
    scaledEllipseXStar c = {x : EuclideanSpace ℝ (Fin 2) | c • x ∈ ellipseXStar} := rfl

/-- Tight supremum `L_{∂Φ}` of `‖DΦ‖` on `Metric.thickening (1 / 4) ellipseXStar`. -/
def ellipseLDPhi : ℝ :=
  sSup ((fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖fderiv ℝ ellipsePhi y‖) ''
    Metric.thickening (1 / 4) ellipseXStar)

private lemma mem_thickening_scaledEllipseXStar_iff {c : ℝ} (hc : 0 < c) {x : E2} :
    x ∈ Metric.thickening ((1 / 4) / c) (scaledEllipseXStar c) ↔
      c • x ∈ Metric.thickening (1 / 4) ellipseXStar := by
  rw [Metric.mem_thickening_iff, Metric.mem_thickening_iff]
  constructor
  · rintro ⟨y, hy, hxy⟩
    refine ⟨c • y, hy, ?_⟩
    rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg hc.le, ← dist_eq_norm]
    exact (mul_lt_mul_of_pos_left hxy hc).trans_eq (mul_div_cancel₀ _ hc.ne')
  · rintro ⟨w, hw, hxw⟩
    refine ⟨c⁻¹ • w, by simpa [scaledEllipseXStar, hc.ne'] using hw, ?_⟩
    rw [dist_eq_norm]
    have hsm : c • (x - c⁻¹ • w) = c • x - w := by rw [smul_sub, smul_inv_smul₀ hc.ne']
    have hnorm : c * ‖x - c⁻¹ • w‖ = ‖c • x - w‖ := by
      rw [← hsm, norm_smul, Real.norm_of_nonneg hc.le]
    rw [lt_div_iff₀' hc, hnorm, ← dist_eq_norm]
    exact hxw

private lemma contDiff_ellipseLoss_everywhere : ContDiff ℝ ∞ ellipseLoss := by
  rw [show ellipseLoss = fun x : E2 ↦ (5 / 4 : ℝ) * (ellipseQ x - 2) ^ 2 from
    funext ellipseLoss_apply]
  have hq : ContDiff ℝ ∞ ellipseQ := by
    rw [ellipseQ_def]
    exact ((contDiff_piLp_apply (p := 2) (i := (0 : Fin 2))).pow 2).add
      (contDiff_const.mul ((contDiff_piLp_apply (p := 2) (i := (1 : Fin 2))).pow 2))
  exact contDiff_const.mul ((hq.sub contDiff_const).pow 2)

private lemma hasFDerivAt_smul_id (c : ℝ) (x : E2) :
    HasFDerivAt (fun y : E2 ↦ c • y) (c • ContinuousLinearMap.id ℝ E2) x :=
  (c • ContinuousLinearMap.id ℝ E2).hasFDerivAt

private lemma fderiv_scaledEllipseLoss (c : ℝ) (x : E2) :
    fderiv ℝ (scaledEllipseLoss c) x = c • fderiv ℝ ellipseLoss (c • x) := by
  have hd : DifferentiableAt ℝ ellipseLoss (c • x) :=
    (contDiff_ellipseLoss_everywhere.differentiable (by decide)).differentiableAt
  have hc : HasFDerivAt (scaledEllipseLoss c) (c • fderiv ℝ ellipseLoss (c • x)) x :=
    (hd.hasFDerivAt.comp x (hasFDerivAt_smul_id c x)).congr_fderiv
      (by ext v; simp)
  exact hc.fderiv

private lemma gradient_scaledEllipseLoss (c : ℝ) (x : E2) :
    gradient (scaledEllipseLoss c) x = c • gradient ellipseLoss (c • x) := by
  apply ext_inner_right ℝ; intro v
  rw [inner_gradient_left, fderiv_scaledEllipseLoss, smul_apply,
    smul_eq_mul, inner_smul_left, RCLike.conj_to_real, inner_gradient_left]

private lemma fderiv_gradient_scaledEllipseLoss (c : ℝ) (x : E2) :
    fderiv ℝ (gradient (scaledEllipseLoss c)) x =
      c ^ 2 • fderiv ℝ (gradient ellipseLoss) (c • x) := by
  have hg_cd : ContDiff ℝ ∞ (gradient ellipseLoss) := by
    have heq : gradient ellipseLoss =
        fun y ↦ (InnerProductSpace.toDual ℝ E2).symm (fderiv ℝ ellipseLoss y) := by
      ext y; simp [← toDual_gradient]
    rw [heq]
    exact (InnerProductSpace.toDual ℝ E2).symm.toContinuousLinearMap.contDiff.comp
      (contDiff_ellipseLoss_everywhere.fderiv_right (m := ∞) (by simp))
  have hd : DifferentiableAt ℝ (gradient ellipseLoss) (c • x) :=
    (hg_cd.differentiable (by decide)).differentiableAt
  have h1 : HasFDerivAt (fun y : E2 ↦ gradient ellipseLoss (c • y))
      (c • fderiv ℝ (gradient ellipseLoss) (c • x)) x := by
    refine (hd.hasFDerivAt.comp x (hasFDerivAt_smul_id c x)).congr_fderiv ?_
    ext v; simp
  have h2 : HasFDerivAt (gradient (scaledEllipseLoss c))
      (c ^ 2 • fderiv ℝ (gradient ellipseLoss) (c • x)) x := by
    rw [show gradient (scaledEllipseLoss c) = c • (fun y : E2 ↦ gradient ellipseLoss (c • y)) from
      funext fun y ↦ gradient_scaledEllipseLoss c y]
    exact (h1.const_smul c).congr_fderiv (by rw [smul_smul, ← sq])
  exact h2.fderiv

private lemma fderiv2_gradient_scaledEllipseLoss (c : ℝ) (x : E2) :
    fderiv ℝ (fderiv ℝ (gradient (scaledEllipseLoss c))) x =
      c ^ 3 • fderiv ℝ (fderiv ℝ (gradient ellipseLoss)) (c • x) := by
  have hg_cd : ContDiff ℝ ∞ (gradient ellipseLoss) := by
    have heq : gradient ellipseLoss =
        fun y ↦ (InnerProductSpace.toDual ℝ E2).symm (fderiv ℝ ellipseLoss y) := by
      ext y; simp [← toDual_gradient]
    rw [heq]
    exact (InnerProductSpace.toDual ℝ E2).symm.toContinuousLinearMap.contDiff.comp
      (contDiff_ellipseLoss_everywhere.fderiv_right (m := ∞) (by simp))
  have hd : DifferentiableAt ℝ (fderiv ℝ (gradient ellipseLoss)) (c • x) :=
    ((hg_cd.fderiv_right (m := ∞) (by simp)).differentiable (by decide)).differentiableAt
  have h1 : HasFDerivAt (fun y : E2 ↦ fderiv ℝ (gradient ellipseLoss) (c • y))
      (c • fderiv ℝ (fderiv ℝ (gradient ellipseLoss)) (c • x)) x := by
    refine (hd.hasFDerivAt.comp x (hasFDerivAt_smul_id c x)).congr_fderiv ?_
    ext v; simp
  have h2 : HasFDerivAt (fderiv ℝ (gradient (scaledEllipseLoss c)))
      (c ^ 3 • fderiv ℝ (fderiv ℝ (gradient ellipseLoss)) (c • x)) x := by
    rw [show fderiv ℝ (gradient (scaledEllipseLoss c)) =
        c ^ 2 • (fun y : E2 ↦ fderiv ℝ (gradient ellipseLoss) (c • y)) from
      funext fun y ↦ fderiv_gradient_scaledEllipseLoss c y]
    exact (h1.const_smul (c ^ 2)).congr_fderiv
      (by rw [smul_smul, show c ^ 2 * c = c ^ 3 by ring])
  exact h2.fderiv

private lemma fderiv_scaledEllipsePhi {c : ℝ} (hc : 0 < c) {x : E2}
    (hx : c • x ∈ Metric.thickening (1 / 4) ellipseXStar) :
    fderiv ℝ (scaledEllipsePhi c) x = fderiv ℝ ellipsePhi (c • x) := by
  have hPhi_d : DifferentiableAt ℝ ellipsePhi (c • x) :=
    (localMinimaNeighborhood_ellipse.contDiffOn_Phi.contDiffAt
      (Metric.isOpen_thickening.mem_nhds hx)).differentiableAt (by decide)
  have h1 : HasFDerivAt (fun y : E2 ↦ ellipsePhi (c • y))
      (c • fderiv ℝ ellipsePhi (c • x)) x := by
    refine (hPhi_d.hasFDerivAt.comp x (hasFDerivAt_smul_id c x)).congr_fderiv ?_
    ext v; simp
  have h2 : HasFDerivAt (scaledEllipsePhi c) (fderiv ℝ ellipsePhi (c • x)) x := by
    rw [show scaledEllipsePhi c = c⁻¹ • (fun y : E2 ↦ ellipsePhi (c • y)) from rfl]
    exact (h1.const_smul c⁻¹).congr_fderiv (by rw [smul_smul, inv_mul_cancel₀ hc.ne', one_smul])
  exact h2.fderiv

private lemma localMinimaNeighborhood_scaledEllipse {c : ℝ} (hc : 0 < c) :
    LocalMinimaNeighborhood (scaledEllipseLoss c) (scaledEllipsePhi c) (scaledEllipseXStar c)
      ((1 / 4) / c) (5 * c ^ 2) where
  zeta_pos := div_pos (by norm_num) hc
  alpha_pos := by positivity
  xStar_nonempty := ⟨c⁻¹ • ellipseFlatPos, by simp [scaledEllipseXStar, hc.ne']⟩
  gradient_eq_zero_of_mem x hx := by
    rw [gradient_scaledEllipseLoss,
      localMinimaNeighborhood_ellipse.gradient_eq_zero_of_mem (c • x) hx, smul_zero]
  contDiffOn_f :=
    localMinimaNeighborhood_ellipse.contDiffOn_f.comp
      (c • ContinuousLinearMap.id ℝ E2).contDiff.contDiffOn
      fun x hx ↦ (mem_thickening_scaledEllipseXStar_iff hc).mp hx
  contDiffOn_Phi :=
    (c⁻¹ • ContinuousLinearMap.id ℝ E2).contDiff.contDiffOn.comp
      (localMinimaNeighborhood_ellipse.contDiffOn_Phi.comp
        (c • ContinuousLinearMap.id ℝ E2).contDiff.contDiffOn
        fun x hx ↦ (mem_thickening_scaledEllipseXStar_iff hc).mp hx)
      (fun _ _ ↦ Set.mem_univ _)
  Phi_mem_xStar x hx := by
    change c • (c⁻¹ • ellipsePhi (c • x)) ∈ ellipseXStar
    rw [smul_inv_smul₀ hc.ne']
    exact localMinimaNeighborhood_ellipse.Phi_mem_xStar _
      ((mem_thickening_scaledEllipseXStar_iff hc).mp hx)
  Phi_idem x hx := by
    simp only [scaledEllipsePhi_def, smul_inv_smul₀ hc.ne']
    congr 1
    exact localMinimaNeighborhood_ellipse.Phi_idem _
      ((mem_thickening_scaledEllipseXStar_iff hc).mp hx)
  Phi_eq_self_of_mem x hx := by
    simp only [scaledEllipsePhi_def]
    rw [localMinimaNeighborhood_ellipse.Phi_eq_self_of_mem _ hx, inv_smul_smul₀ hc.ne']
  gradientFlow_in_neighborhood x hx := by
    obtain ⟨γ, hγ0, hγd, hγm, hγlim⟩ :=
      localMinimaNeighborhood_ellipse.gradientFlow_in_neighborhood (c • x)
        ((mem_thickening_scaledEllipseXStar_iff hc).mp hx)
    refine ⟨fun t ↦ c⁻¹ • γ (c ^ 2 * t), by simp [hγ0, hc.ne'], ?_, ?_, ?_⟩
    · intro t ht
      have harg : 0 ≤ c ^ 2 * t := mul_nonneg (sq_nonneg c) ht
      have hlin : HasDerivAt (fun s : ℝ ↦ c ^ 2 * s) (c ^ 2) t := by
        simpa using (hasDerivAt_id' t).const_mul (c ^ 2)
      have hcγ := ((hγd (c ^ 2 * t) harg).scomp t hlin).const_smul c⁻¹
      refine hcγ.congr_deriv ?_
      change c⁻¹ • (c ^ 2 • (-gradient ellipseLoss (γ (c ^ 2 * t)))) =
        -(gradient (scaledEllipseLoss c) (c⁻¹ • γ (c ^ 2 * t)))
      rw [gradient_scaledEllipseLoss, smul_inv_smul₀ hc.ne']
      ext i; simp only [PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]
      field_simp [hc.ne']
    · intro t ht
      rw [mem_thickening_scaledEllipseXStar_iff hc, smul_inv_smul₀ hc.ne']
      exact hγm (c ^ 2 * t) (mul_nonneg (sq_nonneg c) ht)
    · have hc0 : Tendsto (fun t : ℝ ↦ c ^ 2 * t) atTop atTop :=
        tendsto_id.const_mul_atTop (sq_pos_of_pos hc)
      simpa [scaledEllipsePhi] using (hγlim.comp hc0).const_smul c⁻¹
  local_pl x hx := by
    have hpl := localMinimaNeighborhood_ellipse.local_pl (c • x)
      ((mem_thickening_scaledEllipseXStar_iff hc).mp hx)
    have heq1 : scaledEllipseLoss c x - scaledEllipseLoss c (scaledEllipsePhi c x) =
        ellipseLoss (c • x) - ellipseLoss (ellipsePhi (c • x)) := by
      simp [scaledEllipseLoss, scaledEllipsePhi, hc.ne']
    have heq2 : ‖gradient (scaledEllipseLoss c) x‖ ^ 2 =
        c ^ 2 * ‖gradient ellipseLoss (c • x)‖ ^ 2 := by
      rw [gradient_scaledEllipseLoss, norm_smul, Real.norm_of_nonneg hc.le, mul_pow]
    rw [heq1, heq2]
    refine hpl.trans_eq ?_
    field_simp [hc.ne']

private lemma isLUB_L_dPhi_ellipse :
    IsLUB ((fun y : E2 ↦ ‖fderiv ℝ ellipsePhi y‖) '' Metric.thickening (1 / 4) ellipseXStar)
      ellipseLDPhi := by
  refine isLUB_csSup ?_ ?_
  · exact ⟨_, ⟨ellipseFlatPos, Metric.self_subset_thickening (by norm_num) _
      ellipseFlatPos_mem_ellipseXStar, rfl⟩⟩
  · refine ⟨smoothnessBoundsEllipse.boundDPhi, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact smoothnessBoundsEllipse.norm_fderiv_Phi_le y hy

private lemma one_le_L_dPhi_ellipse : 1 ≤ ellipseLDPhi := by
  let c : ℝ → E2 := fun t ↦ !₂[Real.sqrt 2 * Real.cos t, Real.sin t]
  have hc_mem : ∀ t : ℝ, c t ∈ ellipseXStar := fun t ↦ by
    rw [mem_ellipseXStar_iff, ellipseQ_apply]
    change (Real.sqrt 2 * Real.cos t) ^ 2 + 2 * Real.sin t ^ 2 = 2
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    linear_combination Real.cos t ^ 2 * hsq + 2 * Real.cos_sq_add_sin_sq t
  have hc0 : c 0 = ellipseFlatPos := by
    ext i; fin_cases i <;> simp [c]
  have hvec : ∀ f g : ℝ → ℝ, ∀ fp gp t : ℝ, HasDerivAt f fp t → HasDerivAt g gp t →
      HasDerivAt (fun s ↦ !₂[f s, g s]) !₂[fp, gp] t := fun f g fp gp t hf hg ↦ by
    have h1 : (fun s ↦ !₂[f s, g s]) = fun s ↦
        f s • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
          g s • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
      ext s i; fin_cases i <;> simp
    have h2 : !₂[fp, gp] = fp • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        gp • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
      ext i; fin_cases i <;> simp
    rw [h1]
    exact ((hf.smul_const _).add (hg.smul_const _)).congr_deriv h2.symm
  have hc_deriv : HasDerivAt c !₂[0, 1] 0 := by
    have h0 := (Real.hasDerivAt_cos 0).const_mul (Real.sqrt 2)
    have h1 := Real.hasDerivAt_sin 0
    simpa [c] using hvec _ _ _ _ 0 h0 h1
  have hmem_fl : ellipseFlatPos ∈ Metric.thickening (1 / 4) ellipseXStar :=
    Metric.self_subset_thickening (by norm_num) _ ellipseFlatPos_mem_ellipseXStar
  have hPhi_diff : DifferentiableAt ℝ ellipsePhi ellipseFlatPos :=
    (localMinimaNeighborhood_ellipse.contDiffOn_Phi.contDiffAt
      (Metric.isOpen_thickening.mem_nhds hmem_fl)).differentiableAt (by decide)
  have hPhi_at : HasFDerivAt ellipsePhi (fderiv ℝ ellipsePhi ellipseFlatPos) (c 0) := by
    rw [hc0]; exact hPhi_diff.hasFDerivAt
  have hcomp_deriv : HasDerivAt (ellipsePhi ∘ c) (fderiv ℝ ellipsePhi ellipseFlatPos !₂[0, 1]) 0 :=
    hPhi_at.comp_hasDerivAt 0 hc_deriv
  have hcomp_eq : ellipsePhi ∘ c = c := funext fun t ↦ ellipsePhi_eq_self_of_mem (hc_mem t)
  have hfix : fderiv ℝ ellipsePhi ellipseFlatPos !₂[0, 1] = !₂[0, 1] :=
    (hcomp_eq ▸ hcomp_deriv).unique hc_deriv
  have hnorm1 : ‖(!₂[0, 1] : E2)‖ = 1 := by
    rw [← Real.sqrt_sq (norm_nonneg _), PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    simp
  have hle_op : (1 : ℝ) ≤ ‖fderiv ℝ ellipsePhi ellipseFlatPos‖ := by
    calc (1 : ℝ) = ‖fderiv ℝ ellipsePhi ellipseFlatPos !₂[0, 1]‖ := by rw [hfix, hnorm1]
      _ ≤ ‖fderiv ℝ ellipsePhi ellipseFlatPos‖ * ‖(!₂[0, 1] : E2)‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ = ‖fderiv ℝ ellipsePhi ellipseFlatPos‖ := by rw [hnorm1, mul_one]
  exact hle_op.trans (isLUB_L_dPhi_ellipse.1 ⟨ellipseFlatPos, hmem_fl, rfl⟩)

private def smoothnessBounds_scaledEllipse {c : ℝ} (hc : 0 < c) :
    SmoothnessBounds (scaledEllipseLoss c) (scaledEllipsePhi c) (scaledEllipseXStar c)
      ((1 / 4) / c) where
  beta := c ^ 2 * smoothnessBoundsEllipse.beta
  beta_pos := mul_pos (sq_pos_of_pos hc) smoothnessBoundsEllipse.beta_pos
  lipschitz_gradient x hx y hy := by
    rw [gradient_scaledEllipseLoss, gradient_scaledEllipseLoss, ← smul_sub, norm_smul,
      Real.norm_of_nonneg hc.le]
    have hl := smoothnessBoundsEllipse.lipschitz_gradient (c • x)
      ((mem_thickening_scaledEllipseXStar_iff hc).mp hx) (c • y)
      ((mem_thickening_scaledEllipseXStar_iff hc).mp hy)
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg hc.le] at hl
    calc c * ‖gradient ellipseLoss (c • x) - gradient ellipseLoss (c • y)‖
        ≤ c * (smoothnessBoundsEllipse.beta * (c * ‖x - y‖)) :=
          mul_le_mul_of_nonneg_left hl hc.le
      _ = (c ^ 2 * smoothnessBoundsEllipse.beta) * ‖x - y‖ := by ring
  boundDPhi := ellipseLDPhi
  bound_dPhi_pos := lt_of_lt_of_le zero_lt_one one_le_L_dPhi_ellipse
  norm_fderiv_Phi_le x hx := by
    have hcx := (mem_thickening_scaledEllipseXStar_iff hc).mp hx
    rw [fderiv_scaledEllipsePhi hc hcx]
    exact isLUB_L_dPhi_ellipse.1 ⟨c • x, hcx, rfl⟩
  boundD2Phi := c * smoothnessBoundsEllipse.boundD2Phi
  bound_d2Phi_pos := mul_pos hc smoothnessBoundsEllipse.bound_d2Phi_pos
  lipschitz_fderiv_Phi x hx y hy := by
    have hcx := (mem_thickening_scaledEllipseXStar_iff hc).mp hx
    have hcy := (mem_thickening_scaledEllipseXStar_iff hc).mp hy
    rw [fderiv_scaledEllipsePhi hc hcx, fderiv_scaledEllipsePhi hc hcy]
    have hl := smoothnessBoundsEllipse.lipschitz_fderiv_Phi (c • x) hcx (c • y) hcy
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg hc.le] at hl
    exact hl.trans_eq (by ring)
  boundD3f := c ^ 3 * smoothnessBoundsEllipse.boundD3f
  bound_d3f_pos := mul_pos (pow_pos hc 3) smoothnessBoundsEllipse.bound_d3f_pos
  norm_fderiv2_gradient_le x hx := by
    rw [fderiv2_gradient_scaledEllipseLoss, norm_smul, Real.norm_of_nonneg (pow_nonneg hc.le 3)]
    exact mul_le_mul_of_nonneg_left (smoothnessBoundsEllipse.norm_fderiv2_gradient_le (c • x)
      ((mem_thickening_scaledEllipseXStar_iff hc).mp hx)) (pow_nonneg hc.le 3)
  boundD4f := c ^ 4 * smoothnessBoundsEllipse.boundD4f
  bound_d4f_pos := mul_pos (pow_pos hc 4) smoothnessBoundsEllipse.bound_d4f_pos
  lipschitz_fderiv2_gradient x hx y hy := by
    rw [fderiv2_gradient_scaledEllipseLoss, fderiv2_gradient_scaledEllipseLoss, ← smul_sub,
      norm_smul, Real.norm_of_nonneg (pow_nonneg hc.le 3)]
    have hl := smoothnessBoundsEllipse.lipschitz_fderiv2_gradient (c • x)
      ((mem_thickening_scaledEllipseXStar_iff hc).mp hx) (c • y)
      ((mem_thickening_scaledEllipseXStar_iff hc).mp hy)
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg hc.le] at hl
    calc c ^ 3 * ‖fderiv ℝ (fderiv ℝ (gradient ellipseLoss)) (c • x) -
            fderiv ℝ (fderiv ℝ (gradient ellipseLoss)) (c • y)‖
        ≤ c ^ 3 * (smoothnessBoundsEllipse.boundD4f * (c * ‖x - y‖)) :=
          mul_le_mul_of_nonneg_left hl (pow_nonneg hc.le 3)
      _ = (c ^ 4 * smoothnessBoundsEllipse.boundD4f) * ‖x - y‖ := by ring

private lemma norm_sq_E2 (x : E2) : ‖x‖ ^ 2 = x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; simp

private lemma coord_bounds_ellipseXStar {w : E2} (hw : w ∈ ellipseXStar) :
    |w.ofLp 0| ≤ 3 / 2 ∧ |w.ofLp 1| ≤ 3 / 2 := by
  have hq : w.ofLp 0 ^ 2 + 2 * w.ofLp 1 ^ 2 = 2 := (mem_ellipseXStar_iff w).mp hw
  have h0 : w.ofLp 0 ^ 2 ≤ (3 / 2) ^ 2 := by nlinarith [sq_nonneg (w.ofLp 1)]
  have h1 : w.ofLp 1 ^ 2 ≤ (3 / 2) ^ 2 := by nlinarith [sq_nonneg (w.ofLp 0)]
  exact ⟨abs_le.mpr (abs_le_of_sq_le_sq' h0 (by norm_num)),
    abs_le.mpr (abs_le_of_sq_le_sq' h1 (by norm_num))⟩

private lemma ellipsePhi_ratio_lip {u v : E2} (hu : u ∈ ellipseXStar) (hv : v ∈ ellipseXStar)
    (hu0 : 1 / 2 ≤ u.ofLp 0) (hv0 : 1 / 2 ≤ v.ofLp 0) :
    |u.ofLp 1 / u.ofLp 0 ^ 2 - v.ofLp 1 / v.ofLp 0 ^ 2| ≤ 108 * ‖v - u‖ := by
  obtain ⟨_, _⟩ := coord_bounds_ellipseXStar hu
  obtain ⟨_, hv1_b⟩ := coord_bounds_ellipseXStar hv
  have hu0_ne : u.ofLp 0 ≠ 0 := by linarith
  have hv0_ne : v.ofLp 0 ≠ 0 := by linarith
  have hid : u.ofLp 1 / u.ofLp 0 ^ 2 - v.ofLp 1 / v.ofLp 0 ^ 2 =
      ((u.ofLp 1 - v.ofLp 1) * v.ofLp 0 ^ 2 +
        v.ofLp 1 * (v.ofLp 0 - u.ofLp 0) * (v.ofLp 0 + u.ofLp 0)) /
        (u.ofLp 0 ^ 2 * v.ofLp 0 ^ 2) := by
    field_simp [hu0_ne, hv0_ne]; ring
  have hd0 : |u.ofLp 0 - v.ofLp 0| ≤ ‖v - u‖ := by
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (norm_nonneg _), norm_sq_E2]
    refine Real.sqrt_le_sqrt ?_
    simp only [PiLp.sub_apply]
    have h : (u.ofLp 0 - v.ofLp 0) ^ 2 = (v.ofLp 0 - u.ofLp 0) ^ 2 := by ring
    rw [h]; linarith [sq_nonneg (v.ofLp 1 - u.ofLp 1)]
  have hd1 : |u.ofLp 1 - v.ofLp 1| ≤ ‖v - u‖ := by
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (norm_nonneg _), norm_sq_E2]
    refine Real.sqrt_le_sqrt ?_
    simp only [PiLp.sub_apply]
    have h : (u.ofLp 1 - v.ofLp 1) ^ 2 = (v.ofLp 1 - u.ofLp 1) ^ 2 := by ring
    rw [h]; linarith [sq_nonneg (v.ofLp 0 - u.ofLp 0)]
  have hd0' : |v.ofLp 0 - u.ofLp 0| ≤ ‖v - u‖ := by simpa [abs_sub_comm] using hd0
  have hden_ge : (1 / 16 : ℝ) ≤ u.ofLp 0 ^ 2 * v.ofLp 0 ^ 2 := by
    have hu0_sq : (1 / 4 : ℝ) ≤ u.ofLp 0 ^ 2 := by nlinarith
    have hv0_sq : (1 / 4 : ℝ) ≤ v.ofLp 0 ^ 2 := by nlinarith
    exact (by norm_num : (1 / 16 : ℝ) = (1 / 4) * (1 / 4)) ▸
      mul_le_mul hu0_sq hv0_sq (by norm_num) (sq_nonneg _)
  have hnum_le : |(u.ofLp 1 - v.ofLp 1) * v.ofLp 0 ^ 2 +
      v.ofLp 1 * (v.ofLp 0 - u.ofLp 0) * (v.ofLp 0 + u.ofLp 0)| ≤ (27 / 4 : ℝ) * ‖v - u‖ := by
    have htri := abs_add_le ((u.ofLp 1 - v.ofLp 1) * v.ofLp 0 ^ 2)
      (v.ofLp 1 * (v.ofLp 0 - u.ofLp 0) * (v.ofLp 0 + u.ofLp 0))
    have ht1 : |(u.ofLp 1 - v.ofLp 1) * v.ofLp 0 ^ 2| ≤ (9 / 4 : ℝ) * ‖v - u‖ := by
      rw [abs_mul, abs_sq]
      obtain ⟨hv0_b, _⟩ := coord_bounds_ellipseXStar hv
      have hv0_sq : v.ofLp 0 ^ 2 ≤ (3 / 2) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hv0_b 2
      calc |u.ofLp 1 - v.ofLp 1| * v.ofLp 0 ^ 2
          ≤ ‖v - u‖ * (3 / 2) ^ 2 :=
            mul_le_mul hd1 hv0_sq (sq_nonneg _) (norm_nonneg _)
        _ = (9 / 4 : ℝ) * ‖v - u‖ := by ring
    have ht2 : |v.ofLp 1 * (v.ofLp 0 - u.ofLp 0) * (v.ofLp 0 + u.ofLp 0)| ≤
        (9 / 2 : ℝ) * ‖v - u‖ := by
      rw [abs_mul, abs_mul]
      obtain ⟨hu0_b, _⟩ := coord_bounds_ellipseXStar hu
      obtain ⟨hv0_b, _⟩ := coord_bounds_ellipseXStar hv
      have hsum : |v.ofLp 0 + u.ofLp 0| ≤ 3 := (abs_add_le _ _).trans (by linarith)
      have hm1 : |v.ofLp 1| * |v.ofLp 0 - u.ofLp 0| ≤ (3 / 2) * ‖v - u‖ :=
        mul_le_mul hv1_b hd0' (abs_nonneg _) (by norm_num)
      have hm2 := mul_le_mul hm1 hsum (abs_nonneg _) (by norm_num)
      linarith
    linarith
  rw [hid, abs_div, abs_of_pos (mul_pos (sq_pos_of_ne_zero hu0_ne) (sq_pos_of_ne_zero hv0_ne))]
  calc |(u.ofLp 1 - v.ofLp 1) * v.ofLp 0 ^ 2 +
          v.ofLp 1 * (v.ofLp 0 - u.ofLp 0) * (v.ofLp 0 + u.ofLp 0)| /
          (u.ofLp 0 ^ 2 * v.ofLp 0 ^ 2)
      ≤ ((27 / 4 : ℝ) * ‖v - u‖) / (1 / 16 : ℝ) :=
        div_le_div₀ (by positivity) hnum_le (by norm_num) hden_ge
    _ = 108 * ‖v - u‖ := by ring

private lemma ellipsePhi_x0_ge_half {w : E2} (hw0_lo : 19 / 20 ≤ w.ofLp 0)
    (hw0_hi : w.ofLp 0 ≤ 1) (hw1_lo : 0 ≤ w.ofLp 1) (hw1_hi : w.ofLp 1 ≤ 4 / 5) :
    1 / 2 ≤ (ellipsePhi w).ofLp 0 := by
  let D := w.ofLp 0 ^ 2 + Real.sqrt (w.ofLp 0 ^ 4 + 16 * w.ofLp 1 ^ 2)
  have hrad_pos : 0 < w.ofLp 0 ^ 4 + 16 * w.ofLp 1 ^ 2 := by positivity
  have hrad_lt : w.ofLp 0 ^ 4 + 16 * w.ofLp 1 ^ 2 < 4 ^ 2 := by
    have hsq0 : w.ofLp 0 ^ 2 ≤ 1 := by nlinarith
    have h4 : w.ofLp 0 ^ 4 ≤ 1 := by
      rw [show w.ofLp 0 ^ 4 = (w.ofLp 0 ^ 2) ^ 2 by ring]
      nlinarith [sq_nonneg (w.ofLp 0)]
    have h2 : w.ofLp 1 ^ 2 ≤ (4 / 5) ^ 2 := by nlinarith
    linarith
  have hsqrt_rad : Real.sqrt (w.ofLp 0 ^ 4 + 16 * w.ofLp 1 ^ 2) < 4 :=
    (Real.sqrt_lt_sqrt hrad_pos.le hrad_lt).trans_eq (Real.sqrt_sq (by norm_num))
  have hD_pos : 0 < D := by dsimp [D]; positivity
  have hD_lt : D < 5 := by dsimp [D]; nlinarith
  have hsqrtD_lt : Real.sqrt D < 5 / 2 :=
    (Real.sqrt_lt_sqrt hD_pos.le (by linarith : D < (5 / 2) ^ 2)).trans_eq
      (Real.sqrt_sq (by norm_num))
  change 1 / 2 ≤ 2 * w.ofLp 0 / Real.sqrt D
  rw [le_div_iff₀ (Real.sqrt_pos.mpr hD_pos)]
  linarith

private lemma ellipsePhi_ratio_eq {w : E2} (hw0 : w.ofLp 0 ≠ 0) :
    (ellipsePhi w).ofLp 1 / (ellipsePhi w).ofLp 0 ^ 2 = w.ofLp 1 / w.ofLp 0 ^ 2 := by
  let D := w.ofLp 0 ^ 2 + Real.sqrt (w.ofLp 0 ^ 4 + 16 * w.ofLp 1 ^ 2)
  have hD_pos : 0 < D := by
    have : 0 < w.ofLp 0 ^ 4 + 16 * w.ofLp 1 ^ 2 := by positivity
    dsimp [D]; linarith [sq_nonneg (w.ofLp 0), Real.sqrt_pos.mpr this]
  change (4 * w.ofLp 1 / D) / (2 * w.ofLp 0 / Real.sqrt D) ^ 2 = w.ofLp 1 / w.ofLp 0 ^ 2
  rw [div_pow, Real.sq_sqrt hD_pos.le]
  field_simp [hD_pos.ne', hw0]; ring

private lemma ellipsePhi_lower_bound_at_z0 {t : ℝ} (ht_pos : 0 < t) (ht_lt : t < 1 / 28) :
    let z0 : E2 := !₂[1, 4 / 5]
    let zt : E2 := z0 - t • gradient ellipseLoss z0
    segment ℝ z0 zt ⊆ Metric.thickening (1 / 4) ellipseXStar ∧
      (1 / 72 : ℝ) * t ^ 2 ≤ ‖ellipsePhi zt - ellipsePhi z0‖ := by
  intro z0 zt
  have hz0_q : ellipseQ z0 = 57 / 25 := by simp [z0, ellipseQ_apply]; norm_num
  have hgrad_z0 : gradient ellipseLoss z0 = !₂[7 / 5, 56 / 25] := by
    rw [gradient_ellipseLoss, hz0_q]
    ext i; fin_cases i <;> simp [z0] <;> norm_num
  have hzt_coords : zt.ofLp 0 = 1 - (7 / 5) * t ∧ zt.ofLp 1 = (4 / 5) * (1 - (14 / 5) * t) := by
    have hz0_0 : z0.ofLp 0 = 1 := rfl
    have hz0_1 : z0.ofLp 1 = 4 / 5 := rfl
    constructor
    · change z0.ofLp 0 - t * (gradient ellipseLoss z0).ofLp 0 = _; rw [hgrad_z0, hz0_0]; simp; ring
    · change z0.ofLp 1 - t * (gradient ellipseLoss z0).ofLp 1 = _; rw [hgrad_z0, hz0_1]; simp; ring
  have hsqrt2_bounds : 7 / 10 < 1 / Real.sqrt 2 ∧ 1 / Real.sqrt 2 < 4 / 5 := by
    have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hs_lo : Real.sqrt 2 < 10 / 7 := by
      have h := Real.sqrt_lt_sqrt (by norm_num) (by norm_num : (2 : ℝ) < (10 / 7) ^ 2)
      rwa [Real.sqrt_sq (by norm_num)] at h
    have hs_hi : 5 / 4 < Real.sqrt 2 := by
      have h := Real.sqrt_lt_sqrt (by norm_num) (by norm_num : (5 / 4 : ℝ) ^ 2 < 2)
      rwa [Real.sqrt_sq (by norm_num)] at h
    constructor
    · rw [lt_div_iff₀ hsqrt2_pos]; linarith
    · rw [div_lt_iff₀ hsqrt2_pos]; linarith
  have hz0_sharp : dist z0 ellipseSharp < 1 / 10 := by
    rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg _), norm_sq_E2]
    have h0 : (z0 - ellipseSharp).ofLp 0 = 0 := by simp [z0]
    have h1 : (z0 - ellipseSharp).ofLp 1 = 4 / 5 - 1 / Real.sqrt 2 := rfl
    rw [h0, h1, zero_pow two_ne_zero, zero_add, Real.sqrt_sq (by linarith [hsqrt2_bounds.2])]
    linarith [hsqrt2_bounds.1]
  have hzt_z0 : dist zt z0 < 3 / 28 := by
    rw [dist_eq_norm, show zt - z0 = -(t • gradient ellipseLoss z0) by dsimp [zt]; abel,
      norm_neg, norm_smul, Real.norm_of_nonneg ht_pos.le]
    have hgn : ‖gradient ellipseLoss z0‖ < 3 := by
      rw [← Real.sqrt_sq (norm_nonneg _)]
      have hsq : ‖gradient ellipseLoss z0‖ ^ 2 < 3 ^ 2 := by
        rw [norm_sq_E2, hgrad_z0]; norm_num
      exact (Real.sqrt_lt_sqrt (sq_nonneg _) hsq).trans_eq (Real.sqrt_sq (by norm_num))
    nlinarith
  have hzt_sharp : dist zt ellipseSharp < 1 / 4 := by
    linarith [dist_triangle zt z0 ellipseSharp]
  have hz0_sharp' : dist z0 ellipseSharp < 1 / 4 := by linarith
  have hseg : segment ℝ z0 zt ⊆ Metric.thickening (1 / 4) ellipseXStar :=
    ((convex_ball ellipseSharp (1 / 4)).segment_subset
      (by simpa [Metric.mem_ball] using hz0_sharp')
      (by simpa [Metric.mem_ball] using hzt_sharp)).trans
      (Metric.ball_subset_thickening ellipseSharp_mem_ellipseXStar _)
  have hz0_ne : z0 ≠ 0 := by
    intro h0; have : z0.ofLp 0 = 0 := by rw [h0]; rfl
    simp [z0] at this
  have hzt_ne : zt ≠ 0 := by
    intro h0; have : zt.ofLp 0 = 0 := by rw [h0]; rfl
    rw [hzt_coords.1] at this; linarith
  have hu_mem : ellipsePhi z0 ∈ ellipseXStar := ellipsePhi_mem_ellipseXStar hz0_ne
  have hv_mem : ellipsePhi zt ∈ ellipseXStar := ellipsePhi_mem_ellipseXStar hzt_ne
  have hu0_ge : 1 / 2 ≤ (ellipsePhi z0).ofLp 0 :=
    ellipsePhi_x0_ge_half (by simp [z0]; norm_num) (by simp [z0])
      (by simp [z0]; norm_num) (by simp [z0])
  have hv0_ge : 1 / 2 ≤ (ellipsePhi zt).ofLp 0 :=
    ellipsePhi_x0_ge_half (by rw [hzt_coords.1]; linarith) (by rw [hzt_coords.1]; linarith)
      (by rw [hzt_coords.2]; nlinarith) (by rw [hzt_coords.2]; nlinarith)
  have hRu : (ellipsePhi z0).ofLp 1 / (ellipsePhi z0).ofLp 0 ^ 2 = 4 / 5 := by
    rw [ellipsePhi_ratio_eq (by simp [z0])]; simp [z0]
  have hRv : (ellipsePhi zt).ofLp 1 / (ellipsePhi zt).ofLp 0 ^ 2 = zt.ofLp 1 / zt.ofLp 0 ^ 2 :=
    ellipsePhi_ratio_eq (by rw [hzt_coords.1]; linarith)
  let k : ℝ := (7 / 10) * t
  have hk_pos : 0 < k := by dsimp [k]; positivity
  have hk_lt : k < 1 / 40 := by dsimp [k]; linarith
  have hR_diff : (ellipsePhi z0).ofLp 1 / (ellipsePhi z0).ofLp 0 ^ 2 -
      (ellipsePhi zt).ofLp 1 / (ellipsePhi zt).ofLp 0 ^ 2 =
      (16 * k ^ 2) / (5 * (1 - 2 * k) ^ 2) := by
    rw [hRu, hRv, hzt_coords.1, hzt_coords.2, show (7 / 5 : ℝ) * t = 2 * k by dsimp [k]; ring,
      show (14 / 5 : ℝ) * t = 4 * k by dsimp [k]; ring]
    rw [div_sub_div _ _ (by norm_num) (pow_ne_zero 2 (by linarith))]
    ring
  have hR_ge : (3 / 2 : ℝ) * t ^ 2 ≤
      |(ellipsePhi z0).ofLp 1 / (ellipsePhi z0).ofLp 0 ^ 2 -
        (ellipsePhi zt).ofLp 1 / (ellipsePhi zt).ofLp 0 ^ 2| := by
    rw [hR_diff, abs_of_nonneg (by positivity)]
    have hden_le : 5 * (1 - 2 * k) ^ 2 ≤ 5 := by nlinarith
    have h1 : (16 * k ^ 2) / 5 ≤ (16 * k ^ 2) / (5 * (1 - 2 * k) ^ 2) :=
      div_le_div_of_nonneg_left (by positivity) (by nlinarith) hden_le
    have h2 : (3 / 2 : ℝ) * t ^ 2 ≤ (16 * k ^ 2) / 5 := by dsimp [k]; nlinarith [sq_nonneg t]
    exact h2.trans h1
  have hlip_R := ellipsePhi_ratio_lip hu_mem hv_mem hu0_ge hv0_ge
  refine ⟨hseg, ?_⟩
  linarith [hR_ge, hlip_R]

/-- Counterexample refuting Lemma 7 bullet 2 (`main_ICML.tex:875`) when `L_{∂Φ}`
is the tight supremum bound `sup_{x ∈ B_ζ(X⋆)} ‖∂Φ(x)‖` from line 834: under
`LocalMinimaNeighborhood` and `SmoothnessBounds` (with `IsLUB ... sb.boundDPhi`), there exist a
point `x` in the `ζ`-neighborhood, orthogonal perturbation `v = 0`, and `η₀ > 0` such that the
stated inequality with `3 L_{∂Φ}² η⁴ ‖∇f(x)‖⁴` strictly fails for every `η ∈ Ioo 0 η₀`. -/
theorem scaledEllipsePhiDiff_counterexample :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → ℝ)
      (Φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (XStar : Set (EuclideanSpace ℝ (Fin 2))) (ζ α : ℝ)
      (_ : LocalMinimaNeighborhood f Φ XStar ζ α)
      (sb : SmoothnessBounds f Φ XStar ζ),
      IsLUB ((fun y ↦ ‖fderiv ℝ Φ y‖) '' Metric.thickening ζ XStar) sb.boundDPhi ∧
      ∃ x ∈ Metric.thickening ζ XStar, ∃ η₀ > (0 : ℝ), ∀ η ∈ Ioo (0 : ℝ) η₀,
        let v : EuclideanSpace ℝ (Fin 2) := 0
        let xPlus := x - η • (gradient f x + v)
        ⟪v, gradient f x⟫ = 0 ∧
        segment ℝ x xPlus ⊆ Metric.thickening ζ XStar ∧
        4 * sb.boundDPhi ^ 2 * η ^ 2 * ‖v‖ ^ 2 +
          3 * sb.boundDPhi ^ 2 * η ^ 4 * ‖gradient f x‖ ^ 4 <
          ‖Φ xPlus - Φ x‖ ^ 2 := by
  let c : ℝ := 1000 * ellipseLDPhi
  have hL_ge1 : 1 ≤ ellipseLDPhi := one_le_L_dPhi_ellipse
  have hc_pos : 0 < c := by dsimp [c]; linarith
  let hnb := localMinimaNeighborhood_scaledEllipse hc_pos
  let sb := smoothnessBounds_scaledEllipse hc_pos
  have hLUB : IsLUB ((fun y : E2 ↦ ‖fderiv ℝ (scaledEllipsePhi c) y‖) ''
      Metric.thickening ((1 / 4) / c) (scaledEllipseXStar c)) sb.boundDPhi := by
    have himg : ((fun y : E2 ↦ ‖fderiv ℝ (scaledEllipsePhi c) y‖) ''
          Metric.thickening ((1 / 4) / c) (scaledEllipseXStar c)) =
        ((fun y : E2 ↦ ‖fderiv ℝ ellipsePhi y‖) '' Metric.thickening (1 / 4) ellipseXStar) := by
      ext r; constructor
      · rintro ⟨y, hy, rfl⟩
        have hcy := (mem_thickening_scaledEllipseXStar_iff hc_pos).mp hy
        exact ⟨c • y, hcy, by dsimp only; rw [fderiv_scaledEllipsePhi hc_pos hcy]⟩
      · rintro ⟨w, hw, rfl⟩
        have hcw : c • (c⁻¹ • w) ∈ Metric.thickening (1 / 4) ellipseXStar := by
          rwa [smul_inv_smul₀ hc_pos.ne']
        refine ⟨c⁻¹ • w, (mem_thickening_scaledEllipseXStar_iff hc_pos).mpr hcw, ?_⟩
        dsimp only
        rw [fderiv_scaledEllipsePhi hc_pos hcw, smul_inv_smul₀ hc_pos.ne']
    rw [himg, show sb.boundDPhi = ellipseLDPhi from rfl]
    exact isLUB_L_dPhi_ellipse
  let z0 : E2 := !₂[1, 4 / 5]
  let x : E2 := c⁻¹ • z0
  have hz0_thick : z0 ∈ Metric.thickening (1 / 4) ellipseXStar := by
    obtain ⟨hseg0, _⟩ :=
      ellipsePhi_lower_bound_at_z0 (by norm_num) (by norm_num : (1 / 56 : ℝ) < 1 / 28)
    exact hseg0 (left_mem_segment ℝ z0 _)
  have hx_thick : x ∈ Metric.thickening ((1 / 4) / c) (scaledEllipseXStar c) := by
    rw [mem_thickening_scaledEllipseXStar_iff hc_pos, show c • x = z0 by
      dsimp [x]; exact smul_inv_smul₀ hc_pos.ne' z0]
    exact hz0_thick
  let η₀ : ℝ := (1 / 28) / c ^ 2
  have hη₀_pos : 0 < η₀ := by positivity
  refine ⟨scaledEllipseLoss c, scaledEllipsePhi c, scaledEllipseXStar c, (1 / 4) / c, 5 * c ^ 2,
    hnb, sb, hLUB, x, hx_thick, η₀, hη₀_pos, ?_⟩
  intro η hη v xPlus
  have ht_pos : 0 < c ^ 2 * η := mul_pos (sq_pos_of_pos hc_pos) hη.1
  have ht_lt : c ^ 2 * η < 1 / 28 := by
    have h := mul_lt_mul_of_pos_left hη.2 (sq_pos_of_pos hc_pos)
    rwa [show c ^ 2 * η₀ = 1 / 28 by dsimp [η₀]; field_simp [hc_pos.ne']] at h
  obtain ⟨hseg_z, hlow_z⟩ := ellipsePhi_lower_bound_at_z0 ht_pos ht_lt
  have hcx_eq : c • x = z0 := smul_inv_smul₀ hc_pos.ne' z0
  have hcxPlus_eq : c • xPlus = z0 - (c ^ 2 * η) • gradient ellipseLoss z0 := by
    dsimp [xPlus, v]
    rw [add_zero, smul_sub, hcx_eq, gradient_scaledEllipseLoss, hcx_eq, smul_smul, smul_smul]
    congr 2; ring
  have hseg_x : segment ℝ x xPlus ⊆ Metric.thickening ((1 / 4) / c) (scaledEllipseXStar c) := by
    intro w hw
    rw [mem_thickening_scaledEllipseXStar_iff hc_pos]
    rcases (segment_eq_image ℝ x xPlus) ▸ hw with ⟨s, hs, rfl⟩
    refine hseg_z ((segment_eq_image ℝ z0 _).symm ▸ ⟨s, hs, ?_⟩)
    rw [← hcx_eq, ← hcxPlus_eq, smul_add, smul_smul, smul_smul]; ring_nf; module
  have hnorm_Phi : (c ^ 3 / 72) * η ^ 2 ≤ ‖scaledEllipsePhi c xPlus - scaledEllipsePhi c x‖ := by
    have hdiff : scaledEllipsePhi c xPlus - scaledEllipsePhi c x =
        c⁻¹ • (ellipsePhi (c • xPlus) - ellipsePhi (c • x)) := by
      simp [scaledEllipsePhi, smul_sub]
    rw [hdiff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hc_pos.le), hcx_eq, hcxPlus_eq]
    calc (c ^ 3 / 72) * η ^ 2 = c⁻¹ * ((1 / 72 : ℝ) * (c ^ 2 * η) ^ 2) := by
          field_simp [hc_pos.ne']
      _ ≤ c⁻¹ * ‖ellipsePhi (z0 - (c ^ 2 * η) • gradient ellipseLoss z0) - ellipsePhi z0‖ :=
          mul_le_mul_of_nonneg_left hlow_z (inv_nonneg.mpr hc_pos.le)
  have hlhs_sq : (c ^ 6 / 5184) * η ^ 4 ≤ ‖scaledEllipsePhi c xPlus - scaledEllipsePhi c x‖ ^ 2 :=
    (pow_le_pow_left₀ (by positivity) hnorm_Phi 2).trans_eq' (by ring)
  have hz0_q : ellipseQ z0 = 57 / 25 := by simp [z0, ellipseQ_apply]; norm_num
  have hgrad_z0 : gradient ellipseLoss z0 = !₂[7 / 5, 56 / 25] := by
    rw [gradient_ellipseLoss, hz0_q]
    ext i; fin_cases i <;> simp [z0] <;> norm_num
  have hgrad_z0_sq : ‖gradient ellipseLoss z0‖ ^ 2 ≤ 7 := by
    rw [norm_sq_E2, hgrad_z0]; norm_num
  have hgrad_x_p4 : ‖gradient (scaledEllipseLoss c) x‖ ^ 4 ≤ 49 * c ^ 4 := by
    have hsq : ‖gradient (scaledEllipseLoss c) x‖ ^ 2 = c ^ 2 * ‖gradient ellipseLoss z0‖ ^ 2 := by
      rw [gradient_scaledEllipseLoss, hcx_eq, norm_smul, Real.norm_of_nonneg hc_pos.le, mul_pow]
    have h1 : ‖gradient (scaledEllipseLoss c) x‖ ^ 2 ≤ 7 * c ^ 2 := by nlinarith
    calc ‖gradient (scaledEllipseLoss c) x‖ ^ 4
        = (‖gradient (scaledEllipseLoss c) x‖ ^ 2) ^ 2 := by ring
      _ ≤ (7 * c ^ 2) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) h1 2
      _ = 49 * c ^ 4 := by ring
  have hrhs_lt : 3 * sb.boundDPhi ^ 2 * η ^ 4 * ‖gradient (scaledEllipseLoss c) x‖ ^ 4 <
      (c ^ 6 / 5184) * η ^ 4 := by
    have hbd_eq : sb.boundDPhi = ellipseLDPhi := rfl
    have h1 : 3 * ellipseLDPhi ^ 2 * η ^ 4 * (49 * c ^ 4) =
        147 * ellipseLDPhi ^ 2 * c ^ 4 * η ^ 4 := by ring
    have h2 : 3 * sb.boundDPhi ^ 2 * η ^ 4 * ‖gradient (scaledEllipseLoss c) x‖ ^ 4 ≤
        147 * ellipseLDPhi ^ 2 * c ^ 4 * η ^ 4 := by
      rw [hbd_eq, ← h1]
      exact mul_le_mul_of_nonneg_left hgrad_x_p4 (by positivity)
    have hgap : 147 * ellipseLDPhi ^ 2 < c ^ 2 / 5184 := by
      dsimp [c]
      nlinarith [sq_pos_of_pos (lt_of_lt_of_le zero_lt_one hL_ge1)]
    have hη4_pos : 0 < c ^ 4 * η ^ 4 := mul_pos (pow_pos hc_pos 4) (pow_pos hη.1 4)
    calc 3 * sb.boundDPhi ^ 2 * η ^ 4 * ‖gradient (scaledEllipseLoss c) x‖ ^ 4
        ≤ (147 * ellipseLDPhi ^ 2) * (c ^ 4 * η ^ 4) := by linarith
      _ < (c ^ 2 / 5184) * (c ^ 4 * η ^ 4) := mul_lt_mul_of_pos_right hgap hη4_pos
      _ = (c ^ 6 / 5184) * η ^ 4 := by ring
  refine ⟨inner_zero_left _, hseg_x, ?_⟩
  simp only [v, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    zero_add]
  linarith

end PhiDiffCounterexample

section AppendixCExponentCounterexample

/-- Counterexample recording the exponent sign typo in `Appendix C` (`main_ICML.tex:1122`),
where `O(ε³ · ε⁻¹ log(1 / ε))` is simplified to `O(ε⁻² log(1 / ε))`:
for `ε ∈ Ioo 0 (1 / 2)` the product equals `ε² log(1 / ε) < ε⁻² log(1 / ε)`, and for every
constant `C > 0` the negative-exponent bound `C ε⁻² log(1 / ε)` exceeds `√ε / 2` for
sufficiently small `ε > 0`. -/
theorem sam_gd_exponent_counterexample :
    (∀ ε ∈ Ioo (0 : ℝ) (1 / 2 : ℝ),
      ε ^ (3 : ℝ) * ε⁻¹ * Real.log (1 / ε) = ε ^ (2 : ℝ) * Real.log (1 / ε) ∧
      ε ^ (3 : ℝ) * ε⁻¹ * Real.log (1 / ε) < ε ^ (-2 : ℝ) * Real.log (1 / ε)) ∧
    ∀ C > (0 : ℝ), ∃ ε ∈ Ioo (0 : ℝ) (1 / 2 : ℝ),
      Real.sqrt ε / 2 < C * ε ^ (-2 : ℝ) * Real.log (1 / ε) := by
  refine ⟨fun ε hε ↦ ?_, fun C hC ↦ ?_⟩
  · have hε_pos : 0 < ε := hε.1
    have hlog_pos : 0 < Real.log (1 / ε) := by
      refine Real.log_pos ?_
      rw [one_div]
      exact (one_lt_inv₀ hε_pos).mpr (by linarith [hε.2])
    have hpow_eq : ε ^ (3 : ℝ) * ε⁻¹ = ε ^ (2 : ℝ) := by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
        show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      field_simp [hε_pos.ne']
    have hpow_lt : ε ^ (2 : ℝ) < ε ^ (-2 : ℝ) := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
        Real.rpow_neg hε_pos.le, Real.rpow_natCast]
      have h1 : ε ^ 2 < 1 := by nlinarith [hε.1, hε.2]
      have h2 : 1 < (ε ^ 2)⁻¹ := (one_lt_inv₀ (pow_pos hε_pos 2)).mpr h1
      linarith
    exact ⟨by rw [hpow_eq], mul_lt_mul_of_pos_right (hpow_eq.symm ▸ hpow_lt) hlog_pos⟩
  · let ε : ℝ := min (Real.exp (-1)) (C / 2)
    have hexp_pos : 0 < Real.exp (-1) := Real.exp_pos (-1)
    have hε_pos : 0 < ε := lt_min hexp_pos (by positivity)
    have hε_le_exp : ε ≤ Real.exp (-1) := min_le_left _ _
    have h2_lt_exp : (2 : ℝ) < Real.exp 1 := by
      linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
    have hexp_lt2 : Real.exp (-1) < 1 / 2 := by
      rw [Real.exp_neg, inv_eq_one_div]
      exact div_lt_div_of_pos_left zero_lt_one (by norm_num) h2_lt_exp
    have hε_lt2 : ε < 1 / 2 := hε_le_exp.trans_lt hexp_lt2
    have hε_leC : ε ≤ C / 2 := min_le_right _ _
    have hlog_ge : 1 ≤ Real.log (1 / ε) := by
      have hexp : Real.exp 1 ≤ 1 / ε := by
        rw [one_div, le_inv_comm₀ (Real.exp_pos 1) hε_pos, ← Real.exp_neg]
        exact hε_le_exp
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hexp
    have hsqrt_le1 : Real.sqrt ε ≤ 1 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
    have hε_neg2 : ε ^ (-2 : ℝ) = (ε ^ 2)⁻¹ := by
      rw [Real.rpow_neg hε_pos.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hC_inv : 1 < C * (ε ^ 2)⁻¹ := by
      have hε_sq_lt : ε ^ 2 < ε := by nlinarith
      have hεC_lt : ε ^ 2 < C := by linarith
      rwa [lt_mul_inv_iff₀ (pow_pos hε_pos 2), one_mul]
    refine ⟨ε, ⟨hε_pos, hε_lt2⟩, ?_⟩
    rw [hε_neg2]
    have hmul : C * (ε ^ 2)⁻¹ * 1 ≤ C * (ε ^ 2)⁻¹ * Real.log (1 / ε) :=
      mul_le_mul_of_nonneg_left hlog_ge (by positivity)
    linarith

end AppendixCExponentCounterexample

end Papers.arxiv_2305_15659
