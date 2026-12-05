module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dean Muir, Kenneth Duru, Matthew Hole,
   Stuart Hudson, "A provably stable numerical method for the anisotropic diffusion equation in
   confined magnetic fields", arXiv:2306.00423 (v4), https://arxiv.org/abs/2306.00423. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_00423.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod

/-!
# 2D Energy Well-Posedness and Continuous Field-Line Tracing Operator

Formalization of the 2D continuous energy estimate (Appendix D, `main.tex` `lines 1741–1770`)
and §3.3.1 continuous field-line tracing operator (`main.tex` `lines 443–457`) from
`arXiv:2306.00423v4` under standard Lean axioms.

## Main definitions

- `contParaAvg`, `contParaOp`: continuous field-line tracing averaging and penalty operators.

## Main results

- `contL2NormSq_nonneg`, `contL2Inner_laplacian_eq`, `contL2Inner_laplacian_nonpos`,
  `hasDerivAt_contL2NormSq`: 2D $L^2(\Omega)$ inner-product, integration-by-parts, and Leibniz
  differentiation identities.
- `theo_well_posedness_appendixD`, `exists_wellPosedness_appendixD_solution`: 2D $L^2(\Omega)$
  energy estimate (Appendix D) and non-vacuity witness with nontrivial $\mathcal{P}_\parallel$.
- `contParaAvg_eq_self_of_invariant`, `contParaOp_eq_zero_of_ode_invariant`: §3.3.1 field-line
  invariance of $\mathcal{P}_\parallel$.
- `contL2Inner_sq_le`, `contL2Inner_le_norm_mul_norm`, `contL2Inner_contParaOp_nonpos`: 2D
  $L^2(\Omega)$ Cauchy–Schwarz inequalities and $L^2$-dissipativity of $\mathcal{P}_\parallel$.

## References

- `main.tex` (Appendix D `lines 1741–1770` and §3.3.1
  `lines 443–457`).
-/

public section

namespace Papers.arxiv_2306_00423

open MeasureTheory Set
open scoped Topology Interval

section IntegralHelpers

private lemma continuousOn_intervalIntegral_of_compact
    {X : Type*} [TopologicalSpace X] [FirstCountableTopology X] {K : Set X} (hK : IsCompact K)
    {a b : ℝ} {F : X → ℝ → ℝ} (hF : ContinuousOn (Function.uncurry F) (K ×ˢ uIcc a b)) :
    ContinuousOn (fun x ↦ ∫ y in a..b, F x y) K := fun x₀ hx₀ ↦ by
  rcases ((hK.prod isCompact_uIcc).image_of_continuousOn hF.norm).bddAbove with ⟨M, hM⟩
  exact intervalIntegral.continuousWithinAt_of_dominated_interval (bound := fun _ ↦ M)
    (Filter.eventually_of_mem self_mem_nhdsWithin fun _ hx ↦ ((hF.comp
      (continuous_const.prodMk continuous_id).continuousOn fun _ hy ↦ ⟨hx, hy⟩).mono
      uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc)
    (Filter.eventually_of_mem self_mem_nhdsWithin fun x hx ↦ Filter.Eventually.of_forall
      fun y hy ↦ hM ⟨(x, y), ⟨hx, uIoc_subset_uIcc hy⟩, rfl⟩) intervalIntegrable_const
    (Filter.Eventually.of_forall fun _ hy ↦ hF.comp (continuous_id.prodMk
      continuous_const).continuousOn (fun _ hx ↦ ⟨hx, uIoc_subset_uIcc hy⟩) x₀ hx₀)

private lemma intervalIntegral_swap_of_continuousOn {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    {F : ℝ → ℝ → ℝ} (hF : ContinuousOn (Function.uncurry F) (Icc a b ×ˢ Icc c d)) :
    ∫ x in a..b, ∫ y in c..d, F x y = ∫ y in c..d, ∫ x in a..b, F x y :=
  MeasureTheory.intervalIntegral_intervalIntegral_swap
    ((hF.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono (uIoc_subset_uIcc.trans (uIcc_of_le hab).subset)
        (uIoc_subset_uIcc.trans (uIcc_of_le hcd).subset)))

private lemma integral_mul_deriv_eq_of_bc {a b : ℝ} (hab : a ≤ b) {u u' q q' : ℝ → ℝ}
    (hu'c : ContinuousOn u' (Icc a b)) (hq'c : ContinuousOn q' (Icc a b))
    (hu : ∀ x ∈ Icc a b, HasDerivAt u (u' x) x) (hq : ∀ x ∈ Icc a b, HasDerivAt q (q' x) x)
    (hbc : u b * q b - u a * q a = 0) :
    ∫ x in a..b, u x * q' x = - ∫ x in a..b, u' x * q x := by
  rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun _ hx ↦ hu _ (uIcc_of_le hab ▸ hx)) (fun _ hx ↦ hq _ (uIcc_of_le hab ▸ hx))
    (ContinuousOn.intervalIntegrable (uIcc_of_le hab ▸ hu'c))
    (ContinuousOn.intervalIntegrable (uIcc_of_le hab ▸ hq'c)), hbc, zero_sub]

private lemma hasDerivAt_integral_of_compact_dom {a b c d t₀ : ℝ} (hab : a ≤ b) (ht₀ : t₀ ∈ Ioo c d)
    {F F' : ℝ → ℝ → ℝ} (hF : ContinuousOn (fun p : ℝ × ℝ ↦ F p.1 p.2) (Icc c d ×ˢ Icc a b))
    (hF' : ContinuousOn (fun p : ℝ × ℝ ↦ F' p.1 p.2) (Icc c d ×ˢ Icc a b))
    (M : ℝ) (hM : ∀ x ∈ Icc a b, ∀ t ∈ Icc c d, ‖F' t x‖ ≤ M)
    (hderiv : ∀ x ∈ Icc a b, ∀ t ∈ Ioo c d, HasDerivAt (fun s ↦ F s x) (F' t x) t) :
    HasDerivAt (fun s ↦ ∫ x in a..b, F s x) (∫ x in a..b, F' t₀ x) t₀ := by
  have hsub : Ι a b ⊆ Icc a b := uIoc_subset_uIcc.trans (uIcc_of_le hab).subset
  have hslice : ∀ t ∈ Icc c d, ContinuousOn (F t) (Icc a b) := fun _ ht ↦
    hF.comp (continuous_const.prodMk continuous_id).continuousOn fun _ hx ↦ ⟨ht, hx⟩
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (x₀ := t₀) (s := Ioo c d) (bound := fun _ ↦ M) (Ioo_mem_nhds ht₀.1 ht₀.2)
    (Filter.eventually_of_mem (Ioo_mem_nhds ht₀.1 ht₀.2) fun _ ht ↦
      ((hslice _ (Ioo_subset_Icc_self ht)).mono hsub).aestronglyMeasurable measurableSet_uIoc)
    (ContinuousOn.intervalIntegrable (uIcc_of_le hab ▸ hslice t₀ (Ioo_subset_Icc_self ht₀)))
    (((hF'.comp (continuous_const.prodMk continuous_id).continuousOn fun _ hx ↦
      ⟨Ioo_subset_Icc_self ht₀, hx⟩).mono hsub).aestronglyMeasurable measurableSet_uIoc)
    (Filter.Eventually.of_forall fun _ hx _ ht ↦ hM _ (hsub hx) _ (Ioo_subset_Icc_self ht))
    intervalIntegrable_const (Filter.Eventually.of_forall fun _ hx _ ht ↦
      hderiv _ (hsub hx) _ ht)).2

end IntegralHelpers

/-! ### Continuous 2D Energy Estimate (`theo:well-posedness`, Appendix D) -/

section WellPosedness2D

/-- Nonnegativity of `contL2NormSq xL xR yL yR u` whenever `xL ≤ xR` and `yL ≤ yR`. -/
theorem contL2NormSq_nonneg {xL xR yL yR : ℝ} (hx : xL ≤ xR) (hy : yL ≤ yR) (u : ℝ → ℝ → ℝ) :
    0 ≤ contL2NormSq xL xR yL yR u := by
  rw [contL2NormSq_def, contL2Inner_def]; exact intervalIntegral.integral_nonneg hx
    fun _ _ ↦ intervalIntegral.integral_nonneg hy fun _ _ ↦ mul_self_nonneg _

private lemma contL2Inner_add_right {xL xR yL yR : ℝ} (hx : xL ≤ xR) (hy : yL ≤ yR)
    {u v w : ℝ → ℝ → ℝ} (hu : ContinuousOn (Function.uncurry u) (Icc xL xR ×ˢ Icc yL yR))
    (hv : ContinuousOn (Function.uncurry v) (Icc xL xR ×ˢ Icc yL yR))
    (hw : ContinuousOn (Function.uncurry w) (Icc xL xR ×ˢ Icc yL yR)) :
    contL2Inner xL xR yL yR u (fun x y ↦ v x y + w x y) =
      contL2Inner xL xR yL yR u v + contL2Inner xL xR yL yR u w := by
  simp only [contL2Inner_def]
  have hiy : ∀ x ∈ Icc xL xR, ∀ g, ContinuousOn (Function.uncurry g) (Icc xL xR ×ˢ Icc yL yR) →
      IntervalIntegrable (fun y ↦ u x y * g x y) volume yL yR := fun x hxI g hg ↦
    ContinuousOn.intervalIntegrable (uIcc_of_le hy ▸ (hu.mul hg).comp
      (continuous_const.prodMk continuous_id).continuousOn fun _ hyI ↦ ⟨hxI, hyI⟩)
  have h_x : ∀ x ∈ uIcc xL xR,
      (∫ y in yL..yR, u x y * (v x y + w x y)) =
        (∫ y in yL..yR, u x y * v x y) + (∫ y in yL..yR, u x y * w x y) := fun x hx_m ↦ by
    simp_rw [mul_add]
    exact intervalIntegral.integral_add
      (hiy x (uIcc_of_le hx ▸ hx_m) v hv) (hiy x (uIcc_of_le hx ▸ hx_m) w hw)
  rw [intervalIntegral.integral_congr h_x]
  have hint : ∀ g, ContinuousOn (Function.uncurry g) (Icc xL xR ×ˢ Icc yL yR) →
      IntervalIntegrable (fun x ↦ ∫ y in yL..yR, u x y * g x y) volume xL xR := fun g hg ↦
    ContinuousOn.intervalIntegrable (uIcc_of_le hx ▸ continuousOn_intervalIntegral_of_compact
      isCompact_Icc (uIcc_of_le hy ▸ hu.mul hg))
  exact intervalIntegral.integral_add (hint v hv) (hint w hw)

private lemma contL2Inner_const_mul_right (c : ℝ) (xL xR yL yR : ℝ) (u v : ℝ → ℝ → ℝ) :
    contL2Inner xL xR yL yR u (fun x y ↦ c * v x y) = c * contL2Inner xL xR yL yR u v := by
  simp only [contL2Inner_def]; simp_rw [mul_left_comm, intervalIntegral.integral_const_mul]

private lemma contL2Inner_symm (xL xR yL yR : ℝ) (u v : ℝ → ℝ → ℝ) :
    contL2Inner xL xR yL yR u v = contL2Inner xL xR yL yR v u := by
  simp only [contL2Inner_def]; exact intervalIntegral.integral_congr fun _ _ ↦
    intervalIntegral.integral_congr fun _ _ ↦ mul_comm _ _

/-- 2D integration-by-parts identity on $\Omega = [x_L, x_R] \times [y_L, y_R]$ under homogeneous
Dirichlet-$x$ and periodic-$y$ boundary conditions. -/
theorem contL2Inner_laplacian_eq {xL xR yL yR : ℝ} (hx : xL ≤ xR) (hy : yL ≤ yR)
    {u ux uy uxx uyy : ℝ → ℝ → ℝ}
    (hcu : ContinuousOn (Function.uncurry u) (Icc xL xR ×ˢ Icc yL yR))
    (hcux : ContinuousOn (Function.uncurry ux) (Icc xL xR ×ˢ Icc yL yR))
    (hcuy : ContinuousOn (Function.uncurry uy) (Icc xL xR ×ˢ Icc yL yR))
    (hcuxx : ContinuousOn (Function.uncurry uxx) (Icc xL xR ×ˢ Icc yL yR))
    (hcuyy : ContinuousOn (Function.uncurry uyy) (Icc xL xR ×ˢ Icc yL yR))
    (hux : ∀ x ∈ Icc xL xR, ∀ y ∈ Icc yL yR, HasDerivAt (fun s ↦ u s y) (ux x y) x)
    (huxx : ∀ x ∈ Icc xL xR, ∀ y ∈ Icc yL yR, HasDerivAt (fun s ↦ ux s y) (uxx x y) x)
    (huy : ∀ x ∈ Icc xL xR, ∀ y ∈ Icc yL yR, HasDerivAt (fun s ↦ u x s) (uy x y) y)
    (huyy : ∀ x ∈ Icc xL xR, ∀ y ∈ Icc yL yR, HasDerivAt (fun s ↦ uy x s) (uyy x y) y)
    (hDir : ∀ y ∈ Icc yL yR, u xL y = 0 ∧ u xR y = 0)
    (hPer : ∀ x ∈ Icc xL xR, u x yL = u x yR ∧ uy x yL = uy x yR) :
    contL2Inner xL xR yL yR u (fun x y ↦ uxx x y + uyy x y) =
      -(contL2NormSq xL xR yL yR ux + contL2NormSq xL xR yL yR uy) := by
  rw [contL2Inner_add_right hx hy hcu hcuxx hcuyy]
  have hibp_x : contL2Inner xL xR yL yR u uxx = -contL2NormSq xL xR yL yR ux := by
    rw [contL2Inner_def,
      intervalIntegral_swap_of_continuousOn hx hy (F := fun x y ↦ u x y * uxx x y)
        ((hcu.mul hcuxx).congr fun _ _ ↦ rfl),
      contL2NormSq_def, contL2Inner_def,
      intervalIntegral_swap_of_continuousOn hx hy (F := fun x y ↦ ux x y * ux x y)
        ((hcux.mul hcux).congr fun _ _ ↦ rfl),
      ← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun y hy_m ↦ integral_mul_deriv_eq_of_bc hx
      (hcux.comp (continuous_id.prodMk continuous_const).continuousOn fun _ h ↦
        ⟨h, uIcc_of_le hy ▸ hy_m⟩) (hcuxx.comp (continuous_id.prodMk continuous_const).continuousOn
        fun _ h ↦ ⟨h, uIcc_of_le hy ▸ hy_m⟩) (fun _ hxI ↦ hux _ hxI y (uIcc_of_le hy ▸ hy_m))
      (fun _ hxI ↦ huxx _ hxI y (uIcc_of_le hy ▸ hy_m))
      (by rw [(hDir y (uIcc_of_le hy ▸ hy_m)).1, (hDir y (uIcc_of_le hy ▸ hy_m)).2]; ring)
  have hibp_y : contL2Inner xL xR yL yR u uyy = -contL2NormSq xL xR yL yR uy := by
    rw [contL2Inner_def, contL2NormSq_def, contL2Inner_def, ← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun x hx_m ↦ integral_mul_deriv_eq_of_bc hy
      (hcuy.comp (continuous_const.prodMk continuous_id).continuousOn fun _ h ↦
        ⟨uIcc_of_le hx ▸ hx_m, h⟩) (hcuyy.comp (continuous_const.prodMk continuous_id).continuousOn
        fun _ h ↦ ⟨uIcc_of_le hx ▸ hx_m, h⟩) (fun _ hyI ↦ huy x (uIcc_of_le hx ▸ hx_m) _ hyI)
      (fun _ hyI ↦ huyy x (uIcc_of_le hx ▸ hx_m) _ hyI)
      (by rw [(hPer x (uIcc_of_le hx ▸ hx_m)).1, (hPer x (uIcc_of_le hx ▸ hx_m)).2]; ring)
  rw [hibp_x, hibp_y]; ring

/-- Nonpositivity of the integrated Laplacian inner product under homogeneous Dirichlet-$x$
and periodic-$y$ boundary conditions. -/
theorem contL2Inner_laplacian_nonpos {xL xR yL yR : ℝ} (hx : xL ≤ xR) (hy : yL ≤ yR)
    {u ux uy uxx uyy : ℝ → ℝ → ℝ}
    (hcu : ContinuousOn (Function.uncurry u) (Icc xL xR ×ˢ Icc yL yR))
    (hcux : ContinuousOn (Function.uncurry ux) (Icc xL xR ×ˢ Icc yL yR))
    (hcuy : ContinuousOn (Function.uncurry uy) (Icc xL xR ×ˢ Icc yL yR))
    (hcuxx : ContinuousOn (Function.uncurry uxx) (Icc xL xR ×ˢ Icc yL yR))
    (hcuyy : ContinuousOn (Function.uncurry uyy) (Icc xL xR ×ˢ Icc yL yR))
    (hux : ∀ x ∈ Icc xL xR, ∀ y ∈ Icc yL yR, HasDerivAt (fun s ↦ u s y) (ux x y) x)
    (huxx : ∀ x ∈ Icc xL xR, ∀ y ∈ Icc yL yR, HasDerivAt (fun s ↦ ux s y) (uxx x y) x)
    (huy : ∀ x ∈ Icc xL xR, ∀ y ∈ Icc yL yR, HasDerivAt (fun s ↦ u x s) (uy x y) y)
    (huyy : ∀ x ∈ Icc xL xR, ∀ y ∈ Icc yL yR, HasDerivAt (fun s ↦ uy x s) (uyy x y) y)
    (hDir : ∀ y ∈ Icc yL yR, u xL y = 0 ∧ u xR y = 0)
    (hPer : ∀ x ∈ Icc xL xR, u x yL = u x yR ∧ uy x yL = uy x yR) :
    contL2Inner xL xR yL yR u (fun x y ↦ uxx x y + uyy x y) ≤ 0 := by
  rw [contL2Inner_laplacian_eq hx hy hcu hcux hcuy hcuxx hcuyy hux huxx huy huyy hDir hPer]
  linarith [contL2NormSq_nonneg hx hy ux, contL2NormSq_nonneg hx hy uy]

/-- Leibniz differentiation under the 2D integral for the squared $L^2(\Omega)$ norm:
$\frac{d}{dt} \|u(\cdot, \cdot, t)\|_{L^2(\Omega)}^2 =
2 \int_\Omega u(x, y, t) \partial_t u(x, y, t)\,dy\,dx$. -/
theorem hasDerivAt_contL2NormSq {xL xR yL yR a b t₀ : ℝ} (hx : xL ≤ xR) (hy : yL ≤ yR)
    (ht₀ : t₀ ∈ Ioo a b) {u ut : ℝ → ℝ → ℝ → ℝ}
    (hcont_u : ContinuousOn (fun p ↦ u p.1 p.2.1 p.2.2) (Icc xL xR ×ˢ Icc yL yR ×ˢ Icc a b))
    (hcont_ut : ContinuousOn (fun p ↦ ut p.1 p.2.1 p.2.2) (Icc xL xR ×ˢ Icc yL yR ×ˢ Icc a b))
    (hut : ∀ x ∈ Icc xL xR, ∀ y ∈ Icc yL yR, ∀ t ∈ Ioo a b,
      HasDerivAt (fun s ↦ u x y s) (ut x y t) t) :
    HasDerivAt (fun s ↦ contL2NormSq xL xR yL yR (fun x y ↦ u x y s))
      (2 * contL2Inner xL xR yL yR (fun x y ↦ u x y t₀) (fun x y ↦ ut x y t₀)) t₀ := by
  have hcp : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ 2 * u p.1 p.2.1 p.2.2 * ut p.1 p.2.1 p.2.2)
      (Icc xL xR ×ˢ Icc yL yR ×ˢ Icc a b) := (continuousOn_const.mul hcont_u).mul hcont_ut
  rcases ((isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).image_of_continuousOn
    hcp.norm).bddAbove with ⟨M, hM⟩
  let F : ℝ → ℝ → ℝ := fun t x ↦ ∫ y in yL..yR, u x y t * u x y t
  let F' : ℝ → ℝ → ℝ := fun t x ↦ ∫ y in yL..yR, 2 * u x y t * ut x y t
  have hF_c : ∀ {g : ℝ × ℝ × ℝ → ℝ}, ContinuousOn g (Icc xL xR ×ˢ Icc yL yR ×ˢ Icc a b) →
      ContinuousOn (fun p : ℝ × ℝ ↦ ∫ y in yL..yR, g (p.2, y, p.1)) (Icc a b ×ˢ Icc xL xR) :=
    fun hg ↦ continuousOn_intervalIntegral_of_compact (isCompact_Icc.prod isCompact_Icc)
      (uIcc_of_le hy ▸ hg.comp ((continuous_snd.comp continuous_fst).prodMk
        (continuous_snd.prodMk (continuous_fst.comp continuous_fst))).continuousOn
        fun _ hp ↦ ⟨hp.1.2, hp.2, hp.1.1⟩)
  have houter := hasDerivAt_integral_of_compact_dom (F := F) (F' := F') hx ht₀
    (hF_c (hcont_u.mul hcont_u)) (hF_c hcp) (M * |yR - yL|)
    (fun x hxI t htI ↦ (intervalIntegral.norm_integral_le_of_norm_le_const fun y hyI ↦ hM
      ⟨(x, y, t), ⟨hxI, (uIoc_subset_uIcc.trans (uIcc_of_le hy).subset) hyI, htI⟩, rfl⟩
      ).trans_eq (by ring))
    (fun x hxI t htI ↦ by
      have hmap2 : ContinuousOn (fun p : ℝ × ℝ ↦ (x, p.2, p.1)) (Icc a b ×ˢ Icc yL yR) :=
        (continuous_const.prodMk (continuous_snd.prodMk continuous_fst)).continuousOn
      exact hasDerivAt_integral_of_compact_dom hy htI
        ((hcont_u.mul hcont_u).comp hmap2 fun p hp ↦ ⟨hxI, hp.2, hp.1⟩)
        (hcp.comp hmap2 fun p hp ↦ ⟨hxI, hp.2, hp.1⟩)
        M (fun y hyI s hsI ↦ hM ⟨(x, y, s), ⟨hxI, hyI, hsI⟩, rfl⟩) fun y hyI s hsI ↦ by
          convert (hut x hxI y hyI s hsI).mul (hut x hxI y hyI s hsI) using 1; ring)
  have h_val : ∫ x in xL..xR, F' t₀ x =
      2 * contL2Inner xL xR yL yR (fun x y ↦ u x y t₀) (fun x y ↦ ut x y t₀) := by
    simp only [contL2Inner_def, F', mul_assoc, intervalIntegral.integral_const_mul]
  simpa only [contL2NormSq_def, contL2Inner_def, F] using houter.congr_deriv h_val

private lemma continuousOn_contL2NormSq {xL xR yL yR T : ℝ} (hx : xL ≤ xR) (hy : yL ≤ yR)
    {u : ℝ → ℝ → ℝ → ℝ}
    (hcont_u : ContinuousOn (fun p ↦ u p.1 p.2.1 p.2.2) (Icc xL xR ×ˢ Icc yL yR ×ˢ Icc 0 T)) :
    ContinuousOn (fun s ↦ contL2NormSq xL xR yL yR (fun x y ↦ u x y s)) (Icc 0 T) := by
  have hxy : ContinuousOn (fun p : ℝ × ℝ ↦ ∫ y in yL..yR, u p.1 y p.2 * u p.1 y p.2)
      (Icc xL xR ×ˢ Icc 0 T) :=
    continuousOn_intervalIntegral_of_compact (isCompact_Icc.prod isCompact_Icc)
      (uIcc_of_le hy ▸ (hcont_u.mul hcont_u).comp ((continuous_fst.comp continuous_fst).prodMk
        (continuous_snd.prodMk (continuous_snd.comp continuous_fst))).continuousOn
        fun _ hp ↦ ⟨hp.1.1, hp.2, hp.1.2⟩)
  simp_rw [contL2NormSq_def, contL2Inner_def]
  exact continuousOn_intervalIntegral_of_compact (isCompact_Icc (a := 0) (b := T))
    (uIcc_of_le hx ▸ hxy.comp (continuous_snd.prodMk continuous_fst).continuousOn
      fun _ hp ↦ ⟨hp.2, hp.1⟩)

/-- Continuous 2D $L^2(\Omega)$ well-posedness / energy estimate (Appendix D, `main.tex:1741–1770`)
on $\Omega = [x_L, x_R] \times [y_L, y_R]$ under homogeneous Dirichlet-$x$, periodic-$y$ BCs,
and dissipative parallel operator $\mathcal{P}_\parallel$. -/
theorem theo_well_posedness_appendixD {xL xR yL yR κPerp : ℝ} (hx : xL ≤ xR) (hy : yL ≤ yR)
    (hκ : 0 ≤ κPerp) (Ppara PparaAdj : (ℝ → ℝ → ℝ) → (ℝ → ℝ → ℝ))
    (u ut ux uy uxx uyy : ℝ → ℝ → ℝ → ℝ) (f : ℝ → ℝ → ℝ)
    (hcont_u : ContinuousOn (fun p ↦ u p.1 p.2.1 p.2.2) (Icc xL xR ×ˢ Icc yL yR ×ˢ Ici 0))
    (hcont_ut : ContinuousOn (fun p ↦ ut p.1 p.2.1 p.2.2) (Icc xL xR ×ˢ Icc yL yR ×ˢ Ici 0))
    (hcont_ux : ContinuousOn (fun p ↦ ux p.1 p.2.1 p.2.2) (Icc xL xR ×ˢ Icc yL yR ×ˢ Ici 0))
    (hcont_uy : ContinuousOn (fun p ↦ uy p.1 p.2.1 p.2.2) (Icc xL xR ×ˢ Icc yL yR ×ˢ Ici 0))
    (hcont_uxx : ContinuousOn (fun p ↦ uxx p.1 p.2.1 p.2.2) (Icc xL xR ×ˢ Icc yL yR ×ˢ Ici 0))
    (hcont_uyy : ContinuousOn (fun p ↦ uyy p.1 p.2.1 p.2.2) (Icc xL xR ×ˢ Icc yL yR ×ˢ Ici 0))
    (hut : ∀ x ∈ Icc xL xR, ∀ y ∈ Icc yL yR, ∀ t > 0, HasDerivAt (fun s ↦ u x y s) (ut x y t) t)
    (hux : ∀ x ∈ Icc xL xR, ∀ y ∈ Icc yL yR, ∀ t > 0, HasDerivAt (fun s ↦ u s y t) (ux x y t) x)
    (huxx : ∀ x ∈ Icc xL xR, ∀ y ∈ Icc yL yR, ∀ t > 0, HasDerivAt (fun s ↦ ux s y t) (uxx x y t) x)
    (huy : ∀ x ∈ Icc xL xR, ∀ y ∈ Icc yL yR, ∀ t > 0, HasDerivAt (fun s ↦ u x s t) (uy x y t) y)
    (huyy : ∀ x ∈ Icc xL xR, ∀ y ∈ Icc yL yR, ∀ t > 0, HasDerivAt (fun s ↦ uy x s t) (uyy x y t) y)
    (hpde : ∀ x ∈ Icc xL xR, ∀ y ∈ Icc yL yR, ∀ t > 0,
      ut x y t = κPerp * (uxx x y t + uyy x y t) + Ppara (fun a b ↦ u a b t) x y)
    (hic : ∀ x ∈ Icc xL xR, ∀ y ∈ Icc yL yR, u x y 0 = f x y)
    (hDir : ∀ y ∈ Icc yL yR, ∀ t > 0, u xL y t = 0 ∧ u xR y t = 0)
    (hPer : ∀ x ∈ Icc xL xR, ∀ t > 0, u x yL t = u x yR t ∧ uy x yL t = uy x yR t)
    (hPparaAdj_cont : ∀ t > 0,
      ContinuousOn (fun p : ℝ × ℝ ↦ PparaAdj (fun a b ↦ u a b t) p.1 p.2)
        (Icc xL xR ×ˢ Icc yL yR))
    (hAdj : ∀ t > 0,
      contL2Inner xL xR yL yR (fun x y ↦ u x y t) (Ppara (fun a b ↦ u a b t)) =
        contL2Inner xL xR yL yR (PparaAdj (fun a b ↦ u a b t)) (fun x y ↦ u x y t))
    (hDiss : ∀ t > 0, contL2Inner xL xR yL yR (fun x y ↦ u x y t)
      (fun x y ↦ Ppara (fun a b ↦ u a b t) x y + PparaAdj (fun a b ↦ u a b t) x y) ≤ 0) :
    (∀ t > 0,
      HasDerivAt (fun s ↦ contL2NormSq xL xR yL yR (fun x y ↦ u x y s))
        (-2 * κPerp * (contL2NormSq xL xR yL yR (fun x y ↦ ux x y t) +
          contL2NormSq xL xR yL yR (fun x y ↦ uy x y t)) +
          contL2Inner xL xR yL yR (fun x y ↦ u x y t)
            (fun x y ↦ Ppara (fun a b ↦ u a b t) x y + PparaAdj (fun a b ↦ u a b t) x y)) t ∧
        -2 * κPerp * (contL2NormSq xL xR yL yR (fun x y ↦ ux x y t) +
          contL2NormSq xL xR yL yR (fun x y ↦ uy x y t)) +
          contL2Inner xL xR yL yR (fun x y ↦ u x y t)
            (fun x y ↦ Ppara (fun a b ↦ u a b t) x y + PparaAdj (fun a b ↦ u a b t) x y) ≤ 0) ∧
      (∀ t ≥ 0, contL2Norm xL xR yL yR (fun x y ↦ u x y t) ≤ contL2Norm xL xR yL yR f) := by
  let rhs (t : ℝ) : ℝ := -2 * κPerp * (contL2NormSq xL xR yL yR (fun x y ↦ ux x y t) +
    contL2NormSq xL xR yL yR (fun x y ↦ uy x y t)) + contL2Inner xL xR yL yR (fun x y ↦ u x y t)
    (fun x y ↦ Ppara (fun a b ↦ u a b t) x y + PparaAdj (fun a b ↦ u a b t) x y)
  have hderiv_all : ∀ t > (0 : ℝ),
      HasDerivAt (fun s ↦ contL2NormSq xL xR yL yR (fun x y ↦ u x y s)) (rhs t) t ∧
        rhs t ≤ 0 := fun t ht ↦ by
    have hsub : Icc xL xR ×ˢ Icc yL yR ×ˢ Icc (t / 2) (t + 1) ⊆ Icc xL xR ×ˢ Icc yL yR ×ˢ Ici 0 :=
      Set.prod_mono Subset.rfl (Set.prod_mono Subset.rfl fun _ hs ↦ le_trans (by linarith) hs.1)
    have hleib := hasDerivAt_contL2NormSq hx hy (a := t / 2) (b := t + 1) (t₀ := t)
      ⟨by linarith, by linarith⟩ (hcont_u.mono hsub) (hcont_ut.mono hsub)
      fun x hxI y hyI s hs ↦ hut x hxI y hyI s (lt_trans (by linarith) hs.1)
    have hslice : ∀ {g : ℝ → ℝ → ℝ → ℝ},
        ContinuousOn (fun p ↦ g p.1 p.2.1 p.2.2) (Icc xL xR ×ˢ Icc yL yR ×ˢ Ici 0) →
        ContinuousOn (Function.uncurry (fun x y ↦ g x y t)) (Icc xL xR ×ˢ Icc yL yR) :=
      fun hg ↦ hg.comp (continuous_fst.prodMk (continuous_snd.prodMk
        continuous_const)).continuousOn fun _ hp ↦ ⟨hp.1, hp.2, ht.le⟩
    have hcu := hslice hcont_u
    have hcK : ContinuousOn (Function.uncurry (fun x y ↦ κPerp * (uxx x y t + uyy x y t)))
        (Icc xL xR ×ˢ Icc yL yR) :=
      continuousOn_const.mul ((hslice hcont_uxx).add (hslice hcont_uyy))
    have hcP : ContinuousOn (Function.uncurry (Ppara (fun a b ↦ u a b t)))
        (Icc xL xR ×ˢ Icc yL yR) := ((hslice hcont_ut).sub hcK).congr fun p hp ↦ by
      simp only [Function.uncurry_def, Pi.sub_apply]; rw [hpde p.1 hp.1 p.2 hp.2 t ht]; ring
    have hibp := contL2Inner_laplacian_eq hx hy hcu (hslice hcont_ux) (hslice hcont_uy)
      (hslice hcont_uxx) (hslice hcont_uyy) (fun _ hxI _ hyI ↦ hux _ hxI _ hyI t ht)
      (fun _ hxI _ hyI ↦ huxx _ hxI _ hyI t ht) (fun _ hxI _ hyI ↦ huy _ hxI _ hyI t ht)
      (fun _ hxI _ hyI ↦ huyy _ hxI _ hyI t ht)
      (fun _ hyI ↦ hDir _ hyI t ht) (fun _ hxI ↦ hPer _ hxI t ht)
    have h_rhs : 2 * contL2Inner xL xR yL yR (fun x y ↦ u x y t) (fun x y ↦ ut x y t) = rhs t := by
      rw [show contL2Inner xL xR yL yR (fun x y ↦ u x y t) (fun x y ↦ ut x y t) =
          contL2Inner xL xR yL yR (fun x y ↦ u x y t)
            (fun x y ↦ κPerp * (uxx x y t + uyy x y t) + Ppara (fun a b ↦ u a b t) x y) from (by
          simp only [contL2Inner_def]; exact intervalIntegral.integral_congr fun x hx_m ↦
            intervalIntegral.integral_congr fun y hy_m ↦
              by rw [hpde x (uIcc_of_le hx ▸ hx_m) y (uIcc_of_le hy ▸ hy_m) t ht]),
        contL2Inner_add_right hx hy hcu hcK hcP, contL2Inner_const_mul_right, mul_add, hibp,
        ← mul_assoc, show 2 * contL2Inner xL xR yL yR (fun x y ↦ u x y t)
          (Ppara (fun a b ↦ u a b t)) = contL2Inner xL xR yL yR (fun x y ↦ u x y t)
          (fun x y ↦ Ppara (fun a b ↦ u a b t) x y + PparaAdj (fun a b ↦ u a b t) x y) from (by
            rw [contL2Inner_add_right hx hy hcu hcP (hPparaAdj_cont t ht), hAdj t ht,
              contL2Inner_symm xL xR yL yR (PparaAdj _) _]; ring)]
      dsimp only [rhs]; ring
    exact ⟨h_rhs ▸ hleib, by dsimp only [rhs]; linarith [mul_nonneg hκ (add_nonneg
      (contL2NormSq_nonneg hx hy (fun x y ↦ ux x y t))
      (contL2NormSq_nonneg hx hy (fun x y ↦ uy x y t))), hDiss t ht]⟩
  refine ⟨hderiv_all, fun t ht ↦ ?_⟩
  rw [contL2Norm_def, contL2Norm_def]; refine Real.sqrt_le_sqrt ?_
  rw [← show contL2NormSq xL xR yL yR (fun x y ↦ u x y 0) = contL2NormSq xL xR yL yR f from (by
    simp only [contL2NormSq_def, contL2Inner_def]; exact intervalIntegral.integral_congr
      fun x hx_m ↦ intervalIntegral.integral_congr fun y hy_m ↦
        by rw [hic x (uIcc_of_le hx ▸ hx_m) y (uIcc_of_le hy ▸ hy_m)])]
  exact (antitoneOn_of_deriv_nonpos (convex_Icc 0 t) (continuousOn_contL2NormSq hx hy
    (hcont_u.mono (Set.prod_mono Subset.rfl (Set.prod_mono Subset.rfl fun _ hs ↦ hs.1))))
    (fun s hs ↦ ((hderiv_all s
      (interior_Icc (a := 0) (b := t) ▸ hs).1).1.differentiableAt).differentiableWithinAt)
    (fun s hs ↦ by have hs' := interior_Icc (a := 0) (b := t) ▸ hs
                   rw [(hderiv_all s hs'.1).1.deriv]; exact (hderiv_all s hs'.1).2))
    ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht

/-- Non-vacuity witness for `theo_well_posedness_appendixD`: eigenmode
$u(x, y, t) = e^{-(5\pi^2 + 1) t} \sin(\pi x) \cos(2\pi y)$ on $[0, 1]^2$ with $\kappa_\perp = 1$,
nontrivial dissipative $\mathcal{P}_\parallel w = \mathcal{P}_\parallel^\dagger w = -w$,
$f \neq 0$, and strict 2D $L^2(\Omega)$ decay. -/
theorem exists_wellPosedness_appendixD_solution :
    ∃ (xL xR yL yR κPerp : ℝ) (Ppara PparaAdj : (ℝ → ℝ → ℝ) → (ℝ → ℝ → ℝ))
      (u ut ux uy uxx uyy : ℝ → ℝ → ℝ → ℝ) (f : ℝ → ℝ → ℝ),
      xL < xR ∧ yL < yR ∧ 0 < κPerp ∧ Ppara ≠ 0 ∧ f ≠ 0 ∧
      ContinuousOn (fun p ↦ u p.1 p.2.1 p.2.2) (Icc xL xR ×ˢ Icc yL yR ×ˢ Ici 0) ∧
      ContinuousOn (fun p ↦ ut p.1 p.2.1 p.2.2) (Icc xL xR ×ˢ Icc yL yR ×ˢ Ici 0) ∧
      ContinuousOn (fun p ↦ ux p.1 p.2.1 p.2.2) (Icc xL xR ×ˢ Icc yL yR ×ˢ Ici 0) ∧
      ContinuousOn (fun p ↦ uy p.1 p.2.1 p.2.2) (Icc xL xR ×ˢ Icc yL yR ×ˢ Ici 0) ∧
      ContinuousOn (fun p ↦ uxx p.1 p.2.1 p.2.2) (Icc xL xR ×ˢ Icc yL yR ×ˢ Ici 0) ∧
      ContinuousOn (fun p ↦ uyy p.1 p.2.1 p.2.2) (Icc xL xR ×ˢ Icc yL yR ×ˢ Ici 0) ∧
      (∀ x ∈ Icc xL xR, ∀ y ∈ Icc yL yR, ∀ t > 0, HasDerivAt (fun s ↦ u x y s) (ut x y t) t) ∧
      (∀ x ∈ Icc xL xR, ∀ y ∈ Icc yL yR, ∀ t > 0, HasDerivAt (fun s ↦ u s y t) (ux x y t) x) ∧
      (∀ x ∈ Icc xL xR, ∀ y ∈ Icc yL yR, ∀ t > 0, HasDerivAt (fun s ↦ ux s y t) (uxx x y t) x) ∧
      (∀ x ∈ Icc xL xR, ∀ y ∈ Icc yL yR, ∀ t > 0, HasDerivAt (fun s ↦ u x s t) (uy x y t) y) ∧
      (∀ x ∈ Icc xL xR, ∀ y ∈ Icc yL yR, ∀ t > 0, HasDerivAt (fun s ↦ uy x s t) (uyy x y t) y) ∧
      (∀ x ∈ Icc xL xR, ∀ y ∈ Icc yL yR, ∀ t > 0,
        ut x y t = κPerp * (uxx x y t + uyy x y t) + Ppara (fun a b ↦ u a b t) x y) ∧
      (∀ x ∈ Icc xL xR, ∀ y ∈ Icc yL yR, u x y 0 = f x y) ∧
      (∀ y ∈ Icc yL yR, ∀ t > 0, u xL y t = 0 ∧ u xR y t = 0) ∧
      (∀ x ∈ Icc xL xR, ∀ t > 0, u x yL t = u x yR t ∧ uy x yL t = uy x yR t) ∧
      (∀ t > 0, ContinuousOn (fun p : ℝ × ℝ ↦ PparaAdj (fun a b ↦ u a b t) p.1 p.2)
        (Icc xL xR ×ˢ Icc yL yR)) ∧
      (∀ t > 0,
        contL2Inner xL xR yL yR (fun x y ↦ u x y t) (Ppara (fun a b ↦ u a b t)) =
          contL2Inner xL xR yL yR (PparaAdj (fun a b ↦ u a b t)) (fun x y ↦ u x y t)) ∧
      (∀ t > 0, contL2Inner xL xR yL yR (fun x y ↦ u x y t)
        (fun x y ↦ Ppara (fun a b ↦ u a b t) x y + PparaAdj (fun a b ↦ u a b t) x y) ≤ 0) ∧
      (∀ t > 0, contL2Norm xL xR yL yR (fun x y ↦ u x y t) < contL2Norm xL xR yL yR f) := by
  let lam : ℝ := 5 * Real.pi ^ 2 + 1
  let Ppara : (ℝ → ℝ → ℝ) → (ℝ → ℝ → ℝ) := fun w x y ↦ -w x y
  let u (x y t : ℝ) : ℝ := Real.exp (-lam * t) * Real.sin (Real.pi * x) * Real.cos (2 * Real.pi * y)
  let ut (x y t : ℝ) : ℝ := -lam * u x y t
  let ux (x y t : ℝ) : ℝ :=
    Real.pi * Real.exp (-lam * t) * Real.cos (Real.pi * x) * Real.cos (2 * Real.pi * y)
  let uy (x y t : ℝ) : ℝ :=
    -(2 * Real.pi) * Real.exp (-lam * t) * Real.sin (Real.pi * x) * Real.sin (2 * Real.pi * y)
  let uxx (x y t : ℝ) : ℝ := -(Real.pi ^ 2) * u x y t
  let uyy (x y t : ℝ) : ℝ := -((2 * Real.pi) ^ 2) * u x y t
  let f (x y : ℝ) : ℝ := Real.sin (Real.pi * x) * Real.cos (2 * Real.pi * y)
  have hP_ne : Ppara ≠ 0 := fun h ↦ by
    have h0 := congrFun (congrFun (congrFun h (fun _ _ ↦ 1)) 0) 0
    simp only [Ppara, Pi.zero_apply] at h0
    linarith
  have htexp : Continuous (fun p : ℝ × ℝ × ℝ ↦ Real.exp (-lam * p.2.2)) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_snd.comp continuous_snd))
  have hcosy : Continuous (fun p : ℝ × ℝ × ℝ ↦ Real.cos (2 * Real.pi * p.2.1)) :=
    Real.continuous_cos.comp (continuous_const.mul (continuous_fst.comp continuous_snd))
  have hu_c : Continuous (fun p : ℝ × ℝ × ℝ ↦ u p.1 p.2.1 p.2.2) :=
    (htexp.mul (Real.continuous_sin.comp (continuous_const.mul continuous_fst))).mul hcosy
  have hux_c : Continuous (fun p : ℝ × ℝ × ℝ ↦ ux p.1 p.2.1 p.2.2) :=
    ((continuous_const.mul htexp).mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_fst))).mul hcosy
  have huy_c : Continuous (fun p : ℝ × ℝ × ℝ ↦ uy p.1 p.2.1 p.2.2) :=
    ((continuous_const.mul htexp).mul
      (Real.continuous_sin.comp (continuous_const.mul continuous_fst))).mul
      (Real.continuous_sin.comp (continuous_const.mul (continuous_fst.comp continuous_snd)))
  have hf_half : f (1 / 2) 0 = 1 := by
    simp only [f, mul_zero, Real.cos_zero, mul_one]
    rw [show (Real.pi * (1 / 2) : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two]
  have hf_ne : f ≠ 0 := fun hz ↦ one_ne_zero (hf_half ▸ congrFun (congrFun hz (1 / 2)) 0)
  have hf_pos : 0 < contL2NormSq 0 1 0 1 f := by
    rw [contL2NormSq_def, contL2Inner_def]
    have hf0 : Continuous (fun p : ℝ × ℝ ↦ f p.1 p.2) :=
      (Real.continuous_sin.comp (continuous_const.mul continuous_fst)).mul
        (Real.continuous_cos.comp (continuous_const.mul continuous_snd))
    exact intervalIntegral.integral_pos zero_lt_one (continuousOn_intervalIntegral_of_compact
      isCompact_Icc (uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ (hf0.mul hf0).continuousOn))
      (fun _ _ ↦ intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ mul_self_nonneg _)
      ⟨1 / 2, by norm_num, intervalIntegral.integral_pos zero_lt_one
        ((hf0.mul hf0).comp (continuous_const.prodMk continuous_id)).continuousOn
        (fun _ _ ↦ mul_self_nonneg _) ⟨0, ⟨le_rfl, zero_le_one⟩, by rw [hf_half]; norm_num⟩⟩
  refine ⟨0, 1, 0, 1, 1, Ppara, Ppara, u, ut, ux, uy, uxx, uyy, f,
    zero_lt_one, zero_lt_one, zero_lt_one, hP_ne, hf_ne,
    hu_c.continuousOn, (continuous_const.mul hu_c).continuousOn, hux_c.continuousOn,
    huy_c.continuousOn, (continuous_const.mul hu_c).continuousOn,
    (continuous_const.mul hu_c).continuousOn,
    fun x _ y _ t _ ↦ ((((hasDerivAt_id' t).const_mul (-lam)).exp.mul_const _).mul_const
      _).congr_deriv (by dsimp [ut, u]; ring),
    fun x _ y _ t _ ↦ ((((hasDerivAt_id' x).const_mul Real.pi).sin.const_mul
      _).mul_const _).congr_deriv (by dsimp [ux]; ring),
    fun x _ y _ t _ ↦ ((((hasDerivAt_id' x).const_mul Real.pi).cos.const_mul
      _).mul_const _).congr_deriv (by dsimp [uxx, u]; ring),
    fun x _ y _ t _ ↦ (((hasDerivAt_id' y).const_mul (2 * Real.pi)).cos.const_mul
      _).congr_deriv (by dsimp [uy]; ring),
    fun x _ y _ t _ ↦ (((hasDerivAt_id' y).const_mul (2 * Real.pi)).sin.const_mul
      _).congr_deriv (by dsimp [uyy, u]; ring),
    fun _ _ _ _ _ _ ↦ by simp only [ut, uxx, uyy, lam, Ppara, one_mul]; ring,
    fun _ _ _ _ ↦ by simp [u, f], fun _ _ _ _ ↦ by simp [u],
    fun _ _ _ _ ↦ by simp [u, uy, Real.sin_two_pi, Real.cos_two_pi],
    fun _ _ ↦ (hu_c.neg.comp
      (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))).continuousOn,
    fun _ _ ↦ contL2Inner_symm 0 1 0 1 _ _,
    fun t _ ↦ by
      simp only [contL2Inner_def, Ppara]
      rw [← neg_nonneg, ← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_nonneg zero_le_one fun x _ ↦ ?_
      rw [← intervalIntegral.integral_neg]
      exact intervalIntegral.integral_nonneg zero_le_one fun y _ ↦ by
        nlinarith [sq_nonneg (u x y t)],
    fun t ht ↦ ?_⟩
  have hsq : contL2NormSq 0 1 0 1 (fun x y ↦ u x y t) =
      (Real.exp (-lam * t)) ^ 2 * contL2NormSq 0 1 0 1 f := by
    simp only [contL2NormSq_def, contL2Inner_def]
    simp_rw [show ∀ x y, u x y t * u x y t = (Real.exp (-lam * t)) ^ 2 * (f x y * f x y) from
      fun _ _ ↦ by dsimp only [u, f]; ring, intervalIntegral.integral_const_mul]
  rw [contL2Norm_def, contL2Norm_def, hsq, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (Real.exp_nonneg _)]
  nlinarith [Real.sqrt_pos.mpr hf_pos, Real.exp_lt_one_iff.mpr
    (mul_neg_of_neg_of_pos (neg_lt_zero.mpr (show 0 < lam by dsimp [lam]; positivity)) ht)]

end WellPosedness2D

/-! ### Continuous Field-Line Tracing Operator (§3.3.1) -/

section FieldLineTracing

/-- Continuous parallel averaging operator
$\frac{1}{2}(u(\Phi_f(\mathbf{x})) + u(\Phi_b(\mathbf{x})))$ from `main.tex:455–456`. -/
noncomputable def contParaAvg {α : Type*} (Φf Φb : α → α) (u : α → ℝ) (x : α) : ℝ :=
  (1 / 2 : ℝ) * (u (Φf x) + u (Φb x))

/-- Continuous parallel penalty operator
$\mathcal{P}_\parallel u(\mathbf{x}) =
\frac{1}{2}(u(\Phi_f(\mathbf{x})) + u(\Phi_b(\mathbf{x}))) - u(\mathbf{x})$
from `main.tex:455–456`. -/
noncomputable def contParaOp {α : Type*} (Φf Φb : α → α) (u : α → ℝ) (x : α) : ℝ :=
  contParaAvg Φf Φb u x - u x

theorem contParaAvg_def {α : Type*} (Φf Φb : α → α) (u : α → ℝ) (x : α) :
    contParaAvg Φf Φb u x = (1 / 2 : ℝ) * (u (Φf x) + u (Φb x)) := by rfl

theorem contParaOp_def {α : Type*} (Φf Φb : α → α) (u : α → ℝ) (x : α) :
    contParaOp Φf Φb u x = contParaAvg Φf Φb u x - u x := by rfl

/-- Invariance of `contParaAvg` and vanishing of `contParaOp` under field-line invariance. -/
theorem contParaAvg_eq_self_of_invariant {α : Type*} {Φf Φb : α → α} {u : α → ℝ} {x : α}
    (hf : u (Φf x) = u x) (hb : u (Φb x) = u x) :
    contParaAvg Φf Φb u x = u x ∧ contParaOp Φf Φb u x = 0 :=
  ⟨by rw [contParaAvg_def, hf, hb]; ring, by rw [contParaOp_def, contParaAvg_def, hf, hb]; ring⟩

private lemma fderiv_apply_eq_dotProduct {u : (Fin 3 → ℝ) → ℝ} {y v : Fin 3 → ℝ} :
    fderiv ℝ u y v = v ⬝ᵥ (fun i ↦ fderiv ℝ u y (Pi.single i (1 : ℝ))) := by
  conv_lhs => rw [show v = ∑ i : Fin 3, v i • Pi.single i (1 : ℝ) from by
    ext j; simp [Finset.sum_apply, Pi.single_apply], map_sum]
  simp only [map_smul, smul_eq_mul, dotProduct]

/-- Field-line ODE invariance (`eq:Field line ODE`, `main.tex:445–456`): if
$\mathbf{x}' = \mathbf{B}(\mathbf{x})$ and $\mathbf{B} \cdot \nabla u = 0$ along the trajectory,
then $\mathcal{P}_\parallel u(\mathbf{x}(0)) = 0$. -/
theorem contParaOp_eq_zero_of_ode_invariant {Φf Φb : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    {u : (Fin 3 → ℝ) → ℝ} {B : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    {x : ℝ → (Fin 3 → ℝ)} {φf φb : ℝ}
    (hu : ∀ φ, DifferentiableAt ℝ u (x φ)) (hode : ∀ φ, HasDerivAt x (B (x φ)) φ)
    (hperp : ∀ φ, B (x φ) ⬝ᵥ (fun i ↦ fderiv ℝ u (x φ) (Pi.single i (1 : ℝ))) = 0)
    (hf : Φf (x 0) = x φf) (hb : Φb (x 0) = x φb) :
    contParaAvg Φf Φb u (x 0) = u (x 0) ∧ contParaOp Φf Φb u (x 0) = 0 := by
  have hc : ∀ φ, HasDerivAt (fun s ↦ u (x s)) 0 φ := fun φ ↦ by
    have hcomp := (hu φ).hasFDerivAt.comp_hasDerivAt φ (hode φ)
    rwa [fderiv_apply_eq_dotProduct, hperp φ] at hcomp
  have h0 : ∀ φ, u (x φ) = u (x 0) := fun φ ↦ is_const_of_deriv_eq_zero
    (fun s ↦ (hc s).differentiableAt) (fun s ↦ (hc s).deriv) φ 0
  exact contParaAvg_eq_self_of_invariant (by rw [hf, h0 φf]) (by rw [hb, h0 φb])

private lemma integrableOn_mul_of_sq {s : Set (ℝ × ℝ)} {u v : ℝ × ℝ → ℝ}
    (hu_m : AEStronglyMeasurable u (volume.restrict s))
    (hv_m : AEStronglyMeasurable v (volume.restrict s))
    (hu_sq : IntegrableOn (fun p ↦ u p * u p) s) (hv_sq : IntegrableOn (fun p ↦ v p * v p) s) :
    IntegrableOn (fun p ↦ u p * v p) s :=
  Integrable.mono' ((hu_sq.add hv_sq).const_mul (1 / 2 : ℝ)) (hu_m.mul hv_m)
    (Filter.Eventually.of_forall fun p ↦ by
      rw [Real.norm_eq_abs, abs_le]; simp only [Pi.add_apply]
      exact ⟨by nlinarith [sq_nonneg (u p + v p)], by nlinarith [sq_nonneg (u p - v p)]⟩)

private lemma contL2Inner_eq_setIntegral {xL xR yL yR : ℝ} (hx : xL ≤ xR) (hy : yL ≤ yR)
    {u v : ℝ → ℝ → ℝ}
    (huv : IntegrableOn (fun p : ℝ × ℝ ↦ u p.1 p.2 * v p.1 p.2) (Ioc xL xR ×ˢ Ioc yL yR)) :
    contL2Inner xL xR yL yR u v = ∫ p in Ioc xL xR ×ˢ Ioc yL yR, u p.1 p.2 * v p.1 p.2 := by
  rw [contL2Inner_def]; simp_rw [intervalIntegral.integral_of_le hx,
    intervalIntegral.integral_of_le hy]
  rw [← setIntegral_prod _ huv, Measure.volume_eq_prod]

/-- Cauchy–Schwarz inequality $\langle u, v \rangle_{L^2(\Omega)}^2 \le
\|u\|_{L^2(\Omega)}^2 \|v\|_{L^2(\Omega)}^2$. -/
theorem contL2Inner_sq_le {xL xR yL yR : ℝ} (hx : xL ≤ xR) (hy : yL ≤ yR)
    {u v : ℝ → ℝ → ℝ}
    (hu_m : AEStronglyMeasurable (Function.uncurry u) (volume.restrict (Ioc xL xR ×ˢ Ioc yL yR)))
    (hv_m : AEStronglyMeasurable (Function.uncurry v) (volume.restrict (Ioc xL xR ×ˢ Ioc yL yR)))
    (hu_sq : IntegrableOn (fun p : ℝ × ℝ ↦ u p.1 p.2 * u p.1 p.2) (Ioc xL xR ×ˢ Ioc yL yR))
    (hv_sq : IntegrableOn (fun p : ℝ × ℝ ↦ v p.1 p.2 * v p.1 p.2) (Ioc xL xR ×ˢ Ioc yL yR)) :
    contL2Inner xL xR yL yR u v ^ 2 ≤
      contL2NormSq xL xR yL yR u * contL2NormSq xL xR yL yR v := by
  have huv := integrableOn_mul_of_sq hu_m hv_m hu_sq hv_sq
  rw [contL2NormSq_def, contL2Inner_eq_setIntegral hx hy hu_sq, contL2NormSq_def,
    contL2Inner_eq_setIntegral hx hy hv_sq, contL2Inner_eq_setIntegral hx hy huv]
  set μ := volume.restrict (Ioc xL xR ×ˢ Ioc yL yR)
  have hquad : ∀ t : ℝ, 0 ≤ (∫ p, u p.1 p.2 * u p.1 p.2 ∂μ) * (t * t) +
      (2 * ∫ p, u p.1 p.2 * v p.1 p.2 ∂μ) * t + ∫ p, v p.1 p.2 * v p.1 p.2 ∂μ := fun t ↦ by
    have hn : 0 ≤ ∫ p, (t * u p.1 p.2 + v p.1 p.2) * (t * u p.1 p.2 + v p.1 p.2) ∂μ :=
      integral_nonneg fun _ ↦ mul_self_nonneg _
    let f1 : ℝ × ℝ → ℝ := fun p ↦ (t * t) • (u p.1 p.2 * u p.1 p.2)
    let f2 : ℝ × ℝ → ℝ := fun p ↦ (2 * t) • (u p.1 p.2 * v p.1 p.2)
    have h1 : Integrable f1 μ := hu_sq.smul (t * t); have h2 : Integrable f2 μ := huv.smul (2 * t)
    have heq : (fun p : ℝ × ℝ ↦ (t * u p.1 p.2 + v p.1 p.2) * (t * u p.1 p.2 + v p.1 p.2)) =
        fun p ↦ (f1 + f2) p + v p.1 p.2 * v p.1 p.2 := funext fun _ ↦ by dsimp [f1, f2]; ring
    rw [heq, integral_add (h1.add h2) hv_sq] at hn
    change 0 ≤ (∫ p, f1 p + f2 p ∂μ) + ∫ p, v p.1 p.2 * v p.1 p.2 ∂μ at hn
    rw [integral_add h1 h2, integral_smul, integral_smul, smul_eq_mul, smul_eq_mul] at hn; linarith
  have hdisc := discrim_le_zero hquad; simp only [discrim] at hdisc; linarith

/-- Cauchy–Schwarz norm bound $\langle u, v \rangle_{L^2(\Omega)} \le
\|u\|_{L^2(\Omega)} \|v\|_{L^2(\Omega)}$. -/
theorem contL2Inner_le_norm_mul_norm {xL xR yL yR : ℝ} (hx : xL ≤ xR) (hy : yL ≤ yR)
    {u v : ℝ → ℝ → ℝ}
    (hu_m : AEStronglyMeasurable (Function.uncurry u) (volume.restrict (Ioc xL xR ×ˢ Ioc yL yR)))
    (hv_m : AEStronglyMeasurable (Function.uncurry v) (volume.restrict (Ioc xL xR ×ˢ Ioc yL yR)))
    (hu_sq : IntegrableOn (fun p : ℝ × ℝ ↦ u p.1 p.2 * u p.1 p.2) (Ioc xL xR ×ˢ Ioc yL yR))
    (hv_sq : IntegrableOn (fun p : ℝ × ℝ ↦ v p.1 p.2 * v p.1 p.2) (Ioc xL xR ×ˢ Ioc yL yR)) :
    contL2Inner xL xR yL yR u v ≤ contL2Norm xL xR yL yR u * contL2Norm xL xR yL yR v := by
  refine le_of_sq_le_sq ?_
    (mul_nonneg (contL2Norm_nonneg _ _ _ _ u) (contL2Norm_nonneg _ _ _ _ v))
  rw [mul_pow, contL2Norm_def, contL2Norm_def, Real.sq_sqrt (contL2NormSq_nonneg hx hy u),
    Real.sq_sqrt (contL2NormSq_nonneg hx hy v)]
  exact contL2Inner_sq_le hx hy hu_m hv_m hu_sq hv_sq

/-- Dissipativity of the continuous field-line tracing parallel operator under
$L^2(\Omega)$-nonexpansive trace maps $\Phi_f, \Phi_b$:
$\langle u, \mathcal{P}_\parallel u \rangle_{L^2(\Omega)} \le 0$. -/
theorem contL2Inner_contParaOp_nonpos {xL xR yL yR : ℝ} (hx : xL ≤ xR) (hy : yL ≤ yR)
    {Φf Φb : ℝ × ℝ → ℝ × ℝ} {u : ℝ × ℝ → ℝ}
    (hu_m : AEStronglyMeasurable u (volume.restrict (Ioc xL xR ×ˢ Ioc yL yR)))
    (huf_m : AEStronglyMeasurable (u ∘ Φf) (volume.restrict (Ioc xL xR ×ˢ Ioc yL yR)))
    (hub_m : AEStronglyMeasurable (u ∘ Φb) (volume.restrict (Ioc xL xR ×ˢ Ioc yL yR)))
    (hu_sq : IntegrableOn (fun p ↦ u p * u p) (Ioc xL xR ×ˢ Ioc yL yR))
    (huf_sq : IntegrableOn (fun p ↦ (u ∘ Φf) p * (u ∘ Φf) p) (Ioc xL xR ×ˢ Ioc yL yR))
    (hub_sq : IntegrableOn (fun p ↦ (u ∘ Φb) p * (u ∘ Φb) p) (Ioc xL xR ×ˢ Ioc yL yR))
    (hf_ne : contL2NormSq xL xR yL yR (Function.curry (u ∘ Φf)) ≤
      contL2NormSq xL xR yL yR (Function.curry u))
    (hb_ne : contL2NormSq xL xR yL yR (Function.curry (u ∘ Φb)) ≤
      contL2NormSq xL xR yL yR (Function.curry u)) :
    contL2Inner xL xR yL yR (Function.curry u) (Function.curry (contParaOp Φf Φb u)) ≤ 0 := by
  set μ := volume.restrict (Ioc xL xR ×ˢ Ioc yL yR)
  have huf_mul := integrableOn_mul_of_sq hu_m huf_m hu_sq huf_sq
  have hub_mul := integrableOn_mul_of_sq hu_m hub_m hu_sq hub_sq
  have havg_int : Integrable (fun q ↦ (1 / 2 : ℝ) • (u q * (u ∘ Φf) q + u q * (u ∘ Φb) q)) μ :=
    (huf_mul.add hub_mul).smul (1 / 2 : ℝ)
  have heq : (fun p : ℝ × ℝ ↦ u p * contParaOp Φf Φb u p) =
      fun p ↦ (1 / 2 : ℝ) • (u p * (u ∘ Φf) p + u p * (u ∘ Φb) p) - u p * u p :=
    funext fun p ↦ by rw [contParaOp_def, contParaAvg_def]; simp only [Function.comp_apply]; ring
  have hsplit : contL2Inner xL xR yL yR (Function.curry u) (Function.curry (contParaOp Φf Φb u)) =
      (1 / 2 : ℝ) * (contL2Inner xL xR yL yR (Function.curry u) (Function.curry (u ∘ Φf)) +
        contL2Inner xL xR yL yR (Function.curry u) (Function.curry (u ∘ Φb))) -
        contL2NormSq xL xR yL yR (Function.curry u) := by
    rw [contL2Inner_eq_setIntegral hx hy (heq ▸ havg_int.sub hu_sq),
      contL2Inner_eq_setIntegral hx hy (u := Function.curry u) huf_mul,
      contL2Inner_eq_setIntegral hx hy (u := Function.curry u) hub_mul, contL2NormSq_def,
      contL2Inner_eq_setIntegral hx hy (u := Function.curry u) hu_sq]
    simp only [Function.curry_apply]; rw [heq, integral_sub havg_int hu_sq, integral_smul,
      smul_eq_mul, integral_add huf_mul hub_mul]
  have hself : ∀ {Φ : ℝ × ℝ → ℝ × ℝ}, AEStronglyMeasurable (u ∘ Φ) μ →
      IntegrableOn (fun p ↦ (u ∘ Φ) p * (u ∘ Φ) p) (Ioc xL xR ×ˢ Ioc yL yR) →
      contL2NormSq xL xR yL yR (Function.curry (u ∘ Φ)) ≤
        contL2NormSq xL xR yL yR (Function.curry u) →
      contL2Inner xL xR yL yR (Function.curry u) (Function.curry (u ∘ Φ)) ≤
        contL2NormSq xL xR yL yR (Function.curry u) := fun {Φ} hm hsq hne ↦ by
    have hle : contL2Norm xL xR yL yR (Function.curry (u ∘ Φ)) ≤
        contL2Norm xL xR yL yR (Function.curry u) := by
      rw [contL2Norm_def, contL2Norm_def]; exact Real.sqrt_le_sqrt hne
    exact ((contL2Inner_le_norm_mul_norm hx hy (u := Function.curry u) (v := Function.curry (u ∘ Φ))
      hu_m hm hu_sq hsq).trans (mul_le_mul_of_nonneg_left hle
      (contL2Norm_nonneg _ _ _ _ _))).trans_eq
      (by rw [contL2Norm_def, Real.mul_self_sqrt (contL2NormSq_nonneg hx hy _)])
  rw [hsplit]; linarith [hself huf_m huf_sq hf_ne, hself hub_m hub_sq hb_ne]

end FieldLineTracing

end Papers.arxiv_2306_00423
