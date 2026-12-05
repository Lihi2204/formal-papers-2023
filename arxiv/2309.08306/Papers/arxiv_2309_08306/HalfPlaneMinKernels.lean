/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuxia Liang, Jonathan R. Partington,
   "Cyclic nearly invariant subspaces for semigroups of isometries", arXiv:2309.08306v1,
   https://arxiv.org/abs/2309.08306v1, DOI: https://doi.org/10.1007/s00209-024-03534-4. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import PaperLib.Analysis.Complex.HardySpace.ToeplitzKernel.Basic
public import Papers.arxiv_2309_08306.Defs

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Minimal Toeplitz Kernels and Multiplication by $s$ on $H^2(\mathbb{C}_+)$

Formalization of minimal Toeplitz kernels $K_{\min}(g)$ on $H^2(\mathbb{C}_+)$ and difference
quotients for multiplication by $s$ (Lemma 3.5 `\label{minkernel}` and Lemma 3.6 `\label{lem gs}`)
from Section 3 of Y. Liang and J. R. Partington, *Cyclic nearly invariant subspaces for semigroups
of isometries* (`main.tex`, lines 321–333, arXiv:2309.08306v1),
under standard Lean axioms.

## Main declarations
- `Papers.arxiv_2309_08306.exists_inner_outer_and_minToeplitzKernel`,
  `Papers.arxiv_2309_08306.halfPlaneMinToeplitzKernel`,
  `Papers.arxiv_2309_08306.mem_ker_halfPlaneToeplitz_iff`,
  `Papers.arxiv_2309_08306.halfPlaneMinToeplitzKernel_eq_map`,
  `Papers.arxiv_2309_08306.exists_unimodular_ker_halfPlaneToeplitz_eq_halfPlaneMinToeplitzKernel`,
  `Papers.arxiv_2309_08306.halfPlaneMinToeplitzKernel_eq_ker_of_cayley_inner_outer`.
- `Papers.arxiv_2309_08306.halfPlaneFunction_eq_mul_iff_ae_eq`,
  `Papers.arxiv_2309_08306.halfPlaneMul_mem_topologicalClosure_span_of_ae_eq_I_mul`,
  `Papers.arxiv_2309_08306.halfPlaneMul_mem_topologicalClosure_span_of_halfPlaneFunction_eq_mul`.

## Source correspondence
`main.tex` (arXiv:2309.08306v1), Section 3 (lines 321–333):
Lemma 3.5 (`\label{minkernel}`, lines 321–323) and Lemma 3.6 (`\label{lem gs}`, line 325).
-/

public section
noncomputable section
open Filter MeasureTheory Metric Set Submodule Topology Hardy OperatorTheory TauCeti
open scoped ComplexConjugate ENNReal InnerProductSpace NNReal Real
namespace Papers.arxiv_2309_08306
private abbrev μT : Measure UnitAddCircle := AddCircle.haarAddCircle (T := 1)
private abbrev L2T := Lp ℂ 2 μT
private abbrev LinfT := Lp ℂ ∞ μT
private abbrev L2R := Lp ℂ 2 (volume : Measure ℝ)
private abbrev LinfR := Lp ℂ ∞ (volume : Measure ℝ)
/-! ### Minimal Toeplitz Kernels on $H^2(\mathbb{D})$ and $H^2(\mathbb{C}_+)$ -/
section MinimalToeplitzKernels
/-- Every nonzero $f \in H^2(\mathbb{T})$ admits an inner–outer factorization $f = T_I O$ whose
minimal Toeplitz kernel $K_{\min}(f)$ contains $f$, is minimal among all Toeplitz kernels
containing $f$, and equals $\ker T_{\bar z \bar I \bar O / O}$. -/
theorem exists_inner_outer_and_minToeplitzKernel {f : HardySpace} (hf : f ≠ 0) :
    ∃ (I : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) (O : HardySpace),
      IsInnerMultiplier I ∧ IsOuterHardy O ∧ f = toeplitz I O ∧ f ∈ minToeplitzKernel f ∧
      (∀ h : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)),
        f ∈ LinearMap.ker (toeplitz h : HardySpace →ₗ[ℂ] HardySpace) →
          minToeplitzKernel f ≤ LinearMap.ker (toeplitz h : HardySpace →ₗ[ℂ] HardySpace)) ∧
      minToeplitzKernel f =
        LinearMap.ker (toeplitz (minToeplitzSymbol I O) : HardySpace →ₗ[ℂ] HardySpace) := by
  obtain ⟨I, O, hI, hO, hfac⟩ := exists_inner_outer_factorization hf
  exact ⟨I, O, hI, hO, hfac, mem_minToeplitzKernel_self f,
    fun _ hh ↦ minToeplitzKernel_le_ker_toeplitz hh,
    minToeplitzKernel_eq_ker_toeplitz_minToeplitzSymbol hI hO hfac⟩
/-- Minimal Toeplitz kernel $K_{\min}(g) \subseteq H^2(\mathbb{C}_+)$ containing
$g \in H^2(\mathbb{C}_+)$. -/
def halfPlaneMinToeplitzKernel (g : HalfPlaneHardy) : Submodule ℂ HalfPlaneHardy :=
  ⨅ (b : Lp ℂ ∞ (volume : Measure ℝ))
    (_ : g ∈ LinearMap.ker (halfPlaneToeplitz b : HalfPlaneHardy →ₗ[ℂ] HalfPlaneHardy)),
    LinearMap.ker (halfPlaneToeplitz b : HalfPlaneHardy →ₗ[ℂ] HalfPlaneHardy)
/-- Definitional infimum formula for `halfPlaneMinToeplitzKernel`. -/
theorem halfPlaneMinToeplitzKernel_def (g : HalfPlaneHardy) : halfPlaneMinToeplitzKernel g =
    ⨅ (b : Lp ℂ ∞ (volume : Measure ℝ))
      (_ : g ∈ LinearMap.ker (halfPlaneToeplitz b : HalfPlaneHardy →ₗ[ℂ] HalfPlaneHardy)),
      LinearMap.ker (halfPlaneToeplitz b : HalfPlaneHardy →ₗ[ℂ] HalfPlaneHardy) := by rfl
/-- Every $g \in H^2(\mathbb{C}_+)$ belongs to `halfPlaneMinToeplitzKernel g`. -/
theorem mem_halfPlaneMinToeplitzKernel_self (g : HalfPlaneHardy) :
    g ∈ halfPlaneMinToeplitzKernel g := by
  rw [halfPlaneMinToeplitzKernel_def, Submodule.mem_iInf]
  intro b; rw [Submodule.mem_iInf]; exact id
/-- Universal minimality of `halfPlaneMinToeplitzKernel g` among half-plane Toeplitz kernels. -/
theorem halfPlaneMinToeplitzKernel_le_ker_halfPlaneToeplitz {g : HalfPlaneHardy}
    {b : Lp ℂ ∞ (volume : Measure ℝ)}
    (hg : g ∈ LinearMap.ker (halfPlaneToeplitz b : HalfPlaneHardy →ₗ[ℂ] HalfPlaneHardy)) :
    halfPlaneMinToeplitzKernel g ≤
      LinearMap.ker (halfPlaneToeplitz b : HalfPlaneHardy →ₗ[ℂ] HalfPlaneHardy) := by
  rw [halfPlaneMinToeplitzKernel_def]; exact iInf₂_le b hg
/-- Every `halfPlaneMinToeplitzKernel g` is closed in `Hardy.HalfPlaneHardy`. -/
theorem isClosed_halfPlaneMinToeplitzKernel (g : HalfPlaneHardy) :
    IsClosed (halfPlaneMinToeplitzKernel g : Set HalfPlaneHardy) := by
  rw [halfPlaneMinToeplitzKernel_def]
  have hcoe : ((⨅ (b : LinfR)
      (_ : g ∈ LinearMap.ker (halfPlaneToeplitz b : HalfPlaneHardy →ₗ[ℂ] HalfPlaneHardy)),
      LinearMap.ker (halfPlaneToeplitz b : HalfPlaneHardy →ₗ[ℂ] HalfPlaneHardy) :
      Submodule ℂ HalfPlaneHardy) : Set HalfPlaneHardy) =
      ⋂ (b : LinfR)
        (_ : g ∈ LinearMap.ker (halfPlaneToeplitz b : HalfPlaneHardy →ₗ[ℂ] HalfPlaneHardy)),
        (LinearMap.ker (halfPlaneToeplitz b : HalfPlaneHardy →ₗ[ℂ] HalfPlaneHardy) :
          Set HalfPlaneHardy) := by simp [Submodule.coe_iInf]
  exact hcoe ▸ isClosed_iInter fun b ↦ isClosed_iInter fun _ ↦ (halfPlaneToeplitz b).isClosed_ker
/-- Membership in `ker (halfPlaneToeplitz b)` pulled back via `Hardy.cayleyHardyEquiv.symm`. -/
theorem mem_ker_halfPlaneToeplitz_iff (b : Lp ℂ ∞ (volume : Measure ℝ)) (x : HalfPlaneHardy) :
    x ∈ LinearMap.ker (halfPlaneToeplitz b : HalfPlaneHardy →ₗ[ℂ] HalfPlaneHardy) ↔
      cayleyHardyEquiv.symm x ∈
        LinearMap.ker (toeplitz (cayleyLinfEquiv.symm b) : HardySpace →ₗ[ℂ] HardySpace) := by
  change halfPlaneToeplitz b x = 0 ↔
    toeplitz (cayleyLinfEquiv.symm b) (cayleyHardyEquiv.symm x) = 0
  rw [halfPlaneToeplitz_apply]
  exact ⟨fun h ↦ cayleyHardyEquiv.injective (h.trans (map_zero _).symm),
    fun h ↦ by rw [h, map_zero]⟩
/-- The Cayley unitary `Hardy.cayleyHardyEquiv` maps `Hardy.minToeplitzKernel (V⁻¹ g)` onto
`halfPlaneMinToeplitzKernel g`. -/
theorem halfPlaneMinToeplitzKernel_eq_map (g : HalfPlaneHardy) :
    halfPlaneMinToeplitzKernel g =
      (minToeplitzKernel (cayleyHardyEquiv.symm g)).map cayleyHardyEquiv.toLinearMap := by
  ext x
  rw [halfPlaneMinToeplitzKernel_def, Submodule.mem_iInf]
  simp only [Submodule.mem_iInf, Submodule.mem_map]; constructor
  · intro hx
    refine ⟨cayleyHardyEquiv.symm x, ?_, cayleyHardyEquiv.apply_symm_apply x⟩
    rw [minToeplitzKernel_def, Submodule.mem_iInf]; intro h; rw [Submodule.mem_iInf]; intro hg
    have hg' : g ∈ LinearMap.ker
        (halfPlaneToeplitz (cayleyLinfEquiv h) : HalfPlaneHardy →ₗ[ℂ] HalfPlaneHardy) := by
      rwa [mem_ker_halfPlaneToeplitz_iff, cayleyLinfEquiv.symm_apply_apply]
    have hx' := (mem_ker_halfPlaneToeplitz_iff (cayleyLinfEquiv h) x).mp
      (hx (cayleyLinfEquiv h) hg')
    rwa [cayleyLinfEquiv.symm_apply_apply] at hx'
  · rintro ⟨y, hy, rfl⟩ b hg
    rw [mem_ker_halfPlaneToeplitz_iff]
    change cayleyHardyEquiv.symm (cayleyHardyEquiv y) ∈ _
    rw [cayleyHardyEquiv.symm_apply_apply]
    exact minToeplitzKernel_le_ker_toeplitz ((mem_ker_halfPlaneToeplitz_iff b g).mp hg) hy
/-- At $g = 0$, `halfPlaneMinToeplitzKernel 0` is `⊥`. -/
@[simp, grind =] theorem halfPlaneMinToeplitzKernel_zero :
    halfPlaneMinToeplitzKernel (0 : HalfPlaneHardy) = ⊥ := by
  rw [halfPlaneMinToeplitzKernel_eq_map, map_zero, minToeplitzKernel_zero, Submodule.map_bot]
/-- Every nonzero $g \in H^2(\mathbb{C}_+)$ has minimal Toeplitz kernel equal to
$\ker(\mathrm{halfPlaneToeplitz}\,u)$ for a unimodular symbol $u \in L^\infty(\mathbb{R})$. -/
theorem exists_unimodular_ker_halfPlaneToeplitz_eq_halfPlaneMinToeplitzKernel
    {g : HalfPlaneHardy} (hg : g ≠ 0) :
    ∃ u : Lp ℂ ∞ (volume : Measure ℝ), (∀ᵐ y : ℝ ∂volume, ‖u y‖ = 1) ∧
      LinearMap.ker (halfPlaneToeplitz u : HalfPlaneHardy →ₗ[ℂ] HalfPlaneHardy) =
        halfPlaneMinToeplitzKernel g := by
  have hgs : cayleyHardyEquiv.symm g ≠ 0 := fun h0 ↦
    hg (cayleyHardyEquiv.symm.injective (h0.trans (map_zero _).symm))
  obtain ⟨v, hv_norm, hv_ker⟩ := exists_unimodular_ker_toeplitz_eq_minToeplitzKernel hgs
  refine ⟨cayleyLinfEquiv v, ?_, ?_⟩
  · filter_upwards [cayleyLinfEquiv_ae v, ae_comp_cayleyRealToCircle_iff.mpr hv_norm]
      with y hy1 hy2 using (congrArg norm hy1).trans hy2
  · ext x; rw [mem_ker_halfPlaneToeplitz_iff, cayleyLinfEquiv.symm_apply_apply, hv_ker,
      halfPlaneMinToeplitzKernel_eq_map]
    exact ⟨fun hx ↦ ⟨_, hx, cayleyHardyEquiv.apply_symm_apply x⟩,
      by rintro ⟨w, hw, rfl⟩; simpa using hw⟩
/-- Explicit symbol formula for `halfPlaneMinToeplitzKernel g` from an inner–outer factorization
of `cayleyHardyEquiv.symm g`. -/
theorem halfPlaneMinToeplitzKernel_eq_ker_of_cayley_inner_outer {g : HalfPlaneHardy}
    {I : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} {O : HardySpace}
    (hI : IsInnerMultiplier I) (hO : IsOuterHardy O)
    (hg : cayleyHardyEquiv.symm g = toeplitz I O) :
    halfPlaneMinToeplitzKernel g =
      LinearMap.ker (halfPlaneToeplitz (cayleyLinfEquiv (minToeplitzSymbol I O)) :
        HalfPlaneHardy →ₗ[ℂ] HalfPlaneHardy) := by
  ext x
  rw [mem_ker_halfPlaneToeplitz_iff, cayleyLinfEquiv.symm_apply_apply,
    ← minToeplitzKernel_eq_ker_toeplitz_minToeplitzSymbol hI hO hg,
    halfPlaneMinToeplitzKernel_eq_map]
  exact ⟨by rintro ⟨w, hw, rfl⟩; simpa using hw,
    fun hx ↦ ⟨_, hx, cayleyHardyEquiv.apply_symm_apply x⟩⟩
end MinimalToeplitzKernels
/-! ### Multiplication by $s$ and Difference-Quotient Span Closure on $H^2(\mathbb{C}_+)$ -/
section MultiplicationByS
/-- Pointwise multiplication by $s$ on $\mathbb{C}_+$ between two functions in
`Hardy.HalfPlaneHardy` is equivalent to a.e. multiplication by $i y$ on $\mathbb{R}$. -/
theorem halfPlaneFunction_eq_mul_iff_ae_eq {g h : HalfPlaneHardy} :
    (∀ s : ℂ, 0 < s.re → h.halfPlaneFunction s = s * g.halfPlaneFunction s) ↔
      (((h : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) =ᵐ[volume]
        fun y : ℝ ↦ Complex.I * (y : ℂ) * ((g : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) y) := by
  let C : LinfR := halfPlaneCayleyInner
  have hC : C ∈ halfPlaneMultiplierAlgebra :=
    ((isHalfPlaneInnerMultiplier_def C).mp isHalfPlaneInnerMultiplier_halfPlaneCayleyInner).1
  have hint_eq : (∀ s : ℂ, 0 < s.re → h.halfPlaneFunction s = s * g.halfPlaneFunction s) ↔
      h + halfPlaneToeplitz C h = g - halfPlaneToeplitz C g := by
    constructor
    · intro hgh; refine HalfPlaneHardy.eq_of_eqOn_halfPlaneFunction fun s hs ↦ ?_
      have hs' := Complex.mem_openRightHalfPlane_iff.mp hs
      have h1s := one_add_ne_zero_of_re_pos hs'
      rw [HalfPlaneHardy.halfPlaneFunction_add _ _ hs',
        HalfPlaneHardy.halfPlaneFunction_sub _ _ hs',
        halfPlaneFunction_halfPlaneToeplitz_halfPlaneCayleyInner h hs',
        halfPlaneFunction_halfPlaneToeplitz_halfPlaneCayleyInner g hs', hgh s hs']
      field_simp [h1s]; ring
    · intro heq s hs'
      have hpt := congrArg (fun u : HalfPlaneHardy ↦ u.halfPlaneFunction s) heq
      rw [HalfPlaneHardy.halfPlaneFunction_add _ _ hs',
        HalfPlaneHardy.halfPlaneFunction_sub _ _ hs',
        halfPlaneFunction_halfPlaneToeplitz_halfPlaneCayleyInner h hs',
        halfPlaneFunction_halfPlaneToeplitz_halfPlaneCayleyInner g hs'] at hpt
      have h1s := one_add_ne_zero_of_re_pos hs'
      have h1 : h.halfPlaneFunction s + (1 - s) / (1 + s) * h.halfPlaneFunction s =
          (2 / (1 + s)) * h.halfPlaneFunction s := by field_simp [h1s]; ring
      have h2 : g.halfPlaneFunction s - (1 - s) / (1 + s) * g.halfPlaneFunction s =
          (2 / (1 + s)) * (s * g.halfPlaneFunction s) := by field_simp [h1s]; ring
      exact mul_left_cancel₀ (div_ne_zero two_ne_zero h1s) (h1.symm.trans (hpt.trans h2))
  rw [hint_eq, Subtype.ext_iff, Submodule.coe_add, Submodule.coe_sub,
    coe_halfPlaneToeplitz_of_mem hC h, coe_halfPlaneToeplitz_of_mem hC g, Lp.ext_iff]
  constructor
  · intro hae
    filter_upwards [hae, Lp.coeFn_add (h : L2R) (Lp.multiplicationOperator C (h : L2R)),
      Lp.coeFn_sub (g : L2R) (Lp.multiplicationOperator C (g : L2R)),
      Lp.multiplicationOperator_ae C (h : L2R), Lp.multiplicationOperator_ae C (g : L2R),
      ae_halfPlaneCayleyInner] with y heq hadd hsub hmh hmg hCy
    rw [hadd, Pi.add_apply, hmh, hCy, hsub, Pi.sub_apply, hmg, hCy, smul_eq_mul, smul_eq_mul]
      at heq
    have hiy := one_add_I_mul_ne_zero y
    have h1 : (h : L2R) y + (1 - Complex.I * (y : ℂ)) / (1 + Complex.I * (y : ℂ)) * (h : L2R) y =
        (2 / (1 + Complex.I * (y : ℂ))) * (h : L2R) y := by field_simp [hiy]; ring
    have h2 : (g : L2R) y - (1 - Complex.I * (y : ℂ)) / (1 + Complex.I * (y : ℂ)) * (g : L2R) y =
        (2 / (1 + Complex.I * (y : ℂ))) * (Complex.I * (y : ℂ) * (g : L2R) y) := by
      field_simp [hiy]; ring
    exact mul_left_cancel₀ (div_ne_zero two_ne_zero hiy) (h1.symm.trans (heq.trans h2))
  · intro hae
    filter_upwards [hae, Lp.coeFn_add (h : L2R) (Lp.multiplicationOperator C (h : L2R)),
      Lp.coeFn_sub (g : L2R) (Lp.multiplicationOperator C (g : L2R)),
      Lp.multiplicationOperator_ae C (h : L2R), Lp.multiplicationOperator_ae C (g : L2R),
      ae_halfPlaneCayleyInner] with y hhy hadd hsub hmh hmg hCy
    have hiy := one_add_I_mul_ne_zero y
    rw [hadd, Pi.add_apply, hmh, hCy, hsub, Pi.sub_apply, hmg, hCy, smul_eq_mul, smul_eq_mul, hhy]
    field_simp [hiy]; ring
private lemma norm_sq_L2R_eq_integral (F : L2R) : ‖F‖ ^ 2 = ∫ y : ℝ, ‖(F : ℝ → ℂ) y‖ ^ 2 := by
  have hre := congrArg RCLike.re (L2.inner_def (𝕜 := ℂ) (μ := volume) (f := F) (g := F))
  rw [inner_self_eq_norm_sq] at hre
  have hcomm : RCLike.re (∫ y : ℝ, ⟪(F : ℝ → ℂ) y, (F : ℝ → ℂ) y⟫_ℂ) =
      ∫ y : ℝ, RCLike.re ⟪(F : ℝ → ℂ) y, (F : ℝ → ℂ) y⟫_ℂ := by
    simpa [RCLike.reCLM_apply] using
      (RCLike.reCLM (K := ℂ).integral_comp_comm (L2.integrable_inner F F)).symm
  refine (hre.trans hcomm).trans (integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_))
  change RCLike.re ⟪(F : ℝ → ℂ) y, (F : ℝ → ℂ) y⟫_ℂ = ‖(F : ℝ → ℂ) y‖ ^ 2
  rw [inner_self_eq_norm_sq_to_K]; norm_cast
private lemma ae_halfPlaneMul_apply (t : ℝ≥0) (g : HalfPlaneHardy) :
    (((halfPlaneMul t g : HalfPlaneHardy) : L2R) : ℝ → ℂ) =ᵐ[volume]
      fun y : ℝ ↦ Complex.exp (-Complex.I * (t : ℂ) * (y : ℂ)) * ((g : L2R) : ℝ → ℂ) y := by
  have ht_mem := ((isHalfPlaneInnerMultiplier_def _).mp
    (isHalfPlaneInnerMultiplier_halfPlaneExpInner t.coe_nonneg)).1
  rw [halfPlaneMul_def, coe_halfPlaneToeplitz_of_mem ht_mem g]
  filter_upwards [Lp.multiplicationOperator_ae (halfPlaneExpInner (t : ℝ)) (g : L2R),
    ae_halfPlaneExpInner (t : ℝ)] with y hmul hexp
  rw [hmul, hexp, smul_eq_mul]
/-- Boundary form of the difference-quotient closure lemma: if $h(y) = i y g(y)$ a.e. on
$\mathbb{R}$, then `halfPlaneMul t h` belongs to the closed span of
`{halfPlaneMul l g | |(l : ℝ) - (t : ℝ)| < ε}` for every $t \ge 0$ and $\varepsilon > 0$. -/
theorem halfPlaneMul_mem_topologicalClosure_span_of_ae_eq_I_mul {g h : HalfPlaneHardy}
    (hgh : ((h : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) =ᵐ[volume]
      fun y : ℝ ↦ Complex.I * (y : ℂ) * ((g : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) y)
    (t : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    halfPlaneMul t h ∈ (Submodule.span ℂ
      {f : HalfPlaneHardy |
        ∃ l : ℝ≥0, |(l : ℝ) - (t : ℝ)| < ε ∧ f = halfPlaneMul l g}).topologicalClosure := by
  let S : Submodule ℂ HalfPlaneHardy := Submodule.span ℂ
    {f : HalfPlaneHardy | ∃ l : ℝ≥0, |(l : ℝ) - (t : ℝ)| < ε ∧ f = halfPlaneMul l g}
  let η : ℕ → ℝ := fun k ↦ min (ε / 2) (1 / ((k : ℝ) + 1))
  have hη_pos (k : ℕ) : 0 < η k := lt_min (half_pos hε) (by positivity)
  have hη_lt (k : ℕ) : η k < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  have hη_lim : Tendsto η atTop (𝓝 0) := squeeze_zero (fun k ↦ (hη_pos k).le)
    (fun _ ↦ min_le_right _ _) (by simpa using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  let l : ℕ → ℝ≥0 := fun k ↦ t + ⟨η k, (hη_pos k).le⟩
  have hl_real (k : ℕ) : ((l k : ℝ≥0) : ℝ) = (t : ℝ) + η k :=
    NNReal.coe_add t ⟨η k, (hη_pos k).le⟩
  let v : ℕ → HalfPlaneHardy :=
    fun k ↦ (-(η k : ℂ))⁻¹ • (halfPlaneMul (l k) g - halfPlaneMul t g)
  have hv_mem (k : ℕ) : v k ∈ S := Submodule.smul_mem S _
    (sub_mem (Submodule.subset_span ⟨l k, by
        have hsub : ((l k : ℝ≥0) : ℝ) - (t : ℝ) = η k := by rw [hl_real k]; ring
        rw [hsub, abs_of_pos (hη_pos k)]; exact hη_lt k, rfl⟩)
      (Submodule.subset_span ⟨t, by simp [hε], rfl⟩))
  let w : HalfPlaneHardy := halfPlaneMul t h
  have hdiff_ae (k : ℕ) : (((v k - w : HalfPlaneHardy) : L2R) : ℝ → ℂ) =ᵐ[volume]
      fun y : ℝ ↦ Complex.exp (-Complex.I * (t : ℂ) * (y : ℂ)) *
        (((Complex.exp (-Complex.I * (η k : ℂ) * (y : ℂ)) - 1) / (-(η k : ℂ)) -
          Complex.I * (y : ℂ)) * (g : L2R) y) := by
    have hco : ((v k - w : HalfPlaneHardy) : L2R) =
        (-(η k : ℂ))⁻¹ • ((halfPlaneMul (l k) g : L2R) - (halfPlaneMul t g : L2R)) -
          (halfPlaneMul t h : L2R) := by simp [v, w]
    rw [hco]
    filter_upwards [Lp.coeFn_sub
        ((-(η k : ℂ))⁻¹ • ((halfPlaneMul (l k) g : L2R) - (halfPlaneMul t g : L2R)))
        (halfPlaneMul t h : L2R),
      Lp.coeFn_smul (-(η k : ℂ))⁻¹ ((halfPlaneMul (l k) g : L2R) - (halfPlaneMul t g : L2R)),
      Lp.coeFn_sub (halfPlaneMul (l k) g : L2R) (halfPlaneMul t g : L2R),
      ae_halfPlaneMul_apply (l k) g, ae_halfPlaneMul_apply t g, ae_halfPlaneMul_apply t h, hgh]
      with y h1 h2 h3 hlk htg hth hhy
    rw [h1, Pi.sub_apply, h2, Pi.smul_apply, h3, Pi.sub_apply, hlk, htg, hth, hhy, smul_eq_mul]
    have hl_coe : ((l k : ℝ≥0) : ℂ) = (t : ℂ) + (η k : ℂ) := by
      have hc := congrArg (fun r : ℝ ↦ (r : ℂ)) (hl_real k)
      simpa [Complex.ofReal_add] using hc
    rw [hl_coe, show -Complex.I * ((t : ℂ) + (η k : ℂ)) * (y : ℂ) =
      -Complex.I * (t : ℂ) * (y : ℂ) + (-Complex.I * (η k : ℂ) * (y : ℂ)) by ring,
      Complex.exp_add, div_eq_mul_inv]; ring
  have hdom_int : Integrable (fun y : ℝ ↦ 4 * ‖(h : L2R) y‖ ^ 2) volume :=
    ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (h : L2R))).mp
      (Lp.memLp (h : L2R))).const_mul 4
  let F : ℕ → ℝ → ℝ := fun k y ↦ ‖(((v k - w : HalfPlaneHardy) : L2R) : ℝ → ℂ) y‖ ^ 2
  have hF_meas (k : ℕ) : AEStronglyMeasurable (F k) volume :=
    (Lp.aestronglyMeasurable ((v k - w : HalfPlaneHardy) : L2R)).norm.pow 2
  have hF_bound (k : ℕ) : ∀ᵐ y : ℝ ∂volume, ‖F k y‖ ≤ 4 * ‖(h : L2R) y‖ ^ 2 := by
    filter_upwards [hdiff_ae k, hgh] with y hy hhy
    dsimp only [F]
    rw [Real.norm_of_nonneg (sq_nonneg _), hy, norm_mul,
      show -Complex.I * (t : ℂ) * (y : ℂ) = Complex.I * ((-(t : ℝ) * y : ℝ) : ℂ) by
        push_cast; ring,
      Complex.norm_exp_I_mul_ofReal, one_mul, norm_mul]
    have hquot : ‖(Complex.exp (-Complex.I * (η k : ℂ) * (y : ℂ)) - 1) / (-(η k : ℂ))‖ ≤ |y| := by
      rw [norm_div, norm_neg, Complex.norm_of_nonneg (hη_pos k).le,
        show -Complex.I * (η k : ℂ) * (y : ℂ) = Complex.I * ((-(η k * y) : ℝ) : ℂ) by
          push_cast; ring]
      have hb := Real.norm_exp_I_mul_ofReal_sub_one_le (x := -(η k * y))
      rw [Real.norm_eq_abs, abs_neg, abs_mul, abs_of_pos (hη_pos k)] at hb
      exact (div_le_iff₀' (hη_pos k)).mpr hb
    have htri : ‖((Complex.exp (-Complex.I * (η k : ℂ) * (y : ℂ)) - 1) / (-(η k : ℂ)) -
        Complex.I * (y : ℂ))‖ ≤ 2 * |y| := by
      calc ‖(Complex.exp (-Complex.I * (η k : ℂ) * (y : ℂ)) - 1) / (-(η k : ℂ)) -
            Complex.I * (y : ℂ)‖
          ≤ ‖(Complex.exp (-Complex.I * (η k : ℂ) * (y : ℂ)) - 1) / (-(η k : ℂ))‖ +
              ‖Complex.I * (y : ℂ)‖ := norm_sub_le _ _
        _ ≤ |y| + |y| := by
            rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]; linarith
        _ = 2 * |y| := by ring
    have hnorm_h : ‖(h : L2R) y‖ = |y| * ‖(g : L2R) y‖ := by
      rw [hhy, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    have hle2 : ‖((Complex.exp (-Complex.I * (η k : ℂ) * (y : ℂ)) - 1) / (-(η k : ℂ)) -
        Complex.I * (y : ℂ))‖ * ‖(g : L2R) y‖ ≤ 2 * ‖(h : L2R) y‖ := by
      rw [hnorm_h, ← mul_assoc]; exact mul_le_mul_of_nonneg_right htri (norm_nonneg _)
    calc (‖(Complex.exp (-Complex.I * (η k : ℂ) * (y : ℂ)) - 1) / (-(η k : ℂ)) -
            Complex.I * (y : ℂ)‖ * ‖(g : L2R) y‖) ^ 2
        ≤ (2 * ‖(h : L2R) y‖) ^ 2 :=
          pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hle2 2
      _ = 4 * ‖(h : L2R) y‖ ^ 2 := by ring
  have hF_lim : ∀ᵐ y : ℝ ∂volume, Tendsto (fun k ↦ F k y) atTop (𝓝 0) := by
    filter_upwards [eventually_countable_forall.mpr hdiff_ae] with y hy
    have hderiv : HasDerivAt (fun x : ℝ ↦ Complex.exp (x * (-Complex.I * (y : ℂ))))
        (-Complex.I * (y : ℂ)) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const (-Complex.I * (y : ℂ))).cexp)
    have hslope := hderiv.tendsto_slope_zero.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hη_lim
        (Filter.Eventually.of_forall fun k ↦ (hη_pos k).ne'))
    have hquot_lim : Tendsto (fun k ↦
        (Complex.exp (-Complex.I * (η k : ℂ) * (y : ℂ)) - 1) / (-(η k : ℂ)))
        atTop (𝓝 (Complex.I * (y : ℂ))) := by
      have hneg := hslope.neg
      rw [show -(-Complex.I * (y : ℂ)) = Complex.I * (y : ℂ) by ring] at hneg
      refine hneg.congr fun k ↦ ?_
      simp only [Function.comp_apply, zero_add, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
        Complex.real_smul, Complex.ofReal_inv]
      have h0 : (η k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hη_pos k).ne'
      rw [show (η k : ℂ) * (-Complex.I * (y : ℂ)) = -Complex.I * (η k : ℂ) * (y : ℂ) by ring,
        inv_eq_one_div]
      field_simp [h0]
    have hzero : Tendsto (fun k ↦ (((v k - w : HalfPlaneHardy) : L2R) : ℝ → ℂ) y)
        atTop (𝓝 0) := by
      have h0 : Tendsto (fun k ↦ Complex.exp (-Complex.I * (t : ℂ) * (y : ℂ)) *
          (((Complex.exp (-Complex.I * (η k : ℂ) * (y : ℂ)) - 1) / (-(η k : ℂ)) -
            Complex.I * (y : ℂ)) * (g : L2R) y)) atTop (𝓝 0) := by
        simpa using Tendsto.const_mul (Complex.exp (-Complex.I * (t : ℂ) * (y : ℂ)))
          ((hquot_lim.sub_const (Complex.I * (y : ℂ))).mul_const ((g : L2R) y))
      exact h0.congr fun k ↦ (hy k).symm
    simpa [F] using hzero.norm.pow 2
  have hint_lim := tendsto_integral_of_dominated_convergence (fun y ↦ 4 * ‖(h : L2R) y‖ ^ 2)
    hF_meas hdom_int hF_bound hF_lim
  simp only [integral_zero] at hint_lim
  have hnorm_sq : Tendsto (fun k ↦ ‖v k - w‖ ^ 2) atTop (𝓝 0) :=
    hint_lim.congr fun k ↦ (norm_sq_L2R_eq_integral ((v k - w : HalfPlaneHardy) : L2R)).symm
  have hnorm : Tendsto (fun k ↦ ‖v k - w‖) atTop (𝓝 0) := by
    have hsq := (Real.continuous_sqrt.tendsto 0).comp hnorm_sq
    rw [Real.sqrt_zero] at hsq; exact hsq.congr fun k ↦ Real.sqrt_sq (norm_nonneg _)
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe]
  exact mem_closure_of_tendsto (tendsto_iff_norm_sub_tendsto_zero.mpr hnorm)
    (Filter.Eventually.of_forall hv_mem)
/-- If $g, h \in H^2(\mathbb{C}_+)$ satisfy $h(s) = s g(s)$ on $\mathbb{C}_+$, then for every
$t \ge 0$ and $\varepsilon > 0$, `halfPlaneMul t h` belongs to the closed linear span of
`{halfPlaneMul l g | |(l : ℝ) - (t : ℝ)| < ε}`. -/
theorem halfPlaneMul_mem_topologicalClosure_span_of_halfPlaneFunction_eq_mul
    {g h : HalfPlaneHardy}
    (hgh : ∀ s : ℂ, 0 < s.re → h.halfPlaneFunction s = s * g.halfPlaneFunction s)
    (t : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    halfPlaneMul t h ∈ (Submodule.span ℂ
      {f : HalfPlaneHardy |
        ∃ l : ℝ≥0, |(l : ℝ) - (t : ℝ)| < ε ∧ f = halfPlaneMul l g}).topologicalClosure :=
  halfPlaneMul_mem_topologicalClosure_span_of_ae_eq_I_mul
    (halfPlaneFunction_eq_mul_iff_ae_eq.mp hgh) t hε
end MultiplicationByS
end Papers.arxiv_2309_08306
