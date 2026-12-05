module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gung-Min Gie, Youngjoon Hong, Chang-Yeol
   Jung, Dongseok Lee, "Singular Layer Physics-Informed Neural Network Method for
   Convection-Dominated Boundary Layer Problems in Two Dimensions", arXiv:2312.03295,
   https://arxiv.org/abs/2312.03295. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Papers.arxiv_2312_03295.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# `C²` Half-Plane Gluing and Regularity Helpers for Cut-Off Correctors

Shared Fréchet-calculus lemmas for assembling the globally `C²` Cartesian cut-off correctors
`φ̄⁰` on the circular and elliptical domains of Gie, Hong, Jung, and Lee (`arXiv:2312.03295`).

## Main declarations

* `contDiffOn_two_ite_neg_y`: if `F : E2 → ℝ` is `C²` on an open set `U` and `F`, `fderiv ℝ F`,
  and `iteratedFDeriv ℝ 2 F` vanish on `{q ∈ U | q 1 = 0}`, then `p ↦ if p 1 < 0 then F p else 0`
  is `C²` on `U`.
* `vanish_order2_comp_mul`: order-2 vanishing of `p ↦ g (φ p) * h p` at a point `q` where
  `g`, `fderiv ℝ g`, and `iteratedFDeriv ℝ 2 g` vanish at `φ q`.
* `memLp_grad_of_contDiff`, `memLp_laplacian_of_contDiff`: `L²(Ω)` membership of `∇ φ` and `Δ φ`
  for any `C²` function `φ : E2 → ℝ` on a bounded open set `Ω ⊂ ℝ²`.
* `convectionDiffOp_add`: pointwise additivity of `L_ε` on `C²` functions.

## Source correspondence

Supports the `H¹₀(Ω)` membership and residual-decomposition steps of Theorem
`\ref{conver_thm_circle}` (`Circular_Domain.tex:82-88`) and Theorem `\ref{conver_thm_ellipse}`
(`Elliptical_Domain.tex:102-108`, `Appendix.tex:96-100`, `Appendix.tex:327-380`) in
`arXiv:2312.03295`.

-/

public section

namespace Papers.arxiv_2312_03295

open MeasureTheory Set Filter TopologicalSpace InnerProductSpace Laplacian
open scoped Topology Gradient

/-! ### Half-Plane Gluing for `C¹` and `C²` Maps on `ℝ²` -/

private lemma continuousAt_ite_neg_y {V : Type*} [NormedAddCommGroup V] {H : E2 → V} {q : E2}
    (hH : ContinuousAt H q) (hHq : q 1 = 0 → H q = 0) :
    ContinuousAt (fun p : E2 ↦ if p 1 < 0 then H p else 0) q := by
  by_cases hneg : q 1 < 0
  · have hev : (fun p : E2 ↦ if p 1 < 0 then H p else 0) =ᶠ[𝓝 q] H := by
      have hopen : IsOpen {p : E2 | p 1 < 0} :=
        isOpen_lt (EuclideanSpace.proj (1 : Fin 2)).continuous continuous_const
      filter_upwards [hopen.mem_nhds hneg] with p hp
      simp [hp]
    exact hH.congr hev.symm
  · by_cases hpos : 0 < q 1
    · have hev : (fun p : E2 ↦ if p 1 < 0 then H p else 0) =ᶠ[𝓝 q] fun _ ↦ (0 : V) := by
        have hopen : IsOpen {p : E2 | 0 < p 1} :=
          isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous
        filter_upwards [hopen.mem_nhds hpos] with p hp
        simp [not_lt.mpr hp.le]
      exact continuousAt_const.congr hev.symm
    · have hq0 : q 1 = 0 := le_antisymm (not_lt.mp hpos) (not_lt.mp hneg)
      have hval0 : H q = 0 := hHq hq0
      rw [ContinuousAt, ite_eq_right_iff.mpr (fun h ↦ (hneg h).elim),
        tendsto_iff_norm_sub_tendsto_zero]
      have hHtend : Tendsto (fun p ↦ ‖H p - 0‖) (𝓝 q) (𝓝 0) := by
        simpa [hval0] using tendsto_iff_norm_sub_tendsto_zero.mp hH.tendsto
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun p ↦ ?_) hHtend
      by_cases hp : p 1 < 0
      · simp [hp]
      · simp [hp]

private lemma hasFDerivAt_ite_neg_y {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {H : E2 → V} {q : E2} (hH : DifferentiableAt ℝ H q)
    (hH0 : q 1 = 0 → H q = 0) (hDH0 : q 1 = 0 → fderiv ℝ H q = 0) :
    HasFDerivAt (fun p : E2 ↦ if p 1 < 0 then H p else 0)
      (if q 1 < 0 then fderiv ℝ H q else 0) q := by
  by_cases hneg : q 1 < 0
  · simp only [hneg, ite_true]
    have hev : (fun p : E2 ↦ if p 1 < 0 then H p else 0) =ᶠ[𝓝 q] H := by
      have hopen : IsOpen {p : E2 | p 1 < 0} :=
        isOpen_lt (EuclideanSpace.proj (1 : Fin 2)).continuous continuous_const
      filter_upwards [hopen.mem_nhds hneg] with p hp
      simp [hp]
    exact hH.hasFDerivAt.congr_of_eventuallyEq hev
  · simp only [hneg, ite_false]
    by_cases hpos : 0 < q 1
    · have hev : (fun p : E2 ↦ if p 1 < 0 then H p else 0) =ᶠ[𝓝 q] fun _ ↦ (0 : V) := by
        have hopen : IsOpen {p : E2 | 0 < p 1} :=
          isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous
        filter_upwards [hopen.mem_nhds hpos] with p hp
        simp [not_lt.mpr hp.le]
      exact (hasFDerivAt_const (0 : V) q).congr_of_eventuallyEq hev
    · have hq0 : q 1 = 0 := le_antisymm (not_lt.mp hpos) (not_lt.mp hneg)
      have hval0 : H q = 0 := hH0 hq0
      have hd0 : fderiv ℝ H q = 0 := hDH0 hq0
      have hHfd : HasFDerivAt H 0 q := hd0 ▸ hH.hasFDerivAt
      rw [hasFDerivAt_iff_isLittleO] at hHfd ⊢
      have hbig : (fun p ↦ (if p 1 < 0 then H p else 0) - (if q 1 < 0 then H q else 0) -
            (0 : E2 →L[ℝ] V) (p - q)) =O[𝓝 q]
          (fun p ↦ H p - H q - (0 : E2 →L[ℝ] V) (p - q)) := by
        refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun p ↦ ?_)
        simp only [hneg, ite_false, hval0, sub_zero, zero_apply, one_mul]
        by_cases hp : p 1 < 0
        · simp [hp]
        · simp [hp]
      exact hbig.trans_isLittleO hHfd

private lemma contDiffAt_one_ite_neg_y {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {U : Set E2} (hU : IsOpen U) {H : E2 → V} (hH : ContDiffOn ℝ 1 H U)
    (hH0 : ∀ q ∈ U, q 1 = 0 → H q = 0)
    (hDH0 : ∀ q ∈ U, q 1 = 0 → fderiv ℝ H q = 0)
    {q : E2} (hq : q ∈ U) :
    ContDiffAt ℝ 1 (fun p : E2 ↦ if p 1 < 0 then H p else 0) q := by
  rw [show (1 : WithTop ℕ∞) = (0 : ℕ) + 1 by norm_num, contDiffAt_succ_iff_hasFDerivAt]
  refine ⟨fun p ↦ if p 1 < 0 then fderiv ℝ H p else 0, ?_, ?_⟩
  · refine ⟨U, hU.mem_nhds hq, fun p hp ↦ ?_⟩
    have hHp : ContDiffAt ℝ 1 H p := hH.contDiffAt (hU.mem_nhds hp)
    exact hasFDerivAt_ite_neg_y (hHp.differentiableAt (by norm_num)) (hH0 p hp) (hDH0 p hp)
  · rw [Nat.cast_zero, contDiffAt_zero]
    refine ⟨U, hU.mem_nhds hq, fun p hp ↦ ?_⟩
    have hHp : ContDiffAt ℝ 1 H p := hH.contDiffAt (hU.mem_nhds hp)
    have hcont : ContinuousAt (fderiv ℝ H) p :=
      (hHp.fderiv_right (m := 0) (by norm_num)).continuousAt
    exact (continuousAt_ite_neg_y hcont (hDH0 p hp)).continuousWithinAt

/-- Relating vanishing of `fderiv ℝ (fderiv ℝ g) x` and `iteratedFDeriv ℝ 2 g x`. -/
lemma fderiv_fderiv_eq_zero_iff_iteratedFDeriv_two {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (g : E → F) (x : E) :
    fderiv ℝ (fderiv ℝ g) x = 0 ↔ iteratedFDeriv ℝ 2 g x = 0 := by
  constructor
  · intro h
    ext m
    have hm : m = ![m 0, m 1] := by ext i; fin_cases i <;> rfl
    rw [hm, iteratedFDeriv_two_apply, h]
    simp
  · intro h
    ext u v
    have hv := congrArg (fun M : ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ E) F ↦ M ![u, v]) h
    simpa [iteratedFDeriv_two_apply] using hv

/-- `C²` half-plane gluing theorem: if `F : E2 → ℝ` is `C²` on an open set `U ⊆ ℝ²` and `F`,
`fderiv ℝ F`, and `iteratedFDeriv ℝ 2 F` all vanish at every point `q ∈ U` with `q 1 = 0`, then
`p ↦ if p 1 < 0 then F p else 0` is `C²` on `U`. -/
theorem contDiffOn_two_ite_neg_y {U : Set E2} (hU : IsOpen U) {F : E2 → ℝ}
    (hF : ContDiffOn ℝ 2 F U)
    (hvan : ∀ q ∈ U, q 1 = 0 →
      F q = 0 ∧ fderiv ℝ F q = 0 ∧ iteratedFDeriv ℝ 2 F q = 0) :
    ContDiffOn ℝ 2 (fun p : E2 ↦ if p 1 < 0 then F p else 0) U := by
  intro q hq
  refine ContDiffAt.contDiffWithinAt ?_
  rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 by norm_num, contDiffAt_succ_iff_hasFDerivAt]
  refine ⟨fun p ↦ if p 1 < 0 then fderiv ℝ F p else 0, ?_, ?_⟩
  · refine ⟨U, hU.mem_nhds hq, fun p hp ↦ ?_⟩
    have hFp : ContDiffAt ℝ 2 F p := hF.contDiffAt (hU.mem_nhds hp)
    exact hasFDerivAt_ite_neg_y (hFp.differentiableAt (by norm_num))
      (fun h ↦ (hvan p hp h).1) (fun h ↦ (hvan p hp h).2.1)
  · rw [Nat.cast_one]
    have hDF : ContDiffOn ℝ 1 (fderiv ℝ F) U := by
      intro p hp
      exact ((hF.contDiffAt (hU.mem_nhds hp)).fderiv_right (m := 1) (by norm_num)).contDiffWithinAt
    exact contDiffAt_one_ite_neg_y hU hDF
      (fun p hp h ↦ (hvan p hp h).2.1)
      (fun p hp h ↦ (fderiv_fderiv_eq_zero_iff_iteratedFDeriv_two F p).mpr (hvan p hp h).2.2)
      hq

/-! ### Order-2 Vanishing under Composition and Multiplication -/

/-- Order-2 vanishing of a composition `g ∘ φ` when `g`, `fderiv ℝ g`, and
`iteratedFDeriv ℝ 2 g` vanish at `φ q`. -/
lemma vanish_order2_comp {g : ℝ × ℝ → ℝ} {φ : E2 → ℝ × ℝ} {q : E2}
    (hg : ContDiffAt ℝ 2 g (φ q)) (hφ : ContDiffAt ℝ 2 φ q)
    (hg0 : g (φ q) = 0) (hg1 : fderiv ℝ g (φ q) = 0) (hg2 : iteratedFDeriv ℝ 2 g (φ q) = 0) :
    (g ∘ φ) q = 0 ∧ fderiv ℝ (g ∘ φ) q = 0 ∧ fderiv ℝ (fderiv ℝ (g ∘ φ)) q = 0 := by
  have hg2' : fderiv ℝ (fderiv ℝ g) (φ q) = 0 :=
    (fderiv_fderiv_eq_zero_iff_iteratedFDeriv_two g (φ q)).mpr hg2
  have hφ_ev : ∀ᶠ p in 𝓝 q, ContDiffAt ℝ 2 φ p := hφ.eventually (by simp)
  have hg_ev : ∀ᶠ p in 𝓝 q, ContDiffAt ℝ 2 g (φ p) :=
    hφ.continuousAt.eventually (hg.eventually (by simp))
  have hfd_ev : fderiv ℝ (g ∘ φ) =ᶠ[𝓝 q] fun p ↦ (fderiv ℝ g (φ p)).comp (fderiv ℝ φ p) := by
    filter_upwards [hφ_ev, hg_ev] with p hpφ hpg
    exact ((hpg.differentiableAt (by norm_num)).hasFDerivAt.comp p
      (hpφ.differentiableAt (by norm_num)).hasFDerivAt).fderiv
  have hfd_q : fderiv ℝ (g ∘ φ) q = 0 := by
    rw [hfd_ev.eq_of_nhds, hg1, ContinuousLinearMap.zero_comp]
  have hDg_diff : DifferentiableAt ℝ (fderiv ℝ g) (φ q) :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hDφ_diff : DifferentiableAt ℝ (fderiv ℝ φ) q :=
    (hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hA : HasFDerivAt (fun p ↦ fderiv ℝ g (φ p)) (0 : E2 →L[ℝ] (ℝ × ℝ →L[ℝ] ℝ)) q := by
    have hcomp := hDg_diff.hasFDerivAt.comp q (hφ.differentiableAt (by norm_num)).hasFDerivAt
    rwa [hg2', ContinuousLinearMap.zero_comp] at hcomp
  have hB : HasFDerivAt (fderiv ℝ φ) (fderiv ℝ (fderiv ℝ φ) q) q := hDφ_diff.hasFDerivAt
  have hcomp_d := hA.clm_comp hB
  have hfd2_q : HasFDerivAt (fderiv ℝ (g ∘ φ)) (0 : E2 →L[ℝ] (E2 →L[ℝ] ℝ)) q := by
    refine (hcomp_d.congr_of_eventuallyEq hfd_ev).congr_fderiv ?_
    ext v w
    simp [hg1]
  exact ⟨hg0, hfd_q, hfd2_q.fderiv⟩

/-- Order-2 vanishing of a product `p ↦ g (φ p) * h p` at `q` when `g`, `fderiv ℝ g`, and
`iteratedFDeriv ℝ 2 g` vanish at `φ q`. -/
theorem vanish_order2_comp_mul {g : ℝ × ℝ → ℝ} {φ : E2 → ℝ × ℝ} {h : E2 → ℝ} {q : E2}
    (hg : ContDiffAt ℝ 2 g (φ q)) (hφ : ContDiffAt ℝ 2 φ q) (hh : ContDiffAt ℝ 2 h q)
    (hg0 : g (φ q) = 0) (hg1 : fderiv ℝ g (φ q) = 0) (hg2 : iteratedFDeriv ℝ 2 g (φ q) = 0) :
    (g (φ q) * h q) = 0 ∧
      fderiv ℝ (fun p ↦ g (φ p) * h p) q = 0 ∧
      iteratedFDeriv ℝ 2 (fun p ↦ g (φ p) * h p) q = 0 := by
  let u : E2 → ℝ := g ∘ φ
  have hu_cd : ContDiffAt ℝ 2 u q := hg.comp q hφ
  obtain ⟨hu0, hu1, hu2⟩ := vanish_order2_comp hg hφ hg0 hg1 hg2
  have hu_ev : ∀ᶠ p in 𝓝 q, ContDiffAt ℝ 2 u p := hu_cd.eventually (by simp)
  have hh_ev : ∀ᶠ p in 𝓝 q, ContDiffAt ℝ 2 h p := hh.eventually (by simp)
  have hfd_ev : fderiv ℝ (fun p ↦ u p * h p) =ᶠ[𝓝 q]
      fun p ↦ u p • fderiv ℝ h p + h p • fderiv ℝ u p := by
    filter_upwards [hu_ev, hh_ev] with p hpu hph
    exact ((hpu.differentiableAt (by norm_num)).hasFDerivAt.mul
      (hph.differentiableAt (by norm_num)).hasFDerivAt).fderiv
  have hfd_q : fderiv ℝ (fun p ↦ u p * h p) q = 0 := by
    rw [hfd_ev.eq_of_nhds]
    change (g ∘ φ) q • fderiv ℝ h q + h q • fderiv ℝ (g ∘ φ) q = 0
    rw [hu0, hu1]
    simp
  have hDu_d : HasFDerivAt (fderiv ℝ u) (0 : E2 →L[ℝ] (E2 →L[ℝ] ℝ)) q :=
    hu2 ▸ ((hu_cd.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  have hDh_d : HasFDerivAt (fderiv ℝ h) (fderiv ℝ (fderiv ℝ h) q) q :=
    ((hh.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  have hu_d : HasFDerivAt u (0 : E2 →L[ℝ] ℝ) q :=
    hu1 ▸ (hu_cd.differentiableAt (by norm_num)).hasFDerivAt
  have hh_d : HasFDerivAt h (fderiv ℝ h q) q := (hh.differentiableAt (by norm_num)).hasFDerivAt
  have hterm1 : HasFDerivAt (fun p ↦ u p • fderiv ℝ h p) (0 : E2 →L[ℝ] (E2 →L[ℝ] ℝ)) q := by
    have hsm : HasFDerivAt (fun p ↦ u p • fderiv ℝ h p)
        (u q • fderiv ℝ (fderiv ℝ h) q +
          (0 : E2 →L[ℝ] ℝ).smulRight (fderiv ℝ h q)) q := hu_d.smul hDh_d
    refine hsm.congr_fderiv ?_
    ext v w
    change (g ∘ φ) q * fderiv ℝ (fderiv ℝ h) q v w + (0 : E2 →L[ℝ] ℝ) v * fderiv ℝ h q w = 0
    simp [hg0]
  have hterm2 : HasFDerivAt (fun p ↦ h p • fderiv ℝ u p) (0 : E2 →L[ℝ] (E2 →L[ℝ] ℝ)) q := by
    have hsm : HasFDerivAt (fun p ↦ h p • fderiv ℝ u p)
        (h q • (0 : E2 →L[ℝ] (E2 →L[ℝ] ℝ)) +
          (fderiv ℝ h q).smulRight (fderiv ℝ u q)) q := hh_d.smul hDu_d
    refine hsm.congr_fderiv ?_
    ext v w
    change h q * (0 : E2 →L[ℝ] (E2 →L[ℝ] ℝ)) v w + fderiv ℝ h q v * fderiv ℝ (g ∘ φ) q w = 0
    simp [hu1]
  have hsum : HasFDerivAt (fderiv ℝ (fun p ↦ u p * h p)) (0 : E2 →L[ℝ] (E2 →L[ℝ] ℝ)) q := by
    have h1 := (hterm1.add hterm2).congr_of_eventuallyEq hfd_ev
    simpa only [add_zero] using h1
  refine ⟨by simp [hg0], hfd_q, ?_⟩
  exact (fderiv_fderiv_eq_zero_iff_iteratedFDeriv_two _ q).mp hsum.fderiv

/-! ### `L²(Ω)` Membership for Globally `C²` Functions and Operator Linearity -/

/-- The gradient of any globally `C²` function `φ : E2 → ℝ` is continuous on `ℝ²`. -/
lemma continuous_gradient_of_contDiff {φ : E2 → ℝ} (hφ : ContDiff ℝ 2 φ) :
    Continuous (∇ φ) := by
  have hfd : Continuous (fderiv ℝ φ) := (hφ.fderiv_right (m := 0) (by norm_num)).continuous
  exact (InnerProductSpace.toDual ℝ E2).symm.continuous.comp hfd

/-- The Laplacian of any globally `C²` function `φ : E2 → ℝ` is continuous on `ℝ²`. -/
lemma continuous_laplacian_of_contDiff {φ : E2 → ℝ} (hφ : ContDiff ℝ 2 φ) :
    Continuous (Δ φ) := by
  have h2 : Continuous (iteratedFDeriv ℝ 2 φ) := hφ.continuous_iteratedFDeriv le_rfl
  have hlap := InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis
    φ (EuclideanSpace.basisFun (Fin 2) ℝ)
  rw [hlap]
  simp_rw [Fin.sum_univ_two]
  let ev0 : ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ E2) ℝ →L[ℝ] ℝ :=
    ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ E2) ℝ
      ![(EuclideanSpace.basisFun (Fin 2) ℝ) 0, (EuclideanSpace.basisFun (Fin 2) ℝ) 0]
  let ev1 : ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ E2) ℝ →L[ℝ] ℝ :=
    ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ E2) ℝ
      ![(EuclideanSpace.basisFun (Fin 2) ℝ) 1, (EuclideanSpace.basisFun (Fin 2) ℝ) 1]
  exact (ev0.continuous.comp h2).add (ev1.continuous.comp h2)

/-- Square-integrability of `∇ φ` on any bounded open domain `Ω ⊂ ℝ²` for `φ ∈ C²(ℝ²)`. -/
theorem memLp_grad_of_contDiff {Ω : Opens E2} (hb : Bornology.IsBounded (Ω : Set E2))
    {φ : E2 → ℝ} (hφ : ContDiff ℝ 2 φ) :
    MemLp (∇ φ) 2 (volume.restrict (Ω : Set E2)) := by
  have hfin : IsFiniteMeasure (volume.restrict (Ω : Set E2)) :=
    ⟨by simpa using hb.measure_lt_top⟩
  have hcont : Continuous (∇ φ) := continuous_gradient_of_contDiff hφ
  obtain ⟨C, hC⟩ := hb.isCompact_closure.exists_bound_of_continuousOn hcont.continuousOn
  refine MemLp.of_bound hcont.aestronglyMeasurable C ?_
  filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with p hp
  exact hC p (subset_closure hp)

/-- Square-integrability of `Δ φ` on any bounded open domain `Ω ⊂ ℝ²` for `φ ∈ C²(ℝ²)`. -/
theorem memLp_laplacian_of_contDiff {Ω : Opens E2} (hb : Bornology.IsBounded (Ω : Set E2))
    {φ : E2 → ℝ} (hφ : ContDiff ℝ 2 φ) :
    MemLp (Δ φ) 2 (volume.restrict (Ω : Set E2)) := by
  have hfin : IsFiniteMeasure (volume.restrict (Ω : Set E2)) :=
    ⟨by simpa using hb.measure_lt_top⟩
  have hcont : Continuous (Δ φ) := continuous_laplacian_of_contDiff hφ
  obtain ⟨C, hC⟩ := hb.isCompact_closure.exists_bound_of_continuousOn hcont.continuousOn
  refine MemLp.of_bound hcont.aestronglyMeasurable C ?_
  filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with p hp
  exact hC p (subset_closure hp)

/-- Pointwise additivity of `convectionDiffOp ε` on `C²` functions at a point `p ∈ ℝ²`. -/
theorem convectionDiffOp_add (ε : ℝ) {u v : E2 → ℝ} {p : E2}
    (hu : ContDiffAt ℝ 2 u p) (hv : ContDiffAt ℝ 2 v p) :
    convectionDiffOp ε (fun x ↦ u x + v x) p =
      convectionDiffOp ε u p + convectionDiffOp ε v p := by
  have hlap : Δ (fun x ↦ u x + v x) p = Δ u p + Δ v p := by
    have h1 := InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis
      (fun x ↦ u x + v x) (EuclideanSpace.basisFun (Fin 2) ℝ)
    have h2 := InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis
      u (EuclideanSpace.basisFun (Fin 2) ℝ)
    have h3 := InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis
      v (EuclideanSpace.basisFun (Fin 2) ℝ)
    have hit : iteratedFDeriv ℝ 2 (fun x ↦ u x + v x) p =
        iteratedFDeriv ℝ 2 u p + iteratedFDeriv ℝ 2 v p := by
      ext m
      have hm : m = ![m 0, m 1] := by ext i; fin_cases i <;> rfl
      rw [hm, iteratedFDeriv_two_apply, add_apply,
        iteratedFDeriv_two_apply, iteratedFDeriv_two_apply]
      have hu_ev : ∀ᶠ x in 𝓝 p, ContDiffAt ℝ 2 u x := hu.eventually (by simp)
      have hv_ev : ∀ᶠ x in 𝓝 p, ContDiffAt ℝ 2 v x := hv.eventually (by simp)
      have hfd_ev : fderiv ℝ (fun x ↦ u x + v x) =ᶠ[𝓝 p] fun x ↦ fderiv ℝ u x + fderiv ℝ v x := by
        filter_upwards [hu_ev, hv_ev] with x hxu hxv
        exact ((hxu.differentiableAt (by norm_num)).hasFDerivAt.add
          (hxv.differentiableAt (by norm_num)).hasFDerivAt).fderiv
      have hDu : DifferentiableAt ℝ (fderiv ℝ u) p :=
        (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
      have hDv : DifferentiableAt ℝ (fderiv ℝ v) p :=
        (hv.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
      have hfd2 : fderiv ℝ (fderiv ℝ (fun x ↦ u x + v x)) p =
          fderiv ℝ (fderiv ℝ u) p + fderiv ℝ (fderiv ℝ v) p :=
        ((hDu.hasFDerivAt.add hDv.hasFDerivAt).congr_of_eventuallyEq hfd_ev).fderiv
      rw [hfd2]
      simp
    simp only [h1, h2, h3, hit, add_apply, Finset.sum_add_distrib]
  have hpy : partialY (fun x ↦ u x + v x) p = partialY u p + partialY v p := by
    rw [partialY_apply, partialY_apply, partialY_apply]
    have hcurve : HasDerivAt (fun y ↦ mkE2 (p 0) y) (prodToE2CLE (0, 1)) (p 1) := by
      have h1 : HasDerivAt (fun y : ℝ ↦ (p 0, y)) (0, (1 : ℝ)) (p 1) :=
        (hasDerivAt_const (p 1) (p 0)).prodMk (hasDerivAt_id (p 1))
      exact prodToE2CLE.hasFDerivAt.comp_hasDerivAt (p 1) h1
    have hu_d : HasFDerivAt u (fderiv ℝ u p) (mkE2 (p 0) (p 1)) := by
      rw [mkE2_eta]; exact (hu.differentiableAt (by norm_num)).hasFDerivAt
    have hv_d : HasFDerivAt v (fderiv ℝ v p) (mkE2 (p 0) (p 1)) := by
      rw [mkE2_eta]; exact (hv.differentiableAt (by norm_num)).hasFDerivAt
    have hdu := hu_d.comp_hasDerivAt (p 1) hcurve
    have hdv := hv_d.comp_hasDerivAt (p 1) hcurve
    have hsum := hdu.add hdv
    change deriv (u ∘ mkE2 (p 0) + v ∘ mkE2 (p 0)) (p 1) =
      deriv (u ∘ mkE2 (p 0)) (p 1) + deriv (v ∘ mkE2 (p 0)) (p 1)
    rw [hsum.deriv, hdu.deriv, hdv.deriv]
  rw [convectionDiffOp_apply, convectionDiffOp_apply, convectionDiffOp_apply, hlap, hpy]
  ring

end Papers.arxiv_2312_03295
