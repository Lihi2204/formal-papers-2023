module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian J. Eckhardt, Patrick Kappl, Anna
   Kauch, Karsten Held, "A functional-analysis derivation of the parquet equation",
   arXiv:2305.16050 (v2), https://arxiv.org/abs/2305.16050, DOI:
   https://doi.org/10.21468/SciPostPhys.15.5.203. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Data.Set.Function
public import Papers.arxiv_2305_16050.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# First Legendre Transform, Dyson Equation, and 1PI Decompositions

Formalization of Sections 2–3 of `Paper.tex` (arXiv:2305.16050v2):
a reusable finite-dimensional strictly-convex Legendre diffeomorphism theorem
(`openConvex_pairing_diffeo`), connected `n`-point Green's functions `G₁`–`G₄`, the first Legendre
transform `Λ₁`, 1PI vertex functions `C₁`–`C₄`, the self-energy `Σ`, the first Legendre
property (Eq. 12), the inverse second-derivative identity and Dyson equation (Eqs. 13–16), the
1PI decompositions of `G₃` and `G₄` (Eqs. 17–18), and vanishing of odd correlators in even theories
at zero source field.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2305_16050.openConvex_pairing_diffeo`: finite-dimensional diffeomorphism theorem
  for strictly convex `C^2` functions paired via a continuous bilinear form on an open convex set.
* `Papers.arxiv_2305_16050.fieldGrad`, `Papers.arxiv_2305_16050.invFieldGrad`,
  `Papers.arxiv_2305_16050.Lambda1`: field-space gradient, canonical inverse, and first Legendre
  transform `Λ₁`.
* `Papers.arxiv_2305_16050.connectedGreen1` .. `Papers.arxiv_2305_16050.connectedGreen4`,
  `Papers.arxiv_2305_16050.connectedGreen2Matrix`: connected Green's functions `G₁`–`G₄`.
* `Papers.arxiv_2305_16050.onePIVertex1` .. `Papers.arxiv_2305_16050.onePIVertex4`,
  `Papers.arxiv_2305_16050.onePIVertex2Matrix`, `Papers.arxiv_2305_16050.selfEnergy`:
  1PI vertex functions `C₁`–`C₄` and self-energy `Σ`.
* `Papers.arxiv_2305_16050.dE_Lambda1`,
  `Papers.arxiv_2305_16050.inverseSecondDerivatives_field`,
  `Papers.arxiv_2305_16050.connectedGreen2Matrix_eq_neg_inv_onePIVertex2Matrix`,
  `Papers.arxiv_2305_16050.dysonEquation`: first Legendre property and Dyson equation.
* `Papers.arxiv_2305_16050.connectedGreen3_via_onePI`,
  `Papers.arxiv_2305_16050.connectedGreen4_via_onePI`: 1PI tree/chain expansions for `G₃`, `G₄`.

## Source correspondence

Corresponds to Sections 2 and 3 (`eq:definitionBeta` through `eq:beta4ViaGammas`) of
`Paper.tex` (arXiv:2305.16050v2).

## Formalization Notes

See `README.md#formalization-notes`. None in this module.
-/

public section

noncomputable section

open Filter Matrix Metric Set Topology
open scoped RealInnerProductSpace ContDiff

namespace Papers.arxiv_2305_16050

/-! ### 1. Finite-Dimensional Strictly-Convex Pairing Diffeomorphism -/

section PairingDiffeo

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- If `f` is `C^2` on an open convex set `U` with `Pairing (grad x) v = fderiv ℝ f x v` and
positive-definite second derivative along non-zero directions, then `grad` is injective on `U`. -/
theorem pairing_grad_injOn (Pairing : E →L[ℝ] E →L[ℝ] ℝ) {U : Set E} (hU_open : IsOpen U)
    (hU_conv : Convex ℝ U) {f : E → ℝ} {grad : E → E} (hf : ContDiffOn ℝ 2 f U)
    (hgrad : ∀ x ∈ U, ∀ v, Pairing (grad x) v = fderiv ℝ f x v)
    (hhess : ∀ x ∈ U, ∀ v ≠ 0, 0 < fderiv ℝ (fun y ↦ fderiv ℝ f y v) x v) :
    Set.InjOn grad U := by
  intro x hx y hy hxy
  by_contra hne
  have hv : y - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  let γ : ℝ → E := fun t ↦ (1 - t) • x + t • y
  let ψ : ℝ → ℝ := fun t ↦ fderiv ℝ f (γ t) (y - x)
  have hγ_mem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ U := fun t ht ↦
    hU_conv hx hy (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (y - x) t := fun t ↦ by
    have heq : γ = fun s : ℝ ↦ x + s • (y - x) := by
      ext s
      simp only [γ, sub_smul, one_smul, smul_sub]
      abel
    rw [heq]
    simpa using ((hasDerivAt_id t).smul_const (y - x)).const_add x
  have hf_diff2 : ∀ z ∈ U, DifferentiableAt ℝ (fun w ↦ fderiv ℝ f w (y - x)) z := fun z hz ↦ by
    have hfd : DifferentiableAt ℝ (fderiv ℝ f) z :=
      ((hf.contDiffAt (hU_open.mem_nhds hz)).fderiv_right (m := 1)
        (by norm_num)).differentiableAt one_ne_zero
    exact (ContinuousLinearMap.apply ℝ ℝ (y - x)).differentiableAt.comp z hfd
  have hψ_deriv : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt ψ (fderiv ℝ (fun w ↦ fderiv ℝ f w (y - x)) (γ t) (y - x)) t := fun t ht ↦
    (hf_diff2 (γ t) (hγ_mem t ht)).hasFDerivAt.comp_hasDerivAt t (hγ_deriv t)
  have hψ_cont : ContinuousOn ψ (Icc (0 : ℝ) 1) := fun t ht ↦
    (hψ_deriv t ht).continuousAt.continuousWithinAt
  have hψ_pos : ∀ t ∈ interior (Icc (0 : ℝ) 1), 0 < deriv ψ t := fun t ht ↦ by
    have ht_icc : t ∈ Icc (0 : ℝ) 1 := interior_subset ht
    rw [(hψ_deriv t ht_icc).deriv]
    exact hhess (γ t) (hγ_mem t ht_icc) (y - x) hv
  have hmono : StrictMonoOn ψ (Icc (0 : ℝ) 1) :=
    strictMonoOn_of_deriv_pos (convex_Icc 0 1) hψ_cont hψ_pos
  have h01 : ψ 0 < ψ 1 := hmono ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_lt_one
  have h0 : ψ 0 = Pairing (grad x) (y - x) := by
    simp only [ψ, γ, sub_zero, zero_smul, one_smul, add_zero]
    exact (hgrad x hx (y - x)).symm
  have h1 : ψ 1 = Pairing (grad y) (y - x) := by
    simp only [ψ, γ, sub_self, zero_smul, one_smul, zero_add]
    exact (hgrad y hy (y - x)).symm
  rw [h0, h1, hxy] at h01
  exact lt_irrefl _ h01

private lemma pairing_fderiv_grad_bijective (Pairing : E →L[ℝ] E →L[ℝ] ℝ) {U : Set E}
    (hU_open : IsOpen U) {f : E → ℝ} {grad : E → E} {m : ℕ∞ω} (hm : 1 ≤ m)
    (hgrad_sm : ContDiffOn ℝ m grad U)
    (hgrad : ∀ x ∈ U, ∀ v, Pairing (grad x) v = fderiv ℝ f x v)
    (hhess : ∀ x ∈ U, ∀ v ≠ 0, 0 < fderiv ℝ (fun y ↦ fderiv ℝ f y v) x v)
    {x : E} (hx : x ∈ U) :
    Function.Bijective (fderiv ℝ grad x) := by
  have hm0 : m ≠ 0 := (lt_of_lt_of_le zero_lt_one hm).ne'
  have hgrad_diff : DifferentiableAt ℝ grad x :=
    (hgrad_sm.contDiffAt (hU_open.mem_nhds hx)).differentiableAt hm0
  have hinj : Function.Injective (fderiv ℝ grad x).toLinearMap := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    by_contra hv0
    have hev : (fun y ↦ Pairing (grad y) v) =ᶠ[𝓝 x] (fun y ↦ fderiv ℝ f y v) := by
      filter_upwards [hU_open.mem_nhds hx] with y hy
      exact hgrad y hy v
    have hcomp : HasFDerivAt (fun y ↦ (Pairing.flip v) (grad y))
        ((Pairing.flip v).comp (fderiv ℝ grad x)) x :=
      (Pairing.flip v).hasFDerivAt.comp x hgrad_diff.hasFDerivAt
    have hfd_eq : fderiv ℝ (fun y ↦ Pairing (grad y) v) x =
        fderiv ℝ (fun y ↦ fderiv ℝ f y v) x := hev.fderiv_eq
    have hval : Pairing (fderiv ℝ grad x v) v = fderiv ℝ (fun y ↦ fderiv ℝ f y v) x v := by
      have h1 := DFunLike.congr_fun hcomp.fderiv v
      have h2 := DFunLike.congr_fun hfd_eq v
      simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply] using
        h1.symm.trans h2
    have hzero : Pairing (fderiv ℝ grad x v) v = 0 := by
      change Pairing ((fderiv ℝ grad x).toLinearMap v) v = 0
      rw [hv, map_zero, zero_apply]
    have hpos := hhess x hx v hv0
    linarith
  exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

/-- Continuous linear equivalence lifting `fderiv ℝ grad x` on `U`. -/
def pairingGradEquiv (Pairing : E →L[ℝ] E →L[ℝ] ℝ) {U : Set E} (hU_open : IsOpen U)
    {f : E → ℝ} {grad : E → E} {m : ℕ∞ω} (hm : 1 ≤ m) (hgrad_sm : ContDiffOn ℝ m grad U)
    (hgrad : ∀ x ∈ U, ∀ v, Pairing (grad x) v = fderiv ℝ f x v)
    (hhess : ∀ x ∈ U, ∀ v ≠ 0, 0 < fderiv ℝ (fun y ↦ fderiv ℝ f y v) x v)
    {x : E} (hx : x ∈ U) : E ≃L[ℝ] E :=
  (LinearEquiv.ofBijective (fderiv ℝ grad x).toLinearMap
    (pairing_fderiv_grad_bijective Pairing hU_open hm hgrad_sm hgrad
      hhess hx)).toContinuousLinearEquiv

theorem pairingGradEquiv_toCLM (Pairing : E →L[ℝ] E →L[ℝ] ℝ) {U : Set E} (hU_open : IsOpen U)
    {f : E → ℝ} {grad : E → E} {m : ℕ∞ω} (hm : 1 ≤ m) (hgrad_sm : ContDiffOn ℝ m grad U)
    (hgrad : ∀ x ∈ U, ∀ v, Pairing (grad x) v = fderiv ℝ f x v)
    (hhess : ∀ x ∈ U, ∀ v ≠ 0, 0 < fderiv ℝ (fun y ↦ fderiv ℝ f y v) x v)
    {x : E} (hx : x ∈ U) :
    ((pairingGradEquiv Pairing hU_open hm hgrad_sm hgrad hhess hx : E ≃L[ℝ] E) : E →L[ℝ] E) =
      fderiv ℝ grad x := by
  ext v
  rfl

/-- On an open convex domain `U`, a `C^2` function whose gradient wrt `Pairing` has
positive-definite directional Hessian yields a `C^m` diffeomorphism `grad : U → grad '' U`. -/
theorem openConvex_pairing_diffeo (Pairing : E →L[ℝ] E →L[ℝ] ℝ) {U : Set E}
    (hU_open : IsOpen U) (hU_conv : Convex ℝ U) {f : E → ℝ} {grad : E → E} {m : ℕ∞ω}
    (hm : 1 ≤ m) (hf : ContDiffOn ℝ 2 f U) (hgrad_sm : ContDiffOn ℝ m grad U)
    (hgrad : ∀ x ∈ U, ∀ v, Pairing (grad x) v = fderiv ℝ f x v)
    (hhess : ∀ x ∈ U, ∀ v ≠ 0, 0 < fderiv ℝ (fun y ↦ fderiv ℝ f y v) x v) :
    Set.InjOn grad U ∧
    IsOpen (grad '' U) ∧
    ContDiffOn ℝ m (Function.invFunOn grad U) (grad '' U) ∧
    (∀ y ∈ grad '' U,
      Function.invFunOn grad U y ∈ U ∧ grad (Function.invFunOn grad U y) = y) ∧
    (∀ x ∈ U, Function.invFunOn grad U (grad x) = x) ∧
    (∀ x ∈ U, DifferentiableAt ℝ (Function.invFunOn grad U) (grad x) ∧
      (fderiv ℝ grad x).comp (fderiv ℝ (Function.invFunOn grad U) (grad x)) =
        ContinuousLinearMap.id ℝ E ∧
      (fderiv ℝ (Function.invFunOn grad U) (grad x)).comp (fderiv ℝ grad x) =
        ContinuousLinearMap.id ℝ E) := by
  have hm0 : m ≠ 0 := (lt_of_lt_of_le zero_lt_one hm).ne'
  have hinj : Set.InjOn grad U :=
    pairing_grad_injOn Pairing hU_open hU_conv hf hgrad hhess
  have hinv_mem : ∀ y ∈ grad '' U, Function.invFunOn grad U y ∈ U := fun y hy ↦
    Function.invFunOn_mem hy
  have hgrad_inv : ∀ y ∈ grad '' U, grad (Function.invFunOn grad U y) = y := fun y hy ↦
    Function.invFunOn_eq hy
  have hinv_grad : ∀ x ∈ U, Function.invFunOn grad U (grad x) = x := fun x hx ↦
    hinj (Function.invFunOn_apply_mem hx) hx (Function.invFunOn_apply_eq hx)
  have hstrict_at : ∀ x ∈ U, ∀ hx : x ∈ U,
      HasStrictFDerivAt grad
        ((pairingGradEquiv Pairing hU_open hm hgrad_sm hgrad hhess hx : E ≃L[ℝ] E) :
          E →L[ℝ] E) x := by
    intro x _ hx
    have hcd : ContDiffAt ℝ m grad x := hgrad_sm.contDiffAt (hU_open.mem_nhds hx)
    have hfd : HasFDerivAt grad
        ((pairingGradEquiv Pairing hU_open hm hgrad_sm hgrad hhess hx : E ≃L[ℝ] E) :
          E →L[ℝ] E) x := by
      rw [pairingGradEquiv_toCLM]
      exact (hcd.differentiableAt hm0).hasFDerivAt
    exact hcd.hasStrictFDerivAt hfd hm0
  have himg_open : IsOpen (grad '' U) := by
    rw [isOpen_iff_mem_nhds]
    rintro y ⟨x, hx, rfl⟩
    have hmap := (hstrict_at x hx hx).map_nhds_eq_of_equiv
    rw [← hmap]
    exact Filter.image_mem_map (hU_open.mem_nhds hx)
  have hinv_deriv_at : ∀ x ∈ U, ∀ hx : x ∈ U,
      HasStrictFDerivAt (Function.invFunOn grad U)
        ((pairingGradEquiv Pairing hU_open hm hgrad_sm hgrad hhess hx).symm :
          E →L[ℝ] E) (grad x) := by
    intro x _ hx
    refine (hstrict_at x hx hx).to_local_left_inverse ?_
    filter_upwards [hU_open.mem_nhds hx] with z hz
    exact hinv_grad z hz
  have hinv_sm : ContDiffOn ℝ m (Function.invFunOn grad U) (grad '' U) := by
    rw [himg_open.contDiffOn_iff]
    intro y hy
    have hx : Function.invFunOn grad U y ∈ U := hinv_mem y hy
    have hcd : ContDiffAt ℝ m grad (Function.invFunOn grad U y) :=
      hgrad_sm.contDiffAt (hU_open.mem_nhds hx)
    let L := pairingGradEquiv Pairing hU_open hm hgrad_sm hgrad hhess hx
    have hfd : HasFDerivAt grad (L : E →L[ℝ] E) (Function.invFunOn grad U y) := by
      rw [pairingGradEquiv_toCLM]
      exact (hcd.differentiableAt hm0).hasFDerivAt
    have hloc := hcd.to_localInverse hfd hm0
    have hev : Function.invFunOn grad U =ᶠ[𝓝 (grad (Function.invFunOn grad U y))]
        hcd.localInverse hfd hm0 :=
      (hcd.hasStrictFDerivAt hfd hm0).localInverse_unique (g := Function.invFunOn grad U)
        (by filter_upwards [hU_open.mem_nhds hx] with z hz; exact hinv_grad z hz)
    have hcd_y : ContDiffAt ℝ m (Function.invFunOn grad U)
        (grad (Function.invFunOn grad U y)) := hloc.congr_of_eventuallyEq hev
    rwa [hgrad_inv y hy] at hcd_y
  refine ⟨hinj, himg_open, hinv_sm, fun y hy ↦ ⟨hinv_mem y hy, hgrad_inv y hy⟩, hinv_grad, ?_⟩
  intro x hx
  let L := pairingGradEquiv Pairing hU_open hm hgrad_sm hgrad hhess hx
  have hsinv := hinv_deriv_at x hx hx
  have hdiff_inv : DifferentiableAt ℝ (Function.invFunOn grad U) (grad x) :=
    hsinv.hasFDerivAt.differentiableAt
  have hfd_inv : fderiv ℝ (Function.invFunOn grad U) (grad x) = (L.symm : E →L[ℝ] E) :=
    hsinv.hasFDerivAt.fderiv
  have hfd_grad : fderiv ℝ grad x = (L : E →L[ℝ] E) :=
    (pairingGradEquiv_toCLM Pairing hU_open hm hgrad_sm hgrad hhess hx).symm
  refine ⟨hdiff_inv, ?_, ?_⟩
  · rw [hfd_grad, hfd_inv]
    ext v
    simp
  · rw [hfd_grad, hfd_inv]
    ext v
    simp

end PairingDiffeo

/-! ### 2. Field-Space Derivative Helpers and Matrix Inversion Differentiation -/

section FieldDerivExtra

variable {p : ℕ}

theorem dE_const (c : ℝ) (a : Fin p) (x : FieldSpace p) : dE (fun _ ↦ c) a x = 0 := by
  rw [dE_def, fderiv_fun_const]
  rfl

theorem dE_congr_of_eventuallyEq {f g : FieldSpace p → ℝ} {x : FieldSpace p}
    (h : f =ᶠ[𝓝 x] g) (a : Fin p) : dE f a x = dE g a x := by
  rw [dE_def, dE_def, h.fderiv_eq]

theorem dE_sum {ι : Type*} (s : Finset ι) (f : ι → FieldSpace p → ℝ) {x : FieldSpace p}
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) x) (a : Fin p) :
    dE (fun y ↦ ∑ i ∈ s, f i y) a x = ∑ i ∈ s, dE (f i) a x := by
  rw [dE_def, fderiv_fun_sum hf, sum_apply]
  simp only [dE_def]

theorem dE_comp {F : FieldSpace p → ℝ} {Φ : FieldSpace p → FieldSpace p} {x : FieldSpace p}
    (hF : DifferentiableAt ℝ F (Φ x)) (hΦ : DifferentiableAt ℝ Φ x) (a : Fin p) :
    dE (fun y ↦ F (Φ y)) a x = ∑ g : Fin p, dE (fun y ↦ Φ y g) a x * dE F g (Φ x) := by
  rw [dE_def]
  change fderiv ℝ (F ∘ Φ) x (eVec a) = _
  rw [fderiv_comp x hF hΦ, ContinuousLinearMap.comp_apply, fderiv_fieldSpace_apply]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  congr 1
  have hp := (EuclideanSpace.proj g).hasFDerivAt.comp x hΦ.hasFDerivAt
  rw [dE_def]
  exact (DFunLike.congr_fun hp.fderiv (eVec a)).symm

theorem dE_dE_dE_swap₁₂ {f : FieldSpace p → ℝ} {x : FieldSpace p} (hf : ContDiffAt ℝ 3 f x)
    (a b c : Fin p) :
    dE (fun y ↦ dE (dE f a) b y) c x = dE (fun y ↦ dE (dE f b) a y) c x := by
  apply dE_congr_of_eventuallyEq
  filter_upwards [hf.eventually (by simp)] with y hy
  exact dE_comm (hy.of_le (by norm_num)) a b

theorem dE_dE_dE_swap₂₃ {f : FieldSpace p → ℝ} {x : FieldSpace p} (hf : ContDiffAt ℝ 3 f x)
    (a b c : Fin p) :
    dE (fun y ↦ dE (dE f a) b y) c x = dE (fun y ↦ dE (dE f a) c y) b x :=
  dE_comm (contDiffAt_dE (m := 2) hf a) b c

theorem dE_dE_dE_swap₁₃ {f : FieldSpace p → ℝ} {x : FieldSpace p} (hf : ContDiffAt ℝ 3 f x)
    (a b c : Fin p) :
    dE (fun y ↦ dE (dE f a) b y) c x = dE (fun y ↦ dE (dE f c) b y) a x := by
  rw [dE_dE_dE_swap₁₂ hf, dE_dE_dE_swap₂₃ hf, dE_dE_dE_swap₁₂ hf]

private lemma dE_mul4 {f₁ f₂ f₃ f₄ : FieldSpace p → ℝ} {x : FieldSpace p}
    (h₁ : DifferentiableAt ℝ f₁ x) (h₂ : DifferentiableAt ℝ f₂ x)
    (h₃ : DifferentiableAt ℝ f₃ x) (h₄ : DifferentiableAt ℝ f₄ x) (d : Fin p) :
    dE (fun y ↦ f₁ y * f₂ y * f₃ y * f₄ y) d x =
      dE f₁ d x * f₂ x * f₃ x * f₄ x +
      f₁ x * dE f₂ d x * f₃ x * f₄ x +
      f₁ x * f₂ x * dE f₃ d x * f₄ x +
      f₁ x * f₂ x * f₃ x * dE f₄ d x := by
  have h12 : dE (fun y ↦ f₁ y * f₂ y) d x = dE f₁ d x * f₂ x + f₁ x * dE f₂ d x :=
    dE_mul h₁ h₂ d
  have h123 : dE (fun y ↦ (f₁ y * f₂ y) * f₃ y) d x =
      dE (fun y ↦ f₁ y * f₂ y) d x * f₃ x + (f₁ x * f₂ x) * dE f₃ d x :=
    dE_mul (h₁.mul h₂) h₃ d
  have h1234 : dE (fun y ↦ (f₁ y * f₂ y * f₃ y) * f₄ y) d x =
      dE (fun y ↦ f₁ y * f₂ y * f₃ y) d x * f₄ x + (f₁ x * f₂ x * f₃ x) * dE f₄ d x :=
    dE_mul ((h₁.mul h₂).mul h₃) h₄ d
  rw [h1234, h123, h12]
  ring

/-- Standalone helper for differentiating a local invertible matrix identity `A y * B y = -1`
along `dE`: `∂_c A_{ab} = ∑_{e,f} A_{ae} (∂_c B_{ef}) A_{fb}`. -/
theorem matrix_mul_neg_eq_one_partial {A B : FieldSpace p → Matrix (Fin p) (Fin p) ℝ}
    {v₁ : FieldSpace p} (hAB_nhds : ∀ᶠ y in 𝓝 v₁, A y * B y = -1)
    (hA_diff : ∀ i j : Fin p, DifferentiableAt ℝ (fun y ↦ A y i j) v₁)
    (hB_diff : ∀ i j : Fin p, DifferentiableAt ℝ (fun y ↦ B y i j) v₁)
    (a b c : Fin p) :
    dE (fun y ↦ A y a b) c v₁ =
      ∑ e : Fin p, ∑ f : Fin p,
        A v₁ a e * dE (fun y ↦ B y e f) c v₁ * A v₁ f b := by
  have hAB : A v₁ * B v₁ = -1 := hAB_nhds.self_of_nhds
  have hAnegB : A v₁ * (-B v₁) = 1 := by rw [Matrix.mul_neg, hAB, neg_neg]
  have hBnegA : B v₁ * (-A v₁) = 1 := by
    have h := mul_eq_one_comm.mp hAnegB
    simpa [Matrix.neg_mul, Matrix.mul_neg] using h
  have hBA_entry : ∀ e : Fin p, ∑ j : Fin p, B v₁ e j * (-A v₁ j b) = if e = b then 1 else 0 :=
    fun e ↦ by
      have h := congrFun (congrFun hBnegA e) b
      simpa [Matrix.mul_apply, Matrix.one_apply] using h
  have hdiff_row : ∀ j : Fin p,
      ∑ k : Fin p, (dE (fun y ↦ A y a k) c v₁ * B v₁ k j +
        A v₁ a k * dE (fun y ↦ B y k j) c v₁) = 0 := fun j ↦ by
    have hev : (fun y ↦ ∑ k : Fin p, A y a k * B y k j) =ᶠ[𝓝 v₁]
        fun _ ↦ -((1 : Matrix (Fin p) (Fin p) ℝ) a j) := by
      filter_upwards [hAB_nhds] with y hy
      have h := congrFun (congrFun hy a) j
      simpa [Matrix.mul_apply, Matrix.neg_apply] using h
    have h0 : dE (fun y ↦ ∑ k : Fin p, A y a k * B y k j) c v₁ = 0 := by
      rw [dE_congr_of_eventuallyEq hev, dE_const]
    rw [dE_sum Finset.univ (fun k y ↦ A y a k * B y k j)
      (fun k _ ↦ (hA_diff a k).mul (hB_diff k j)) c] at h0
    simpa only [dE_mul (hA_diff a _) (hB_diff _ j)] using h0
  have hweighted :
      ∑ j : Fin p, (∑ k : Fin p, (dE (fun y ↦ A y a k) c v₁ * B v₁ k j +
        A v₁ a k * dE (fun y ↦ B y k j) c v₁)) * (-A v₁ j b) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by rw [hdiff_row j, zero_mul]
  simp_rw [Finset.sum_mul, add_mul, Finset.sum_add_distrib] at hweighted
  have hterm1 :
      (∑ j : Fin p, ∑ k : Fin p, dE (fun y ↦ A y a k) c v₁ * B v₁ k j * (-A v₁ j b)) =
        dE (fun y ↦ A y a b) c v₁ := by
    rw [Finset.sum_comm]
    have hsimp : (∑ k : Fin p, ∑ j : Fin p,
        dE (fun y ↦ A y a k) c v₁ * B v₁ k j * (-A v₁ j b)) =
        ∑ k : Fin p, dE (fun y ↦ A y a k) c v₁ * (if k = b then 1 else 0) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp_rw [mul_assoc, ← Finset.mul_sum, hBA_entry k]
    rw [hsimp]
    simp
  have hterm2 :
      (∑ j : Fin p, ∑ k : Fin p, A v₁ a k * dE (fun y ↦ B y k j) c v₁ * (-A v₁ j b)) =
        -∑ e : Fin p, ∑ f : Fin p, A v₁ a e * dE (fun y ↦ B y e f) c v₁ * A v₁ f b := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    ring
  rw [hterm1, hterm2] at hweighted
  linarith

end FieldDerivExtra

/-! ### 3. Field Gradient, Global Inverse, and Connected Green's Functions -/

section FieldGradAndGreen

variable {p : ℕ}

/-- The coordinate gradient `v₁ ↦ ∑ a, (δW/δV₁ᵃ)(v₁) • eₐ` in `FieldSpace p`. -/
def fieldGrad (W : FieldSpace p → ℝ) (v₁ : FieldSpace p) : FieldSpace p :=
  ∑ a : Fin p, dE W a v₁ • eVec a

theorem fieldGrad_def (W : FieldSpace p → ℝ) (v₁ : FieldSpace p) :
    fieldGrad W v₁ = ∑ a : Fin p, dE W a v₁ • eVec a := by rfl

@[simp]
theorem fieldGrad_apply (W : FieldSpace p → ℝ) (v₁ : FieldSpace p) (a : Fin p) :
    fieldGrad W v₁ a = dE W a v₁ := by
  rw [← inner_eVec_left a (fieldGrad W v₁), fieldGrad_def, inner_sum]
  simp only [inner_smul_right, inner_eVec_left, eVec_apply]
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hb; simp [hb.symm]
  · intro ha; exact absurd (Finset.mem_univ a) ha

theorem inner_fieldGrad_eq_fderiv (W : FieldSpace p → ℝ) (v₁ h : FieldSpace p) :
    ⟪fieldGrad W v₁, h⟫ = fderiv ℝ W v₁ h := by
  rw [fderiv_fieldSpace_apply, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp only [fieldGrad_apply, RCLike.inner_apply, conj_trivial]

theorem contDiffOn_fieldGrad {W : FieldSpace p → ℝ} {U : Set (FieldSpace p)}
    (hU_open : IsOpen U) {n : ℕ} (hW : ContDiffOn ℝ (n + 1 : ℕ) W U) :
    ContDiffOn ℝ (n : ℕ) (fieldGrad W) U := by
  have heq : fieldGrad W = fun v₁ ↦ ∑ a : Fin p, dE W a v₁ • eVec a := funext (fieldGrad_def W)
  rw [heq]
  exact ContDiffOn.sum fun a _ ↦ (contDiffOn_dE hU_open hW a).smul contDiffOn_const

/-- Canonical global inverse of `fieldGrad W` on `U`. -/
def invFieldGrad (W : FieldSpace p → ℝ) (U : Set (FieldSpace p)) : FieldSpace p → FieldSpace p :=
  Function.invFunOn (fieldGrad W) U

theorem invFieldGrad_def (W : FieldSpace p → ℝ) (U : Set (FieldSpace p)) :
    invFieldGrad W U = Function.invFunOn (fieldGrad W) U := by rfl

/-- Diffeomorphism package for `fieldGrad W : U → fieldGrad W '' U` when `W` is `C^(n+1)` (`n ≥ 1`)
on an open convex set `U` with positive-definite second derivative. -/
theorem fieldGrad_diffeo {W : FieldSpace p → ℝ} {U : Set (FieldSpace p)}
    (hU_open : IsOpen U) (hU_conv : Convex ℝ U) {n : ℕ} (hn : 1 ≤ n)
    (hW : ContDiffOn ℝ (n + 1 : ℕ) W U)
    (hhess : ∀ v₁ ∈ U, ∀ h ≠ 0, 0 < fderiv ℝ (fun y ↦ fderiv ℝ W y h) v₁ h) :
    Set.InjOn (fieldGrad W) U ∧
    IsOpen (fieldGrad W '' U) ∧
    ContDiffOn ℝ (n : ℕ) (invFieldGrad W U) (fieldGrad W '' U) ∧
    (∀ g₁ ∈ fieldGrad W '' U, invFieldGrad W U g₁ ∈ U ∧ fieldGrad W (invFieldGrad W U g₁) = g₁) ∧
    (∀ v₁ ∈ U, invFieldGrad W U (fieldGrad W v₁) = v₁) ∧
    (∀ v₁ ∈ U, DifferentiableAt ℝ (invFieldGrad W U) (fieldGrad W v₁) ∧
      (fderiv ℝ (fieldGrad W) v₁).comp (fderiv ℝ (invFieldGrad W U) (fieldGrad W v₁)) =
        ContinuousLinearMap.id ℝ (FieldSpace p) ∧
      (fderiv ℝ (invFieldGrad W U) (fieldGrad W v₁)).comp (fderiv ℝ (fieldGrad W) v₁) =
        ContinuousLinearMap.id ℝ (FieldSpace p)) := by
  have hW2 : ContDiffOn ℝ 2 W U := hW.of_le (by exact_mod_cast Nat.succ_le_succ hn)
  have hg_sm : ContDiffOn ℝ (n : ℕ) (fieldGrad W) U := contDiffOn_fieldGrad hU_open hW
  have hm : (1 : ℕ∞ω) ≤ (n : ℕ) := by exact_mod_cast hn
  simpa only [invFieldGrad_def] using
    openConvex_pairing_diffeo (innerSL ℝ : FieldSpace p →L[ℝ] FieldSpace p →L[ℝ] ℝ)
      hU_open hU_conv hm hW2 hg_sm
      (fun x _ v ↦ inner_fieldGrad_eq_fderiv W x v) hhess

/-- Connected `1`-point Green's function `G₁ᵃ = δW/δV₁ᵃ` (Eq. 6). -/
def connectedGreen1 (W : FieldSpace p → ℝ) (v₁ : FieldSpace p) (a : Fin p) : ℝ :=
  dE W a v₁

theorem connectedGreen1_def (W : FieldSpace p → ℝ) (v₁ : FieldSpace p) (a : Fin p) :
    connectedGreen1 W v₁ a = dE W a v₁ := by rfl

/-- Connected `2`-point Green's function `G₂^{ab} = δ²W/(δV₁ᵃ δV₁ᵇ)` (Eq. 6). -/
def connectedGreen2 (W : FieldSpace p → ℝ) (v₁ : FieldSpace p) (a b : Fin p) : ℝ :=
  dE (dE W a) b v₁

theorem connectedGreen2_def (W : FieldSpace p → ℝ) (v₁ : FieldSpace p) (a b : Fin p) :
    connectedGreen2 W v₁ a b = dE (dE W a) b v₁ := by rfl

/-- Connected `3`-point Green's function `G₃^{abc} = δ³W/(δV₁ᵃ δV₁ᵇ δV₁ᶜ)` (Eq. 6). -/
def connectedGreen3 (W : FieldSpace p → ℝ) (v₁ : FieldSpace p) (a b c : Fin p) : ℝ :=
  dE (fun y ↦ connectedGreen2 W y a b) c v₁

theorem connectedGreen3_def (W : FieldSpace p → ℝ) (v₁ : FieldSpace p) (a b c : Fin p) :
    connectedGreen3 W v₁ a b c = dE (fun y ↦ connectedGreen2 W y a b) c v₁ := by rfl

/-- Connected `4`-point Green's function `G₄^{abcd} = δ⁴W/(δV₁ᵃ δV₁ᵇ δV₁ᶜ δV₁ᵈ)` (Eq. 6). -/
def connectedGreen4 (W : FieldSpace p → ℝ) (v₁ : FieldSpace p) (a b c d : Fin p) : ℝ :=
  dE (fun y ↦ connectedGreen3 W y a b c) d v₁

theorem connectedGreen4_def (W : FieldSpace p → ℝ) (v₁ : FieldSpace p) (a b c d : Fin p) :
    connectedGreen4 W v₁ a b c d = dE (fun y ↦ connectedGreen3 W y a b c) d v₁ := by rfl

/-- Matrix representation `(G₂)_{ab}` of the connected `2`-point Green's function. -/
def connectedGreen2Matrix (W : FieldSpace p → ℝ) (v₁ : FieldSpace p) :
    Matrix (Fin p) (Fin p) ℝ :=
  Matrix.of fun a b ↦ connectedGreen2 W v₁ a b

theorem connectedGreen2Matrix_def (W : FieldSpace p → ℝ) (v₁ : FieldSpace p) :
    connectedGreen2Matrix W v₁ = Matrix.of fun a b ↦ connectedGreen2 W v₁ a b := by rfl

@[simp]
theorem connectedGreen2Matrix_apply (W : FieldSpace p → ℝ) (v₁ : FieldSpace p) (a b : Fin p) :
    connectedGreen2Matrix W v₁ a b = connectedGreen2 W v₁ a b := by rfl

theorem dE_connectedGreen1 (W : FieldSpace p → ℝ) (v₁ : FieldSpace p) (a b : Fin p) :
    dE (fun y ↦ connectedGreen1 W y a) b v₁ = connectedGreen2 W v₁ a b := by rfl

theorem dE_connectedGreen2 (W : FieldSpace p → ℝ) (v₁ : FieldSpace p) (a b c : Fin p) :
    dE (fun y ↦ connectedGreen2 W y a b) c v₁ = connectedGreen3 W v₁ a b c := by rfl

theorem dE_connectedGreen3 (W : FieldSpace p → ℝ) (v₁ : FieldSpace p) (a b c d : Fin p) :
    dE (fun y ↦ connectedGreen3 W y a b c) d v₁ = connectedGreen4 W v₁ a b c d := by rfl

theorem connectedGreen2_symm {W : FieldSpace p → ℝ} {v₁ : FieldSpace p}
    (hW : ContDiffAt ℝ 2 W v₁) (a b : Fin p) :
    connectedGreen2 W v₁ a b = connectedGreen2 W v₁ b a :=
  dE_comm hW a b

theorem connectedGreen2Matrix_isSymm {W : FieldSpace p → ℝ} {v₁ : FieldSpace p}
    (hW : ContDiffAt ℝ 2 W v₁) :
    (connectedGreen2Matrix W v₁).IsSymm := by
  ext a b
  exact connectedGreen2_symm hW b a

theorem connectedGreen2Matrix_posDef {W : FieldSpace p → ℝ} {v₁ : FieldSpace p}
    (hW : ContDiffAt ℝ 2 W v₁)
    (hhess : ∀ h ≠ 0, 0 < fderiv ℝ (fun y ↦ fderiv ℝ W y h) v₁ h) :
    (connectedGreen2Matrix W v₁).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (connectedGreen2Matrix_isSymm hW) ?_
  intro x hx
  let v : FieldSpace p := ∑ a : Fin p, x a • eVec a
  have hv_apply : ∀ a : Fin p, v a = x a := fun a ↦ by
    rw [← inner_eVec_left a v]
    simp only [v, inner_sum, inner_smul_right, inner_eVec_left, eVec_apply]
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hb; simp [hb.symm]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  have hv_ne : v ≠ 0 := by
    intro h0
    apply hx
    ext a
    simpa [hv_apply a] using congrArg (fun u : FieldSpace p ↦ u a) h0
  have hderiv_v : ∀ a : Fin p,
      dE (fun y ↦ fderiv ℝ W y v) a v₁ = ∑ b : Fin p, x b * connectedGreen2 W v₁ a b := fun a ↦ by
    have heq : (fun y ↦ fderiv ℝ W y v) = fun y ↦ ∑ b : Fin p, x b * dE W b y := by
      ext y
      rw [fderiv_fieldSpace_apply]
      simp [hv_apply]
    rw [heq]
    have hdiff : ∀ b : Fin p, DifferentiableAt ℝ (fun y ↦ x b * dE W b y) v₁ := fun b ↦
      ((contDiffAt_dE (m := 1) hW b).differentiableAt one_ne_zero).const_mul (x b)
    have h1 := dE_sum Finset.univ (fun b y ↦ x b * dE W b y) (fun b _ ↦ hdiff b) a
    simp only [dE_const_mul] at h1
    rw [h1]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [← connectedGreen2_def, connectedGreen2_symm hW b a]
  have hhess_v : fderiv ℝ (fun y ↦ fderiv ℝ W y v) v₁ v =
      star x ⬝ᵥ (connectedGreen2Matrix W v₁ *ᵥ x) := by
    rw [fderiv_fieldSpace_apply]
    simp only [star_trivial, dotProduct, mulVec, hv_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [hderiv_v a, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    simp only [connectedGreen2Matrix_apply, connectedGreen2_symm hW a b]
    ring
  rw [← hhess_v]
  exact hhess v hv_ne

theorem connectedGreen3_swap₁₂ {W : FieldSpace p → ℝ} {v₁ : FieldSpace p}
    (hW : ContDiffAt ℝ 3 W v₁) (a b c : Fin p) :
    connectedGreen3 W v₁ a b c = connectedGreen3 W v₁ b a c :=
  dE_dE_dE_swap₁₂ hW a b c

theorem connectedGreen3_swap₂₃ {W : FieldSpace p → ℝ} {v₁ : FieldSpace p}
    (hW : ContDiffAt ℝ 3 W v₁) (a b c : Fin p) :
    connectedGreen3 W v₁ a b c = connectedGreen3 W v₁ a c b :=
  dE_dE_dE_swap₂₃ hW a b c

theorem connectedGreen3_swap₁₃ {W : FieldSpace p → ℝ} {v₁ : FieldSpace p}
    (hW : ContDiffAt ℝ 3 W v₁) (a b c : Fin p) :
    connectedGreen3 W v₁ a b c = connectedGreen3 W v₁ c b a :=
  dE_dE_dE_swap₁₃ hW a b c

theorem contDiffOn_connectedGreen1 {W : FieldSpace p → ℝ} {U : Set (FieldSpace p)}
    (hU_open : IsOpen U) {m : ℕ} (hW : ContDiffOn ℝ (m + 1 : ℕ) W U) (a : Fin p) :
    ContDiffOn ℝ (m : ℕ) (fun y ↦ connectedGreen1 W y a) U :=
  contDiffOn_dE hU_open hW a

theorem contDiffOn_connectedGreen2 {W : FieldSpace p → ℝ} {U : Set (FieldSpace p)}
    (hU_open : IsOpen U) {m : ℕ} (hW : ContDiffOn ℝ (m + 2 : ℕ) W U) (a b : Fin p) :
    ContDiffOn ℝ (m : ℕ) (fun y ↦ connectedGreen2 W y a b) U :=
  contDiffOn_dE hU_open (contDiffOn_dE hU_open (by simpa [add_assoc] using hW) a) b

theorem contDiffOn_connectedGreen3 {W : FieldSpace p → ℝ} {U : Set (FieldSpace p)}
    (hU_open : IsOpen U) {m : ℕ} (hW : ContDiffOn ℝ (m + 3 : ℕ) W U) (a b c : Fin p) :
    ContDiffOn ℝ (m : ℕ) (fun y ↦ connectedGreen3 W y a b c) U :=
  contDiffOn_dE hU_open
    (contDiffOn_connectedGreen2 hU_open (by simpa [add_assoc] using hW) a b) c

end FieldGradAndGreen

/-! ### 4. First Legendre Transform `Λ₁`, 1PI Vertices `C₁`–`C₄`, and Self-Energy -/

section FirstLegendre

variable {p : ℕ}

/-- First Legendre transform `Λ₁(g₁) = W(V₁(g₁)) - ⟨V₁(g₁), g₁⟩` (Eq. 9). -/
def Lambda1 (W : FieldSpace p → ℝ) (U : Set (FieldSpace p)) (g₁ : FieldSpace p) : ℝ :=
  W (invFieldGrad W U g₁) - ⟪invFieldGrad W U g₁, g₁⟫

theorem Lambda1_def (W : FieldSpace p → ℝ) (U : Set (FieldSpace p)) (g₁ : FieldSpace p) :
    Lambda1 W U g₁ = W (invFieldGrad W U g₁) - ⟪invFieldGrad W U g₁, g₁⟫ := by rfl

/-- `1`-point 1PI vertex function `C₁ᵃ = δΛ₁/δg₁ᵃ` (Eq. 11). -/
def onePIVertex1 (W : FieldSpace p → ℝ) (U : Set (FieldSpace p)) (g₁ : FieldSpace p)
    (a : Fin p) : ℝ :=
  dE (Lambda1 W U) a g₁

theorem onePIVertex1_def (W : FieldSpace p → ℝ) (U : Set (FieldSpace p)) (g₁ : FieldSpace p)
    (a : Fin p) :
    onePIVertex1 W U g₁ a = dE (Lambda1 W U) a g₁ := by rfl

/-- `2`-point 1PI vertex function `C₂^{ab} = δ²Λ₁/(δg₁ᵃ δg₁ᵇ)` (Eq. 11). -/
def onePIVertex2 (W : FieldSpace p → ℝ) (U : Set (FieldSpace p)) (g₁ : FieldSpace p)
    (a b : Fin p) : ℝ :=
  dE (dE (Lambda1 W U) a) b g₁

theorem onePIVertex2_def (W : FieldSpace p → ℝ) (U : Set (FieldSpace p)) (g₁ : FieldSpace p)
    (a b : Fin p) :
    onePIVertex2 W U g₁ a b = dE (dE (Lambda1 W U) a) b g₁ := by rfl

/-- `3`-point 1PI vertex function `C₃^{abc} = δ³Λ₁/(δg₁ᵃ δg₁ᵇ δg₁ᶜ)` (Eq. 11). -/
def onePIVertex3 (W : FieldSpace p → ℝ) (U : Set (FieldSpace p)) (g₁ : FieldSpace p)
    (a b c : Fin p) : ℝ :=
  dE (fun y ↦ onePIVertex2 W U y a b) c g₁

theorem onePIVertex3_def (W : FieldSpace p → ℝ) (U : Set (FieldSpace p)) (g₁ : FieldSpace p)
    (a b c : Fin p) :
    onePIVertex3 W U g₁ a b c = dE (fun y ↦ onePIVertex2 W U y a b) c g₁ := by rfl

/-- `4`-point 1PI vertex function `C₄^{abcd} = δ⁴Λ₁/(δg₁ᵃ δg₁ᵇ δg₁ᶜ δg₁ᵈ)` (Eq. 11). -/
def onePIVertex4 (W : FieldSpace p → ℝ) (U : Set (FieldSpace p)) (g₁ : FieldSpace p)
    (a b c d : Fin p) : ℝ :=
  dE (fun y ↦ onePIVertex3 W U y a b c) d g₁

theorem onePIVertex4_def (W : FieldSpace p → ℝ) (U : Set (FieldSpace p)) (g₁ : FieldSpace p)
    (a b c d : Fin p) :
    onePIVertex4 W U g₁ a b c d = dE (fun y ↦ onePIVertex3 W U y a b c) d g₁ := by rfl

/-- Matrix representation `(C₂)_{ab}` of the `2`-point 1PI vertex function. -/
def onePIVertex2Matrix (W : FieldSpace p → ℝ) (U : Set (FieldSpace p)) (g₁ : FieldSpace p) :
    Matrix (Fin p) (Fin p) ℝ :=
  Matrix.of fun a b ↦ onePIVertex2 W U g₁ a b

theorem onePIVertex2Matrix_def (W : FieldSpace p → ℝ) (U : Set (FieldSpace p))
    (g₁ : FieldSpace p) :
    onePIVertex2Matrix W U g₁ = Matrix.of fun a b ↦ onePIVertex2 W U g₁ a b := by rfl

@[simp]
theorem onePIVertex2Matrix_apply (W : FieldSpace p → ℝ) (U : Set (FieldSpace p))
    (g₁ : FieldSpace p) (a b : Fin p) :
    onePIVertex2Matrix W U g₁ a b = onePIVertex2 W U g₁ a b := by rfl

/-- Self-energy `Σ = C₂^{\text{int}} = C₂ + G₀⁻¹` relative to inverse bare propagator `G₀Inv`
(Eqs. 15–16). -/
def selfEnergy (W : FieldSpace p → ℝ) (U : Set (FieldSpace p))
    (G₀Inv : Matrix (Fin p) (Fin p) ℝ) (g₁ : FieldSpace p) : Matrix (Fin p) (Fin p) ℝ :=
  onePIVertex2Matrix W U g₁ + G₀Inv

theorem selfEnergy_def (W : FieldSpace p → ℝ) (U : Set (FieldSpace p))
    (G₀Inv : Matrix (Fin p) (Fin p) ℝ) (g₁ : FieldSpace p) :
    selfEnergy W U G₀Inv g₁ = onePIVertex2Matrix W U g₁ + G₀Inv := by rfl

@[simp]
theorem selfEnergy_apply (W : FieldSpace p → ℝ) (U : Set (FieldSpace p))
    (G₀Inv : Matrix (Fin p) (Fin p) ℝ) (g₁ : FieldSpace p) (a b : Fin p) :
    selfEnergy W U G₀Inv g₁ a b = onePIVertex2 W U g₁ a b + G₀Inv a b := by rfl

/-- Exact Fréchet derivative of `Lambda1 W U` on `fieldGrad W '' U`. -/
theorem hasFDerivAt_Lambda1 {W : FieldSpace p → ℝ} {U : Set (FieldSpace p)}
    (hU_open : IsOpen U) (hU_conv : Convex ℝ U) (hW : ContDiffOn ℝ 2 W U)
    (hhess : ∀ v₁ ∈ U, ∀ h ≠ 0, 0 < fderiv ℝ (fun y ↦ fderiv ℝ W y h) v₁ h)
    {g₁ : FieldSpace p} (hg₁ : g₁ ∈ fieldGrad W '' U) :
    HasFDerivAt (Lambda1 W U)
      (-(innerSL ℝ (invFieldGrad W U g₁) : FieldSpace p →L[ℝ] ℝ)) g₁ := by
  have hdiffeo := fieldGrad_diffeo hU_open hU_conv (n := 1) le_rfl (by simpa using hW) hhess
  obtain ⟨_, _, _, hinv_mem_grad, _, hinv_deriv⟩ := hdiffeo
  obtain ⟨hv_mem, hfg⟩ := hinv_mem_grad g₁ hg₁
  have hdiff_inv : DifferentiableAt ℝ (invFieldGrad W U) g₁ := by
    have h := (hinv_deriv (invFieldGrad W U g₁) hv_mem).1
    rwa [hfg] at h
  have hdiff_W : DifferentiableAt ℝ W (invFieldGrad W U g₁) :=
    (hW.contDiffAt (hU_open.mem_nhds hv_mem)).differentiableAt (by norm_num)
  have hcomp_W : HasFDerivAt (fun y ↦ W (invFieldGrad W U y))
      ((fderiv ℝ W (invFieldGrad W U g₁)).comp (fderiv ℝ (invFieldGrad W U) g₁)) g₁ :=
    hdiff_W.hasFDerivAt.comp g₁ hdiff_inv.hasFDerivAt
  have hinner : HasFDerivAt (fun y ↦ ⟪invFieldGrad W U y, y⟫)
      ((fderivInnerCLM ℝ (invFieldGrad W U g₁, g₁)).comp
        ((fderiv ℝ (invFieldGrad W U) g₁).prod (ContinuousLinearMap.id ℝ (FieldSpace p)))) g₁ :=
    hdiff_inv.hasFDerivAt.inner ℝ (hasFDerivAt_id g₁)
  have hsub : HasFDerivAt (Lambda1 W U)
      ((fderiv ℝ W (invFieldGrad W U g₁)).comp (fderiv ℝ (invFieldGrad W U) g₁) -
        (fderivInnerCLM ℝ (invFieldGrad W U g₁, g₁)).comp
          ((fderiv ℝ (invFieldGrad W U) g₁).prod (ContinuousLinearMap.id ℝ (FieldSpace p))))
      g₁ :=
    (hcomp_W.sub hinner).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ (Lambda1_def W U y).symm)
  refine hsub.congr_fderiv ?_
  ext h
  simp only [sub_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_id', id_eq, fderivInnerCLM_apply,
    neg_apply, innerSL_apply_apply]
  have hW_grad : fderiv ℝ W (invFieldGrad W U g₁) (fderiv ℝ (invFieldGrad W U) g₁ h) =
      ⟪g₁, fderiv ℝ (invFieldGrad W U) g₁ h⟫ := by
    rw [← inner_fieldGrad_eq_fderiv, hfg]
  rw [hW_grad, real_inner_comm g₁ (fderiv ℝ (invFieldGrad W U) g₁ h)]
  ring

/-- First Legendre property (Eq. 12, `eq:firstLegendreProperty`):
`δΛ₁/δg₁ᵃ = -V₁ᵃ(g₁)` on `fieldGrad W '' U`. -/
theorem dE_Lambda1 {W : FieldSpace p → ℝ} {U : Set (FieldSpace p)}
    (hU_open : IsOpen U) (hU_conv : Convex ℝ U) (hW : ContDiffOn ℝ 2 W U)
    (hhess : ∀ v₁ ∈ U, ∀ h ≠ 0, 0 < fderiv ℝ (fun y ↦ fderiv ℝ W y h) v₁ h)
    {g₁ : FieldSpace p} (hg₁ : g₁ ∈ fieldGrad W '' U) (a : Fin p) :
    dE (Lambda1 W U) a g₁ = -(invFieldGrad W U g₁ a) := by
  rw [dE_def, (hasFDerivAt_Lambda1 hU_open hU_conv hW hhess hg₁).fderiv]
  simp [innerSL_apply_apply]

theorem onePIVertex1_eq_neg_invFieldGrad {W : FieldSpace p → ℝ} {U : Set (FieldSpace p)}
    (hU_open : IsOpen U) (hU_conv : Convex ℝ U) (hW : ContDiffOn ℝ 2 W U)
    (hhess : ∀ v₁ ∈ U, ∀ h ≠ 0, 0 < fderiv ℝ (fun y ↦ fderiv ℝ W y h) v₁ h)
    {g₁ : FieldSpace p} (hg₁ : g₁ ∈ fieldGrad W '' U) (a : Fin p) :
    onePIVertex1 W U g₁ a = -(invFieldGrad W U g₁ a) :=
  dE_Lambda1 hU_open hU_conv hW hhess hg₁ a

/-- `Lambda1 W U` retains full `C^(n+1)` regularity on `fieldGrad W '' U` when `W` is `C^(n+1)`
(`n ≥ 1`), with no derivative-order loss. -/
theorem contDiffOn_Lambda1 {W : FieldSpace p → ℝ} {U : Set (FieldSpace p)}
    (hU_open : IsOpen U) (hU_conv : Convex ℝ U) {n : ℕ} (hn : 1 ≤ n)
    (hW : ContDiffOn ℝ (n + 1 : ℕ) W U)
    (hhess : ∀ v₁ ∈ U, ∀ h ≠ 0, 0 < fderiv ℝ (fun y ↦ fderiv ℝ W y h) v₁ h) :
    ContDiffOn ℝ (n + 1 : ℕ) (Lambda1 W U) (fieldGrad W '' U) := by
  have hW2 : ContDiffOn ℝ 2 W U := hW.of_le (by exact_mod_cast Nat.succ_le_succ hn)
  obtain ⟨_, himg_open, hinv_sm, _, _, _⟩ :=
    fieldGrad_diffeo hU_open hU_conv hn hW hhess
  have hdiff : DifferentiableOn ℝ (Lambda1 W U) (fieldGrad W '' U) := fun g₁ hg₁ ↦
    (hasFDerivAt_Lambda1 hU_open hU_conv hW2 hhess hg₁).differentiableAt.differentiableWithinAt
  have hfd_sm : ContDiffOn ℝ (n : ℕ) (fderiv ℝ (Lambda1 W U)) (fieldGrad W '' U) := by
    have hcomp_sm : ContDiffOn ℝ (n : ℕ)
        (fun g₁ ↦ -(innerSL ℝ (invFieldGrad W U g₁) : FieldSpace p →L[ℝ] ℝ))
        (fieldGrad W '' U) :=
      ((-(innerSL ℝ : FieldSpace p →L[ℝ] FieldSpace p →L[ℝ] ℝ)).contDiff.comp_contDiffOn
        hinv_sm)
    refine hcomp_sm.congr fun g₁ hg₁ ↦ ?_
    exact (hasFDerivAt_Lambda1 hU_open hU_conv hW2 hhess hg₁).fderiv
  have hcast : ((n + 1 : ℕ) : ℕ∞ω) = (n : ℕ∞ω) + 1 := by norm_cast
  rw [hcast, contDiffOn_succ_iff_fderiv_of_isOpen himg_open]
  exact ⟨hdiff, fun h ↦ by simp at h, hfd_sm⟩

theorem contDiffOn_onePIVertex2 {W : FieldSpace p → ℝ} {U : Set (FieldSpace p)}
    (hU_open : IsOpen U) (hU_conv : Convex ℝ U) {n : ℕ} (hn : 1 ≤ n)
    (hW : ContDiffOn ℝ (n + 2 : ℕ) W U)
    (hhess : ∀ v₁ ∈ U, ∀ h ≠ 0, 0 < fderiv ℝ (fun y ↦ fderiv ℝ W y h) v₁ h) (a b : Fin p) :
    ContDiffOn ℝ (n : ℕ) (fun g₁ ↦ onePIVertex2 W U g₁ a b) (fieldGrad W '' U) := by
  have hW' : ContDiffOn ℝ ((n + 1) + 1 : ℕ) W U := by simpa [add_assoc] using hW
  have hL := contDiffOn_Lambda1 hU_open hU_conv (n := n + 1) (by omega) hW' hhess
  have himg_open := (fieldGrad_diffeo hU_open hU_conv (n := 1) le_rfl
    (hW.of_le (by exact_mod_cast (by omega : 2 ≤ n + 2))) hhess).2.1
  exact contDiffOn_dE himg_open (contDiffOn_dE himg_open hL a) b

theorem contDiffOn_onePIVertex3 {W : FieldSpace p → ℝ} {U : Set (FieldSpace p)}
    (hU_open : IsOpen U) (hU_conv : Convex ℝ U) {n : ℕ} (hn : 1 ≤ n)
    (hW : ContDiffOn ℝ (n + 3 : ℕ) W U)
    (hhess : ∀ v₁ ∈ U, ∀ h ≠ 0, 0 < fderiv ℝ (fun y ↦ fderiv ℝ W y h) v₁ h) (a b c : Fin p) :
    ContDiffOn ℝ (n : ℕ) (fun g₁ ↦ onePIVertex3 W U g₁ a b c) (fieldGrad W '' U) := by
  have hW' : ContDiffOn ℝ ((n + 1) + 2 : ℕ) W U := by simpa [add_assoc] using hW
  have hC2 := contDiffOn_onePIVertex2 hU_open hU_conv (n := n + 1) (by omega) hW' hhess a b
  have himg_open := (fieldGrad_diffeo hU_open hU_conv (n := 1) le_rfl
    (hW.of_le (by exact_mod_cast (by omega : 2 ≤ n + 3))) hhess).2.1
  exact contDiffOn_dE himg_open hC2 c

private lemma contDiffAt_Lambda1 {W : FieldSpace p → ℝ} {U : Set (FieldSpace p)}
    (hU_open : IsOpen U) (hU_conv : Convex ℝ U) {n : ℕ} (hn : 1 ≤ n)
    (hW : ContDiffOn ℝ (n + 1 : ℕ) W U)
    (hhess : ∀ v₁ ∈ U, ∀ h ≠ 0, 0 < fderiv ℝ (fun y ↦ fderiv ℝ W y h) v₁ h)
    {g₁ : FieldSpace p} (hg₁ : g₁ ∈ fieldGrad W '' U) :
    ContDiffAt ℝ (n + 1 : ℕ) (Lambda1 W U) g₁ := by
  have hL := contDiffOn_Lambda1 hU_open hU_conv hn hW hhess
  have himg_open := (fieldGrad_diffeo hU_open hU_conv hn hW hhess).2.1
  exact hL.contDiffAt (himg_open.mem_nhds hg₁)

theorem onePIVertex2_symm {W : FieldSpace p → ℝ} {U : Set (FieldSpace p)}
    (hU_open : IsOpen U) (hU_conv : Convex ℝ U) (hW : ContDiffOn ℝ 2 W U)
    (hhess : ∀ v₁ ∈ U, ∀ h ≠ 0, 0 < fderiv ℝ (fun y ↦ fderiv ℝ W y h) v₁ h)
    {g₁ : FieldSpace p} (hg₁ : g₁ ∈ fieldGrad W '' U) (a b : Fin p) :
    onePIVertex2 W U g₁ a b = onePIVertex2 W U g₁ b a :=
  dE_comm (contDiffAt_Lambda1 hU_open hU_conv (n := 1) le_rfl (by simpa using hW) hhess hg₁) a b

theorem onePIVertex2Matrix_isSymm {W : FieldSpace p → ℝ} {U : Set (FieldSpace p)}
    (hU_open : IsOpen U) (hU_conv : Convex ℝ U) (hW : ContDiffOn ℝ 2 W U)
    (hhess : ∀ v₁ ∈ U, ∀ h ≠ 0, 0 < fderiv ℝ (fun y ↦ fderiv ℝ W y h) v₁ h)
    {g₁ : FieldSpace p} (hg₁ : g₁ ∈ fieldGrad W '' U) :
    (onePIVertex2Matrix W U g₁).IsSymm := by
  ext a b
  exact onePIVertex2_symm hU_open hU_conv hW hhess hg₁ b a

theorem onePIVertex3_swap₁₂ {W : FieldSpace p → ℝ} {U : Set (FieldSpace p)}
    (hU_open : IsOpen U) (hU_conv : Convex ℝ U) (hW : ContDiffOn ℝ 3 W U)
    (hhess : ∀ v₁ ∈ U, ∀ h ≠ 0, 0 < fderiv ℝ (fun y ↦ fderiv ℝ W y h) v₁ h)
    {g₁ : FieldSpace p} (hg₁ : g₁ ∈ fieldGrad W '' U) (a b c : Fin p) :
    onePIVertex3 W U g₁ a b c = onePIVertex3 W U g₁ b a c :=
  dE_dE_dE_swap₁₂
    (contDiffAt_Lambda1 hU_open hU_conv (n := 2) (by norm_num) (by simpa using hW) hhess hg₁) a b c

theorem onePIVertex3_swap₂₃ {W : FieldSpace p → ℝ} {U : Set (FieldSpace p)}
    (hU_open : IsOpen U) (hU_conv : Convex ℝ U) (hW : ContDiffOn ℝ 3 W U)
    (hhess : ∀ v₁ ∈ U, ∀ h ≠ 0, 0 < fderiv ℝ (fun y ↦ fderiv ℝ W y h) v₁ h)
    {g₁ : FieldSpace p} (hg₁ : g₁ ∈ fieldGrad W '' U) (a b c : Fin p) :
    onePIVertex3 W U g₁ a b c = onePIVertex3 W U g₁ a c b :=
  dE_dE_dE_swap₂₃
    (contDiffAt_Lambda1 hU_open hU_conv (n := 2) (by norm_num) (by simpa using hW) hhess hg₁) a b c

theorem onePIVertex3_swap₁₃ {W : FieldSpace p → ℝ} {U : Set (FieldSpace p)}
    (hU_open : IsOpen U) (hU_conv : Convex ℝ U) (hW : ContDiffOn ℝ 3 W U)
    (hhess : ∀ v₁ ∈ U, ∀ h ≠ 0, 0 < fderiv ℝ (fun y ↦ fderiv ℝ W y h) v₁ h)
    {g₁ : FieldSpace p} (hg₁ : g₁ ∈ fieldGrad W '' U) (a b c : Fin p) :
    onePIVertex3 W U g₁ a b c = onePIVertex3 W U g₁ c b a :=
  dE_dE_dE_swap₁₃
    (contDiffAt_Lambda1 hU_open hU_conv (n := 2) (by norm_num) (by simpa using hW) hhess hg₁) a b c

end FirstLegendre

/-! ### 5. Inverse Second-Derivative Identity, Dyson Equation, and 1PI Decompositions -/

section DysonAndOnePI

variable {p : ℕ}

/-- Inverse second-derivative identity (Eq. 13, `eq:inverseSecondDerivatives`):
`- ∑ c, G₂^{ac}(v₁) * C₂^{cb}(G₁(v₁)) = δ^{ab}`. -/
theorem inverseSecondDerivatives_field {W : FieldSpace p → ℝ} {U : Set (FieldSpace p)}
    (hU_open : IsOpen U) (hU_conv : Convex ℝ U) (hW : ContDiffOn ℝ 2 W U)
    (hhess : ∀ v₁ ∈ U, ∀ h ≠ 0, 0 < fderiv ℝ (fun y ↦ fderiv ℝ W y h) v₁ h)
    {v₁ : FieldSpace p} (hv₁ : v₁ ∈ U) (a b : Fin p) :
    -∑ c : Fin p,
        connectedGreen2 W v₁ a c * onePIVertex2 W U (fieldGrad W v₁) c b =
      if a = b then 1 else 0 := by
  obtain ⟨_, himg_open, _, _, _, hinv_deriv⟩ :=
    fieldGrad_diffeo hU_open hU_conv (n := 1) le_rfl (by simpa using hW) hhess
  obtain ⟨hdiff_inv, hfg_comp, _⟩ := hinv_deriv v₁ hv₁
  have hg₁_mem : fieldGrad W v₁ ∈ fieldGrad W '' U := ⟨v₁, hv₁, rfl⟩
  have hC2_eq : ∀ c : Fin p,
      onePIVertex2 W U (fieldGrad W v₁) c b =
        -((fderiv ℝ (invFieldGrad W U) (fieldGrad W v₁) (eVec b)) c) := fun c ↦ by
    have hev : dE (Lambda1 W U) c =ᶠ[𝓝 (fieldGrad W v₁)]
        fun g ↦ -(invFieldGrad W U g c) := by
      filter_upwards [himg_open.mem_nhds hg₁_mem] with g hg
      exact dE_Lambda1 hU_open hU_conv hW hhess hg c
    rw [onePIVertex2_def, dE_congr_of_eventuallyEq hev, dE_neg, dE_def]
    have hp := (EuclideanSpace.proj c).hasFDerivAt.comp (fieldGrad W v₁) hdiff_inv.hasFDerivAt
    have hcongr := DFunLike.congr_fun hp.fderiv (eVec b)
    have hproj : (⇑(EuclideanSpace.proj c) ∘ invFieldGrad W U) =
        fun g ↦ invFieldGrad W U g c := rfl
    rw [hproj] at hcongr
    rw [hcongr]
    rfl
  have hg_diff : DifferentiableAt ℝ (fieldGrad W) v₁ :=
    ((contDiffOn_fieldGrad hU_open (n := 1) (by exact_mod_cast hW)).contDiffAt
      (hU_open.mem_nhds hv₁)).differentiableAt one_ne_zero
  have hG2_eq : ∀ c : Fin p,
      ((fderiv ℝ (fieldGrad W) v₁ (eVec c)) a) = connectedGreen2 W v₁ a c := fun c ↦ by
    have hp := (EuclideanSpace.proj a).hasFDerivAt.comp v₁ hg_diff.hasFDerivAt
    have hcongr := DFunLike.congr_fun hp.fderiv (eVec c)
    have hproj : (⇑(EuclideanSpace.proj a) ∘ fieldGrad W) = dE W a := by
      ext y; exact fieldGrad_apply W y a
    rw [hproj] at hcongr
    change (EuclideanSpace.proj a ∘SL fderiv ℝ (fieldGrad W) v₁) (eVec c) = _
    rw [← hcongr, connectedGreen2_def, dE_def]
  have hev_vec :
      fderiv ℝ (invFieldGrad W U) (fieldGrad W v₁) (eVec b) =
        ∑ c : Fin p, (-onePIVertex2 W U (fieldGrad W v₁) c b) • eVec c := by
    rw [eq_sum_smul_eVec (fderiv ℝ (invFieldGrad W U) (fieldGrad W v₁) (eVec b))]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [hC2_eq c, neg_neg]
  have happly :
      (fderiv ℝ (fieldGrad W) v₁) (fderiv ℝ (invFieldGrad W U) (fieldGrad W v₁) (eVec b)) =
        eVec b := by
    have h := DFunLike.congr_fun hfg_comp (eVec b)
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_id', id_eq] using h
  rw [hev_vec, map_sum] at happly
  have hcoord := congrArg (fun u : FieldSpace p ↦ ⟪eVec a, u⟫) happly
  simp only [map_smul, inner_sum, inner_smul_right, inner_eVec_left, hG2_eq, eVec_apply] at hcoord
  rw [← hcoord, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  ring

theorem connectedGreen2Matrix_mul_onePIVertex2Matrix {W : FieldSpace p → ℝ}
    {U : Set (FieldSpace p)} (hU_open : IsOpen U) (hU_conv : Convex ℝ U)
    (hW : ContDiffOn ℝ 2 W U)
    (hhess : ∀ v₁ ∈ U, ∀ h ≠ 0, 0 < fderiv ℝ (fun y ↦ fderiv ℝ W y h) v₁ h)
    {v₁ : FieldSpace p} (hv₁ : v₁ ∈ U) :
    connectedGreen2Matrix W v₁ * onePIVertex2Matrix W U (fieldGrad W v₁) = -1 := by
  ext a b
  simp only [Matrix.mul_apply, connectedGreen2Matrix_apply, onePIVertex2Matrix_apply,
    Matrix.neg_apply, Matrix.one_apply]
  have h := inverseSecondDerivatives_field hU_open hU_conv hW hhess hv₁ a b
  linarith

theorem onePIVertex2Matrix_mul_connectedGreen2Matrix {W : FieldSpace p → ℝ}
    {U : Set (FieldSpace p)} (hU_open : IsOpen U) (hU_conv : Convex ℝ U)
    (hW : ContDiffOn ℝ 2 W U)
    (hhess : ∀ v₁ ∈ U, ∀ h ≠ 0, 0 < fderiv ℝ (fun y ↦ fderiv ℝ W y h) v₁ h)
    {v₁ : FieldSpace p} (hv₁ : v₁ ∈ U) :
    onePIVertex2Matrix W U (fieldGrad W v₁) * connectedGreen2Matrix W v₁ = -1 := by
  have hmul := connectedGreen2Matrix_mul_onePIVertex2Matrix hU_open hU_conv hW hhess hv₁
  have h1 : connectedGreen2Matrix W v₁ * (-onePIVertex2Matrix W U (fieldGrad W v₁)) = 1 := by
    rw [Matrix.mul_neg, hmul, neg_neg]
  have h2 := mul_eq_one_comm.mp h1
  rw [Matrix.neg_mul] at h2
  exact neg_eq_iff_eq_neg.mp h2

/-- Matrix inversion relation (Eq. 14, `eq:beta2WithGamma`): `G₂ = - C₂⁻¹`. -/
theorem connectedGreen2Matrix_eq_neg_inv_onePIVertex2Matrix {W : FieldSpace p → ℝ}
    {U : Set (FieldSpace p)} (hU_open : IsOpen U) (hU_conv : Convex ℝ U)
    (hW : ContDiffOn ℝ 2 W U)
    (hhess : ∀ v₁ ∈ U, ∀ h ≠ 0, 0 < fderiv ℝ (fun y ↦ fderiv ℝ W y h) v₁ h)
    {v₁ : FieldSpace p} (hv₁ : v₁ ∈ U) :
    connectedGreen2Matrix W v₁ = -(onePIVertex2Matrix W U (fieldGrad W v₁))⁻¹ := by
  have hmul := connectedGreen2Matrix_mul_onePIVertex2Matrix hU_open hU_conv hW hhess hv₁
  have h1 : (-connectedGreen2Matrix W v₁) * onePIVertex2Matrix W U (fieldGrad W v₁) = 1 := by
    rw [Matrix.neg_mul, hmul, neg_neg]
  have hinv : (onePIVertex2Matrix W U (fieldGrad W v₁))⁻¹ = -connectedGreen2Matrix W v₁ :=
    Matrix.inv_eq_left_inv h1
  rw [hinv, neg_neg]

/-- Self-energy decomposition of `C₂` (Eq. 15): `C₂ = -G₀⁻¹ + Σ`. -/
theorem onePIVertex2Matrix_eq_neg_inv_add_selfEnergy (W : FieldSpace p → ℝ)
    (U : Set (FieldSpace p)) (G₀Inv : Matrix (Fin p) (Fin p) ℝ) (g₁ : FieldSpace p) :
    onePIVertex2Matrix W U g₁ = -G₀Inv + selfEnergy W U G₀Inv g₁ := by
  rw [selfEnergy_def]
  abel

/-- Dyson equation (Eq. 16): `G₂ = (G₀⁻¹ - Σ)⁻¹`. -/
theorem dysonEquation {W : FieldSpace p → ℝ} {U : Set (FieldSpace p)}
    (hU_open : IsOpen U) (hU_conv : Convex ℝ U) (hW : ContDiffOn ℝ 2 W U)
    (hhess : ∀ v₁ ∈ U, ∀ h ≠ 0, 0 < fderiv ℝ (fun y ↦ fderiv ℝ W y h) v₁ h)
    (G₀Inv : Matrix (Fin p) (Fin p) ℝ) {v₁ : FieldSpace p} (hv₁ : v₁ ∈ U) :
    connectedGreen2Matrix W v₁ =
      (G₀Inv - selfEnergy W U G₀Inv (fieldGrad W v₁))⁻¹ := by
  have hsub : G₀Inv - selfEnergy W U G₀Inv (fieldGrad W v₁) =
      -onePIVertex2Matrix W U (fieldGrad W v₁) := by
    rw [selfEnergy_def]
    abel
  rw [hsub]
  have hmul := connectedGreen2Matrix_mul_onePIVertex2Matrix hU_open hU_conv hW hhess hv₁
  have h1 : (-onePIVertex2Matrix W U (fieldGrad W v₁)) * connectedGreen2Matrix W v₁ = 1 := by
    have h2 : connectedGreen2Matrix W v₁ * (-onePIVertex2Matrix W U (fieldGrad W v₁)) = 1 := by
      rw [Matrix.mul_neg, hmul, neg_neg]
    exact mul_eq_one_comm.mp h2
  exact (Matrix.inv_eq_right_inv h1).symm

theorem dysonEquation_apply {W : FieldSpace p → ℝ} {U : Set (FieldSpace p)}
    (hU_open : IsOpen U) (hU_conv : Convex ℝ U) (hW : ContDiffOn ℝ 2 W U)
    (hhess : ∀ v₁ ∈ U, ∀ h ≠ 0, 0 < fderiv ℝ (fun y ↦ fderiv ℝ W y h) v₁ h)
    (G₀Inv : Matrix (Fin p) (Fin p) ℝ) {v₁ : FieldSpace p} (hv₁ : v₁ ∈ U) (a b : Fin p) :
    connectedGreen2 W v₁ a b =
      (G₀Inv - selfEnergy W U G₀Inv (fieldGrad W v₁))⁻¹ a b := by
  simpa only [connectedGreen2Matrix_apply] using
    congrFun (congrFun (dysonEquation hU_open hU_conv hW hhess G₀Inv hv₁) a) b

/-- 1PI decomposition of the connected 3-point Green's function (Eq. 17, `eq:beta3ViaGammas`):
`G₃^{abc} = ∑_{e,f,g} G₂^{ae} G₂^{cg} C₃^{efg} G₂^{fb}`. -/
theorem connectedGreen3_via_onePI {W : FieldSpace p → ℝ} {U : Set (FieldSpace p)}
    (hU_open : IsOpen U) (hU_conv : Convex ℝ U) (hW : ContDiffOn ℝ 3 W U)
    (hhess : ∀ v₁ ∈ U, ∀ h ≠ 0, 0 < fderiv ℝ (fun y ↦ fderiv ℝ W y h) v₁ h)
    {v₁ : FieldSpace p} (hv₁ : v₁ ∈ U) (a b c : Fin p) :
    connectedGreen3 W v₁ a b c =
      ∑ e : Fin p, ∑ f : Fin p, ∑ g : Fin p,
        connectedGreen2 W v₁ a e * connectedGreen2 W v₁ c g *
          onePIVertex3 W U (fieldGrad W v₁) e f g * connectedGreen2 W v₁ f b := by
  have hW2 : ContDiffOn ℝ 2 W U := hW.of_le (by norm_num)
  have hAB_nhds : ∀ᶠ y in 𝓝 v₁,
      connectedGreen2Matrix W y * onePIVertex2Matrix W U (fieldGrad W y) = -1 := by
    filter_upwards [hU_open.mem_nhds hv₁] with y hy
    exact connectedGreen2Matrix_mul_onePIVertex2Matrix hU_open hU_conv hW2 hhess hy
  have hG2_diff : ∀ i j : Fin p, DifferentiableAt ℝ (fun y ↦ connectedGreen2Matrix W y i j) v₁ :=
    fun i j ↦ ((contDiffOn_connectedGreen2 hU_open (m := 1) hW i j).contDiffAt
      (hU_open.mem_nhds hv₁)).differentiableAt one_ne_zero
  have hg_diff : DifferentiableAt ℝ (fieldGrad W) v₁ :=
    ((contDiffOn_fieldGrad hU_open hW).contDiffAt (hU_open.mem_nhds hv₁)).differentiableAt
      (by norm_num)
  have hC2_sm : ∀ i j : Fin p,
      DifferentiableAt ℝ (fun g₁ ↦ onePIVertex2 W U g₁ i j) (fieldGrad W v₁) := fun i j ↦ by
    have himg_open := (fieldGrad_diffeo hU_open hU_conv (n := 1) le_rfl hW2 hhess).2.1
    exact ((contDiffOn_onePIVertex2 hU_open hU_conv (n := 1) le_rfl hW hhess i j).contDiffAt
      (himg_open.mem_nhds ⟨v₁, hv₁, rfl⟩)).differentiableAt one_ne_zero
  have hC2_diff : ∀ i j : Fin p,
      DifferentiableAt ℝ (fun y ↦ onePIVertex2Matrix W U (fieldGrad W y) i j) v₁ := fun i j ↦
    (hC2_sm i j).comp v₁ hg_diff
  have hpart := matrix_mul_neg_eq_one_partial hAB_nhds hG2_diff hC2_diff a b c
  have hC2_comp : ∀ e f : Fin p,
      dE (fun y ↦ onePIVertex2Matrix W U (fieldGrad W y) e f) c v₁ =
        ∑ g : Fin p, connectedGreen2 W v₁ c g * onePIVertex3 W U (fieldGrad W v₁) e f g :=
    fun e f ↦ by
      simp only [onePIVertex2Matrix_apply]
      rw [dE_comp (hC2_sm e f) hg_diff c]
      refine Finset.sum_congr rfl fun g _ ↦ ?_
      have hfg : (fun y ↦ fieldGrad W y g) = dE W g := funext fun y ↦ fieldGrad_apply W y g
      rw [hfg, ← connectedGreen2_def]
      have hsym : connectedGreen2 W v₁ g c = connectedGreen2 W v₁ c g :=
        connectedGreen2_symm (hW2.contDiffAt (hU_open.mem_nhds hv₁)) g c
      rw [hsym, ← onePIVertex3_def]
  rw [← dE_connectedGreen2]
  simp only [connectedGreen2Matrix_apply] at hpart
  rw [hpart]
  refine Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun f _ ↦ ?_
  rw [hC2_comp e f, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  ring

private lemma sum_push2 {p : ℕ} (F : Fin p → Fin p → Fin p → ℝ) :
    (∑ x : Fin p, ∑ a : Fin p, ∑ b : Fin p, F x a b) =
      ∑ a : Fin p, ∑ b : Fin p, ∑ x : Fin p, F x a b :=
  Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm)

private lemma sum_push3 {p : ℕ} (F : Fin p → Fin p → Fin p → Fin p → ℝ) :
    (∑ x : Fin p, ∑ a : Fin p, ∑ b : Fin p, ∑ c : Fin p, F x a b c) =
      ∑ a : Fin p, ∑ b : Fin p, ∑ c : Fin p, ∑ x : Fin p, F x a b c :=
  Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦ sum_push2 _)

private lemma sum_push4 {p : ℕ} (F : Fin p → Fin p → Fin p → Fin p → Fin p → ℝ) :
    (∑ x : Fin p, ∑ a : Fin p, ∑ b : Fin p, ∑ c : Fin p, ∑ d : Fin p, F x a b c d) =
      ∑ a : Fin p, ∑ b : Fin p, ∑ c : Fin p, ∑ d : Fin p, ∑ x : Fin p, F x a b c d :=
  Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦ sum_push3 _)

/-- 1PI decomposition of the connected 4-point Green's function (Eq. 18, `eq:beta4ViaGammas`). -/
theorem connectedGreen4_via_onePI {W : FieldSpace p → ℝ} {U : Set (FieldSpace p)}
    (hU_open : IsOpen U) (hU_conv : Convex ℝ U) (hW : ContDiffOn ℝ 4 W U)
    (hhess : ∀ v₁ ∈ U, ∀ h ≠ 0, 0 < fderiv ℝ (fun y ↦ fderiv ℝ W y h) v₁ h)
    {v₁ : FieldSpace p} (hv₁ : v₁ ∈ U) (a b c d : Fin p) :
    connectedGreen4 W v₁ a b c d =
      ∑ e : Fin p, ∑ f : Fin p, ∑ g : Fin p, ∑ h : Fin p,
        connectedGreen2 W v₁ a e * connectedGreen2 W v₁ c g *
          onePIVertex4 W U (fieldGrad W v₁) e f g h *
          connectedGreen2 W v₁ f b * connectedGreen2 W v₁ h d +
      ∑ e : Fin p, ∑ f : Fin p, ∑ g : Fin p, ∑ h : Fin p, ∑ i : Fin p, ∑ j : Fin p,
        connectedGreen2 W v₁ a e * connectedGreen2 W v₁ d h *
          onePIVertex3 W U (fieldGrad W v₁) e h i * connectedGreen2 W v₁ i j *
          onePIVertex3 W U (fieldGrad W v₁) j f g * connectedGreen2 W v₁ f b *
          connectedGreen2 W v₁ g c +
      ∑ e : Fin p, ∑ f : Fin p, ∑ g : Fin p, ∑ h : Fin p, ∑ i : Fin p, ∑ j : Fin p,
        connectedGreen2 W v₁ b e * connectedGreen2 W v₁ d h *
          onePIVertex3 W U (fieldGrad W v₁) e h i * connectedGreen2 W v₁ i j *
          onePIVertex3 W U (fieldGrad W v₁) j f g * connectedGreen2 W v₁ f a *
          connectedGreen2 W v₁ g c +
      ∑ e : Fin p, ∑ f : Fin p, ∑ g : Fin p, ∑ h : Fin p, ∑ i : Fin p, ∑ j : Fin p,
        connectedGreen2 W v₁ c e * connectedGreen2 W v₁ d h *
          onePIVertex3 W U (fieldGrad W v₁) e h i * connectedGreen2 W v₁ i j *
          onePIVertex3 W U (fieldGrad W v₁) j f g * connectedGreen2 W v₁ f b *
          connectedGreen2 W v₁ g a := by
  have hW3 : ContDiffOn ℝ 3 W U := hW.of_le (by norm_num)
  have hW2 : ContDiffOn ℝ 2 W U := hW.of_le (by norm_num)
  have hW_at3 : ContDiffAt ℝ 3 W v₁ := hW3.contDiffAt (hU_open.mem_nhds hv₁)
  have hW_at2 : ContDiffAt ℝ 2 W v₁ := hW2.contDiffAt (hU_open.mem_nhds hv₁)
  have hg₁_mem : fieldGrad W v₁ ∈ fieldGrad W '' U := ⟨v₁, hv₁, rfl⟩
  have himg_open := (fieldGrad_diffeo hU_open hU_conv (n := 1) le_rfl hW2 hhess).2.1
  have hG2_diff : ∀ i j : Fin p, DifferentiableAt ℝ (fun y ↦ connectedGreen2 W y i j) v₁ :=
    fun i j ↦ ((contDiffOn_connectedGreen2 hU_open (m := 2) hW i j).contDiffAt
      (hU_open.mem_nhds hv₁)).differentiableAt (by norm_num)
  have hg_diff : DifferentiableAt ℝ (fieldGrad W) v₁ :=
    ((contDiffOn_fieldGrad hU_open hW3).contDiffAt (hU_open.mem_nhds hv₁)).differentiableAt
      (by norm_num)
  have hC3_diff_at : ∀ e f g : Fin p,
      DifferentiableAt ℝ (fun g₁ ↦ onePIVertex3 W U g₁ e f g) (fieldGrad W v₁) := fun e f g ↦
    ((contDiffOn_onePIVertex3 hU_open hU_conv (n := 1) le_rfl hW hhess e f g).contDiffAt
      (himg_open.mem_nhds hg₁_mem)).differentiableAt one_ne_zero
  have hC3_diff : ∀ e f g : Fin p,
      DifferentiableAt ℝ (fun y ↦ onePIVertex3 W U (fieldGrad W y) e f g) v₁ := fun e f g ↦
    (hC3_diff_at e f g).comp v₁ hg_diff
  have hd_C3 : ∀ e f g : Fin p,
      dE (fun y ↦ onePIVertex3 W U (fieldGrad W y) e f g) d v₁ =
        ∑ h : Fin p, onePIVertex4 W U (fieldGrad W v₁) e f g h * connectedGreen2 W v₁ h d :=
    fun e f g ↦ by
      rw [dE_comp (hC3_diff_at e f g) hg_diff d]
      refine Finset.sum_congr rfl fun h _ ↦ ?_
      have hfg : (fun y ↦ fieldGrad W y h) = dE W h := funext fun y ↦ fieldGrad_apply W y h
      rw [hfg, ← connectedGreen2_def, ← onePIVertex4_def]
      ring
  have hev : (fun y ↦ connectedGreen3 W y a b c) =ᶠ[𝓝 v₁] fun y ↦
      ∑ e : Fin p, ∑ f : Fin p, ∑ g : Fin p,
        connectedGreen2 W y a e * connectedGreen2 W y c g *
          onePIVertex3 W U (fieldGrad W y) e f g * connectedGreen2 W y f b := by
    filter_upwards [hU_open.mem_nhds hv₁] with y hy
    exact connectedGreen3_via_onePI hU_open hU_conv hW3 hhess hy a b c
  rw [← dE_connectedGreen3, dE_congr_of_eventuallyEq hev]
  have hprod_diff : ∀ e f g : Fin p, DifferentiableAt ℝ
      (fun y ↦ connectedGreen2 W y a e * connectedGreen2 W y c g *
        onePIVertex3 W U (fieldGrad W y) e f g * connectedGreen2 W y f b) v₁ := fun e f g ↦
    (((hG2_diff a e).mul (hG2_diff c g)).mul (hC3_diff e f g)).mul (hG2_diff f b)
  rw [dE_sum Finset.univ (fun e y ↦ ∑ f : Fin p, ∑ g : Fin p,
      connectedGreen2 W y a e * connectedGreen2 W y c g *
        onePIVertex3 W U (fieldGrad W y) e f g * connectedGreen2 W y f b)
    (fun e _ ↦ DifferentiableAt.fun_sum fun f _ ↦
      DifferentiableAt.fun_sum fun g _ ↦ hprod_diff e f g)]
  have hterm : ∀ e f g : Fin p,
      dE (fun y ↦ connectedGreen2 W y a e * connectedGreen2 W y c g *
        onePIVertex3 W U (fieldGrad W y) e f g * connectedGreen2 W y f b) d v₁ =
      (∑ h : Fin p, connectedGreen2 W v₁ a e * connectedGreen2 W v₁ c g *
        onePIVertex4 W U (fieldGrad W v₁) e f g h *
        connectedGreen2 W v₁ f b * connectedGreen2 W v₁ h d) +
      connectedGreen3 W v₁ a e d * connectedGreen2 W v₁ c g *
        onePIVertex3 W U (fieldGrad W v₁) e f g * connectedGreen2 W v₁ f b +
      connectedGreen2 W v₁ a e * connectedGreen2 W v₁ c g *
        onePIVertex3 W U (fieldGrad W v₁) e f g * connectedGreen3 W v₁ f b d +
      connectedGreen2 W v₁ a e * connectedGreen3 W v₁ c g d *
        onePIVertex3 W U (fieldGrad W v₁) e f g * connectedGreen2 W v₁ f b := fun e f g ↦ by
    rw [dE_mul4 (hG2_diff a e) (hG2_diff c g) (hC3_diff e f g) (hG2_diff f b) d]
    rw [hd_C3 e f g, dE_connectedGreen2, dE_connectedGreen2, dE_connectedGreen2]
    simp only [Finset.mul_sum, Finset.sum_mul]
    have hrew : (∑ x : Fin p,
        connectedGreen2 W v₁ a e * connectedGreen2 W v₁ c g *
          (onePIVertex4 W U (fieldGrad W v₁) e f g x * connectedGreen2 W v₁ x d) *
          connectedGreen2 W v₁ f b) =
        ∑ h : Fin p, connectedGreen2 W v₁ a e * connectedGreen2 W v₁ c g *
          onePIVertex4 W U (fieldGrad W v₁) e f g h *
          connectedGreen2 W v₁ f b * connectedGreen2 W v₁ h d := by
      refine Finset.sum_congr rfl fun h _ ↦ ?_
      ring
    rw [hrew]
    ring
  have hsum_all :
      (∑ e : Fin p, dE (fun y ↦ ∑ f : Fin p, ∑ g : Fin p,
        connectedGreen2 W y a e * connectedGreen2 W y c g *
          onePIVertex3 W U (fieldGrad W y) e f g * connectedGreen2 W y f b) d v₁) =
      (∑ e : Fin p, ∑ f : Fin p, ∑ g : Fin p, ∑ h : Fin p,
        connectedGreen2 W v₁ a e * connectedGreen2 W v₁ c g *
          onePIVertex4 W U (fieldGrad W v₁) e f g h *
          connectedGreen2 W v₁ f b * connectedGreen2 W v₁ h d) +
      (∑ e : Fin p, ∑ f : Fin p, ∑ g : Fin p,
        connectedGreen3 W v₁ a e d * connectedGreen2 W v₁ c g *
          onePIVertex3 W U (fieldGrad W v₁) e f g * connectedGreen2 W v₁ f b) +
      (∑ e : Fin p, ∑ f : Fin p, ∑ g : Fin p,
        connectedGreen2 W v₁ a e * connectedGreen2 W v₁ c g *
          onePIVertex3 W U (fieldGrad W v₁) e f g * connectedGreen3 W v₁ f b d) +
      (∑ e : Fin p, ∑ f : Fin p, ∑ g : Fin p,
        connectedGreen2 W v₁ a e * connectedGreen3 W v₁ c g d *
          onePIVertex3 W U (fieldGrad W v₁) e f g * connectedGreen2 W v₁ f b) := by
    have hstep : ∀ e : Fin p,
        dE (fun y ↦ ∑ f : Fin p, ∑ g : Fin p,
          connectedGreen2 W y a e * connectedGreen2 W y c g *
            onePIVertex3 W U (fieldGrad W y) e f g * connectedGreen2 W y f b) d v₁ =
        ∑ f : Fin p, ∑ g : Fin p,
          dE (fun y ↦ connectedGreen2 W y a e * connectedGreen2 W y c g *
            onePIVertex3 W U (fieldGrad W y) e f g * connectedGreen2 W y f b) d v₁ := fun e ↦ by
      rw [dE_sum Finset.univ (fun f y ↦ ∑ g : Fin p, connectedGreen2 W y a e *
        connectedGreen2 W y c g * onePIVertex3 W U (fieldGrad W y) e f g * connectedGreen2 W y f b)
        (fun f _ ↦ DifferentiableAt.fun_sum fun g _ ↦ hprod_diff e f g)]
      refine Finset.sum_congr rfl fun f _ ↦ ?_
      exact dE_sum Finset.univ _ (fun g _ ↦ hprod_diff e f g) d
    simp_rw [hstep, hterm, Finset.sum_add_distrib]
  rw [hsum_all]
  have hexp_G3 : ∀ x j : Fin p, connectedGreen3 W v₁ x j d =
      ∑ e : Fin p, ∑ h : Fin p, ∑ i : Fin p,
        connectedGreen2 W v₁ x e * connectedGreen2 W v₁ d h *
          onePIVertex3 W U (fieldGrad W v₁) e h i * connectedGreen2 W v₁ i j := fun x j ↦ by
    rw [connectedGreen3_via_onePI hU_open hU_conv hW3 hhess hv₁ x j d]
    refine Finset.sum_congr rfl fun e _ ↦ Finset.sum_comm.trans ?_
    refine Finset.sum_congr rfl fun h _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    rw [onePIVertex3_swap₂₃ hU_open hU_conv hW3 hhess hg₁_mem e i h]
  have h1PR_B :
      (∑ j : Fin p, ∑ f : Fin p, ∑ g : Fin p,
        connectedGreen3 W v₁ a j d * connectedGreen2 W v₁ c g *
          onePIVertex3 W U (fieldGrad W v₁) j f g * connectedGreen2 W v₁ f b) =
      ∑ e : Fin p, ∑ f : Fin p, ∑ g : Fin p, ∑ h : Fin p, ∑ i : Fin p, ∑ j : Fin p,
        connectedGreen2 W v₁ a e * connectedGreen2 W v₁ d h *
          onePIVertex3 W U (fieldGrad W v₁) e h i * connectedGreen2 W v₁ i j *
          onePIVertex3 W U (fieldGrad W v₁) j f g * connectedGreen2 W v₁ f b *
          connectedGreen2 W v₁ g c := by
    let T : Fin p → Fin p → Fin p → Fin p → Fin p → Fin p → ℝ := fun e f g h i j ↦
      connectedGreen2 W v₁ a e * connectedGreen2 W v₁ d h *
        onePIVertex3 W U (fieldGrad W v₁) e h i * connectedGreen2 W v₁ i j *
        connectedGreen2 W v₁ c g * onePIVertex3 W U (fieldGrad W v₁) j f g *
        connectedGreen2 W v₁ f b
    have hlhs : (∑ j : Fin p, ∑ f : Fin p, ∑ g : Fin p,
        connectedGreen3 W v₁ a j d * connectedGreen2 W v₁ c g *
          onePIVertex3 W U (fieldGrad W v₁) j f g * connectedGreen2 W v₁ f b) =
        ∑ j : Fin p, ∑ f : Fin p, ∑ g : Fin p, ∑ e : Fin p, ∑ h : Fin p, ∑ i : Fin p,
          T e f g h i j := by
      simp_rw [hexp_G3 a, Finset.sum_mul]
      rfl
    have hreord : (∑ j : Fin p, ∑ f : Fin p, ∑ g : Fin p, ∑ e : Fin p, ∑ h : Fin p,
        ∑ i : Fin p, T e f g h i j) =
        ∑ e : Fin p, ∑ f : Fin p, ∑ g : Fin p, ∑ h : Fin p, ∑ i : Fin p, ∑ j : Fin p,
          T e f g h i j := by
      rw [← sum_push3 (fun e j f g ↦ ∑ h, ∑ i, T e f g h i j)]
      exact Finset.sum_congr rfl fun e _ ↦ sum_push4 _
    rw [hlhs, hreord]
    refine Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun f _ ↦
      Finset.sum_congr rfl fun g _ ↦ Finset.sum_congr rfl fun h _ ↦
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [T, connectedGreen2_symm hW_at2 c g]
    ring
  have h1PR_C :
      (∑ f : Fin p, ∑ j : Fin p, ∑ g : Fin p,
        connectedGreen2 W v₁ a f * connectedGreen2 W v₁ c g *
          onePIVertex3 W U (fieldGrad W v₁) f j g * connectedGreen3 W v₁ j b d) =
      ∑ e : Fin p, ∑ f : Fin p, ∑ g : Fin p, ∑ h : Fin p, ∑ i : Fin p, ∑ j : Fin p,
        connectedGreen2 W v₁ b e * connectedGreen2 W v₁ d h *
          onePIVertex3 W U (fieldGrad W v₁) e h i * connectedGreen2 W v₁ i j *
          onePIVertex3 W U (fieldGrad W v₁) j f g * connectedGreen2 W v₁ f a *
          connectedGreen2 W v₁ g c := by
    let T : Fin p → Fin p → Fin p → Fin p → Fin p → Fin p → ℝ := fun e f g h i j ↦
      connectedGreen2 W v₁ a f * connectedGreen2 W v₁ c g *
        onePIVertex3 W U (fieldGrad W v₁) f j g *
        (connectedGreen2 W v₁ b e * connectedGreen2 W v₁ d h *
          onePIVertex3 W U (fieldGrad W v₁) e h i * connectedGreen2 W v₁ i j)
    have hexp : ∀ j : Fin p, connectedGreen3 W v₁ j b d =
        ∑ e : Fin p, ∑ h : Fin p, ∑ i : Fin p,
          connectedGreen2 W v₁ b e * connectedGreen2 W v₁ d h *
            onePIVertex3 W U (fieldGrad W v₁) e h i * connectedGreen2 W v₁ i j := fun j ↦
      (connectedGreen3_swap₁₂ hW_at3 j b d).trans (hexp_G3 b j)
    have hlhs : (∑ f : Fin p, ∑ j : Fin p, ∑ g : Fin p,
        connectedGreen2 W v₁ a f * connectedGreen2 W v₁ c g *
          onePIVertex3 W U (fieldGrad W v₁) f j g * connectedGreen3 W v₁ j b d) =
        ∑ f : Fin p, ∑ j : Fin p, ∑ g : Fin p, ∑ e : Fin p, ∑ h : Fin p, ∑ i : Fin p,
          T e f g h i j := by
      simp_rw [hexp, Finset.mul_sum]
      rfl
    have hreord : (∑ f : Fin p, ∑ j : Fin p, ∑ g : Fin p, ∑ e : Fin p, ∑ h : Fin p,
        ∑ i : Fin p, T e f g h i j) =
        ∑ e : Fin p, ∑ f : Fin p, ∑ g : Fin p, ∑ h : Fin p, ∑ i : Fin p, ∑ j : Fin p,
          T e f g h i j := by
      rw [← sum_push3 (fun e f j g ↦ ∑ h, ∑ i, T e f g h i j)]
      exact Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun f _ ↦ sum_push3 _
    rw [hlhs, hreord]
    refine Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun f _ ↦
      Finset.sum_congr rfl fun g _ ↦ Finset.sum_congr rfl fun h _ ↦
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [T, onePIVertex3_swap₁₂ hU_open hU_conv hW3 hhess hg₁_mem f j g,
      connectedGreen2_symm hW_at2 a f, connectedGreen2_symm hW_at2 c g]
    ring
  have h1PR_D :
      (∑ g : Fin p, ∑ f : Fin p, ∑ j : Fin p,
        connectedGreen2 W v₁ a g * connectedGreen3 W v₁ c j d *
          onePIVertex3 W U (fieldGrad W v₁) g f j * connectedGreen2 W v₁ f b) =
      ∑ e : Fin p, ∑ f : Fin p, ∑ g : Fin p, ∑ h : Fin p, ∑ i : Fin p, ∑ j : Fin p,
        connectedGreen2 W v₁ c e * connectedGreen2 W v₁ d h *
          onePIVertex3 W U (fieldGrad W v₁) e h i * connectedGreen2 W v₁ i j *
          onePIVertex3 W U (fieldGrad W v₁) j f g * connectedGreen2 W v₁ f b *
          connectedGreen2 W v₁ g a := by
    let T : Fin p → Fin p → Fin p → Fin p → Fin p → Fin p → ℝ := fun e f g h i j ↦
      connectedGreen2 W v₁ a g *
        (connectedGreen2 W v₁ c e * connectedGreen2 W v₁ d h *
          onePIVertex3 W U (fieldGrad W v₁) e h i * connectedGreen2 W v₁ i j) *
        onePIVertex3 W U (fieldGrad W v₁) g f j * connectedGreen2 W v₁ f b
    have hlhs : (∑ g : Fin p, ∑ f : Fin p, ∑ j : Fin p,
        connectedGreen2 W v₁ a g * connectedGreen3 W v₁ c j d *
          onePIVertex3 W U (fieldGrad W v₁) g f j * connectedGreen2 W v₁ f b) =
        ∑ g : Fin p, ∑ f : Fin p, ∑ j : Fin p, ∑ e : Fin p, ∑ h : Fin p, ∑ i : Fin p,
          T e f g h i j := by
      simp_rw [hexp_G3 c, Finset.mul_sum, Finset.sum_mul]
      rfl
    have hreord : (∑ g : Fin p, ∑ f : Fin p, ∑ j : Fin p, ∑ e : Fin p, ∑ h : Fin p,
        ∑ i : Fin p, T e f g h i j) =
        ∑ e : Fin p, ∑ f : Fin p, ∑ g : Fin p, ∑ h : Fin p, ∑ i : Fin p, ∑ j : Fin p,
          T e f g h i j := by
      rw [← sum_push3 (fun e g f j ↦ ∑ h, ∑ i, T e f g h i j)]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun f _ ↦ Finset.sum_congr rfl fun g _ ↦ sum_push2 _
    rw [hlhs, hreord]
    refine Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun f _ ↦
      Finset.sum_congr rfl fun g _ ↦ Finset.sum_congr rfl fun h _ ↦
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [T, onePIVertex3_swap₁₃ hU_open hU_conv hW3 hhess hg₁_mem g f j,
      connectedGreen2_symm hW_at2 a g]
    ring
  rw [h1PR_B, h1PR_C, h1PR_D]

end DysonAndOnePI

/-! ### 6. Even Theories at Zero Source Field -/

section EvenTheory

variable {p : ℕ}

private lemma even_dE_odd {f : FieldSpace p → ℝ} {S : Set (FieldSpace p)}
    (hS_open : IsOpen S) (hS_neg : ∀ x ∈ S, -x ∈ S) (hf_even : ∀ x ∈ S, f (-x) = f x)
    (hf_sm : ∀ x ∈ S, DifferentiableAt ℝ f x) {x : FieldSpace p} (hx : x ∈ S) (a : Fin p) :
    dE f a (-x) = -dE f a x := by
  have hev : (fun y ↦ f (-y)) =ᶠ[𝓝 x] f := by
    filter_upwards [hS_open.mem_nhds hx] with y hy
    exact hf_even y hy
  have hcomp : HasFDerivAt (fun y ↦ f (-y))
      ((fderiv ℝ f (-x)).comp (-ContinuousLinearMap.id ℝ (FieldSpace p))) x :=
    (hf_sm (-x) (hS_neg x hx)).hasFDerivAt.comp x (hasFDerivAt_id x).neg
  have hderiv : fderiv ℝ f x =
      (fderiv ℝ f (-x)).comp (-ContinuousLinearMap.id ℝ (FieldSpace p)) :=
    hev.fderiv_eq.symm.trans hcomp.fderiv
  have hval := DFunLike.congr_fun hderiv (eVec a)
  rw [dE_def, dE_def]
  simp only [ContinuousLinearMap.comp_apply, neg_apply, ContinuousLinearMap.coe_id', id_eq,
    map_neg] at hval
  linarith

private lemma odd_dE_even {f : FieldSpace p → ℝ} {S : Set (FieldSpace p)}
    (hS_open : IsOpen S) (hS_neg : ∀ x ∈ S, -x ∈ S) (hf_odd : ∀ x ∈ S, f (-x) = -f x)
    (hf_sm : ∀ x ∈ S, DifferentiableAt ℝ f x) {x : FieldSpace p} (hx : x ∈ S) (a : Fin p) :
    dE f a (-x) = dE f a x := by
  have hev : (fun y ↦ f (-y)) =ᶠ[𝓝 x] fun y ↦ -f y := by
    filter_upwards [hS_open.mem_nhds hx] with y hy
    exact hf_odd y hy
  have hcomp : HasFDerivAt (fun y ↦ f (-y))
      ((fderiv ℝ f (-x)).comp (-ContinuousLinearMap.id ℝ (FieldSpace p))) x :=
    (hf_sm (-x) (hS_neg x hx)).hasFDerivAt.comp x (hasFDerivAt_id x).neg
  have hneg : HasFDerivAt (fun y ↦ -f y) (-(fderiv ℝ f x)) x := (hf_sm x hx).hasFDerivAt.neg
  have hderiv : -(fderiv ℝ f x) =
      (fderiv ℝ f (-x)).comp (-ContinuousLinearMap.id ℝ (FieldSpace p)) :=
    hneg.fderiv.symm.trans (hev.fderiv_eq.symm.trans hcomp.fderiv)
  have hval := DFunLike.congr_fun hderiv (eVec a)
  rw [dE_def, dE_def]
  simp only [ContinuousLinearMap.comp_apply, neg_apply, ContinuousLinearMap.coe_id', id_eq,
    map_neg] at hval
  linarith

private lemma even_dE_zero {f : FieldSpace p → ℝ} {S : Set (FieldSpace p)}
    (hS_open : IsOpen S) (h0 : (0 : FieldSpace p) ∈ S) (hS_neg : ∀ x ∈ S, -x ∈ S)
    (hf_even : ∀ x ∈ S, f (-x) = f x) (hf_sm : ∀ x ∈ S, DifferentiableAt ℝ f x) (a : Fin p) :
    dE f a 0 = 0 := by
  have h := even_dE_odd hS_open hS_neg hf_even hf_sm h0 a
  rw [neg_zero] at h
  linarith

private lemma even_dE_dE_dE_zero {f : FieldSpace p → ℝ} {S : Set (FieldSpace p)}
    (hS_open : IsOpen S) (h0 : (0 : FieldSpace p) ∈ S) (hS_neg : ∀ x ∈ S, -x ∈ S)
    (hf_even : ∀ x ∈ S, f (-x) = f x) (hf_sm : ContDiffOn ℝ 3 f S) (a b c : Fin p) :
    dE (fun y ↦ dE (dE f a) b y) c 0 = 0 := by
  have hf1_diff : ∀ x ∈ S, DifferentiableAt ℝ f x := fun _ hx ↦
    (hf_sm.contDiffAt (hS_open.mem_nhds hx)).differentiableAt (by norm_num)
  have hodd1 : ∀ x ∈ S, dE f a (-x) = -dE f a x := fun x hx ↦
    even_dE_odd hS_open hS_neg hf_even hf1_diff hx a
  have hf2_diff : ∀ x ∈ S, DifferentiableAt ℝ (dE f a) x := fun _ hx ↦
    (contDiffAt_dE (m := 2) (hf_sm.contDiffAt (hS_open.mem_nhds hx)) a).differentiableAt
      (by norm_num)
  have heven2 : ∀ x ∈ S, dE (dE f a) b (-x) = dE (dE f a) b x := fun x hx ↦
    odd_dE_even hS_open hS_neg hodd1 hf2_diff hx b
  have hf3_diff : ∀ x ∈ S, DifferentiableAt ℝ (dE (dE f a) b) x := fun _ hx ↦
    (contDiffAt_dE (m := 1) (contDiffAt_dE (m := 2)
      (hf_sm.contDiffAt (hS_open.mem_nhds hx)) a) b).differentiableAt one_ne_zero
  exact even_dE_zero hS_open h0 hS_neg heven2 hf3_diff c

theorem connectedGreen1_zero_of_even {W : FieldSpace p → ℝ} {U : Set (FieldSpace p)}
    (hU_open : IsOpen U) (h0 : (0 : FieldSpace p) ∈ U) (hU_neg : ∀ v₁ ∈ U, -v₁ ∈ U)
    (hW_even : ∀ v₁ ∈ U, W (-v₁) = W v₁) (hW : ContDiffOn ℝ 1 W U) (a : Fin p) :
    connectedGreen1 W 0 a = 0 :=
  even_dE_zero hU_open h0 hU_neg hW_even
    (fun _ hx ↦ (hW.contDiffAt (hU_open.mem_nhds hx)).differentiableAt one_ne_zero) a

theorem fieldGrad_zero_of_even {W : FieldSpace p → ℝ} {U : Set (FieldSpace p)}
    (hU_open : IsOpen U) (h0 : (0 : FieldSpace p) ∈ U) (hU_neg : ∀ v₁ ∈ U, -v₁ ∈ U)
    (hW_even : ∀ v₁ ∈ U, W (-v₁) = W v₁) (hW : ContDiffOn ℝ 1 W U) :
    fieldGrad W 0 = 0 := by
  ext a
  simp only [fieldGrad_apply, PiLp.zero_apply]
  exact connectedGreen1_zero_of_even hU_open h0 hU_neg hW_even hW a

theorem invFieldGrad_zero_of_even {W : FieldSpace p → ℝ} {U : Set (FieldSpace p)}
    (hU_open : IsOpen U) (hU_conv : Convex ℝ U) (h0 : (0 : FieldSpace p) ∈ U)
    (hU_neg : ∀ v₁ ∈ U, -v₁ ∈ U) (hW_even : ∀ v₁ ∈ U, W (-v₁) = W v₁)
    (hW : ContDiffOn ℝ 2 W U)
    (hhess : ∀ v₁ ∈ U, ∀ h ≠ 0, 0 < fderiv ℝ (fun y ↦ fderiv ℝ W y h) v₁ h) :
    invFieldGrad W U 0 = 0 := by
  have hg0 : fieldGrad W 0 = 0 :=
    fieldGrad_zero_of_even hU_open h0 hU_neg hW_even (hW.of_le (by norm_num))
  have hinv_grad := (fieldGrad_diffeo hU_open hU_conv (n := 1) le_rfl (by simpa using hW)
    hhess).2.2.2.2.1 0 h0
  rwa [hg0] at hinv_grad

theorem connectedGreen3_zero_of_even {W : FieldSpace p → ℝ} {U : Set (FieldSpace p)}
    (hU_open : IsOpen U) (h0 : (0 : FieldSpace p) ∈ U) (hU_neg : ∀ v₁ ∈ U, -v₁ ∈ U)
    (hW_even : ∀ v₁ ∈ U, W (-v₁) = W v₁) (hW : ContDiffOn ℝ 3 W U) (a b c : Fin p) :
    connectedGreen3 W 0 a b c = 0 :=
  even_dE_dE_dE_zero hU_open h0 hU_neg hW_even hW a b c

theorem onePIVertex3_zero_of_even {W : FieldSpace p → ℝ} {U : Set (FieldSpace p)}
    (hU_open : IsOpen U) (hU_conv : Convex ℝ U) (h0 : (0 : FieldSpace p) ∈ U)
    (hU_neg : ∀ v₁ ∈ U, -v₁ ∈ U) (hW_even : ∀ v₁ ∈ U, W (-v₁) = W v₁)
    (hW : ContDiffOn ℝ 3 W U)
    (hhess : ∀ v₁ ∈ U, ∀ h ≠ 0, 0 < fderiv ℝ (fun y ↦ fderiv ℝ W y h) v₁ h)
    (a b c : Fin p) :
    onePIVertex3 W U 0 a b c = 0 := by
  have hW2 : ContDiffOn ℝ 2 W U := hW.of_le (by norm_num)
  have hW1 : ContDiffOn ℝ 1 W U := hW.of_le (by norm_num)
  obtain ⟨_, himg_open, _, _, hinv_grad, _⟩ :=
    fieldGrad_diffeo hU_open hU_conv (n := 1) le_rfl (by simpa using hW2) hhess
  have hg_odd : ∀ v₁ ∈ U, fieldGrad W (-v₁) = -fieldGrad W v₁ := fun v₁ hv₁ ↦ by
    ext k
    simp only [fieldGrad_apply, PiLp.neg_apply]
    exact even_dE_odd hU_open hU_neg hW_even
      (fun _ hx ↦ (hW1.contDiffAt (hU_open.mem_nhds hx)).differentiableAt one_ne_zero) hv₁ k
  have himg_neg : ∀ g₁ ∈ fieldGrad W '' U, -g₁ ∈ fieldGrad W '' U := by
    rintro g₁ ⟨v₁, hv₁, rfl⟩
    exact ⟨-v₁, hU_neg v₁ hv₁, hg_odd v₁ hv₁⟩
  have hg0_mem : (0 : FieldSpace p) ∈ fieldGrad W '' U :=
    ⟨0, h0, fieldGrad_zero_of_even hU_open h0 hU_neg hW_even hW1⟩
  have hL_even : ∀ g₁ ∈ fieldGrad W '' U, Lambda1 W U (-g₁) = Lambda1 W U g₁ := by
    rintro g₁ ⟨v₁, hv₁, rfl⟩
    have hV1 : invFieldGrad W U (fieldGrad W v₁) = v₁ := hinv_grad v₁ hv₁
    have hV1_neg : invFieldGrad W U (-fieldGrad W v₁) = -v₁ := by
      rw [← hg_odd v₁ hv₁]
      exact hinv_grad (-v₁) (hU_neg v₁ hv₁)
    simp only [Lambda1_def, hV1, hV1_neg, hW_even v₁ hv₁, inner_neg_left, inner_neg_right,
      neg_neg]
  have hL_sm : ContDiffOn ℝ 3 (Lambda1 W U) (fieldGrad W '' U) :=
    contDiffOn_Lambda1 hU_open hU_conv (n := 2) (by norm_num) (by simpa using hW) hhess
  exact even_dE_dE_dE_zero himg_open hg0_mem himg_neg hL_even hL_sm a b c

/-- Simplified 1PI decomposition of `G₄` at `v₁ = 0` for an even theory (`W (-v₁) = W v₁`):
all three one-particle reducible terms vanish, leaving only the 2PI-type 4-leg term. -/
theorem connectedGreen4_via_onePI_of_even {W : FieldSpace p → ℝ} {U : Set (FieldSpace p)}
    (hU_open : IsOpen U) (hU_conv : Convex ℝ U) (h0 : (0 : FieldSpace p) ∈ U)
    (hU_neg : ∀ v₁ ∈ U, -v₁ ∈ U) (hW_even : ∀ v₁ ∈ U, W (-v₁) = W v₁)
    (hW : ContDiffOn ℝ 4 W U)
    (hhess : ∀ v₁ ∈ U, ∀ h ≠ 0, 0 < fderiv ℝ (fun y ↦ fderiv ℝ W y h) v₁ h)
    (a b c d : Fin p) :
    connectedGreen4 W 0 a b c d =
      ∑ e : Fin p, ∑ f : Fin p, ∑ g : Fin p, ∑ h : Fin p,
        connectedGreen2 W 0 a e * connectedGreen2 W 0 c g *
          onePIVertex4 W U 0 e f g h *
          connectedGreen2 W 0 f b * connectedGreen2 W 0 h d := by
  have hW3 : ContDiffOn ℝ 3 W U := hW.of_le (by norm_num)
  have hW1 : ContDiffOn ℝ 1 W U := hW.of_le (by norm_num)
  have hg0 := fieldGrad_zero_of_even hU_open h0 hU_neg hW_even hW1
  have hc3 : ∀ i j k : Fin p, onePIVertex3 W U 0 i j k = 0 :=
    onePIVertex3_zero_of_even hU_open hU_conv h0 hU_neg hW_even hW3 hhess
  have h4 := connectedGreen4_via_onePI hU_open hU_conv hW hhess h0 a b c d
  simpa [hg0, hc3] using h4

end EvenTheory

end Papers.arxiv_2305_16050
