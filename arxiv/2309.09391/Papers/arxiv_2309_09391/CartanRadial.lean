module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Praveen Dennis Xavier, "Towards a dual
   formulation of quantum gravity via metric-curvature bijections", arXiv:2309.09391 (v1),
   https://arxiv.org/abs/2309.09391v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.Analysis.Calculus.DifferentialForm.LieDeriv
public import TauCeti.Analysis.Calculus.DifferentialForm.Poincare
public import TauCeti.Analysis.Calculus.DifferentialForm.Wedge
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.ContinuousAlternatingMap
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.ContDiff.Differentiable
import TauCeti.Analysis.Calculus.DifferentialForm.Basic
import TauCeti.Analysis.Calculus.DifferentialForm.Const
import TauCeti.Analysis.Normed.Module.Alternating.Wedge
import TauCeti.MeasureTheory.Constructions.UnitInterval

/-!
# Radial Cartan Calculus and Homotopy Recovery

Formalizes the conventions, Cartan identities, radial Lie-derivative formula, radial uniqueness,
and Poincaré homotopy recovery lemmas from Section 2 and Sections 3–4 of
`arXiv:2309.09391v1`.

## Main declarations

* `Papers.arxiv_2309_09391.lieDerivForm_extDeriv`: `[L_V, d] = 0` for `C²` forms and fields.
* `Papers.arxiv_2309_09391.lieDerivForm_pairedWedge`: graded derivation of `L_V` on wedges.
* `Papers.arxiv_2309_09391.lieDerivForm_id_eq`: `(L_{\mathfrak r} α) x = Dα(x)(x) + k • α(x)`.
* `Papers.arxiv_2309_09391.eq_zero_of_lieDerivForm_id_eq_zero`: radial uniqueness (`\eqref{uid}`).
* `Papers.arxiv_2309_09391.lieDerivForm_id_poincareHomotopy`:
  `L_{\mathfrak r}(K₀ F) = ι_{\mathfrak r} F`.
* `Papers.arxiv_2309_09391.poincareHomotopy_extDeriv_eq_self`: recovery of radial-gauge forms.
* `Papers.arxiv_2309_09391.radialDoubleIntegral_eq`: change of variables connecting
  `\eqref{ewc}` and `\eqref{rm}` to `\eqref{lrm}`.

## Source correspondence

* `main.tex` (`arXiv:2309.09391v1`), Section 2 (`\label{conv}`,
  `\eqref{Liecom}`–`\eqref{uid}`), Section 3 (`\eqref{int}`), and Section 4.3 (`\eqref{lrm}`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2309_09391

open ContinuousAlternatingMap Filter MeasureTheory Set TauCeti
open scoped Topology unitInterval

section CartanIdentities

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Every exterior derivative of a `C^(n+1)` form is `C^n` at `x`. -/
lemma contDiffAt_extDeriv {k : ℕ} {α : E → E [⋀^Fin k]→L[ℝ] F} {x : E} {n : WithTop ℕ∞}
    (hα : ContDiffAt ℝ (n + 1) α x) :
    ContDiffAt ℝ n (extDeriv α) x := by
  have hf : ContDiffAt ℝ n (fderiv ℝ α) x := hα.fderiv_right (m := n) le_rfl
  have heq : extDeriv α = fun y ↦ alternatizeUncurryFinCLM ℝ E F (fderiv ℝ α y) := by
    ext y v
    rfl
  rw [heq]
  exact (alternatizeUncurryFinCLM ℝ E F).contDiff.contDiffAt.comp x hf

/-- The exterior derivative of a `C^(n+1)` form on an open set is `C^n` on that set. -/
lemma contDiffOn_extDeriv_of_succ {k : ℕ} {α : E → E [⋀^Fin k]→L[ℝ] F} {s : Set E}
    (hs : IsOpen s) {n : WithTop ℕ∞} (hα : ContDiffOn ℝ (n + 1) α s) :
    ContDiffOn ℝ n (extDeriv α) s :=
  fun _ hx ↦ (contDiffAt_extDeriv (hα.contDiffAt (hs.mem_nhds hx))).contDiffWithinAt

/-- A `C^∞` form on an open set has `C^∞` exterior derivative there. -/
lemma contDiffOn_extDeriv {k : ℕ} {α : E → E [⋀^Fin k]→L[ℝ] F} {s : Set E} (hs : IsOpen s)
    (hα : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) α s) :
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (extDeriv α) s := by
  refine contDiffOn_extDeriv_of_succ hs ?_
  simpa only [← WithTop.coe_one, ← WithTop.coe_add, top_add] using hα

/-- The exterior derivative of a `C²` form is differentiable at `x`. -/
lemma differentiableAt_extDeriv_of_contDiffAt {k : ℕ} {α : E → E [⋀^Fin k]→L[ℝ] F} {x : E}
    (hα : ContDiffAt ℝ 2 α x) :
    DifferentiableAt ℝ (extDeriv α) x :=
  (contDiffAt_extDeriv (n := 1) (by simpa only [one_add_one_eq_two] using hα)).differentiableAt
    one_ne_zero

/-- The interior product along a `C^n` vector field preserves `C^n` regularity at a point. -/
lemma contDiffAt_curryLeft {k : ℕ} {α : E → E [⋀^Fin (k + 1)]→L[ℝ] F} {V : E → E} {x : E}
    {n : WithTop ℕ∞} (hα : ContDiffAt ℝ n α x) (hV : ContDiffAt ℝ n V x) :
    ContDiffAt ℝ n (fun y ↦ (α y).curryLeft (V y)) x := by
  let L := (curryLeftLI (𝕜 := ℝ) (E := E) (F := F) (n := k)).toContinuousLinearMap
  exact (L.contDiff.contDiffAt.comp x hα).clm_apply hV

/-- The interior product along a `C^n` vector field preserves `C^n` regularity on a set. -/
lemma contDiffOn_curryLeft {k : ℕ} {α : E → E [⋀^Fin (k + 1)]→L[ℝ] F} {V : E → E} {s : Set E}
    {n : WithTop ℕ∞} (hα : ContDiffOn ℝ n α s) (hV : ContDiffOn ℝ n V s) :
    ContDiffOn ℝ n (fun y ↦ (α y).curryLeft (V y)) s := by
  let L := (curryLeftLI (𝕜 := ℝ) (E := E) (F := F) (n := k)).toContinuousLinearMap
  exact (L.contDiff.comp_contDiffOn hα).clm_apply hV

/-- Commutation of the Lie derivative and exterior derivative (`\eqref{LieAncom}`):
`L_V (dα) = d (L_V α)` at `x` whenever `α` and `V` are `C²` at `x`. -/
theorem lieDerivForm_extDeriv {k : ℕ} {α : E → E [⋀^Fin k]→L[ℝ] F} {V : E → E} {x : E}
    (hα : ContDiffAt ℝ 2 α x) (hV : ContDiffAt ℝ 2 V x) :
    lieDerivForm V (extDeriv α) x = extDeriv (lieDerivForm V α) x := by
  have hdα : DifferentiableAt ℝ (extDeriv α) x := differentiableAt_extDeriv_of_contDiffAt hα
  have hV1 : DifferentiableAt ℝ V x := hV.differentiableAt (by norm_num)
  rw [lieDerivForm_eq_curryLeft_extDeriv_add hdα hV1,
    extDeriv_extDeriv_apply hα (by simp [minSmoothness_of_isRCLikeNormedField]),
    curryLeft_zero, zero_apply, zero_add]
  cases k with
  | zero =>
    have hfun : lieDerivForm V α = fun y ↦ (extDeriv α y).curryLeft (V y) := by
      ext y v
      rw [lieDerivForm_eq_curryLeft_extDeriv]
    rw [hfun]
  | succ k' =>
    have hcur2 : ContDiffAt ℝ 2 (fun y ↦ (α y).curryLeft (V y)) x :=
      contDiffAt_curryLeft hα hV
    have hdα1 : ContDiffAt ℝ 1 (extDeriv α) x :=
      contDiffAt_extDeriv (n := 1) (by simpa only [one_add_one_eq_two] using hα)
    have h1 : DifferentiableAt ℝ (fun y ↦ (extDeriv α y).curryLeft (V y)) x :=
      (contDiffAt_curryLeft hdα1 (hV.of_le (by norm_num))).differentiableAt one_ne_zero
    have h2 : DifferentiableAt ℝ (extDeriv (fun y ↦ (α y).curryLeft (V y))) x :=
      differentiableAt_extDeriv_of_contDiffAt hcur2
    have hev : lieDerivForm V α =ᶠ[𝓝 x]
        (fun y ↦ (extDeriv α y).curryLeft (V y)) +
          extDeriv (fun z ↦ (α z).curryLeft (V z)) := by
      filter_upwards [hα.eventually_differentiableAt (by norm_num),
        hV.eventually_differentiableAt (by norm_num)] with y hyα hyV
      exact lieDerivForm_eq_curryLeft_extDeriv_add hyα hyV
    rw [hev.extDeriv_eq, extDeriv_add h1 h2,
      extDeriv_extDeriv_apply hcur2 (by simp [minSmoothness_of_isRCLikeNormedField]), add_zero]

/-- The Lie derivative is a degree-0 derivation with respect to any continuous bilinear paired
wedge product. -/
theorem lieDerivForm_pairedWedge {F₁ F₂ F₃ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [NormedAddCommGroup F₃] [NormedSpace ℝ F₃]
    (μ : F₁ →L[ℝ] F₂ →L[ℝ] F₃) {k l : ℕ} {V : E → E}
    {φ : E → E [⋀^Fin k]→L[ℝ] F₁} {ψ : E → E [⋀^Fin l]→L[ℝ] F₂} {x : E}
    (hφ : DifferentiableAt ℝ φ x) (hψ : DifferentiableAt ℝ ψ x) :
    lieDerivForm V (fun y ↦ pairedWedge μ μ.continuous₂ (φ y) (ψ y)) x =
      pairedWedge μ μ.continuous₂ (lieDerivForm V φ x) (ψ x) +
        pairedWedge μ μ.continuous₂ (φ x) (lieDerivForm V ψ x) := by
  have h1 : fderiv ℝ (fun y ↦ pairedWedge μ μ.continuous₂ (φ y) (ψ y)) x (V x) =
      pairedWedge μ μ.continuous₂ (fderiv ℝ φ x (V x)) (ψ x) +
        pairedWedge μ μ.continuous₂ (φ x) (fderiv ℝ ψ x (V x)) := by
    rw [fderiv_pairedWedge_apply (differentiableAt_const μ) hφ hψ (V x)]
    simp
  have h2 : (pairedWedge μ μ.continuous₂ (φ x) (ψ x)).fderivCompContinuousLinearMap
        (ContinuousLinearMap.id ℝ E) (fderiv ℝ V x) =
      pairedWedge μ μ.continuous₂
          ((φ x).fderivCompContinuousLinearMap (ContinuousLinearMap.id ℝ E) (fderiv ℝ V x))
          (ψ x) +
        pairedWedge μ μ.continuous₂
          (φ x) ((ψ x).fderivCompContinuousLinearMap (ContinuousLinearMap.id ℝ E)
            (fderiv ℝ V x)) := by
    let W := pairedWedgeCLM (E := E) (F₁ := F₁) (F₂ := F₂) (F₃ := F₃) (k := k) (l := l) μ
    have hL : HasFDerivAt
        (fun g : E →L[ℝ] E ↦ (pairedWedge μ μ.continuous₂ (φ x) (ψ x)).compContinuousLinearMap g)
        ((pairedWedge μ μ.continuous₂ (φ x) (ψ x)).fderivCompContinuousLinearMap
          (ContinuousLinearMap.id ℝ E))
        (ContinuousLinearMap.id ℝ E) := by
      simpa using (hasFDerivAt_const (pairedWedge μ μ.continuous₂ (φ x) (ψ x))
        (ContinuousLinearMap.id ℝ E)).continuousAlternatingMapCompContinuousLinearMap
        (hasFDerivAt_id (ContinuousLinearMap.id ℝ E))
    have hφg : HasFDerivAt (fun g : E →L[ℝ] E ↦ (φ x).compContinuousLinearMap g)
        ((φ x).fderivCompContinuousLinearMap (ContinuousLinearMap.id ℝ E))
        (ContinuousLinearMap.id ℝ E) := by
      simpa using (hasFDerivAt_const (φ x)
        (ContinuousLinearMap.id ℝ E)).continuousAlternatingMapCompContinuousLinearMap
        (hasFDerivAt_id (ContinuousLinearMap.id ℝ E))
    have hψg : HasFDerivAt (fun g : E →L[ℝ] E ↦ (ψ x).compContinuousLinearMap g)
        ((ψ x).fderivCompContinuousLinearMap (ContinuousLinearMap.id ℝ E))
        (ContinuousLinearMap.id ℝ E) := by
      simpa using (hasFDerivAt_const (ψ x)
        (ContinuousLinearMap.id ℝ E)).continuousAlternatingMapCompContinuousLinearMap
        (hasFDerivAt_id (ContinuousLinearMap.id ℝ E))
    have hR := (W.hasFDerivAt.comp (ContinuousLinearMap.id ℝ E) hφg).clm_apply hψg
    have hR' : HasFDerivAt
        (fun g : E →L[ℝ] E ↦ (pairedWedge μ μ.continuous₂ (φ x) (ψ x)).compContinuousLinearMap g)
        _ (ContinuousLinearMap.id ℝ E) :=
      hR.congr_of_eventuallyEq (Filter.Eventually.of_forall fun g ↦ by
        dsimp only [Function.comp_def, W]
        rw [pairedWedgeCLM_apply]
        exact pairedWedge_compContinuousLinearMap μ μ.continuous₂ (φ x) (ψ x) g)
    have hu := congrArg (fun T : (E →L[ℝ] E) →L[ℝ] E [⋀^Fin (k + l)]→L[ℝ] F₃ ↦
      T (fderiv ℝ V x)) (hL.unique hR')
    have hφid : (φ x).compContinuousLinearMap (ContinuousLinearMap.id ℝ E) = φ x := by
      ext v
      rfl
    have hψid : (ψ x).compContinuousLinearMap (ContinuousLinearMap.id ℝ E) = ψ x := by
      ext v
      rfl
    simpa [W, hφid, hψid, add_comm] using hu
  rw [lieDerivForm_def, h1, h2, lieDerivForm_def, lieDerivForm_def,
    pairedWedge_add_left, pairedWedge_add_right]
  abel

end CartanIdentities

section RadialVectorField

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Radial Lie-derivative identity (`\eqref{Lie}`): along `V = id`,
`lieDerivForm id α x = fderiv ℝ α x x + k • α x`. -/
theorem lieDerivForm_id_eq {k : ℕ} (α : E → E [⋀^Fin k]→L[ℝ] F) (x : E) :
    lieDerivForm (id : E → E) α x = fderiv ℝ α x x + k • α x := by
  ext v
  rw [lieDerivForm_apply, show (id : E → E) = fun y ↦ y from rfl, fderiv_fun_id]
  simp only [ContinuousLinearMap.id_apply, Function.update_eq_self, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.smul_apply]

/-- Pointwise evaluation of `lieDerivForm id α x`. -/
theorem lieDerivForm_id_apply {k : ℕ} (α : E → E [⋀^Fin k]→L[ℝ] F) (x : E) (v : Fin k → E) :
    lieDerivForm (id : E → E) α x v = fderiv ℝ α x x v + k • α x v := by
  rw [lieDerivForm_id_eq, ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply]

/-- Derivative along a ray `t ↦ t ^ (m + 1) • α (t • x)` in positive degree (`\eqref{uid}`). -/
theorem hasDerivAt_pow_smul_ray {m : ℕ} {α : E → E [⋀^Fin (m + 1)]→L[ℝ] F} {x : E} {t : ℝ}
    (hα : DifferentiableAt ℝ α (t • x)) :
    HasDerivAt (fun s : ℝ ↦ s ^ (m + 1) • α (s • x))
      (t ^ m • lieDerivForm (id : E → E) α (t • x)) t := by
  have hray : HasDerivAt (fun s : ℝ ↦ α (s • x)) (fderiv ℝ α (t • x) x) t := by
    have hsmul : HasDerivAt (fun s : ℝ ↦ s • x) x t := by
      simpa only [id_eq, one_smul] using (hasDerivAt_id t).smul_const x
    exact hα.hasFDerivAt.comp_hasDerivAt t hsmul
  refine ((hasDerivAt_pow (m + 1) t).smul hray).congr_deriv ?_
  have hf1 : t ^ (m + 1) • fderiv ℝ α (t • x) x = t ^ m • fderiv ℝ α (t • x) (t • x) := by
    rw [pow_succ, mul_smul, ← map_smul]
  have hf2 : ((↑(m + 1) : ℝ) * t ^ m) • α (t • x) = t ^ m • ((m + 1 : ℕ) • α (t • x)) := by
    rw [mul_comm, ← smul_smul, Nat.cast_smul_eq_nsmul]
  rw [lieDerivForm_id_eq, smul_add, Nat.add_sub_cancel, hf1, hf2]

/-- Radial uniqueness for positive-degree forms (`\eqref{uid}`): on a star-convex open
neighborhood of `0`, a differentiable `(m + 1)`-form satisfies `L_{\mathfrak r} α = 0` iff
`α = 0`. -/
theorem eq_zero_of_lieDerivForm_id_eq_zero {m : ℕ} {U : Set E} (hs : StarConvex ℝ (0 : E) U)
    (hUo : IsOpen U) {α : E → E [⋀^Fin (m + 1)]→L[ℝ] F} (hα : DifferentiableOn ℝ α U)
    (hl : ∀ x ∈ U, lieDerivForm (id : E → E) α x = 0) {x : E} (hx : x ∈ U) :
    α x = 0 := by
  let g : ℝ → E [⋀^Fin (m + 1)]→L[ℝ] F := fun t ↦ t ^ (m + 1) • α (t • x)
  have hmaps : MapsTo (fun t : ℝ ↦ t • x) (Icc 0 1) U := fun t ht ↦ by
    simpa only [AffineMap.lineMap_apply_module', sub_zero, smul_zero, add_zero] using
      hs.segment_subset hx (lineMap_mem_segment ℝ (0 : E) x ht)
  have hg_cont : ContinuousOn g (Icc 0 1) :=
    (continuous_pow (m + 1)).continuousOn.smul
      (hα.continuousOn.comp (continuous_id.smul continuous_const).continuousOn hmaps)
  have hg_deriv : ∀ t ∈ Ico (0 : ℝ) 1, HasDerivWithinAt g 0 (Ici t) t := fun t ht ↦ by
    have hmem : t • x ∈ U := hmaps (Ico_subset_Icc_self ht)
    have hda : DifferentiableAt ℝ α (t • x) := hα.differentiableAt (hUo.mem_nhds hmem)
    simpa only [hl (t • x) hmem, smul_zero] using (hasDerivAt_pow_smul_ray hda).hasDerivWithinAt
  have hconst := constant_of_has_deriv_right_zero hg_cont hg_deriv 1 (by norm_num)
  simpa only [g, one_pow, one_smul, zero_pow (Nat.succ_ne_zero m), zero_smul] using hconst

/-- If-and-only-if radial uniqueness for positive-degree forms (`\eqref{uid}`). -/
theorem lieDerivForm_id_eq_zero_iff {m : ℕ} {U : Set E} (hs : StarConvex ℝ (0 : E) U)
    (hUo : IsOpen U) {α : E → E [⋀^Fin (m + 1)]→L[ℝ] F} (hα : DifferentiableOn ℝ α U) :
    (∀ x ∈ U, lieDerivForm (id : E → E) α x = 0) ↔ ∀ x ∈ U, α x = 0 := by
  refine ⟨fun hl _ hx ↦ eq_zero_of_lieDerivForm_id_eq_zero hs hUo hα hl hx, fun hz x hx ↦ ?_⟩
  have hev : α =ᶠ[𝓝 x] 0 := Filter.eventually_of_mem (hUo.mem_nhds hx) hz
  simp [lieDerivForm_id_eq, hev.fderiv_eq, hz x hx]

/-- Radial uniqueness for vector-valued functions vanishing at `0` (`\eqref{uid}`, degree `0`). -/
theorem eq_zero_of_fderiv_id_eq_zero {U : Set E} (hs : StarConvex ℝ (0 : E) U) (hUo : IsOpen U)
    {φ : E → F} (hφ : DifferentiableOn ℝ φ U) (hφ0 : φ 0 = 0)
    (hl : ∀ x ∈ U, fderiv ℝ φ x x = 0) {x : E} (hx : x ∈ U) :
    φ x = 0 := by
  let g : ℝ → F := fun t ↦ φ (t • x)
  have hmaps : MapsTo (fun t : ℝ ↦ t • x) (Icc 0 1) U := fun t ht ↦ by
    simpa only [AffineMap.lineMap_apply_module', sub_zero, smul_zero, add_zero] using
      hs.segment_subset hx (lineMap_mem_segment ℝ (0 : E) x ht)
  have hg_cont : ContinuousOn g (Icc 0 1) :=
    hφ.continuousOn.comp (continuous_id.smul continuous_const).continuousOn hmaps
  have hg_eq : ∀ ε ∈ Ioo (0 : ℝ) 1, g 1 = g ε := fun ε hε ↦ by
    have hg_c : ContinuousOn g (Icc ε 1) := hg_cont.mono (Icc_subset_Icc hε.1.le le_rfl)
    have hg_d : ∀ t ∈ Ico ε 1, HasDerivWithinAt g 0 (Ici t) t := fun t ht ↦ by
      have htpos : 0 < t := lt_of_lt_of_le hε.1 ht.1
      have hmem : t • x ∈ U := hmaps ⟨htpos.le, ht.2.le⟩
      have hda : DifferentiableAt ℝ φ (t • x) := hφ.differentiableAt (hUo.mem_nhds hmem)
      have hsmul : HasDerivAt (fun s : ℝ ↦ s • x) x t := by
        simpa only [id_eq, one_smul] using (hasDerivAt_id t).smul_const x
      have hder := hda.hasFDerivAt.comp_hasDerivAt t hsmul
      have hzero : fderiv ℝ φ (t • x) x = 0 := by
        have h1 : t • fderiv ℝ φ (t • x) x = fderiv ℝ φ (t • x) (t • x) := (map_smul _ t x).symm
        rw [hl (t • x) hmem, smul_eq_zero] at h1
        exact h1.resolve_left htpos.ne'
      have hder' : HasDerivAt g 0 t := by
        simpa only [g, Function.comp_def, hzero] using hder
      exact hder'.hasDerivWithinAt
    exact constant_of_has_deriv_right_zero hg_c hg_d 1 ⟨hε.2.le, le_rfl⟩
  have htend_const : Tendsto (fun _ : ℝ ↦ g 1) (𝓝[Ioo (0 : ℝ) 1] 0) (𝓝 (g 1)) :=
    tendsto_const_nhds
  have htend_g : Tendsto g (𝓝[Ioo (0 : ℝ) 1] 0) (𝓝 (g 0)) := by
    have hc : ContinuousWithinAt g (Icc 0 1) 0 := hg_cont 0 (by norm_num)
    exact hc.tendsto.mono_left (nhdsWithin_mono 0 Ioo_subset_Icc_self)
  have h1 : Tendsto (fun _ : ℝ ↦ g 1) (𝓝[Ioo (0 : ℝ) 1] 0) (𝓝 (g 0)) :=
    htend_g.congr' (eventually_nhdsWithin_of_forall fun ε hε ↦ (hg_eq ε hε).symm)
  have hne : NeBot (𝓝[Ioo (0 : ℝ) 1] (0 : ℝ)) := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo zero_ne_one]
    exact left_mem_Icc.mpr zero_le_one
  have heq : g 1 = g 0 := tendsto_nhds_unique htend_const h1
  simpa only [g, one_smul, zero_smul, hφ0] using heq

/-- Radial uniqueness for `0`-forms (`\eqref{uid}`, degree `0`). -/
theorem eq_zero_of_lieDerivForm_id_eq_zero_zero {U : Set E} (hs : StarConvex ℝ (0 : E) U)
    (hUo : IsOpen U) {α : E → E [⋀^Fin 0]→L[ℝ] F} (hα : DifferentiableOn ℝ α U)
    (hα0 : α 0 = 0) (hl : ∀ x ∈ U, lieDerivForm (id : E → E) α x = 0) {x : E} (hx : x ∈ U) :
    α x = 0 := by
  refine eq_zero_of_fderiv_id_eq_zero hs hUo hα hα0 (fun y hy ↦ ?_) hx
  simpa only [lieDerivForm_id_eq, zero_smul, add_zero] using hl y hy

end RadialVectorField

section HomotopyRecovery

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- The Poincaré homotopy centered at `0` satisfies the Fock–Schwinger radial gauge
condition `i_{\mathfrak r}(K₀ α) = 0` identically (`\eqref{gc}`, `\eqref{RS}`, `\eqref{rm}`). -/
theorem curryLeft_poincareHomotopy_zero {n : ℕ} (α : E → E [⋀^Fin (n + 2)]→L[ℝ] F) (x : E) :
    (poincareHomotopy (0 : E) α x).curryLeft x = 0 := by
  rw [poincareHomotopy_apply]
  let L := (curryLeftLI (𝕜 := ℝ) (E := E) (F := F) (n := n)).toContinuousLinearMap.flip x
  change L (∫ t in (0 : ℝ)..1,
      t ^ (n + 1) • (α (AffineMap.lineMap (0 : E) x t)).curryLeft (x - 0)) = 0
  by_cases hint : IntervalIntegrable (fun t : ℝ ↦
      t ^ (n + 1) • (α (AffineMap.lineMap (0 : E) x t)).curryLeft (x - 0)) volume 0 1
  · rw [← ContinuousLinearMap.intervalIntegral_comp_comm L hint]
    have h0 : ∀ t ∈ uIcc (0 : ℝ) 1,
        L (t ^ (n + 1) • (α (AffineMap.lineMap (0 : E) x t)).curryLeft (x - 0)) = 0 :=
      fun t _ ↦ by simp [L]
    rw [intervalIntegral.integral_congr h0, intervalIntegral.integral_zero]
  · rw [intervalIntegral.integral_undef hint, ContinuousLinearMap.map_zero]

/-- On an open star-convex neighborhood of `0`, the radial Lie derivative of the Poincaré
homotopy `K₀ α` equals `i_{\mathfrak r} α` (`\eqref{int}`). -/
theorem lieDerivForm_id_poincareHomotopy {n : ℕ} {U : Set E} (hs : StarConvex ℝ (0 : E) U)
    (hUo : IsOpen U) {α : E → E [⋀^Fin (n + 1)]→L[ℝ] F} (hα : ContDiffOn ℝ (1 : ℕ∞) α U)
    {x : E} (hx : x ∈ U) :
    lieDerivForm (id : E → E) (poincareHomotopy (0 : E) α) x = (α x).curryLeft x := by
  have hhom : extDeriv (poincareHomotopy (0 : E) α) x +
      poincareHomotopy (0 : E) (extDeriv α) x = α x :=
    hs.extDeriv_poincareHomotopy_add_poincareHomotopy_extDeriv hUo hα hx
  have hderiv_eq : (extDeriv (poincareHomotopy (0 : E) α) x).curryLeft x = (α x).curryLeft x := by
    have h1 := congrArg (fun β : E [⋀^Fin (n + 1)]→L[ℝ] F ↦ β.curryLeft x) hhom
    rw [curryLeft_add, _root_.add_apply, curryLeft_poincareHomotopy_zero, add_zero] at h1
    exact h1
  cases n with
  | zero =>
    rw [lieDerivForm_eq_curryLeft_extDeriv, id_eq, hderiv_eq]
  | succ m =>
    have hKdiff : DifferentiableAt ℝ (poincareHomotopy (0 : E) α) x :=
      ((hs.contDiffOn_poincareHomotopy hUo hα).differentiableOn one_ne_zero).differentiableAt
        (hUo.mem_nhds hx)
    have h0 : extDeriv (fun y ↦ (poincareHomotopy (0 : E) α y).curryLeft y) x = 0 := by
      have hfun : (fun y ↦ (poincareHomotopy (0 : E) α y).curryLeft y) = fun _ ↦ 0 := by
        ext y v
        exact congrArg (fun β ↦ β v) (curryLeft_poincareHomotopy_zero α y)
      rw [hfun, extDeriv_const, Pi.zero_apply]
    rw [lieDerivForm_eq_curryLeft_extDeriv_add hKdiff differentiableAt_id]
    simp only [id_eq, hderiv_eq, h0, add_zero]

/-- A `C²` positive-degree form on an open star-convex neighborhood of `0` in Fock–Schwinger
radial gauge is recovered by `K₀ (dα)` (`\eqref{RS}`, `\eqref{rm}`). -/
theorem poincareHomotopy_extDeriv_eq_self {m : ℕ} {U : Set E} (hs : StarConvex ℝ (0 : E) U)
    (hUo : IsOpen U) {α : E → E [⋀^Fin (m + 1)]→L[ℝ] F} (hα : ContDiffOn ℝ 2 α U)
    (hfs : ∀ y ∈ U, (α y).curryLeft y = 0) {x : E} (hx : x ∈ U) :
    poincareHomotopy (0 : E) (extDeriv α) x = α x := by
  have hdα : ContDiffOn ℝ (1 : ℕ∞) (extDeriv α) U :=
    contDiffOn_extDeriv_of_succ hUo
      (by simpa only [show ((1 : ℕ∞) : WithTop ℕ∞) + 1 = 2 from by norm_cast] using hα)
  have hK : ContDiffOn ℝ (1 : ℕ∞) (poincareHomotopy (0 : E) (extDeriv α)) U :=
    hs.contDiffOn_poincareHomotopy hUo hdα
  have hdiff : DifferentiableOn ℝ (poincareHomotopy (0 : E) (extDeriv α) - α) U :=
    (hK.differentiableOn one_ne_zero).sub (hα.differentiableOn (by norm_num))
  have hl : ∀ y ∈ U,
      lieDerivForm (id : E → E) (poincareHomotopy (0 : E) (extDeriv α) - α) y = 0 := by
    intro y hy
    have hKda : DifferentiableAt ℝ (poincareHomotopy (0 : E) (extDeriv α)) y :=
      (hK.differentiableOn one_ne_zero).differentiableAt (hUo.mem_nhds hy)
    have hαda : DifferentiableAt ℝ α y :=
      (hα.differentiableOn (by norm_num)).differentiableAt (hUo.mem_nhds hy)
    have hsub : poincareHomotopy (0 : E) (extDeriv α) - α =
        poincareHomotopy (0 : E) (extDeriv α) + (-1 : ℝ) • α := by
      ext z v
      simp [sub_eq_add_neg]
    rw [hsub, lieDerivForm_add hKda (hαda.const_smul _), lieDerivForm_smul]
    rw [lieDerivForm_id_poincareHomotopy hs hUo hdα hy]
    have hcur0 : extDeriv (fun z ↦ (α z).curryLeft z) y = 0 := by
      have hev : (fun z ↦ (α z).curryLeft z) =ᶠ[𝓝 y] fun _ ↦ 0 :=
        Filter.eventually_of_mem (hUo.mem_nhds hy) hfs
      rw [hev.extDeriv_eq, extDeriv_const, Pi.zero_apply]
    simp only [Pi.smul_apply, lieDerivForm_eq_curryLeft_extDeriv_add hαda differentiableAt_id,
      id_eq, hcur0, add_zero]
    simp
  have hz := eq_zero_of_lieDerivForm_id_eq_zero hs hUo hdiff hl hx
  exact sub_eq_zero.mp hz

/-- Double radial integral identity (`\eqref{lrm}`): for `f` continuous on `[0, 1]`,
`∫ t in 0..1, t • ∫ s in 0..1, (s * t) • f (s * t) = ∫ u in 0..1, (u * (1 - u)) • f u`. -/
theorem radialDoubleIntegral_eq {f : ℝ → F} (hf : ContinuousOn f (Icc 0 1)) :
    ∫ t in (0 : ℝ)..1, t • ∫ s in (0 : ℝ)..1, (s * t) • f (s * t) =
      ∫ u in (0 : ℝ)..1, (u * (1 - u)) • f u := by
  let g : ℝ → F := fun u ↦ u • f u
  have hg : ContinuousOn g (Icc 0 1) := continuousOn_id.smul hf
  let I₁ : ℝ → F := fun T ↦ ∫ t in (0 : ℝ)..T, ∫ u in (0 : ℝ)..t, g u
  let I₂ : ℝ → F := fun T ↦ T • (∫ u in (0 : ℝ)..T, g u) - ∫ u in (0 : ℝ)..T, u • g u
  have hI₁_eq : ∫ t in (0 : ℝ)..1, t • ∫ s in (0 : ℝ)..1, (s * t) • f (s * t) = I₁ 1 := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le zero_le_one] at ht
    rcases eq_or_lt_of_le ht.1 with rfl | htpos
    · simp
    · have hcomm : t • ∫ s in (0 : ℝ)..1, (s * t) • f (s * t) =
          ∫ s in (0 : ℝ)..1, (t * (s * t)) • f (s * t) := by
        rw [← intervalIntegral.integral_smul]
        refine intervalIntegral.integral_congr fun s _ ↦ ?_
        rw [smul_smul]
      rw [hcomm]
      have hsub := intervalIntegral.smul_integral_comp_mul_right (f := g) (a := (0 : ℝ)) (b := 1) t
      simp only [zero_mul, one_mul, g] at hsub
      rw [← hsub, ← intervalIntegral.integral_smul]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      rw [smul_smul]
  have hint_g : ∀ T ∈ Icc (0 : ℝ) 1, IntervalIntegrable g volume 0 T := fun T hT ↦
    (hg.mono (Icc_subset_Icc le_rfl hT.2)).intervalIntegrable_of_Icc hT.1
  have hG_cont : ContinuousOn (fun t : ℝ ↦ ∫ u in (0 : ℝ)..t, g u) (Icc 0 1) := by
    have hint1 : IntegrableOn g (uIcc (0 : ℝ) 1) volume := by
      rw [uIcc_of_le zero_le_one]
      exact hg.integrableOn_Icc
    exact (intervalIntegral.continuousOn_primitive_interval hint1).mono
      (by rw [uIcc_of_le zero_le_one])
  have hug : ContinuousOn (fun u : ℝ ↦ u • g u) (Icc 0 1) := continuousOn_id.smul hg
  have hint_ug : ∀ T ∈ Icc (0 : ℝ) 1, IntervalIntegrable (fun u : ℝ ↦ u • g u) volume 0 T :=
    fun T hT ↦ (hug.mono (Icc_subset_Icc le_rfl hT.2)).intervalIntegrable_of_Icc hT.1
  have hI_cont : ContinuousOn (fun T ↦ I₁ T - I₂ T) (Icc 0 1) := by
    have hI₁_c : ContinuousOn I₁ (Icc 0 1) := by
      have hint1 : IntegrableOn (fun t : ℝ ↦ ∫ u in (0 : ℝ)..t, g u) (uIcc (0 : ℝ) 1) volume := by
        rw [uIcc_of_le zero_le_one]
        exact hG_cont.integrableOn_Icc
      exact (intervalIntegral.continuousOn_primitive_interval hint1).mono
        (by rw [uIcc_of_le zero_le_one])
    have hI₂_c : ContinuousOn I₂ (Icc 0 1) := by
      have hint_u1 : IntegrableOn (fun u : ℝ ↦ u • g u) (uIcc (0 : ℝ) 1) volume := by
        rw [uIcc_of_le zero_le_one]
        exact hug.integrableOn_Icc
      have h_ug_c := (intervalIntegral.continuousOn_primitive_interval hint_u1).mono
        (by rw [uIcc_of_le zero_le_one])
      exact (continuousOn_id.smul hG_cont).sub h_ug_c
    exact hI₁_c.sub hI₂_c
  have hI_deriv : ∀ T ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun T ↦ I₁ T - I₂ T) 0 T := fun T hT ↦ by
    have hTm : T ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hT
    have hG_at : ContinuousAt (fun t : ℝ ↦ ∫ u in (0 : ℝ)..t, g u) T :=
      hG_cont.continuousAt (Icc_mem_nhds hT.1 hT.2)
    have hG_sm : StronglyMeasurableAtFilter (fun t : ℝ ↦ ∫ u in (0 : ℝ)..t, g u) (𝓝 T) volume :=
      AEStronglyMeasurable.stronglyMeasurableAtFilter_of_mem
        ((hG_cont.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo)
        (isOpen_Ioo.mem_nhds hT)
    have h1 : HasDerivAt I₁ (∫ u in (0 : ℝ)..T, g u) T :=
      intervalIntegral.integral_hasDerivAt_right
        (hG_cont.mono (Icc_subset_Icc le_rfl hT.2.le) |>.intervalIntegrable_of_Icc hT.1.le)
        hG_sm hG_at
    have hg_at : ContinuousAt g T := hg.continuousAt (Icc_mem_nhds hT.1 hT.2)
    have hg_sm : StronglyMeasurableAtFilter g (𝓝 T) volume :=
      AEStronglyMeasurable.stronglyMeasurableAtFilter_of_mem
        ((hg.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo)
        (isOpen_Ioo.mem_nhds hT)
    have hG_d : HasDerivAt (fun t : ℝ ↦ ∫ u in (0 : ℝ)..t, g u) (g T) T :=
      intervalIntegral.integral_hasDerivAt_right (hint_g T hTm) hg_sm hg_at
    have hug_at : ContinuousAt (fun u : ℝ ↦ u • g u) T := hug.continuousAt (Icc_mem_nhds hT.1 hT.2)
    have hug_sm : StronglyMeasurableAtFilter (fun u : ℝ ↦ u • g u) (𝓝 T) volume :=
      AEStronglyMeasurable.stronglyMeasurableAtFilter_of_mem
        ((hug.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo)
        (isOpen_Ioo.mem_nhds hT)
    have hU_d : HasDerivAt (fun t : ℝ ↦ ∫ u in (0 : ℝ)..t, u • g u) (T • g T) T :=
      intervalIntegral.integral_hasDerivAt_right (hint_ug T hTm) hug_sm hug_at
    have h2 : HasDerivAt I₂ ((T • g T + (1 : ℝ) • ∫ u in (0 : ℝ)..T, g u) - T • g T) T :=
      ((hasDerivAt_id T).smul hG_d).sub hU_d
    refine (h1.sub h2).congr_deriv ?_
    rw [one_smul, add_sub_cancel_left, sub_self]
  have hconst : I₁ 1 - I₂ 1 = I₁ 0 - I₂ 0 := by
    have h_eq : ∀ ε ∈ Ioo (0 : ℝ) 1, I₁ 1 - I₂ 1 = I₁ ε - I₂ ε := fun ε hε ↦ by
      exact constant_of_has_deriv_right_zero
        (hI_cont.mono (Icc_subset_Icc hε.1.le le_rfl))
        (fun T hT ↦ (hI_deriv T ⟨lt_of_lt_of_le hε.1 hT.1, hT.2⟩).hasDerivWithinAt)
        1 ⟨hε.2.le, le_rfl⟩
    have hne : NeBot (𝓝[Ioo (0 : ℝ) 1] (0 : ℝ)) := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo zero_ne_one]
      exact left_mem_Icc.mpr zero_le_one
    have ht1 : Tendsto (fun _ : ℝ ↦ I₁ 1 - I₂ 1) (𝓝[Ioo (0 : ℝ) 1] 0) (𝓝 (I₁ 1 - I₂ 1)) :=
      tendsto_const_nhds
    have ht0 : Tendsto (fun T ↦ I₁ T - I₂ T) (𝓝[Ioo (0 : ℝ) 1] 0) (𝓝 (I₁ 0 - I₂ 0)) :=
      (hI_cont 0 (by norm_num)).tendsto.mono_left (nhdsWithin_mono 0 Ioo_subset_Icc_self)
    exact tendsto_nhds_unique ht1
      (ht0.congr' (eventually_nhdsWithin_of_forall fun ε hε ↦ (h_eq ε hε).symm))
  have h0 : I₁ 0 - I₂ 0 = 0 := by simp [I₁, I₂]
  have h12 : I₁ 1 = I₂ 1 := sub_eq_zero.mp (hconst.trans h0)
  rw [hI₁_eq, h12]
  simp only [I₂, one_smul]
  rw [← intervalIntegral.integral_sub (hint_g 1 (by norm_num)) (hint_ug 1 (by norm_num))]
  refine intervalIntegral.integral_congr fun u _ ↦ ?_
  simp only [g]
  rw [smul_smul, ← sub_smul]
  congr 1
  ring

end HomotopyRecovery

end Papers.arxiv_2309_09391
