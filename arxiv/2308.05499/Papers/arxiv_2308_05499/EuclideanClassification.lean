module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhittin Evren Aydin, Ayla Erdur Kara,
   "Singular Minimal Ruled Surfaces", arXiv:2308.05499 (v1), https://arxiv.org/abs/2308.05499.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_05499.EuclideanRuled
public import PaperLib.Geometry.Euclidean.RuledSurface.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Euclidean Singular Minimal Ruled Surfaces: Classification & Counterexamples

Completes Section 3 of Muhittin Evren Aydin and Ayla Erdur Kara,
*"Singular Minimal Ruled Surfaces"* (`arXiv:2308.05499v1`), proved with standard Lean axioms:

1. **Ruled-surface bridge (`ruledSurface_eq_paperLib`)**: identifies `ruledSurface γ w` with
   `ParametricSurface.ruledSurface γ (fun s ↦ γ s + w s)` from
   `PaperLib.Geometry.RuledSurface.Basic`.
2. **Reparametrization & striction-shift invariance (`isSingularMinimalOn_ruled_reparam_shift`)**:
   invariance of `IsSingularMinimalOn` under regular $C^2$ parameter changes $s = \varphi(u)$ and
   striction shifts $\tilde{\gamma}(u) = \gamma(\varphi(u)) + \lambda(u) w(\varphi(u))$.
3. **Section 3 classification (`theorem_E`, `theorem_E_repaired`)**: for $\alpha \neq 0$, any
   regular $C^3$ singular minimal ruled surface on a connected open product $I \times J$ is an
   $\alpha$-catenary cylinder, a plane parallel to $\vec{v}$, or non-cylindrical with
   $P(s) = (w, w', \gamma') \equiv 0$; adding $P \not\equiv 0$ in the non-cylindrical case yields
   the sharp dichotomy.
4. **Sharpness counterexamples (`helicoid_singularMinimal_zero`,
   `circularCone_singularMinimal_pos`)**: explicit non-cylindrical, non-planar singular minimal
   ruled surfaces for $\alpha = 0$ (right helicoid) and every $\alpha > 0$ (circular cone,
   $P \equiv 0$).

## Source correspondence

- `main.tex` (Section 3, lines 218–280):
  `\label{theorem-E}` (`theorem_E`, `theorem_E_repaired`).

## Formalization Notes

See `README.md#formalization-notes`: `\label{theorem-E}` omits both $\alpha \neq 0$
(`helicoid_singularMinimal_zero`) and the non-conical hypothesis $P \neq 0$
(`circularCone_singularMinimal_pos`).
-/

public section

open Filter Function Matrix MeasureTheory PaperLib Set WithLp
open scoped ContDiff Matrix RealInnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_2308_05499

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### 1. PaperLib Bridge and Local Congruence Helpers -/

section Helpers

/-- Bridge between `ruledSurface γ w` and `ParametricSurface.ruledSurface` from
`PaperLib.Geometry.RuledSurface.Basic`. -/
theorem ruledSurface_eq_paperLib (γ w : ℝ → ℝ³) :
    ruledSurface γ w = ParametricSurface.ruledSurface γ (fun s ↦ γ s + w s) := by
  funext p
  rw [ruledSurface_def, ParametricSurface.ruledSurface_def]
  simp only [smul_add, sub_smul, one_smul]
  abel

private lemma contDiffAt_ruledSurface_local {γ w : ℝ → ℝ³} {p : ℝ²}
    (hγ : ContDiffAt ℝ 2 γ (p 0)) (hw : ContDiffAt ℝ 2 w (p 0)) :
    ContDiffAt ℝ 2 (ruledSurface γ w) p := by
  have h0 : ContDiffAt ℝ 2 (fun q : ℝ² ↦ q 0) p :=
    (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0).contDiff.contDiffAt
  have h1 : ContDiffAt ℝ 2 (fun q : ℝ² ↦ q 1) p :=
    (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1).contDiff.contDiffAt
  exact (hγ.comp p h0).add (h1.smul (hw.comp p h0))

private lemma differentiableAt_deriv_of_contDiffOn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} {I : Set ℝ} (hI : IsOpen I)
    (hf : ContDiffOn ℝ 2 f I) {s : ℝ} (hs : s ∈ I) :
    DifferentiableAt ℝ (deriv f) s :=
  ((hf.deriv_of_isOpen hI (m := 1) (by norm_num)).contDiffAt
    (hI.mem_nhds hs)).differentiableAt one_ne_zero

private lemma paramSurface_congr_of_eventuallyEq {X Y : ℝ² → ℝ³} {p : ℝ²}
    (h : X =ᶠ[nhds p] Y) :
    X p = Y p ∧
      ParametricSurface.normalCross X p = ParametricSurface.normalCross Y p ∧
      ParametricSurface.unitNormal X p = ParametricSurface.unitNormal Y p ∧
      ParametricSurface.meanCurvature X p = ParametricSurface.meanCurvature Y p := by
  have hXY : X p = Y p := h.eq_of_nhds
  have htan : ∀ i : Fin 2,
      ParametricSurface.paramTangent X p i = ParametricSurface.paramTangent Y p i := fun i ↦ by
    rw [ParametricSurface.paramTangent_def, ParametricSurface.paramTangent_def, h.fderiv_eq]
  have hsec : ∀ i j : Fin 2,
      ParametricSurface.paramSecondDeriv X p i j =
        ParametricSurface.paramSecondDeriv Y p i j := fun i j ↦ by
    have hev : (fun q ↦ ParametricSurface.paramTangent X q j) =ᶠ[nhds p]
        fun q ↦ ParametricSurface.paramTangent Y q j := by
      filter_upwards [eventually_eventually_nhds.mpr h] with q hq
      rw [ParametricSurface.paramTangent_def, ParametricSurface.paramTangent_def,
        Filter.EventuallyEq.fderiv_eq hq]
    rw [ParametricSurface.paramSecondDeriv_def, ParametricSurface.paramSecondDeriv_def,
      hev.fderiv_eq]
  have hnc : ParametricSurface.normalCross X p = ParametricSurface.normalCross Y p := by
    rw [ParametricSurface.normalCross_def, ParametricSurface.normalCross_def, htan 0, htan 1]
  have hun : ParametricSurface.unitNormal X p = ParametricSurface.unitNormal Y p := by
    rw [ParametricSurface.unitNormal_def, ParametricSurface.unitNormal_def, hnc]
  have hI : ParametricSurface.firstFundForm X p = ParametricSurface.firstFundForm Y p := by
    ext i j
    rw [ParametricSurface.firstFundForm_apply, ParametricSurface.firstFundForm_apply,
      htan i, htan j]
  have hII : ParametricSurface.secondFundFormMat X p = ParametricSurface.secondFundFormMat Y p := by
    ext i j
    rw [ParametricSurface.secondFundFormMat_apply, ParametricSurface.secondFundFormMat_apply,
      hsec i j, hun]
  have hH : ParametricSurface.meanCurvature X p = ParametricSurface.meanCurvature Y p := by
    rw [ParametricSurface.meanCurvature_def, ParametricSurface.meanCurvature_def,
      ParametricSurface.weingartenMatrix_def, ParametricSurface.weingartenMatrix_def, hI, hII]
  exact ⟨hXY, hnc, hun, hH⟩

private lemma isSingularMinimalOn_congr {α : ℝ} {v : ℝ³} {X Y : ℝ² → ℝ³} {U : Set ℝ²}
    (h : ∀ p ∈ U, X =ᶠ[nhds p] Y) :
    IsSingularMinimalOn α v X U ↔ IsSingularMinimalOn α v Y U := by
  refine forall₂_congr fun p hp ↦ ?_
  obtain ⟨hXY, hnc, hun, hH⟩ := paramSurface_congr_of_eventuallyEq (h p hp)
  rw [hXY, hnc, hun, hH]

private lemma det3_ofLp_eq_tripleProduct3_local (u v w : ℝ³) :
    det3 u.ofLp v.ofLp w.ofLp = InnerProductGeometry.tripleProduct3 u v w := by
  rw [InnerProductGeometry.tripleProduct3_eq_inner_cross3_left,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm,
    InnerProductGeometry.ofLp_cross3, det3_apply]
  simp only [cross_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, dotProduct, Fin.sum_univ_three]
  ring

end Helpers

/-! ### 2. Reparametrization and Striction-Shift Invariance -/

section ReparamShift

/-- **Reparametrization and striction-shift invariance of `IsSingularMinimalOn`**:
if $X(s, t) = \gamma(s) + t w(s)$ is $\alpha$-singular minimal on $I \times J$, then for any $C^2$
regular parameter change $s = \varphi(u)$ into $I$ and $C^2$ shift $\lambda(u)$, the reparametrized
shifted surface
$\tilde{X}(u, t') = \gamma(\varphi(u)) + \lambda(u) w(\varphi(u)) + t' w(\varphi(u))$
is $\alpha$-singular minimal on $V'$ whenever $(u, t') \in V' \implies u \in U' \land
t' + \lambda(u) \in J$. -/
theorem isSingularMinimalOn_ruled_reparam_shift {α : ℝ} {v : ℝ³} {γ w : ℝ → ℝ³}
    {φ lam : ℝ → ℝ} {I J U' : Set ℝ} {V' : Set ℝ²}
    (hI : IsOpen I) (hU' : IsOpen U')
    (hφ_maps : ∀ u ∈ U', φ u ∈ I) (hφ_cd : ContDiffOn ℝ 2 φ U')
    (hφ' : ∀ u ∈ U', deriv φ u ≠ 0) (hlam_cd : ContDiffOn ℝ 2 lam U')
    (hγ_cd : ContDiffOn ℝ 2 γ I) (hw_cd : ContDiffOn ℝ 2 w I)
    (hV' : ∀ p ∈ V', p 0 ∈ U' ∧ p 1 + lam (p 0) ∈ J)
    (hsm : IsSingularMinimalOn α v (ruledSurface γ w) {p : ℝ² | p 0 ∈ I ∧ p 1 ∈ J}) :
    IsSingularMinimalOn α v
      (ruledSurface (fun u ↦ γ (φ u) + lam u • w (φ u)) (w ∘ φ)) V' := by
  let γt : ℝ → ℝ³ := fun u ↦ γ (φ u) + lam u • w (φ u)
  let wt : ℝ → ℝ³ := w ∘ φ
  let X := ruledSurface γ w
  let Xt := ruledSurface γt wt
  have hX_cd : ∀ p ∈ {p : ℝ² | p 0 ∈ I ∧ p 1 ∈ J}, ContDiffAt ℝ 2 X p := fun p hp ↦
    contDiffAt_ruledSurface_local (hγ_cd.contDiffAt (hI.mem_nhds hp.1))
      (hw_cd.contDiffAt (hI.mem_nhds hp.1))
  have hXt_cd : ∀ p ∈ V', ContDiffAt ℝ 2 Xt p := fun p hp ↦ by
    have hu : p 0 ∈ U' := (hV' p hp).1
    have hs : φ (p 0) ∈ I := hφ_maps (p 0) hu
    have hφ_at := hφ_cd.contDiffAt (hU'.mem_nhds hu)
    have hlam_at := hlam_cd.contDiffAt (hU'.mem_nhds hu)
    have hγ_at := hγ_cd.contDiffAt (hI.mem_nhds hs)
    have hw_at := hw_cd.contDiffAt (hI.mem_nhds hs)
    exact contDiffAt_ruledSurface_local
      ((hγ_at.comp (p 0) hφ_at).add (hlam_at.smul (hw_at.comp (p 0) hφ_at)))
      (hw_at.comp (p 0) hφ_at)
  have haux := (isSingularMinimalOn_iff_euclideanAuxEqOn hX_cd).mp hsm
  refine (isSingularMinimalOn_iff_euclideanAuxEqOn hXt_cd).mpr fun p hp ↦ ?_
  have hu : p 0 ∈ U' := (hV' p hp).1
  have ht : p 1 + lam (p 0) ∈ J := (hV' p hp).2
  have hs : φ (p 0) ∈ I := hφ_maps (p 0) hu
  let u := p 0
  let t' := p 1
  let s := φ u
  let t := t' + lam u
  let q : ℝ² := toLp 2 ![s, t]
  have hq : q ∈ {p : ℝ² | p 0 ∈ I ∧ p 1 ∈ J} := ⟨hs, ht⟩
  have hφ_at : ContDiffAt ℝ 2 φ u := hφ_cd.contDiffAt (hU'.mem_nhds hu)
  have hlam_at : ContDiffAt ℝ 2 lam u := hlam_cd.contDiffAt (hU'.mem_nhds hu)
  have hγ_at : ContDiffAt ℝ 2 γ s := hγ_cd.contDiffAt (hI.mem_nhds hs)
  have hw_at : ContDiffAt ℝ 2 w s := hw_cd.contDiffAt (hI.mem_nhds hs)
  have hwt_at : ContDiffAt ℝ 2 wt u := hw_at.comp u hφ_at
  have hγt_at : ContDiffAt ℝ 2 γt u := (hγ_at.comp u hφ_at).add (hlam_at.smul hwt_at)
  have hφ_d := hφ_at.differentiableAt (by norm_num)
  have hlam_d := hlam_at.differentiableAt (by norm_num)
  have hγ_d := hγ_at.differentiableAt (by norm_num)
  have hw_d := hw_at.differentiableAt (by norm_num)
  have hwt_d := hwt_at.differentiableAt (by norm_num)
  have hγt_d := hγt_at.differentiableAt (by norm_num)
  have hdφ_d := differentiableAt_deriv_of_contDiffOn hU' hφ_cd hu
  have hdlam_d := differentiableAt_deriv_of_contDiffOn hU' hlam_cd hu
  have hdγ_d := differentiableAt_deriv_of_contDiffOn hI hγ_cd hs
  have hdw_d := differentiableAt_deriv_of_contDiffOn hI hw_cd hs
  have hdwt_d : DifferentiableAt ℝ (deriv wt) u :=
    ((hwt_at.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero)
  let c := deriv φ u
  let c' := deriv (deriv φ) u
  let μ := deriv lam u
  let μ' := deriv (deriv lam) u
  have hc : c ≠ 0 := hφ' u hu
  have hdwt : deriv wt u = c • deriv w s := deriv.scomp u hw_d hφ_d
  have hddwt : deriv (deriv wt) u = c ^ 2 • deriv (deriv w) s + c' • deriv w s := by
    have hev : deriv wt =ᶠ[nhds u] fun r ↦ deriv φ r • deriv w (φ r) := by
      filter_upwards [hU'.mem_nhds hu, hφ_at.continuousAt.preimage_mem_nhds (hI.mem_nhds hs)]
        with r hr1 hr2
      exact deriv.scomp r ((hw_cd.contDiffAt (hI.mem_nhds hr2)).differentiableAt (by norm_num))
        ((hφ_cd.contDiffAt (hU'.mem_nhds hr1)).differentiableAt (by norm_num))
    have hprod :=
      (hdφ_d.hasDerivAt.smul (hdw_d.hasDerivAt.scomp u hφ_d.hasDerivAt)).congr_of_eventuallyEq hev
    refine hprod.deriv.trans ?_
    ext k
    simp [u, s, c, c', PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have hdγt : deriv γt u = c • deriv γ s + (lam u * c) • deriv w s + μ • w s := by
    have h1 := (hγ_d.hasDerivAt.scomp u hφ_d.hasDerivAt).add
      (hlam_d.hasDerivAt.smul hwt_d.hasDerivAt)
    change deriv ((γ ∘ φ) + lam • wt) u = _
    rw [h1.deriv, hdwt]
    change c • deriv γ s + (lam u • (c • deriv w s) + μ • w s) = _
    module
  have hddγt : deriv (deriv γt) u =
      c ^ 2 • deriv (deriv γ) s + (lam u * c ^ 2) • deriv (deriv w) s +
        c' • deriv γ s + (2 * c * μ + lam u * c') • deriv w s + μ' • w s := by
    have hev : deriv γt =ᶠ[nhds u]
        fun r ↦ deriv φ r • deriv γ (φ r) + lam r • deriv wt r + deriv lam r • wt r := by
      filter_upwards [hU'.mem_nhds hu, hφ_at.continuousAt.preimage_mem_nhds (hI.mem_nhds hs),
        hwt_at.eventually (by norm_num), hlam_at.eventually (by norm_num)]
        with r hr1 hr2 hr_wt hr_lam
      have hφr := (hφ_cd.contDiffAt (hU'.mem_nhds hr1)).differentiableAt (by norm_num)
      have hγr := (hγ_cd.contDiffAt (hI.mem_nhds hr2)).differentiableAt (by norm_num)
      have hlamr := hr_lam.differentiableAt (by norm_num)
      have hwtr := hr_wt.differentiableAt (by norm_num)
      have hsum :=
        (hγr.hasDerivAt.scomp r hφr.hasDerivAt).add (hlamr.hasDerivAt.smul hwtr.hasDerivAt)
      change deriv ((γ ∘ φ) + lam • wt) r = _
      rw [hsum.deriv]
      module
    have h1 := hdφ_d.hasDerivAt.smul (hdγ_d.hasDerivAt.scomp u hφ_d.hasDerivAt)
    have h2 := hlam_d.hasDerivAt.smul hdwt_d.hasDerivAt
    have h3 := hdlam_d.hasDerivAt.smul hwt_d.hasDerivAt
    have hsum := ((h1.add h2).add h3).congr_of_eventuallyEq hev
    refine hsum.deriv.trans ?_
    rw [hdwt, hddwt]
    ext k
    simp [u, s, c, c', μ, μ', wt, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have hXtp : Xt p = X q := by
    change γ (φ u) + lam u • w (φ u) + t' • w (φ u) = γ s + (t' + lam u) • w s
    module
  let Xs := ParametricSurface.paramTangent X q 0
  let X_t := ParametricSurface.paramTangent X q 1
  let Xss := ParametricSurface.paramSecondDeriv X q 0 0
  let Xst := ParametricSurface.paramSecondDeriv X q 0 1
  have hXs_eq : Xs = deriv γ s + t • deriv w s := by
    rw [show Xs = ParametricSurface.paramTangent X q 0 from rfl,
      paramTangent_ruledSurface hγ_d hw_d 0]; rfl
  have hX_t_eq : X_t = w s := by
    rw [show X_t = ParametricSurface.paramTangent X q 1 from rfl,
      paramTangent_ruledSurface hγ_d hw_d 1]; rfl
  have hXss_eq : Xss = deriv (deriv γ) s + t • deriv (deriv w) s := by
    rw [show Xss = ParametricSurface.paramSecondDeriv X q 0 0 from rfl,
      paramSecondDeriv_ruledSurface hγ_at hw_at 0 0]; rfl
  have hXst_eq : Xst = deriv w s := by
    rw [show Xst = ParametricSurface.paramSecondDeriv X q 0 1 from rfl,
      paramSecondDeriv_ruledSurface hγ_at hw_at 0 1]; rfl
  have hXtt_eq : ParametricSurface.paramSecondDeriv X q 1 1 = 0 :=
    paramSecondDeriv_ruledSurface hγ_at hw_at 1 1
  have hXtu : ParametricSurface.paramTangent Xt p 0 = c • Xs + μ • X_t := by
    rw [paramTangent_ruledSurface hγt_d hwt_d 0]; simp only [↓reduceIte]
    change deriv γt u + t' • deriv wt u = _
    rw [hdγt, hdwt, hXs_eq, hX_t_eq, show t = t' + lam u from rfl]
    module
  have hXtt' : ParametricSurface.paramTangent Xt p 1 = X_t := by
    rw [paramTangent_ruledSurface hγt_d hwt_d 1]; simp only [one_ne_zero, ↓reduceIte]
    exact hX_t_eq.symm
  have hXtuu : ParametricSurface.paramSecondDeriv Xt p 0 0 =
      c ^ 2 • Xss + (2 * c * μ) • Xst + c' • Xs + μ' • X_t := by
    rw [paramSecondDeriv_ruledSurface hγt_at hwt_at 0 0]
    change deriv (deriv γt) u + t' • deriv (deriv wt) u = _
    rw [hddγt, hddwt, hXss_eq, hXst_eq, hXs_eq, hX_t_eq, show t = t' + lam u from rfl]
    module
  have hXtut' : ParametricSurface.paramSecondDeriv Xt p 0 1 = c • Xst := by
    rw [paramSecondDeriv_ruledSurface hγt_at hwt_at 0 1]
    exact hdwt.trans (congrArg (c • ·) hXst_eq.symm)
  have hXtt't' : ParametricSurface.paramSecondDeriv Xt p 1 1 = 0 :=
    paramSecondDeriv_ruledSurface hγt_at hwt_at 1 1
  let E := ParametricSurface.firstFundForm X q 0 0
  let F := ParametricSurface.firstFundForm X q 0 1
  let G := ParametricSurface.firstFundForm X q 1 1
  have hEt : ParametricSurface.firstFundForm Xt p 0 0 =
      c ^ 2 * E + 2 * c * μ * F + μ ^ 2 * G := by
    rw [ParametricSurface.firstFundForm_apply, hXtu]
    simp only [E, F, G, ParametricSurface.firstFundForm_apply, inner_add_left, inner_add_right,
      real_inner_smul_left, real_inner_smul_right]
    dsimp only [Xs, X_t]
    rw [real_inner_comm (ParametricSurface.paramTangent X q 1)
      (ParametricSurface.paramTangent X q 0)]
    ring
  have hFt : ParametricSurface.firstFundForm Xt p 0 1 = c * F + μ * G := by
    rw [ParametricSurface.firstFundForm_apply, hXtu, hXtt']
    simp only [F, G, ParametricSurface.firstFundForm_apply, inner_add_left, real_inner_smul_left]
    rfl
  have hGt : ParametricSurface.firstFundForm Xt p 1 1 = G := by
    rw [ParametricSurface.firstFundForm_apply, hXtt']; rfl
  have hdisct : ParametricSurface.firstFundForm Xt p 0 0 *
        ParametricSurface.firstFundForm Xt p 1 1 -
        ParametricSurface.firstFundForm Xt p 0 1 ^ 2 = c ^ 2 * (E * G - F ^ 2) := by
    rw [hEt, hFt, hGt]; ring
  obtain ⟨hnc_q, hhalf_q, hpde_q⟩ := haux q hq
  have hnc_p : ParametricSurface.normalCross Xt p ≠ 0 := by
    intro h0
    have hnorm0 : ‖ParametricSurface.normalCross Xt p‖ ^ 2 = 0 := by
      rw [h0, norm_zero, zero_pow two_ne_zero]
    rw [← ParametricSurface.firstFundForm_det_eq_norm_sq_normalCross, Matrix.det_fin_two,
      ((ParametricSurface.firstFundForm_isSymm Xt p).apply 1 0).symm, ← sq, hdisct] at hnorm0
    have hq_det : E * G - F ^ 2 = ‖ParametricSurface.normalCross X q‖ ^ 2 := by
      rw [← ParametricSurface.firstFundForm_det_eq_norm_sq_normalCross, Matrix.det_fin_two,
        ((ParametricSurface.firstFundForm_isSymm X q).apply 1 0).symm]; ring
    rw [hq_det] at hnorm0
    rcases mul_eq_zero.mp hnorm0 with hc0 | hnc0
    · exact hc (sq_eq_zero_iff.mp hc0)
    · exact hnc_q (norm_eq_zero.mp (sq_eq_zero_iff.mp hnc0))
  refine ⟨hnc_p, hXtp ▸ hhalf_q, ?_⟩
  have hdet_base : ∀ z : ℝ³,
      det3 (ParametricSurface.paramTangent Xt p 0).ofLp
        (ParametricSurface.paramTangent Xt p 1).ofLp z.ofLp =
        c * det3 Xs.ofLp X_t.ofLp z.ofLp := fun z ↦ by
    rw [hXtu, hXtt', ofLp_add, ofLp_smul, ofLp_smul, det3_add_left, det3_smul_left,
      det3_smul_left, det3_self_left, mul_zero, add_zero]
  have hdet_uu :
      det3 (ParametricSurface.paramTangent Xt p 0).ofLp
        (ParametricSurface.paramTangent Xt p 1).ofLp
        (ParametricSurface.paramSecondDeriv Xt p 0 0).ofLp =
        c ^ 3 * det3 Xs.ofLp X_t.ofLp Xss.ofLp +
          2 * c ^ 2 * μ * det3 Xs.ofLp X_t.ofLp Xst.ofLp := by
    rw [hdet_base, hXtuu]
    simp only [ofLp_add, ofLp_smul, det3_add_right, det3_smul_right, det3_self_outer,
      det3_self_right, mul_zero, add_zero]
    ring
  have hdet_ut' :
      det3 (ParametricSurface.paramTangent Xt p 0).ofLp
        (ParametricSurface.paramTangent Xt p 1).ofLp
        (ParametricSurface.paramSecondDeriv Xt p 0 1).ofLp =
        c ^ 2 * det3 Xs.ofLp X_t.ofLp Xst.ofLp := by
    rw [hdet_base, hXtut', ofLp_smul, det3_smul_right]; ring
  have hdet_v :
      det3 (ParametricSurface.paramTangent Xt p 0).ofLp
        (ParametricSurface.paramTangent Xt p 1).ofLp v.ofLp =
        c * det3 Xs.ofLp X_t.ofLp v.ofLp := hdet_base v
  dsimp only at hpde_q ⊢
  rw [hXtt_eq, WithLp.ofLp_zero, det3_zero_right, mul_zero, add_zero] at hpde_q
  rw [hdisct, hGt, hFt, hXtp, hdet_uu, hdet_ut', hXtt't', WithLp.ofLp_zero, det3_zero_right,
    mul_zero, add_zero, hdet_v]
  linear_combination c ^ 3 * hpde_q

end ReparamShift

/-! ### 3. Euclidean Classification Theorem (`theorem_E` and `theorem_E_repaired`) -/

section Classification

private lemma continuousOn_euclideanP {γ w : ℝ → ℝ³} {I : Set ℝ} (hI : IsOpen I)
    (hγ : ContDiffOn ℝ 2 γ I) (hw : ContDiffOn ℝ 2 w I) :
    ContinuousOn (euclideanP γ w) I := by
  have hdw := (hw.deriv_of_isOpen hI (m := 1) (by norm_num)).continuousOn
  have hdγ := (hγ.deriv_of_isOpen hI (m := 1) (by norm_num)).continuousOn
  have hwc : ContinuousOn w I := hw.continuousOn
  have hcoord : ∀ (f : ℝ → ℝ³), ContinuousOn f I → ∀ i : Fin 3, ContinuousOn (fun s ↦ f s i) I :=
    fun f hf i ↦ (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) i).comp_continuousOn hf
  have heq : euclideanP γ w = fun s ↦ det3 (w s).ofLp (deriv w s).ofLp (deriv γ s).ofLp :=
    funext fun s ↦ by rw [euclideanP_def, ← det3_ofLp_eq_tripleProduct3_local]
  rw [heq]
  simp_rw [det3_apply]
  have h012 : ContinuousOn (fun s ↦ w s 0 * deriv w s 1 * deriv γ s 2) I :=
    ((hcoord w hwc 0).mul (hcoord (deriv w) hdw 1)).mul (hcoord (deriv γ) hdγ 2)
  have h021 : ContinuousOn (fun s ↦ w s 0 * deriv w s 2 * deriv γ s 1) I :=
    ((hcoord w hwc 0).mul (hcoord (deriv w) hdw 2)).mul (hcoord (deriv γ) hdγ 1)
  have h102 : ContinuousOn (fun s ↦ w s 1 * deriv w s 0 * deriv γ s 2) I :=
    ((hcoord w hwc 1).mul (hcoord (deriv w) hdw 0)).mul (hcoord (deriv γ) hdγ 2)
  have h120 : ContinuousOn (fun s ↦ w s 1 * deriv w s 2 * deriv γ s 0) I :=
    ((hcoord w hwc 1).mul (hcoord (deriv w) hdw 2)).mul (hcoord (deriv γ) hdγ 0)
  have h201 : ContinuousOn (fun s ↦ w s 2 * deriv w s 0 * deriv γ s 1) I :=
    ((hcoord w hwc 2).mul (hcoord (deriv w) hdw 0)).mul (hcoord (deriv γ) hdγ 1)
  have h210 : ContinuousOn (fun s ↦ w s 2 * deriv w s 1 * deriv γ s 0) I :=
    ((hcoord w hwc 2).mul (hcoord (deriv w) hdw 1)).mul (hcoord (deriv γ) hdγ 0)
  exact (((h012.sub h021).sub h102).add h120).add h201 |>.sub h210

private lemma exists_sphericalArcLength_reparam {γ w : ℝ → ℝ³} {I J : Set ℝ}
    (hI_open : IsOpen I) (hJ_open : IsOpen J) (hJ_ne : J.Nonempty)
    (hγ : ContDiffOn ℝ 3 γ I) (hw : ContDiffOn ℝ 3 w I)
    (hw1 : ∀ s ∈ I, ‖w s‖ = 1) {s₀ : ℝ} (hs₀ : s₀ ∈ I) (hP₀ : euclideanP γ w s₀ ≠ 0) :
    ∃ (φ lam : ℝ → ℝ) (U J₁ : Set ℝ),
      IsOpen U ∧ U.Nonempty ∧ IsOpen J₁ ∧ J₁.Nonempty ∧
      (∀ u ∈ U, φ u ∈ I) ∧ ContDiffOn ℝ 3 φ U ∧
      (∀ u ∈ U, deriv φ u ≠ 0) ∧ ContDiffOn ℝ 2 lam U ∧
      (∀ u ∈ U, ∀ t' ∈ J₁, t' + lam u ∈ J) ∧
      (∀ u ∈ U, ‖(w ∘ φ) u‖ = 1) ∧
      (∀ u ∈ U, ‖deriv (w ∘ φ) u‖ = 1) ∧
      (∀ u ∈ U, inner ℝ (deriv (fun r ↦ γ (φ r) + lam r • (w ∘ φ) r) u)
        (deriv (w ∘ φ) u) = 0) ∧
      (∀ u ∈ U, euclideanP (fun r ↦ γ (φ r) + lam r • (w ∘ φ) r) (w ∘ φ) u ≠ 0) := by
  have hdw₀ : deriv w s₀ ≠ 0 := fun h0 ↦ hP₀ (by simp [euclideanP_def, h0])
  have hdw_cd2 : ContDiffOn ℝ 2 (deriv w) I := hw.deriv_of_isOpen hI_open (m := 2) (by norm_num)
  have hP_cont : ContinuousOn (euclideanP γ w) I :=
    continuousOn_euclideanP hI_open (hγ.of_le (by norm_num)) (hw.of_le (by norm_num))
  have hnhds : I ∩ {s | deriv w s ≠ 0} ∩ {s | euclideanP γ w s ≠ 0} ∈ nhds s₀ := by
    refine Filter.inter_mem (Filter.inter_mem (hI_open.mem_nhds hs₀) ?_) ?_
    · exact ((hdw_cd2.continuousOn.continuousAt (hI_open.mem_nhds hs₀)).eventually_ne hdw₀)
    · exact ((hP_cont.continuousAt (hI_open.mem_nhds hs₀)).eventually_ne hP₀)
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp hnhds
  let I₀ : Set ℝ := Ioo (s₀ - δ) (s₀ + δ)
  have hI₀_eq : I₀ = Metric.ball s₀ δ := (Real.ball_eq_Ioo s₀ δ).symm
  have hI₀_open : IsOpen I₀ := isOpen_Ioo
  have hs₀_I₀ : s₀ ∈ I₀ := ⟨by linarith, by linarith⟩
  have hI₀_sub : I₀ ⊆ I := fun s hs ↦ (hδ_sub (hI₀_eq ▸ hs)).1.1
  have hdw_ne : ∀ s ∈ I₀, deriv w s ≠ 0 := fun s hs ↦ (hδ_sub (hI₀_eq ▸ hs)).1.2
  have hP_ne : ∀ s ∈ I₀, euclideanP γ w s ≠ 0 := fun s hs ↦ (hδ_sub (hI₀_eq ▸ hs)).2
  let f : ℝ → ℝ := fun r ↦ ‖deriv w r‖
  have hf_cd2 : ContDiffOn ℝ 2 f I₀ := (hdw_cd2.mono hI₀_sub).norm ℝ hdw_ne
  have hf_cont : ContinuousOn f I₀ := hf_cd2.continuousOn
  let σ : ℝ → ℝ := fun s ↦ ∫ r in s₀..s, f r
  have hσ_hasDeriv : ∀ s ∈ I₀, HasDerivAt σ (f s) s := fun s hs ↦ by
    have huIcc : uIcc s₀ s ⊆ I₀ := ordConnected_Ioo.uIcc_subset hs₀_I₀ hs
    have hint : IntervalIntegrable f volume s₀ s := (hf_cont.mono huIcc).intervalIntegrable
    have hmeas : StronglyMeasurableAtFilter f (𝓝 s) :=
      hf_cont.stronglyMeasurableAtFilter hI₀_open s hs
    exact intervalIntegral.integral_hasDerivAt_right hint hmeas
      (hf_cont.continuousAt (hI₀_open.mem_nhds hs))
  have hσ_deriv : ∀ s ∈ I₀, deriv σ s = f s := fun s hs ↦ (hσ_hasDeriv s hs).deriv
  have hσ_diff : DifferentiableOn ℝ σ I₀ :=
    fun s hs ↦ (hσ_hasDeriv s hs).differentiableAt.differentiableWithinAt
  have hσ_cd3 : ContDiffOn ℝ 3 σ I₀ := by
    rw [show (3 : ℕ∞ω) = (2 : ℕ∞ω) + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen hI₀_open]
    refine ⟨hσ_diff, fun h ↦ absurd h (by simp), hf_cd2.congr fun s hs ↦ hσ_deriv s hs⟩
  let c₀ : ℝ := f s₀
  have hc₀ : c₀ ≠ 0 := norm_ne_zero_iff.mpr (hdw_ne s₀ hs₀_I₀)
  let f' : ℝ ≃L[ℝ] ℝ :=
    { toFun := (c₀ * ·)
      invFun := (c₀⁻¹ * ·)
      left_inv := fun x ↦ by simp [hc₀]
      right_inv := fun x ↦ by simp [hc₀]
      map_add' := fun x y ↦ mul_add c₀ x y
      map_smul' := fun r x ↦ by simp only [smul_eq_mul, RingHom.id_apply]; ring
      continuous_toFun := continuous_const.mul continuous_id
      continuous_invFun := continuous_const.mul continuous_id }
  have hσ_fd : HasFDerivAt σ (f' : ℝ →L[ℝ] ℝ) s₀ := by
    refine (hσ_hasDeriv s₀ hs₀_I₀).hasFDerivAt.congr_fderiv ?_
    ext
    simp [f', c₀]
  have hσ_at : ContDiffAt ℝ 3 σ s₀ := hσ_cd3.contDiffAt (hI₀_open.mem_nhds hs₀_I₀)
  have hσ0 : σ s₀ = 0 := intervalIntegral.integral_same
  let φ : ℝ → ℝ := hσ_at.localInverse hσ_fd (by norm_num)
  have hφ0 : φ 0 = s₀ := by
    simpa [hσ0] using hσ_at.localInverse_apply_image hσ_fd (by norm_num)
  have hφ_cd_at : ContDiffAt ℝ 3 φ 0 := by
    simpa [hσ0] using hσ_at.to_localInverse hσ_fd (by norm_num)
  have hright : ∀ᶠ u in nhds 0, σ (φ u) = u := by
    have h := (hσ_at.hasStrictFDerivAt hσ_fd (by norm_num)).eventually_right_inverse
    change ∀ᶠ u in nhds (σ s₀), σ (φ u) = u at h
    rwa [hσ0] at h
  have hφ_cd_ev : ∀ᶠ u in nhds 0, ContDiffAt ℝ 3 φ u := hφ_cd_at.eventually (by simp)
  have hφ_I₀_ev : ∀ᶠ u in nhds 0, φ u ∈ I₀ :=
    hφ_cd_at.continuousAt.preimage_mem_nhds (hφ0 ▸ hI₀_open.mem_nhds hs₀_I₀)
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ :=
    Metric.mem_nhds_iff.mp (Filter.inter_mem hφ_cd_ev (Filter.inter_mem hφ_I₀_ev hright))
  let U₀ : Set ℝ := Metric.ball 0 r₀
  have hU₀_open : IsOpen U₀ := Metric.isOpen_ball
  have h0_U₀ : (0 : ℝ) ∈ U₀ := Metric.mem_ball_self hr₀_pos
  have hU₀_cd : ContDiffOn ℝ 3 φ U₀ := fun u hu ↦ (hr₀_sub hu).1.contDiffWithinAt
  have hU₀_I₀ : ∀ u ∈ U₀, φ u ∈ I₀ := fun u hu ↦ (hr₀_sub hu).2.1
  have hU₀_inv : ∀ u ∈ U₀, σ (φ u) = u := fun u hu ↦ (hr₀_sub hu).2.2
  have hφ_mul : ∀ u ∈ U₀, f (φ u) * deriv φ u = 1 := fun u hu ↦ by
    have hσ_d := hσ_hasDeriv (φ u) (hU₀_I₀ u hu)
    have hφ_at_u : ContDiffAt ℝ 3 φ u := (hr₀_sub hu).1
    have hφ_d := (hφ_at_u.differentiableAt (by norm_num)).hasDerivAt
    have hcomp : HasDerivAt (σ ∘ φ) (f (φ u) * deriv φ u) u := hσ_d.comp u hφ_d
    have hid : HasDerivAt (σ ∘ φ) 1 u :=
      (hasDerivAt_id u).congr_of_eventuallyEq (Filter.eventually_of_mem (hU₀_open.mem_nhds hu)
        hU₀_inv)
    exact hcomp.unique hid
  have hφ'_pos : ∀ u ∈ U₀, 0 < deriv φ u := fun u hu ↦ by
    have hf_pos : 0 < f (φ u) := norm_pos_iff.mpr (hdw_ne (φ u) (hU₀_I₀ u hu))
    have h1 : 0 < f (φ u) * deriv φ u := by rw [hφ_mul u hu]; exact zero_lt_one
    exact pos_of_mul_pos_right h1 hf_pos.le
  let wt : ℝ → ℝ³ := w ∘ φ
  let γ0 : ℝ → ℝ³ := γ ∘ φ
  let lam : ℝ → ℝ := fun u ↦ -inner ℝ (deriv γ0 u) (deriv wt u)
  have hwt_cd_U₀ : ContDiffOn ℝ 3 wt U₀ := (hw.mono hI₀_sub).comp hU₀_cd hU₀_I₀
  have hγ0_cd_U₀ : ContDiffOn ℝ 3 γ0 U₀ := (hγ.mono hI₀_sub).comp hU₀_cd hU₀_I₀
  have hdγ0_cd_U₀ : ContDiffOn ℝ 2 (deriv γ0) U₀ :=
    hγ0_cd_U₀.deriv_of_isOpen hU₀_open (m := 2) (by norm_num)
  have hdwt_cd_U₀ : ContDiffOn ℝ 2 (deriv wt) U₀ :=
    hwt_cd_U₀.deriv_of_isOpen hU₀_open (m := 2) (by norm_num)
  have hlam_cd_U₀ : ContDiffOn ℝ 2 lam U₀ := (hdγ0_cd_U₀.inner ℝ hdwt_cd_U₀).neg
  obtain ⟨t₀, ht₀⟩ := hJ_ne
  obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.isOpen_iff.mp hJ_open t₀ ht₀
  have hlam_cont : ContinuousAt lam 0 :=
    hlam_cd_U₀.continuousOn.continuousAt (hU₀_open.mem_nhds h0_U₀)
  obtain ⟨δ₁, hδ₁_pos, hδ₁_sub⟩ :=
    Metric.mem_nhds_iff.mp (hlam_cont.preimage_mem_nhds (Metric.ball_mem_nhds (lam 0)
      (half_pos hε_pos)))
  let U : Set ℝ := U₀ ∩ Metric.ball 0 δ₁
  let J₁ : Set ℝ := Metric.ball (t₀ - lam 0) (ε / 2)
  have hU_open : IsOpen U := hU₀_open.inter Metric.isOpen_ball
  have hU_ne : U.Nonempty := ⟨0, h0_U₀, Metric.mem_ball_self hδ₁_pos⟩
  have hJ₁_open : IsOpen J₁ := Metric.isOpen_ball
  have hJ₁_ne : J₁.Nonempty := ⟨t₀ - lam 0, Metric.mem_ball_self (half_pos hε_pos)⟩
  have hU_sub : U ⊆ U₀ := inter_subset_left
  have hdwt_eq : ∀ u ∈ U, deriv wt u = deriv φ u • deriv w (φ u) := fun u hu ↦ by
    have hφ_at_u : ContDiffAt ℝ 3 φ u := (hr₀_sub (hU_sub hu)).1
    have hφ_d := hφ_at_u.differentiableAt (by norm_num)
    have hs_mem : φ u ∈ I := hI₀_sub (hU₀_I₀ u (hU_sub hu))
    have hw_d := (hw.contDiffAt (hI_open.mem_nhds hs_mem)).differentiableAt (by norm_num)
    exact deriv.scomp u hw_d hφ_d
  have hdwt1 : ∀ u ∈ U, ‖deriv wt u‖ = 1 := fun u hu ↦ by
    rw [hdwt_eq u hu, norm_smul, Real.norm_eq_abs, abs_of_pos (hφ'_pos u (hU_sub hu)), mul_comm]
    exact hφ_mul u (hU_sub hu)
  have hwt1 : ∀ u ∈ U, ‖wt u‖ = 1 := fun u hu ↦ hw1 (φ u) (hI₀_sub (hU₀_I₀ u (hU_sub hu)))
  refine ⟨φ, lam, U, J₁, hU_open, hU_ne, hJ₁_open, hJ₁_ne,
    fun u hu ↦ hI₀_sub (hU₀_I₀ u (hU_sub hu)), hU₀_cd.mono hU_sub,
    fun u hu ↦ (hφ'_pos u (hU_sub hu)).ne', hlam_cd_U₀.mono hU_sub, ?_, hwt1, hdwt1, ?_, ?_⟩
  · intro u hu t' ht'
    refine hε_sub ?_
    have h1 : |t' - (t₀ - lam 0)| < ε / 2 := by
      have ht'_mem : t' ∈ Metric.ball (t₀ - lam 0) (ε / 2) := ht'
      rwa [Metric.mem_ball, Real.dist_eq] at ht'_mem
    have h2 : |lam u - lam 0| < ε / 2 := by
      have hlam_mem := hδ₁_sub hu.2
      rwa [Set.mem_preimage, Metric.mem_ball, Real.dist_eq] at hlam_mem
    rw [Metric.mem_ball, Real.dist_eq]
    calc
      |(t' + lam u) - t₀| = |(t' - (t₀ - lam 0)) + (lam u - lam 0)| := by ring_nf
      _ ≤ |t' - (t₀ - lam 0)| + |lam u - lam 0| := abs_add_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add h1 h2
      _ = ε := add_halves ε
  · intro u hu
    have hγ0_d := ((hγ0_cd_U₀.contDiffAt (hU₀_open.mem_nhds (hU_sub hu))).differentiableAt
      (by norm_num))
    have hwt_d := ((hwt_cd_U₀.contDiffAt (hU₀_open.mem_nhds (hU_sub hu))).differentiableAt
      (by norm_num))
    have hlam_d := ((hlam_cd_U₀.contDiffAt (hU₀_open.mem_nhds (hU_sub hu))).differentiableAt
      (by norm_num))
    have hdγt : deriv (fun r ↦ γ (φ r) + lam r • wt r) u =
        deriv γ0 u + lam u • deriv wt u + deriv lam u • wt u := by
      have h1 := hγ0_d.hasDerivAt.add (hlam_d.hasDerivAt.smul hwt_d.hasDerivAt)
      change deriv (γ0 + lam • wt) u = _
      rw [h1.deriv]
      module
    have hww' : inner ℝ (wt u) (deriv wt u) = 0 := by
      have hev : (fun r ↦ inner ℝ (wt r) (wt r)) =ᶠ[nhds u] fun _ ↦ (1 : ℝ) := by
        filter_upwards [hU_open.mem_nhds hu] with r hr
        rw [real_inner_self_eq_norm_sq, hwt1 r hr, one_pow]
      have hd := (hwt_d.hasDerivAt.inner ℝ hwt_d.hasDerivAt).unique
        ((hasDerivAt_const u (1 : ℝ)).congr_of_eventuallyEq hev)
      linarith [hd, real_inner_comm (wt u) (deriv wt u)]
    have hdw_sq : inner ℝ (deriv wt u) (deriv wt u) = 1 := by
      rw [real_inner_self_eq_norm_sq, hdwt1 u hu, one_pow]
    rw [hdγt, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      hww', hdw_sq, mul_zero, add_zero, mul_one]
    change inner ℝ (deriv γ0 u) (deriv wt u) + -inner ℝ (deriv γ0 u) (deriv wt u) = 0
    ring
  · intro u hu
    have hγ0_d := ((hγ0_cd_U₀.contDiffAt (hU₀_open.mem_nhds (hU_sub hu))).differentiableAt
      (by norm_num))
    have hwt_d := ((hwt_cd_U₀.contDiffAt (hU₀_open.mem_nhds (hU_sub hu))).differentiableAt
      (by norm_num))
    have hlam_d := ((hlam_cd_U₀.contDiffAt (hU₀_open.mem_nhds (hU_sub hu))).differentiableAt
      (by norm_num))
    have hφ_at_u : ContDiffAt ℝ 3 φ u := (hr₀_sub (hU_sub hu)).1
    have hφ_d := hφ_at_u.differentiableAt (by norm_num)
    have hγ_d :=
      (hγ.contDiffAt (hI_open.mem_nhds (hI₀_sub (hU₀_I₀ u (hU_sub hu))))).differentiableAt
        (by norm_num)
    have hdγ0 : deriv γ0 u = deriv φ u • deriv γ (φ u) := deriv.scomp u hγ_d hφ_d
    have hdγt : deriv (fun r ↦ γ (φ r) + lam r • wt r) u =
        deriv φ u • deriv γ (φ u) + lam u • deriv wt u + deriv lam u • wt u := by
      have h1 := hγ0_d.hasDerivAt.add (hlam_d.hasDerivAt.smul hwt_d.hasDerivAt)
      change deriv (γ0 + lam • wt) u = _
      rw [h1.deriv, hdγ0]
      module
    rw [euclideanP_def, hdγt, hdwt_eq u hu]
    change InnerProductGeometry.tripleProduct3 (w (φ u)) (deriv φ u • deriv w (φ u))
      (deriv φ u • deriv γ (φ u) + lam u • (deriv φ u • deriv w (φ u)) +
        deriv lam u • w (φ u)) ≠ 0
    simp only [InnerProductGeometry.tripleProduct3_add_right,
      InnerProductGeometry.tripleProduct3_smul_right,
      InnerProductGeometry.tripleProduct3_smul_mid,
      InnerProductGeometry.tripleProduct3_self_right, mul_zero, add_zero]
    have hself : InnerProductGeometry.tripleProduct3 (w (φ u)) (deriv w (φ u)) (w (φ u)) = 0 := by
      rw [← det3_ofLp_eq_tripleProduct3_local, det3_self_outer]
    simp only [hself, mul_zero, add_zero, ← euclideanP_def]
    have heq : deriv φ u * (deriv φ u * euclideanP γ w (φ u)) =
        deriv φ u ^ 2 * euclideanP γ w (φ u) := by ring
    rw [heq]
    exact mul_ne_zero (pow_ne_zero 2 (hφ'_pos u (hU_sub hu)).ne')
      (hP_ne (φ u) (hU₀_I₀ u (hU_sub hu)))

/-- **Euclidean Classification Theorem (`\label{theorem-E}`, unconditional)**:
for $\alpha \neq 0$, $\|\vec{v}\| = 1$, open connected nonempty $I$, open nonempty $J$, and a
$C^3$ singular minimal ruled surface $X(s, t) = \gamma(s) + t w(s)$ ($\|w(s)\| = 1$) over
$I \times J$, either $X$ is an $\alpha$-catenary cylinder orthogonal to $\vec{v}$, or $X$ is a
plane parallel to $\vec{v}$, or $X$ is non-cylindrical with identically vanishing triple product
$P(s) = (w(s), w'(s), \gamma'(s)) = 0$ on $I$. -/
theorem theorem_E {α : ℝ} (hα : α ≠ 0) {v : ℝ³} (hv : ‖v‖ = 1)
    {γ w : ℝ → ℝ³} {I J : Set ℝ}
    (hI_open : IsOpen I) (hI_conn : IsPreconnected I) (hI_ne : I.Nonempty)
    (hJ_open : IsOpen J) (hJ_ne : J.Nonempty)
    (hγ : ContDiffOn ℝ 3 γ I) (hw : ContDiffOn ℝ 3 w I)
    (hw1 : ∀ s ∈ I, ‖w s‖ = 1)
    (hsm : IsSingularMinimalOn α v (ruledSurface γ w) {p : ℝ² | p 0 ∈ I ∧ p 1 ∈ J}) :
    IsAlphaCatenaryCylinderOn α v (ruledSurface γ w) I J ∨
      (IsPlanarSurfaceOn (ruledSurface γ w) {p : ℝ² | p 0 ∈ I ∧ p 1 ∈ J} ∧
        ∃ n : ℝ³, ∃ c : ℝ, ‖n‖ = 1 ∧ inner ℝ n v = 0 ∧
          ∀ p ∈ {p : ℝ² | p 0 ∈ I ∧ p 1 ∈ J}, inner ℝ (ruledSurface γ w p) n = c) ∨
      (¬ IsCylindricalDirectionOn w I ∧ ∀ s ∈ I, euclideanP γ w s = 0) := by
  let U : Set ℝ² := {p : ℝ² | p 0 ∈ I ∧ p 1 ∈ J}
  by_cases hcyl : IsCylindricalDirectionOn w I
  · obtain ⟨s₀, hs₀⟩ := hI_ne
    let w₀ : ℝ³ := w s₀
    have hw_const : ∀ s ∈ I, w s = w₀ := fun s hs ↦
      hI_open.is_const_of_deriv_eq_zero hI_conn (hw.differentiableOn (by norm_num)) hcyl hs hs₀
    let X₀ := ruledSurface γ (fun _ ↦ w₀)
    have h_ev : ∀ p ∈ U, ruledSurface γ w =ᶠ[nhds p] X₀ := fun p hp ↦ by
      have hopen : IsOpen {q : ℝ² | q 0 ∈ I} :=
        hI_open.preimage (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0).continuous
      filter_upwards [hopen.mem_nhds hp.1] with q hq
      simp only [ruledSurface_def, X₀, hw_const (q 0) hq]
    have hsm₀ : IsSingularMinimalOn α v X₀ U := (isSingularMinimalOn_congr h_ev).mp hsm
    obtain ⟨t₁, ht₁⟩ := hJ_ne
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hJ_open t₁ ht₁
    have ht₂ : t₁ + r / 2 ∈ J := by
      refine hr_sub ?_
      rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hr_pos)]
      exact half_lt_self hr_pos
    rcases lopez_cylindrical_singularMinimal hI_open hI_conn ⟨s₀, hs₀⟩ ht₁ ht₂ (by linarith)
      (hw1 s₀ hs₀) (hγ.of_le (by norm_num)) hsm₀ with hcat | ⟨hplan, hplane_v⟩
    · left
      rcases hcat with ⟨w₁, β, hw₁, hw₁v, hβ_cd, hcat_β, hrep⟩
      refine ⟨w₁, β, hw₁, hw₁v, hβ_cd, hcat_β, fun s hs t ht ↦ ?_⟩
      obtain ⟨u, hu⟩ := hrep s hs t ht
      refine ⟨u, ?_⟩
      simpa only [ruledSurface_apply, X₀, hw_const s hs] using hu
    · right; left
      obtain ⟨n, c, hn, hnv, hX₀_n⟩ := hplane_v hα
      have hX_n : ∀ p ∈ U, inner ℝ (ruledSurface γ w p) n = c := fun p hp ↦ by
        rw [(h_ev p hp).eq_of_nhds]
        exact hX₀_n p hp
      exact ⟨⟨n, c, hn, hX_n⟩, n, c, hn, hnv, hX_n⟩
  · right; right
    refine ⟨hcyl, fun s₀ hs₀ ↦ ?_⟩
    by_contra hP₀
    obtain ⟨φ, lam, U', J₁, hU'_open, hU'_ne, hJ₁_open, hJ₁_ne, hφ_maps, hφ_cd, hφ', hlam_cd,
      hJ₁_mem, hwt1, hdwt1, hstr, hPt⟩ :=
      exists_sphericalArcLength_reparam hI_open hJ_open hJ_ne hγ hw hw1 hs₀ hP₀
    let wt : ℝ → ℝ³ := w ∘ φ
    let γt : ℝ → ℝ³ := fun u ↦ γ (φ u) + lam u • wt u
    have hwt_cd : ContDiffOn ℝ 3 wt U' := hw.comp hφ_cd hφ_maps
    have hγt_cd : ContDiffOn ℝ 2 γt U' :=
      ((hγ.of_le (by norm_num)).comp (hφ_cd.of_le (by norm_num)) hφ_maps).add
        (hlam_cd.smul (hwt_cd.of_le (by norm_num)))
    have hsm_t : IsSingularMinimalOn α v (ruledSurface γt wt) {p : ℝ² | p 0 ∈ U' ∧ p 1 ∈ J₁} :=
      isSingularMinimalOn_ruled_reparam_shift hI_open hU'_open hφ_maps (hφ_cd.of_le (by norm_num))
        hφ' hlam_cd (hγ.of_le (by norm_num)) (hw.of_le (by norm_num))
        (fun p hp ↦ ⟨hp.1, hJ₁_mem (p 0) hp.1 (p 1) hp.2⟩) hsm
    exact euclidean_noncylindrical_impossible hα hv hU'_open hU'_ne hJ₁_open hJ₁_ne
      hγt_cd hwt_cd hwt1 hdwt1 hstr hPt hsm_t

/-- **Sharp Repaired Classification**: adding the non-conical condition
$P \not\equiv 0$ whenever $w$ is non-cylindrical restores the sharp dichotomy between
$\alpha$-catenary cylinders and planes parallel to $\vec{v}$ for all $\alpha \neq 0$. -/
theorem theorem_E_repaired {α : ℝ} (hα : α ≠ 0) {v : ℝ³} (hv : ‖v‖ = 1)
    {γ w : ℝ → ℝ³} {I J : Set ℝ}
    (hI_open : IsOpen I) (hI_conn : IsPreconnected I) (hI_ne : I.Nonempty)
    (hJ_open : IsOpen J) (hJ_ne : J.Nonempty)
    (hγ : ContDiffOn ℝ 3 γ I) (hw : ContDiffOn ℝ 3 w I)
    (hw1 : ∀ s ∈ I, ‖w s‖ = 1)
    (hP : ¬ IsCylindricalDirectionOn w I → ∃ s ∈ I, euclideanP γ w s ≠ 0)
    (hsm : IsSingularMinimalOn α v (ruledSurface γ w) {p : ℝ² | p 0 ∈ I ∧ p 1 ∈ J}) :
    IsAlphaCatenaryCylinderOn α v (ruledSurface γ w) I J ∨
      (IsPlanarSurfaceOn (ruledSurface γ w) {p : ℝ² | p 0 ∈ I ∧ p 1 ∈ J} ∧
        ∃ n : ℝ³, ∃ c : ℝ, ‖n‖ = 1 ∧ inner ℝ n v = 0 ∧
          ∀ p ∈ {p : ℝ² | p 0 ∈ I ∧ p 1 ∈ J}, inner ℝ (ruledSurface γ w p) n = c) := by
  rcases theorem_E hα hv hI_open hI_conn hI_ne hJ_open hJ_ne hγ hw hw1 hsm with
    hcat | hplan | ⟨hncyl, hP0⟩
  · exact Or.inl hcat
  · exact Or.inr hplan
  · obtain ⟨s, hs, hne⟩ := hP hncyl
    exact absurd (hP0 s hs) hne

end Classification

/-! ### 4. Sharpness Counterexamples (`α = 0` and `P = 0`) -/

section Counterexamples

/-- **Counterexample at $\alpha = 0$**: the right helicoid
$X(s, t) = (t \cos s, t \sin s, s + 1)$ over $(0, 1) \times (-1/2, 1/2)$ with $\vec{v} = (0, 0, 1)$
satisfies $\gamma'(s) \neq 0$, $\|w(s)\| = 1$, $0$-singular minimality
(`IsSingularMinimalOn 0 v X U`), non-cylindricality, and non-planarity. -/
theorem helicoid_singularMinimal_zero :
    let v : ℝ³ := toLp 2 ![0, 0, 1]
    let γ : ℝ → ℝ³ := fun s ↦ toLp 2 ![0, 0, s + 1]
    let w : ℝ → ℝ³ := fun s ↦ toLp 2 ![Real.cos s, Real.sin s, 0]
    let U : Set ℝ² := {p : ℝ² | p 0 ∈ Ioo 0 1 ∧ p 1 ∈ Ioo (-1 / 2 : ℝ) (1 / 2)}
    (∀ s, deriv γ s ≠ 0) ∧
      (∀ s, ‖w s‖ = 1) ∧
      IsSingularMinimalOn 0 v (ruledSurface γ w) U ∧
      ¬ IsCylindricalDirectionOn w (Ioo 0 1) ∧
      ¬ IsPlanarSurfaceOn (ruledSurface γ w) U := by
  dsimp only
  let v : ℝ³ := toLp 2 ![0, 0, 1]
  let γ : ℝ → ℝ³ := fun s ↦ toLp 2 ![0, 0, s + 1]
  let w : ℝ → ℝ³ := fun s ↦ toLp 2 ![Real.cos s, Real.sin s, 0]
  let U : Set ℝ² := {p : ℝ² | p 0 ∈ Ioo 0 1 ∧ p 1 ∈ Ioo (-1 / 2 : ℝ) (1 / 2)}
  let e0 : ℝ³ := EuclideanSpace.single 0 1
  let e1 : ℝ³ := EuclideanSpace.single 1 1
  let e2 : ℝ³ := EuclideanSpace.single 2 1
  have hγ_eq : γ = fun s ↦ (s + 1) • e2 := by
    funext s; ext k; fin_cases k <;> simp [γ, e2]
  have hw_eq : w = fun s ↦ Real.cos s • e0 + Real.sin s • e1 := by
    funext s; ext k; fin_cases k <;> simp [w, e0, e1]
  have hγ_cd : ContDiff ℝ 2 γ := by
    rw [hγ_eq]; exact (contDiff_id.add contDiff_const).smul contDiff_const
  have hw_cd : ContDiff ℝ 2 w := by
    rw [hw_eq]
    exact (contDiff_id.cos.smul contDiff_const).add (contDiff_id.sin.smul contDiff_const)
  have hdγ : ∀ s, HasDerivAt γ e2 s := fun s ↦ by
    rw [hγ_eq]
    simpa using ((hasDerivAt_id' s).add_const 1).smul_const e2
  have hdγ_ne : ∀ s, deriv γ s ≠ 0 := fun s h0 ↦ by
    rw [(hdγ s).deriv] at h0
    have h2 := congrArg (fun x : ℝ³ ↦ x 2) h0
    simp [e2] at h2
  have hw_norm : ∀ s, ‖w s‖ = 1 := fun s ↦ by
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [← real_inner_self_eq_norm_sq, one_pow]
    simp only [w, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
      Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, mul_zero, add_zero]
    linarith [Real.cos_sq_add_sin_sq s]
  have hdw : ∀ s, HasDerivAt w (toLp 2 ![-Real.sin s, Real.cos s, 0]) s := fun s ↦ by
    rw [hw_eq]
    refine ((Real.hasDerivAt_cos s).smul_const e0 |>.add
      ((Real.hasDerivAt_sin s).smul_const e1)).congr_deriv ?_
    ext k; fin_cases k <;> simp [e0, e1]
  have hddγ : ∀ s, deriv (deriv γ) s = 0 := fun s ↦ by
    have hfn : deriv γ = fun _ ↦ e2 := funext fun r ↦ (hdγ r).deriv
    rw [hfn, deriv_const]
  have hddw : ∀ s, deriv (deriv w) s = toLp 2 ![-Real.cos s, -Real.sin s, 0] := fun s ↦ by
    have hfn : deriv w = fun r ↦ (-Real.sin r) • e0 + Real.cos r • e1 := by
      funext r; rw [(hdw r).deriv]; ext k; fin_cases k <;> simp [e0, e1]
    rw [hfn]
    refine (((Real.hasDerivAt_sin s).neg.smul_const e0).add
      ((Real.hasDerivAt_cos s).smul_const e1)).congr_deriv ?_ |>.deriv
    ext k; fin_cases k <;> simp [e0, e1]
  have hX_cd : ∀ p ∈ U, ContDiffAt ℝ 2 (ruledSurface γ w) p := fun _ _ ↦
    contDiffAt_ruledSurface_local hγ_cd.contDiffAt hw_cd.contDiffAt
  have hsm : IsSingularMinimalOn 0 v (ruledSurface γ w) U := by
    refine (isSingularMinimalOn_iff_euclideanAuxEqOn hX_cd).mpr fun p hp ↦ ?_
    have hγd := (hdγ (p 0)).differentiableAt
    have hwd := (hdw (p 0)).differentiableAt
    have hXs : ParametricSurface.paramTangent (ruledSurface γ w) p 0 =
        toLp 2 ![-p 1 * Real.sin (p 0), p 1 * Real.cos (p 0), 1] := by
      rw [paramTangent_ruledSurface hγd hwd 0, (hdγ (p 0)).deriv, (hdw (p 0)).deriv]
      ext k; fin_cases k <;> simp [e2]
    have hXt : ParametricSurface.paramTangent (ruledSurface γ w) p 1 =
        toLp 2 ![Real.cos (p 0), Real.sin (p 0), 0] := by
      rw [paramTangent_ruledSurface hγd hwd 1]; rfl
    have hXss : ParametricSurface.paramSecondDeriv (ruledSurface γ w) p 0 0 =
        toLp 2 ![-p 1 * Real.cos (p 0), -p 1 * Real.sin (p 0), 0] := by
      rw [paramSecondDeriv_ruledSurface hγ_cd.contDiffAt hw_cd.contDiffAt 0 0,
        hddγ (p 0), hddw (p 0)]
      ext k; fin_cases k <;> simp
    have hXtt : ParametricSurface.paramSecondDeriv (ruledSurface γ w) p 1 1 = 0 :=
      paramSecondDeriv_ruledSurface hγ_cd.contDiffAt hw_cd.contDiffAt 1 1
    have hF : ParametricSurface.firstFundForm (ruledSurface γ w) p 0 1 = 0 := by
      rw [ParametricSurface.firstFundForm_apply, hXs, hXt]
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]; ring
    have hG : ParametricSurface.firstFundForm (ruledSurface γ w) p 1 1 = 1 := by
      rw [ParametricSurface.firstFundForm_apply, hXt]
      simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
        Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, mul_zero, add_zero]
      linarith [Real.cos_sq_add_sin_sq (p 0)]
    have hE : ParametricSurface.firstFundForm (ruledSurface γ w) p 0 0 = 1 + p 1 ^ 2 := by
      rw [ParametricSurface.firstFundForm_apply, hXs]
      simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
        Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, mul_one]
      linear_combination (p 1 ^ 2) * Real.cos_sq_add_sin_sq (p 0)
    have hnc : ParametricSurface.normalCross (ruledSurface γ w) p ≠ 0 := by
      intro h0
      have hnorm : ‖ParametricSurface.normalCross (ruledSurface γ w) p‖ ^ 2 = 0 := by
        rw [h0, norm_zero, zero_pow two_ne_zero]
      rw [← ParametricSurface.firstFundForm_det_eq_norm_sq_normalCross, Matrix.det_fin_two,
        ((ParametricSurface.firstFundForm_isSymm _ _).apply 1 0).symm, hE, hF, hG] at hnorm
      nlinarith [sq_nonneg (p 1)]
    have hhalf : ruledSurface γ w p ∈ euclideanHalfSpace v := by
      rw [mem_euclideanHalfSpace_iff, ruledSurface_def]
      simp only [γ, w, v, inner_add_left, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
        EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_three,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons]
      linarith [hp.1.1]
    have hdet_ss : det3 (ParametricSurface.paramTangent (ruledSurface γ w) p 0).ofLp
        (ParametricSurface.paramTangent (ruledSurface γ w) p 1).ofLp
        (ParametricSurface.paramSecondDeriv (ruledSurface γ w) p 0 0).ofLp = 0 := by
      rw [hXs, hXt, hXss, det3_apply]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      ring
    refine ⟨hnc, hhalf, ?_⟩
    dsimp only
    rw [hG, hF, hXtt, WithLp.ofLp_zero, det3_zero_right, hdet_ss]
    ring
  have hncyl : ¬ IsCylindricalDirectionOn w (Ioo 0 1) := by
    intro hcyl
    have h0 := hcyl (1 / 2) ⟨by norm_num, by norm_num⟩
    rw [(hdw (1 / 2)).deriv] at h0
    have hnorm : ‖(toLp 2 ![-Real.sin (1 / 2), Real.cos (1 / 2), 0] : ℝ³)‖ ^ 2 = 0 := by
      rw [h0, norm_zero, zero_pow two_ne_zero]
    rw [← real_inner_self_eq_norm_sq] at hnorm
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
      Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons] at hnorm
    linarith [Real.cos_sq_add_sin_sq (1 / 2)]
  have hnplan : ¬ IsPlanarSurfaceOn (ruledSurface γ w) U := by
    rintro ⟨n, c, hn1, hpl⟩
    have hwn : ∀ s ∈ Ioo (0 : ℝ) 1, inner ℝ (w s) n = 0 := fun s hs ↦ by
      have h1 := hpl (toLp 2 ![s, 0]) ⟨hs, by norm_num, by norm_num⟩
      have h2 := hpl (toLp 2 ![s, 1 / 4]) ⟨hs, by norm_num, by norm_num⟩
      simp only [ruledSurface_apply, zero_smul, add_zero, inner_add_left,
        real_inner_smul_left] at h1 h2
      linarith
    have hdw_n : inner ℝ (deriv w (1 / 2)) n = 0 := by
      have hev : (fun s ↦ inner ℝ (w s) n) =ᶠ[nhds (1 / 2)] 0 :=
        Filter.eventually_of_mem ((isOpen_Ioo (a := (0 : ℝ)) (b := 1)).mem_nhds
          ⟨by norm_num, by norm_num⟩) hwn
      have hd := ((hdw (1 / 2)).inner ℝ (hasDerivAt_const (1 / 2) n)).unique
        ((hasDerivAt_const (1 / 2) (0 : ℝ)).congr_of_eventuallyEq hev)
      rw [(hdw (1 / 2)).deriv]
      simpa using hd
    have hw_half := hwn (1 / 2) ⟨by norm_num, by norm_num⟩
    rw [(hdw (1 / 2)).deriv] at hdw_n
    simp only [w, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
      Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons] at hw_half hdw_n
    have hn01 : n 0 ^ 2 + n 1 ^ 2 = 0 := by
      have hsum : (Real.cos (1 / 2) * n 0 + Real.sin (1 / 2) * n 1) ^ 2 +
          (-Real.sin (1 / 2) * n 0 + Real.cos (1 / 2) * n 1) ^ 2 =
          (Real.cos (1 / 2) ^ 2 + Real.sin (1 / 2) ^ 2) * (n 0 ^ 2 + n 1 ^ 2) := by ring
      rw [Real.cos_sq_add_sin_sq, one_mul] at hsum
      have h00 : Real.cos (1 / 2) * n 0 + Real.sin (1 / 2) * n 1 = 0 := by linarith
      have h01 : -Real.sin (1 / 2) * n 0 + Real.cos (1 / 2) * n 1 = 0 := by linarith
      rw [h00, h01] at hsum
      linarith
    have hn0 : n 0 = 0 := by nlinarith [sq_nonneg (n 0), sq_nonneg (n 1)]
    have hn1_c : n 1 = 0 := by nlinarith [sq_nonneg (n 0), sq_nonneg (n 1)]
    have hγ1 := hpl (toLp 2 ![1 / 4, 0]) ⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
    have hγ2 := hpl (toLp 2 ![1 / 2, 0]) ⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
    simp only [ruledSurface_apply, zero_smul, add_zero, γ,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons] at hγ1 hγ2
    have hn2 : n 2 = 0 := by linarith
    have hn_zero : n = 0 := by ext i; fin_cases i <;> assumption
    rw [hn_zero, norm_zero] at hn1
    norm_num at hn1
  exact ⟨hdγ_ne, hw_norm, hsm, hncyl, hnplan⟩

/-- **Counterexample for every $\alpha > 0$ ($P \equiv 0$)**: the circular half-cone
$X(s, t) = (1 + t)(c \cos s, c \sin s, s_0)$ with $\gamma = w$, $c = (1 + \alpha)^{-1/2}$,
$s_0 = \sqrt{\alpha}\,c$ over $(0, 1) \times (0, 1)$ with $\vec{v} = (0, 0, 1)$ satisfies
$\gamma'(s) \neq 0$, $\|w(s)\| = 1$, $P \equiv 0$, `IsSingularMinimalOn α v X U`,
`¬ IsCylindricalDirectionOn w (Ioo 0 1)`, and `¬ IsPlanarSurfaceOn X U`. -/
theorem circularCone_singularMinimal_pos {α : ℝ} (hα : 0 < α) :
    let v : ℝ³ := toLp 2 ![0, 0, 1]
    let c : ℝ := (Real.sqrt (1 + α))⁻¹
    let s₀ : ℝ := Real.sqrt α * c
    let w : ℝ → ℝ³ := fun s ↦ toLp 2 ![c * Real.cos s, c * Real.sin s, s₀]
    let γ : ℝ → ℝ³ := w
    let U : Set ℝ² := {p : ℝ² | p 0 ∈ Ioo 0 1 ∧ p 1 ∈ Ioo 0 1}
    (∀ s, deriv γ s ≠ 0) ∧
      (∀ s, ‖w s‖ = 1) ∧
      (∀ s, euclideanP γ w s = 0) ∧
      IsSingularMinimalOn α v (ruledSurface γ w) U ∧
      ¬ IsCylindricalDirectionOn w (Ioo 0 1) ∧
      ¬ IsPlanarSurfaceOn (ruledSurface γ w) U := by
  dsimp only
  let v : ℝ³ := toLp 2 ![0, 0, 1]
  let c : ℝ := (Real.sqrt (1 + α))⁻¹
  let s₀ : ℝ := Real.sqrt α * c
  let w : ℝ → ℝ³ := fun s ↦ toLp 2 ![c * Real.cos s, c * Real.sin s, s₀]
  let γ : ℝ → ℝ³ := w
  let U : Set ℝ² := {p : ℝ² | p 0 ∈ Ioo 0 1 ∧ p 1 ∈ Ioo 0 1}
  have hc_pos : 0 < c := inv_pos.mpr (Real.sqrt_pos.mpr (by linarith))
  have hs₀_pos : 0 < s₀ := mul_pos (Real.sqrt_pos.mpr hα) hc_pos
  have hc_sq : c ^ 2 = (1 + α)⁻¹ := by
    rw [show c = (Real.sqrt (1 + α))⁻¹ from rfl, inv_pow, Real.sq_sqrt (by linarith)]
  have hs₀_sq : s₀ ^ 2 = α * c ^ 2 := by
    rw [show s₀ = Real.sqrt α * c from rfl, mul_pow, Real.sq_sqrt hα.le]
  have hunit_sq : c ^ 2 + s₀ ^ 2 = 1 := by
    rw [hs₀_sq, show c ^ 2 + α * c ^ 2 = (1 + α) * c ^ 2 by ring, hc_sq,
      mul_inv_cancel₀ (by linarith)]
  have hw_norm : ∀ s, ‖w s‖ = 1 := fun s ↦ by
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [← real_inner_self_eq_norm_sq, one_pow]
    simp only [w, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
      Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    linear_combination c ^ 2 * Real.cos_sq_add_sin_sq s + hunit_sq
  let e0 : ℝ³ := EuclideanSpace.single 0 1
  let e1 : ℝ³ := EuclideanSpace.single 1 1
  let e2 : ℝ³ := EuclideanSpace.single 2 1
  have hw_eq : w = fun s ↦ (c * Real.cos s) • e0 + (c * Real.sin s) • e1 + s₀ • e2 := by
    funext s; ext k; fin_cases k <;> simp [w, e0, e1, e2]
  have hw_cd : ContDiff ℝ 2 w := by
    rw [hw_eq]
    exact ((contDiff_const.mul contDiff_id.cos).smul contDiff_const).add
      ((contDiff_const.mul contDiff_id.sin).smul contDiff_const) |>.add contDiff_const
  have hdw : ∀ s, HasDerivAt w (toLp 2 ![-c * Real.sin s, c * Real.cos s, 0]) s := fun s ↦ by
    rw [hw_eq]
    refine ((((Real.hasDerivAt_cos s).const_mul c).smul_const e0).add
      (((Real.hasDerivAt_sin s).const_mul c).smul_const e1) |>.add
      (hasDerivAt_const s (s₀ • e2))).congr_deriv ?_
    ext k; fin_cases k <;> simp [e0, e1]
  have hddw : ∀ s, deriv (deriv w) s = toLp 2 ![-c * Real.cos s, -c * Real.sin s, 0] := fun s ↦ by
    have hfn : deriv w = fun r ↦ (-c * Real.sin r) • e0 + (c * Real.cos r) • e1 := by
      funext r; rw [(hdw r).deriv]; ext k; fin_cases k <;> simp [e0, e1]
    rw [hfn]
    refine ((((Real.hasDerivAt_sin s).const_mul (-c)).smul_const e0).add
      (((Real.hasDerivAt_cos s).const_mul c).smul_const e1)).congr_deriv ?_ |>.deriv
    ext k; fin_cases k <;> simp [e0, e1]
  have hdw_ne : ∀ s, deriv w s ≠ 0 := fun s h0 ↦ by
    rw [(hdw s).deriv] at h0
    have hnorm : ‖(toLp 2 ![-c * Real.sin s, c * Real.cos s, 0] : ℝ³)‖ ^ 2 = 0 := by
      rw [h0, norm_zero, zero_pow two_ne_zero]
    rw [← real_inner_self_eq_norm_sq] at hnorm
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
      Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons] at hnorm
    have hc2_0 : c ^ 2 = 0 := by
      linear_combination hnorm - c ^ 2 * Real.cos_sq_add_sin_sq s
    exact hc_pos.ne' (sq_eq_zero_iff.mp hc2_0)
  have hdγ_ne : ∀ s, deriv γ s ≠ 0 := hdw_ne
  have hP0 : ∀ s, euclideanP γ w s = 0 := fun s ↦ by
    rw [euclideanP_def]
    exact InnerProductGeometry.tripleProduct3_self_right _ _
  have hX_cd : ∀ p ∈ U, ContDiffAt ℝ 2 (ruledSurface γ w) p := fun _ _ ↦
    contDiffAt_ruledSurface_local hw_cd.contDiffAt hw_cd.contDiffAt
  have hsm : IsSingularMinimalOn α v (ruledSurface γ w) U := by
    refine (isSingularMinimalOn_iff_euclideanAuxEqOn hX_cd).mpr fun p hp ↦ ?_
    have hwd := (hdw (p 0)).differentiableAt
    have hXs : ParametricSurface.paramTangent (ruledSurface γ w) p 0 =
        toLp 2 ![-(1 + p 1) * c * Real.sin (p 0), (1 + p 1) * c * Real.cos (p 0), 0] := by
      rw [paramTangent_ruledSurface hwd hwd 0]
      simp only [↓reduceIte, (hdw (p 0)).deriv]
      ext k; fin_cases k
      · simp; ring
      · simp; ring
      · simp
    have hXt : ParametricSurface.paramTangent (ruledSurface γ w) p 1 =
        toLp 2 ![c * Real.cos (p 0), c * Real.sin (p 0), s₀] := by
      rw [paramTangent_ruledSurface hwd hwd 1]; rfl
    have hXss : ParametricSurface.paramSecondDeriv (ruledSurface γ w) p 0 0 =
        toLp 2 ![-(1 + p 1) * c * Real.cos (p 0), -(1 + p 1) * c * Real.sin (p 0), 0] := by
      rw [paramSecondDeriv_ruledSurface hw_cd.contDiffAt hw_cd.contDiffAt 0 0, hddw (p 0)]
      ext k; fin_cases k
      · simp; ring
      · simp; ring
      · simp
    have hXtt : ParametricSurface.paramSecondDeriv (ruledSurface γ w) p 1 1 = 0 :=
      paramSecondDeriv_ruledSurface hw_cd.contDiffAt hw_cd.contDiffAt 1 1
    have hF : ParametricSurface.firstFundForm (ruledSurface γ w) p 0 1 = 0 := by
      rw [ParametricSurface.firstFundForm_apply, hXs, hXt]
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]; ring
    have hG : ParametricSurface.firstFundForm (ruledSurface γ w) p 1 1 = 1 := by
      rw [ParametricSurface.firstFundForm_apply, hXt, real_inner_self_eq_norm_sq]
      exact (congrArg (· ^ 2) (hw_norm (p 0))).trans (one_pow 2)
    have hE : ParametricSurface.firstFundForm (ruledSurface γ w) p 0 0 =
        (1 + p 1) ^ 2 * c ^ 2 := by
      rw [ParametricSurface.firstFundForm_apply, hXs]
      simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
        Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, mul_zero, add_zero]
      linear_combination ((1 + p 1) ^ 2 * c ^ 2) * Real.cos_sq_add_sin_sq (p 0)
    have hnc : ParametricSurface.normalCross (ruledSurface γ w) p ≠ 0 := by
      intro h0
      have hnorm : ‖ParametricSurface.normalCross (ruledSurface γ w) p‖ ^ 2 = 0 := by
        rw [h0, norm_zero, zero_pow two_ne_zero]
      rw [← ParametricSurface.firstFundForm_det_eq_norm_sq_normalCross, Matrix.det_fin_two,
        ((ParametricSurface.firstFundForm_isSymm _ _).apply 1 0).symm, hE, hF, hG] at hnorm
      have hpos : 0 < (1 + p 1) ^ 2 * c ^ 2 :=
        mul_pos (sq_pos_of_pos (by linarith [hp.2.1])) (sq_pos_of_pos hc_pos)
      linarith
    have hXv : inner ℝ (ruledSurface γ w p) v = (1 + p 1) * s₀ := by
      simp [ruledSurface_def, γ, w, v, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
        Fin.sum_univ_three]
      ring
    have hhalf : ruledSurface γ w p ∈ euclideanHalfSpace v := by
      rw [mem_euclideanHalfSpace_iff, hXv]
      exact mul_pos (by linarith [hp.2.1]) hs₀_pos
    have hdet_ss : det3 (ParametricSurface.paramTangent (ruledSurface γ w) p 0).ofLp
        (ParametricSurface.paramTangent (ruledSurface γ w) p 1).ofLp
        (ParametricSurface.paramSecondDeriv (ruledSurface γ w) p 0 0).ofLp =
        -((1 + p 1) ^ 2 * c ^ 2 * s₀) := by
      rw [hXs, hXt, hXss, det3_apply]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      linear_combination -((1 + p 1) ^ 2 * c ^ 2 * s₀) * Real.cos_sq_add_sin_sq (p 0)
    have hdet_v : det3 (ParametricSurface.paramTangent (ruledSurface γ w) p 0).ofLp
        (ParametricSurface.paramTangent (ruledSurface γ w) p 1).ofLp v.ofLp =
        -((1 + p 1) * c ^ 2) := by
      rw [hXs, hXt, det3_apply]
      simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      linear_combination -((1 + p 1) * c ^ 2) * Real.cos_sq_add_sin_sq (p 0)
    refine ⟨hnc, hhalf, ?_⟩
    dsimp only
    rw [hG, hF, hE, hXtt, WithLp.ofLp_zero, det3_zero_right, hdet_ss, hXv, hdet_v]
    have h1p1_ne : 1 + p 1 ≠ 0 := by linarith [hp.2.1]
    have hs₀_ne : s₀ ≠ 0 := hs₀_pos.ne'
    field_simp [h1p1_ne, hs₀_ne]
    linear_combination -((1 + p 1) ^ 2 * c ^ 2) * hs₀_sq
  have hncyl : ¬ IsCylindricalDirectionOn w (Ioo 0 1) :=
    fun hcyl ↦ hdw_ne (1 / 2) (hcyl (1 / 2) ⟨by norm_num, by norm_num⟩)
  have hnplan : ¬ IsPlanarSurfaceOn (ruledSurface γ w) U := by
    rintro ⟨n, d, hn1, hpl⟩
    have hwn : ∀ s ∈ Ioo (0 : ℝ) 1, inner ℝ (w s) n = 0 := fun s hs ↦ by
      have h1 := hpl (toLp 2 ![s, 1 / 4]) ⟨hs, by norm_num, by norm_num⟩
      have h2 := hpl (toLp 2 ![s, 1 / 2]) ⟨hs, by norm_num, by norm_num⟩
      simp only [ruledSurface_apply, γ, inner_add_left, real_inner_smul_left] at h1 h2
      linarith
    have hdw_n : inner ℝ (deriv w (1 / 2)) n = 0 := by
      have hev : (fun s ↦ inner ℝ (w s) n) =ᶠ[nhds (1 / 2)] 0 :=
        Filter.eventually_of_mem ((isOpen_Ioo (a := (0 : ℝ)) (b := 1)).mem_nhds
          ⟨by norm_num, by norm_num⟩) hwn
      have hd := ((hdw (1 / 2)).inner ℝ (hasDerivAt_const (1 / 2) n)).unique
        ((hasDerivAt_const (1 / 2) (0 : ℝ)).congr_of_eventuallyEq hev)
      rw [(hdw (1 / 2)).deriv]
      simpa using hd
    have hddw_n : inner ℝ (deriv (deriv w) (1 / 2)) n = 0 := by
      have hev : (fun s ↦ inner ℝ (deriv w s) n) =ᶠ[nhds (1 / 2)] 0 := by
        filter_upwards [(isOpen_Ioo (a := (0 : ℝ)) (b := 1)).mem_nhds
          ⟨by norm_num, by norm_num⟩] with s hs
        have hev_s : (fun r ↦ inner ℝ (w r) n) =ᶠ[nhds s] 0 :=
          Filter.eventually_of_mem ((isOpen_Ioo (a := (0 : ℝ)) (b := 1)).mem_nhds hs) hwn
        have hd_s := ((hdw s).inner ℝ (hasDerivAt_const s n)).unique
          ((hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hev_s)
        rw [(hdw s).deriv]
        simpa using hd_s
      have hdw_d := differentiableAt_deriv_of_contDiffOn (isOpen_Ioo (a := (0 : ℝ)) (b := 1))
        (hw_cd.contDiffOn.of_le (by norm_num)) (s := (1 / 2 : ℝ)) ⟨by norm_num, by norm_num⟩
      have hd2 := (hdw_d.hasDerivAt.inner ℝ (hasDerivAt_const (1 / 2) n)).unique
        ((hasDerivAt_const (1 / 2) (0 : ℝ)).congr_of_eventuallyEq hev)
      simpa using hd2
    have hw_half := hwn (1 / 2) ⟨by norm_num, by norm_num⟩
    rw [(hdw (1 / 2)).deriv] at hdw_n
    rw [hddw (1 / 2)] at hddw_n
    simp only [w, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
      Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons] at hw_half hdw_n hddw_n
    have hn2 : n 2 = 0 := by
      have hs0n : s₀ * n 2 = 0 := by linarith [hw_half, hddw_n]
      exact (mul_eq_zero.mp hs0n).resolve_left hs₀_pos.ne'
    rw [hn2, zero_mul, add_zero] at hw_half
    have h00 : Real.cos (1 / 2) * n 0 + Real.sin (1 / 2) * n 1 = 0 := by
      have : c * (Real.cos (1 / 2) * n 0 + Real.sin (1 / 2) * n 1) = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left hc_pos.ne'
    have h01 : -Real.sin (1 / 2) * n 0 + Real.cos (1 / 2) * n 1 = 0 := by
      have : c * (-Real.sin (1 / 2) * n 0 + Real.cos (1 / 2) * n 1) = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left hc_pos.ne'
    have hn01 : n 0 ^ 2 + n 1 ^ 2 = 0 := by
      have hsum : (Real.cos (1 / 2) * n 0 + Real.sin (1 / 2) * n 1) ^ 2 +
          (-Real.sin (1 / 2) * n 0 + Real.cos (1 / 2) * n 1) ^ 2 =
          (Real.cos (1 / 2) ^ 2 + Real.sin (1 / 2) ^ 2) * (n 0 ^ 2 + n 1 ^ 2) := by ring
      rw [Real.cos_sq_add_sin_sq, one_mul, h00, h01] at hsum
      linarith
    have hn0 : n 0 = 0 := by nlinarith [sq_nonneg (n 0), sq_nonneg (n 1)]
    have hn1_c : n 1 = 0 := by nlinarith [sq_nonneg (n 0), sq_nonneg (n 1)]
    have hn_zero : n = 0 := by ext i; fin_cases i <;> assumption
    rw [hn_zero, norm_zero] at hn1
    norm_num at hn1
  exact ⟨hdγ_ne, hw_norm, hP0, hsm, hncyl, hnplan⟩

end Counterexamples

end Papers.arxiv_2308_05499

end
