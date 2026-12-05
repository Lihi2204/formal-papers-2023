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

public import Papers.arxiv_2308_05499.LorentzSurfaces

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Sharp Counterexamples for Null-Director Lorentzian Ruled Surfaces (`α = 0` and `α = -1/4`)

Sharpness counterexamples for Section 4b of Muhittin Evren Aydin and Ayla Erdur Kara,
*"Singular Minimal Ruled Surfaces"* (`arXiv:2308.05499v1`), proved with standard Lean axioms:

- `isAlphaSingularMaximalOn_ruled_reparam`: reparametrization invariance of
  `IsAlphaSingularMaximalOn` under `C²` parameter change `s = φ u`.
- `minimal_unitSpeed_bScroll_zero`: $\alpha = 0$ unit-speed B-scroll.
- `polynomial_bScroll_neg_quarter`: $\alpha = -1/4$ polynomial B-scroll.
- `unitSpeed_bScroll_neg_quarter`: $\alpha = -1/4$ unit-speed B-scroll via arc-length
  inversion (`HasStrictDerivAt.to_localInverse`).
-/

public section

open Function Matrix Set
open scoped ContDiff Matrix Topology

noncomputable section

namespace Papers.arxiv_2308_05499

local notation "𝕃³" => (Fin 3 → ℝ)

private lemma deriv_diff_of_contDiff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {I : Set ℝ} (hI : IsOpen I) (hf : ContDiffOn ℝ 2 f I) {s : ℝ} (hs : s ∈ I) :
    DifferentiableAt ℝ (deriv f) s :=
  ((hf.contDiffAt (hI.mem_nhds hs)).derivWithin (by norm_num)).differentiableAt one_ne_zero

private lemma lorentzInner_std_v (q : 𝕃³) : lorentzInner q ![0, 0, -1] = q 2 := by
  simp [lorentzInner_apply]

private lemma not_cylindrical_std {w : ℝ → 𝕃³} {I : Set ℝ} (hI : I.Nonempty)
    (hw : ∀ s ∈ I, deriv w s ≠ 0) : ¬ IsLorentzCylindricalOn w I := by
  intro hcyl; obtain ⟨s, hs⟩ := hI; exact hw s hs (hcyl s hs)

private lemma vec3_eq_zero_of_coords {n : 𝕃³} (h0 : n 0 = 0) (h1 : n 1 = 0) (h2 : n 2 = 0) :
    n = 0 := by
  ext i; fin_cases i <;> [exact h0; exact h1; exact h2]

/-- Reparametrization invariance of `IsAlphaSingularMaximalOn` for a `C²` ruled surface under
a regular `C²` parameter change `s = φ u`. -/
theorem isAlphaSingularMaximalOn_ruled_reparam {α : ℝ} {v : 𝕃³} {γ w : ℝ → 𝕃³}
    {φ : ℝ → ℝ} {I' I J : Set ℝ} (hI' : IsOpen I') (hI : IsOpen I)
    (hmap : ∀ u ∈ I', φ u ∈ I) (hφ : ContDiffOn ℝ 2 φ I') (hφ' : ∀ u ∈ I', deriv φ u ≠ 0)
    (hγ : ContDiffOn ℝ 2 γ I) (hw : ContDiffOn ℝ 2 w I)
    (hmax : IsAlphaSingularMaximalOn α v (lorentzRuledSurface γ w) {p | p 0 ∈ I ∧ p 1 ∈ J}) :
    IsAlphaSingularMaximalOn α v (lorentzRuledSurface (γ ∘ φ) (w ∘ φ))
      {p | p 0 ∈ I' ∧ p 1 ∈ J} := by
  let γt := γ ∘ φ
  let wt := w ∘ φ
  let X := lorentzRuledSurface γ w
  let Xt := lorentzRuledSurface γt wt
  have haux := (isAlphaSingularMaximalOn_iff_satisfiesLorentzAuxEqOn α v X
    {p | p 0 ∈ I ∧ p 1 ∈ J}).mp hmax
  refine (isAlphaSingularMaximalOn_iff_satisfiesLorentzAuxEqOn α v Xt
    {p | p 0 ∈ I' ∧ p 1 ∈ J}).mpr ?_
  have h_setup : ∀ p ∈ {p : Fin 2 → ℝ | p 0 ∈ I' ∧ p 1 ∈ J},
      IsSpacelikeSurfaceAt Xt p ∧ Xt p ∈ lorentzHalfSpace v ∧
        (lorentzG Xt p * det3 (PseudoEuclidean.coordPartial 0 Xt p)
            (PseudoEuclidean.coordPartial 1 Xt p) (PseudoEuclidean.secondPartial 0 0 Xt p) -
          2 * lorentzF Xt p * det3 (PseudoEuclidean.coordPartial 0 Xt p)
            (PseudoEuclidean.coordPartial 1 Xt p) (PseudoEuclidean.secondPartial 0 1 Xt p) +
          lorentzE Xt p * det3 (PseudoEuclidean.coordPartial 0 Xt p)
            (PseudoEuclidean.coordPartial 1 Xt p) (PseudoEuclidean.secondPartial 1 1 Xt p) =
          -1 * (2 * α) * (lorentzMetricDisc Xt p / lorentzInner (Xt p) v) *
            det3 (PseudoEuclidean.coordPartial 0 Xt p)
              (PseudoEuclidean.coordPartial 1 Xt p) v) := by
    intro p hp
    let u := p 0; let t := p 1; let s := φ u
    have hu : u ∈ I' := hp.1
    have ht : t ∈ J := hp.2
    have hs : s ∈ I := hmap u hu
    have hφ_cd : ContDiffAt ℝ 2 φ u := hφ.contDiffAt (hI'.mem_nhds hu)
    have hγ_cd : ContDiffAt ℝ 2 γ s := hγ.contDiffAt (hI.mem_nhds hs)
    have hw_cd : ContDiffAt ℝ 2 w s := hw.contDiffAt (hI.mem_nhds hs)
    have hγt_cd : ContDiffAt ℝ 2 γt u := hγ_cd.comp u hφ_cd
    have hwt_cd : ContDiffAt ℝ 2 wt u := hw_cd.comp u hφ_cd
    have hφ_d : DifferentiableAt ℝ φ u := hφ_cd.differentiableAt (by norm_num)
    have hγ_d : DifferentiableAt ℝ γ s := hγ_cd.differentiableAt (by norm_num)
    have hw_d : DifferentiableAt ℝ w s := hw_cd.differentiableAt (by norm_num)
    have hγt_d : DifferentiableAt ℝ γt u := hγt_cd.differentiableAt (by norm_num)
    have hwt_d : DifferentiableAt ℝ wt u := hwt_cd.differentiableAt (by norm_num)
    let c := deriv φ u; let c' := deriv (deriv φ) u
    have hc : c ≠ 0 := hφ' u hu
    have hdγt : deriv γt u = c • deriv γ s := deriv.scomp u hγ_d hφ_d
    have hdwt : deriv wt u = c • deriv w s := deriv.scomp u hw_d hφ_d
    have hddγt : deriv (deriv γt) u = c ^ 2 • deriv (deriv γ) s + c' • deriv γ s := by
      have hev : deriv γt =ᶠ[nhds u] fun r ↦ deriv φ r • deriv γ (φ r) := by
        filter_upwards [hI'.mem_nhds hu, hφ_cd.continuousAt.preimage_mem_nhds (hI.mem_nhds hs)]
          with r hr1 hr2
        exact deriv.scomp r ((hγ.contDiffAt (hI.mem_nhds hr2)).differentiableAt (by norm_num))
          ((hφ.contDiffAt (hI'.mem_nhds hr1)).differentiableAt (by norm_num))
      have hdφ_d := deriv_diff_of_contDiff hI' hφ hu
      have hdγ_d := deriv_diff_of_contDiff hI hγ hs
      have hprod := hdφ_d.hasDerivAt.smul (hdγ_d.hasDerivAt.scomp u hφ_d.hasDerivAt)
      have hprod' : HasDerivAt (fun r ↦ deriv φ r • deriv γ (φ r)) _ u := hprod
      rw [hev.deriv_eq, hprod'.deriv]
      ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply]
      dsimp only [c, c', s]; ring
    have hddwt : deriv (deriv wt) u = c ^ 2 • deriv (deriv w) s + c' • deriv w s := by
      have hev : deriv wt =ᶠ[nhds u] fun r ↦ deriv φ r • deriv w (φ r) := by
        filter_upwards [hI'.mem_nhds hu, hφ_cd.continuousAt.preimage_mem_nhds (hI.mem_nhds hs)]
          with r hr1 hr2
        exact deriv.scomp r ((hw.contDiffAt (hI.mem_nhds hr2)).differentiableAt (by norm_num))
          ((hφ.contDiffAt (hI'.mem_nhds hr1)).differentiableAt (by norm_num))
      have hdφ_d := deriv_diff_of_contDiff hI' hφ hu
      have hdw_d := deriv_diff_of_contDiff hI hw hs
      have hprod := hdφ_d.hasDerivAt.smul (hdw_d.hasDerivAt.scomp u hφ_d.hasDerivAt)
      have hprod' : HasDerivAt (fun r ↦ deriv φ r • deriv w (φ r)) _ u := hprod
      rw [hev.deriv_eq, hprod'.deriv]
      ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply]
      dsimp only [c, c', s]; ring
    have hp_orig : ![s, t] ∈ {p : Fin 2 → ℝ | p 0 ∈ I ∧ p 1 ∈ J} := ⟨hs, ht⟩
    obtain ⟨hsp, hhalf⟩ := haux.1 ![s, t] hp_orig
    have heq := haux.2 ![s, t] hp_orig
    have hXtp : Xt p = X ![s, t] := by
      have hp' : p = ![u, t] := by ext i; fin_cases i <;> rfl
      rw [hp']; rfl
    have hpt0 :
        PseudoEuclidean.coordPartial 0 Xt p = c • PseudoEuclidean.coordPartial 0 X ![s, t] := by
      rw [coordPartial_lorentzRuledSurface hγt_d hwt_d 0,
        coordPartial_lorentzRuledSurface hγ_d hw_d 0]
      simp only [ite_true]
      change deriv γt u + t • deriv wt u = c • (deriv γ s + t • deriv w s)
      rw [hdγt, hdwt, smul_add, smul_smul, smul_smul, mul_comm t c]
    have hpt1 : PseudoEuclidean.coordPartial 1 Xt p = PseudoEuclidean.coordPartial 1 X ![s, t] := by
      rw [coordPartial_lorentzRuledSurface hγt_d hwt_d 1,
        coordPartial_lorentzRuledSurface hγ_d hw_d 1]
      rfl
    have hEt : lorentzE Xt p = c ^ 2 * lorentzE X ![s, t] := by
      rw [lorentzE_def, lorentzE_def, hpt0, lorentzInner_smul_left, lorentzInner_smul_right]; ring
    have hFt : lorentzF Xt p = c * lorentzF X ![s, t] := by
      rw [lorentzF_def, lorentzF_def, hpt0, hpt1, lorentzInner_smul_left]
    have hGt : lorentzG Xt p = lorentzG X ![s, t] := by
      rw [lorentzG_def, lorentzG_def, hpt1]
    have hdisct : lorentzMetricDisc Xt p = c ^ 2 * lorentzMetricDisc X ![s, t] := by
      rw [lorentzMetricDisc_def, lorentzMetricDisc_def, hEt, hFt, hGt]; ring
    have hsp_t : IsSpacelikeSurfaceAt Xt p := by
      rw [isSpacelikeSurfaceAt_iff, hdisct, hEt]
      exact ⟨mul_pos (sq_pos_of_ne_zero hc) hsp.1, mul_pos (sq_pos_of_ne_zero hc) hsp.2⟩
    have hhalf_t : Xt p ∈ lorentzHalfSpace v := by rwa [hXtp]
    refine ⟨hsp_t, hhalf_t, ?_⟩
    have h00t : PseudoEuclidean.secondPartial 0 0 Xt p =
        c ^ 2 • PseudoEuclidean.secondPartial 0 0 X ![s, t] +
          c' • PseudoEuclidean.coordPartial 0 X ![s, t] := by
      rw [secondPartial_lorentzRuledSurface hγt_cd hwt_cd 0 0,
        secondPartial_lorentzRuledSurface hγ_cd hw_cd 0 0,
        coordPartial_lorentzRuledSurface hγ_d hw_d 0]
      simp only [ite_true]
      change deriv (deriv γt) u + t • deriv (deriv wt) u =
        c ^ 2 • (deriv (deriv γ) s + t • deriv (deriv w) s) + c' • (deriv γ s + t • deriv w s)
      rw [hddγt, hddwt]
      ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have h01t : PseudoEuclidean.secondPartial 0 1 Xt p =
        c • PseudoEuclidean.secondPartial 0 1 X ![s, t] := by
      rw [secondPartial_lorentzRuledSurface hγt_cd hwt_cd 0 1,
        secondPartial_lorentzRuledSurface hγ_cd hw_cd 0 1]
      exact hdwt
    have h11t : PseudoEuclidean.secondPartial 1 1 Xt p = 0 :=
      secondPartial_lorentzRuledSurface hγt_cd hwt_cd 1 1
    have h11 : PseudoEuclidean.secondPartial 1 1 X ![s, t] = 0 :=
      secondPartial_lorentzRuledSurface hγ_cd hw_cd 1 1
    rw [hGt, hFt, hEt, hdisct, hXtp, hpt0, hpt1, h00t, h01t, h11t, det3_zero_right,
      det3_smul_left, det3_smul_left, det3_smul_left, det3_add_right, det3_smul_right,
      det3_smul_right, det3_self_outer, mul_zero, add_zero, det3_smul_right]
    rw [h11, det3_zero_right] at heq
    linear_combination c ^ 3 * heq
  exact ⟨fun p hp ↦ ⟨(h_setup p hp).1, (h_setup p hp).2.1⟩, fun p hp ↦ (h_setup p hp).2.2⟩

/-- **Sharp counterexample at $\alpha = 0$**:
For $\gamma(s) = (-\tfrac{1}{2} s^2, -\tfrac{1}{6} s^3 + s, -\tfrac{1}{6} s^3 + 1)$ and
$w(s) = (1, s, s) = s (0, 1, 1) + (1, 0, 0)$ on $U = (0, 1) \times (0, 1)$ with
$\vec{v} = (0, 0, -1)$, $X(s, t) = \gamma(s) + t w(s)$ satisfies
$\langle \gamma', \gamma' \rangle_L = 1$, $\langle \gamma', w \rangle_L = 0$,
$\langle w, w \rangle_L = 1$, $w'(s)$ is lightlike, $X$ is a minimal ($0$-singular maximal)
spacelike surface in $\mathbb{L}^3_+(\vec{v})$, and $X$ is neither cylindrical nor planar. -/
theorem minimal_unitSpeed_bScroll_zero :
    let v : 𝕃³ := ![0, 0, -1]
    let w : ℝ → 𝕃³ := fun s ↦ ![1, s, s]
    let γ : ℝ → 𝕃³ := fun s ↦ ![-(1 / 2 : ℝ) * s ^ 2, -(1 / 6 : ℝ) * s ^ 3 + s,
      -(1 / 6 : ℝ) * s ^ 3 + 1]
    let X := lorentzRuledSurface γ w
    let U : Set (Fin 2 → ℝ) := {p | p 0 ∈ Ioo 0 1 ∧ p 1 ∈ Ioo 0 1}
    IsTimelikeVec3 v ∧
      (∀ s, w s = s • ![0, 1, 1] + ![1, 0, 0]) ∧
      (∀ s, lorentzInner (deriv γ s) (deriv γ s) = 1 ∧
        lorentzInner (deriv γ s) (w s) = 0 ∧
        lorentzInner (w s) (w s) = 1 ∧
        IsLightlikeVec3 (deriv w s)) ∧
      IsAlphaSingularMaximalOn 0 v X U ∧
      ¬ IsLorentzCylindricalOn w (Ioo 0 1) ∧
      ¬ IsLorentzPlanarOn X U := by
  dsimp only
  let v : 𝕃³ := ![0, 0, -1]
  let w : ℝ → 𝕃³ := fun s ↦ ![1, s, s]
  let γ : ℝ → 𝕃³ := fun s ↦ ![-(1 / 2 : ℝ) * s ^ 2, -(1 / 6 : ℝ) * s ^ 3 + s,
    -(1 / 6 : ℝ) * s ^ 3 + 1]
  let X := lorentzRuledSurface γ w
  let U : Set (Fin 2 → ℝ) := {p | p 0 ∈ Ioo 0 1 ∧ p 1 ∈ Ioo 0 1}
  have hw_aff : ∀ s, w s = s • ![0, 1, 1] + ![1, 0, 0] := fun s ↦ by
    ext i; fin_cases i <;> simp [w]
  have hdγ : ∀ s, HasDerivAt γ ![-s, -(1 / 2 : ℝ) * s ^ 2 + 1, -(1 / 2 : ℝ) * s ^ 2] s := fun s ↦ by
    refine hasDerivAt_pi.mpr fun i ↦ ?_; fin_cases i
    · dsimp; exact ((hasDerivAt_pow 2 s).const_mul (-(1 / 2 : ℝ))).congr_deriv (by ring)
    · dsimp
      exact (((hasDerivAt_pow 3 s).const_mul (-(1 / 6 : ℝ))).add (hasDerivAt_id' s)).congr_deriv
        (by ring)
    · dsimp
      exact (((hasDerivAt_pow 3 s).const_mul (-(1 / 6 : ℝ))).add_const 1).congr_deriv (by ring)
  have hdw : ∀ s, HasDerivAt w ![0, 1, 1] s := fun s ↦ by
    refine hasDerivAt_pi.mpr fun i ↦ ?_; fin_cases i
    · exact hasDerivAt_const s 1
    · exact hasDerivAt_id' s
    · exact hasDerivAt_id' s
  have hddγ : ∀ s, deriv (deriv γ) s = ![-1, -s, -s] := fun s ↦ by
    have hfn : deriv γ = fun r ↦ ![-r, -(1 / 2 : ℝ) * r ^ 2 + 1, -(1 / 2 : ℝ) * r ^ 2] :=
      funext fun r ↦ (hdγ r).deriv
    rw [hfn]; refine (hasDerivAt_pi.mpr fun i ↦ ?_).deriv; fin_cases i
    · dsimp; exact (hasDerivAt_id' s).neg
    · dsimp
      exact (((hasDerivAt_pow 2 s).const_mul (-(1 / 2 : ℝ))).add_const 1).congr_deriv (by ring)
    · dsimp; exact ((hasDerivAt_pow 2 s).const_mul (-(1 / 2 : ℝ))).congr_deriv (by ring)
  have hddw : ∀ s, deriv (deriv w) s = 0 := fun s ↦ by
    have hfn : deriv w = fun _ ↦ ![0, 1, 1] := funext fun r ↦ (hdw r).deriv
    rw [hfn, deriv_const]
  have hγ_cd : ContDiff ℝ 2 γ := by
    rw [contDiff_pi]; intro i; fin_cases i
    · dsimp; exact (contDiff_id.pow 2).const_smul (-(1 / 2 : ℝ))
    · dsimp; exact ((contDiff_id.pow 3).const_smul (-(1 / 6 : ℝ))).add contDiff_id
    · dsimp; exact ((contDiff_id.pow 3).const_smul (-(1 / 6 : ℝ))).add contDiff_const
  have hw_cd : ContDiff ℝ 2 w := by
    rw [contDiff_pi]; intro i
    fin_cases i <;> [exact contDiff_const; exact contDiff_id; exact contDiff_id]
  have ha : IsLightlikeVec3 (![0, 1, 1] : 𝕃³) :=
    ⟨by simp [lorentzInner_apply], fun h ↦ by have := congr_fun h 1; norm_num at this⟩
  have hframe : ∀ s, lorentzInner (deriv γ s) (deriv γ s) = 1 ∧ lorentzInner (deriv γ s) (w s) = 0 ∧
      lorentzInner (w s) (w s) = 1 ∧ IsLightlikeVec3 (deriv w s) := fun s ↦ by
    rw [(hdγ s).deriv, (hdw s).deriv]
    refine ⟨?_, ?_, ?_, ha⟩ <;> simp [w, lorentzInner_apply] <;> ring
  have hmax : IsAlphaSingularMaximalOn 0 v X U := by
    refine (isAlphaSingularMaximalOn_iff_satisfiesLorentzAuxEqOn 0 v X U).mpr ⟨fun p hp ↦ ?_,
      fun p _ ↦ ?_⟩
    · have hp' : p = ![p 0, p 1] := by ext i; fin_cases i <;> rfl
      have h0 : p 0 ∈ Ioo (0 : ℝ) 1 := hp.1; have h1 : p 1 ∈ Ioo (0 : ℝ) 1 := hp.2
      have hE : lorentzE X p = 1 + 2 * p 1 := by
        rw [lorentzE_def, coordPartial_lorentzRuledSurface (hdγ (p 0)).differentiableAt
          (hdw (p 0)).differentiableAt 0, (hdγ (p 0)).deriv, (hdw (p 0)).deriv, lorentzInner_apply]
        simp only [ite_true, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
        ring
      have hF : lorentzF X p = 0 := by
        rw [lorentzF_def, coordPartial_lorentzRuledSurface (hdγ (p 0)).differentiableAt
          (hdw (p 0)).differentiableAt 0, coordPartial_lorentzRuledSurface
          (hdγ (p 0)).differentiableAt (hdw (p 0)).differentiableAt 1, (hdγ (p 0)).deriv,
          (hdw (p 0)).deriv, lorentzInner_apply]
        simp [w]; ring
      have hG : lorentzG X p = 1 := by
        rw [lorentzG_def, coordPartial_lorentzRuledSurface (hdγ (p 0)).differentiableAt
          (hdw (p 0)).differentiableAt 1, lorentzInner_apply]
        simp [w]
      have hE_pos : 0 < lorentzE X p := by rw [hE]; linarith [h1.1]
      refine ⟨⟨by rw [lorentzMetricDisc_def, hE, hF, hG]; linarith [hE_pos], hE_pos⟩, ?_⟩
      dsimp only [X]
      rw [mem_lorentzHalfSpace_iff, hp', lorentzRuledSurface_apply, lorentzInner_std_v]
      simp only [γ, w, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      have hcube : p 0 ^ 3 < 1 := by nlinarith [h0.1, h0.2, sq_nonneg (p 0)]
      nlinarith [h0.1, h1.1]
    · have hE : lorentzE X p = 1 + 2 * p 1 := by
        rw [lorentzE_def, coordPartial_lorentzRuledSurface (hdγ (p 0)).differentiableAt
          (hdw (p 0)).differentiableAt 0, (hdγ (p 0)).deriv, (hdw (p 0)).deriv, lorentzInner_apply]
        simp only [ite_true, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
        ring
      have hF : lorentzF X p = 0 := by
        rw [lorentzF_def, coordPartial_lorentzRuledSurface (hdγ (p 0)).differentiableAt
          (hdw (p 0)).differentiableAt 0, coordPartial_lorentzRuledSurface
          (hdγ (p 0)).differentiableAt (hdw (p 0)).differentiableAt 1, (hdγ (p 0)).deriv,
          (hdw (p 0)).deriv, lorentzInner_apply]
        simp [w]; ring
      have hG : lorentzG X p = 1 := by
        rw [lorentzG_def, coordPartial_lorentzRuledSurface (hdγ (p 0)).differentiableAt
          (hdw (p 0)).differentiableAt 1, lorentzInner_apply]
        simp [w]
      have h00 : PseudoEuclidean.secondPartial 0 0 X p = ![-1, -(p 0), -(p 0)] := by
        rw [secondPartial_lorentzRuledSurface hγ_cd.contDiffAt hw_cd.contDiffAt 0 0,
          hddγ (p 0), hddw (p 0), smul_zero, add_zero]
      have h11 : PseudoEuclidean.secondPartial 1 1 X p = 0 :=
        secondPartial_lorentzRuledSurface hγ_cd.contDiffAt hw_cd.contDiffAt 1 1
      rw [hG, hF, hE, h11, det3_zero_right, h00,
        coordPartial_lorentzRuledSurface (hdγ (p 0)).differentiableAt
          (hdw (p 0)).differentiableAt 0,
        coordPartial_lorentzRuledSurface (hdγ (p 0)).differentiableAt
          (hdw (p 0)).differentiableAt 1,
        (hdγ (p 0)).deriv, (hdw (p 0)).deriv, det3_apply]
      simp [w]
  have hncyl : ¬ IsLorentzCylindricalOn w (Ioo 0 1) :=
    not_cylindrical_std ⟨1 / 2, by norm_num, by norm_num⟩ fun s _ h0 ↦ by
      rw [(hdw s).deriv] at h0; exact ha.2 h0
  have hnplan : ¬ IsLorentzPlanarOn X U := by
    rintro ⟨n, c, hn0, hplan⟩
    have hv_pt : ∀ s t, s ∈ Ioo (0 : ℝ) 1 → t ∈ Ioo (0 : ℝ) 1 →
        lorentzInner (γ s + t • w s) n = c := fun s t hs ht ↦ hplan ![s, t] ⟨hs, ht⟩
    have hdiff_t : ∀ s ∈ Ioo (0 : ℝ) 1, lorentzInner (w s) n = 0 := fun s hs ↦ by
      have h1 := hv_pt s (1 / 4) hs (by norm_num)
      have h2 := hv_pt s (1 / 2) hs (by norm_num)
      rw [lorentzInner_add_left, lorentzInner_smul_left] at h1 h2; linarith
    have hn012 : n 0 = 0 ∧ n 1 = n 2 := by
      have hw1 := hdiff_t (1 / 4) (by norm_num)
      have hw2 := hdiff_t (1 / 2) (by norm_num)
      simp only [w, lorentzInner_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hw1 hw2
      constructor <;> linarith
    have hγ_const : ∀ s ∈ Ioo (0 : ℝ) 1, lorentzInner (γ s) n = c := fun s hs ↦ by
      have h1 := hv_pt s (1 / 2) hs (by norm_num)
      rw [lorentzInner_add_left, lorentzInner_smul_left, hdiff_t s hs, mul_zero, add_zero] at h1
      exact h1
    have h1 := hγ_const (1 / 4) (by norm_num)
    have h2 := hγ_const (1 / 2) (by norm_num)
    have h3 := hγ_const (3 / 4) (by norm_num)
    simp only [γ, lorentzInner_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, hn012.2] at h1 h2 h3
    exact hn0 (vec3_eq_zero_of_coords hn012.1 (by linarith) (by linarith))
  exact ⟨by rw [isTimelikeVec3_iff, lorentzInner_apply]; norm_num, hw_aff, hframe, hmax, hncyl,
    hnplan⟩

private lemma eq_zero_of_lorentzInner_eq_zero_of_det3_ne_zero_ex {u₁ u₂ u₃ n : 𝕃³}
    (hdet : det3 u₁ u₂ u₃ ≠ 0)
    (h₁ : lorentzInner u₁ n = 0) (h₂ : lorentzInner u₂ n = 0) (h₃ : lorentzInner u₃ n = 0) :
    n = 0 := by
  let M : Matrix (Fin 3) (Fin 3) ℝ := ![u₁, u₂, u₃]
  let n' : 𝕃³ := ![n 0, n 1, -n 2]
  have hMdet : M.det ≠ 0 := by simpa [M, det3_def] using hdet
  have hmul : M *ᵥ n' = 0 := by
    ext i
    simp only [M, n', Matrix.mulVec, dotProduct, Fin.sum_univ_three, Pi.zero_apply]
    fin_cases i <;> dsimp
    · rw [lorentzInner_apply] at h₁; linarith
    · rw [lorentzInner_apply] at h₂; linarith
    · rw [lorentzInner_apply] at h₃; linarith
  have hn' : n' = 0 := M.eq_zero_of_mulVec_eq_zero hMdet hmul
  exact vec3_eq_zero_of_coords (congr_fun hn' 0) (congr_fun hn' 1)
    (by have h2 := congr_fun hn' 2; dsimp [n'] at h2; linarith)

private lemma not_isLorentzPlanarOn_of_det3_ne_zero_ex {γ w : ℝ → 𝕃³} {I J : Set ℝ}
    {s t₁ t₂ : ℝ} (hI : IsOpen I) (hs : s ∈ I) (ht₁ : t₁ ∈ J) (ht₂ : t₂ ∈ J) (ht12 : t₁ ≠ t₂)
    (hγ : DifferentiableAt ℝ γ s) (hw : DifferentiableAt ℝ w s)
    (hdet : det3 (deriv γ s) (w s) (deriv w s) ≠ 0) :
    ¬ IsLorentzPlanarOn (lorentzRuledSurface γ w) {p | p 0 ∈ I ∧ p 1 ∈ J} := by
  rintro ⟨n, c, hn0, hpl⟩
  have hwn : ∀ r ∈ I, lorentzInner (w r) n = 0 := fun r hr ↦ by
    have h1 := hpl ![r, t₁] ⟨hr, ht₁⟩
    have h2 := hpl ![r, t₂] ⟨hr, ht₂⟩
    simp only [lorentzRuledSurface_apply, lorentzInner_add_left, lorentzInner_smul_left] at h1 h2
    have hsub : (t₁ - t₂) * lorentzInner (w r) n = 0 := by linear_combination h1 - h2
    exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr ht12)
  have hγn : ∀ r ∈ I, lorentzInner (γ r) n = c := fun r hr ↦ by
    have h1 := hpl ![r, t₁] ⟨hr, ht₁⟩
    simp only [lorentzRuledSurface_apply, lorentzInner_add_left, lorentzInner_smul_left,
      hwn r hr, mul_zero, add_zero] at h1
    exact h1
  have hdw_n : lorentzInner (deriv w s) n = 0 := by
    have hev : (fun r ↦ lorentzInner (w r) n) =ᶠ[nhds s] 0 :=
      Filter.eventuallyEq_of_mem (hI.mem_nhds hs) hwn
    have hd := (hasDerivAt_lorentzInner hw.hasDerivAt (hasDerivAt_const s n)).unique
      ((hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hev)
    simpa using hd
  have hdγ_n : lorentzInner (deriv γ s) n = 0 := by
    have hev : (fun r ↦ lorentzInner (γ r) n) =ᶠ[nhds s] fun _ ↦ c :=
      Filter.eventuallyEq_of_mem (hI.mem_nhds hs) hγn
    have hd := (hasDerivAt_lorentzInner hγ.hasDerivAt (hasDerivAt_const s n)).unique
      ((hasDerivAt_const s c).congr_of_eventuallyEq hev)
    simpa using hd
  exact hn0 (eq_zero_of_lorentzInner_eq_zero_of_det3_ne_zero_ex hdet hdγ_n (hwn s hs) hdw_n)

private lemma integral_contDiffOn_two {f : ℝ → ℝ} {I : Set ℝ} {s₀ : ℝ}
    (hI : IsOpen I) (hIp : IsPreconnected I) (hs₀ : s₀ ∈ I) (hf : ContDiffOn ℝ 1 f I) :
    let F : ℝ → ℝ := fun s ↦ ∫ r in s₀..s, f r
    ContDiffOn ℝ 2 F I ∧ ∀ s ∈ I, HasDerivAt F (f s) s := by
  intro F
  have hcont : ContinuousOn f I := hf.continuousOn
  have hd : ∀ s ∈ I, HasDerivAt F (f s) s := fun s hs ↦ by
    have hsub : Set.uIcc s₀ s ⊆ I :=
      (isPreconnected_iff_ordConnected.mp hIp).uIcc_subset hs₀ hs
    have hint : IntervalIntegrable f MeasureTheory.volume s₀ s :=
      (hcont.mono hsub).intervalIntegrable
    have hmeas : StronglyMeasurableAtFilter f (nhds s) MeasureTheory.volume :=
      ContinuousAt.stronglyMeasurableAtFilter hI
        (fun x hx ↦ (hcont x hx).continuousAt (hI.mem_nhds hx)) s hs
    exact intervalIntegral.integral_hasDerivAt_right hint hmeas
      ((hcont s hs).continuousAt (hI.mem_nhds hs))
  have hdiff : DifferentiableOn ℝ F I :=
    fun s hs ↦ (hd s hs).differentiableAt.differentiableWithinAt
  have hderiv_eq : EqOn (deriv F) f I := fun s hs ↦ (hd s hs).deriv
  have hcd_deriv : ContDiffOn ℝ 1 (deriv F) I := hf.congr hderiv_eq
  have h2 : (2 : WithTop ℕ∞) = 1 + 1 := by norm_num
  rw [h2, contDiffOn_succ_iff_deriv_of_isOpen hI]
  exact ⟨⟨hdiff, fun h ↦ absurd h (by norm_num), hcd_deriv⟩, hd⟩

private lemma exists_localInverse_contDiff {f : ℝ → ℝ} {I : Set ℝ} {s₀ : ℝ}
    (hI : IsOpen I) (hs₀ : s₀ ∈ I) (hf : ContDiffOn ℝ 2 f I) (hf' : deriv f s₀ ≠ 0) :
    ∃ I' : Set ℝ, ∃ φ : ℝ → ℝ,
      IsOpen I' ∧ IsPreconnected I' ∧ f s₀ ∈ I' ∧ ContDiffOn ℝ 2 φ I' ∧ φ (f s₀) = s₀ ∧
      ∀ u ∈ I', φ u ∈ I ∧ f (φ u) = u ∧ deriv φ u ≠ 0 ∧ deriv f (φ u) * deriv φ u = 1 := by
  have hf_cd : ContDiffAt ℝ 2 f s₀ := hf.contDiffAt (hI.mem_nhds hs₀)
  have hf_d : DifferentiableAt ℝ f s₀ := hf_cd.differentiableAt (by norm_num)
  let c := deriv f s₀
  let e : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.equivOfInverse
    ((1 : ℝ →L[ℝ] ℝ).smulRight c) ((1 : ℝ →L[ℝ] ℝ).smulRight c⁻¹)
    (fun x ↦ by simp [c, hf']) (fun x ↦ by simp [c, hf'])
  have hfe : HasFDerivAt f (e : ℝ →L[ℝ] ℝ) s₀ := hf_d.hasDerivAt.hasFDerivAt
  let φ := hf_cd.localInverse hfe (by norm_num)
  have hφ0 : φ (f s₀) = s₀ := hf_cd.localInverse_apply_image hfe (by norm_num)
  have hφ_cd0 : ContDiffAt ℝ 2 φ (f s₀) := hf_cd.to_localInverse hfe (by norm_num)
  have h_ev1 : ∀ᶠ u in nhds (f s₀), ContDiffAt ℝ 2 φ u := hφ_cd0.eventually (by norm_num)
  have h_ev2 : ∀ᶠ u in nhds (f s₀), φ u ∈ I :=
    hφ_cd0.continuousAt.preimage_mem_nhds (by rw [hφ0]; exact hI.mem_nhds hs₀)
  have h_ev3 : ∀ᶠ u in nhds (f s₀), f (φ u) = u :=
    (hf_cd.hasStrictFDerivAt hfe (by norm_num)).eventually_right_inverse
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (h_ev1.and (h_ev2.and h_ev3))
  refine ⟨Metric.ball (f s₀) r, φ, Metric.isOpen_ball, (convex_ball (f s₀) r).isPreconnected,
    Metric.mem_ball_self hr, fun u hu ↦ (hball hu).1.contDiffWithinAt, hφ0, fun u hu ↦ ?_⟩
  obtain ⟨hφ_cd_u, hφu_I, hfu⟩ := hball hu
  have h_ev_id : (f ∘ φ) =ᶠ[nhds u] id := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hu] with y hy using (hball hy).2.2
  have hf_d_u : DifferentiableAt ℝ f (φ u) :=
    (hf.contDiffAt (hI.mem_nhds hφu_I)).differentiableAt (by norm_num)
  have hφ_d_u : DifferentiableAt ℝ φ u := hφ_cd_u.differentiableAt (by norm_num)
  have hcomp : deriv (f ∘ φ) u = deriv f (φ u) * deriv φ u :=
    (hf_d_u.hasDerivAt.comp u hφ_d_u.hasDerivAt).deriv
  have h1 : deriv f (φ u) * deriv φ u = 1 := by
    rw [← hcomp, h_ev_id.deriv_eq, deriv_id u]
  exact ⟨hφu_I, hfu, fun h0 ↦ by rw [h0, mul_zero] at h1; norm_num at h1, h1⟩

/-- **Sharp counterexample at $\alpha = -1/4$ (polynomial parametrization)**:
For $\gamma(s) = (-2 s^3, -s^4 + 10 s, -s^4 - 3 s^2 + 10 s)$ and
$w(s) = (1, s, s) = s (0, 1, 1) + (1, 0, 0)$ on $U = (1/2, 1) \times (0, 1)$ with
$\vec{v} = (0, 0, -1)$, $X(s, t) = \gamma(s) + t w(s)$ is spacelike in $\mathbb{L}^3_+(\vec{v})$,
satisfies $\langle \gamma', w \rangle_L = 0$, $\langle w, w \rangle_L = 1$, lightlike $w'$,
is $(-1/4)$-singular maximal (`SatisfiesLorentzAuxEqOn (-1) (-1/2)`), and is neither cylindrical
nor planar. -/
theorem polynomial_bScroll_neg_quarter :
    let v : 𝕃³ := ![0, 0, -1]
    let w : ℝ → 𝕃³ := fun s ↦ ![1, s, s]
    let γ : ℝ → 𝕃³ := fun s ↦ ![-2 * s ^ 3, -s ^ 4 + 10 * s, -s ^ 4 - 3 * s ^ 2 + 10 * s]
    let X := lorentzRuledSurface γ w
    let I : Set ℝ := Ioo (1 / 2 : ℝ) 1
    let U : Set (Fin 2 → ℝ) := {p | p 0 ∈ I ∧ p 1 ∈ Ioo 0 1}
    IsTimelikeVec3 v ∧
      (∀ s ∈ I, 0 < lorentzInner (deriv γ s) (deriv γ s)) ∧
      (∀ s ∈ I, lorentzInner (deriv γ s) (w s) = 0 ∧
        lorentzInner (w s) (w s) = 1 ∧
        IsLightlikeVec3 (deriv w s)) ∧
      IsAlphaSingularMaximalOn (-(1 / 4 : ℝ)) v X U ∧
      SatisfiesLorentzAuxEqOn (-1) (-(1 / 2 : ℝ)) v X U ∧
      ¬ IsLorentzCylindricalOn w I ∧
      ¬ IsLorentzPlanarOn X U := by
  dsimp only
  let v : 𝕃³ := ![0, 0, -1]
  let w : ℝ → 𝕃³ := fun s ↦ ![1, s, s]
  let γ : ℝ → 𝕃³ := fun s ↦ ![-2 * s ^ 3, -s ^ 4 + 10 * s, -s ^ 4 - 3 * s ^ 2 + 10 * s]
  let X := lorentzRuledSurface γ w
  let I : Set ℝ := Ioo (1 / 2 : ℝ) 1
  let U : Set (Fin 2 → ℝ) := {p | p 0 ∈ I ∧ p 1 ∈ Ioo 0 1}
  have hdγ : ∀ s,
      HasDerivAt γ ![-6 * s ^ 2, -4 * s ^ 3 + 10, -4 * s ^ 3 - 6 * s + 10] s := fun s ↦ by
    refine hasDerivAt_pi.mpr fun i ↦ ?_; fin_cases i
    · dsimp; exact ((hasDerivAt_pow 3 s).const_mul (-2)).congr_deriv (by ring)
    · dsimp
      exact (((hasDerivAt_pow 4 s).neg).add ((hasDerivAt_id' s).const_mul 10)).congr_deriv
        (by ring)
    · dsimp
      exact ((((hasDerivAt_pow 4 s).neg).sub ((hasDerivAt_pow 2 s).const_mul 3)).add
        ((hasDerivAt_id' s).const_mul 10)).congr_deriv (by ring)
  have hdw : ∀ s, HasDerivAt w ![0, 1, 1] s := fun s ↦ by
    refine hasDerivAt_pi.mpr fun i ↦ ?_; fin_cases i
    · exact hasDerivAt_const s 1
    · exact hasDerivAt_id' s
    · exact hasDerivAt_id' s
  have hddγ : ∀ s, deriv (deriv γ) s = ![-12 * s, -12 * s ^ 2, -12 * s ^ 2 - 6] := fun s ↦ by
    have hfn : deriv γ =
        fun r ↦ ![-6 * r ^ 2, -4 * r ^ 3 + 10, -4 * r ^ 3 - 6 * r + 10] :=
      funext fun r ↦ (hdγ r).deriv
    rw [hfn]; refine (hasDerivAt_pi.mpr fun i ↦ ?_).deriv; fin_cases i
    · dsimp; exact ((hasDerivAt_pow 2 s).const_mul (-6)).congr_deriv (by ring)
    · dsimp; exact (((hasDerivAt_pow 3 s).const_mul (-4)).add_const 10).congr_deriv (by ring)
    · dsimp
      exact ((((hasDerivAt_pow 3 s).const_mul (-4)).sub
        ((hasDerivAt_id' s).const_mul 6)).add_const 10).congr_deriv (by ring)
  have hddw : ∀ s, deriv (deriv w) s = 0 := fun s ↦ by
    have hfn : deriv w = fun _ ↦ ![0, 1, 1] := funext fun r ↦ (hdw r).deriv
    rw [hfn, deriv_const]
  have hγ_cd : ContDiff ℝ 2 γ := by
    rw [contDiff_pi]; intro i; fin_cases i
    · dsimp; exact contDiff_const.mul (contDiff_id.pow 3)
    · dsimp; exact ((contDiff_id.pow 4).neg).add (contDiff_const.mul contDiff_id)
    · dsimp
      exact (((contDiff_id.pow 4).neg).sub (contDiff_const.mul (contDiff_id.pow 2))).add
        (contDiff_const.mul contDiff_id)
  have hw_cd : ContDiff ℝ 2 w := by
    rw [contDiff_pi]; intro i
    fin_cases i <;> [exact contDiff_const; exact contDiff_id; exact contDiff_id]
  have ha : IsLightlikeVec3 (![0, 1, 1] : 𝕃³) :=
    ⟨by simp [lorentzInner_apply], fun h ↦ by have := congr_fun h 1; norm_num at this⟩
  have hγγ_eq : ∀ s, lorentzInner (deriv γ s) (deriv γ s) =
      12 * (-s ^ 4 - 3 * s ^ 2 + 10 * s) := fun s ↦ by
    rw [(hdγ s).deriv, lorentzInner_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    ring
  have hγγ_pos : ∀ s ∈ I, 0 < lorentzInner (deriv γ s) (deriv γ s) := fun s hs ↦ by
    rw [hγγ_eq s]
    have hs3 : s ^ 3 < 1 := by nlinarith [hs.1, hs.2, sq_nonneg s]
    nlinarith [hs.1, hs.2, hs3]
  have hframe : ∀ s ∈ I, lorentzInner (deriv γ s) (w s) = 0 ∧
      lorentzInner (w s) (w s) = 1 ∧ IsLightlikeVec3 (deriv w s) := fun s _ ↦ by
    rw [(hdγ s).deriv, (hdw s).deriv]
    refine ⟨by simp [w, lorentzInner_apply]; ring, by simp [w, lorentzInner_apply], ha⟩
  have hreg : ∀ p ∈ U, IsSpacelikeSurfaceAt X p ∧ X p ∈ lorentzHalfSpace v := fun p hp ↦ by
    have hs : p 0 ∈ I := hp.1
    have ht : p 1 ∈ Ioo (0 : ℝ) 1 := hp.2
    have hE : lorentzE X p = 12 * (-p 0 ^ 4 - 3 * p 0 ^ 2 + 10 * p 0 + p 0 * p 1) := by
      rw [lorentzE_def, coordPartial_lorentzRuledSurface (hdγ (p 0)).differentiableAt
        (hdw (p 0)).differentiableAt 0, (hdγ (p 0)).deriv, (hdw (p 0)).deriv, lorentzInner_apply]
      simp only [ite_true, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      ring
    have hF : lorentzF X p = 0 := by
      rw [lorentzF_def, coordPartial_lorentzRuledSurface (hdγ (p 0)).differentiableAt
        (hdw (p 0)).differentiableAt 0, coordPartial_lorentzRuledSurface
        (hdγ (p 0)).differentiableAt (hdw (p 0)).differentiableAt 1, (hdγ (p 0)).deriv,
        (hdw (p 0)).deriv, lorentzInner_apply]
      simp [w]; ring
    have hG : lorentzG X p = 1 := by
      rw [lorentzG_def, coordPartial_lorentzRuledSurface (hdγ (p 0)).differentiableAt
        (hdw (p 0)).differentiableAt 1, lorentzInner_apply]
      simp [w]
    have hp' : p = ![p 0, p 1] := by ext i; fin_cases i <;> rfl
    have hXv : lorentzInner (X p) v = -p 0 ^ 4 - 3 * p 0 ^ 2 + 10 * p 0 + p 0 * p 1 := by
      dsimp only [X]
      rw [hp', lorentzRuledSurface_apply, lorentzInner_std_v]
      simp only [γ, w, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      ring
    have hs3 : p 0 ^ 3 < 1 := by nlinarith [hs.1, hs.2, sq_nonneg (p 0)]
    have hXv_pos : 0 < lorentzInner (X p) v := by
      rw [hXv]; nlinarith [hs.1, hs.2, ht.1, hs3]
    have hE_pos : 0 < lorentzE X p := by rw [hE, ← hXv]; linarith
    refine ⟨⟨by rw [lorentzMetricDisc_def, hE, hF, hG]; linarith, hE_pos⟩, ?_⟩
    rwa [mem_lorentzHalfSpace_iff]
  have haux : SatisfiesLorentzAuxEqOn (-1) (-(1 / 2 : ℝ)) v X U := fun p hp ↦ by
    have hXv_pos : 0 < lorentzInner (X p) v := (mem_lorentzHalfSpace_iff v _).mp (hreg p hp).2
    have hE : lorentzE X p = 12 * (-p 0 ^ 4 - 3 * p 0 ^ 2 + 10 * p 0 + p 0 * p 1) := by
      rw [lorentzE_def, coordPartial_lorentzRuledSurface (hdγ (p 0)).differentiableAt
        (hdw (p 0)).differentiableAt 0, (hdγ (p 0)).deriv, (hdw (p 0)).deriv, lorentzInner_apply]
      simp only [ite_true, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      ring
    have hF : lorentzF X p = 0 := by
      rw [lorentzF_def, coordPartial_lorentzRuledSurface (hdγ (p 0)).differentiableAt
        (hdw (p 0)).differentiableAt 0, coordPartial_lorentzRuledSurface
        (hdγ (p 0)).differentiableAt (hdw (p 0)).differentiableAt 1, (hdγ (p 0)).deriv,
        (hdw (p 0)).deriv, lorentzInner_apply]
      simp [w]; ring
    have hG : lorentzG X p = 1 := by
      rw [lorentzG_def, coordPartial_lorentzRuledSurface (hdγ (p 0)).differentiableAt
        (hdw (p 0)).differentiableAt 1, lorentzInner_apply]
      simp [w]
    have hp' : p = ![p 0, p 1] := by ext i; fin_cases i <;> rfl
    have hXv : lorentzInner (X p) v = -p 0 ^ 4 - 3 * p 0 ^ 2 + 10 * p 0 + p 0 * p 1 := by
      dsimp only [X]
      rw [hp', lorentzRuledSurface_apply, lorentzInner_std_v]
      simp only [γ, w, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      ring
    have hdisc_div : lorentzMetricDisc X p / lorentzInner (X p) v = 12 := by
      have hnum : lorentzMetricDisc X p = 12 * lorentzInner (X p) v := by
        rw [lorentzMetricDisc_def, hE, hF, hG, hXv]; ring
      rw [hnum, mul_div_cancel_right₀ _ hXv_pos.ne']
    have h00 : PseudoEuclidean.secondPartial 0 0 X p =
        ![-12 * p 0, -12 * p 0 ^ 2, -12 * p 0 ^ 2 - 6] := by
      rw [secondPartial_lorentzRuledSurface hγ_cd.contDiffAt hw_cd.contDiffAt 0 0,
        hddγ (p 0), hddw (p 0), smul_zero, add_zero]
    have h11 : PseudoEuclidean.secondPartial 1 1 X p = 0 :=
      secondPartial_lorentzRuledSurface hγ_cd.contDiffAt hw_cd.contDiffAt 1 1
    rw [hG, hF, h11, det3_zero_right, hdisc_div, h00,
      coordPartial_lorentzRuledSurface (hdγ (p 0)).differentiableAt
        (hdw (p 0)).differentiableAt 0,
      coordPartial_lorentzRuledSurface (hdγ (p 0)).differentiableAt
        (hdw (p 0)).differentiableAt 1,
      (hdγ (p 0)).deriv, (hdw (p 0)).deriv]
    simp only [mul_zero, zero_mul, sub_zero, add_zero, one_mul, det3_apply, ite_true]
    simp [w, v]; ring
  have hmax : IsAlphaSingularMaximalOn (-(1 / 4 : ℝ)) v X U := by
    refine (isAlphaSingularMaximalOn_iff_satisfiesLorentzAuxEqOn (-(1 / 4 : ℝ)) v X U).mpr
      ⟨hreg, ?_⟩
    have h2 : (2 * (-(1 / 4 : ℝ))) = -(1 / 2 : ℝ) := by norm_num
    rw [h2]; exact haux
  have hncyl : ¬ IsLorentzCylindricalOn w I :=
    not_cylindrical_std ⟨3 / 4, by norm_num, by norm_num⟩ fun s _ h0 ↦ by
      rw [(hdw s).deriv] at h0; exact ha.2 h0
  have hnplan : ¬ IsLorentzPlanarOn X U := by
    refine not_isLorentzPlanarOn_of_det3_ne_zero_ex isOpen_Ioo (s := (3 / 4 : ℝ)) (t₁ := 1 / 4)
      (t₂ := 1 / 2) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
      ⟨by norm_num, by norm_num⟩ (by norm_num) (hdγ _).differentiableAt (hdw _).differentiableAt
      ?_
    rw [(hdγ _).deriv, (hdw _).deriv, det3_apply]
    simp [w]; norm_num
  exact ⟨by rw [isTimelikeVec3_iff, lorentzInner_apply]; norm_num, hγγ_pos, hframe, hmax, haux,
    hncyl, hnplan⟩

/-- **Sharp counterexample at $\alpha = -1/4$ (unit-speed parametrization)**:
Arc-length reparametrization of `polynomial_bScroll_neg_quarter` via
`ContDiffAt.to_localInverse` yields a $C^2$ unit-speed spacelike B-scroll
$X_t(u, t) = \gamma_t(u) + t w_t(u)$ on an open preconnected neighborhood $I' \times (0, 1)$
with $0 \in I'$ that is $(-1/4)$-singular maximal (`SatisfiesLorentzAuxEqOn (-1) (-1/2)`)
with lightlike $w_t'$, yet neither cylindrical nor planar. -/
theorem unitSpeed_bScroll_neg_quarter :
    let v : 𝕃³ := ![0, 0, -1]
    ∃ I' : Set ℝ, ∃ γt wt : ℝ → 𝕃³,
      IsOpen I' ∧ IsPreconnected I' ∧ (0 : ℝ) ∈ I' ∧
      IsTimelikeVec3 v ∧
      ContDiffOn ℝ 2 γt I' ∧ ContDiffOn ℝ 2 wt I' ∧
      (∀ u ∈ I', lorentzInner (deriv γt u) (deriv γt u) = 1 ∧
        lorentzInner (deriv γt u) (wt u) = 0 ∧
        lorentzInner (wt u) (wt u) = 1 ∧
        IsLightlikeVec3 (deriv wt u)) ∧
      IsAlphaSingularMaximalOn (-(1 / 4 : ℝ)) v (lorentzRuledSurface γt wt)
        {p : Fin 2 → ℝ | p 0 ∈ I' ∧ p 1 ∈ Ioo 0 1} ∧
      ¬ IsLorentzCylindricalOn wt I' ∧
      ¬ IsLorentzPlanarOn (lorentzRuledSurface γt wt)
        {p : Fin 2 → ℝ | p 0 ∈ I' ∧ p 1 ∈ Ioo 0 1} := by
  dsimp only
  let v : 𝕃³ := ![0, 0, -1]
  let w : ℝ → 𝕃³ := fun s ↦ ![1, s, s]
  let γ : ℝ → 𝕃³ := fun s ↦ ![-2 * s ^ 3, -s ^ 4 + 10 * s, -s ^ 4 - 3 * s ^ 2 + 10 * s]
  let I : Set ℝ := Ioo (1 / 2 : ℝ) 1
  obtain ⟨hv, hγγ_pos, hframe, hmax, _, _, _⟩ := polynomial_bScroll_neg_quarter
  have hdγ : ∀ s,
      HasDerivAt γ ![-6 * s ^ 2, -4 * s ^ 3 + 10, -4 * s ^ 3 - 6 * s + 10] s := fun s ↦ by
    refine hasDerivAt_pi.mpr fun i ↦ ?_; fin_cases i
    · dsimp; exact ((hasDerivAt_pow 3 s).const_mul (-2)).congr_deriv (by ring)
    · dsimp
      exact (((hasDerivAt_pow 4 s).neg).add ((hasDerivAt_id' s).const_mul 10)).congr_deriv
        (by ring)
    · dsimp
      exact ((((hasDerivAt_pow 4 s).neg).sub ((hasDerivAt_pow 2 s).const_mul 3)).add
        ((hasDerivAt_id' s).const_mul 10)).congr_deriv (by ring)
  have hdw : ∀ s, HasDerivAt w ![0, 1, 1] s := fun s ↦ by
    refine hasDerivAt_pi.mpr fun i ↦ ?_; fin_cases i
    · exact hasDerivAt_const s 1
    · exact hasDerivAt_id' s
    · exact hasDerivAt_id' s
  have hγ_cd : ContDiff ℝ 2 γ := by
    rw [contDiff_pi]; intro i; fin_cases i
    · dsimp; exact contDiff_const.mul (contDiff_id.pow 3)
    · dsimp; exact ((contDiff_id.pow 4).neg).add (contDiff_const.mul contDiff_id)
    · dsimp
      exact (((contDiff_id.pow 4).neg).sub (contDiff_const.mul (contDiff_id.pow 2))).add
        (contDiff_const.mul contDiff_id)
  have hw_cd : ContDiff ℝ 2 w := by
    rw [contDiff_pi]; intro i
    fin_cases i <;> [exact contDiff_const; exact contDiff_id; exact contDiff_id]
  have hγγ_eq : ∀ s, lorentzInner (deriv γ s) (deriv γ s) =
      12 * (-s ^ 4 - 3 * s ^ 2 + 10 * s) := fun s ↦ by
    rw [(hdγ s).deriv, lorentzInner_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    ring
  let q : ℝ → ℝ := fun r ↦ 12 * (-r ^ 4 - 3 * r ^ 2 + 10 * r)
  let g : ℝ → ℝ := fun r ↦ √(q r)
  have hq_pos : ∀ r ∈ I, 0 < q r := fun r hr ↦ by
    dsimp only [q]; rw [← hγγ_eq r]; exact hγγ_pos r hr
  have hq_cd : ContDiffOn ℝ 1 q I := by
    have hq_all : ContDiff ℝ 1 q :=
      contDiff_const.mul
        ((((contDiff_id.pow 4).neg).sub (contDiff_const.mul (contDiff_id.pow 2))).add
          (contDiff_const.mul contDiff_id))
    exact hq_all.contDiffOn
  have hg_cd : ContDiffOn ℝ 1 g I := hq_cd.sqrt fun r hr ↦ (hq_pos r hr).ne'
  let L : ℝ → ℝ := fun s ↦ ∫ r in (3 / 4 : ℝ)..s, g r
  have hs0 : (3 / 4 : ℝ) ∈ I := ⟨by norm_num, by norm_num⟩
  obtain ⟨hL_cd, hL_has⟩ := integral_contDiffOn_two isOpen_Ioo isPreconnected_Ioo hs0 hg_cd
  have hL0' : ∫ r in (3 / 4 : ℝ)..(3 / 4 : ℝ), g r = 0 := intervalIntegral.integral_same
  have hL'_ne : deriv L (3 / 4 : ℝ) ≠ 0 := by
    rw [(hL_has (3 / 4 : ℝ) hs0).deriv]
    exact (Real.sqrt_pos.mpr (hq_pos _ hs0)).ne'
  obtain ⟨I', φ, hI'_open, hI'_conn, h0_mem, hφ_cd, hφ0, hφ_prop⟩ :=
    exists_localInverse_contDiff isOpen_Ioo hs0 hL_cd hL'_ne
  rw [hL0'] at h0_mem hφ0
  let γt := γ ∘ φ
  let wt := w ∘ φ
  have hγt_cd : ContDiffOn ℝ 2 γt I' :=
    hγ_cd.contDiffOn.comp hφ_cd (fun u hu ↦ (hφ_prop u hu).1)
  have hwt_cd : ContDiffOn ℝ 2 wt I' :=
    hw_cd.contDiffOn.comp hφ_cd (fun u hu ↦ (hφ_prop u hu).1)
  have hframe_t : ∀ u ∈ I', lorentzInner (deriv γt u) (deriv γt u) = 1 ∧
      lorentzInner (deriv γt u) (wt u) = 0 ∧
      lorentzInner (wt u) (wt u) = 1 ∧
      IsLightlikeVec3 (deriv wt u) := fun u hu ↦ by
    obtain ⟨hφu_I, _, hφ'_ne, hinv⟩ := hφ_prop u hu
    have hφ_d : DifferentiableAt ℝ φ u :=
      (hφ_cd.contDiffAt (hI'_open.mem_nhds hu)).differentiableAt (by norm_num)
    have hdγt : deriv γt u = deriv φ u • deriv γ (φ u) :=
      deriv.scomp u (hdγ (φ u)).differentiableAt hφ_d
    have hdwt : deriv wt u = deriv φ u • deriv w (φ u) :=
      deriv.scomp u (hdw (φ u)).differentiableAt hφ_d
    have hL'_eq : deriv L (φ u) = g (φ u) := (hL_has (φ u) hφu_I).deriv
    have hgsq : g (φ u) ^ 2 = lorentzInner (deriv γ (φ u)) (deriv γ (φ u)) := by
      rw [hγγ_eq (φ u)]; exact Real.sq_sqrt (hq_pos (φ u) hφu_I).le
    obtain ⟨hγw_u, hww_u, hdw_ll⟩ := hframe (φ u) hφu_I
    refine ⟨?_, ?_, hww_u, ?_⟩
    · rw [hdγt, lorentzInner_smul_left, lorentzInner_smul_right, ← mul_assoc, ← sq, ← hgsq]
      rw [hL'_eq] at hinv
      linear_combination (g (φ u) * deriv φ u + 1) * hinv
    · rw [hdγt, lorentzInner_smul_left]
      change deriv φ u * lorentzInner (deriv γ (φ u)) (w (φ u)) = 0
      dsimp only [γ, w] at hγw_u ⊢
      rw [hγw_u, mul_zero]
    · rw [hdwt]
      refine ⟨?_, fun h0 ↦ hdw_ll.2 ((smul_eq_zero_iff_right hφ'_ne).mp h0)⟩
      rw [lorentzInner_smul_left, lorentzInner_smul_right, hdw_ll.1, mul_zero, mul_zero]
  have hmax_t : IsAlphaSingularMaximalOn (-(1 / 4 : ℝ)) v (lorentzRuledSurface γt wt)
      {p : Fin 2 → ℝ | p 0 ∈ I' ∧ p 1 ∈ Ioo 0 1} :=
    isAlphaSingularMaximalOn_ruled_reparam hI'_open isOpen_Ioo (fun u hu ↦ (hφ_prop u hu).1)
      hφ_cd (fun u hu ↦ (hφ_prop u hu).2.2.1) hγ_cd.contDiffOn hw_cd.contDiffOn hmax
  have hncyl_t : ¬ IsLorentzCylindricalOn wt I' :=
    not_cylindrical_std ⟨0, h0_mem⟩ fun u hu h0 ↦ (hframe_t u hu).2.2.2.2 h0
  have hnplan_t : ¬ IsLorentzPlanarOn (lorentzRuledSurface γt wt)
      {p : Fin 2 → ℝ | p 0 ∈ I' ∧ p 1 ∈ Ioo 0 1} := by
    have hγt_d : DifferentiableAt ℝ γt 0 :=
      (hγt_cd.contDiffAt (hI'_open.mem_nhds h0_mem)).differentiableAt (by norm_num)
    have hwt_d : DifferentiableAt ℝ wt 0 :=
      (hwt_cd.contDiffAt (hI'_open.mem_nhds h0_mem)).differentiableAt (by norm_num)
    have hφ_d : DifferentiableAt ℝ φ 0 :=
      (hφ_cd.contDiffAt (hI'_open.mem_nhds h0_mem)).differentiableAt (by norm_num)
    refine not_isLorentzPlanarOn_of_det3_ne_zero_ex hI'_open h0_mem
      (t₁ := 1 / 4) (t₂ := 1 / 2) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
      (by norm_num) hγt_d hwt_d ?_
    have hdγt0 : deriv γt 0 = deriv φ 0 • deriv γ (3 / 4 : ℝ) := by
      simpa [hφ0] using deriv.scomp 0 (hdγ (φ 0)).differentiableAt hφ_d
    have hdwt0 : deriv wt 0 = deriv φ 0 • deriv w (3 / 4 : ℝ) := by
      simpa [hφ0] using deriv.scomp 0 (hdw (φ 0)).differentiableAt hφ_d
    have hwt0 : wt 0 = w (3 / 4 : ℝ) := by simp [wt, hφ0]
    rw [hdγt0, hwt0, hdwt0, det3_smul_left, det3_smul_right]
    have hdet0 : det3 (deriv γ (3 / 4 : ℝ)) (w (3 / 4 : ℝ)) (deriv w (3 / 4 : ℝ)) =
        -(9 / 2 : ℝ) := by
      rw [(hdγ _).deriv, (hdw _).deriv, det3_apply]; simp [w]; norm_num
    rw [hdet0]
    exact mul_ne_zero (hφ_prop 0 h0_mem).2.2.1
      (mul_ne_zero (hφ_prop 0 h0_mem).2.2.1 (by norm_num))
  exact ⟨I', γt, wt, hI'_open, hI'_conn, h0_mem, hv, hγt_cd, hwt_cd, hframe_t, hmax_t, hncyl_t,
    hnplan_t⟩

end Papers.arxiv_2308_05499

end
