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

public import Papers.arxiv_2308_05499.LorentzNull

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Repaired Null-Director Theorem: General Speed and Non-Affine $w'$

Complete nonexistence theorem for non-cylindrical $\alpha$-singular maximal spacelike ruled
surfaces in $\mathbb{L}^3$ with lightlike ruling derivative $w'$ (`arXiv:2308.05499v1`, Section
4b), removing both the unproved unit-speed assumption on $\gamma$ and the
affine-parameter simplification $w'' = 0$ (which cannot be maintained simultaneously with unit
speed), proved with standard Lean axioms:

- `satisfiesLorentzAuxEqOn_spacelike_reparam_shift` and
  `isAlphaSingularMaximalOn_ruled_reparam_shift`: invariance of Eq. (3) and
  `IsAlphaSingularMaximalOn` under `C²` parameter change `s = φ u` and ruling-direction
  striction shift `γt u = γ (φ u) + lam u • w (φ u)`.
- `lorentz_L2_affine_general_speed`: nonexistence for affine null director `w s = s • a + b` with
  arbitrary-speed `C²` directrix `γ` satisfying `⟨γ', w⟩_L = 0`, for every `α₃ ≠ 0` with
  `2 * α₃ + 1 ≠ 0` (`α ≠ 0` and `α ≠ -1/4` in Eq. (2)).
- `lorentz_L2_repaired_aux` and `lorentz_L2_repaired`: full repaired theorem `\label{L-2}` for
  arbitrary `C²` surfaces with `⟨w, w⟩_L = 1` and lightlike `w'` whenever `w' ≠ 0`, showing
  every $\alpha$-singular maximal such surface (`α ≠ 0`, `4 * α + 1 ≠ 0`) is cylindrical.
-/

public section

open Function Matrix Set
open scoped ContDiff Matrix Topology

noncomputable section

namespace Papers.arxiv_2308_05499

local notation "𝕃³" => (Fin 3 → ℝ)

/-! ### 1. Calculus, Determinant, and Reparametrization–Shift Invariance Helpers -/

section Helpers

private lemma deriv_diff_of_contDiff_thm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {I : Set ℝ} (hI : IsOpen I) (hf : ContDiffOn ℝ 2 f I) {s : ℝ} (hs : s ∈ I) :
    DifferentiableAt ℝ (deriv f) s :=
  ((hf.contDiffAt (hI.mem_nhds hs)).derivWithin (by norm_num)).differentiableAt one_ne_zero

private lemma contDiffOn_one_deriv_of_two {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {I : Set ℝ} (hI : IsOpen I) (hf : ContDiffOn ℝ 2 f I) :
    ContDiffOn ℝ 1 (deriv f) I := by
  have h2 : (2 : WithTop ℕ∞) = 1 + 1 := by norm_num
  rw [h2, contDiffOn_succ_iff_deriv_of_isOpen hI] at hf
  exact hf.2.2

private lemma continuousOn_second_deriv_of_two {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} {I : Set ℝ} (hI : IsOpen I) (hf : ContDiffOn ℝ 2 f I) :
    ContinuousOn (deriv (deriv f)) I := by
  have hf1 : ContDiffOn ℝ ((0 : WithTop ℕ∞) + 1) (deriv f) I := by
    simpa using contDiffOn_one_deriv_of_two hI hf
  rw [contDiffOn_succ_iff_deriv_of_isOpen hI] at hf1
  exact hf1.2.2.continuousOn

private lemma isConst_of_deriv_eq_zero_thm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {I : Set ℝ} (hI : IsOpen I) (hIp : IsPreconnected I) (hf : DifferentiableOn ℝ f I)
    (hf' : ∀ s ∈ I, deriv f s = 0) {s₀ s : ℝ} (hs₀ : s₀ ∈ I) (hs : s ∈ I) : f s = f s₀ := by
  refine (isPreconnected_iff_ordConnected.mp hIp).convex.is_const_of_fderivWithin_eq_zero hf
    (fun x hx ↦ ?_) hs hs₀
  rw [fderivWithin_of_isOpen hI hx]
  exact ContinuousLinearMap.ext_ring (by rw [fderiv_eq_smul_deriv, one_smul, hf' x hx]; rfl)

private lemma lightlike_third_ne_zero_thm {v : 𝕃³} (hv : IsLightlikeVec3 v) : v 2 ≠ 0 := by
  intro h0
  have hsq : v 0 ^ 2 + v 1 ^ 2 = 0 := by
    have := hv.1; rw [lorentzInner_apply, h0] at this; linarith
  have hv0 : v 0 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
  have hv1 : v 1 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
  exact hv.2 (by ext i; fin_cases i <;> assumption)

private lemma eq_zero_of_lorentzInner_eq_zero_of_det3_ne_zero_thm {u₁ u₂ u₃ n : 𝕃³}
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
  ext k; fin_cases k <;> dsimp
  · exact congr_fun hn' 0
  · exact congr_fun hn' 1
  · have h2 := congr_fun hn' 2; dsimp [n'] at h2; linarith

private lemma poly3_eq_zero_thm {A₀ A₁ A₂ : ℝ} {J : Set ℝ}
    (hJ : ∃ t₁ t₂ t₃ : ℝ, t₁ ∈ J ∧ t₂ ∈ J ∧ t₃ ∈ J ∧ t₁ ≠ t₂ ∧ t₁ ≠ t₃ ∧ t₂ ≠ t₃)
    (hpoly : ∀ t ∈ J, A₀ + A₁ * t + A₂ * t ^ 2 = 0) : A₀ = 0 ∧ A₁ = 0 ∧ A₂ = 0 := by
  obtain ⟨t₁, t₂, t₃, ht₁, ht₂, ht₃, h12, h13, h23⟩ := hJ
  have p1 := hpoly t₁ ht₁; have p2 := hpoly t₂ ht₂; have p3 := hpoly t₃ ht₃
  have q12 : (t₁ - t₂) * (A₁ + A₂ * (t₁ + t₂)) = 0 := by linear_combination p1 - p2
  have q23 : (t₂ - t₃) * (A₁ + A₂ * (t₂ + t₃)) = 0 := by linear_combination p2 - p3
  have r12 : A₁ + A₂ * (t₁ + t₂) = 0 := (mul_eq_zero.mp q12).resolve_left (sub_ne_zero.mpr h12)
  have r23 : A₁ + A₂ * (t₂ + t₃) = 0 := (mul_eq_zero.mp q23).resolve_left (sub_ne_zero.mpr h23)
  have hdiff : (t₁ - t₃) * A₂ = 0 := by linear_combination r12 - r23
  have hA2 : A₂ = 0 := (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr h13)
  have hA1 : A₁ = 0 := by linear_combination r12 - (t₁ + t₂) * hA2
  have hA0 : A₀ = 0 := by linear_combination p1 - t₁ * hA1 - t₁ ^ 2 * hA2
  exact ⟨hA0, hA1, hA2⟩

private lemma three_distinct_of_isOpen_nonempty {J : Set ℝ} (hJ : IsOpen J) (hJne : J.Nonempty) :
    ∃ t₁ t₂ t₃ : ℝ, t₁ ∈ J ∧ t₂ ∈ J ∧ t₃ ∈ J ∧ t₁ ≠ t₂ ∧ t₁ ≠ t₃ ∧ t₂ ≠ t₃ := by
  obtain ⟨a, ha⟩ := hJne
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hJ a ha
  have hmem : ∀ c : ℝ, |c| < r → a + c ∈ J := fun c hc ↦
    hball (by simpa [Metric.mem_ball, Real.dist_eq] using hc)
  refine ⟨a, a + r / 4, a + r / 2, ha,
    hmem (r / 4) (by rw [abs_of_pos (by linarith)]; linarith),
    hmem (r / 2) (by rw [abs_of_pos (by linarith)]; linarith), ?_, ?_, ?_⟩ <;>
    intro h <;> linarith

private lemma integral_contDiffOn_two_thm {f : ℝ → ℝ} {I : Set ℝ} {s₀ : ℝ}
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

private lemma exists_localInverse_contDiff_thm {f : ℝ → ℝ} {I : Set ℝ} {s₀ : ℝ}
    (hI : IsOpen I) (hs₀ : s₀ ∈ I) (hf : ContDiffOn ℝ 2 f I) (hf' : deriv f s₀ ≠ 0) :
    ∃ I' : Set ℝ, ∃ φ : ℝ → ℝ,
      IsOpen I' ∧ IsPreconnected I' ∧ f s₀ ∈ I' ∧ ContDiffOn ℝ 2 φ I' ∧ φ (f s₀) = s₀ ∧
      ∀ u ∈ I', φ u ∈ I ∧ f (φ u) = u ∧ deriv φ u ≠ 0 := by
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
  exact ⟨hφu_I, hfu, fun h0 ↦ by rw [h0, mul_zero] at h1; norm_num at h1⟩

/-- Combined reparametrization and ruling-direction shift invariance for spacelike auxiliary Eq. (3)
surfaces: if `X(s, t) = γ(s) + t w(s)` is spacelike in `𝕃³_+(v)` and satisfies Eq. (3) on
`I × J`, then `Xt(u, t) = γ(φ u) + λ(u) w(φ u) + t w(φ u)` is spacelike in `𝕃³_+(v)` and
satisfies Eq. (3) on `I' × J'` whenever `(φ u, t + λ u) ∈ I × J`. -/
theorem satisfiesLorentzAuxEqOn_spacelike_reparam_shift {α₃ : ℝ} {v : 𝕃³} {γ w : ℝ → 𝕃³}
    {φ lam : ℝ → ℝ} {I' I J' J : Set ℝ} (hI' : IsOpen I') (hI : IsOpen I)
    (hmap : ∀ u ∈ I', φ u ∈ I) (hJmap : ∀ u ∈ I', ∀ t ∈ J', t + lam u ∈ J)
    (hφ : ContDiffOn ℝ 2 φ I') (hφ' : ∀ u ∈ I', deriv φ u ≠ 0)
    (hlam : ContDiffOn ℝ 2 lam I') (hγ : ContDiffOn ℝ 2 γ I) (hw : ContDiffOn ℝ 2 w I)
    (hreg : ∀ p : Fin 2 → ℝ, p 0 ∈ I → p 1 ∈ J →
      IsSpacelikeSurfaceAt (lorentzRuledSurface γ w) p ∧
        lorentzRuledSurface γ w p ∈ lorentzHalfSpace v)
    (haux : SatisfiesLorentzAuxEqOn (-1) α₃ v (lorentzRuledSurface γ w)
      {p : Fin 2 → ℝ | p 0 ∈ I ∧ p 1 ∈ J}) :
    let γt : ℝ → 𝕃³ := fun u ↦ γ (φ u) + lam u • w (φ u)
    let wt : ℝ → 𝕃³ := w ∘ φ
    (∀ p : Fin 2 → ℝ, p 0 ∈ I' → p 1 ∈ J' →
      IsSpacelikeSurfaceAt (lorentzRuledSurface γt wt) p ∧
        lorentzRuledSurface γt wt p ∈ lorentzHalfSpace v) ∧
      SatisfiesLorentzAuxEqOn (-1) α₃ v (lorentzRuledSurface γt wt)
        {p : Fin 2 → ℝ | p 0 ∈ I' ∧ p 1 ∈ J'} := by
  dsimp only
  let γt : ℝ → 𝕃³ := fun u ↦ γ (φ u) + lam u • w (φ u)
  let wt : ℝ → 𝕃³ := w ∘ φ
  let X := lorentzRuledSurface γ w
  let Xt := lorentzRuledSurface γt wt
  have hsetup : ∀ p : Fin 2 → ℝ, p 0 ∈ I' → p 1 ∈ J' →
      IsSpacelikeSurfaceAt Xt p ∧ Xt p ∈ lorentzHalfSpace v ∧
        (lorentzG Xt p * det3 (PseudoEuclidean.coordPartial 0 Xt p)
            (PseudoEuclidean.coordPartial 1 Xt p) (PseudoEuclidean.secondPartial 0 0 Xt p) -
          2 * lorentzF Xt p * det3 (PseudoEuclidean.coordPartial 0 Xt p)
            (PseudoEuclidean.coordPartial 1 Xt p) (PseudoEuclidean.secondPartial 0 1 Xt p) +
          lorentzE Xt p * det3 (PseudoEuclidean.coordPartial 0 Xt p)
            (PseudoEuclidean.coordPartial 1 Xt p) (PseudoEuclidean.secondPartial 1 1 Xt p) =
          -1 * α₃ * (lorentzMetricDisc Xt p / lorentzInner (Xt p) v) *
            det3 (PseudoEuclidean.coordPartial 0 Xt p)
              (PseudoEuclidean.coordPartial 1 Xt p) v) := by
    intro p hu ht
    let u := p 0; let t := p 1; let s := φ u; let t' := t + lam u
    have hs : s ∈ I := hmap u hu
    have ht' : t' ∈ J := hJmap u hu t ht
    have hφ_cd : ContDiffAt ℝ 2 φ u := hφ.contDiffAt (hI'.mem_nhds hu)
    have hlam_cd : ContDiffAt ℝ 2 lam u := hlam.contDiffAt (hI'.mem_nhds hu)
    have hγ_cd : ContDiffAt ℝ 2 γ s := hγ.contDiffAt (hI.mem_nhds hs)
    have hw_cd : ContDiffAt ℝ 2 w s := hw.contDiffAt (hI.mem_nhds hs)
    have hwt_cd : ContDiffAt ℝ 2 wt u := hw_cd.comp u hφ_cd
    have hγt_cd : ContDiffAt ℝ 2 γt u := (hγ_cd.comp u hφ_cd).add (hlam_cd.smul hwt_cd)
    have hφ_d : DifferentiableAt ℝ φ u := hφ_cd.differentiableAt (by norm_num)
    have hlam_d : DifferentiableAt ℝ lam u := hlam_cd.differentiableAt (by norm_num)
    have hγ_d : DifferentiableAt ℝ γ s := hγ_cd.differentiableAt (by norm_num)
    have hw_d : DifferentiableAt ℝ w s := hw_cd.differentiableAt (by norm_num)
    have hwt_d : DifferentiableAt ℝ wt u := hwt_cd.differentiableAt (by norm_num)
    have hγt_d : DifferentiableAt ℝ γt u := hγt_cd.differentiableAt (by norm_num)
    let c := deriv φ u; let c' := deriv (deriv φ) u
    let l' := deriv lam u; let l'' := deriv (deriv lam) u
    have hc : c ≠ 0 := hφ' u hu
    have hdwt : deriv wt u = c • deriv w s := deriv.scomp u hw_d hφ_d
    have hdγφ : deriv (γ ∘ φ) u = c • deriv γ s := deriv.scomp u hγ_d hφ_d
    have hdγt : deriv γt u = c • deriv γ s + l' • w s + (lam u * c) • deriv w s := by
      have h1 := (hγ_d.hasDerivAt.scomp u hφ_d.hasDerivAt).add
        (hlam_d.hasDerivAt.smul (hw_d.hasDerivAt.scomp u hφ_d.hasDerivAt))
      change deriv ((γ ∘ φ) + lam • wt) u = _
      rw [h1.deriv]
      ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply]
      dsimp only [c, l', s]; ring
    have hddwt : deriv (deriv wt) u = c ^ 2 • deriv (deriv w) s + c' • deriv w s := by
      have hev : deriv wt =ᶠ[nhds u] fun r ↦ deriv φ r • deriv w (φ r) := by
        filter_upwards [hI'.mem_nhds hu, hφ_cd.continuousAt.preimage_mem_nhds (hI.mem_nhds hs)]
          with r hr1 hr2
        exact deriv.scomp r ((hw.contDiffAt (hI.mem_nhds hr2)).differentiableAt (by norm_num))
          ((hφ.contDiffAt (hI'.mem_nhds hr1)).differentiableAt (by norm_num))
      have hdφ_d := deriv_diff_of_contDiff_thm hI' hφ hu
      have hdw_d := deriv_diff_of_contDiff_thm hI hw hs
      have hprod := hdφ_d.hasDerivAt.smul (hdw_d.hasDerivAt.scomp u hφ_d.hasDerivAt)
      have hprod' : HasDerivAt (fun r ↦ deriv φ r • deriv w (φ r)) _ u := hprod
      rw [hev.deriv_eq, hprod'.deriv]
      ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply]
      dsimp only [c, c', s]; ring
    have hddγφ : deriv (deriv (γ ∘ φ)) u = c ^ 2 • deriv (deriv γ) s + c' • deriv γ s := by
      have hev : deriv (γ ∘ φ) =ᶠ[nhds u] fun r ↦ deriv φ r • deriv γ (φ r) := by
        filter_upwards [hI'.mem_nhds hu, hφ_cd.continuousAt.preimage_mem_nhds (hI.mem_nhds hs)]
          with r hr1 hr2
        exact deriv.scomp r ((hγ.contDiffAt (hI.mem_nhds hr2)).differentiableAt (by norm_num))
          ((hφ.contDiffAt (hI'.mem_nhds hr1)).differentiableAt (by norm_num))
      have hdφ_d := deriv_diff_of_contDiff_thm hI' hφ hu
      have hdγ_d := deriv_diff_of_contDiff_thm hI hγ hs
      have hprod := hdφ_d.hasDerivAt.smul (hdγ_d.hasDerivAt.scomp u hφ_d.hasDerivAt)
      have hprod' : HasDerivAt (fun r ↦ deriv φ r • deriv γ (φ r)) _ u := hprod
      rw [hev.deriv_eq, hprod'.deriv]
      ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply]
      dsimp only [c, c', s]; ring
    have hddγt : deriv (deriv γt) u =
        c ^ 2 • deriv (deriv γ) s + c' • deriv γ s +
          (lam u * c ^ 2) • deriv (deriv w) s +
          (2 * l' * c + lam u * c') • deriv w s + l'' • w s := by
      have hev : deriv γt =ᶠ[nhds u] fun r ↦
          deriv (γ ∘ φ) r + deriv lam r • wt r + lam r • deriv wt r := by
        filter_upwards [hI'.mem_nhds hu, hφ_cd.continuousAt.preimage_mem_nhds (hI.mem_nhds hs)]
          with r hr1 hr2
        have hr_φ : DifferentiableAt ℝ φ r :=
          (hφ.contDiffAt (hI'.mem_nhds hr1)).differentiableAt (by norm_num)
        have hr_lam : DifferentiableAt ℝ lam r :=
          (hlam.contDiffAt (hI'.mem_nhds hr1)).differentiableAt (by norm_num)
        have hr_γ : DifferentiableAt ℝ γ (φ r) :=
          (hγ.contDiffAt (hI.mem_nhds hr2)).differentiableAt (by norm_num)
        have hr_w : DifferentiableAt ℝ w (φ r) :=
          (hw.contDiffAt (hI.mem_nhds hr2)).differentiableAt (by norm_num)
        have hsum := (hr_γ.hasDerivAt.scomp r hr_φ.hasDerivAt).add
          (hr_lam.hasDerivAt.smul (hr_w.hasDerivAt.scomp r hr_φ.hasDerivAt))
        change deriv ((γ ∘ φ) + lam • wt) r = _
        rw [hsum.deriv]
        have hcomp_γ : deriv (γ ∘ φ) r = deriv φ r • deriv γ (φ r) :=
          deriv.scomp r hr_γ hr_φ
        have hcomp_w : deriv wt r = deriv φ r • deriv w (φ r) :=
          deriv.scomp r hr_w hr_φ
        rw [hcomp_γ, hcomp_w]
        ext i
        simp only [wt, Function.comp_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      have hu' : u ∈ I' := hu
      have hddγφ_d : DifferentiableAt ℝ (deriv (γ ∘ φ)) u :=
        deriv_diff_of_contDiff_thm hI' (hγ.comp hφ (fun r hr ↦ hmap r hr)) hu'
      have hddwt_d : DifferentiableAt ℝ (deriv wt) u :=
        deriv_diff_of_contDiff_thm hI' (hw.comp hφ (fun r hr ↦ hmap r hr)) hu'
      have hddlam_d : DifferentiableAt ℝ (deriv lam) u :=
        deriv_diff_of_contDiff_thm hI' hlam hu'
      have hsm1 := hddlam_d.hasDerivAt.smul hwt_d.hasDerivAt
      have hsm2 := hlam_d.hasDerivAt.smul hddwt_d.hasDerivAt
      have htot := (hddγφ_d.hasDerivAt.add hsm1).add hsm2
      have htot' : HasDerivAt (fun r ↦ deriv (γ ∘ φ) r + deriv lam r • wt r +
          lam r • deriv wt r) _ u := htot
      rw [hev.deriv_eq, htot'.deriv, hddγφ, hddwt, hdwt]
      ext i
      simp only [wt, Function.comp_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      dsimp only [c, c', l', l'', s]; ring
    obtain ⟨hsp, hhalf⟩ := hreg ![s, t'] hs ht'
    have heq := haux ![s, t'] ⟨hs, ht'⟩
    have hXtp : Xt p = X ![s, t'] := by
      have hp' : p = ![u, t] := by ext i; fin_cases i <;> rfl
      rw [hp']; change γt u + t • wt u = γ s + t' • w s
      simp only [γt, wt, Function.comp_apply, s, t']
      ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hpt0 : PseudoEuclidean.coordPartial 0 Xt p =
        c • PseudoEuclidean.coordPartial 0 X ![s, t'] +
          l' • PseudoEuclidean.coordPartial 1 X ![s, t'] := by
      rw [coordPartial_lorentzRuledSurface hγt_d hwt_d 0,
        coordPartial_lorentzRuledSurface hγ_d hw_d 0,
        coordPartial_lorentzRuledSurface hγ_d hw_d 1]
      simp only [ite_true]
      change deriv γt u + t • deriv wt u = c • (deriv γ s + t' • deriv w s) + l' • w s
      rw [hdγt, hdwt]
      ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; dsimp only [t']; ring
    have hpt1 : PseudoEuclidean.coordPartial 1 Xt p =
        PseudoEuclidean.coordPartial 1 X ![s, t'] := by
      rw [coordPartial_lorentzRuledSurface hγt_d hwt_d 1,
        coordPartial_lorentzRuledSurface hγ_d hw_d 1]
      rfl
    have hEt : lorentzE Xt p = c ^ 2 * lorentzE X ![s, t'] +
        2 * c * l' * lorentzF X ![s, t'] + l' ^ 2 * lorentzG X ![s, t'] := by
      rw [lorentzE_def, lorentzE_def, lorentzF_def, lorentzG_def, hpt0,
        lorentzInner_add_left, lorentzInner_add_right, lorentzInner_add_right,
        lorentzInner_smul_left, lorentzInner_smul_right, lorentzInner_smul_left,
        lorentzInner_smul_right, lorentzInner_smul_left, lorentzInner_smul_right,
        lorentzInner_smul_left, lorentzInner_smul_right,
        lorentzInner_comm (PseudoEuclidean.coordPartial 1 X ![s, t'])
          (PseudoEuclidean.coordPartial 0 X ![s, t'])]
      ring
    have hFt : lorentzF Xt p = c * lorentzF X ![s, t'] + l' * lorentzG X ![s, t'] := by
      rw [lorentzF_def, lorentzF_def, lorentzG_def, hpt0, hpt1, lorentzInner_add_left,
        lorentzInner_smul_left, lorentzInner_smul_left]
    have hGt : lorentzG Xt p = lorentzG X ![s, t'] := by
      rw [lorentzG_def, lorentzG_def, hpt1]
    have hdisct : lorentzMetricDisc Xt p = c ^ 2 * lorentzMetricDisc X ![s, t'] := by
      rw [lorentzMetricDisc_def, lorentzMetricDisc_def, hEt, hFt, hGt]; ring
    have hG_pos : 0 < lorentzG X ![s, t'] := by
      have hEG : lorentzE X ![s, t'] * lorentzG X ![s, t'] =
          lorentzMetricDisc X ![s, t'] + lorentzF X ![s, t'] ^ 2 := by
        rw [lorentzMetricDisc_def]; ring
      have hpos : 0 < lorentzE X ![s, t'] * lorentzG X ![s, t'] := by
        rw [hEG]; nlinarith [hsp.1, sq_nonneg (lorentzF X ![s, t'])]
      exact pos_of_mul_pos_right hpos hsp.2.le
    have hsp_t : IsSpacelikeSurfaceAt Xt p := by
      rw [isSpacelikeSurfaceAt_iff]
      have hdisc_t : 0 < lorentzMetricDisc Xt p := by
        rw [hdisct]; exact mul_pos (sq_pos_of_ne_zero hc) hsp.1
      have hEG_t : lorentzE Xt p * lorentzG Xt p =
          lorentzMetricDisc Xt p + lorentzF Xt p ^ 2 := by
        rw [lorentzMetricDisc_def]; ring
      have hE_t : 0 < lorentzE Xt p := by
        have hpos : 0 < lorentzE Xt p * lorentzG Xt p := by
          rw [hEG_t]; nlinarith [hdisc_t, sq_nonneg (lorentzF Xt p)]
        rw [hGt] at hpos
        exact pos_of_mul_pos_left hpos hG_pos.le
      exact ⟨hdisc_t, hE_t⟩
    have hhalf_t : Xt p ∈ lorentzHalfSpace v := by rwa [hXtp]
    refine ⟨hsp_t, hhalf_t, ?_⟩
    have h00t : PseudoEuclidean.secondPartial 0 0 Xt p =
        c ^ 2 • PseudoEuclidean.secondPartial 0 0 X ![s, t'] +
          (2 * l' * c) • PseudoEuclidean.secondPartial 0 1 X ![s, t'] +
          c' • PseudoEuclidean.coordPartial 0 X ![s, t'] +
          l'' • PseudoEuclidean.coordPartial 1 X ![s, t'] := by
      rw [secondPartial_lorentzRuledSurface hγt_cd hwt_cd 0 0,
        secondPartial_lorentzRuledSurface hγ_cd hw_cd 0 0,
        secondPartial_lorentzRuledSurface hγ_cd hw_cd 0 1,
        coordPartial_lorentzRuledSurface hγ_d hw_d 0,
        coordPartial_lorentzRuledSurface hγ_d hw_d 1]
      simp only [ite_true]
      change deriv (deriv γt) u + t • deriv (deriv wt) u =
        c ^ 2 • (deriv (deriv γ) s + t' • deriv (deriv w) s) + (2 * l' * c) • deriv w s +
          c' • (deriv γ s + t' • deriv w s) + l'' • w s
      rw [hddγt, hddwt]
      ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; dsimp only [t']; ring
    have h01t : PseudoEuclidean.secondPartial 0 1 Xt p =
        c • PseudoEuclidean.secondPartial 0 1 X ![s, t'] := by
      rw [secondPartial_lorentzRuledSurface hγt_cd hwt_cd 0 1,
        secondPartial_lorentzRuledSurface hγ_cd hw_cd 0 1]
      exact hdwt
    have h11t : PseudoEuclidean.secondPartial 1 1 Xt p = 0 :=
      secondPartial_lorentzRuledSurface hγt_cd hwt_cd 1 1
    have h11 : PseudoEuclidean.secondPartial 1 1 X ![s, t'] = 0 :=
      secondPartial_lorentzRuledSurface hγ_cd hw_cd 1 1
    rw [hGt, hFt, hdisct, hXtp, hpt0, hpt1, h00t, h01t, h11t, det3_zero_right]
    simp only [det3_add_left, det3_smul_left, det3_self_left, det3_self_right, mul_zero,
      add_zero, det3_add_right, det3_smul_right, det3_self_outer]
    rw [h11, det3_zero_right] at heq
    linear_combination c ^ 3 * heq
  exact ⟨fun p hp0 hp1 ↦ ⟨(hsetup p hp0 hp1).1, (hsetup p hp0 hp1).2.1⟩,
    fun p hp ↦ (hsetup p hp.1 hp.2).2.2⟩

/-- Reparametrization and ruling-direction shift invariance of `IsAlphaSingularMaximalOn`. -/
theorem isAlphaSingularMaximalOn_ruled_reparam_shift {α : ℝ} {v : 𝕃³} {γ w : ℝ → 𝕃³}
    {φ lam : ℝ → ℝ} {I' I J' J : Set ℝ} (hI' : IsOpen I') (hI : IsOpen I)
    (hmap : ∀ u ∈ I', φ u ∈ I) (hJmap : ∀ u ∈ I', ∀ t ∈ J', t + lam u ∈ J)
    (hφ : ContDiffOn ℝ 2 φ I') (hφ' : ∀ u ∈ I', deriv φ u ≠ 0)
    (hlam : ContDiffOn ℝ 2 lam I') (hγ : ContDiffOn ℝ 2 γ I) (hw : ContDiffOn ℝ 2 w I)
    (hmax : IsAlphaSingularMaximalOn α v (lorentzRuledSurface γ w)
      {p : Fin 2 → ℝ | p 0 ∈ I ∧ p 1 ∈ J}) :
    IsAlphaSingularMaximalOn α v
      (lorentzRuledSurface (fun u ↦ γ (φ u) + lam u • w (φ u)) (w ∘ φ))
      {p : Fin 2 → ℝ | p 0 ∈ I' ∧ p 1 ∈ J'} := by
  have h0 := (isAlphaSingularMaximalOn_iff_satisfiesLorentzAuxEqOn α v (lorentzRuledSurface γ w)
    {p | p 0 ∈ I ∧ p 1 ∈ J}).mp hmax
  have h1 := satisfiesLorentzAuxEqOn_spacelike_reparam_shift hI' hI hmap hJmap hφ hφ' hlam hγ hw
    (fun p hp0 hp1 ↦ h0.1 p ⟨hp0, hp1⟩) h0.2
  exact (isAlphaSingularMaximalOn_iff_satisfiesLorentzAuxEqOn α v _ _).mpr
    ⟨fun p hp ↦ h1.1 p hp.1 hp.2, h1.2⟩

/-- Local congruence of `IsSpacelikeSurfaceAt`, half-space membership, and Eq. (3) when two `C²`
ruling fields agree on an open interval `I`. -/
theorem satisfiesLorentzAuxEqOn_ruled_congr_w {α₃ : ℝ} {v : 𝕃³} {γ w₁ w₂ : ℝ → 𝕃³}
    {I J : Set ℝ} (hI : IsOpen I) (hγ : ContDiffOn ℝ 2 γ I)
    (hw₁ : ContDiffOn ℝ 2 w₁ I) (hw₂ : ContDiffOn ℝ 2 w₂ I)
    (hweq : ∀ s ∈ I, w₁ s = w₂ s)
    (hreg : ∀ p : Fin 2 → ℝ, p 0 ∈ I → p 1 ∈ J →
      IsSpacelikeSurfaceAt (lorentzRuledSurface γ w₁) p ∧
        lorentzRuledSurface γ w₁ p ∈ lorentzHalfSpace v)
    (haux : SatisfiesLorentzAuxEqOn (-1) α₃ v (lorentzRuledSurface γ w₁)
      {p : Fin 2 → ℝ | p 0 ∈ I ∧ p 1 ∈ J}) :
    (∀ p : Fin 2 → ℝ, p 0 ∈ I → p 1 ∈ J →
      IsSpacelikeSurfaceAt (lorentzRuledSurface γ w₂) p ∧
        lorentzRuledSurface γ w₂ p ∈ lorentzHalfSpace v) ∧
      SatisfiesLorentzAuxEqOn (-1) α₃ v (lorentzRuledSurface γ w₂)
        {p : Fin 2 → ℝ | p 0 ∈ I ∧ p 1 ∈ J} := by
  have hcongr_p : ∀ p : Fin 2 → ℝ, p 0 ∈ I →
      lorentzRuledSurface γ w₁ p = lorentzRuledSurface γ w₂ p ∧
      (∀ i : Fin 2, PseudoEuclidean.coordPartial i (lorentzRuledSurface γ w₁) p =
        PseudoEuclidean.coordPartial i (lorentzRuledSurface γ w₂) p) ∧
      (∀ i j : Fin 2, PseudoEuclidean.secondPartial i j (lorentzRuledSurface γ w₁) p =
        PseudoEuclidean.secondPartial i j (lorentzRuledSurface γ w₂) p) := by
    intro p hp0
    have hev : w₁ =ᶠ[nhds (p 0)] w₂ := Filter.eventuallyEq_of_mem (hI.mem_nhds hp0) hweq
    have hdw_eq : deriv w₁ (p 0) = deriv w₂ (p 0) := hev.deriv_eq
    have hev_d : deriv w₁ =ᶠ[nhds (p 0)] deriv w₂ := by
      filter_upwards [hI.mem_nhds hp0] with r hr
      exact (Filter.eventuallyEq_of_mem (hI.mem_nhds hr) hweq).deriv_eq
    have hddw_eq : deriv (deriv w₁) (p 0) = deriv (deriv w₂) (p 0) := hev_d.deriv_eq
    have hγ_cd : ContDiffAt ℝ 2 γ (p 0) := hγ.contDiffAt (hI.mem_nhds hp0)
    have hw₁_cd : ContDiffAt ℝ 2 w₁ (p 0) := hw₁.contDiffAt (hI.mem_nhds hp0)
    have hw₂_cd : ContDiffAt ℝ 2 w₂ (p 0) := hw₂.contDiffAt (hI.mem_nhds hp0)
    have hγ_d := hγ_cd.differentiableAt (by norm_num)
    have hw₁_d := hw₁_cd.differentiableAt (by norm_num)
    have hw₂_d := hw₂_cd.differentiableAt (by norm_num)
    refine ⟨?_, fun i ↦ ?_, fun i j ↦ ?_⟩
    · rw [lorentzRuledSurface_def, lorentzRuledSurface_def, hweq (p 0) hp0]
    · rw [coordPartial_lorentzRuledSurface hγ_d hw₁_d i,
        coordPartial_lorentzRuledSurface hγ_d hw₂_d i, hweq (p 0) hp0, hdw_eq]
    · rw [secondPartial_lorentzRuledSurface hγ_cd hw₁_cd i j,
        secondPartial_lorentzRuledSurface hγ_cd hw₂_cd i j, hdw_eq, hddw_eq]
  refine ⟨fun p hp0 hp1 ↦ ?_, (satisfiesLorentzAuxEqOn_iff _ _ _ _ _).mpr fun p hp ↦ ?_⟩
  · obtain ⟨hX, hcp, _⟩ := hcongr_p p hp0
    obtain ⟨hsp, hhalf⟩ := hreg p hp0 hp1
    have hE : lorentzE (lorentzRuledSurface γ w₂) p = lorentzE (lorentzRuledSurface γ w₁) p := by
      rw [lorentzE_def, lorentzE_def, hcp 0]
    have hF : lorentzF (lorentzRuledSurface γ w₂) p = lorentzF (lorentzRuledSurface γ w₁) p := by
      rw [lorentzF_def, lorentzF_def, hcp 0, hcp 1]
    have hG : lorentzG (lorentzRuledSurface γ w₂) p = lorentzG (lorentzRuledSurface γ w₁) p := by
      rw [lorentzG_def, lorentzG_def, hcp 1]
    have hdisc : lorentzMetricDisc (lorentzRuledSurface γ w₂) p =
        lorentzMetricDisc (lorentzRuledSurface γ w₁) p := by
      rw [lorentzMetricDisc_def, lorentzMetricDisc_def, hE, hF, hG]
    exact ⟨by rw [isSpacelikeSurfaceAt_iff, hdisc, hE]; exact hsp, by rwa [← hX]⟩
  · obtain ⟨hX, hcp, hsp2⟩ := hcongr_p p hp.1
    have heq := (satisfiesLorentzAuxEqOn_iff _ _ _ _ _).mp haux p hp
    have hE : lorentzE (lorentzRuledSurface γ w₂) p = lorentzE (lorentzRuledSurface γ w₁) p := by
      rw [lorentzE_def, lorentzE_def, hcp 0]
    have hF : lorentzF (lorentzRuledSurface γ w₂) p = lorentzF (lorentzRuledSurface γ w₁) p := by
      rw [lorentzF_def, lorentzF_def, hcp 0, hcp 1]
    have hG : lorentzG (lorentzRuledSurface γ w₂) p = lorentzG (lorentzRuledSurface γ w₁) p := by
      rw [lorentzG_def, lorentzG_def, hcp 1]
    have hdisc : lorentzMetricDisc (lorentzRuledSurface γ w₂) p =
        lorentzMetricDisc (lorentzRuledSurface γ w₁) p := by
      rw [lorentzMetricDisc_def, lorentzMetricDisc_def, hE, hF, hG]
    rw [hG, hF, hE, hdisc, ← hX, ← hcp 0, ← hcp 1, ← hsp2 0 0, ← hsp2 0 1, ← hsp2 1 1]
    exact heq

end Helpers

/-! ### 2. General-Speed Affine Null-Director Nonexistence -/

section AffineGeneralSpeed

/-- **General-speed affine null-director nonexistence (`\label{L-2}` core)**:
For an affine null director $w(s) = s \cdot a + b$ ($\langle a, a \rangle_L = 0$, $a \neq 0$,
$\langle a, b \rangle_L = 0$, $\langle b, b \rangle_L = 1$), any $C^2$ directrix $\gamma$
(not necessarily unit-speed) with $\langle \gamma', w \rangle_L = 0$ on open nonempty $I$,
any $J$ with three distinct points, timelike $\vec{v}$, and $\alpha_3 \neq 0$ with
$2 \alpha_3 + 1 \neq 0$, the ruled surface $X(s, t) = \gamma(s) + t w(s)$ cannot be spacelike
in $\mathbb{L}^3_+(\vec{v})$ and satisfy auxiliary Eq. (3) with
$(\varepsilon, \alpha_3) = (-1, \alpha_3)$ on $I \times J$. -/
theorem lorentz_L2_affine_general_speed {α₃ : ℝ} (hα₃ : α₃ ≠ 0) (hα₃_neg : 2 * α₃ + 1 ≠ 0)
    {v a b : 𝕃³} {γ : ℝ → 𝕃³} {I J : Set ℝ}
    (hv : IsTimelikeVec3 v) (hI : IsOpen I) (hIne : I.Nonempty)
    (hJ : ∃ t₁ t₂ t₃ : ℝ, t₁ ∈ J ∧ t₂ ∈ J ∧ t₃ ∈ J ∧ t₁ ≠ t₂ ∧ t₁ ≠ t₃ ∧ t₂ ≠ t₃)
    (hγ : ContDiffOn ℝ 2 γ I)
    (ha : IsLightlikeVec3 a) (hab : lorentzInner a b = 0) (hbb : lorentzInner b b = 1)
    (hγw : ∀ s ∈ I, lorentzInner (deriv γ s) (s • a + b) = 0) :
    ¬ ((∀ p : Fin 2 → ℝ, p 0 ∈ I → p 1 ∈ J →
          IsSpacelikeSurfaceAt (lorentzRuledSurface γ (fun s ↦ s • a + b)) p ∧
            lorentzRuledSurface γ (fun s ↦ s • a + b) p ∈ lorentzHalfSpace v) ∧
        SatisfiesLorentzAuxEqOn (-1) α₃ v (lorentzRuledSurface γ (fun s ↦ s • a + b))
          {p : Fin 2 → ℝ | p 0 ∈ I ∧ p 1 ∈ J}) := by
  rintro ⟨hreg, haux⟩
  let w : ℝ → 𝕃³ := fun s ↦ s • a + b
  let X := lorentzRuledSurface γ w
  obtain ⟨σ₀, hσ₀, hline⟩ := lorentzCross_affine_null_line ha hab hbb
  have hσ₀_ne : σ₀ ≠ 0 := fun h0 ↦ by rw [h0, zero_pow two_ne_zero] at hσ₀; norm_num at hσ₀
  have hww : ∀ s : ℝ, lorentzInner (w s) (w s) = 1 := fun s ↦ (hline s).1
  have hdw : ∀ s : ℝ, deriv w s = a := fun s ↦ (hline s).2.1
  have hw'' : ∀ s : ℝ, deriv (deriv w) s = 0 := fun s ↦ (hline s).2.2.1
  have hcross_wa : ∀ s : ℝ, lorentzCross (w s) a = -(σ₀ • a) := fun s ↦ (hline s).2.2.2
  have hwa : ∀ s : ℝ, lorentzInner (w s) a = 0 := fun s ↦ by
    rw [lorentzInner_add_left, lorentzInner_smul_left, ha.1, lorentzInner_comm b a, hab,
      mul_zero, add_zero]
  have hw_cd : ContDiffOn ℝ 2 w I := fun _ _ ↦
    ((contDiffAt_id.smul contDiffAt_const).add contDiffAt_const).contDiffWithinAt
  let Q : ℝ → ℝ := fun s ↦ lorentzInner (deriv γ s) a
  let e₀ : ℝ → ℝ := fun s ↦ lorentzInner (deriv γ s) (deriv γ s)
  let g₁ : ℝ → ℝ := fun s ↦ lorentzInner (deriv (deriv γ) s) (deriv γ s)
  let y : ℝ → ℝ := fun s ↦ lorentzInner (w s) v
  let c₁ : ℝ := lorentzInner a v
  let k : ℝ → ℝ := fun s ↦ lorentzInner (γ s) v
  let p : ℝ → ℝ := fun s ↦ lorentzInner (deriv γ s) v
  have hc₁_ne : c₁ ≠ 0 := lorentzInner_ne_zero_of_isLightlike_of_isTimelike ha hv
  have ha2_ne : a 2 ≠ 0 := lightlike_third_ne_zero_thm ha
  have hQ_ne : ∀ s ∈ I, Q s ≠ 0 := fun s hs hQ0 ↦ by
    let μ := deriv γ s 2 / a 2
    let z := deriv γ s - μ • a
    have hz2 : z 2 = 0 := by simp [z, μ, div_mul_cancel₀ _ ha2_ne]
    have hγw_s : lorentzInner (deriv γ s) (w s) = 0 := hγw s hs
    have hQ0' : lorentzInner (deriv γ s) a = 0 := hQ0
    have hzw : lorentzInner z (w s) = 0 := by
      simp only [z, lorentzInner_sub_left, lorentzInner_smul_left, hγw_s,
        lorentzInner_comm a (w s), hwa s, mul_zero, sub_zero]
    have hza : lorentzInner z a = 0 := by
      simp only [z, lorentzInner_sub_left, lorentzInner_smul_left, hQ0', ha.1, mul_zero, sub_zero]
    have hdet2 : w s 0 * a 1 - w s 1 * a 0 ≠ 0 := by
      have hc2 := congr_fun (hcross_wa s) 2
      rw [lorentzCross_apply_two, Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at hc2
      intro h0; rw [h0, neg_zero] at hc2
      exact mul_ne_zero hσ₀_ne ha2_ne (by linarith)
    have hlin0 : z 0 * w s 0 + z 1 * w s 1 = 0 := by
      rw [lorentzInner_apply, hz2, zero_mul, sub_zero] at hzw; exact hzw
    have hlin1 : z 0 * a 0 + z 1 * a 1 = 0 := by
      rw [lorentzInner_apply, hz2, zero_mul, sub_zero] at hza; exact hza
    have hz0 : z 0 = 0 := by
      have h : (w s 0 * a 1 - w s 1 * a 0) * z 0 =
          a 1 * (z 0 * w s 0 + z 1 * w s 1) - w s 1 * (z 0 * a 0 + z 1 * a 1) := by ring
      rw [hlin0, hlin1, mul_zero, mul_zero, sub_zero] at h
      exact (mul_eq_zero.mp h).resolve_left hdet2
    have hz1 : z 1 = 0 := by
      have h : (w s 0 * a 1 - w s 1 * a 0) * z 1 =
          w s 0 * (z 0 * a 0 + z 1 * a 1) - a 0 * (z 0 * w s 0 + z 1 * w s 1) := by ring
      rw [hlin0, hlin1, mul_zero, mul_zero, sub_zero] at h
      exact (mul_eq_zero.mp h).resolve_left hdet2
    have hdγ_eq : deriv γ s = μ • a :=
      sub_eq_zero.mp (by ext i; fin_cases i <;> assumption)
    obtain ⟨t₁, _, _, ht₁, _⟩ := hJ
    have hsp := (hreg ![s, t₁] hs ht₁).1
    have hγ_d := (hγ.contDiffAt (hI.mem_nhds hs)).differentiableAt (by norm_num)
    have hw_d := (hw_cd.contDiffAt (hI.mem_nhds hs)).differentiableAt (by norm_num)
    have hE0 : lorentzE X ![s, t₁] = 0 := by
      rw [lorentzE_def, coordPartial_lorentzRuledSurface (p := ![s, t₁]) hγ_d hw_d 0]
      simp only [ite_true, Matrix.cons_val_zero, Matrix.cons_val_one, hdw s, hdγ_eq]
      rw [← add_smul, lorentzInner_smul_left, lorentzInner_smul_right, ha.1, mul_zero, mul_zero]
    linarith [hsp.2]
  have hdet_waγ : ∀ s ∈ I, det3 (w s) a (deriv γ s) = -(σ₀ * Q s) := fun s _ ↦ by
    rw [← lorentzInner_lorentzCross_eq_det3, hcross_wa s, lorentzInner_neg_left,
      lorentzInner_smul_left, lorentzInner_comm, show lorentzInner (deriv γ s) a = Q s from rfl]
  have hcross_id : ∀ s ∈ I,
      Q s • lorentzCross (deriv γ s) (w s) = σ₀ • (e₀ s • a - Q s • deriv γ s) := fun s hs ↦ by
    let r := Q s • lorentzCross (deriv γ s) (w s) - σ₀ • (e₀ s • a - Q s • deriv γ s)
    have hdet_ne : det3 (w s) a (deriv γ s) ≠ 0 := by
      rw [hdet_waγ s hs]; exact neg_ne_zero.mpr (mul_ne_zero hσ₀_ne (hQ_ne s hs))
    have hγw_s : lorentzInner (deriv γ s) (w s) = 0 := hγw s hs
    have hrw : lorentzInner (w s) r = 0 := by
      simp only [r, lorentzInner_sub_right, lorentzInner_smul_right, lorentzInner_comm (w s)
        (lorentzCross (deriv γ s) (w s)), lorentzInner_lorentzCross_right, hwa s,
        lorentzInner_comm (w s) (deriv γ s), hγw_s]
      ring
    have hra : lorentzInner a r = 0 := by
      simp only [r, lorentzInner_sub_right, lorentzInner_smul_right, lorentzInner_comm a
        (lorentzCross (deriv γ s) (w s)), lorentzInner_lorentzCross_eq_det3, ha.1,
        lorentzInner_comm a (deriv γ s), show lorentzInner (deriv γ s) a = Q s from rfl]
      rw [det3_cyclic]
      have hd : det3 (w s) a (deriv γ s) = -(σ₀ * Q s) := hdet_waγ s hs
      rw [hd]; ring
    have hrγ : lorentzInner (deriv γ s) r = 0 := by
      simp only [r, lorentzInner_sub_right, lorentzInner_smul_right, lorentzInner_comm (deriv γ s)
        (lorentzCross (deriv γ s) (w s)), lorentzInner_lorentzCross_left,
        show lorentzInner (deriv γ s) a = Q s from rfl,
        show lorentzInner (deriv γ s) (deriv γ s) = e₀ s from rfl]
      ring
    exact sub_eq_zero.mp (eq_zero_of_lorentzInner_eq_zero_of_det3_ne_zero_thm hdet_ne hrw hra hrγ)
  have hQ_has : ∀ s ∈ I, HasDerivAt Q (lorentzInner (deriv (deriv γ) s) a) s := fun s hs ↦ by
    have hdγ_d := deriv_diff_of_contDiff_thm hI hγ hs
    simpa [Q] using hasDerivAt_lorentzInner hdγ_d.hasDerivAt (hasDerivAt_const s a)
  have he₀_has : ∀ s ∈ I, HasDerivAt e₀ (2 * g₁ s) s := fun s hs ↦ by
    have hdγ_d := deriv_diff_of_contDiff_thm hI hγ hs
    have hd := hasDerivAt_lorentzInner hdγ_d.hasDerivAt hdγ_d.hasDerivAt
    rw [lorentzInner_comm (deriv γ s) (deriv (deriv γ) s)] at hd
    exact hd.congr_deriv (by dsimp [g₁]; ring)
  have hy_has : ∀ s : ℝ, HasDerivAt y c₁ s := fun s ↦ by
    have hwd : HasDerivAt w a s := (((hasDerivAt_id' s).smul_const a).add_const b).congr_deriv
      (by simp)
    simpa [y, c₁] using hasDerivAt_lorentzInner hwd (hasDerivAt_const s v)
  have hk_has : ∀ s ∈ I, HasDerivAt k (p s) s := fun s hs ↦ by
    have hγ_d := (hγ.contDiffAt (hI.mem_nhds hs)).differentiableAt (by norm_num)
    simpa [k, p] using hasDerivAt_lorentzInner hγ_d.hasDerivAt (hasDerivAt_const s v)
  have hcoeffs : ∀ s ∈ I,
      (y s * deriv Q s = -2 * α₃ * Q s * c₁) ∧
      (k s * deriv Q s - y s * g₁ s = -α₃ * e₀ s * c₁ + 2 * α₃ * Q s * p s) ∧
      (g₁ s * (Q s * k s - e₀ s * y s) = α₃ * e₀ s * Q s * p s) ∧
      ((e₀ s * y s - 2 * Q s * k s) * (α₃ * e₀ s * c₁ + g₁ s * y s) = 0) := by
    intro s hs
    have hγ_cd := hγ.contDiffAt (hI.mem_nhds hs)
    have hw_cd_at := hw_cd.contDiffAt (hI.mem_nhds hs)
    have hγ_d := hγ_cd.differentiableAt (by norm_num)
    have hw_d := hw_cd_at.differentiableAt (by norm_num)
    have hQ0 := hQ_ne s hs
    have hpoly : ∀ t ∈ J,
        ((-Q s * g₁ s + e₀ s * deriv Q s) * k s + α₃ * e₀ s * (-Q s * p s + e₀ s * c₁)) +
        ((Q s * deriv Q s) * k s + (-Q s * g₁ s + e₀ s * deriv Q s) * y s +
          α₃ * (e₀ s * Q s * c₁ + 2 * Q s * (-Q s * p s + e₀ s * c₁))) * t +
        (Q s * deriv Q s * y s + 2 * α₃ * Q s ^ 2 * c₁) * t ^ 2 = 0 := fun t ht ↦ by
      have hp0 : PseudoEuclidean.coordPartial 0 X ![s, t] = deriv γ s + t • a := by
        rw [coordPartial_lorentzRuledSurface (p := ![s, t]) hγ_d hw_d 0]
        simp [hdw s]
      have hp1 : PseudoEuclidean.coordPartial 1 X ![s, t] = w s := by
        rw [coordPartial_lorentzRuledSurface (p := ![s, t]) hγ_d hw_d 1]; rfl
      have hss : PseudoEuclidean.secondPartial 0 0 X ![s, t] = deriv (deriv γ) s := by
        simpa [hw'' s] using secondPartial_lorentzRuledSurface (p := ![s, t]) hγ_cd hw_cd_at 0 0
      have h11 : PseudoEuclidean.secondPartial 1 1 X ![s, t] = 0 :=
        secondPartial_lorentzRuledSurface (p := ![s, t]) hγ_cd hw_cd_at 1 1
      have hE : lorentzE X ![s, t] = e₀ s + 2 * Q s * t := by
        rw [lorentzE_def, hp0, lorentzInner_add_left, lorentzInner_add_right,
          lorentzInner_add_right, lorentzInner_smul_left, lorentzInner_smul_right,
          lorentzInner_smul_left, lorentzInner_smul_right, ha.1,
          lorentzInner_comm a (deriv γ s)]
        change e₀ s + t * Q s + (t * Q s + t * (t * 0)) = _
        ring
      have hF : lorentzF X ![s, t] = 0 := by
        rw [lorentzF_def, hp0, hp1, lorentzInner_add_left, lorentzInner_smul_left, hγw s hs,
          lorentzInner_comm a (w s), hwa s, mul_zero, add_zero]
      have hG : lorentzG X ![s, t] = 1 := by rw [lorentzG_def, hp1, hww s]
      have hdisc : lorentzMetricDisc X ![s, t] = e₀ s + 2 * Q s * t := by
        rw [lorentzMetricDisc_def, hE, hF, hG]; ring
      have hnc : Q s • lorentzNormalCross X ![s, t] =
          σ₀ • ((e₀ s + Q s * t) • a - Q s • deriv γ s) := by
        rw [lorentzNormalCross_def, hp0, hp1, lorentzCross_add_left, lorentzCross_smul_left,
          smul_add, hcross_id s hs, lorentzCross_antisymm a (w s), hcross_wa s, neg_neg]
        ext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
      have hdet00 : Q s * det3 (PseudoEuclidean.coordPartial 0 X ![s, t])
            (PseudoEuclidean.coordPartial 1 X ![s, t])
            (PseudoEuclidean.secondPartial 0 0 X ![s, t]) =
          σ₀ * (-Q s * g₁ s + (e₀ s + Q s * t) * deriv Q s) := by
        rw [← lorentzInner_lorentzCross_eq_det3]
        change Q s * lorentzInner (lorentzNormalCross X ![s, t]) _ = _
        rw [← lorentzInner_smul_left, hnc, hss, lorentzInner_smul_left, lorentzInner_sub_left,
          lorentzInner_smul_left, lorentzInner_smul_left,
          lorentzInner_comm a (deriv (deriv γ) s),
          lorentzInner_comm (deriv γ s) (deriv (deriv γ) s), ← (hQ_has s hs).deriv]
        change σ₀ * ((e₀ s + Q s * t) * deriv Q s - Q s * g₁ s) = _
        ring
      have hdetv : Q s * det3 (PseudoEuclidean.coordPartial 0 X ![s, t])
            (PseudoEuclidean.coordPartial 1 X ![s, t]) v =
          σ₀ * (-Q s * p s + (e₀ s + Q s * t) * c₁) := by
        rw [← lorentzInner_lorentzCross_eq_det3]
        change Q s * lorentzInner (lorentzNormalCross X ![s, t]) v = _
        rw [← lorentzInner_smul_left, hnc, lorentzInner_smul_left, lorentzInner_sub_left,
          lorentzInner_smul_left, lorentzInner_smul_left]
        change σ₀ * ((e₀ s + Q s * t) * c₁ - Q s * p s) = _
        ring
      have hXv : lorentzInner (X ![s, t]) v = k s + t * y s := by
        simp only [X, lorentzRuledSurface_apply, lorentzInner_add_left, lorentzInner_smul_left]
        rfl
      have hXv_ne : lorentzInner (X ![s, t]) v ≠ 0 :=
        ((mem_lorentzHalfSpace_iff v _).mp (hreg ![s, t] hs ht).2).ne'
      have heq := haux ![s, t] ⟨hs, ht⟩
      rw [hG, hF, hdisc, h11, det3_zero_right] at heq
      simp only [mul_zero, zero_mul, sub_zero, add_zero, one_mul] at heq
      have hmul := congrArg (fun z ↦ σ₀ * (Q s * lorentzInner (X ![s, t]) v * z)) heq
      have hL : σ₀ * (Q s * lorentzInner (X ![s, t]) v *
            det3 (PseudoEuclidean.coordPartial 0 X ![s, t])
              (PseudoEuclidean.coordPartial 1 X ![s, t])
              (PseudoEuclidean.secondPartial 0 0 X ![s, t])) =
          (k s + t * y s) * (-Q s * g₁ s + (e₀ s + Q s * t) * deriv Q s) := by
        calc σ₀ * (Q s * lorentzInner (X ![s, t]) v * _)
          _ = lorentzInner (X ![s, t]) v * (σ₀ * (Q s * det3 _ _ _)) := by ring
          _ = (k s + t * y s) * (σ₀ ^ 2 * (-Q s * g₁ s + (e₀ s + Q s * t) * deriv Q s)) := by
            rw [hdet00, hXv]; ring
          _ = (k s + t * y s) * (-Q s * g₁ s + (e₀ s + Q s * t) * deriv Q s) := by
            rw [hσ₀, one_mul]
      have hR : σ₀ * (Q s * lorentzInner (X ![s, t]) v *
            (-1 * α₃ * ((e₀ s + 2 * Q s * t) / lorentzInner (X ![s, t]) v) *
              det3 (PseudoEuclidean.coordPartial 0 X ![s, t])
                (PseudoEuclidean.coordPartial 1 X ![s, t]) v)) =
          -(α₃ * (e₀ s + 2 * Q s * t) * (-Q s * p s + (e₀ s + Q s * t) * c₁)) := by
        have hstep : Q s * lorentzInner (X ![s, t]) v *
              (-1 * α₃ * ((e₀ s + 2 * Q s * t) / lorentzInner (X ![s, t]) v) *
                det3 (PseudoEuclidean.coordPartial 0 X ![s, t])
                  (PseudoEuclidean.coordPartial 1 X ![s, t]) v) =
            -(α₃ * (e₀ s + 2 * Q s * t) *
              (Q s * det3 (PseudoEuclidean.coordPartial 0 X ![s, t])
                (PseudoEuclidean.coordPartial 1 X ![s, t]) v)) := by
          field_simp [hXv_ne]
        rw [hstep, hdetv]
        linear_combination -(α₃ * (e₀ s + 2 * Q s * t) * (-Q s * p s + (e₀ s + Q s * t) * c₁)) *
          hσ₀
      rw [hL, hR] at hmul
      linear_combination hmul
    obtain ⟨hA0, hA1, hA2⟩ := poly3_eq_zero_thm hJ hpoly
    have h1 : y s * deriv Q s = -2 * α₃ * Q s * c₁ := by
      have hmul : Q s * (y s * deriv Q s + 2 * α₃ * Q s * c₁) = 0 := by linear_combination hA2
      linarith [(mul_eq_zero.mp hmul).resolve_left hQ0]
    have h2 : k s * deriv Q s - y s * g₁ s = -α₃ * e₀ s * c₁ + 2 * α₃ * Q s * p s := by
      have hmul : Q s * (k s * deriv Q s - y s * g₁ s + α₃ * e₀ s * c₁ - 2 * α₃ * Q s * p s) =
          0 := by linear_combination hA1 - e₀ s * h1
      linarith [(mul_eq_zero.mp hmul).resolve_left hQ0]
    have h3 : g₁ s * (Q s * k s - e₀ s * y s) = α₃ * e₀ s * Q s * p s := by
      linear_combination -hA0 + e₀ s * h2
    have h4 : (e₀ s * y s - 2 * Q s * k s) * (α₃ * e₀ s * c₁ + g₁ s * y s) = 0 := by
      linear_combination -(e₀ s * k s * h1) + e₀ s * y s * h2 - 2 * y s * h3
    exact ⟨h1, h2, h3, h4⟩
  have hnorm_id : ∀ s ∈ I,
      Q s ^ 2 * (lorentzInner v v - y s ^ 2) = c₁ * (2 * Q s * p s - c₁ * e₀ s) := fun s hs ↦ by
    have hQ0 := hQ_ne s hs
    have hdet_ne : det3 (w s) a (deriv γ s) ≠ 0 := by
      rw [hdet_waγ s hs]; exact neg_ne_zero.mpr (mul_ne_zero hσ₀_ne hQ0)
    let u := v - y s • w s
    let z := Q s ^ 2 • u - ((Q s * p s - c₁ * e₀ s) • a + (Q s * c₁) • deriv γ s)
    have hγw_s : lorentzInner (deriv γ s) (w s) = 0 := hγw s hs
    have huw : lorentzInner u (w s) = 0 := by
      simp only [u, lorentzInner_sub_left, lorentzInner_smul_left, hww s,
        show lorentzInner v (w s) = y s from by rw [lorentzInner_comm]]
      ring
    have hua : lorentzInner u a = c₁ := by
      simp only [u, lorentzInner_sub_left, lorentzInner_smul_left, hwa s, mul_zero, sub_zero,
        lorentzInner_comm v a, show lorentzInner a v = c₁ from rfl]
    have huγ : lorentzInner u (deriv γ s) = p s := by
      simp only [u, lorentzInner_sub_left, lorentzInner_smul_left,
        lorentzInner_comm (w s) (deriv γ s), hγw_s, mul_zero, sub_zero,
        lorentzInner_comm v (deriv γ s)]
      rfl
    have hzw : lorentzInner (w s) z = 0 := by
      rw [lorentzInner_comm]
      simp only [z, lorentzInner_sub_left, lorentzInner_add_left, lorentzInner_smul_left,
        huw, lorentzInner_comm a (w s), hwa s, hγw_s, mul_zero, add_zero, sub_zero]
    have hza : lorentzInner a z = 0 := by
      rw [lorentzInner_comm]
      simp only [z, lorentzInner_sub_left, lorentzInner_add_left, lorentzInner_smul_left,
        hua, ha.1, show lorentzInner (deriv γ s) a = Q s from rfl]
      ring
    have hzγ : lorentzInner (deriv γ s) z = 0 := by
      rw [lorentzInner_comm]
      simp only [z, lorentzInner_sub_left, lorentzInner_add_left, lorentzInner_smul_left,
        huγ, lorentzInner_comm a (deriv γ s),
        show lorentzInner (deriv γ s) a = Q s from rfl,
        show lorentzInner (deriv γ s) (deriv γ s) = e₀ s from rfl]
      ring
    have hz0 : Q s ^ 2 • u = (Q s * p s - c₁ * e₀ s) • a + (Q s * c₁) • deriv γ s :=
      sub_eq_zero.mp (eq_zero_of_lorentzInner_eq_zero_of_det3_ne_zero_thm hdet_ne hzw hza hzγ)
    have hsq_eq := congrArg (fun x ↦ lorentzInner x x) hz0
    have hlhs : lorentzInner (Q s ^ 2 • u) (Q s ^ 2 • u) =
        Q s ^ 4 * (lorentzInner v v - y s ^ 2) := by
      simp only [lorentzInner_smul_left, lorentzInner_smul_right, u, lorentzInner_sub_left,
        lorentzInner_sub_right, hww s, lorentzInner_comm (w s) v,
        show lorentzInner v (w s) = y s from by rw [lorentzInner_comm]]
      ring
    have hrhs : lorentzInner ((Q s * p s - c₁ * e₀ s) • a + (Q s * c₁) • deriv γ s)
          ((Q s * p s - c₁ * e₀ s) • a + (Q s * c₁) • deriv γ s) =
        Q s ^ 2 * (c₁ * (2 * Q s * p s - c₁ * e₀ s)) := by
      simp only [lorentzInner_add_left, lorentzInner_add_right, lorentzInner_smul_left,
        lorentzInner_smul_right, ha.1, lorentzInner_comm a (deriv γ s),
        show lorentzInner (deriv γ s) a = Q s from rfl,
        show lorentzInner (deriv γ s) (deriv γ s) = e₀ s from rfl]
      ring
    rw [hlhs, hrhs] at hsq_eq
    have hmul : Q s ^ 2 * (Q s ^ 2 * (lorentzInner v v - y s ^ 2) -
        c₁ * (2 * Q s * p s - c₁ * e₀ s)) = 0 := by linear_combination hsq_eq
    linarith [(mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 2 hQ0)]
  have hys_exists : ∃ s_star ∈ I, y s_star ≠ 0 := by
    obtain ⟨s_init, hs_init⟩ := hIne
    by_cases hy0 : y s_init = 0
    · by_contra hcon
      push Not at hcon
      have hev : y =ᶠ[nhds s_init] fun _ ↦ (0 : ℝ) := by
        filter_upwards [hI.mem_nhds hs_init] with r hr using hcon r hr
      exact hc₁_ne (by rw [← (hy_has s_init).deriv, hev.deriv_eq, deriv_const])
    · exact ⟨s_init, hs_init, hy0⟩
  obtain ⟨s_star, hs_star, hy_star⟩ := hys_exists
  have h_ev_I' : ∀ᶠ s in 𝓝 s_star, s ∈ I ∧ y s ≠ 0 :=
    Filter.Eventually.and (hI.mem_nhds hs_star)
      ((hy_has s_star).continuousAt.eventually_ne hy_star)
  obtain ⟨r₀, hr₀, hr₀_sub⟩ := Metric.mem_nhds_iff.mp h_ev_I'
  let I' : Set ℝ := Metric.ball s_star r₀
  have hI'_open : IsOpen I' := Metric.isOpen_ball
  have hI'_conn : IsPreconnected I' := (convex_ball s_star r₀).isPreconnected
  have hs_star_mem : s_star ∈ I' := Metric.mem_ball_self hr₀
  have hI'_sub : I' ⊆ I := fun s hs ↦ (hr₀_sub hs).1
  have hy_ne : ∀ s ∈ I', y s ≠ 0 := fun s hs ↦ (hr₀_sub hs).2
  have h_no_alpha2 : ∀ (J₀ : Set ℝ) (s₀ : ℝ), IsOpen J₀ → s₀ ∈ J₀ → J₀ ⊆ I' →
      (∀ s ∈ J₀, (2 - α₃) * y s ^ 2 = (1 - α₃) * lorentzInner v v) → False := by
    intro J₀ s₀ hJ₀ hs₀ hJ₀_sub hconst_y
    have hev : (fun r ↦ (2 - α₃) * y r ^ 2) =ᶠ[nhds s₀] fun _ ↦ (1 - α₃) * lorentzInner v v :=
      Filter.eventuallyEq_of_mem (hJ₀.mem_nhds hs₀) hconst_y
    have hd : HasDerivAt (fun r ↦ (2 - α₃) * y r ^ 2) ((2 - α₃) * (2 * y s₀ * c₁)) s₀ :=
      (((hy_has s₀).pow 2).const_mul (2 - α₃)).congr_deriv (by norm_num)
    have hd0 : (2 - α₃) * (2 * y s₀ * c₁) = 0 := by
      have h0 := hd.deriv
      rw [hev.deriv_eq, deriv_const] at h0
      linarith
    have hα₂ : α₃ = 2 := by
      have h2 := (mul_eq_zero.mp hd0).resolve_right
        (mul_ne_zero (mul_ne_zero two_ne_zero (hy_ne s₀ (hJ₀_sub hs₀))) hc₁_ne)
      linarith
    have hvv : lorentzInner v v = 0 := by
      have h := hconst_y s₀ hs₀; rw [hα₂] at h; linarith
    have hv_lt : lorentzInner v v < 0 := hv
    linarith
  by_cases he : ∃ s₁ ∈ I', e₀ s₁ ≠ 0
  · obtain ⟨s₁, hs₁, he₁_ne⟩ := he
    have he₀_cont : ContinuousAt e₀ s₁ := (he₀_has s₁ (hI'_sub hs₁)).continuousAt
    have h_ev_I₁ : ∀ᶠ s in 𝓝 s₁, s ∈ I' ∧ e₀ s ≠ 0 :=
      Filter.Eventually.and (hI'_open.mem_nhds hs₁) (he₀_cont.eventually_ne he₁_ne)
    obtain ⟨r₁, hr₁, hr₁_sub⟩ := Metric.mem_nhds_iff.mp h_ev_I₁
    let I₁ : Set ℝ := Metric.ball s₁ r₁
    have hI₁_open : IsOpen I₁ := Metric.isOpen_ball
    have hs₁_mem : s₁ ∈ I₁ := Metric.mem_ball_self hr₁
    have hI₁_sub : I₁ ⊆ I' := fun s hs ↦ (hr₁_sub hs).1
    have he₀_ne : ∀ s ∈ I₁, e₀ s ≠ 0 := fun s hs ↦ (hr₁_sub hs).2
    let R : ℝ → ℝ := fun s ↦ 2 * Q s * k s - e₀ s * y s
    let F : ℝ → ℝ := fun s ↦ α₃ * e₀ s * c₁ + g₁ s * y s
    have hR_has : ∀ s ∈ I₁, HasDerivAt R
        (2 * deriv Q s * k s + 2 * Q s * p s - 2 * g₁ s * y s - e₀ s * c₁) s := fun s hs ↦ by
      have hsI := hI'_sub (hI₁_sub hs)
      have hd1 := ((hQ_has s hsI).differentiableAt.hasDerivAt.const_mul 2).mul (hk_has s hsI)
      have hd2 := (he₀_has s hsI).mul (hy_has s)
      exact (hd1.sub hd2).congr_deriv (by ring)
    have hg₁_cont : ContinuousOn g₁ I₁ := by
      have hddγ_cont : ContinuousOn (deriv (deriv γ)) I :=
        continuousOn_second_deriv_of_two hI hγ
      have hdγ_cont : ContinuousOn (deriv γ) I :=
        (contDiffOn_one_deriv_of_two hI hγ).continuousOn
      have hcontI : ContinuousOn g₁ I := by
        intro s hs
        have hs1 := (hddγ_cont s hs).continuousAt (hI.mem_nhds hs)
        have hs2 := (hdγ_cont s hs).continuousAt (hI.mem_nhds hs)
        have hsum : ContinuousAt (fun r ↦ deriv (deriv γ) r 0 * deriv γ r 0 +
            deriv (deriv γ) r 1 * deriv γ r 1 - deriv (deriv γ) r 2 * deriv γ r 2) s :=
          (((continuous_apply 0).continuousAt.comp hs1).mul
            ((continuous_apply 0).continuousAt.comp hs2)).add
            (((continuous_apply 1).continuousAt.comp hs1).mul
              ((continuous_apply 1).continuousAt.comp hs2)) |>.sub
            (((continuous_apply 2).continuousAt.comp hs1).mul
              ((continuous_apply 2).continuousAt.comp hs2))
        have heq_fun : g₁ = fun r ↦ deriv (deriv γ) r 0 * deriv γ r 0 +
            deriv (deriv γ) r 1 * deriv γ r 1 - deriv (deriv γ) r 2 * deriv γ r 2 := by
          funext r; simp [g₁, lorentzInner_apply]
        rw [heq_fun]
        exact hsum.continuousWithinAt
      exact hcontI.mono (fun s hs ↦ hI'_sub (hI₁_sub hs))
    have hF_cont : ContinuousOn F I₁ := fun s hs ↦ by
      have hsI := hI'_sub (hI₁_sub hs)
      have he0c := (he₀_has s hsI).continuousAt
      have hyc := (hy_has s).continuousAt
      exact (((continuousAt_const.mul he0c).mul continuousAt_const).add
        ((hg₁_cont s hs).continuousAt (hI₁_open.mem_nhds hs) |>.mul hyc)).continuousWithinAt
    have hR'_id : ∀ s ∈ I₁,
        α₃ * y s * deriv R s = -(2 * α₃ + 1) * (α₃ * c₁ * R s + y s * F s) := fun s hs ↦ by
      obtain ⟨h1, h2, _, _⟩ := hcoeffs s (hI'_sub (hI₁_sub hs))
      rw [(hR_has s hs).deriv]
      dsimp only [R, F]
      linear_combination (2 * α₃ + 1) * k s * h1 - y s * h2
    have hF_zero : ∀ s ∈ I₁, F s = 0 := fun s hs ↦ by
      by_cases h_ev : R =ᶠ[nhds s] fun _ ↦ (0 : ℝ)
      · have hRs : R s = 0 := h_ev.self_of_nhds
        have hR's : deriv R s = 0 := by rw [h_ev.deriv_eq, deriv_const]
        have hid := hR'_id s hs
        rw [hRs, hR's, mul_zero, mul_zero, zero_add] at hid
        have h0 : -(2 * α₃ + 1) * y s * F s = 0 := by linear_combination hid.symm
        exact (mul_eq_zero.mp h0).resolve_left
          (mul_ne_zero (neg_ne_zero.mpr hα₃_neg) (hy_ne s (hI₁_sub hs)))
      · by_contra hFs
        have hF_ne : ∀ᶠ r in nhds s, F r ≠ 0 :=
          ((hF_cont s hs).continuousAt (hI₁_open.mem_nhds hs)).eventually_ne hFs
        have hR_ev0 : R =ᶠ[nhds s] fun _ ↦ (0 : ℝ) := by
          filter_upwards [hI₁_open.mem_nhds hs, hF_ne] with r hr hFr
          obtain ⟨_, _, _, hprod⟩ := hcoeffs r (hI'_sub (hI₁_sub hr))
          have hprod' : -R r * F r = 0 := by dsimp only [R, F]; linear_combination hprod
          exact neg_eq_zero.mp ((mul_eq_zero.mp hprod').resolve_right hFr)
        exact h_ev hR_ev0
    have h_yQp : ∀ s ∈ I₁, y s * Q s * p s = c₁ * (e₀ s * y s - Q s * k s) := fun s hs ↦ by
      obtain ⟨_, _, h3, _⟩ := hcoeffs s (hI'_sub (hI₁_sub hs))
      have hFs := hF_zero s hs
      have hmul : α₃ * e₀ s * (y s * Q s * p s - c₁ * (e₀ s * y s - Q s * k s)) = 0 := by
        dsimp only [F] at hFs
        linear_combination -y s * h3 + (Q s * k s - e₀ s * y s) * hFs
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left
        (mul_ne_zero hα₃ (he₀_ne s hs)))
    have h_alg_R : ∀ s ∈ I₁, Q s ^ 2 * y s * (y s ^ 2 - lorentzInner v v) = c₁ ^ 2 * R s :=
      fun s hs ↦ by
        have hnm := hnorm_id s (hI'_sub (hI₁_sub hs))
        have hyp := h_yQp s hs
        dsimp only [R]
        linear_combination -y s * hnm - 2 * c₁ * hyp
    have h_R'_eq : ∀ s ∈ I₁, y s * deriv R s = -(2 * α₃ + 1) * c₁ * R s := fun s hs ↦ by
      have hid := hR'_id s hs
      rw [hF_zero s hs, mul_zero, add_zero] at hid
      have hmul : α₃ * (y s * deriv R s + (2 * α₃ + 1) * c₁ * R s) = 0 := by
        linear_combination hid
      linarith [(mul_eq_zero.mp hmul).resolve_left hα₃]
    have h_const_y : ∀ s ∈ I₁, (2 - α₃) * y s ^ 2 = (1 - α₃) * lorentzInner v v := fun s hs ↦ by
      have hsI := hI'_sub (hI₁_sub hs)
      have hL_has : HasDerivAt (fun r ↦ Q r ^ 2 * y r ^ 3 - lorentzInner v v * Q r ^ 2 * y r)
          (2 * Q s * deriv Q s * y s * (y s ^ 2 - lorentzInner v v) +
            Q s ^ 2 * c₁ * (3 * y s ^ 2 - lorentzInner v v)) s := by
        have hQ2 : HasDerivAt (fun r ↦ Q r ^ 2) (2 * Q s * deriv Q s) s :=
          ((hQ_has s hsI).differentiableAt.hasDerivAt.pow 2).congr_deriv (by norm_num)
        have hy3 : HasDerivAt (fun r ↦ y r ^ 3) (3 * y s ^ 2 * c₁) s :=
          ((hy_has s).pow 3).congr_deriv (by norm_num)
        have h1 := hQ2.mul hy3
        have h2 := (hQ2.const_mul (lorentzInner v v)).mul (hy_has s)
        exact (h1.sub h2).congr_deriv (by ring)
      have hR_has' : HasDerivAt (fun r ↦ c₁ ^ 2 * R r) (c₁ ^ 2 * deriv R s) s :=
        (hR_has s hs).differentiableAt.hasDerivAt.const_mul (c₁ ^ 2)
      have hev_eq : (fun r ↦ Q r ^ 2 * y r ^ 3 - lorentzInner v v * Q r ^ 2 * y r) =ᶠ[nhds s]
          fun r ↦ c₁ ^ 2 * R r := by
        filter_upwards [hI₁_open.mem_nhds hs] with r hr
        have h := h_alg_R r hr
        linear_combination h
      have hderiv_eq : 2 * Q s * deriv Q s * y s * (y s ^ 2 - lorentzInner v v) +
            Q s ^ 2 * c₁ * (3 * y s ^ 2 - lorentzInner v v) = c₁ ^ 2 * deriv R s := by
        rw [← hL_has.deriv, hev_eq.deriv_eq, hR_has'.deriv]
      obtain ⟨h1, _, _, _⟩ := hcoeffs s hsI
      have h_factored : 2 * Q s ^ 2 * c₁ * y s *
          ((2 - α₃) * y s ^ 2 - (1 - α₃) * lorentzInner v v) = 0 := by
        linear_combination y s * hderiv_eq - 2 * Q s * y s * (y s ^ 2 - lorentzInner v v) * h1 +
          c₁ ^ 2 * h_R'_eq s hs + (2 * α₃ + 1) * c₁ * h_alg_R s hs
      have hne_pre : 2 * Q s ^ 2 * c₁ * y s ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 2 (hQ_ne s hsI))) hc₁_ne)
          (hy_ne s (hI₁_sub hs))
      linarith [(mul_eq_zero.mp h_factored).resolve_left hne_pre]
    exact h_no_alpha2 I₁ s₁ hI₁_open hs₁_mem hI₁_sub h_const_y
  · push Not at he
    have hg₁_zero : ∀ s ∈ I', g₁ s = 0 := fun s hs ↦ by
      have hev : e₀ =ᶠ[nhds s] fun _ ↦ (0 : ℝ) := by
        filter_upwards [hI'_open.mem_nhds hs] with r hr using he r hr
      have h2g : 2 * g₁ s = 0 := by
        rw [← (he₀_has s (hI'_sub hs)).deriv, hev.deriv_eq, deriv_const]
      linarith
    have hyk_deriv : ∀ s ∈ I', HasDerivAt (fun r ↦ y r * k r) 0 s := fun s hs ↦ by
      have hsI := hI'_sub hs
      obtain ⟨h1, h2, _, _⟩ := hcoeffs s hsI
      rw [he s hs, hg₁_zero s hs] at h2
      have hmul : 2 * α₃ * Q s * (c₁ * k s + y s * p s) = 0 := by
        linear_combination k s * h1 - y s * h2
      have hc1k : c₁ * k s + y s * p s = 0 :=
        (mul_eq_zero.mp hmul).resolve_left
          (mul_ne_zero (mul_ne_zero two_ne_zero hα₃) (hQ_ne s hsI))
      exact ((hy_has s).mul (hk_has s hsI)).congr_deriv hc1k
    let C₀ := y s_star * k s_star
    have hyk_const : ∀ s ∈ I', y s * k s = C₀ := fun s hs ↦
      isConst_of_deriv_eq_zero_thm hI'_open hI'_conn
        (fun r hr ↦ (hyk_deriv r hr).differentiableAt.differentiableWithinAt)
        (fun r hr ↦ (hyk_deriv r hr).deriv) hs_star_mem hs
    have h_alg_const : ∀ s ∈ I', Q s * y s ^ 2 * (y s ^ 2 - lorentzInner v v) = 2 * c₁ ^ 2 * C₀ :=
      fun s hs ↦ by
        have hsI := hI'_sub hs
        obtain ⟨h1, h2, _, _⟩ := hcoeffs s hsI
        rw [he s hs, hg₁_zero s hs] at h2
        have hnm := hnorm_id s hsI
        rw [he s hs, mul_zero, sub_zero] at hnm
        have hQ_cancel : Q s * (Q s * (lorentzInner v v - y s ^ 2) - 2 * c₁ * p s) = 0 := by
          linear_combination hnm
        have hQp : Q s * (lorentzInner v v - y s ^ 2) = 2 * c₁ * p s :=
          sub_eq_zero.mp ((mul_eq_zero.mp hQ_cancel).resolve_left (hQ_ne s hsI))
        have hmul_yk : 2 * α₃ * Q s * (c₁ * k s + y s * p s) = 0 := by
          linear_combination k s * h1 - y s * h2
        have hc1k : c₁ * k s + y s * p s = 0 :=
          (mul_eq_zero.mp hmul_yk).resolve_left
            (mul_ne_zero (mul_ne_zero two_ne_zero hα₃) (hQ_ne s hsI))
        calc Q s * y s ^ 2 * (y s ^ 2 - lorentzInner v v)
          _ = -y s ^ 2 * (Q s * (lorentzInner v v - y s ^ 2)) := by ring
          _ = -2 * c₁ * y s * (y s * p s) := by rw [hQp]; ring
          _ = -2 * c₁ * y s * (-c₁ * k s) := by
            rw [show y s * p s = -c₁ * k s by linarith]
          _ = 2 * c₁ ^ 2 * (y s * k s) := by ring
          _ = 2 * c₁ ^ 2 * C₀ := by rw [hyk_const s hs]
    have h_const_y : ∀ s ∈ I', (2 - α₃) * y s ^ 2 = (1 - α₃) * lorentzInner v v := fun s hs ↦ by
      have hsI := hI'_sub hs
      have hL_has : HasDerivAt (fun r ↦ Q r * y r ^ 4 - lorentzInner v v * Q r * y r ^ 2)
          (deriv Q s * (y s ^ 4 - lorentzInner v v * y s ^ 2) +
            Q s * (4 * y s ^ 3 * c₁ - 2 * lorentzInner v v * y s * c₁)) s := by
        have hy4 : HasDerivAt (fun r ↦ y r ^ 4) (4 * y s ^ 3 * c₁) s :=
          ((hy_has s).pow 4).congr_deriv (by norm_num)
        have hy2 : HasDerivAt (fun r ↦ y r ^ 2) (2 * y s * c₁) s :=
          ((hy_has s).pow 2).congr_deriv (by norm_num)
        have h1 := (hQ_has s hsI).differentiableAt.hasDerivAt.mul hy4
        have h2 :=
          ((hQ_has s hsI).differentiableAt.hasDerivAt.const_mul (lorentzInner v v)).mul hy2
        exact (h1.sub h2).congr_deriv (by ring)
      have hev_eq : (fun r ↦ Q r * y r ^ 4 - lorentzInner v v * Q r * y r ^ 2) =ᶠ[nhds s]
          fun _ ↦ 2 * c₁ ^ 2 * C₀ := by
        filter_upwards [hI'_open.mem_nhds hs] with r hr
        have h := h_alg_const r hr
        linear_combination h
      have hderiv_eq : deriv Q s * (y s ^ 4 - lorentzInner v v * y s ^ 2) +
          Q s * (4 * y s ^ 3 * c₁ - 2 * lorentzInner v v * y s * c₁) = 0 := by
        rw [← hL_has.deriv, hev_eq.deriv_eq, deriv_const]
      obtain ⟨h1, _, _, _⟩ := hcoeffs s hsI
      have h_factored : 2 * Q s * c₁ * y s ^ 2 *
          ((2 - α₃) * y s ^ 2 - (1 - α₃) * lorentzInner v v) = 0 := by
        linear_combination y s * hderiv_eq - (y s ^ 4 - lorentzInner v v * y s ^ 2) * h1
      have hne_pre : 2 * Q s * c₁ * y s ^ 2 ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (hQ_ne s hsI)) hc₁_ne)
          (pow_ne_zero 2 (hy_ne s hs))
      linarith [(mul_eq_zero.mp h_factored).resolve_left hne_pre]
    exact h_no_alpha2 I' s_star hI'_open hs_star_mem (fun _ h ↦ h) h_const_y

end AffineGeneralSpeed

/-! ### 3. Full Repaired Theorem `\label{L-2}` (`lorentz_L2_repaired`) -/

section RepairedTheoremL2

/-- **Repaired Theorem `\label{L-2}` (auxiliary Eq. (3) form)**:
If $X(s, t) = \gamma(s) + t w(s)$ is a $C^2$ spacelike ruled surface in $\mathbb{L}^3_+(\vec{v})$
over an open product $I \times J$ ($J$ open nonempty) with $\langle w, w \rangle_L = 1$ and
$w'(s)$ lightlike wherever $w'(s) \neq 0$, and $X$ satisfies auxiliary Eq. (3) with
$(\varepsilon, \alpha_3) = (-1, \alpha_3)$ for $\alpha_3 \neq 0$ and $2 \alpha_3 + 1 \neq 0$,
then $X$ is cylindrical on $I$ (`IsLorentzCylindricalOn w I`). -/
theorem lorentz_L2_repaired_aux {α₃ : ℝ} (hα₃ : α₃ ≠ 0) (hα₃_neg : 2 * α₃ + 1 ≠ 0)
    {v : 𝕃³} {γ w : ℝ → 𝕃³} {I J : Set ℝ}
    (hv : IsTimelikeVec3 v) (hI : IsOpen I) (hJ : IsOpen J) (hJne : J.Nonempty)
    (hγ : ContDiffOn ℝ 2 γ I) (hw : ContDiffOn ℝ 2 w I)
    (hww : ∀ s ∈ I, lorentzInner (w s) (w s) = 1)
    (hw' : ∀ s ∈ I, deriv w s ≠ 0 → IsLightlikeVec3 (deriv w s))
    (hreg : ∀ p : Fin 2 → ℝ, p 0 ∈ I → p 1 ∈ J →
      IsSpacelikeSurfaceAt (lorentzRuledSurface γ w) p ∧
        lorentzRuledSurface γ w p ∈ lorentzHalfSpace v)
    (haux : SatisfiesLorentzAuxEqOn (-1) α₃ v (lorentzRuledSurface γ w)
      {p : Fin 2 → ℝ | p 0 ∈ I ∧ p 1 ∈ J}) :
    IsLorentzCylindricalOn w I := by
  intro s₀ hs₀
  by_contra hdw_ne
  have hdw_cont : ContinuousAt (deriv w) s₀ :=
    ((contDiffOn_one_deriv_of_two hI hw).continuousOn s₀ hs₀).continuousAt (hI.mem_nhds hs₀)
  have h_ev_I₀ : ∀ᶠ s in 𝓝 s₀, s ∈ I ∧ deriv w s ≠ 0 :=
    Filter.Eventually.and (hI.mem_nhds hs₀) (hdw_cont.eventually_ne hdw_ne)
  obtain ⟨r₀, hr₀, hr₀_sub⟩ := Metric.mem_nhds_iff.mp h_ev_I₀
  let I₀ : Set ℝ := Metric.ball s₀ r₀
  have hI₀_open : IsOpen I₀ := Metric.isOpen_ball
  have hI₀_conn : IsPreconnected I₀ := (convex_ball s₀ r₀).isPreconnected
  have hs₀_mem : s₀ ∈ I₀ := Metric.mem_ball_self hr₀
  have hI₀_sub : I₀ ⊆ I := fun s hs ↦ (hr₀_sub hs).1
  have hw'_ll : ∀ s ∈ I₀, IsLightlikeVec3 (deriv w s) := fun s hs ↦
    hw' s (hI₀_sub hs) (hr₀_sub hs).2
  obtain ⟨a₀, b₀, τ, ha₀, hab₀, hbb₀, hw_line⟩ :=
    eq_affine_null_line_of_isLightlikeVec3 hI₀_open hI₀_conn (hw.mono hI₀_sub)
      (fun s hs ↦ hww s (hI₀_sub hs)) hw'_ll hs₀_mem
  have ha₀2 : a₀ 2 ≠ 0 := lightlike_third_ne_zero_thm ha₀
  let τ₀ : ℝ → ℝ := fun s ↦ (w s 2 - b₀ 2) / a₀ 2
  have hτ₀_eq : ∀ s ∈ I₀, τ s = τ₀ s := fun s hs ↦ by
    have h2 := congr_fun (hw_line s hs) 2
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h2
    dsimp only [τ₀]; field_simp [ha₀2]; linarith
  have hw_line₀ : ∀ s ∈ I₀, w s = τ₀ s • a₀ + b₀ := fun s hs ↦ by
    rw [← hτ₀_eq s hs]; exact hw_line s hs
  have hτ₀_cd : ContDiffOn ℝ 2 τ₀ I₀ := by
    have hw2_cd : ContDiffOn ℝ 2 (fun s ↦ w s 2) I₀ :=
      (contDiffOn_pi.mp (hw.mono hI₀_sub)) 2
    exact (hw2_cd.sub contDiffOn_const).div_const (a₀ 2)
  have hτ₀'_ne : deriv τ₀ s₀ ≠ 0 := by
    have hw_d : DifferentiableAt ℝ w s₀ :=
      (hw.contDiffAt (hI.mem_nhds hs₀)).differentiableAt (by norm_num)
    have hd2 : HasDerivAt (fun s ↦ w s 2) (deriv w s₀ 2) s₀ :=
      hasDerivAt_pi.mp hw_d.hasDerivAt 2
    have hdτ : HasDerivAt τ₀ (deriv w s₀ 2 / a₀ 2) s₀ := (hd2.sub_const (b₀ 2)).div_const (a₀ 2)
    rw [hdτ.deriv]
    exact div_ne_zero (lightlike_third_ne_zero_thm (hw'_ll s₀ hs₀_mem)) ha₀2
  obtain ⟨I₁, φ, hI₁_open, hI₁_conn, hu₀_mem, hφ_cd, hφ0, hφ_prop⟩ :=
    exists_localInverse_contDiff_thm hI₀_open hs₀_mem hτ₀_cd hτ₀'_ne
  let u₀ := τ₀ s₀
  have hw_aff₁ : ∀ u ∈ I₁, w (φ u) = u • a₀ + b₀ := fun u hu ↦ by
    rw [hw_line₀ (φ u) (hφ_prop u hu).1, (hφ_prop u hu).2.1]
  let γ₁ : ℝ → 𝕃³ := γ ∘ φ
  let w₁ : ℝ → 𝕃³ := w ∘ φ
  have hγ₁_cd : ContDiffOn ℝ 2 γ₁ I₁ :=
    (hγ.mono hI₀_sub).comp hφ_cd (fun u hu ↦ (hφ_prop u hu).1)
  have hw₁_cd : ContDiffOn ℝ 2 w₁ I₁ :=
    (hw.mono hI₀_sub).comp hφ_cd (fun u hu ↦ (hφ_prop u hu).1)
  let f_shift : ℝ → ℝ := fun u ↦ -lorentzInner (deriv γ₁ u) (u • a₀ + b₀)
  have hf_shift_cd : ContDiffOn ℝ 1 f_shift I₁ := by
    have hdγ₁_cd : ContDiffOn ℝ 1 (deriv γ₁) I₁ := contDiffOn_one_deriv_of_two hI₁_open hγ₁_cd
    have haff_cd : ContDiffOn ℝ 1 (fun u : ℝ ↦ u • a₀ + b₀) I₁ :=
      ((contDiff_id.smul contDiff_const).add contDiff_const).contDiffOn
    have hc0 : ContDiffOn ℝ 1 (fun u ↦ deriv γ₁ u 0 * (u • a₀ + b₀) 0) I₁ :=
      ((contDiffOn_pi.mp hdγ₁_cd) 0).mul ((contDiffOn_pi.mp haff_cd) 0)
    have hc1 : ContDiffOn ℝ 1 (fun u ↦ deriv γ₁ u 1 * (u • a₀ + b₀) 1) I₁ :=
      ((contDiffOn_pi.mp hdγ₁_cd) 1).mul ((contDiffOn_pi.mp haff_cd) 1)
    have hc2 : ContDiffOn ℝ 1 (fun u ↦ deriv γ₁ u 2 * (u • a₀ + b₀) 2) I₁ :=
      ((contDiffOn_pi.mp hdγ₁_cd) 2).mul ((contDiffOn_pi.mp haff_cd) 2)
    have hsum : f_shift = fun u ↦ -(deriv γ₁ u 0 * (u • a₀ + b₀) 0 +
        deriv γ₁ u 1 * (u • a₀ + b₀) 1 - deriv γ₁ u 2 * (u • a₀ + b₀) 2) := by
      funext u; simp [f_shift, lorentzInner_apply]
    rw [hsum]
    exact ((hc0.add hc1).sub hc2).neg
  let lam : ℝ → ℝ := fun u ↦ ∫ r in u₀..u, f_shift r
  obtain ⟨hlam_cd, hlam_has⟩ :=
    integral_contDiffOn_two_thm hI₁_open hI₁_conn hu₀_mem hf_shift_cd
  have hlam0 : lam u₀ = 0 := intervalIntegral.integral_same
  obtain ⟨t₀, ht₀⟩ := hJne
  obtain ⟨δ, hδ, hJ_ball⟩ := Metric.isOpen_iff.mp hJ t₀ ht₀
  let J' : Set ℝ := Metric.ball t₀ (δ / 2)
  have hJ'_open : IsOpen J' := Metric.isOpen_ball
  have hJ'_ne : J'.Nonempty := ⟨t₀, Metric.mem_ball_self (half_pos hδ)⟩
  have hlam_cont : ContinuousAt lam u₀ := (hlam_has u₀ hu₀_mem).continuousAt
  have hlam_ev : ∀ᶠ u in nhds u₀, |lam u| < δ / 2 := by
    have hball_nhds : Metric.ball (lam u₀) (δ / 2) ∈ nhds (lam u₀) :=
      Metric.ball_mem_nhds (lam u₀) (half_pos hδ)
    filter_upwards [hlam_cont.preimage_mem_nhds hball_nhds] with u hu
    simpa [hlam0, Real.dist_eq] using hu
  have h_ev_I₂ : ∀ᶠ u in 𝓝 u₀, u ∈ I₁ ∧ |lam u| < δ / 2 :=
    Filter.Eventually.and (hI₁_open.mem_nhds hu₀_mem) hlam_ev
  obtain ⟨r₂, hr₂, hr₂_sub⟩ := Metric.mem_nhds_iff.mp h_ev_I₂
  let I₂ : Set ℝ := Metric.ball u₀ r₂
  have hI₂_open : IsOpen I₂ := Metric.isOpen_ball
  have hI₂_ne : I₂.Nonempty := ⟨u₀, Metric.mem_ball_self hr₂⟩
  have hI₂_sub : I₂ ⊆ I₁ := fun u hu ↦ (hr₂_sub hu).1
  have hJ_map : ∀ u ∈ I₂, ∀ t ∈ J', t + lam u ∈ J := fun u hu t ht ↦ by
    refine hJ_ball ?_
    rw [Metric.mem_ball, Real.dist_eq] at ht ⊢
    have hlt : |lam u| < δ / 2 := (hr₂_sub hu).2
    have htri : |t + lam u - t₀| ≤ |t - t₀| + |lam u| := by
      have := abs_add_le (t - t₀) (lam u)
      simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using this
    linarith
  have htransfer := satisfiesLorentzAuxEqOn_spacelike_reparam_shift hI₂_open hI
    (fun u hu ↦ hI₀_sub (hφ_prop u (hI₂_sub hu)).1) hJ_map (hφ_cd.mono hI₂_sub)
    (fun u hu ↦ (hφ_prop u (hI₂_sub hu)).2.2) (hlam_cd.mono hI₂_sub) hγ hw hreg haux
  let γt : ℝ → 𝕃³ := fun u ↦ γ (φ u) + lam u • w (φ u)
  have hγt_cd : ContDiffOn ℝ 2 γt I₂ :=
    (hγ₁_cd.mono hI₂_sub).add ((hlam_cd.mono hI₂_sub).smul (hw₁_cd.mono hI₂_sub))
  have hw_aff_cd : ContDiffOn ℝ 2 (fun u : ℝ ↦ u • a₀ + b₀) I₂ := fun _ _ ↦
    ((contDiffAt_id.smul contDiffAt_const).add contDiffAt_const).contDiffWithinAt
  have hcongr := satisfiesLorentzAuxEqOn_ruled_congr_w hI₂_open hγt_cd (hw₁_cd.mono hI₂_sub)
    hw_aff_cd (fun u hu ↦ hw_aff₁ u (hI₂_sub hu)) htransfer.1 htransfer.2
  have hγt_orth : ∀ u ∈ I₂, lorentzInner (deriv γt u) (u • a₀ + b₀) = 0 := fun u hu ↦ by
    have hu₁ := hI₂_sub hu
    have hγ₁_d : DifferentiableAt ℝ γ₁ u :=
      (hγ₁_cd.contDiffAt (hI₁_open.mem_nhds hu₁)).differentiableAt (by norm_num)
    have hlam_d : DifferentiableAt ℝ lam u := (hlam_has u hu₁).differentiableAt
    have haff_d : HasDerivAt (fun r : ℝ ↦ r • a₀ + b₀) a₀ u :=
      (((hasDerivAt_id' u).smul_const a₀).add_const b₀).congr_deriv (by simp)
    have hev : γt =ᶠ[nhds u] fun r ↦ γ₁ r + lam r • (r • a₀ + b₀) := by
      filter_upwards [hI₁_open.mem_nhds hu₁] with r hr
      simp only [γt, γ₁, Function.comp_apply, hw_aff₁ r hr]
    have hd_sum := hγ₁_d.hasDerivAt.add (hlam_d.hasDerivAt.smul haff_d)
    have hd_sum' : HasDerivAt (fun r ↦ γ₁ r + lam r • (r • a₀ + b₀))
        (deriv γ₁ u + deriv lam u • (u • a₀ + b₀) + lam u • a₀) u := by
      refine hd_sum.congr_deriv ?_
      ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [hev.deriv_eq, hd_sum'.deriv, (hlam_has u hu₁).deriv]
    have hww_aff : lorentzInner (u • a₀ + b₀) (u • a₀ + b₀) = 1 := by
      simp only [lorentzInner_add_left, lorentzInner_add_right, lorentzInner_smul_left,
        lorentzInner_smul_right, lorentzInner_comm b₀ a₀, ha₀.1, hab₀, hbb₀, mul_zero, add_zero,
        zero_add]
    have ha_aff : lorentzInner a₀ (u • a₀ + b₀) = 0 := by
      simp only [lorentzInner_add_right, lorentzInner_smul_right, ha₀.1, hab₀, mul_zero, add_zero]
    rw [lorentzInner_add_left, lorentzInner_add_left, lorentzInner_smul_left,
      lorentzInner_smul_left, hww_aff, ha_aff]
    dsimp only [f_shift]
    ring
  exact lorentz_L2_affine_general_speed hα₃ hα₃_neg hv hI₂_open hI₂_ne
    (three_distinct_of_isOpen_nonempty hJ'_open hJ'_ne) hγt_cd ha₀ hab₀ hbb₀ hγt_orth hcongr

/-- **Repaired Theorem `\label{L-2}` (`IsAlphaSingularMaximalOn` form)**:
Any $C^2$ spacelike ruled surface $X(s, t) = \gamma(s) + t w(s)$ in $\mathbb{L}^3_+(\vec{v})$
over an open product $I \times J$ ($J$ open nonempty) with $\langle w, w \rangle_L = 1$ and
lightlike $w'(s)$ wherever $w'(s) \neq 0$ that is $\alpha$-singular maximal for $\alpha \neq 0$
and $4 \alpha + 1 \neq 0$ ($\alpha \neq -1/4$) must be cylindrical on $I$. -/
theorem lorentz_L2_repaired {α : ℝ} (hα : α ≠ 0) (hα4 : 4 * α + 1 ≠ 0)
    {v : 𝕃³} {γ w : ℝ → 𝕃³} {I J : Set ℝ}
    (hv : IsTimelikeVec3 v) (hI : IsOpen I) (hJ : IsOpen J) (hJne : J.Nonempty)
    (hγ : ContDiffOn ℝ 2 γ I) (hw : ContDiffOn ℝ 2 w I)
    (hww : ∀ s ∈ I, lorentzInner (w s) (w s) = 1)
    (hw' : ∀ s ∈ I, deriv w s ≠ 0 → IsLightlikeVec3 (deriv w s))
    (hmax : IsAlphaSingularMaximalOn α v (lorentzRuledSurface γ w)
      {p : Fin 2 → ℝ | p 0 ∈ I ∧ p 1 ∈ J}) :
    IsLorentzCylindricalOn w I := by
  have hbridge := (isAlphaSingularMaximalOn_iff_satisfiesLorentzAuxEqOn α v
    (lorentzRuledSurface γ w) {p | p 0 ∈ I ∧ p 1 ∈ J}).mp hmax
  exact lorentz_L2_repaired_aux (α₃ := 2 * α) (mul_ne_zero two_ne_zero hα)
    (fun h ↦ hα4 (by linear_combination h)) hv hI hJ hJne hγ hw hww hw'
    (fun p hp0 hp1 ↦ hbridge.1 p ⟨hp0, hp1⟩) hbridge.2

end RepairedTheoremL2

end Papers.arxiv_2308_05499

end
