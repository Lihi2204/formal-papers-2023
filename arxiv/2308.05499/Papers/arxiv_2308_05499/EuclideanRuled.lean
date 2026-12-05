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

public import Papers.arxiv_2308_05499.EuclideanPrelim
public import Papers.arxiv_2308_05499.LorentzSurfaces

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Euclidean Singular Minimal Ruled Surfaces: Cylindrical & Frame Equations

Partial formalization of Section 3 of Muhittin Evren Aydin and Ayla Erdur Kara,
*"Singular Minimal Ruled Surfaces"* (`arXiv:2308.05499v1`), proved with standard Lean axioms
(see `EuclideanClassification.lean` for the full classification theorem and counterexamples):

1. **López's cylindrical classification** (`lopez_cylindrical_singularMinimal`): any regular $C^2$
   cylindrical singular minimal surface over $I \times J$ is either an $\alpha$-catenary cylinder
   orthogonal to $\vec{v}$ or planar (and parallel to $\vec{v}$ when $\alpha \neq 0$).
2. **Moving spherical-frame reduction & non-cylindrical impossibility** (`euclideanP`, `euclideanQ`,
   `euclidean_noncylindrical_impossible`): polynomial reduction of Eq. `\eqref{sin.min.lor.}` in
   the spherical-arc-length + striction frame, showing no non-cylindrical non-conical
   ($\alpha \neq 0$) solution exists.

## Source correspondence

- `main.tex` (Section 3, lines 181–280):
  - López `[Lopez2018invariant, Theorem 1]` (lines 184–185): `lopez_cylindrical_singularMinimal`.
  - Eqs. `\eqref{teo1.1}`–`\eqref{teo1.19}` (lines 187–280): `euclideanP`, `euclideanQ`,
    `euclidean_noncylindrical_impossible`.

## Formalization Notes

See `README.md#formalization-notes` (Theorem `\label{theorem-E}` omits both $\alpha \neq 0$
and the non-conical hypothesis $P \neq 0$).
-/

public section

open Function Matrix MeasureTheory Set WithLp
open scoped ContDiff Matrix RealInnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_2308_05499

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### 1. Differential Calculus Helpers and Polynomial Vanishing -/

section Helpers

private lemma contDiffAt_ruledSurface {γ w : ℝ → ℝ³} {p : ℝ²}
    (hγ : ContDiffAt ℝ 2 γ (p 0)) (hw : ContDiffAt ℝ 2 w (p 0)) :
    ContDiffAt ℝ 2 (ruledSurface γ w) p := by
  have h0 : ContDiffAt ℝ 2 (fun q : ℝ² ↦ q 0) p :=
    (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0).contDiff.contDiffAt
  have h1 : ContDiffAt ℝ 2 (fun q : ℝ² ↦ q 1) p :=
    (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1).contDiff.contDiffAt
  exact (hγ.comp p h0).add (h1.smul (hw.comp p h0))

private lemma det3_ofLp_eq_tripleProduct3 (u v w : ℝ³) :
    det3 u.ofLp v.ofLp w.ofLp = InnerProductGeometry.tripleProduct3 u v w := by
  rw [InnerProductGeometry.tripleProduct3_eq_inner_cross3_left,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm,
    InnerProductGeometry.ofLp_cross3, det3_apply]
  simp only [cross_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, dotProduct, Fin.sum_univ_three]
  ring

private lemma cubic_eq_zero_coeffs {c₀ c₁ c₂ c₃ : ℝ} {J : Set ℝ} (hJ : J.Infinite)
    (hpoly : ∀ t ∈ J, c₀ + c₁ * t + c₂ * t ^ 2 + c₃ * t ^ 3 = 0) :
    c₀ = 0 ∧ c₁ = 0 ∧ c₂ = 0 ∧ c₃ = 0 := by
  let P : Polynomial ℝ :=
    Polynomial.C c₀ + Polynomial.C c₁ * Polynomial.X +
      Polynomial.C c₂ * Polynomial.X ^ 2 + Polynomial.C c₃ * Polynomial.X ^ 3
  have hP : P = 0 := by
    have hdeg : P.natDegree ≤ 3 := by
      refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
      · refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
        · refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
          · simp [Polynomial.natDegree_C]
          · exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
        · exact (Polynomial.natDegree_C_mul_X_pow_le _ 2).trans (by norm_num)
      · exact Polynomial.natDegree_C_mul_X_pow_le _ 3
    obtain ⟨S, hSJ, hScard⟩ := hJ.exists_subset_card_eq 4
    refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' P S (fun x hx ↦ ?_)
      (by omega)
    simp only [P, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_pow]
    linear_combination hpoly x (hSJ hx)
  have hcoeff : ∀ n : ℕ, P.coeff n = 0 := fun n ↦ by rw [hP, Polynomial.coeff_zero]
  have hp : ∀ n : ℕ, P.coeff n =
      (if n = 0 then c₀ else 0) + (if 1 = n then c₁ else 0) +
        (if n = 2 then c₂ else 0) + (if n = 3 then c₃ else 0) := fun n ↦ by
    dsimp only [P]
    rw [Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_C,
      Polynomial.coeff_C_mul, Polynomial.coeff_X, mul_ite, mul_one, mul_zero,
      Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X_pow]
  have hc0 := (hp 0).symm.trans (hcoeff 0)
  have hc1 := (hp 1).symm.trans (hcoeff 1)
  have hc2 := (hp 2).symm.trans (hcoeff 2)
  have hc3 := (hp 3).symm.trans (hcoeff 3)
  simp only [↓reduceIte, OfNat.zero_ne_ofNat, OfNat.one_ne_ofNat, Nat.reduceEqDiff,
    add_zero, zero_add] at hc0 hc1 hc2 hc3
  exact ⟨hc0, hc1, hc2, hc3⟩

private lemma deriv_eq_zero_of_inner_const_nhds {f : ℝ → ℝ³} {s : ℝ}
    (hf : DifferentiableAt ℝ f s) (hnorm : ∀ᶠ r in nhds s, ‖f r‖ = 1) :
    inner ℝ (deriv f s) (f s) = 0 := by
  have hsq : (fun r ↦ inner ℝ (f r) (f r)) =ᶠ[nhds s] fun _ ↦ (1 : ℝ) := by
    filter_upwards [hnorm] with r hr
    rw [real_inner_self_eq_norm_sq, hr, one_pow]
  have hd : HasDerivAt (fun r ↦ inner ℝ (f r) (f r)) (2 * inner ℝ (deriv f s) (f s)) s := by
    have h := hf.hasDerivAt.inner ℝ hf.hasDerivAt
    rw [real_inner_comm (deriv f s) (f s)] at h
    simpa [two_mul] using h
  linarith [hd.unique ((hasDerivAt_const s (1 : ℝ)).congr_of_eventuallyEq hsq)]

private lemma deriv_eq_zero_of_inner_zero_nhds {f : ℝ → ℝ³} {w : ℝ³} {s : ℝ}
    (hf : DifferentiableAt ℝ f s) (horth : ∀ᶠ r in nhds s, inner ℝ (f r) w = 0) :
    inner ℝ (deriv f s) w = 0 := by
  have hd := hf.hasDerivAt.inner ℝ (hasDerivAt_const s w)
  simp only [inner_zero_right, zero_add] at hd
  exact hd.unique ((hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq horth)

private lemma differentiableAt_deriv_of_contDiffOn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} {I : Set ℝ} (hI : IsOpen I)
    (hf : ContDiffOn ℝ 2 f I) {s : ℝ} (hs : s ∈ I) :
    DifferentiableAt ℝ (deriv f) s :=
  ((hf.deriv_of_isOpen hI (m := 1) (by norm_num)).contDiffAt
    (hI.mem_nhds hs)).differentiableAt one_ne_zero

private lemma contDiffAt_inner_const_deriv {f : ℝ → ℝ³} {v : ℝ³} {s : ℝ}
    (hf : DifferentiableAt ℝ f s) :
    HasDerivAt (fun r ↦ inner ℝ (f r) v) (inner ℝ (deriv f s) v) s := by
  simpa using hf.hasDerivAt.inner ℝ (hasDerivAt_const s v)

end Helpers

/-! ### 2. López's Cylindrical Classification (`[Lopez2018invariant, Theorem 1]`) -/

section CylindricalClassification

/-- **López's cylindrical classification** (`[Lopez2018invariant, Theorem 1]`): any regular $C^2$
cylindrical surface $X(s, t) = \gamma(s) + t w_0$ ($\|w_0\| = 1$) that is $\alpha$-singular minimal
in direction $\vec{v}$ over $I \times J$ (with $I$ open connected nonempty and $J$ containing at
least two distinct points) is either an $\alpha$-catenary cylinder orthogonal to $\vec{v}$ or a
plane (and when $\alpha \neq 0$, the plane is parallel to $\vec{v}$, i.e., its unit normal $n$
satisfies $\langle n, \vec{v} \rangle = 0$). -/
theorem lopez_cylindrical_singularMinimal {α : ℝ} {v w₀ : ℝ³} {γ : ℝ → ℝ³}
    {I J : Set ℝ} (hI_open : IsOpen I) (hI_conn : IsPreconnected I) (hI_ne : I.Nonempty)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ J) (ht₂ : t₂ ∈ J) (htne : t₁ ≠ t₂)
    (hw₀ : ‖w₀‖ = 1) (hγ : ContDiffOn ℝ 2 γ I)
    (hsm : IsSingularMinimalOn α v (ruledSurface γ (fun _ ↦ w₀))
      {p : ℝ² | p 0 ∈ I ∧ p 1 ∈ J}) :
    IsAlphaCatenaryCylinderOn α v (ruledSurface γ (fun _ ↦ w₀)) I J ∨
      (IsPlanarSurfaceOn (ruledSurface γ (fun _ ↦ w₀)) {p : ℝ² | p 0 ∈ I ∧ p 1 ∈ J} ∧
        (α ≠ 0 → ∃ n : ℝ³, ∃ c : ℝ, ‖n‖ = 1 ∧ inner ℝ n v = 0 ∧
          ∀ p ∈ {p : ℝ² | p 0 ∈ I ∧ p 1 ∈ J},
            inner ℝ (ruledSurface γ (fun _ ↦ w₀) p) n = c)) := by
  let X := ruledSurface γ (fun _ ↦ w₀)
  let U : Set ℝ² := {p : ℝ² | p 0 ∈ I ∧ p 1 ∈ J}
  let β : ℝ → ℝ³ := fun s ↦ γ s - inner ℝ (γ s) w₀ • w₀
  have hX_cd : ∀ p ∈ U, ContDiffAt ℝ 2 X p := fun p hp ↦
    contDiffAt_ruledSurface (hγ.contDiffAt (hI_open.mem_nhds hp.1)) contDiffAt_const
  have haux := (isSingularMinimalOn_iff_euclideanAuxEqOn hX_cd).mp hsm
  have hβ_cd : ContDiffOn ℝ 2 β I :=
    hγ.sub ((hγ.inner ℝ contDiffOn_const).smul contDiffOn_const)
  have hdβ : ∀ s ∈ I, deriv β s = deriv γ s - inner ℝ (deriv γ s) w₀ • w₀ := fun s hs ↦ by
    have hγs := (hγ.contDiffAt (hI_open.mem_nhds hs)).differentiableAt (by norm_num)
    exact (hγs.hasDerivAt.sub ((contDiffAt_inner_const_deriv hγs).smul_const w₀)).deriv
  have hddβ : ∀ s ∈ I,
      deriv (deriv β) s = deriv (deriv γ) s - inner ℝ (deriv (deriv γ) s) w₀ • w₀ :=
    fun s hs ↦ by
      have hdγd := differentiableAt_deriv_of_contDiffOn hI_open hγ hs
      have hev : deriv β =ᶠ[nhds s] fun r ↦ deriv γ r - inner ℝ (deriv γ r) w₀ • w₀ :=
        Filter.eventually_of_mem (hI_open.mem_nhds hs) hdβ
      exact ((hdγd.hasDerivAt.sub
        ((contDiffAt_inner_const_deriv hdγd).smul_const w₀)).congr_of_eventuallyEq hev).deriv
  have hdβ_orth : ∀ s ∈ I, inner ℝ (deriv β s) w₀ = 0 := fun s hs ↦ by
    rw [hdβ s hs, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hw₀]
    ring
  have hdw0 : deriv (fun _ : ℝ ↦ w₀) = fun _ ↦ 0 := funext fun _ ↦ deriv_const _ _
  have hcross_eq : ∀ s ∈ I,
      InnerProductGeometry.cross3 (deriv γ s) w₀ =
        InnerProductGeometry.cross3 (deriv β s) w₀ := fun s hs ↦ by
    rw [hdβ s hs, InnerProductGeometry.cross3_sub_left,
      InnerProductGeometry.cross3_smul_left, InnerProductGeometry.cross3_self, smul_zero,
      sub_zero]
  have hnorm_dβ_pos : ∀ s ∈ I, deriv β s ≠ 0 := fun s hs h0 ↦ by
    have hnc0 := (haux (toLp 2 ![s, t₁]) ⟨hs, ht₁⟩).1
    have hγs := (hγ.contDiffAt (hI_open.mem_nhds hs)).differentiableAt (by norm_num)
    have hp0 : ParametricSurface.paramTangent X (toLp 2 ![s, t₁]) 0 = deriv γ s := by
      rw [paramTangent_ruledSurface hγs (differentiableAt_const w₀) 0]; simp [deriv_const]
    have hp1 : ParametricSurface.paramTangent X (toLp 2 ![s, t₁]) 1 = w₀ := by
      rw [paramTangent_ruledSurface hγs (differentiableAt_const w₀) 1]; rfl
    have hnc_eq : ParametricSurface.normalCross X (toLp 2 ![s, t₁]) =
        InnerProductGeometry.cross3 (deriv β s) w₀ := by
      rw [ParametricSurface.normalCross_def, hp0, hp1, ← InnerProductGeometry.cross3_def,
        hcross_eq s hs]
    rw [hnc_eq, h0, InnerProductGeometry.cross3_zero_left] at hnc0
    exact hnc0 rfl
  have hpde_s : ∀ s ∈ I, ∀ t ∈ J,
      inner ℝ (X (toLp 2 ![s, t])) v *
        InnerProductGeometry.tripleProduct3 (deriv β s) w₀ (deriv (deriv β) s) =
      α * ‖deriv β s‖ ^ 2 *
        InnerProductGeometry.tripleProduct3 (deriv β s) w₀ v := fun s hs t ht ↦ by
    let p : ℝ² := toLp 2 ![s, t]
    obtain ⟨_, hhalf, hpde⟩ := haux p ⟨hs, ht⟩
    have hγ2 : ContDiffAt ℝ 2 γ s := hγ.contDiffAt (hI_open.mem_nhds hs)
    have hγs := hγ2.differentiableAt (by norm_num)
    have hp0 : ParametricSurface.paramTangent X p 0 = deriv γ s := by
      rw [paramTangent_ruledSurface hγs (differentiableAt_const w₀) 0]; simp [p, deriv_const]
    have hp1 : ParametricSurface.paramTangent X p 1 = w₀ := by
      rw [paramTangent_ruledSurface hγs (differentiableAt_const w₀) 1]; rfl
    have hp00 : ParametricSurface.paramSecondDeriv X p 0 0 = deriv (deriv γ) s := by
      rw [paramSecondDeriv_ruledSurface hγ2 contDiffAt_const 0 0]; simp [p, hdw0]
    have hp01 : ParametricSurface.paramSecondDeriv X p 0 1 = 0 := by
      rw [paramSecondDeriv_ruledSurface hγ2 contDiffAt_const 0 1]; simp [p, hdw0]
    have hp11 : ParametricSurface.paramSecondDeriv X p 1 1 = 0 := by
      rw [paramSecondDeriv_ruledSurface hγ2 contDiffAt_const 1 1]
    have hG : ParametricSurface.firstFundForm X p 1 1 = 1 := by
      rw [ParametricSurface.firstFundForm_apply, hp1, real_inner_self_eq_norm_sq, hw₀, one_pow]
    have hF : ParametricSurface.firstFundForm X p 0 1 = inner ℝ (deriv γ s) w₀ := by
      rw [ParametricSurface.firstFundForm_apply, hp0, hp1]
    have hE : ParametricSurface.firstFundForm X p 0 0 =
        ‖deriv β s‖ ^ 2 + inner ℝ (deriv γ s) w₀ ^ 2 := by
      rw [ParametricSurface.firstFundForm_apply, hp0]
      conv_lhs =>
        rw [show deriv γ s = deriv β s + inner ℝ (deriv γ s) w₀ • w₀ from
          by rw [hdβ s hs, sub_add_cancel]]
      rw [inner_add_left, inner_add_right, inner_add_right, real_inner_smul_left,
        real_inner_smul_right, real_inner_smul_left, real_inner_smul_right, hdβ_orth s hs,
        real_inner_comm (deriv β s) w₀, hdβ_orth s hs, real_inner_self_eq_norm_sq,
        real_inner_self_eq_norm_sq, hw₀]
      ring
    have hdisc : ParametricSurface.firstFundForm X p 0 0 *
          ParametricSurface.firstFundForm X p 1 1 -
          ParametricSurface.firstFundForm X p 0 1 ^ 2 = ‖deriv β s‖ ^ 2 := by
      rw [hE, hF, hG]; ring
    have hdet_Xss : det3 (ParametricSurface.paramTangent X p 0).ofLp
        (ParametricSurface.paramTangent X p 1).ofLp
        (ParametricSurface.paramSecondDeriv X p 0 0).ofLp =
        InnerProductGeometry.tripleProduct3 (deriv β s) w₀ (deriv (deriv β) s) := by
      rw [hp0, hp1, hp00, det3_ofLp_eq_tripleProduct3,
        InnerProductGeometry.tripleProduct3_eq_inner_cross3_left, hcross_eq s hs,
        ← InnerProductGeometry.tripleProduct3_eq_inner_cross3_left,
        show deriv (deriv γ) s = deriv (deriv β) s + inner ℝ (deriv (deriv γ) s) w₀ • w₀ from
          by rw [hddβ s hs, sub_add_cancel],
        InnerProductGeometry.tripleProduct3_add_right,
        InnerProductGeometry.tripleProduct3_smul_right,
        InnerProductGeometry.tripleProduct3_self_right, mul_zero, add_zero]
    have hdet_v : det3 (ParametricSurface.paramTangent X p 0).ofLp
        (ParametricSurface.paramTangent X p 1).ofLp v.ofLp =
        InnerProductGeometry.tripleProduct3 (deriv β s) w₀ v := by
      rw [hp0, hp1, det3_ofLp_eq_tripleProduct3,
        InnerProductGeometry.tripleProduct3_eq_inner_cross3_left, hcross_eq s hs,
        ← InnerProductGeometry.tripleProduct3_eq_inner_cross3_left]
    have hXv_ne : inner ℝ (X p) v ≠ 0 := ((mem_euclideanHalfSpace_iff v (X p)).mp hhalf).ne'
    dsimp only at hpde
    rw [hdisc, hG, one_mul, hdet_Xss, hp01, WithLp.ofLp_zero, det3_zero_right, mul_zero,
      sub_zero, hp11, WithLp.ofLp_zero, det3_zero_right, mul_zero, add_zero, hdet_v] at hpde
    have hmul := congrArg (fun x ↦ inner ℝ (X p) v * x) hpde
    field_simp [hXv_ne] at hmul
    linarith
  have hprod_zero : ∀ s ∈ I,
      inner ℝ w₀ v *
        InnerProductGeometry.tripleProduct3 (deriv β s) w₀ (deriv (deriv β) s) = 0 := by
    intro s hs
    have hdiff_X : X (toLp 2 ![s, t₁]) - X (toLp 2 ![s, t₂]) = (t₁ - t₂) • w₀ := by
      simp [X, ruledSurface_apply, sub_smul]
    have hin : inner ℝ (X (toLp 2 ![s, t₁])) v - inner ℝ (X (toLp 2 ![s, t₂])) v =
        (t₁ - t₂) * inner ℝ w₀ v := by
      rw [← inner_sub_left, hdiff_X, real_inner_smul_left]
    have hsub : (t₁ - t₂) * (inner ℝ w₀ v *
        InnerProductGeometry.tripleProduct3 (deriv β s) w₀ (deriv (deriv β) s)) = 0 := by
      linear_combination hpde_s s hs t₁ ht₁ - hpde_s s hs t₂ ht₂ -
        InnerProductGeometry.tripleProduct3 (deriv β s) w₀ (deriv (deriv β) s) * hin
    exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr htne)
  by_cases hwv : inner ℝ w₀ v = 0
  · left
    refine ⟨w₀, β, hw₀, hwv, hβ_cd, ⟨hw₀, hwv, fun s hs ↦ ?_⟩, fun s hs t _ ↦ ?_⟩
    · have hhalf := (haux (toLp 2 ![s, t₁]) ⟨hs, ht₁⟩).2.1
      have hXeq : X (toLp 2 ![s, t₁]) = β s + (t₁ + inner ℝ (γ s) w₀) • w₀ := by
        simp only [X, ruledSurface_apply, β, add_smul, sub_add_eq_add_sub]; abel
      have hXv : inner ℝ (X (toLp 2 ![s, t₁])) v = inner ℝ (β s) v := by
        rw [hXeq, inner_add_left, real_inner_smul_left, hwv, mul_zero, add_zero]
      have hβv_pos : 0 < inner ℝ (β s) v := hXv ▸ (mem_euclideanHalfSpace_iff v _).mp hhalf
      refine ⟨hnorm_dβ_pos s hs, hdβ_orth s hs, hβv_pos, ?_⟩
      have hp := hpde_s s hs t₁ ht₁
      rw [hXv] at hp
      have htp_lhs : InnerProductGeometry.tripleProduct3 (deriv β s) w₀ (deriv (deriv β) s) =
          ‖deriv β s‖ * inner ℝ (planeUnitNormal3 w₀ β s) (deriv (deriv β) s) := by
        rw [planeUnitNormal3_def, real_inner_smul_left,
          ← InnerProductGeometry.tripleProduct3_eq_inner_cross3_left,
          mul_inv_cancel_left₀ (norm_ne_zero_iff.mpr (hnorm_dβ_pos s hs))]
      have htp_rhs : InnerProductGeometry.tripleProduct3 (deriv β s) w₀ v =
          ‖deriv β s‖ * inner ℝ (planeUnitNormal3 w₀ β s) v := by
        rw [planeUnitNormal3_def, real_inner_smul_left,
          ← InnerProductGeometry.tripleProduct3_eq_inner_cross3_left,
          mul_inv_cancel_left₀ (norm_ne_zero_iff.mpr (hnorm_dβ_pos s hs))]
      rw [htp_lhs, htp_rhs] at hp
      have hn0 : ‖deriv β s‖ ≠ 0 := norm_ne_zero_iff.mpr (hnorm_dβ_pos s hs)
      have hscaled : ‖deriv β s‖ * (inner ℝ (β s) v *
          inner ℝ (planeUnitNormal3 w₀ β s) (deriv (deriv β) s) -
          α * ‖deriv β s‖ ^ 2 * inner ℝ (planeUnitNormal3 w₀ β s) v) = 0 := by
        linear_combination hp
      have hlin := (mul_eq_zero.mp hscaled).resolve_left hn0
      rw [planeSignedCurvature3_def]
      field_simp [hn0, hβv_pos.ne']
      linarith
    · refine ⟨t + inner ℝ (γ s) w₀, ?_⟩
      simp only [ruledSurface_apply, β, add_smul, sub_add_eq_add_sub]; abel
  · right
    have htriple0 : ∀ s ∈ I,
        InnerProductGeometry.tripleProduct3 (deriv β s) w₀ (deriv (deriv β) s) = 0 :=
      fun s hs ↦ (mul_eq_zero.mp (hprod_zero s hs)).resolve_left hwv
    let n : ℝ → ℝ³ := fun s ↦ planeUnitNormal3 w₀ β s
    have hn_norm : ∀ s ∈ I, ‖n s‖ = 1 := fun s hs ↦ by
      dsimp only [n]
      rw [planeUnitNormal3_def, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
        InnerProductGeometry.norm_cross3_of_inner_eq_zero (hdβ_orth s hs), hw₀, mul_one,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hnorm_dβ_pos s hs))]
    have hn_cd : ContDiffOn ℝ 1 n I := by
      have hd_cd : ContDiffOn ℝ 1 (deriv β) I :=
        hβ_cd.deriv_of_isOpen hI_open (m := 1) (by norm_num)
      have hcr_cd : ContDiffOn ℝ 1 (fun s ↦ InnerProductGeometry.cross3 (deriv β s) w₀) I := by
        have hcomp : (fun s ↦ InnerProductGeometry.cross3 (deriv β s) w₀) =
            fun s ↦ toLp 2 (ofLp (deriv β s) ⨯₃ ofLp w₀) :=
          funext fun s ↦ InnerProductGeometry.cross3_def _ _
        rw [hcomp, contDiffOn_euclidean]
        intro i; fin_cases i <;> dsimp [cross_apply]
        · exact ((contDiffOn_euclidean.mp hd_cd 1).mul contDiffOn_const).sub
            ((contDiffOn_euclidean.mp hd_cd 2).mul contDiffOn_const)
        · exact ((contDiffOn_euclidean.mp hd_cd 2).mul contDiffOn_const).sub
            ((contDiffOn_euclidean.mp hd_cd 0).mul contDiffOn_const)
        · exact ((contDiffOn_euclidean.mp hd_cd 0).mul contDiffOn_const).sub
            ((contDiffOn_euclidean.mp hd_cd 1).mul contDiffOn_const)
      exact ((hd_cd.norm ℝ hnorm_dβ_pos).inv fun s hs ↦
        norm_ne_zero_iff.mpr (hnorm_dβ_pos s hs)).smul hcr_cd
    have hn_deriv0 : ∀ s ∈ I, deriv n s = 0 := fun s hs ↦ by
      have hndiff : DifferentiableAt ℝ n s :=
        (hn_cd.contDiffAt (hI_open.mem_nhds hs)).differentiableAt one_ne_zero
      have hn_w0 : ∀ r ∈ I, inner ℝ (n r) w₀ = 0 := fun r _ ↦ by
        simp [n, planeUnitNormal3_def, real_inner_smul_left]
      have hn_dβ : ∀ r ∈ I, inner ℝ (n r) (deriv β r) = 0 := fun r _ ↦ by
        simp [n, planeUnitNormal3_def, real_inner_smul_left]
      have hdn_n : inner ℝ (deriv n s) (n s) = 0 :=
        deriv_eq_zero_of_inner_const_nhds hndiff
          (Filter.eventually_of_mem (hI_open.mem_nhds hs) hn_norm)
      have hdn_w0 : inner ℝ (deriv n s) w₀ = 0 :=
        deriv_eq_zero_of_inner_zero_nhds hndiff
          (Filter.eventually_of_mem (hI_open.mem_nhds hs) hn_w0)
      have hdn_dβ : inner ℝ (deriv n s) (deriv β s) = 0 := by
        have hdβd := differentiableAt_deriv_of_contDiffOn hI_open hβ_cd hs
        have h0 : HasDerivAt (fun r ↦ inner ℝ (n r) (deriv β r)) 0 s :=
          (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq
            (Filter.eventually_of_mem (hI_open.mem_nhds hs) hn_dβ)
        have h1 := hndiff.hasDerivAt.inner ℝ hdβd.hasDerivAt
        have hndd : inner ℝ (n s) (deriv (deriv β) s) = 0 := by
          dsimp only [n]
          rw [planeUnitNormal3_def, real_inner_smul_left,
            ← InnerProductGeometry.tripleProduct3_eq_inner_cross3_left, htriple0 s hs, mul_zero]
        linarith [h1.unique h0]
      let T := ‖deriv β s‖⁻¹ • deriv β s
      have hfr : InnerProductGeometry.IsRightHandedFrame3 T w₀ (n s) := by
        refine (InnerProductGeometry.isRightHandedFrame3_iff T w₀ (n s)).mpr ⟨?_, hw₀, ?_, ?_⟩
        · rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
            inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hnorm_dβ_pos s hs))]
        · simp [T, real_inner_smul_left, hdβ_orth s hs]
        · simp [n, planeUnitNormal3_def, T, InnerProductGeometry.cross3_smul_left]
      have hexp := hfr.eq_inner_smul_add (deriv n s)
      have hdn_T : inner ℝ T (deriv n s) = 0 := by
        rw [real_inner_comm, real_inner_smul_right, hdn_dβ, mul_zero]
      rw [hdn_T, real_inner_comm (deriv n s) w₀, hdn_w0, real_inner_comm (deriv n s) (n s),
        hdn_n] at hexp
      simpa using hexp
    obtain ⟨s₀, hs₀⟩ := hI_ne
    have hn_const : ∀ s ∈ I, n s = n s₀ := fun s hs ↦
      hI_open.is_const_of_deriv_eq_zero hI_conn (hn_cd.differentiableOn one_ne_zero)
        hn_deriv0 hs hs₀
    let n₀ : ℝ³ := n s₀
    have hn₀_norm : ‖n₀‖ = 1 := hn_norm s₀ hs₀
    have hn₀_w0 : inner ℝ w₀ n₀ = 0 := by
      simp [n₀, n, planeUnitNormal3_def, real_inner_smul_right]
    have hβn₀_const : ∀ s ∈ I, inner ℝ (β s) n₀ = inner ℝ (β s₀) n₀ := fun s hs ↦ by
      refine hI_open.is_const_of_deriv_eq_zero hI_conn
        (f := fun r ↦ inner ℝ (β r) n₀)
        ((hβ_cd.differentiableOn (by norm_num)).inner ℝ (differentiableOn_const n₀))
        (fun r hr ↦ ?_) hs hs₀
      have hβr := (hβ_cd.contDiffAt (hI_open.mem_nhds hr)).differentiableAt (by norm_num)
      have horth : inner ℝ (deriv β r) n₀ = 0 := by
        change inner ℝ (deriv β r) (n s₀) = 0
        rw [← hn_const r hr]
        simp [n, planeUnitNormal3_def, real_inner_smul_right]
      simpa [horth] using (contDiffAt_inner_const_deriv hβr (v := n₀)).deriv
    have hX_plane : ∀ p ∈ U, inner ℝ (X p) n₀ = inner ℝ (β s₀) n₀ := fun p hp ↦ by
      have hXp : X p = β (p 0) + (p 1 + inner ℝ (γ (p 0)) w₀) • w₀ := by
        simp only [X, ruledSurface_def, β, add_smul, sub_add_eq_add_sub]; abel
      rw [hXp, inner_add_left, real_inner_smul_left, hn₀_w0, mul_zero, add_zero,
        hβn₀_const (p 0) hp.1]
    refine ⟨⟨n₀, inner ℝ (β s₀) n₀, hn₀_norm, hX_plane⟩, fun hα ↦ ?_⟩
    have hp := hpde_s s₀ hs₀ t₁ ht₁
    rw [htriple0 s₀ hs₀, mul_zero] at hp
    have htp_eq : InnerProductGeometry.tripleProduct3 (deriv β s₀) w₀ v =
        ‖deriv β s₀‖ * inner ℝ n₀ v := by
      dsimp only [n₀, n]
      rw [planeUnitNormal3_def, real_inner_smul_left,
        ← InnerProductGeometry.tripleProduct3_eq_inner_cross3_left,
        mul_inv_cancel_left₀ (norm_ne_zero_iff.mpr (hnorm_dβ_pos s₀ hs₀))]
    rw [htp_eq] at hp
    have hn0 : ‖deriv β s₀‖ ≠ 0 := norm_ne_zero_iff.mpr (hnorm_dβ_pos s₀ hs₀)
    have hmul' : (α * ‖deriv β s₀‖ ^ 2 * ‖deriv β s₀‖) * inner ℝ n₀ v = 0 := by
      linarith [hp.symm]
    exact ⟨n₀, inner ℝ (β s₀) n₀, hn₀_norm,
      (mul_eq_zero.mp hmul').resolve_left (mul_ne_zero (mul_ne_zero hα (pow_ne_zero 2 hn0)) hn0),
      hX_plane⟩

end CylindricalClassification

/-! ### 3. Non-Cylindrical Spherical Frame and Polynomial Reduction -/

section NonCylindricalFrame

/-- Scalar triple product $P(s) = (w(s), w'(s), \gamma'(s))$ for a Euclidean ruled surface. -/
def euclideanP (γ w : ℝ → ℝ³) (s : ℝ) : ℝ :=
  InnerProductGeometry.tripleProduct3 (w s) (deriv w s) (deriv γ s)

/-- Definitional unfolding of `euclideanP`. -/
theorem euclideanP_def (γ w : ℝ → ℝ³) (s : ℝ) :
    euclideanP γ w s = InnerProductGeometry.tripleProduct3 (w s) (deriv w s) (deriv γ s) := by
  rfl

/-- Scalar triple product $Q(s) = (w(s), w'(s), w''(s))$ for a Euclidean ruled surface. -/
def euclideanQ (w : ℝ → ℝ³) (s : ℝ) : ℝ :=
  InnerProductGeometry.tripleProduct3 (w s) (deriv w s) (deriv (deriv w) s)

/-- Definitional unfolding of `euclideanQ`. -/
theorem euclideanQ_def (w : ℝ → ℝ³) (s : ℝ) :
    euclideanQ w s = InnerProductGeometry.tripleProduct3 (w s) (deriv w s) (deriv (deriv w) s) :=
  by rfl

private lemma euclidean_noncylindrical_frame_algebra {γ w : ℝ → ℝ³} {I : Set ℝ}
    (hI : IsOpen I) (hw : ContDiffOn ℝ 3 w I)
    (hw1 : ∀ s ∈ I, ‖w s‖ = 1) (hdw1 : ∀ s ∈ I, ‖deriv w s‖ = 1)
    (hstr : ∀ s ∈ I, inner ℝ (deriv γ s) (deriv w s) = 0) :
    ∀ s ∈ I,
      let p₀ := inner ℝ (deriv γ s) (w s)
      let P := euclideanP γ w s
      let Q := euclideanQ w s
      let e := InnerProductGeometry.cross3 (w s) (deriv w s)
      InnerProductGeometry.IsRightHandedFrame3 (w s) (deriv w s) e ∧
        deriv γ s = p₀ • w s + P • e ∧
        deriv (deriv w) s = -w s + Q • e ∧
        InnerProductGeometry.cross3 (w s) (deriv (deriv w) s) = -Q • deriv w s := by
  intro s hs
  have hwd := (hw.contDiffAt (hI.mem_nhds hs)).differentiableAt (by norm_num)
  have hdwd := differentiableAt_deriv_of_contDiffOn hI (hw.of_le (by norm_num)) hs
  have hww' : inner ℝ (w s) (deriv w s) = 0 := by
    rw [real_inner_comm]
    exact deriv_eq_zero_of_inner_const_nhds hwd (Filter.eventually_of_mem (hI.mem_nhds hs) hw1)
  have hev_ww' : (fun r ↦ inner ℝ (w r) (deriv w r)) =ᶠ[nhds s] 0 := by
    filter_upwards [hI.mem_nhds hs] with r hr
    have hrd := (hw.contDiffAt (hI.mem_nhds hr)).differentiableAt (by norm_num)
    rw [real_inner_comm]
    exact deriv_eq_zero_of_inner_const_nhds hrd (Filter.eventually_of_mem (hI.mem_nhds hr) hw1)
  have hw''_w : inner ℝ (deriv (deriv w) s) (w s) = -1 := by
    have h0 : HasDerivAt (fun r ↦ inner ℝ (w r) (deriv w r)) 0 s :=
      (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hev_ww'
    have h1 := hwd.hasDerivAt.inner ℝ hdwd.hasDerivAt
    have hsq : inner ℝ (deriv w s) (deriv w s) = 1 := by
      rw [real_inner_self_eq_norm_sq, hdw1 s hs, one_pow]
    linarith [h1.unique h0, real_inner_comm (w s) (deriv (deriv w) s)]
  have hw''_w' : inner ℝ (deriv (deriv w) s) (deriv w s) = 0 :=
    deriv_eq_zero_of_inner_const_nhds hdwd (Filter.eventually_of_mem (hI.mem_nhds hs) hdw1)
  have hfr : InnerProductGeometry.IsRightHandedFrame3 (w s) (deriv w s)
      (InnerProductGeometry.cross3 (w s) (deriv w s)) :=
    (InnerProductGeometry.isRightHandedFrame3_iff _ _ _).mpr ⟨hw1 s hs, hdw1 s hs, hww', rfl⟩
  have hdγ_exp : deriv γ s =
      inner ℝ (deriv γ s) (w s) • w s +
        euclideanP γ w s • InnerProductGeometry.cross3 (w s) (deriv w s) := by
    have hexp := hfr.eq_inner_smul_add (deriv γ s)
    rw [real_inner_comm (deriv γ s) (w s), real_inner_comm (deriv γ s) (deriv w s),
      hstr s hs, zero_smul, add_zero,
      ← InnerProductGeometry.tripleProduct3_eq_inner_cross3_left, ← euclideanP_def] at hexp
    exact hexp
  have hw''_exp : deriv (deriv w) s =
      -w s + euclideanQ w s • InnerProductGeometry.cross3 (w s) (deriv w s) := by
    have hexp := hfr.eq_inner_smul_add (deriv (deriv w) s)
    rw [real_inner_comm (deriv (deriv w) s) (w s), hw''_w, neg_one_smul,
      real_inner_comm (deriv (deriv w) s) (deriv w s), hw''_w', zero_smul, add_zero,
      ← InnerProductGeometry.tripleProduct3_eq_inner_cross3_left, ← euclideanQ_def] at hexp
    exact hexp
  have hw''_cross : InnerProductGeometry.cross3 (w s) (deriv (deriv w) s) =
      -euclideanQ w s • deriv w s := by
    conv_lhs => rw [hw''_exp]
    rw [InnerProductGeometry.cross3_add_right, InnerProductGeometry.cross3_neg_right,
      InnerProductGeometry.cross3_self, neg_zero, zero_add,
      InnerProductGeometry.cross3_smul_right, hfr.cross3_t_b, smul_neg, neg_smul]
  exact ⟨hfr, hdγ_exp, hw''_exp, hw''_cross⟩

private lemma euclidean_P_deriv_eq_tripleProduct3 {γ w : ℝ → ℝ³} {I : Set ℝ}
    (hI : IsOpen I) (hγ : ContDiffOn ℝ 2 γ I) (hw : ContDiffOn ℝ 3 w I)
    (hw1 : ∀ s ∈ I, ‖w s‖ = 1) (hdw1 : ∀ s ∈ I, ‖deriv w s‖ = 1)
    (hstr : ∀ s ∈ I, inner ℝ (deriv γ s) (deriv w s) = 0) {s : ℝ} (hs : s ∈ I) :
    deriv (euclideanP γ w) s =
      InnerProductGeometry.tripleProduct3 (w s) (deriv w s) (deriv (deriv γ) s) := by
  have ⟨_, _, _, hw''_cross⟩ := euclidean_noncylindrical_frame_algebra hI hw hw1 hdw1 hstr s hs
  have hwd := (hw.contDiffAt (hI.mem_nhds hs)).differentiableAt (by norm_num)
  have hdwd := differentiableAt_deriv_of_contDiffOn hI (hw.of_le (by norm_num)) hs
  have hdγd := differentiableAt_deriv_of_contDiffOn hI hγ hs
  have hcross_d := InnerProductGeometry.hasDerivAt_cross3 hwd.hasDerivAt hdwd.hasDerivAt
  have heq : euclideanP γ w =
      fun r ↦ inner ℝ (InnerProductGeometry.cross3 (w r) (deriv w r)) (deriv γ r) :=
    funext fun r ↦ by rw [euclideanP_def, InnerProductGeometry.tripleProduct3_eq_inner_cross3_left]
  have hd := (hcross_d.inner ℝ hdγd.hasDerivAt).deriv
  rw [← heq] at hd
  rw [hd, InnerProductGeometry.cross3_self, zero_add, hw''_cross, real_inner_smul_left,
    real_inner_comm (deriv γ s) (deriv w s), hstr s hs, mul_zero, add_zero,
    InnerProductGeometry.tripleProduct3_eq_inner_cross3_left]

private lemma ruledSurface_frame_eq {v : ℝ³} {γ w : ℝ → ℝ³} {I : Set ℝ}
    (hI : IsOpen I) (hγ : ContDiffOn ℝ 2 γ I) (hw : ContDiffOn ℝ 3 w I)
    (hw1 : ∀ s ∈ I, ‖w s‖ = 1) (hdw1 : ∀ s ∈ I, ‖deriv w s‖ = 1)
    (hstr : ∀ s ∈ I, inner ℝ (deriv γ s) (deriv w s) = 0)
    {s : ℝ} (hs : s ∈ I) (t : ℝ) :
    let p := toLp 2 ![s, t]
    let X := ruledSurface γ w
    let p₀ := inner ℝ (deriv γ s) (w s)
    let P := euclideanP γ w s
    let Q := euclideanQ w s
    let P' := deriv (euclideanP γ w) s
    let e := InnerProductGeometry.cross3 (w s) (deriv w s)
    let xs : ℝ³ := p₀ • w s + t • deriv w s + P • e
    let xt : ℝ³ := w s
    let xss : ℝ³ := deriv (deriv γ) s + t • (-w s + Q • e)
    let xst : ℝ³ := deriv w s
    ParametricSurface.paramTangent X p 0 = xs ∧
      ParametricSurface.paramTangent X p 1 = xt ∧
      ParametricSurface.paramSecondDeriv X p 0 0 = xss ∧
      ParametricSurface.paramSecondDeriv X p 0 1 = xst ∧
      ParametricSurface.paramSecondDeriv X p 1 1 = 0 ∧
      ParametricSurface.firstFundForm X p 0 0 = p₀ ^ 2 + P ^ 2 + t ^ 2 ∧
      ParametricSurface.firstFundForm X p 0 1 = p₀ ∧
      ParametricSurface.firstFundForm X p 1 1 = 1 ∧
      ParametricSurface.firstFundForm X p 0 0 * ParametricSurface.firstFundForm X p 1 1 -
        ParametricSurface.firstFundForm X p 0 1 ^ 2 = P ^ 2 + t ^ 2 ∧
      det3 xs.ofLp xt.ofLp xst.ofLp = P ∧
      det3 xs.ofLp xt.ofLp xss.ofLp = p₀ * P - P ^ 2 * Q - P' * t - Q * t ^ 2 ∧
      det3 xs.ofLp xt.ofLp v.ofLp = P * inner ℝ (deriv w s) v - t * inner ℝ e v := by
  have ⟨hfr, hdγ_exp, hw''_exp, _⟩ :=
    euclidean_noncylindrical_frame_algebra hI hw hw1 hdw1 hstr s hs
  have hP' := euclidean_P_deriv_eq_tripleProduct3 hI hγ hw hw1 hdw1 hstr hs
  have hγ2 := hγ.contDiffAt (hI.mem_nhds hs)
  have hw2 : ContDiffAt ℝ 2 w s := (hw.contDiffAt (hI.mem_nhds hs)).of_le (by norm_num)
  have hγ1 := hγ2.differentiableAt (by norm_num)
  have hw1d := hw2.differentiableAt (by norm_num)
  have hp0 : ParametricSurface.paramTangent (ruledSurface γ w) (toLp 2 ![s, t]) 0 =
      inner ℝ (deriv γ s) (w s) • w s + t • deriv w s +
        euclideanP γ w s • InnerProductGeometry.cross3 (w s) (deriv w s) := by
    rw [paramTangent_ruledSurface hγ1 hw1d 0]
    change deriv γ s + t • deriv w s = _
    conv_lhs => rw [hdγ_exp]
    abel
  have hp1 : ParametricSurface.paramTangent (ruledSurface γ w) (toLp 2 ![s, t]) 1 = w s := by
    rw [paramTangent_ruledSurface hγ1 hw1d 1]; rfl
  have hp00 : ParametricSurface.paramSecondDeriv (ruledSurface γ w) (toLp 2 ![s, t]) 0 0 =
      deriv (deriv γ) s +
        t • (-w s + euclideanQ w s • InnerProductGeometry.cross3 (w s) (deriv w s)) := by
    rw [paramSecondDeriv_ruledSurface hγ2 hw2 0 0]
    change deriv (deriv γ) s + t • deriv (deriv w) s = _
    rw [hw''_exp]
  have hp01 : ParametricSurface.paramSecondDeriv (ruledSurface γ w) (toLp 2 ![s, t]) 0 1 =
      deriv w s := by
    rw [paramSecondDeriv_ruledSurface hγ2 hw2 0 1]; rfl
  have hp11 : ParametricSurface.paramSecondDeriv (ruledSurface γ w) (toLp 2 ![s, t]) 1 1 = 0 := by
    rw [paramSecondDeriv_ruledSurface hγ2 hw2 1 1]
  have hE : ParametricSurface.firstFundForm (ruledSurface γ w) (toLp 2 ![s, t]) 0 0 =
      inner ℝ (deriv γ s) (w s) ^ 2 + euclideanP γ w s ^ 2 + t ^ 2 := by
    rw [ParametricSurface.firstFundForm_apply, hp0]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      hfr.inner_t_t, hfr.inner_t_n, hfr.inner_t_b, hfr.inner_n_t, hfr.inner_n_n, hfr.inner_n_b,
      hfr.inner_b_t, hfr.inner_b_n, hfr.inner_b_b]
    ring
  have hF : ParametricSurface.firstFundForm (ruledSurface γ w) (toLp 2 ![s, t]) 0 1 =
      inner ℝ (deriv γ s) (w s) := by
    rw [ParametricSurface.firstFundForm_apply, hp0, hp1]
    simp only [inner_add_left, real_inner_smul_left, hfr.inner_t_t, hfr.inner_n_t, hfr.inner_b_t]
    ring
  have hG : ParametricSurface.firstFundForm (ruledSurface γ w) (toLp 2 ![s, t]) 1 1 = 1 := by
    rw [ParametricSurface.firstFundForm_apply, hp1, hfr.inner_t_t]
  have hdisc : ParametricSurface.firstFundForm (ruledSurface γ w) (toLp 2 ![s, t]) 0 0 *
        ParametricSurface.firstFundForm (ruledSurface γ w) (toLp 2 ![s, t]) 1 1 -
        ParametricSurface.firstFundForm (ruledSurface γ w) (toLp 2 ![s, t]) 0 1 ^ 2 =
      euclideanP γ w s ^ 2 + t ^ 2 := by
    rw [hE, hF, hG]; ring
  have hcross_xst :
      InnerProductGeometry.cross3
        (inner ℝ (deriv γ s) (w s) • w s + t • deriv w s +
          euclideanP γ w s • InnerProductGeometry.cross3 (w s) (deriv w s)) (w s) =
        euclideanP γ w s • deriv w s - t • InnerProductGeometry.cross3 (w s) (deriv w s) := by
    rw [InnerProductGeometry.cross3_add_left, InnerProductGeometry.cross3_add_left,
      InnerProductGeometry.cross3_smul_left, InnerProductGeometry.cross3_smul_left,
      InnerProductGeometry.cross3_smul_left, InnerProductGeometry.cross3_self, smul_zero,
      zero_add, hfr.cross3_n_t, hfr.cross3_b_t]
    module
  have hdet_xst : det3 (inner ℝ (deriv γ s) (w s) • w s + t • deriv w s +
        euclideanP γ w s • InnerProductGeometry.cross3 (w s) (deriv w s)).ofLp
        (w s).ofLp (deriv w s).ofLp = euclideanP γ w s := by
    rw [det3_ofLp_eq_tripleProduct3, InnerProductGeometry.tripleProduct3_eq_inner_cross3_left,
      hcross_xst, inner_sub_left, real_inner_smul_left, real_inner_smul_left, hfr.inner_n_n,
      hfr.inner_b_n]
    ring
  have hdet_xss : det3 (inner ℝ (deriv γ s) (w s) • w s + t • deriv w s +
        euclideanP γ w s • InnerProductGeometry.cross3 (w s) (deriv w s)).ofLp
        (w s).ofLp (deriv (deriv γ) s + t • (-w s + euclideanQ w s •
          InnerProductGeometry.cross3 (w s) (deriv w s))).ofLp =
      inner ℝ (deriv γ s) (w s) * euclideanP γ w s -
        euclideanP γ w s ^ 2 * euclideanQ w s - deriv (euclideanP γ w) s * t -
        euclideanQ w s * t ^ 2 := by
    have hdd_w' : inner ℝ (deriv w s) (deriv (deriv γ) s) =
        inner ℝ (deriv γ s) (w s) - euclideanP γ w s * euclideanQ w s := by
      have hdwd := differentiableAt_deriv_of_contDiffOn hI (hw.of_le (by norm_num)) hs
      have hdγ2d := differentiableAt_deriv_of_contDiffOn hI hγ hs
      have h0 : HasDerivAt (fun r ↦ inner ℝ (deriv γ r) (deriv w r)) 0 s :=
        (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq
          (Filter.eventually_of_mem (hI.mem_nhds hs) hstr)
      have h1 := hdγ2d.hasDerivAt.inner ℝ hdwd.hasDerivAt
      have hdγ_w'' : inner ℝ (deriv γ s) (deriv (deriv w) s) =
          -inner ℝ (deriv γ s) (w s) + euclideanP γ w s * euclideanQ w s := by
        conv_lhs => rw [hdγ_exp, hw''_exp]
        simp only [inner_add_left, inner_add_right, inner_neg_right, real_inner_smul_left,
          real_inner_smul_right, hfr.inner_t_t, hfr.inner_t_b, hfr.inner_b_t, hfr.inner_b_b]
        ring
      have hsum := h1.unique h0
      rw [real_inner_comm (deriv w s) (deriv (deriv γ) s)] at hsum
      linarith
    rw [det3_ofLp_eq_tripleProduct3, InnerProductGeometry.tripleProduct3_eq_inner_cross3_left,
      hcross_xst]
    simp only [inner_sub_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      inner_neg_right, hfr.inner_n_t, hfr.inner_n_b, hfr.inner_b_t, hfr.inner_b_b, hP',
      InnerProductGeometry.tripleProduct3_eq_inner_cross3_left, hdd_w']
    ring
  have hdet_v : det3 (inner ℝ (deriv γ s) (w s) • w s + t • deriv w s +
        euclideanP γ w s • InnerProductGeometry.cross3 (w s) (deriv w s)).ofLp
        (w s).ofLp v.ofLp =
      euclideanP γ w s * inner ℝ (deriv w s) v -
        t * inner ℝ (InnerProductGeometry.cross3 (w s) (deriv w s)) v := by
    rw [det3_ofLp_eq_tripleProduct3, InnerProductGeometry.tripleProduct3_eq_inner_cross3_left,
      hcross_xst, inner_sub_left, real_inner_smul_left, real_inner_smul_left]
  exact ⟨hp0, hp1, hp00, hp01, hp11, hE, hF, hG, hdisc, hdet_xst, hdet_xss, hdet_v⟩

/-- **Non-cylindrical Euclidean impossibility** (Eqs. `\eqref{teo1.8}`–`\eqref{teo1.19}`):
in the normalized spherical-arc-length and striction frame
($\|w\| = 1$, $\|w'\| = 1$, $\langle \gamma', w' \rangle = 0$), no regular $C^2$/$C^3$ ruled
surface with $\alpha \neq 0$ and $P(s) \neq 0$ can be $\alpha$-singular minimal in direction
$\vec{v}$ ($\|\vec{v}\| = 1$) over $I \times J$. -/
theorem euclidean_noncylindrical_impossible {α : ℝ} (hα : α ≠ 0) {v : ℝ³} (hv : ‖v‖ = 1)
    {γ w : ℝ → ℝ³} {I J : Set ℝ} (hI : IsOpen I) (hI_ne : I.Nonempty)
    (hJ_open : IsOpen J) (hJ_ne : J.Nonempty)
    (hγ : ContDiffOn ℝ 2 γ I) (hw : ContDiffOn ℝ 3 w I)
    (hw1 : ∀ s ∈ I, ‖w s‖ = 1) (hdw1 : ∀ s ∈ I, ‖deriv w s‖ = 1)
    (hstr : ∀ s ∈ I, inner ℝ (deriv γ s) (deriv w s) = 0)
    (hP_ne : ∀ s ∈ I, euclideanP γ w s ≠ 0)
    (hsm : IsSingularMinimalOn α v (ruledSurface γ w) {p : ℝ² | p 0 ∈ I ∧ p 1 ∈ J}) :
    False := by
  let X := ruledSurface γ w
  let U : Set ℝ² := {p : ℝ² | p 0 ∈ I ∧ p 1 ∈ J}
  have hX_cd : ∀ p ∈ U, ContDiffAt ℝ 2 X p := fun p hp ↦
    contDiffAt_ruledSurface (hγ.contDiffAt (hI.mem_nhds hp.1))
      ((hw.contDiffAt (hI.mem_nhds hp.1)).of_le (by norm_num))
  have haux := (isSingularMinimalOn_iff_euclideanAuxEqOn hX_cd).mp hsm
  have hJ_inf : J.Infinite := by
    obtain ⟨t₀, ht₀⟩ := hJ_ne
    obtain ⟨r, hr0, hbr⟩ := Metric.isOpen_iff.mp hJ_open t₀ ht₀
    exact (Set.Ioo_infinite (by linarith : t₀ - r < t₀ + r)).mono
      (by rwa [← Real.ball_eq_Ioo])
  have hA : ∀ s ∈ I,
      let p₀ := inner ℝ (deriv γ s) (w s)
      let P := euclideanP γ w s
      let Q := euclideanQ w s
      let P' := deriv (euclideanP γ w) s
      let e := InnerProductGeometry.cross3 (w s) (deriv w s)
      let wv := inner ℝ (w s) v
      let w'v := inner ℝ (deriv w s) v
      let ev := inner ℝ e v
      let γv := inner ℝ (γ s) v
      ((p₀ * P + P ^ 2 * Q) * γv + α * P ^ 3 * w'v = 0) ∧
        (-α * P ^ 2 * ev + (p₀ * P + P ^ 2 * Q) * wv + P' * γv = 0) ∧
        (α * P * w'v + Q * γv + P' * wv = 0) ∧
        (-α * ev + Q * wv = 0) := fun s hs ↦ by
    refine cubic_eq_zero_coeffs hJ_inf fun t ht ↦ ?_
    obtain ⟨_, hhalf, hpde⟩ := haux (toLp 2 ![s, t]) ⟨hs, ht⟩
    obtain ⟨hp0, hp1, hp00, hp01, hp11, hE, hF, hG, hdisc, hdet_xst, hdet_xss, hdet_v⟩ :=
      ruledSurface_frame_eq (v := v) hI hγ hw hw1 hdw1 hstr hs t
    have hXv : inner ℝ (X (toLp 2 ![s, t])) v = inner ℝ (γ s) v + t * inner ℝ (w s) v := by
      simp [X, ruledSurface_apply, inner_add_left, real_inner_smul_left]
    have hXv_ne : inner ℝ (X (toLp 2 ![s, t])) v ≠ 0 :=
      ((mem_euclideanHalfSpace_iff v _).mp hhalf).ne'
    dsimp only at hpde
    rw [hdisc, hp0, hp1, hp00, hp01, hp11, hE, hF, hG, hdet_xst, hdet_xss, hdet_v,
      WithLp.ofLp_zero, det3_zero_right, mul_zero, add_zero] at hpde
    have hmul := congrArg (fun x ↦ inner ℝ (X (toLp 2 ![s, t])) v * x) hpde
    dsimp only at hmul
    rw [hXv] at hmul
    have hrhs : (inner ℝ (γ s) v + t * inner ℝ (w s) v) *
        (α * ((euclideanP γ w s ^ 2 + t ^ 2) / (inner ℝ (γ s) v + t * inner ℝ (w s) v)) *
          (euclideanP γ w s * inner ℝ (deriv w s) v -
            t * inner ℝ (InnerProductGeometry.cross3 (w s) (deriv w s)) v)) =
        α * (euclideanP γ w s ^ 2 + t ^ 2) *
          (euclideanP γ w s * inner ℝ (deriv w s) v -
            t * inner ℝ (InnerProductGeometry.cross3 (w s) (deriv w s)) v) := by
      rw [hXv] at hXv_ne; field_simp [hXv_ne]
    rw [hrhs] at hmul
    linarith
  have hp₀_P' : ∀ s ∈ I,
      inner ℝ (deriv γ s) (w s) = 0 ∧ deriv (euclideanP γ w) s = 0 := fun s hs ↦ by
    obtain ⟨hA0, hA1, hA2, hA3⟩ := hA s hs
    obtain ⟨t₀, ht₀⟩ := hJ_ne
    have hhalf := (haux (toLp 2 ![s, t₀]) ⟨hs, ht₀⟩).2.1
    have hXv_pos : 0 < inner ℝ (γ s) v + t₀ * inner ℝ (w s) v := by
      have hXv : inner ℝ (X (toLp 2 ![s, t₀])) v = inner ℝ (γ s) v + t₀ * inner ℝ (w s) v := by
        simp [X, ruledSurface_apply, inner_add_left, real_inner_smul_left]
      exact hXv ▸ (mem_euclideanHalfSpace_iff v _).mp hhalf
    have hsum_pos : 0 < inner ℝ (γ s) v ^ 2 +
        euclideanP γ w s ^ 2 * inner ℝ (w s) v ^ 2 := by
      by_contra hle
      push Not at hle
      have h1 : inner ℝ (γ s) v ^ 2 = 0 := by
        nlinarith [sq_nonneg (inner ℝ (γ s) v),
          sq_nonneg (euclideanP γ w s * inner ℝ (w s) v)]
      have h2 : euclideanP γ w s ^ 2 * inner ℝ (w s) v ^ 2 = 0 := by
        nlinarith [sq_nonneg (inner ℝ (γ s) v),
          sq_nonneg (euclideanP γ w s * inner ℝ (w s) v)]
      have hw0 : inner ℝ (w s) v = 0 := by
        rcases mul_eq_zero.mp h2 with h | h
        · exact absurd (sq_eq_zero_iff.mp h) (hP_ne s hs)
        · exact sq_eq_zero_iff.mp h
      rw [sq_eq_zero_iff.mp h1, hw0, mul_zero, add_zero] at hXv_pos
      exact lt_irrefl 0 hXv_pos
    have hsys1 : inner ℝ (deriv γ s) (w s) * euclideanP γ w s * inner ℝ (w s) v +
        deriv (euclideanP γ w) s * inner ℝ (γ s) v = 0 := by
      linear_combination hA1 - euclideanP γ w s ^ 2 * hA3
    have hsys2 : inner ℝ (deriv γ s) (w s) * euclideanP γ w s * inner ℝ (γ s) v -
        euclideanP γ w s ^ 2 * deriv (euclideanP γ w) s * inner ℝ (w s) v = 0 := by
      linear_combination hA0 - euclideanP γ w s ^ 2 * hA2
    have hdet1 : (inner ℝ (γ s) v ^ 2 + euclideanP γ w s ^ 2 * inner ℝ (w s) v ^ 2) *
        (euclideanP γ w s * inner ℝ (deriv γ s) (w s)) = 0 := by
      linear_combination inner ℝ (γ s) v * hsys2 +
        euclideanP γ w s ^ 2 * inner ℝ (w s) v * hsys1
    have hdet2 : (inner ℝ (γ s) v ^ 2 + euclideanP γ w s ^ 2 * inner ℝ (w s) v ^ 2) *
        deriv (euclideanP γ w) s = 0 := by
      linear_combination inner ℝ (γ s) v * hsys1 - inner ℝ (w s) v * hsys2
    exact ⟨(mul_eq_zero.mp ((mul_eq_zero.mp hdet1).resolve_left hsum_pos.ne')).resolve_left
      (hP_ne s hs), (mul_eq_zero.mp hdet2).resolve_left hsum_pos.ne'⟩
  have h14 : ∀ s ∈ I,
      euclideanQ w s * inner ℝ (γ s) v = -α * euclideanP γ w s * inner ℝ (deriv w s) v :=
    fun s hs ↦ by
      obtain ⟨hA0, _, _, _⟩ := hA s hs
      rw [(hp₀_P' s hs).1, zero_mul, zero_add] at hA0
      have hmul : euclideanP γ w s ^ 2 *
          (euclideanQ w s * inner ℝ (γ s) v + α * euclideanP γ w s * inner ℝ (deriv w s) v) =
          0 := by linear_combination hA0
      linarith [(mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 2 (hP_ne s hs))]
  have h15 : ∀ s ∈ I,
      euclideanQ w s * inner ℝ (w s) v =
        α * inner ℝ (InnerProductGeometry.cross3 (w s) (deriv w s)) v := fun s hs ↦ by
    obtain ⟨_, _, _, hA3⟩ := hA s hs; linarith
  have h16 : ∀ s ∈ I,
      euclideanP γ w s * inner ℝ (deriv w s) v * inner ℝ (w s) v +
        inner ℝ (InnerProductGeometry.cross3 (w s) (deriv w s)) v * inner ℝ (γ s) v = 0 :=
    fun s hs ↦ by
      by_cases hQ0 : euclideanQ w s = 0
      · obtain ⟨hA0, _, _, hA3⟩ := hA s hs
        rw [(hp₀_P' s hs).1, hQ0] at hA0
        rw [hQ0] at hA3
        simp only [zero_mul, mul_zero, add_zero, zero_add] at hA0 hA3
        have hw'v : inner ℝ (deriv w s) v = 0 :=
          (mul_eq_zero.mp hA0).resolve_left (mul_ne_zero hα (pow_ne_zero 3 (hP_ne s hs)))
        have hev : inner ℝ (InnerProductGeometry.cross3 (w s) (deriv w s)) v = 0 :=
          (mul_eq_zero.mp (neg_eq_zero.mp (by linarith [hA3]))).resolve_left hα
        rw [hw'v, hev]; ring
      · have hprod : euclideanQ w s *
            (euclideanP γ w s * inner ℝ (deriv w s) v * inner ℝ (w s) v +
              inner ℝ (InnerProductGeometry.cross3 (w s) (deriv w s)) v *
                inner ℝ (γ s) v) = 0 := by
          linear_combination euclideanP γ w s * inner ℝ (deriv w s) v * h15 s hs +
            inner ℝ (InnerProductGeometry.cross3 (w s) (deriv w s)) v * h14 s hs
        exact (mul_eq_zero.mp hprod).resolve_left hQ0
  have h17_18 : ∀ s ∈ I,
      -inner ℝ (w s) v ^ 2 +
        (1 + α) * (inner ℝ (deriv w s) v ^ 2 +
          inner ℝ (InnerProductGeometry.cross3 (w s) (deriv w s)) v ^ 2) = 0 := fun s hs ↦ by
    have h0 : HasDerivAt (fun r ↦ euclideanP γ w r * inner ℝ (deriv w r) v * inner ℝ (w r) v +
        inner ℝ (InnerProductGeometry.cross3 (w r) (deriv w r)) v * inner ℝ (γ r) v) 0 s :=
      (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (hI.mem_nhds hs) h16)
    have hwd := (hw.contDiffAt (hI.mem_nhds hs)).differentiableAt (by norm_num)
    have hdwd := differentiableAt_deriv_of_contDiffOn hI (hw.of_le (by norm_num)) hs
    have hγd := (hγ.contDiffAt (hI.mem_nhds hs)).differentiableAt (by norm_num)
    have hPd : HasDerivAt (euclideanP γ w) 0 s := by
      have heq : euclideanP γ w =
          fun r ↦ inner ℝ (InnerProductGeometry.cross3 (w r) (deriv w r)) (deriv γ r) :=
        funext fun r ↦ by
          rw [euclideanP_def, InnerProductGeometry.tripleProduct3_eq_inner_cross3_left]
      have hcr := InnerProductGeometry.hasDerivAt_cross3 hwd.hasDerivAt hdwd.hasDerivAt
      have hdγd := differentiableAt_deriv_of_contDiffOn hI hγ hs
      have hdiff : DifferentiableAt ℝ (euclideanP γ w) s := by
        rw [heq]; exact (hcr.inner ℝ hdγd.hasDerivAt).differentiableAt
      have h := hdiff.hasDerivAt
      rwa [(hp₀_P' s hs).2] at h
    have hev_d : HasDerivAt (fun r ↦ inner ℝ (InnerProductGeometry.cross3 (w r) (deriv w r)) v)
        (inner ℝ (InnerProductGeometry.cross3 (w s) (deriv (deriv w) s)) v) s := by
      have hcr := InnerProductGeometry.hasDerivAt_cross3 hwd.hasDerivAt hdwd.hasDerivAt
      rw [InnerProductGeometry.cross3_self, zero_add] at hcr
      simpa using hcr.inner ℝ (hasDerivAt_const s v)
    have h1 := ((hPd.mul (contDiffAt_inner_const_deriv hdwd (v := v))).mul
      (contDiffAt_inner_const_deriv hwd (v := v))).add
      (hev_d.mul (contDiffAt_inner_const_deriv hγd (v := v)))
    have ⟨_, hdγ_exp, hw''_exp, hw''_cross⟩ :=
      euclidean_noncylindrical_frame_algebra hI hw hw1 hdw1 hstr s hs
    have hd1 := h1.unique h0
    dsimp only [Pi.mul_apply] at hd1
    have hw''v : inner ℝ (deriv (deriv w) s) v =
        -inner ℝ (w s) v +
          euclideanQ w s * inner ℝ (InnerProductGeometry.cross3 (w s) (deriv w s)) v := by
      conv_lhs => rw [hw''_exp]
      rw [inner_add_left, inner_neg_left, real_inner_smul_left]
    have hcrv : inner ℝ (InnerProductGeometry.cross3 (w s) (deriv (deriv w) s)) v =
        -euclideanQ w s * inner ℝ (deriv w s) v := by
      rw [hw''_cross, real_inner_smul_left]
    have hdγv : inner ℝ (deriv γ s) v =
        euclideanP γ w s * inner ℝ (InnerProductGeometry.cross3 (w s) (deriv w s)) v := by
      conv_lhs => rw [hdγ_exp, (hp₀_P' s hs).1, zero_smul, zero_add, real_inner_smul_left]
    rw [zero_mul, zero_add, hw''v, hcrv, hdγv] at hd1
    have hcombined : euclideanP γ w s *
        (-inner ℝ (w s) v ^ 2 +
          (1 + α) * (inner ℝ (deriv w s) v ^ 2 +
            inner ℝ (InnerProductGeometry.cross3 (w s) (deriv w s)) v ^ 2)) = 0 := by
      linear_combination hd1 - euclideanP γ w s * inner ℝ (InnerProductGeometry.cross3 (w s)
        (deriv w s)) v * h15 s hs + inner ℝ (deriv w s) v * h14 s hs
    exact (mul_eq_zero.mp hcombined).resolve_left (hP_ne s hs)
  have h19 : ∀ s ∈ I,
      inner ℝ (w s) v ^ 2 + inner ℝ (deriv w s) v ^ 2 +
        inner ℝ (InnerProductGeometry.cross3 (w s) (deriv w s)) v ^ 2 = 1 := fun s hs ↦ by
    have ⟨hfr, _, _, _⟩ := euclidean_noncylindrical_frame_algebra hI hw hw1 hdw1 hstr s hs
    have hnorm := congrArg (fun x ↦ inner ℝ x x) (hfr.eq_inner_smul_add v)
    rw [real_inner_self_eq_norm_sq, hv, one_pow] at hnorm
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      hfr.inner_t_t, hfr.inner_t_n, hfr.inner_t_b, hfr.inner_n_t, hfr.inner_n_n, hfr.inner_n_b,
      hfr.inner_b_t, hfr.inner_b_n, hfr.inner_b_b] at hnorm
    linarith
  have hwv_sq_eq : ∀ s ∈ I, (2 + α) * inner ℝ (w s) v ^ 2 = 1 + α := fun s hs ↦ by
    linear_combination -(h17_18 s hs) + (1 + α) * h19 s hs
  by_cases hα2 : 2 + α = 0
  · obtain ⟨s₀, hs₀⟩ := hI_ne
    have h := hwv_sq_eq s₀ hs₀; rw [hα2, zero_mul] at h; linarith
  · obtain ⟨s₀, hs₀⟩ := hI_ne
    by_cases hwv0 : inner ℝ (w s₀) v = 0
    · have h1α : 1 + α = 0 := by have h := hwv_sq_eq s₀ hs₀; rw [hwv0] at h; linarith
      have hwv_all : ∀ s ∈ I, inner ℝ (w s) v = 0 := fun s hs ↦ by
        have h := hwv_sq_eq s hs; rw [h1α] at h
        exact sq_eq_zero_iff.mp ((mul_eq_zero.mp h).resolve_left hα2)
      have hw'v0 : inner ℝ (deriv w s₀) v = 0 :=
        deriv_eq_zero_of_inner_zero_nhds ((hw.contDiffAt (hI.mem_nhds hs₀)).differentiableAt
          (by norm_num)) (Filter.eventually_of_mem (hI.mem_nhds hs₀) hwv_all)
      have hev0 : inner ℝ (InnerProductGeometry.cross3 (w s₀) (deriv w s₀)) v = 0 := by
        have h := h15 s₀ hs₀; rw [hwv_all s₀ hs₀, mul_zero] at h
        exact (mul_eq_zero.mp h.symm).resolve_left hα
      have h1 := h19 s₀ hs₀; rw [hwv0, hw'v0, hev0] at h1; norm_num at h1
    · have hwv_all : ∀ s ∈ I, inner ℝ (w s) v ≠ 0 := fun s hs h0 ↦ by
        have h1 := hwv_sq_eq s hs; have h0' := hwv_sq_eq s₀ hs₀
        rw [h0, zero_pow two_ne_zero, mul_zero] at h1; rw [← h1] at h0'
        exact hwv0 (sq_eq_zero_iff.mp ((mul_eq_zero.mp h0').resolve_left hα2))
      have hw'v_all : ∀ s ∈ I, inner ℝ (deriv w s) v = 0 := fun s hs ↦ by
        have hwd := (hw.contDiffAt (hI.mem_nhds hs)).differentiableAt (by norm_num)
        have h0 : HasDerivAt (fun r ↦ (2 + α) * inner ℝ (w r) v ^ 2) 0 s :=
          (hasDerivAt_const s (1 + α)).congr_of_eventuallyEq
            (Filter.eventually_of_mem (hI.mem_nhds hs) hwv_sq_eq)
        have hd := ((contDiffAt_inner_const_deriv hwd (v := v)).pow 2).const_mul (2 + α) |>.unique
          h0
        have hd' : (2 + α) * (2 * inner ℝ (w s) v * inner ℝ (deriv w s) v) = 0 := by
          linear_combination hd
        exact (mul_eq_zero.mp ((mul_eq_zero.mp hd').resolve_left hα2)).resolve_left
          (mul_ne_zero two_ne_zero (hwv_all s hs))
      have hw''v0 : inner ℝ (deriv (deriv w) s₀) v = 0 :=
        deriv_eq_zero_of_inner_zero_nhds
          (differentiableAt_deriv_of_contDiffOn hI (hw.of_le (by norm_num)) hs₀)
          (Filter.eventually_of_mem (hI.mem_nhds hs₀) hw'v_all)
      have ⟨_, _, hw''_exp, _⟩ :=
        euclidean_noncylindrical_frame_algebra hI hw hw1 hdw1 hstr s₀ hs₀
      have heq_w'' : -inner ℝ (w s₀) v +
          euclideanQ w s₀ * inner ℝ (InnerProductGeometry.cross3 (w s₀) (deriv w s₀)) v = 0 := by
        rw [← hw''v0]; conv_rhs => rw [hw''_exp]
        rw [inner_add_left, inner_neg_left, real_inner_smul_left]
      by_cases hQ0 : euclideanQ w s₀ = 0
      · rw [hQ0, zero_mul, add_zero, neg_eq_zero] at heq_w''; exact hwv0 heq_w''
      · have hγv_all : ∀ s ∈ I, inner ℝ (γ s) v = 0 := fun s hs ↦ by
          have h := h14 s hs; rw [hw'v_all s hs, mul_zero] at h
          by_cases hQs : euclideanQ w s = 0
          · have hev_s : inner ℝ (InnerProductGeometry.cross3 (w s) (deriv w s)) v = 0 := by
              have h3 := h15 s hs; rw [hQs, zero_mul] at h3
              exact (mul_eq_zero.mp h3.symm).resolve_left hα
            have hw''v_s : inner ℝ (deriv (deriv w) s) v = 0 :=
              deriv_eq_zero_of_inner_zero_nhds
                (differentiableAt_deriv_of_contDiffOn hI (hw.of_le (by norm_num)) hs)
                (Filter.eventually_of_mem (hI.mem_nhds hs) hw'v_all)
            have ⟨_, _, hw''_s, _⟩ :=
              euclidean_noncylindrical_frame_algebra hI hw hw1 hdw1 hstr s hs
            have hneg : -inner ℝ (w s) v = 0 := by
              rw [← hw''v_s]; conv_rhs => rw [hw''_s]
              rw [inner_add_left, inner_neg_left, real_inner_smul_left, hev_s, mul_zero, add_zero]
            exact absurd (neg_eq_zero.mp hneg) (hwv_all s hs)
          · exact (mul_eq_zero.mp h).resolve_left hQs
        have hdγv0 : inner ℝ (deriv γ s₀) v = 0 :=
          deriv_eq_zero_of_inner_zero_nhds
            ((hγ.contDiffAt (hI.mem_nhds hs₀)).differentiableAt (by norm_num))
            (Filter.eventually_of_mem (hI.mem_nhds hs₀) hγv_all)
        have ⟨_, hdγ_exp, _, _⟩ :=
          euclidean_noncylindrical_frame_algebra hI hw hw1 hdw1 hstr s₀ hs₀
        have hev0 : inner ℝ (InnerProductGeometry.cross3 (w s₀) (deriv w s₀)) v = 0 := by
          rw [hdγ_exp, (hp₀_P' s₀ hs₀).1, zero_smul, zero_add, real_inner_smul_left] at hdγv0
          exact (mul_eq_zero.mp hdγv0).resolve_left (hP_ne s₀ hs₀)
        rw [hev0, mul_zero, add_zero, neg_eq_zero] at heq_w''
        exact hwv0 heq_w''

end NonCylindricalFrame

end Papers.arxiv_2308_05499

end
