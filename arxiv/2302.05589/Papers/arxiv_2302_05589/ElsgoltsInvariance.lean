module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir A. Dorodnitsyn, Roman V. Kozlov,
   Sergey V. Meleshko, "Lagrangian formalism and Noether-type theorems for second-order delay
   ODEs", arXiv:2302.05589 (arXiv:2302.05589v1), https://arxiv.org/abs/2302.05589v1, DOI:
   https://doi.org/10.1088/1751-8121/ace5f6. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_05589.TriJetCommutator

import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Invariance of the Elsgolts Equation for Second-Order Delay ODEs

Variational commutator identity for `X(L) + L D(ξ)` and the Elsgolts operator, necessary and
sufficient invariance criteria for the Elsgolts equation in jet and curve forms (with
`PointVectorField 1` bridges), proved under standard Lean axioms.

## Main declarations

- **Expanded two-step commutator**: `triMidEulerLagrange_invarianceSum_eq`.
- **Elsgolts commutator identity**: `PlanarVectorField.prolongElsgoltsJet`,
  `PlanarVectorField.prolongElsgoltsCurve`, `contDiffAt_delayLagInvarianceExpr`,
  `elsgoltsJet_delayLagInvarianceExpr_eq`, `elsgoltsCurve_delayLagInvarianceExpr_eq`,
  `elsgoltsJet_delayLagInvarianceExpr_pointVectorField_eq`.
- **Invariance criteria**: `elsgoltsJet_delayLagInvarianceExpr_eq_of_eq_zero`,
  `elsgoltsCurve_delayLagInvarianceExpr_eq_of_eq_zero`,
  `prolongElsgoltsJet_eq_zero_of_isDelayLagInvariant`,
  `prolongElsgoltsCurve_eq_zero_of_isDelayLagInvariant`,
  `elsgoltsJet_invariant_iff_invarianceExpr`, `elsgoltsCurve_invariant_iff_on_solutions`,
  `elsgoltsCurve_invariant_pointVectorField_iff_on_solutions`.

## Source correspondence

All results are proved under standard Lean axioms (`main.tex`,
`arXiv:2302.05589v1`, Section 5):
- `\label{lemma2-1}`: `triMidEulerLagrange_invarianceSum_eq`.
- `\label{lemma2}`: `PlanarVectorField.prolongElsgoltsJet`,
  `PlanarVectorField.prolongElsgoltsCurve`, `elsgoltsJet_delayLagInvarianceExpr_eq`,
  `elsgoltsCurve_delayLagInvarianceExpr_eq`,
  `elsgoltsJet_delayLagInvarianceExpr_pointVectorField_eq`.
- `\label{th:1}`, `\label{theorem12}`: `elsgoltsJet_delayLagInvarianceExpr_eq_of_eq_zero`,
  `elsgoltsCurve_delayLagInvarianceExpr_eq_of_eq_zero`,
  `prolongElsgoltsJet_eq_zero_of_isDelayLagInvariant`,
  `prolongElsgoltsCurve_eq_zero_of_isDelayLagInvariant`,
  `elsgoltsJet_invariant_iff_invarianceExpr`, `elsgoltsCurve_invariant_iff_on_solutions`,
  `elsgoltsCurve_invariant_pointVectorField_iff_on_solutions`.

## Formalization notes

None.
-/

public section

open Filter Manifold Set Topology
open scoped ContDiff

namespace Papers.arxiv_2302_05589

section PrivateHelpers

private abbrev TriJet9 := ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ
private abbrev TriJet12 := TriJet9 × ℝ × ℝ × ℝ
private abbrev Jet6 := ℝ × ℝ × ℝ × ℝ × ℝ × ℝ

private def triS1 : TriJet9 →L[ℝ] ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ := ContinuousLinearMap.snd ℝ ℝ _
private def triS2 : TriJet9 →L[ℝ] ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ :=
  (ContinuousLinearMap.snd ℝ ℝ _).comp triS1
private def triS3 : TriJet9 →L[ℝ] Jet6 := (ContinuousLinearMap.snd ℝ ℝ _).comp triS2
private def triS4 : TriJet9 →L[ℝ] ℝ × ℝ × ℝ × ℝ × ℝ := (ContinuousLinearMap.snd ℝ ℝ _).comp triS3
private def triS5 : TriJet9 →L[ℝ] ℝ × ℝ × ℝ × ℝ := (ContinuousLinearMap.snd ℝ ℝ _).comp triS4
private def triS6 : TriJet9 →L[ℝ] ℝ × ℝ × ℝ := (ContinuousLinearMap.snd ℝ ℝ _).comp triS5
private def triS7 : TriJet9 →L[ℝ] ℝ × ℝ := (ContinuousLinearMap.snd ℝ ℝ _).comp triS6
private def triC1 : TriJet9 →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ _
private def triC2 : TriJet9 →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ _).comp triS1
private def triC3 : TriJet9 →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ _).comp triS2
private def triC4 : TriJet9 →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ _).comp triS3
private def triC5 : TriJet9 →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ _).comp triS4
private def triC6 : TriJet9 →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ _).comp triS5
private def triC7 : TriJet9 →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ _).comp triS6
private def triC8 : TriJet9 →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ _).comp triS7
private def triC9 : TriJet9 →L[ℝ] ℝ := (ContinuousLinearMap.snd ℝ ℝ _).comp triS7
private def triProjCurr : TriJet9 →L[ℝ] Jet6 :=
  triC2.prod (triC3.prod (triC5.prod (triC6.prod (triC8.prod triC9))))
private def triProjPlus : TriJet9 →L[ℝ] Jet6 :=
  triC1.prod (triC2.prod (triC4.prod (triC5.prod (triC7.prod triC8))))
private def triZ1 : TriJet12 →L[ℝ] TriJet9 := ContinuousLinearMap.fst ℝ TriJet9 (ℝ × ℝ × ℝ)

private lemma hasDerivAt_tri9 {f₁ f₂ f₃ f₄ f₅ f₆ f₇ f₈ f₉ : ℝ → ℝ}
    {d₁ d₂ d₃ d₄ d₅ d₆ d₇ d₈ d₉ s : ℝ} (h₁ : HasDerivAt f₁ d₁ s) (h₂ : HasDerivAt f₂ d₂ s)
    (h₃ : HasDerivAt f₃ d₃ s) (h₄ : HasDerivAt f₄ d₄ s) (h₅ : HasDerivAt f₅ d₅ s)
    (h₆ : HasDerivAt f₆ d₆ s) (h₇ : HasDerivAt f₇ d₇ s) (h₈ : HasDerivAt f₈ d₈ s)
    (h₉ : HasDerivAt f₉ d₉ s) :
    HasDerivAt (fun x ↦ (f₁ x, f₂ x, f₃ x, f₄ x, f₅ x, f₆ x, f₇ x, f₈ x, f₉ x))
      (d₁, d₂, d₃, d₄, d₅, d₆, d₇, d₈, d₉) s :=
  h₁.prodMk (h₂.prodMk (h₃.prodMk (h₄.prodMk (h₅.prodMk (h₆.prodMk (h₇.prodMk (h₈.prodMk h₉)))))))

private lemma deriv_slice_eq_fderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → ℝ} {γ : ℝ → E} {q e : E} {s : ℝ} (hF : DifferentiableAt ℝ F q)
    (hγ : HasDerivAt γ e s) (hq : γ s = q) : deriv (fun r ↦ F (γ r)) s = fderiv ℝ F q e :=
  (hF.hasFDerivAt.comp_hasDerivAt_of_eq s hγ hq.symm).deriv

private noncomputable def triPartialU (Λ : TriJet9 → ℝ) (q3 : TriJet9) : ℝ :=
  let (tp, t, tm, u_p, u, um, vp, v, vm) := q3
  deriv (fun s ↦ Λ (tp, t, tm, u_p, s, um, vp, v, vm)) u

private noncomputable def triPartialV (Λ : TriJet9 → ℝ) (q3 : TriJet9) : ℝ :=
  let (tp, t, tm, u_p, u, um, vp, v, vm) := q3
  deriv (fun s ↦ Λ (tp, t, tm, u_p, u, um, vp, s, vm)) v

private lemma triPartialU_eq_fderiv {Λ : TriJet9 → ℝ} {q3 : TriJet9}
    (hΛ : DifferentiableAt ℝ Λ q3) :
    triPartialU Λ q3 = fderiv ℝ Λ q3 (0, 0, 0, 0, 1, 0, 0, 0, 0) := by
  rcases q3 with ⟨tp, t, tm, u_p, u, um, vp, v, vm⟩
  have c : ∀ y : ℝ, HasDerivAt (fun _ : ℝ ↦ y) 0 u := hasDerivAt_const u
  exact deriv_slice_eq_fderiv hΛ (hasDerivAt_tri9 (c tp) (c t) (c tm) (c u_p) (hasDerivAt_id u)
    (c um) (c vp) (c v) (c vm)) rfl

private lemma triPartialV_eq_fderiv {Λ : TriJet9 → ℝ} {q3 : TriJet9}
    (hΛ : DifferentiableAt ℝ Λ q3) :
    triPartialV Λ q3 = fderiv ℝ Λ q3 (0, 0, 0, 0, 0, 0, 0, 1, 0) := by
  rcases q3 with ⟨tp, t, tm, u_p, u, um, vp, v, vm⟩
  have c : ∀ y : ℝ, HasDerivAt (fun _ : ℝ ↦ y) 0 v := hasDerivAt_const v
  exact deriv_slice_eq_fderiv hΛ (hasDerivAt_tri9 (c tp) (c t) (c tm) (c u_p) (c u) (c um) (c vp)
    (hasDerivAt_id v) (c vm)) rfl

private lemma contDiffAt_triPartialV {n : ℕ} {Λ : TriJet9 → ℝ} {q3 : TriJet9}
    (hΛ : ContDiffAt ℝ (n + 1 : ℕ) Λ q3) : ContDiffAt ℝ n (triPartialV Λ) q3 :=
  (hΛ.fderiv_right_succ.clm_apply contDiffAt_const).congr_of_eventuallyEq
    ((hΛ.eventually (by simp)).mono fun _ hr ↦
      triPartialV_eq_fderiv (hr.differentiableAt (by norm_cast)))

private lemma triTotalDerivBar_eq_fderiv {G : TriJet9 → ℝ} {q3 : TriJet9} (ap a am : ℝ)
    (hG : DifferentiableAt ℝ G q3) : triTotalDerivBar G q3 ap a am = fderiv ℝ G q3
      (1, 1, 1, q3.2.2.2.2.2.2.1, q3.2.2.2.2.2.2.2.1, q3.2.2.2.2.2.2.2.2, ap, a, am) := by
  rcases q3 with ⟨tp, t, tm, u_p, u, um, vp, v, vm⟩
  have c := fun (x y : ℝ) ↦ hasDerivAt_const x y
  have e1 := deriv_slice_eq_fderiv hG (hasDerivAt_tri9 (hasDerivAt_id' tp) (c _ _) (c _ _)
    (c _ _) (c _ _) (c _ _) (c _ _) (c _ _) (c _ _)) rfl
  have e2 := deriv_slice_eq_fderiv hG (hasDerivAt_tri9 (c _ _) (hasDerivAt_id' t) (c _ _)
    (c _ _) (c _ _) (c _ _) (c _ _) (c _ _) (c _ _)) rfl
  have e3 := deriv_slice_eq_fderiv hG (hasDerivAt_tri9 (c _ _) (c _ _) (hasDerivAt_id' tm)
    (c _ _) (c _ _) (c _ _) (c _ _) (c _ _) (c _ _)) rfl
  have e4 := deriv_slice_eq_fderiv hG (hasDerivAt_tri9 (c _ _) (c _ _) (c _ _)
    (hasDerivAt_id' u_p) (c _ _) (c _ _) (c _ _) (c _ _) (c _ _)) rfl
  have e6 := deriv_slice_eq_fderiv hG (hasDerivAt_tri9 (c _ _) (c _ _) (c _ _) (c _ _) (c _ _)
    (hasDerivAt_id' um) (c _ _) (c _ _) (c _ _)) rfl
  have e7 := deriv_slice_eq_fderiv hG (hasDerivAt_tri9 (c _ _) (c _ _) (c _ _) (c _ _) (c _ _)
    (c _ _) (hasDerivAt_id' vp) (c _ _) (c _ _)) rfl
  have e9 := deriv_slice_eq_fderiv hG (hasDerivAt_tri9 (c _ _) (c _ _) (c _ _) (c _ _) (c _ _)
    (c _ _) (c _ _) (c _ _) (hasDerivAt_id' vm)) rfl
  conv_rhs => rw [show ((1 : ℝ), (1 : ℝ), (1 : ℝ), vp, v, vm, ap, a, am) =
    (1, 0, 0, 0, 0, 0, 0, 0, 0) + (0, 1, 0, 0, 0, 0, 0, 0, 0) + (0, 0, 1, 0, 0, 0, 0, 0, 0) +
    vp • ((0 : ℝ), 0, 0, 1, 0, 0, 0, 0, 0) + v • ((0 : ℝ), 0, 0, 0, 1, 0, 0, 0, 0) +
    vm • ((0 : ℝ), 0, 0, 0, 0, 1, 0, 0, 0) + ap • ((0 : ℝ), 0, 0, 0, 0, 0, 1, 0, 0) +
    a • ((0 : ℝ), 0, 0, 0, 0, 0, 0, 1, 0) + am • ((0 : ℝ), 0, 0, 0, 0, 0, 0, 0, 1) by ext <;> simp]
  simp only [map_add, map_smul, smul_eq_mul, triTotalDerivBar_def, triTotalDerivMinus_def,
    triTotalDerivCurr_def, triTotalDerivPlus_def, ← e1, ← e2, ← e3, ← e4,
    ← triPartialU_eq_fderiv hG, ← e6, ← e7, ← triPartialV_eq_fderiv hG, ← e9,
    triPartialU, triPartialV]; ring

private lemma contDiff_deriv_real {n : ℕ} {f : ℝ → ℝ} (hf : ContDiff ℝ (n + 1 : ℕ) f) :
    ContDiff ℝ n (deriv f) := by
  rw [show deriv f = fun x ↦ fderiv ℝ f x 1 from
    funext fun x ↦ ((hf.differentiable (by norm_cast) x).hasFDerivAt.hasDerivAt).deriv]
  exact (ContDiff.fderiv_right (m := (n : WithTop ℕ∞)) (by exact_mod_cast hf)
    (le_refl _)).clm_apply contDiff_const

private lemma contDiff_planarTotalDeriv1 {n : ℕ} {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ (n + 1 : ℕ) F) :
    ContDiff ℝ n (fun q : ℝ × ℝ × ℝ ↦ planarTotalDeriv1 F q.1 q.2.1 q.2.2) :=
  ((ContDiff.fderiv_right (m := (n : WithTop ℕ∞)) (by exact_mod_cast hF) (le_refl _)).comp
    (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))).clm_apply
    (contDiff_const.prodMk (contDiff_snd.comp contDiff_snd))

private lemma contDiff_prolong1 {n : ℕ} {X : PlanarVectorField}
    (hxi : ContDiff ℝ (n + 1 : ℕ) (fun p : ℝ × ℝ ↦ X.xi p.1 p.2))
    (heta : ContDiff ℝ (n + 1 : ℕ) (fun p : ℝ × ℝ ↦ X.eta p.1 p.2)) :
    ContDiff ℝ n (fun q : ℝ × ℝ × ℝ ↦ X.prolong1 q.1 q.2.1 q.2.2) :=
  (contDiff_planarTotalDeriv1 heta).sub
    ((contDiff_snd.comp contDiff_snd).mul (contDiff_planarTotalDeriv1 hxi))

private lemma contDiff_triVec1 {n : ℕ} {X : PlanarVectorField}
    (hxi : ContDiff ℝ (n + 1 : ℕ) (fun p : ℝ × ℝ ↦ X.xi p.1 p.2))
    (heta : ContDiff ℝ (n + 1 : ℕ) (fun p : ℝ × ℝ ↦ X.eta p.1 p.2)) :
    ContDiff ℝ n (fun r : TriJet9 ↦
      (X.xi (triC1 r) (triC4 r), X.xi (triC2 r) (triC5 r), X.xi (triC3 r) (triC6 r),
       X.eta (triC1 r) (triC4 r), X.eta (triC2 r) (triC5 r), X.eta (triC3 r) (triC6 r),
       X.prolong1 (triC1 r) (triC4 r) (triC7 r), X.prolong1 (triC2 r) (triC5 r) (triC8 r),
       X.prolong1 (triC3 r) (triC6 r) (triC9 r))) := by
  have hle : (n : WithTop ℕ∞) ≤ ((n + 1 : ℕ) : WithTop ℕ∞) := by exact_mod_cast Nat.le_succ n
  have hxi' := hxi.of_le hle; have heta' := heta.of_le hle; have hp := contDiff_prolong1 hxi heta
  exact (hxi'.comp (triC1.contDiff.prodMk triC4.contDiff)).prodMk
    ((hxi'.comp (triC2.contDiff.prodMk triC5.contDiff)).prodMk
    ((hxi'.comp (triC3.contDiff.prodMk triC6.contDiff)).prodMk
    ((heta'.comp (triC1.contDiff.prodMk triC4.contDiff)).prodMk
    ((heta'.comp (triC2.contDiff.prodMk triC5.contDiff)).prodMk
    ((heta'.comp (triC3.contDiff.prodMk triC6.contDiff)).prodMk
    ((hp.comp (triC1.contDiff.prodMk (triC4.contDiff.prodMk triC7.contDiff))).prodMk
    ((hp.comp (triC2.contDiff.prodMk (triC5.contDiff.prodMk triC8.contDiff))).prodMk
    (hp.comp (triC3.contDiff.prodMk (triC6.contDiff.prodMk triC9.contDiff))))))))))

private lemma planarPartialU_xi_eq_zero {X : PlanarVectorField}
    (hxi_u : ∀ s u₁ u₂, X.xi s u₁ = X.xi s u₂) (s w : ℝ) :
    planarPartialU (fun p ↦ X.xi p.1 p.2) s w = 0 := by
  rw [planarPartialU_def, show (fun z ↦ X.xi s z) = fun _ ↦ X.xi s 0 from
    funext fun z ↦ hxi_u s z 0, deriv_const]

private lemma planarPartialT_xi_indep {X : PlanarVectorField}
    (hxi_u : ∀ s u₁ u₂, X.xi s u₁ = X.xi s u₂) (s w₁ w₂ : ℝ) :
    planarPartialT (fun p ↦ X.xi p.1 p.2) s w₁ = planarPartialT (fun p ↦ X.xi p.1 p.2) s w₂ := by
  rw [planarPartialT_def, planarPartialT_def,
    show (fun r ↦ X.xi r w₁) = fun r ↦ X.xi r w₂ from funext fun r ↦ hxi_u r w₁ w₂]

private lemma planarTotalDeriv1_xi_eq_partialT {X : PlanarVectorField}
    (hxi_u : ∀ s u₁ u₂, X.xi s u₁ = X.xi s u₂)
    (hxi : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ X.xi p.1 p.2)) (s w vel : ℝ) :
    planarTotalDeriv1 (fun p ↦ X.xi p.1 p.2) s w vel =
      planarPartialT (fun p ↦ X.xi p.1 p.2) s w := by
  rw [planarTotalDeriv1_eq (hxi.differentiable one_ne_zero (s, w)),
    planarPartialU_xi_eq_zero hxi_u, mul_zero, add_zero]

private lemma triMidEulerLagrange_add {Λ₁ Λ₂ : TriJet9 → ℝ} {q3 : TriJet9}
    (h₁ : ContDiffAt ℝ 2 Λ₁ q3) (h₂ : ContDiffAt ℝ 2 Λ₂ q3) (ap a am : ℝ) :
    triMidEulerLagrange (fun r ↦ Λ₁ r + Λ₂ r) q3 ap a am =
      triMidEulerLagrange Λ₁ q3 ap a am + triMidEulerLagrange Λ₂ q3 ap a am := by
  have h1d := h₁.differentiableAt (by norm_num); have h2d := h₂.differentiableAt (by norm_num)
  have hv_ev : triPartialV (fun r ↦ Λ₁ r + Λ₂ r) =ᶠ[𝓝 q3]
      fun r ↦ triPartialV Λ₁ r + triPartialV Λ₂ r :=
    ((h₁.eventually (by simp)).and (h₂.eventually (by simp))).mono fun _ ⟨hr1, hr2⟩ ↦ by
      have hd1 := hr1.differentiableAt (by norm_num); have hd2 := hr2.differentiableAt (by norm_num)
      rw [triPartialV_eq_fderiv (hd1.fun_add hd2), fderiv_fun_add hd1 hd2, add_apply,
        ← triPartialV_eq_fderiv hd1, ← triPartialV_eq_fderiv hd2]
  have hdv1 := (contDiffAt_triPartialV (n := 1) h₁).differentiableAt one_ne_zero
  have hdv2 := (contDiffAt_triPartialV (n := 1) h₂).differentiableAt one_ne_zero
  have hu : triPartialU (fun r ↦ Λ₁ r + Λ₂ r) q3 = triPartialU Λ₁ q3 + triPartialU Λ₂ q3 := by
    rw [triPartialU_eq_fderiv (h1d.fun_add h2d), fderiv_fun_add h1d h2d, add_apply,
      ← triPartialU_eq_fderiv h1d, ← triPartialU_eq_fderiv h2d]
  rcases q3 with ⟨tp, t, tm, u_p, u, um, vp, v, vm⟩
  rw [triMidEulerLagrange_def, triMidEulerLagrange_def, triMidEulerLagrange_def]
  change triPartialU (fun r ↦ Λ₁ r + Λ₂ r) (tp, t, tm, u_p, u, um, vp, v, vm) -
    triTotalDerivBar (triPartialV (fun r ↦ Λ₁ r + Λ₂ r))
      (tp, t, tm, u_p, u, um, vp, v, vm) ap a am =
    (triPartialU Λ₁ (tp, t, tm, u_p, u, um, vp, v, vm) -
      triTotalDerivBar (triPartialV Λ₁) (tp, t, tm, u_p, u, um, vp, v, vm) ap a am) +
    (triPartialU Λ₂ (tp, t, tm, u_p, u, um, vp, v, vm) -
      triTotalDerivBar (triPartialV Λ₂) (tp, t, tm, u_p, u, um, vp, v, vm) ap a am)
  rw [hu, triTotalDerivBar_congr_of_eventuallyEq hv_ev ap a am,
    triTotalDerivBar_eq_fderiv ap a am (hdv1.fun_add hdv2), fderiv_fun_add hdv1 hdv2, add_apply,
    ← triTotalDerivBar_eq_fderiv ap a am hdv1, ← triTotalDerivBar_eq_fderiv ap a am hdv2]; ring

private lemma triMidEulerLagrange_mul_timeDiff_eq_zero {M : TriJet9 → ℝ} {h : ℝ × ℝ → ℝ}
    {tp t tm u_p u um vp v vm : ℝ} (hM : ContDiffAt ℝ 2 M (tp, t, tm, u_p, u, um, vp, v, vm))
    (hh : DifferentiableAt ℝ h (tp, t)) (hh0 : h (tp, t) = 0)
    (hhD : fderiv ℝ h (tp, t) (1, 1) = 0) (ap a am : ℝ) :
    triMidEulerLagrange (fun r ↦ M r * h (r.1, r.2.1)) (tp, t, tm, u_p, u, um, vp, v, vm)
        ap a am = 0 := by
  set q3 : TriJet9 := (tp, t, tm, u_p, u, um, vp, v, vm)
  have hv_ev : triPartialV (fun r ↦ M r * h (r.1, r.2.1)) =ᶠ[𝓝 q3]
      fun r ↦ triPartialV M r * h (r.1, r.2.1) :=
    (hM.eventually (by simp)).mono fun r _ ↦ by
      rcases r with ⟨rp, rt, rtm, rup, ru, rum, rvp, rv, rvm⟩
      exact deriv_mul_const_field (h (rp, rt))
  have hh_tri : HasFDerivAt (fun r : TriJet9 ↦ h (r.1, r.2.1))
      ((fderiv ℝ h (tp, t)).comp (triC1.prod triC2)) q3 := by
    simpa [Function.comp_def, triC1, triC2, triS1] using
      hh.hasFDerivAt.comp q3 (triC1.prod triC2).hasFDerivAt
  have hmul := ((contDiffAt_triPartialV (n := 1) hM).differentiableAt
    one_ne_zero).hasFDerivAt.fun_mul hh_tri
  have hbar0 : triTotalDerivBar (fun r ↦ triPartialV M r * h (r.1, r.2.1)) q3 ap a am = 0 := by
    rw [triTotalDerivBar_eq_fderiv ap a am hmul.differentiableAt, hmul.fderiv]
    have hq0 : h (q3.1, q3.2.1) = 0 := hh0; simp [hq0, hhD, triC1, triC2, triS1]
  rw [triMidEulerLagrange_def, show deriv (fun s ↦ M (tp, t, tm, u_p, s, um, vp, v, vm) *
    h (tp, t)) u = 0 by simp [hh0]]
  change 0 - triTotalDerivBar (triPartialV (fun r ↦ M r * h (r.1, r.2.1))) q3 ap a am = 0
  rw [triTotalDerivBar_congr_of_eventuallyEq hv_ev ap a am, hbar0, sub_zero]

end PrivateHelpers

/-! ### 1. Expanded two-step commutator and Elsgolts variational commutator -/

/-- Expanded three-point commutator identity specialized to `L + L⁺` under `ξ'(t + τ) = ξ'(t)`. -/
theorem triMidEulerLagrange_invarianceSum_eq {X : PlanarVectorField}
    {L : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℝ} {τ t u_p u um vp v vm : ℝ}
    (huni : IsDelayUniform τ X) (hxi : ContDiff ℝ 3 (fun p : ℝ × ℝ ↦ X.xi p.1 p.2))
    (heta : ContDiff ℝ 3 (fun p : ℝ × ℝ ↦ X.eta p.1 p.2))
    (hper : ∀ s, deriv (fun r ↦ X.xi r 0) (s + τ) = deriv (fun r ↦ X.xi r 0) s)
    (hL : ContDiffAt ℝ 3 L (t, t - τ, u, um, v, vm))
    (hLp : ContDiffAt ℝ 3 L (t + τ, t, u_p, u, vp, v)) (ap a am : ℝ) :
    triMidEulerLagrange (triLagSum (X.delayLagInvarianceExpr L))
        (t + τ, t, t - τ, u_p, u, um, vp, v, vm) ap a am =
      X.prolongTriJet2 (fun p ↦ triMidEulerLagrange (triLagSum L) p.1 p.2.1 p.2.2.1 p.2.2.2)
        ((t + τ, t, t - τ, u_p, u, um, vp, v, vm), ap, a, am) +
      (planarPartialU (fun p ↦ X.eta p.1 p.2) t u +
        planarTotalDeriv1 (fun p ↦ X.xi p.1 p.2) t u v +
        v * planarPartialU (fun p ↦ X.xi p.1 p.2) t u) *
        triMidEulerLagrange (triLagSum L) (t + τ, t, t - τ, u_p, u, um, vp, v, vm) ap a am := by
  set q3 : TriJet9 := (t + τ, t, t - τ, u_p, u, um, vp, v, vm)
  have hxi_u : ∀ s u₁ u₂, X.xi s u₁ = X.xi s u₂ := fun s u₁ u₂ ↦ huni.xi_eq s u₁ u₂
  have hxi2 : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ X.xi p.1 p.2) := hxi.of_le (by norm_num)
  have hxi1 : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ X.xi p.1 p.2) := hxi.of_le (by norm_num)
  have heta2 : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ X.eta p.1 p.2) := heta.of_le (by norm_num)
  have hxi_tp : planarPartialT (fun p ↦ X.xi p.1 p.2) (t + τ) u_p =
      planarPartialT (fun p ↦ X.xi p.1 p.2) t u := by
    rw [planarPartialT_xi_indep hxi_u (t + τ) u_p 0, planarPartialT_xi_indep hxi_u t u 0,
      planarPartialT_def, planarPartialT_def, hper t]
  have hxi_tm : planarPartialT (fun p ↦ X.xi p.1 p.2) (t - τ) um =
      planarPartialT (fun p ↦ X.xi p.1 p.2) t u := by
    rw [planarPartialT_xi_indep hxi_u (t - τ) um 0, planarPartialT_xi_indep hxi_u t u 0,
      planarPartialT_def, planarPartialT_def]; simpa [sub_add_cancel] using (hper (t - τ)).symm
  have hsum_eq_all : ∀ G : Jet6 → ℝ,
      triLagSum G = fun r : TriJet9 ↦ G (triProjCurr r) + G (triProjPlus r) := fun G ↦
    funext fun ⟨rp, rt, rtm, rup, ru, rum, rvp, rv, rvm⟩ ↦
      triLagSum_def G rp rt rtm rup ru rum rvp rv rvm
  have hsum_cd3 : ContDiffAt ℝ 3 (triLagSum L) q3 := by
    rw [hsum_eq_all L]
    exact (hL.comp q3 triProjCurr.contDiff.contDiffAt).add
      (hLp.comp q3 triProjPlus.contDiff.contDiffAt)
  have hsum_decomp : triLagSum (X.delayLagInvarianceExpr L) =ᶠ[𝓝 q3]
      fun r ↦ (X.prolongTriJet1 (triLagSum L) r + triLagSum L r *
          planarTotalDeriv1 (fun p ↦ X.xi p.1 p.2) r.2.1 r.2.2.2.2.1 r.2.2.2.2.2.2.2.1) +
        L (triProjPlus r) * (deriv (fun s ↦ X.xi s 0) r.1 - deriv (fun s ↦ X.xi s 0) r.2.1) :=
    ((triProjCurr.continuous.continuousAt.eventually (hL.eventually (by simp))).and
      (triProjPlus.continuous.continuousAt.eventually (hLp.eventually (by simp)))).mono
      fun r ⟨hr1, hr2⟩ ↦ by
        rcases r with ⟨rp, rt, rtm, rup, ru, rum, rvp, rv, rvm⟩
        set rr : TriJet9 := (rp, rt, rtm, rup, ru, rum, rvp, rv, rvm)
        have hd1 := hr1.differentiableAt (by norm_num)
        have hd2 := hr2.differentiableAt (by norm_num)
        have hcurr : triProjCurr rr = (rt, rtm, ru, rum, rv, rvm) := rfl
        have hplus : triProjPlus rr = (rp, rt, rup, ru, rvp, rv) := rfl
        rw [hcurr] at hd1; rw [hplus] at hd2
        have hc1 : HasFDerivAt (fun x ↦ L (triProjCurr x))
            ((fderiv ℝ L (rt, rtm, ru, rum, rv, rvm)).comp triProjCurr) rr :=
          hd1.hasFDerivAt.comp rr triProjCurr.hasFDerivAt
        have hc2 : HasFDerivAt (fun x ↦ L (triProjPlus x))
            ((fderiv ℝ L (rp, rt, rup, ru, rvp, rv)).comp triProjPlus) rr :=
          hd2.hasFDerivAt.comp rr triProjPlus.hasFDerivAt
        have hprol : X.prolongTriJet1 (triLagSum L) rr =
            X.prolongDelayLag L (rt, rtm, ru, rum, rv, rvm) +
              X.prolongDelayLag L (rp, rt, rup, ru, rvp, rv) := by
          rw [PlanarVectorField.prolongTriJet1_def, hsum_eq_all L, (hc1.fun_add hc2).fderiv]
          simp only [add_apply, ContinuousLinearMap.comp_apply]
          change fderiv ℝ L (rt, rtm, ru, rum, rv, rvm) (X.xi rt ru, X.xi rtm rum, X.eta rt ru,
              X.eta rtm rum, X.prolong1 rt ru rv, X.prolong1 rtm rum rvm) +
            fderiv ℝ L (rp, rt, rup, ru, rvp, rv) (X.xi rp rup, X.xi rt ru, X.eta rp rup,
              X.eta rt ru, X.prolong1 rp rup rvp, X.prolong1 rt ru rv) = _
          rw [fderiv_delayLag_eq hd1, fderiv_delayLag_eq hd2,
            PlanarVectorField.prolongDelayLag_def, PlanarVectorField.prolongDelayLag_def]; ring
        have hD : ∀ s w vel, planarTotalDeriv1 (fun p ↦ X.xi p.1 p.2) s w vel =
            deriv (fun z ↦ X.xi z 0) s := fun s w _ ↦ by
          rw [planarTotalDeriv1_xi_eq_partialT hxi_u hxi1, planarPartialT_xi_indep hxi_u s w 0,
            planarPartialT_def]
        dsimp only
        rw [hprol, hsum_eq_all (X.delayLagInvarianceExpr L), hsum_eq_all L]
        simp only [PlanarVectorField.delayLagInvarianceExpr_def, hD, rr, hcurr, hplus]; ring
  have hxi0_cd2 : ContDiff ℝ 2 (deriv (fun s : ℝ ↦ X.xi s 0)) :=
    contDiff_deriv_real (n := 2) (hxi.comp (contDiff_id.prodMk contDiff_const))
  have hdiff_cd2 : ContDiffAt ℝ 2 (fun r : TriJet9 ↦
      L (triProjPlus r) * (deriv (fun s ↦ X.xi s 0) r.1 - deriv (fun s ↦ X.xi s 0) r.2.1)) q3 :=
    (hLp.of_le (by norm_num) |>.comp q3 triProjPlus.contDiff.contDiffAt).mul
      ((hxi0_cd2.comp triC1.contDiff).sub (hxi0_cd2.comp triC2.contDiff)).contDiffAt
  have hprol_fn : X.prolongTriJet1 (triLagSum L) = fun r : TriJet9 ↦ fderiv ℝ (triLagSum L) r
      (X.xi (triC1 r) (triC4 r), X.xi (triC2 r) (triC5 r), X.xi (triC3 r) (triC6 r),
       X.eta (triC1 r) (triC4 r), X.eta (triC2 r) (triC5 r), X.eta (triC3 r) (triC6 r),
       X.prolong1 (triC1 r) (triC4 r) (triC7 r), X.prolong1 (triC2 r) (triC5 r) (triC8 r),
       X.prolong1 (triC3 r) (triC6 r) (triC9 r)) :=
    funext fun ⟨rp, rt, rtm, rup, ru, rum, rvp, rv, rvm⟩ ↦
      X.prolongTriJet1_def (triLagSum L) rp rt rtm rup ru rum rvp rv rvm
  have hmain_cd2 : ContDiffAt ℝ 2 (fun r : TriJet9 ↦ X.prolongTriJet1 (triLagSum L) r +
      triLagSum L r * planarTotalDeriv1 (fun p ↦ X.xi p.1 p.2)
        r.2.1 r.2.2.2.2.1 r.2.2.2.2.2.2.2.1) q3 := by
    rw [hprol_fn]
    exact ((hsum_cd3.fderiv_right (m := 2) (by norm_num)).clm_apply
      (contDiff_triVec1 (n := 2) hxi heta).contDiffAt).add ((hsum_cd3.of_le (by norm_num)).mul
      ((contDiff_planarTotalDeriv1 (n := 2) hxi).comp
        (triC2.contDiff.prodMk (triC5.contDiff.prodMk triC8.contDiff))).contDiffAt)
  have hh_d := (((hxi0_cd2.comp contDiff_fst).sub (hxi0_cd2.comp contDiff_snd)).of_le
    (by norm_num)).differentiable one_ne_zero (t + τ, t)
  have hhD : fderiv ℝ (fun p : ℝ × ℝ ↦
      deriv (fun s ↦ X.xi s 0) p.1 - deriv (fun s ↦ X.xi s 0) p.2) (t + τ, t) (1, 1) = 0 := by
    have hd := hh_d.hasFDerivAt.comp_hasDerivAt_of_eq t
      (((hasDerivAt_id' t).add_const τ).prodMk (hasDerivAt_id' t)) rfl
    change HasDerivAt (fun s ↦ deriv (fun r ↦ X.xi r 0) (s + τ) - deriv (fun r ↦ X.xi r 0) s) _ t
      at hd
    rw [show (fun s ↦ deriv (fun r ↦ X.xi r 0) (s + τ) - deriv (fun r ↦ X.xi r 0) s) = fun _ ↦ 0
      from funext fun s ↦ sub_eq_zero.mpr (hper s)] at hd
    exact hd.unique (hasDerivAt_const t 0)
  rw [triMidEulerLagrange_congr_of_eventuallyEq hsum_decomp ap a am,
    triMidEulerLagrange_add hmain_cd2 hdiff_cd2 ap a am,
    triMidEulerLagrange_mul_timeDiff_eq_zero (M := fun r ↦ L (triProjPlus r))
      (h := fun p : ℝ × ℝ ↦ deriv (fun s ↦ X.xi s 0) p.1 - deriv (fun s ↦ X.xi s 0) p.2)
      (hLp.of_le (by norm_num) |>.comp q3 triProjPlus.contDiff.contDiffAt)
      hh_d (sub_eq_zero.mpr (hper t)) hhD ap a am,
    add_zero, triMidEulerLagrange_prolongTriJet1_eq hxi_u hxi2 heta hsum_cd3 hxi_tp hxi_tm ap a am,
    planarPartialU_xi_eq_zero hxi_u]; ring

namespace PlanarVectorField

/-- Second-order prolonged generator action `X(δL/δu_(E))` on the jet-coordinate Elsgolts
operator evaluated at `(q3, ap, a, am)`. -/
noncomputable def prolongElsgoltsJet (X : PlanarVectorField)
    (L : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℝ) (q3 : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ)
    (ap a am : ℝ) : ℝ :=
  X.prolongTriJet2
    (fun z ↦ elsgoltsJet L (triProjCurr z.1) (triProjPlus z.1) z.2.1 z.2.2.1 z.2.2.2)
    (q3, ap, a, am)

/-- Second-order prolonged generator action `X(δL/δu_(E))` evaluated along a curve `u : ℝ → ℝ`. -/
noncomputable def prolongElsgoltsCurve (X : PlanarVectorField)
    (L : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℝ) (τ : ℝ) (u : ℝ → ℝ) (t : ℝ) : ℝ :=
  X.prolongElsgoltsJet L (triJet1 u τ t)
    (deriv (deriv u) (t + τ)) (deriv (deriv u) t) (deriv (deriv u) (t - τ))

lemma prolongElsgoltsJet_def (X : PlanarVectorField) (L : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℝ)
    (tp t tm u_p u um vp v vm ap a am : ℝ) :
    X.prolongElsgoltsJet L (tp, t, tm, u_p, u, um, vp, v, vm) ap a am =
      X.prolongTriJet2
        (fun z ↦ elsgoltsJet L (z.1.2.1, z.1.2.2.1, z.1.2.2.2.2.1, z.1.2.2.2.2.2.1,
            z.1.2.2.2.2.2.2.2.1, z.1.2.2.2.2.2.2.2.2)
          (z.1.1, z.1.2.1, z.1.2.2.2.1, z.1.2.2.2.2.1, z.1.2.2.2.2.2.2.1, z.1.2.2.2.2.2.2.2.1)
          z.2.1 z.2.2.1 z.2.2.2)
        ((tp, t, tm, u_p, u, um, vp, v, vm), ap, a, am) := by rfl

lemma prolongElsgoltsCurve_def (X : PlanarVectorField) (L : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℝ)
    (τ : ℝ) (u : ℝ → ℝ) (t : ℝ) :
    X.prolongElsgoltsCurve L τ u t =
      X.prolongElsgoltsJet L (triJet1 u τ t)
        (deriv (deriv u) (t + τ)) (deriv (deriv u) t) (deriv (deriv u) (t - τ)) := by rfl

end PlanarVectorField

/-- `C²` regularity of `X.delayLagInvarianceExpr L` at `q` for `C³` `X` and `C³` `L`. -/
theorem contDiffAt_delayLagInvarianceExpr {X : PlanarVectorField}
    {L : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℝ} {q : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ}
    (hxi : ContDiff ℝ 3 (fun p : ℝ × ℝ ↦ X.xi p.1 p.2))
    (heta : ContDiff ℝ 3 (fun p : ℝ × ℝ ↦ X.eta p.1 p.2)) (hL : ContDiffAt ℝ 3 L q) :
    ContDiffAt ℝ 2 (X.delayLagInvarianceExpr L) q := by
  have hxi2 : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ X.xi p.1 p.2) := hxi.of_le (by norm_num)
  have heta2 : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ X.eta p.1 p.2) := heta.of_le (by norm_num)
  have hp2 := contDiff_prolong1 (n := 2) hxi heta
  have c1 : ContDiff ℝ 2 (fun p : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ ↦ p.1) := contDiff_fst
  have c2 : ContDiff ℝ 2 (fun p : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ ↦ p.2.1) := contDiff_fst.comp contDiff_snd
  have c3 : ContDiff ℝ 2 (fun p : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ ↦ p.2.2.1) :=
    contDiff_fst.comp (contDiff_snd.comp contDiff_snd)
  have c4 : ContDiff ℝ 2 (fun p : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ ↦ p.2.2.2.1) :=
    contDiff_fst.comp (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))
  have c5 : ContDiff ℝ 2 (fun p : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ ↦ p.2.2.2.2.1) :=
    contDiff_fst.comp (contDiff_snd.comp (contDiff_snd.comp (contDiff_snd.comp contDiff_snd)))
  have c6 : ContDiff ℝ 2 (fun p : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ ↦ p.2.2.2.2.2) :=
    contDiff_snd.comp (contDiff_snd.comp (contDiff_snd.comp (contDiff_snd.comp contDiff_snd)))
  exact ((((((hxi2.comp (c1.prodMk c3)).contDiffAt.mul (contDiffAt_lagPartialT (n := 2) hL)).add
    ((hxi2.comp (c2.prodMk c4)).contDiffAt.mul (contDiffAt_lagPartialTm (n := 2) hL))).add
    ((heta2.comp (c1.prodMk c3)).contDiffAt.mul (contDiffAt_lagPartialU (n := 2) hL))).add
    ((heta2.comp (c2.prodMk c4)).contDiffAt.mul (contDiffAt_lagPartialUm (n := 2) hL))).add
    ((hp2.comp (c1.prodMk (c3.prodMk c5))).contDiffAt.mul (contDiffAt_lagPartialV (n := 2) hL))
    |>.add ((hp2.comp (c2.prodMk (c4.prodMk c6))).contDiffAt.mul
      (contDiffAt_lagPartialVm (n := 2) hL))).add
    ((hL.of_le (by norm_num)).mul ((contDiff_planarTotalDeriv1 (n := 2) hxi).comp
      (c1.prodMk (c3.prodMk c5))).contDiffAt)

/-- Jet-level Elsgolts variational commutator identity under constant-delay uniformity and equal
shifted time-scaling rate `ξ'(s + τ) = ξ'(s)`. -/
theorem elsgoltsJet_delayLagInvarianceExpr_eq {X : PlanarVectorField}
    {L : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℝ} {τ t u_p u um vp v vm : ℝ}
    (huni : IsDelayUniform τ X) (hxi : ContDiff ℝ 3 (fun p : ℝ × ℝ ↦ X.xi p.1 p.2))
    (heta : ContDiff ℝ 3 (fun p : ℝ × ℝ ↦ X.eta p.1 p.2))
    (hper : ∀ s, deriv (fun r ↦ X.xi r 0) (s + τ) = deriv (fun r ↦ X.xi r 0) s)
    (hL : ContDiffAt ℝ 3 L (t, t - τ, u, um, v, vm))
    (hLp : ContDiffAt ℝ 3 L (t + τ, t, u_p, u, vp, v)) (ap a am : ℝ) :
    elsgoltsJet (X.delayLagInvarianceExpr L) (t, t - τ, u, um, v, vm)
        (t + τ, t, u_p, u, vp, v) ap a am =
      X.prolongElsgoltsJet L (t + τ, t, t - τ, u_p, u, um, vp, v, vm) ap a am +
      (planarPartialU (fun p ↦ X.eta p.1 p.2) t u +
        planarTotalDeriv1 (fun p ↦ X.xi p.1 p.2) t u v -
        v * planarPartialU (fun p ↦ X.xi p.1 p.2) t u) *
        elsgoltsJet L (t, t - τ, u, um, v, vm) (t + τ, t, u_p, u, vp, v) ap a am := by
  set q3 : TriJet9 := (t + τ, t, t - τ, u_p, u, um, vp, v, vm)
  have hL2 : ContDiffAt ℝ 2 L (t, t - τ, u, um, v, vm) := hL.of_le (by norm_num)
  have hLp2 : ContDiffAt ℝ 2 L (t + τ, t, u_p, u, vp, v) := hLp.of_le (by norm_num)
  have hev_els : (fun p : TriJet12 ↦
      triMidEulerLagrange (triLagSum L) p.1 p.2.1 p.2.2.1 p.2.2.2) =ᶠ[𝓝 (q3, ap, a, am)]
      fun z ↦ elsgoltsJet L (triProjCurr z.1) (triProjPlus z.1) z.2.1 z.2.2.1 z.2.2.2 :=
    (((triProjCurr.comp triZ1).continuous.continuousAt.eventually (hL2.eventually (by simp))).and
      ((triProjPlus.comp triZ1).continuous.continuousAt.eventually
        (hLp2.eventually (by simp)))).mono fun z ⟨hz1, hz2⟩ ↦ by
      rcases z with ⟨⟨rp, rt, rtm, rup, ru, rum, rvp, rv, rvm⟩, b1, b2, b3⟩
      exact triMidEulerLagrange_triLagSum hz1 hz2 b1 b2 b3
  have hprol_eq : X.prolongTriJet2
      (fun p ↦ triMidEulerLagrange (triLagSum L) p.1 p.2.1 p.2.2.1 p.2.2.2) (q3, ap, a, am) =
      X.prolongElsgoltsJet L q3 ap a am := by
    rw [PlanarVectorField.prolongTriJet2_def, PlanarVectorField.prolongElsgoltsJet,
      PlanarVectorField.prolongTriJet2_def, Filter.EventuallyEq.fderiv_eq hev_els]
  rw [← triMidEulerLagrange_triLagSum (contDiffAt_delayLagInvarianceExpr hxi heta hL)
      (contDiffAt_delayLagInvarianceExpr hxi heta hLp) ap a am,
    triMidEulerLagrange_invarianceSum_eq huni hxi heta hper hL hLp ap a am, hprol_eq,
    triMidEulerLagrange_triLagSum hL2 hLp2 ap a am,
    planarPartialU_xi_eq_zero (fun s u₁ u₂ ↦ huni.xi_eq s u₁ u₂)]; ring

/-- Curve-level Elsgolts variational commutator identity along any `C³` curve `u : ℝ → ℝ`. -/
theorem elsgoltsCurve_delayLagInvarianceExpr_eq {X : PlanarVectorField}
    {L : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℝ} {u : ℝ → ℝ} {τ t : ℝ}
    (huni : IsDelayUniform τ X) (hxi : ContDiff ℝ 3 (fun p : ℝ × ℝ ↦ X.xi p.1 p.2))
    (heta : ContDiff ℝ 3 (fun p : ℝ × ℝ ↦ X.eta p.1 p.2))
    (hper : ∀ s, deriv (fun r ↦ X.xi r 0) (s + τ) = deriv (fun r ↦ X.xi r 0) s)
    (hL : ContDiffAt ℝ 3 L (delayJet1 u τ t)) (hLp : ContDiffAt ℝ 3 L (delayJet1 u τ (t + τ)))
    (hu : ContDiff ℝ 3 u) :
    elsgoltsCurve (X.delayLagInvarianceExpr L) τ u t =
      X.prolongElsgoltsCurve L τ u t +
      (planarPartialU (fun p ↦ X.eta p.1 p.2) t (u t) +
        planarTotalDeriv1 (fun p ↦ X.xi p.1 p.2) t (u t) (deriv u t) -
        deriv u t * planarPartialU (fun p ↦ X.xi p.1 p.2) t (u t)) * elsgoltsCurve L τ u t := by
  have hu1 : Differentiable ℝ u := (hu.of_le (by norm_num)).differentiable one_ne_zero
  have hu2 : Differentiable ℝ (deriv u) :=
    ((contDiff_deriv_real (n := 2) hu).of_le (by norm_num)).differentiable one_ne_zero
  have hLp' : ContDiffAt ℝ 3 L (t + τ, t, u (t + τ), u t, deriv u (t + τ), deriv u t) := by
    simpa [delayJet1_def, add_sub_cancel_right] using hLp
  rw [elsgoltsCurve_eq_elsgoltsJet (contDiffAt_delayLagInvarianceExpr hxi heta hL)
      (contDiffAt_delayLagInvarianceExpr hxi heta hLp) (hu1 _) (hu1 _) (hu1 _) (hu2 _) (hu2 _)
      (hu2 _), elsgoltsCurve_eq_elsgoltsJet (hL.of_le (by norm_num)) (hLp.of_le (by norm_num))
      (hu1 _) (hu1 _) (hu1 _) (hu2 _) (hu2 _) (hu2 _)]
  simpa [delayJet1_def, triJet1_def, PlanarVectorField.prolongElsgoltsCurve_def,
    add_sub_cancel_right] using elsgoltsJet_delayLagInvarianceExpr_eq huni hxi heta hper hL hLp'
      (deriv (deriv u) (t + τ)) (deriv (deriv u) t) (deriv (deriv u) (t - τ))

/-- Canonical `PointVectorField 1` bridge for the jet-level Elsgolts commutator identity via
`PlanarVectorField.toPointVectorField.symm`. -/
theorem elsgoltsJet_delayLagInvarianceExpr_pointVectorField_eq {Y : PointVectorField 1}
    {L : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℝ} {τ t u_p u um vp v vm : ℝ}
    (huni : IsDelayUniform τ (PlanarVectorField.toPointVectorField.symm Y))
    (hxi : ContDiff ℝ 3 (fun p : ℝ × ℝ ↦ Y.xi p.1 (fun _ ↦ p.2)))
    (heta : ContDiff ℝ 3 (fun p : ℝ × ℝ ↦ Y.eta p.1 (fun _ ↦ p.2) 0))
    (hper : ∀ s, deriv (fun r ↦ Y.xi r 0) (s + τ) = deriv (fun r ↦ Y.xi r 0) s)
    (hL : ContDiffAt ℝ 3 L (t, t - τ, u, um, v, vm))
    (hLp : ContDiffAt ℝ 3 L (t + τ, t, u_p, u, vp, v)) (ap a am : ℝ) :
    elsgoltsJet ((PlanarVectorField.toPointVectorField.symm Y).delayLagInvarianceExpr L)
        (t, t - τ, u, um, v, vm) (t + τ, t, u_p, u, vp, v) ap a am =
      (PlanarVectorField.toPointVectorField.symm Y).prolongElsgoltsJet L
        (t + τ, t, t - τ, u_p, u, um, vp, v, vm) ap a am +
      (planarPartialU (fun p ↦ Y.eta p.1 (fun _ ↦ p.2) 0) t u +
        planarTotalDeriv1 (fun p ↦ Y.xi p.1 (fun _ ↦ p.2)) t u v -
        v * planarPartialU (fun p ↦ Y.xi p.1 (fun _ ↦ p.2)) t u) *
        elsgoltsJet L (t, t - τ, u, um, v, vm) (t + τ, t, u_p, u, vp, v) ap a am :=
  elsgoltsJet_delayLagInvarianceExpr_eq huni hxi heta hper hL hLp ap a am

/-! ### 2. Necessary and sufficient invariance criteria for the Elsgolts equation -/

/-- On-shell jet reduction: whenever `elsgoltsJet L` vanishes, the Elsgolts operator of
`X(L) + L D(ξ)` coincides with `X.prolongElsgoltsJet L`. -/
theorem elsgoltsJet_delayLagInvarianceExpr_eq_of_eq_zero {X : PlanarVectorField}
    {L : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℝ} {τ t u_p u um vp v vm ap a am : ℝ}
    (huni : IsDelayUniform τ X) (hxi : ContDiff ℝ 3 (fun p : ℝ × ℝ ↦ X.xi p.1 p.2))
    (heta : ContDiff ℝ 3 (fun p : ℝ × ℝ ↦ X.eta p.1 p.2))
    (hper : ∀ s, deriv (fun r ↦ X.xi r 0) (s + τ) = deriv (fun r ↦ X.xi r 0) s)
    (hL : ContDiffAt ℝ 3 L (t, t - τ, u, um, v, vm))
    (hLp : ContDiffAt ℝ 3 L (t + τ, t, u_p, u, vp, v))
    (hshell : elsgoltsJet L (t, t - τ, u, um, v, vm) (t + τ, t, u_p, u, vp, v) ap a am = 0) :
    elsgoltsJet (X.delayLagInvarianceExpr L) (t, t - τ, u, um, v, vm)
        (t + τ, t, u_p, u, vp, v) ap a am =
      X.prolongElsgoltsJet L (t + τ, t, t - τ, u_p, u, um, vp, v, vm) ap a am := by
  rw [elsgoltsJet_delayLagInvarianceExpr_eq huni hxi heta hper hL hLp ap a am, hshell,
    mul_zero, add_zero]

/-- On-shell curve reduction: whenever `elsgoltsCurve L τ u t = 0`, the Elsgolts expression of
`X(L) + L D(ξ)` along `u` equals `X.prolongElsgoltsCurve L τ u t`. -/
theorem elsgoltsCurve_delayLagInvarianceExpr_eq_of_eq_zero {X : PlanarVectorField}
    {L : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℝ} {u : ℝ → ℝ} {τ t : ℝ}
    (huni : IsDelayUniform τ X) (hxi : ContDiff ℝ 3 (fun p : ℝ × ℝ ↦ X.xi p.1 p.2))
    (heta : ContDiff ℝ 3 (fun p : ℝ × ℝ ↦ X.eta p.1 p.2))
    (hper : ∀ s, deriv (fun r ↦ X.xi r 0) (s + τ) = deriv (fun r ↦ X.xi r 0) s)
    (hL : ContDiffAt ℝ 3 L (delayJet1 u τ t)) (hLp : ContDiffAt ℝ 3 L (delayJet1 u τ (t + τ)))
    (hu : ContDiff ℝ 3 u) (hshell : elsgoltsCurve L τ u t = 0) :
    elsgoltsCurve (X.delayLagInvarianceExpr L) τ u t = X.prolongElsgoltsCurve L τ u t := by
  rw [elsgoltsCurve_delayLagInvarianceExpr_eq huni hxi heta hper hL hLp hu, hshell,
    mul_zero, add_zero]

/-- Sufficiency of Lagrangian invariance on the jet manifold: if `X.IsDelayLagInvariant L`, then
`X` annihilates the Elsgolts equation at every on-shell jet point. -/
theorem prolongElsgoltsJet_eq_zero_of_isDelayLagInvariant {X : PlanarVectorField}
    {L : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℝ} {τ t u_p u um vp v vm ap a am : ℝ}
    (huni : IsDelayUniform τ X) (hxi : ContDiff ℝ 3 (fun p : ℝ × ℝ ↦ X.xi p.1 p.2))
    (heta : ContDiff ℝ 3 (fun p : ℝ × ℝ ↦ X.eta p.1 p.2))
    (hper : ∀ s, deriv (fun r ↦ X.xi r 0) (s + τ) = deriv (fun r ↦ X.xi r 0) s)
    (hL : ContDiffAt ℝ 3 L (t, t - τ, u, um, v, vm))
    (hLp : ContDiffAt ℝ 3 L (t + τ, t, u_p, u, vp, v)) (hinv : X.IsDelayLagInvariant L)
    (hshell : elsgoltsJet L (t, t - τ, u, um, v, vm) (t + τ, t, u_p, u, vp, v) ap a am = 0) :
    X.prolongElsgoltsJet L (t + τ, t, t - τ, u_p, u, um, vp, v, vm) ap a am = 0 := by
  rw [← elsgoltsJet_delayLagInvarianceExpr_eq_of_eq_zero huni hxi heta hper hL hLp hshell,
    show X.delayLagInvarianceExpr L = 0 from funext hinv, elsgoltsJet_def,
    show lagPartialV (0 : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℝ) = 0 from funext lagPartialV_zero,
    show lagPartialVm (0 : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℝ) = 0 from funext lagPartialVm_zero]
  simp [delayTotalDeriv_def, delayTotalDerivCurr_def, delayTotalDerivMinus_def]

/-- Sufficiency of Lagrangian invariance on solution curves: if `X.IsDelayLagInvariant L`, then
`X` annihilates the Elsgolts equation along every `C³` solution curve. -/
theorem prolongElsgoltsCurve_eq_zero_of_isDelayLagInvariant {X : PlanarVectorField}
    {L : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℝ} {u : ℝ → ℝ} {τ t : ℝ}
    (huni : IsDelayUniform τ X) (hxi : ContDiff ℝ 3 (fun p : ℝ × ℝ ↦ X.xi p.1 p.2))
    (heta : ContDiff ℝ 3 (fun p : ℝ × ℝ ↦ X.eta p.1 p.2))
    (hper : ∀ s, deriv (fun r ↦ X.xi r 0) (s + τ) = deriv (fun r ↦ X.xi r 0) s)
    (hL : ContDiffAt ℝ 3 L (delayJet1 u τ t)) (hLp : ContDiffAt ℝ 3 L (delayJet1 u τ (t + τ)))
    (hu : ContDiff ℝ 3 u) (hinv : X.IsDelayLagInvariant L)
    (hshell : elsgoltsCurve L τ u t = 0) :
    X.prolongElsgoltsCurve L τ u t = 0 := by
  rw [← elsgoltsCurve_delayLagInvarianceExpr_eq_of_eq_zero huni hxi heta hper hL hLp hu hshell,
    show X.delayLagInvarianceExpr L = 0 from funext hinv, elsgoltsCurve_def,
    show delayMomentumSum (0 : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℝ) τ u = fun _ ↦ 0 from
      funext fun _ ↦ by simp [delayMomentumSum_def]]; simp

/-- Jet-manifold invariance criterion for the Elsgolts equation: `X` annihilates `elsgoltsJet L`
on `{elsgoltsJet L = 0}` if and only if `elsgoltsJet (X.delayLagInvarianceExpr L)` vanishes on
that locus. -/
theorem elsgoltsJet_invariant_iff_invarianceExpr {X : PlanarVectorField}
    {L : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℝ} {τ : ℝ}
    (huni : IsDelayUniform τ X) (hxi : ContDiff ℝ 3 (fun p : ℝ × ℝ ↦ X.xi p.1 p.2))
    (heta : ContDiff ℝ 3 (fun p : ℝ × ℝ ↦ X.eta p.1 p.2))
    (hper : ∀ s, deriv (fun r ↦ X.xi r 0) (s + τ) = deriv (fun r ↦ X.xi r 0) s)
    (hL : ContDiff ℝ 3 L) :
    (∀ t u_p u um vp v vm ap a am : ℝ,
      elsgoltsJet L (t, t - τ, u, um, v, vm) (t + τ, t, u_p, u, vp, v) ap a am = 0 →
        X.prolongElsgoltsJet L (t + τ, t, t - τ, u_p, u, um, vp, v, vm) ap a am = 0) ↔
    (∀ t u_p u um vp v vm ap a am : ℝ,
      elsgoltsJet L (t, t - τ, u, um, v, vm) (t + τ, t, u_p, u, vp, v) ap a am = 0 →
        elsgoltsJet (X.delayLagInvarianceExpr L) (t, t - τ, u, um, v, vm)
          (t + τ, t, u_p, u, vp, v) ap a am = 0) :=
  ⟨fun h t u_p u um vp v vm ap a am hs ↦
    (elsgoltsJet_delayLagInvarianceExpr_eq_of_eq_zero huni hxi heta hper
      hL.contDiffAt hL.contDiffAt hs).trans (h t u_p u um vp v vm ap a am hs),
   fun h t u_p u um vp v vm ap a am hs ↦
    (elsgoltsJet_delayLagInvarianceExpr_eq_of_eq_zero huni hxi heta hper
      hL.contDiffAt hL.contDiffAt hs).symm.trans (h t u_p u um vp v vm ap a am hs)⟩

/-- Solution-curve invariance criterion for the Elsgolts equation: for `C³` solutions `u` of
`elsgoltsCurve L τ u = 0`, `X.prolongElsgoltsCurve L τ u` vanishes if and only if
`elsgoltsCurve (X.delayLagInvarianceExpr L) τ u` vanishes. -/
theorem elsgoltsCurve_invariant_iff_on_solutions {X : PlanarVectorField}
    {L : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℝ} {τ : ℝ}
    (huni : IsDelayUniform τ X) (hxi : ContDiff ℝ 3 (fun p : ℝ × ℝ ↦ X.xi p.1 p.2))
    (heta : ContDiff ℝ 3 (fun p : ℝ × ℝ ↦ X.eta p.1 p.2))
    (hper : ∀ s, deriv (fun r ↦ X.xi r 0) (s + τ) = deriv (fun r ↦ X.xi r 0) s)
    (hL : ContDiff ℝ 3 L) :
    (∀ u : ℝ → ℝ, ContDiff ℝ 3 u → (∀ t, elsgoltsCurve L τ u t = 0) →
      ∀ t, X.prolongElsgoltsCurve L τ u t = 0) ↔
    (∀ u : ℝ → ℝ, ContDiff ℝ 3 u → (∀ t, elsgoltsCurve L τ u t = 0) →
      ∀ t, elsgoltsCurve (X.delayLagInvarianceExpr L) τ u t = 0) :=
  ⟨fun h u hu hs t ↦ (elsgoltsCurve_delayLagInvarianceExpr_eq_of_eq_zero huni hxi heta hper
    hL.contDiffAt hL.contDiffAt hu (hs t)).trans (h u hu hs t),
   fun h u hu hs t ↦ (elsgoltsCurve_delayLagInvarianceExpr_eq_of_eq_zero huni hxi heta hper
    hL.contDiffAt hL.contDiffAt hu (hs t)).symm.trans (h u hu hs t)⟩

/-- Canonical `PointVectorField 1` formulation of the solution-curve invariance criterion for the
Elsgolts equation. -/
theorem elsgoltsCurve_invariant_pointVectorField_iff_on_solutions {Y : PointVectorField 1}
    {L : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℝ} {τ : ℝ}
    (huni : IsDelayUniform τ (PlanarVectorField.toPointVectorField.symm Y))
    (hxi : ContDiff ℝ 3 (fun p : ℝ × ℝ ↦ Y.xi p.1 (fun _ ↦ p.2)))
    (heta : ContDiff ℝ 3 (fun p : ℝ × ℝ ↦ Y.eta p.1 (fun _ ↦ p.2) 0))
    (hper : ∀ s, deriv (fun r ↦ Y.xi r 0) (s + τ) = deriv (fun r ↦ Y.xi r 0) s)
    (hL : ContDiff ℝ 3 L) :
    (∀ u : ℝ → ℝ, ContDiff ℝ 3 u → (∀ t, elsgoltsCurve L τ u t = 0) →
      ∀ t, (PlanarVectorField.toPointVectorField.symm Y).prolongElsgoltsCurve L τ u t = 0) ↔
    (∀ u : ℝ → ℝ, ContDiff ℝ 3 u → (∀ t, elsgoltsCurve L τ u t = 0) →
      ∀ t, elsgoltsCurve ((PlanarVectorField.toPointVectorField.symm Y).delayLagInvarianceExpr L)
        τ u t = 0) :=
  elsgoltsCurve_invariant_iff_on_solutions huni hxi heta hper hL

end Papers.arxiv_2302_05589
