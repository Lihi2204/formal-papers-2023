module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mobin Ahmad, Gazala, Mohd Bila, "A note on
   $LP$-Kenmotsu manifolds admitting Ricci-Yamabe solitons", arXiv:2301.02632 (v1),
   https://arxiv.org/abs/2301.02632. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_02632.Preliminaries

import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Gradient Ricci-Yamabe Solitons on Lorentzian Para-Kenmotsu Manifolds

Formalization of Section 4 (theoretical results) of Ahmad--Gazala--Bilal (`arXiv:2301.02632v1`),
deriving the operator form, curvature identity, and inner-product contraction for gradient
Ricci-Yamabe solitons on $LP$-Kenmotsu manifolds (`(4.2)`--`(4.13)`), proving triviality of
gradient Ricci-Yamabe solitons under constant scalar curvature (Theorem 4.1), and deducing
the Einstein property and shrinking regimes for gradient Ricci and gradient Einstein solitons
(Corollaries 4.2--4.4).

## Main declarations

- `Papers.arxiv_2301_02632.IsGradientRicciYamabeSoliton.leviCivitaConnection_lorentzGrad`
  (`(4.2)`): `∇_u (grad_g v) + σ Q u + (Λ - ρ r / 2) • u = 0`.
- `Papers.arxiv_2301_02632.IsGradientRicciYamabeSoliton.curvatureTensor_lorentzGrad`
  (`(4.5)` and `(4.7)`): curvature identity `R(u, w)(grad_g v)` on an $LP$-Kenmotsu manifold.
- `Papers.arxiv_2301_02632.IsGradientRicciYamabeSoliton.mvfderiv_potential_sub` (`(4.11)`):
  differential relation `dv(w) ν(u) - dv(u) ν(w) = (ρ / 2)(dr(u) ν(w) - dr(w) ν(u))`.
- `Papers.arxiv_2301_02632.gradientRicciYamabeSoliton_trivial_of_const_scalarCurvature`
  (Theorem 4.1): `dv = 0` and `grad_g v = 0` everywhere (and `v` is constant on any connected
  component) when the scalar curvature is constant.
- `Papers.arxiv_2301_02632.gradientRicciYamabeSoliton_einstein_and_lambda` (Corollary 4.2),
  `gradientRicciSoliton_isShrinkingSoliton` (Corollary 4.3), and
  `gradientEinsteinSoliton_isShrinkingSoliton` (Corollary 4.4).

## Source correspondence

- `main.tex` (`arXiv:2301.02632v1`), Section 4:
  - Equations `\label{4.2}`--`\label{4.11}`: `leviCivitaConnection_lorentzGrad`,
    `curvatureTensor_lorentzGrad`, `mvfderiv_potential_sub`.
  - Theorem 4.1: `gradientRicciYamabeSoliton_trivial_of_const_scalarCurvature`.
  - Equations `\label{4.12}`--`\label{4.13}` and Corollaries 4.2, 4.3, 4.4:
    `gradientRicciYamabeSoliton_einstein_and_lambda`, `gradientRicciSoliton_isShrinkingSoliton`,
    `gradientEinsteinSoliton_isShrinkingSoliton`.

## Formalization Notes

None in the main theorem or corollaries (note that Corollary 4.2 in `main.tex:418` writes
"gradient Ricci soliton" in the prose while stating the general `(σ, ρ)` formula
`Λ = ρ n (n - 1) / 2 - σ (n - 1)`, which is formalized in full `(σ, ρ)` generality here).
-/

public section

open Bundle CovariantDerivative FiberBundle Manifold TauCeti TauCeti.Manifold VectorField
open scoped ContDiff Manifold Topology

noncomputable section

namespace Papers.arxiv_2301_02632

section Section4Theorems

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {m : ℕ} {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
  {hlor : IsLorentzianMetric m g}
  {S : LorentzianAlmostParacontactMetric g hlor}

/-- **Equation `(4.2)`**: operator form of a gradient Ricci-Yamabe soliton `(g, v, Λ, σ, ρ)`,
`∇_u (grad_g v) + σ Q u + (Λ - ρ r / 2) • u = 0`. -/
theorem IsGradientRicciYamabeSoliton.leviCivitaConnection_lorentzGrad
    {v : M → ℝ} {Λ σ ρ : ℝ}
    (hsol : IsGradientRicciYamabeSoliton g v Λ σ ρ) (x : M) (u : TangentSpace I x) :
    g.leviCivitaConnection (lorentzGrad g v) x u + σ • g.ricciOpCLM x u +
      (Λ - ρ * g.scalarCurvature g.leviCivitaConnection x / 2) • u = 0 := by
  rw [← sub_eq_zero]; refine (g.nondegenerate x).1 _ fun w ↦ ?_
  change g x (g.leviCivitaConnection (lorentzGrad g v) x u + σ • g.ricciOpCLM x u +
    (Λ - ρ * g.scalarCurvature g.leviCivitaConnection x / 2) • u - 0) w = 0
  rw [sub_zero, map_add, map_add, map_smul, map_smul, add_apply, add_apply, smul_apply,
    smul_apply, smul_eq_mul, smul_eq_mul, ← g.hessian_apply, g.apply_ricciOpCLM_apply]
  exact hsol.soliton_eq x u w

/-- **Equations `(4.5)` and `(4.7)`**: curvature action `R(u, w)(grad_g v)` for a gradient
Ricci-Yamabe soliton on an $LP$-Kenmotsu manifold with canonical $\nu$-Einstein Ricci form. -/
theorem IsGradientRicciYamabeSoliton.curvatureTensor_lorentzGrad
    (hS : S.IsLPKenmotsu) (hRic : S.HasCanonicalRicciForm) (hm : 1 ≤ m)
    {v : M → ℝ} {Λ σ ρ : ℝ}
    (hsol : IsGradientRicciYamabeSoliton g v Λ σ ρ) (x : M) (u w : TangentSpace I x) :
    let n : ℝ := (Module.finrank ℝ E : ℝ)
    let r : ℝ := g.scalarCurvature g.leviCivitaConnection x
    let dr := mvfderiv I (g.scalarCurvature g.leviCivitaConnection) x
    g.leviCivitaConnection.curvatureTensor x u w (lorentzGrad g v x) =
      (((n - 1) * ρ - 2 * σ) / (2 * (n - 1))) • (dr u • w - dr w • u) +
        (σ / (n - 1)) • (dr w * S.ν x u - dr u * S.ν x w) • S.ζ x -
        (σ * (r / (n - 1) - n)) • (S.ν x u • w - S.ν x w • u) := by
  dsimp only
  let n : ℝ := (Module.finrank ℝ E : ℝ)
  let r : ℝ := g.scalarCurvature g.leviCivitaConnection x
  let dr := mvfderiv I (g.scalarCurvature g.leviCivitaConnection) x
  have hn1 : (Module.finrank ℝ E : ℝ) - 1 ≠ 0 :=
    finrank_sub_one_ne_zero_of_isLorentzianMetric hm hlor x
  have hr : ContMDiff I 𝓘(ℝ) ∞ (g.scalarCurvature g.leviCivitaConnection) :=
    LorentzianAlmostParacontactMetric.contMDiff_scalarCurvature g
  let c : M → ℝ := fun y ↦ Λ - ρ * g.scalarCurvature g.leviCivitaConnection y / 2
  have hc : ContMDiff I 𝓘(ℝ) ∞ c :=
    contMDiff_const.sub ((contMDiff_const.mul hr).div_const 2)
  let P : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y := fun y ↦
    (-σ) • g.ricciOpCLM y - c y • ContinuousLinearMap.id ℝ (TangentSpace I y)
  have hP_apply : ∀ (y : M) (z : TangentSpace I y),
      P y z = (-σ) • g.ricciOpCLM y z - c y • z := fun y z ↦ by
    simp [P]
  have hPsmooth : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] E) y (P y)) := by
    refine (contMDiff_hom_iff P).2 fun τ hτ ↦ ?_
    have h1 : CMDiff ∞ (T% fun y ↦ g.ricciOpCLM y (τ y)) := fun y ↦
      (g.contMDiff_ricciOpCLM y).clm_bundle_apply (hτ y)
    refine (((contMDiff_const (c := -σ)).smul_section h1).sub_section
      (hc.smul_section hτ)).congr fun y ↦ ?_
    dsimp only [Pi.sub_apply, Pi.smul_apply']
    exact congrArg (TotalSpace.mk' E y) (hP_apply y (τ y)).symm
  have hZP : ∀ (y : M) (z : TangentSpace I y),
      g.leviCivitaConnection (lorentzGrad g v) y z = P y z := by
    intro y z
    have h42 := hsol.leviCivitaConnection_lorentzGrad y z
    rw [hP_apply y z]; dsimp only [c]
    rw [← add_zero ((-σ) • g.ricciOpCLM y z -
      (Λ - ρ * g.scalarCurvature g.leviCivitaConnection y / 2) • z), ← h42]
    module
  obtain ⟨U, hU, rfl⟩ := exists_contMDiff_section_eq I E ∞ u
  obtain ⟨W, hW, rfl⟩ := exists_contMDiff_section_eq I E ∞ w
  rw [g.leviCivitaConnection.curvatureTensor_apply x hU hW (contMDiff_lorentzGrad g hsol.contMDiff),
    g.curvatureOperator_of_leviCivitaConnection_eq hPsmooth hZP hU hW x]
  have hdc (a : TangentSpace I x) : mvfderiv I c x a = -(ρ / 2) * dr a := by
    have hd1 : MDiffAt (fun y ↦ ρ * g.scalarCurvature g.leviCivitaConnection y / 2) x :=
      (((contMDiff_const.mul hr).div_const 2) x).mdifferentiableAt (by simp)
    have hmul : (fun y ↦ ρ * g.scalarCurvature g.leviCivitaConnection y / 2) =
        fun y ↦ (ρ / 2) * g.scalarCurvature g.leviCivitaConnection y :=
      funext fun y ↦ by ring
    change mvfderiv I (fun y ↦ Λ - ρ * g.scalarCurvature g.leviCivitaConnection y / 2) x a = _
    rw [mvfderiv_fun_sub (mdifferentiableAt_const (c := Λ)) hd1, hmul,
      mvfderiv_fun_mul (mdifferentiableAt_const (c := ρ / 2)) ((hr x).mdifferentiableAt (by simp)),
      mvfderiv_const, mvfderiv_const]
    simp only [sub_apply, zero_apply, add_apply, smul_apply, smul_eq_mul]
    dsimp only [dr]; ring
  have hhom_P (a b : TangentSpace I x) :
      g.leviCivitaConnection.hom g.leviCivitaConnection P x a b =
        (-σ) • g.leviCivitaConnection.hom g.leviCivitaConnection g.ricciOpCLM x a b +
          ((ρ / 2) * dr a) • b := by
    obtain ⟨B, hBsmooth, rfl⟩ := exists_contMDiff_section_eq I E ∞ b
    have hPd : MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun z ↦ TangentSpace I z →L[ℝ] TangentSpace I z) y (P y)) x :=
      (hPsmooth x).mdifferentiableAt (by simp)
    have hQd : MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun z ↦ TangentSpace I z →L[ℝ] TangentSpace I z) y (g.ricciOpCLM y)) x :=
      (g.contMDiff_ricciOpCLM x).mdifferentiableAt (by simp)
    have hB : MDiffAt (T% B) x := (hBsmooth x).mdifferentiableAt (by simp)
    have hQB : MDiffAt (T% fun y ↦ g.ricciOpCLM y (B y)) x :=
      ((g.contMDiff_ricciOpCLM x).clm_bundle_apply (hBsmooth x)).mdifferentiableAt (by simp)
    have hcd : MDiffAt c x := (hc x).mdifferentiableAt (by simp)
    have hcBneg : MDiffAt (T% (-(c • B))) x :=
      (((hc.smul_section hBsmooth).neg_section) x).mdifferentiableAt (by simp)
    have hPB : (fun y ↦ P y (B y)) =
        (fun _ : M ↦ -σ) • (fun y ↦ g.ricciOpCLM y (B y)) + (-(c • B)) := by
      ext y; simp [hP_apply y (B y), sub_eq_add_neg]
    have hleib1 := g.leviCivitaConnection.isCovariantDerivativeOnUniv.leibniz hQB
      (mdifferentiableAt_const (c := -σ))
    have hleib2 := g.leviCivitaConnection.isCovariantDerivativeOnUniv.leibniz hB hcd
    rw [g.leviCivitaConnection.hom_apply g.leviCivitaConnection hPd hB a,
      g.leviCivitaConnection.hom_apply g.leviCivitaConnection hQd hB a]
    change g.leviCivitaConnection (fun y ↦ P y (B y)) x a - P x (g.leviCivitaConnection B x a) = _
    rw [hPB, g.leviCivitaConnection.isCovariantDerivativeOnUniv.add
        ((mdifferentiableAt_const (c := -σ)).smul_section hQB) hcBneg,
      add_apply, hleib1, add_apply, smul_apply, mvfderiv_const,
      ContinuousLinearMap.smulRight_apply, zero_apply, zero_smul, add_zero,
      g.leviCivitaConnection.isCovariantDerivativeOnUniv.neg (hcd.smul_section hB),
      neg_apply, hleib2,
      add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      hP_apply x (g.leviCivitaConnection B x a), hdc a]
    module
  rw [hhom_P (U x) (W x), hhom_P (W x) (U x),
    hS.hom_ricciOpCLM_of_hasCanonicalRicciForm hRic x (U x) (W x),
    hS.hom_ricciOpCLM_of_hasCanonicalRicciForm hRic x (W x) (U x),
    g.apply_comm x (W x) (U x)]
  dsimp only [n, r, dr]
  have hcoeffW : (-σ) * (mvfderiv I (g.scalarCurvature g.leviCivitaConnection) x (W x) /
      ((Module.finrank ℝ E : ℝ) - 1)) + (ρ / 2) *
      mvfderiv I (g.scalarCurvature g.leviCivitaConnection) x (W x) =
      (((Module.finrank ℝ E : ℝ) - 1) * ρ - 2 * σ) / (2 * ((Module.finrank ℝ E : ℝ) - 1)) *
        mvfderiv I (g.scalarCurvature g.leviCivitaConnection) x (W x) := by
    field_simp [hn1]; ring
  have hcoeffU : (-σ) * (mvfderiv I (g.scalarCurvature g.leviCivitaConnection) x (U x) /
      ((Module.finrank ℝ E : ℝ) - 1)) + (ρ / 2) *
      mvfderiv I (g.scalarCurvature g.leviCivitaConnection) x (U x) =
      (((Module.finrank ℝ E : ℝ) - 1) * ρ - 2 * σ) / (2 * ((Module.finrank ℝ E : ℝ) - 1)) *
        mvfderiv I (g.scalarCurvature g.leviCivitaConnection) x (U x) := by
    field_simp [hn1]; ring
  have hζc : (-σ) * (mvfderiv I (g.scalarCurvature g.leviCivitaConnection) x (U x) /
      ((Module.finrank ℝ E : ℝ) - 1) * S.ν x (W x)) -
      (-σ) * (mvfderiv I (g.scalarCurvature g.leviCivitaConnection) x (W x) /
      ((Module.finrank ℝ E : ℝ) - 1) * S.ν x (U x)) =
      σ / ((Module.finrank ℝ E : ℝ) - 1) *
        (mvfderiv I (g.scalarCurvature g.leviCivitaConnection) x (W x) * S.ν x (U x) -
          mvfderiv I (g.scalarCurvature g.leviCivitaConnection) x (U x) * S.ν x (W x)) := by
    field_simp [hn1]; ring
  simp only [smul_sub, sub_smul, smul_smul]
  calc _ = ((-σ) * (mvfderiv I (g.scalarCurvature g.leviCivitaConnection) x (U x) /
          ((Module.finrank ℝ E : ℝ) - 1)) +
        (ρ / 2) * mvfderiv I (g.scalarCurvature g.leviCivitaConnection) x (U x)) • W x -
        ((-σ) * (mvfderiv I (g.scalarCurvature g.leviCivitaConnection) x (W x) /
          ((Module.finrank ℝ E : ℝ) - 1)) +
        (ρ / 2) * mvfderiv I (g.scalarCurvature g.leviCivitaConnection) x (W x)) • U x +
        ((-σ) * (mvfderiv I (g.scalarCurvature g.leviCivitaConnection) x (U x) /
          ((Module.finrank ℝ E : ℝ) - 1) * S.ν x (W x)) -
        (-σ) * (mvfderiv I (g.scalarCurvature g.leviCivitaConnection) x (W x) /
          ((Module.finrank ℝ E : ℝ) - 1) * S.ν x (U x))) • S.ζ x +
        (σ * (g.scalarCurvature g.leviCivitaConnection x / ((Module.finrank ℝ E : ℝ) - 1) -
          (Module.finrank ℝ E : ℝ))) • (S.ν x (W x) • U x - S.ν x (U x) • W x) := by
          module
    _ = _ := by
          rw [hcoeffU, hcoeffW, hζc]; module

/-- **Inner-product contraction of `(4.7)` with `ζ` (`main.tex:395`)**:
`dv(w) ν(u) - dv(u) ν(w) = (ρ / 2) (dr(u) ν(w) - dr(w) ν(u))`. -/
theorem IsGradientRicciYamabeSoliton.mvfderiv_potential_sub
    (hS : S.IsLPKenmotsu) (hRic : S.HasCanonicalRicciForm) (hm : 1 ≤ m)
    {v : M → ℝ} {Λ σ ρ : ℝ}
    (hsol : IsGradientRicciYamabeSoliton g v Λ σ ρ) (x : M) (u w : TangentSpace I x) :
    mvfderiv I v x w * S.ν x u - mvfderiv I v x u * S.ν x w =
      (ρ / 2) * (mvfderiv I (g.scalarCurvature g.leviCivitaConnection) x u * S.ν x w -
        mvfderiv I (g.scalarCurvature g.leviCivitaConnection) x w * S.ν x u) := by
  have hn1 : (Module.finrank ℝ E : ℝ) - 1 ≠ 0 :=
    finrank_sub_one_ne_zero_of_isLorentzianMetric hm hlor x
  have h1 := congrArg (fun z ↦ g x z (S.ζ x))
    (hsol.curvatureTensor_lorentzGrad hS hRic hm x u w)
  rw [hS.apply_curvatureTensor_zeta x u w (lorentzGrad g v x),
    g.apply_comm x w (lorentzGrad g v x), g.apply_comm x u (lorentzGrad g v x),
    apply_lorentzGrad_apply, apply_lorentzGrad_apply] at h1
  simp only [map_sub, map_add, map_smul, sub_apply, add_apply, smul_apply, smul_eq_mul,
    S.g_zeta_zeta, S.g_apply_zeta_right] at h1
  have h3 : (σ * (g.scalarCurvature g.leviCivitaConnection x /
      ((Module.finrank ℝ E : ℝ) - 1) - (Module.finrank ℝ E : ℝ))) *
      (S.ν x u * S.ν x w - S.ν x w * S.ν x u) = 0 := by ring
  have h2 : (((Module.finrank ℝ E : ℝ) - 1) * ρ - 2 * σ) /
      (2 * ((Module.finrank ℝ E : ℝ) - 1)) *
      (mvfderiv I (g.scalarCurvature g.leviCivitaConnection) x u * S.ν x w -
        mvfderiv I (g.scalarCurvature g.leviCivitaConnection) x w * S.ν x u) +
      (σ / ((Module.finrank ℝ E : ℝ) - 1)) *
        (mvfderiv I (g.scalarCurvature g.leviCivitaConnection) x w * S.ν x u -
          mvfderiv I (g.scalarCurvature g.leviCivitaConnection) x u * S.ν x w) * (-1) =
      (ρ / 2) * (mvfderiv I (g.scalarCurvature g.leviCivitaConnection) x u * S.ν x w -
        mvfderiv I (g.scalarCurvature g.leviCivitaConnection) x w * S.ν x u) := by
    field_simp [hn1]; ring
  linarith

/-- **Theorem 4.1**: on an $LP$-Kenmotsu manifold of spatial dimension `1 ≤ m`
(`n ≥ 2`) with canonical $\nu$-Einstein Ricci form and constant scalar curvature, any gradient
Ricci-Yamabe soliton `(g, v, Λ, σ, ρ)` has `dv = 0` and `grad_g v = 0` everywhere (so `v` is
locally constant, hence constant on any connected manifold). -/
theorem gradientRicciYamabeSoliton_trivial_of_const_scalarCurvature
    (hS : S.IsLPKenmotsu) (hRic : S.HasCanonicalRicciForm) (hm : 1 ≤ m)
    {v : M → ℝ} {Λ σ ρ r₀ : ℝ}
    (hR : ∀ y : M, g.scalarCurvature g.leviCivitaConnection y = r₀)
    (hsol : IsGradientRicciYamabeSoliton g v Λ σ ρ) :
    (∀ (x : M) (w : TangentSpace I x), mvfderiv I v x w = 0) ∧
      (∀ x : M, lorentzGrad g v x = 0) := by
  have hconst : g.scalarCurvature g.leviCivitaConnection = fun _ : M ↦ r₀ := funext hR
  have hdv : ∀ (x : M) (w : TangentSpace I x), mvfderiv I v x w = 0 := by
    intro x w
    -- First show `R(u, z)(grad_g v) = 0` from `(4.7)` and `r = n(n - 1)`
    obtain ⟨hr₀, _⟩ := hS.scalarCurvature_eq_and_ricciTensor_eq_of_const hRic hm hR x
    have hn1 : (Module.finrank ℝ E : ℝ) - 1 ≠ 0 :=
      finrank_sub_one_ne_zero_of_isLorentzianMetric hm hlor x
    have hR_zero (a b : TangentSpace I x) :
        g.leviCivitaConnection.curvatureTensor x a b (lorentzGrad g v x) = 0 := by
      have h47 := hsol.curvatureTensor_lorentzGrad hS hRic hm x a b
      dsimp only at h47
      rw [hR x, hr₀, hconst, mvfderiv_const, zero_apply, zero_apply] at h47
      have hc : (Module.finrank ℝ E : ℝ) * ((Module.finrank ℝ E : ℝ) - 1) /
          ((Module.finrank ℝ E : ℝ) - 1) - (Module.finrank ℝ E : ℝ) = 0 := by
        field_simp [hn1]; ring
      rw [h47, hc]; simp
    -- Contract `a ↦ R(a, w)(grad_g v)` to get `Ric(w, grad_g v) = 0`, hence `(n - 1) dv(w) = 0`
    have hric_zero : g.leviCivitaConnection.ricciTensor x w (lorentzGrad g v x) = 0 := by
      rw [g.leviCivitaConnection.ricciTensor_apply]
      have hmap : ((g.leviCivitaConnection.curvatureTensor x).flip w).flip
          (lorentzGrad g v x) = 0 := by
        ext a; exact hR_zero a w
      rw [hmap, map_zero]
    obtain ⟨_, hric_einstein⟩ := hS.scalarCurvature_eq_and_ricciTensor_eq_of_const hRic hm hR x
    have hmul := hric_einstein w (lorentzGrad g v x)
    rw [hric_zero, g.apply_comm x w (lorentzGrad g v x), apply_lorentzGrad_apply] at hmul
    exact (mul_eq_zero.mp hmul.symm).resolve_left hn1
  refine ⟨hdv, fun x ↦ ?_⟩
  rw [lorentzGrad_def]
  have hzero : mvfderiv I v x = 0 := by ext w; exact hdv x w
  rw [hzero]; simp

/-- **Corollary 4.2 (`(4.12)`--`(4.13)`)**: an $LP$-Kenmotsu manifold of spatial dimension
`1 ≤ m` (`n ≥ 2`) with canonical $\nu$-Einstein Ricci form and constant scalar curvature
admitting a gradient Ricci-Yamabe soliton `(g, v, Λ, σ, ρ)` is Einstein (`Ric = (n - 1) g`) and
satisfies `Λ = ρ n (n - 1) / 2 - σ (n - 1)`. -/
theorem gradientRicciYamabeSoliton_einstein_and_lambda
    (hS : S.IsLPKenmotsu) (hRic : S.HasCanonicalRicciForm) (hm : 1 ≤ m)
    {v : M → ℝ} {Λ σ ρ r₀ : ℝ}
    (hR : ∀ y : M, g.scalarCurvature g.leviCivitaConnection y = r₀)
    (hsol : IsGradientRicciYamabeSoliton g v Λ σ ρ) (x : M) :
    let n : ℝ := (Module.finrank ℝ E : ℝ)
    (∀ u w : TangentSpace I x, g.leviCivitaConnection.ricciTensor x u w = (n - 1) * g x u w) ∧
      Λ = ρ * n * (n - 1) / 2 - σ * (n - 1) := by
  dsimp only
  obtain ⟨hr₀, hric⟩ := hS.scalarCurvature_eq_and_ricciTensor_eq_of_const hRic hm hR x
  obtain ⟨_, hgrad⟩ :=
    gradientRicciYamabeSoliton_trivial_of_const_scalarCurvature hS hRic hm hR hsol
  have hhess : g.hessian v x (S.ζ x) (S.ζ x) = 0 := by
    rw [g.hessian_apply]
    have hgrad_fun : lorentzGrad g v = 0 := funext hgrad
    rw [hgrad_fun]; simp
  have hse := hsol.soliton_eq x (S.ζ x) (S.ζ x)
  rw [hhess, hS.ricciTensor_zeta_zeta x, S.g_zeta_zeta, hR x, hr₀] at hse
  refine ⟨hric, ?_⟩
  linarith

/-- **Corollary 4.3**: an $LP$-Kenmotsu manifold of spatial dimension `1 ≤ m` (`n ≥ 2`) with
canonical $\nu$-Einstein Ricci form and constant scalar curvature admitting a gradient Ricci
soliton (`σ = 1, ρ = 0`) has `Λ = -(n - 1) < 0`, hence is shrinking (`IsShrinkingSoliton Λ`). -/
theorem gradientRicciSoliton_isShrinkingSoliton
    (hS : S.IsLPKenmotsu) (hRic : S.HasCanonicalRicciForm) (hm : 1 ≤ m)
    {v : M → ℝ} {Λ r₀ : ℝ}
    (hR : ∀ y : M, g.scalarCurvature g.leviCivitaConnection y = r₀)
    (hsol : IsGradientRicciYamabeSoliton g v Λ 1 0) (x : M) :
    Λ = -((Module.finrank ℝ E : ℝ) - 1) ∧ IsShrinkingSoliton Λ := by
  obtain ⟨_, hlam⟩ := gradientRicciYamabeSoliton_einstein_and_lambda hS hRic hm hR hsol x
  have hlam' : Λ = -((Module.finrank ℝ E : ℝ) - 1) := by linarith
  have hdim := finrank_eq_succ_of_isLorentzianMetric hlor x
  have h2 : (2 : ℝ) ≤ (Module.finrank ℝ E : ℝ) := by
    exact_mod_cast (by omega : 2 ≤ Module.finrank ℝ E)
  refine ⟨hlam', ?_⟩
  rw [isShrinkingSoliton_iff]; linarith

/-- **Corollary 4.4**: an $LP$-Kenmotsu manifold of spatial dimension `1 ≤ m` (`n ≥ 2`) with
canonical $\nu$-Einstein Ricci form and constant scalar curvature admitting a gradient Einstein
soliton (`σ = 1, ρ = -1`) has `Λ = -(n - 1)(n + 2) / 2 < 0`, hence is shrinking
(`IsShrinkingSoliton Λ`). -/
theorem gradientEinsteinSoliton_isShrinkingSoliton
    (hS : S.IsLPKenmotsu) (hRic : S.HasCanonicalRicciForm) (hm : 1 ≤ m)
    {v : M → ℝ} {Λ r₀ : ℝ}
    (hR : ∀ y : M, g.scalarCurvature g.leviCivitaConnection y = r₀)
    (hsol : IsGradientRicciYamabeSoliton g v Λ 1 (-1)) (x : M) :
    let n : ℝ := (Module.finrank ℝ E : ℝ)
    Λ = -((n - 1) * (n + 2) / 2) ∧ IsShrinkingSoliton Λ := by
  dsimp only
  obtain ⟨_, hlam⟩ := gradientRicciYamabeSoliton_einstein_and_lambda hS hRic hm hR hsol x
  have hlam' : Λ = -(((Module.finrank ℝ E : ℝ) - 1) * ((Module.finrank ℝ E : ℝ) + 2) / 2) := by
    linarith
  have hdim := finrank_eq_succ_of_isLorentzianMetric hlor x
  have h2 : (2 : ℝ) ≤ (Module.finrank ℝ E : ℝ) := by
    exact_mod_cast (by omega : 2 ≤ Module.finrank ℝ E)
  refine ⟨hlam', ?_⟩
  rw [isShrinkingSoliton_iff, hlam']
  nlinarith

end Section4Theorems

end Papers.arxiv_2301_02632
