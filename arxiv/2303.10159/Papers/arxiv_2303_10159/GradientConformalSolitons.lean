module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mehraj Ahmad Lone, Towseef Ali Wani,
   "Conformal Ricci solitons on generalized ($\kappa, \mu$)-space forms", arXiv:2303.10159,
   https://arxiv.org/abs/2303.10159, DOI: https://doi.org/10.1142/S0219887822502267. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_10159.CurvatureIdentities

import Mathlib.Analysis.InnerProductSpace.Orthonormal
import TauCeti.Geometry.Manifold.MFDeriv.Constancy
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Riemann
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-!
# Gradient Conformal Ricci Solitons on Generalized $(\kappa, \mu)$-Space Forms

Formalization of Sections 3.4–3.6 of Lone–Wani (`arXiv:2303.10159`) on
`(2n + 1)`-dimensional generalized `(κ, μ)`-space forms admitting conformal gradient Ricci
solitons `(f, λ, p)` (under standard Lean axioms):

- **Lemma 3.4** (`lemma_3_4_general`, `lemma_3_4_of_const_pressure`): curvature identity for
  `R(X, Y)(grad f)` including the conformal pressure derivative `(1 / 2)(Y(p) X - X(p) Y)` and
  corrected signs.
- **Theorem 3.5** (`theorem_3_5`, `theorem_3_5_of_const_pressure`): constancy of the soliton
  potential `f` when `n ≥ 1`, `f₁`, `f₃` are constant with `f₁ ≠ f₃`, `g(h ·, grad f) = 0`, and
  `dp = ξ(p) η` (or `dp = 0`).
- **Theorem 3.6** (`theorem_3_6_shrinking`, `theorem_3_6_steady`, `theorem_3_6_expanding`,
  `theorem_3_6`, `theorem_3_6_of_const_pressure`): repaired soliton classification with threshold
  `2 f₃ - 6 f₂ - 4n f₁ - 2 / (2n + 1)`.
-/

public section

open Bundle CovariantDerivative FiberBundle Manifold VectorField
open scoped ContDiff InnerProductSpace Manifold Topology

noncomputable section

namespace Papers.arxiv_2303_10159

section GradientConformalSolitons

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

omit [T2Space M] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private theorem exists_horiz_nonnull
    (S : TauCeti.Manifold.AlmostContactMetricStructure I M)
    {n : ℕ} (hdim : Module.finrank ℝ E = 2 * n + 1) (hn : 1 ≤ n) (x : M) :
    ∃ u : TangentSpace I x, S.η x u = 0 ∧ inner ℝ u u ≠ 0 := by
  let e := stdOrthonormalBasis ℝ (TangentSpace I x)
  by_contra hall
  push Not at hall
  have he_col : ∀ i, e i = S.η x (e i) • S.ξ x := fun i ↦ by
    have hi0 := hall (e i - S.η x (e i) • S.ξ x) (by simp)
    rwa [real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at hi0
  have hsum_η2 :
      (∑ i : Fin (Module.finrank ℝ (TangentSpace I x)), S.η x (e i) * S.η x (e i)) = 1 := by
    simpa only [S.inner_ξ_left, S.inner_ξ_right, S.η_ξ] using
      e.sum_inner_mul_inner (S.ξ x) (S.ξ x)
  have hsum_e :
      (∑ i : Fin (Module.finrank ℝ (TangentSpace I x)), inner ℝ (e i) (e i)) =
        2 * (n : ℝ) + 1 := by
    have hb_self : ∀ i, inner ℝ (e i) (e i) = 1 := fun i ↦ by
      rw [real_inner_self_eq_norm_sq, e.norm_eq_one i, one_pow]
    simp only [hb_self, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one, show Module.finrank ℝ (TangentSpace I x) = 2 * n + 1 from hdim]
    push_cast
    ring
  have hsum_eq :
      (∑ i : Fin (Module.finrank ℝ (TangentSpace I x)), inner ℝ (e i) (e i)) = 1 := by
    calc (∑ i, inner ℝ (e i) (e i))
        = ∑ i, S.η x (e i) * S.η x (e i) := Finset.sum_congr rfl fun i _ ↦ by
          conv_lhs => rw [he_col i]
          rw [inner_smul_left, inner_smul_right, S.inner_ξ_ξ, RCLike.conj_to_real]
          ring
      _ = 1 := hsum_η2
  have h0 : 2 * n + 1 = 1 := by exact_mod_cast hsum_e.symm.trans hsum_eq
  omega

omit [FiniteDimensional ℝ E] [T2Space M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private theorem apply_eq_of_mvfderiv_eq_zero [PreconnectedSpace M]
    {g : M → ℝ} (hg : ContMDiff I 𝓘(ℝ) ∞ g)
    (hzero : ∀ (x : M) (u : TangentSpace I x), mvfderiv I g x u = 0) (x y : M) :
    g x = g y :=
  (hg.mdifferentiable (by simp)).apply_eq_of_mfderiv_eq_zero
    (fun z ↦ TauCeti.mvfderiv_eq_zero_iff.mp (ContinuousLinearMap.ext fun u ↦ hzero z u)) x y

/-! ### 1. Curvature Tensor Applied to the Potential Gradient -/

/-- Curvature formula for `R(X, Y)(grad f)` on a `(2n + 1)`-dimensional generalized
`(κ, μ)`-space form admitting a conformal gradient Ricci soliton `(f, λ, p)`, including the
conformal pressure derivative `(1 / 2)(Y(p) X - X(p) Y)` and corrected signs. -/
theorem lemma_3_4_general
    {S : TauCeti.Manifold.AlmostContactMetricStructure I M}
    {h : ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x}
    {f₁ f₂ f₃ f₄ f₅ f₆ : M → ℝ}
    (hgm : IsGeneralizedKappaMuSpaceForm S h f₁ f₂ f₃ f₄ f₅ f₆)
    {n : ℕ} (hdim : Module.finrank ℝ E = 2 * n + 1)
    (hr : HasReebDerivativeFormula S h f₁ f₃ f₄ f₆)
    {f : M → ℝ} {lam : ℝ} {p : M → ℝ}
    (hsol : IsConformalGradientRicciSoliton I f lam p)
    {X Y : Π x : M, TangentSpace I x}
    (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) (x : M) :
    (leviCivitaConnection I M).curvatureTensor x (X x) (Y x)
        (TauCeti.Manifold.mgradient I f x) =
      (1 / 2 : ℝ) • (mvfderiv I p x (Y x) • X x - mvfderiv I p x (X x) • Y x) +
        (mvfderiv I (fun y ↦ 2 * (n : ℝ) * f₁ y + 3 * f₂ y - f₃ y) x (Y x) • X x -
          mvfderiv I (fun y ↦ 2 * (n : ℝ) * f₁ y + 3 * f₂ y - f₃ y) x (X x) • Y x) +
        ((3 * f₂ x + (2 * (n : ℝ) - 1) * f₃ x) * (f₃ x - f₁ x)) •
          ((2 * inner ℝ (S.φ x (X x)) (Y x)) • S.ξ x +
            S.η x (Y x) • S.φ x (X x) - S.η x (X x) • S.φ x (Y x)) +
        ((3 * f₂ x + (2 * (n : ℝ) - 1) * f₃ x) * (f₆ x - f₄ x)) •
          (S.η x (Y x) • S.φ x (h x (X x)) - S.η x (X x) • S.φ x (h x (Y x))) +
        (mvfderiv I (fun y ↦ 3 * f₂ y + (2 * (n : ℝ) - 1) * f₃ y) x (X x) * S.η x (Y x) -
          mvfderiv I (fun y ↦ 3 * f₂ y + (2 * (n : ℝ) - 1) * f₃ y) x (Y x) * S.η x (X x)) •
          S.ξ x +
        ((2 * (n : ℝ) - 1) * f₄ x - f₆ x) • (covDerivH h Y X x - covDerivH h X Y x) +
        (mvfderiv I (fun y ↦ (2 * (n : ℝ) - 1) * f₄ y - f₆ y) x (Y x) • h x (X x) -
          mvfderiv I (fun y ↦ (2 * (n : ℝ) - 1) * f₄ y - f₆ y) x (X x) • h x (Y x)) := by
  let _ : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  have hf : ContMDiff I 𝓘(ℝ) ∞ f :=
    (isConformalGradientRicciSoliton_iff.mp hsol).1
  have hp : ContMDiff I 𝓘(ℝ) ∞ p := contMDiff_p_of_isConformalGradientRicciSoliton hsol hdim
  have ha := hgm.isAdaptedPhiTensor
  let α : M → ℝ := fun y ↦ 2 * (n : ℝ) * f₁ y + 3 * f₂ y - f₃ y
  let β : M → ℝ := fun y ↦ 3 * f₂ y + (2 * (n : ℝ) - 1) * f₃ y
  let γ : M → ℝ := fun y ↦ (2 * (n : ℝ) - 1) * f₄ y - f₆ y
  let c : M → ℝ := fun y ↦ (lam - (p y / 2 + 1 / (2 * (n : ℝ) + 1))) - α y
  have hα : ContMDiff I 𝓘(ℝ) ∞ α :=
    ((contMDiff_const.mul hgm.1).add (contMDiff_const.mul hgm.2.1)).sub hgm.2.2.1
  have hβ : ContMDiff I 𝓘(ℝ) ∞ β :=
    (contMDiff_const.mul hgm.2.1).add (contMDiff_const.mul hgm.2.2.1)
  have hγ : ContMDiff I 𝓘(ℝ) ∞ γ :=
    (contMDiff_const.mul hgm.2.2.2.1).sub hgm.2.2.2.2.2.1
  have hc : ContMDiff I 𝓘(ℝ) ∞ c :=
    (contMDiff_const.sub ((hp.div_const 2).add contMDiff_const)).sub hα
  have hG : CMDiff ∞ (T% (TauCeti.Manifold.mgradient I f)) :=
    TauCeti.Manifold.contMDiff_mgradient hf
  have hgrad_cov : ∀ (Z : Π y : M, TangentSpace I y) (y : M),
      leviCivitaConnection I M (TauCeti.Manifold.mgradient I f) y (Z y) =
        (c • Z + (β * fun z ↦ S.η z (Z z)) • S.ξ - γ • (fun z ↦ h z (Z z))) y := by
    intro Z y
    rw [leviCivitaConnection_mgradient_eq_of_isConformalGradientRicciSoliton hsol y (Z y),
      hgm.ricciOperator_eq hdim y (Z y), hdim]
    change _ = c y • Z y + (β y * S.η y (Z y)) • S.ξ y - γ y • h y (Z y)
    dsimp only [c, α, β, γ]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    module
  have hsecond : ∀ {U V : Π y : M, TangentSpace I y},
      CMDiff ∞ (T% U) → CMDiff ∞ (T% V) →
      leviCivitaConnection I M
          (fun y ↦ leviCivitaConnection I M (TauCeti.Manifold.mgradient I f) y (V y)) x (U x) =
        mvfderiv I c x (U x) • V x + c x • leviCivitaConnection I M V x (U x) +
          (mvfderiv I β x (U x) * S.η x (V x) +
            β x * mvfderiv I (fun y ↦ S.η y (V y)) x (U x)) • S.ξ x +
          (β x * S.η x (V x)) • leviCivitaConnection I M S.ξ x (U x) -
          mvfderiv I γ x (U x) • h x (V x) -
          γ x • leviCivitaConnection I M (fun y ↦ h y (V y)) x (U x) := by
    intro U V hU hV
    have hfun : (fun y ↦ leviCivitaConnection I M (TauCeti.Manifold.mgradient I f) y (V y)) =
        c • V + (β * fun z ↦ S.η z (V z)) • S.ξ - γ • (fun z ↦ h z (V z)) :=
      funext fun y ↦ hgrad_cov V y
    have h1 : CMDiff ∞ (T% (c • V)) := hc.smul_section hV
    have h2 : CMDiff ∞ (T% ((β * fun z ↦ S.η z (V z)) • S.ξ)) :=
      (hβ.mul (S.contMDiff_η_apply hV)).smul_section S.contMDiff_ξ
    have h3 : CMDiff ∞ (T% (γ • (fun z ↦ h z (V z)))) :=
      hγ.smul_section (hgm.contMDiff_h_apply hV)
    have hcov := (leviCivitaConnection I M).isCovariantDerivativeOn (s := Set.univ)
    rw [hfun,
      hcov.sub ((h1.add_section h2).contMDiffAt.mdifferentiableAt (by simp))
        (h3.contMDiffAt.mdifferentiableAt (by simp)) (Set.mem_univ x),
      hcov.add (h1.contMDiffAt.mdifferentiableAt (by simp))
        (h2.contMDiffAt.mdifferentiableAt (by simp)) (Set.mem_univ x),
      hcov.leibniz (hV.contMDiffAt.mdifferentiableAt (by simp))
        (hc.contMDiffAt.mdifferentiableAt (by simp)) (Set.mem_univ x),
      hcov.leibniz (S.mdifferentiableAt_ξ x)
        ((hβ.mul (S.contMDiff_η_apply hV)).contMDiffAt.mdifferentiableAt (by simp))
        (Set.mem_univ x),
      hcov.leibniz ((hgm.contMDiff_h_apply hV).contMDiffAt.mdifferentiableAt (by simp))
        (hγ.contMDiffAt.mdifferentiableAt (by simp)) (Set.mem_univ x),
      mvfderiv_mul (hβ.contMDiffAt.mdifferentiableAt (by simp)) (S.mdifferentiableAt_η_apply hV x)]
    simp only [sub_apply, add_apply, smul_apply, Pi.mul_apply, ContinuousLinearMap.smulRight_apply]
    module
  have hmc : ∀ u : TangentSpace I x,
      mvfderiv I c x u = -(1 / 2 : ℝ) * mvfderiv I p x u - mvfderiv I α x u := by
    intro u
    have hfun : c =
        (fun _ : M ↦ lam - 1 / (2 * (n : ℝ) + 1)) - ((fun _ : M ↦ (1 / 2 : ℝ)) * p + α) :=
      funext fun y ↦ by simp only [c, Pi.sub_apply, Pi.add_apply, Pi.mul_apply]; ring
    have h2 : MDifferentiableAt I 𝓘(ℝ) ((fun _ : M ↦ (1 / 2 : ℝ)) * p) x :=
      mdifferentiableAt_const.mul (hp.contMDiffAt.mdifferentiableAt (by simp))
    have h3 : MDifferentiableAt I 𝓘(ℝ) α x := hα.contMDiffAt.mdifferentiableAt (by simp)
    rw [hfun, mvfderiv_sub mdifferentiableAt_const (h2.add h3), mvfderiv_add h2 h3,
      mvfderiv_mul mdifferentiableAt_const (hp.contMDiffAt.mdifferentiableAt (by simp)),
      mvfderiv_const, mvfderiv_const]
    simp only [sub_apply, add_apply, smul_apply, zero_apply, smul_eq_mul]
    ring
  have htors : leviCivitaConnection I M Y x (X x) - leviCivitaConnection I M X x (Y x) -
      mlieBracket I X Y x = 0 := by
    have ht : leviCivitaConnection I M Y x (X x) - leviCivitaConnection I M X x (Y x) =
        mlieBracket I X Y x :=
      ((leviCivitaConnection I M).torsion_eq_zero_iff.mp
        (isLeviCivitaConnection_leviCivitaConnection (I := I) (M := M)).torsion)
        (hX.contMDiffAt.mdifferentiableAt (by simp))
        (hY.contMDiffAt.mdifferentiableAt (by simp))
    rw [ht, sub_self]
  have h2d := S.twoDEta_eq_covDerivEta hX hY x
  rw [S.twoDEta_def, hr.covDerivEta_eq X hY x, hr.covDerivEta_eq Y hX x,
    S.inner_φ_left x (Y x) (X x), real_inner_comm (Y x) (S.φ x (X x)),
    ha.inner_φ_h x (Y x) (X x), real_inner_comm (Y x) (S.φ x (h x (X x)))] at h2d
  have hbr_η :
      mvfderiv I (fun y ↦ S.η y (Y y)) x (X x) - mvfderiv I (fun y ↦ S.η y (X y)) x (Y x) -
        S.η x (mlieBracket I X Y x) =
      2 * (f₃ x - f₁ x) * inner ℝ (S.φ x (X x)) (Y x) := by
    rw [h2d, real_inner_comm (Y x) (S.φ x (X x))]
    ring
  have hbr_h : h x (mlieBracket I X Y x) =
      h x (leviCivitaConnection I M Y x (X x)) - h x (leviCivitaConnection I M X x (Y x)) := by
    rw [← sub_eq_zero.mp htors, map_sub]
  rw [(leviCivitaConnection I M).curvatureTensor_apply x hX hY hG,
    (leviCivitaConnection I M).curvatureOperator_apply, hsecond hX hY, hsecond hY hX,
    hgrad_cov (mlieBracket I X Y) x, hmc (X x), hmc (Y x), hr x (X x), hr x (Y x)]
  change _ - (c x • mlieBracket I X Y x +
      (β x * S.η x (mlieBracket I X Y x)) • S.ξ x - γ x • h x (mlieBracket I X Y x)) = _
  rw [hbr_h]
  have hstep1 : c x • (leviCivitaConnection I M Y x (X x) - leviCivitaConnection I M X x (Y x) -
      mlieBracket I X Y x) = 0 := by rw [htors, smul_zero]
  have hstep2 : (β x * (mvfderiv I (fun y ↦ S.η y (Y y)) x (X x) -
      mvfderiv I (fun y ↦ S.η y (X y)) x (Y x) - S.η x (mlieBracket I X Y x))) • S.ξ x =
      (β x * (2 * (f₃ x - f₁ x) * inner ℝ (S.φ x (X x)) (Y x))) • S.ξ x := by rw [hbr_η]
  change _ = (1 / 2 : ℝ) • (mvfderiv I p x (Y x) • X x - mvfderiv I p x (X x) • Y x) +
    (mvfderiv I α x (Y x) • X x - mvfderiv I α x (X x) • Y x) +
    (β x * (f₃ x - f₁ x)) • ((2 * inner ℝ (S.φ x (X x)) (Y x)) • S.ξ x +
      S.η x (Y x) • S.φ x (X x) - S.η x (X x) • S.φ x (Y x)) +
    (β x * (f₆ x - f₄ x)) • (S.η x (Y x) • S.φ x (h x (X x)) - S.η x (X x) • S.φ x (h x (Y x))) +
    (mvfderiv I β x (X x) * S.η x (Y x) - mvfderiv I β x (Y x) * S.η x (X x)) • S.ξ x +
    γ x • (covDerivH h Y X x - covDerivH h X Y x) +
    (mvfderiv I γ x (Y x) • h x (X x) - mvfderiv I γ x (X x) • h x (Y x))
  rw [covDerivH_def, covDerivH_def,
    TauCeti.Manifold.covDerivEndo_apply (fun _ hU ↦ hgm.contMDiff_h_apply hU)
      (hX.contMDiffAt.mdifferentiableAt (by simp)) (Y x),
    TauCeti.Manifold.covDerivEndo_apply (fun _ hU ↦ hgm.contMDiff_h_apply hU)
      (hY.contMDiffAt.mdifferentiableAt (by simp)) (X x)]
  linear_combination (norm := module) hstep1 + hstep2

/-- Constant conformal pressure specialization (`dp = 0`) of `lemma_3_4_general`. -/
theorem lemma_3_4_of_const_pressure
    {S : TauCeti.Manifold.AlmostContactMetricStructure I M}
    {h : ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x}
    {f₁ f₂ f₃ f₄ f₅ f₆ : M → ℝ}
    (hgm : IsGeneralizedKappaMuSpaceForm S h f₁ f₂ f₃ f₄ f₅ f₆)
    {n : ℕ} (hdim : Module.finrank ℝ E = 2 * n + 1)
    (hr : HasReebDerivativeFormula S h f₁ f₃ f₄ f₆)
    {f : M → ℝ} {lam : ℝ} {p : M → ℝ}
    (hsol : IsConformalGradientRicciSoliton I f lam p)
    (hp_const : ∀ (x : M) (u : TangentSpace I x), mvfderiv I p x u = 0)
    {X Y : Π x : M, TangentSpace I x}
    (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) (x : M) :
    (leviCivitaConnection I M).curvatureTensor x (X x) (Y x)
        (TauCeti.Manifold.mgradient I f x) =
      (mvfderiv I (fun y ↦ 2 * (n : ℝ) * f₁ y + 3 * f₂ y - f₃ y) x (Y x) • X x -
          mvfderiv I (fun y ↦ 2 * (n : ℝ) * f₁ y + 3 * f₂ y - f₃ y) x (X x) • Y x) +
        ((3 * f₂ x + (2 * (n : ℝ) - 1) * f₃ x) * (f₃ x - f₁ x)) •
          ((2 * inner ℝ (S.φ x (X x)) (Y x)) • S.ξ x +
            S.η x (Y x) • S.φ x (X x) - S.η x (X x) • S.φ x (Y x)) +
        ((3 * f₂ x + (2 * (n : ℝ) - 1) * f₃ x) * (f₆ x - f₄ x)) •
          (S.η x (Y x) • S.φ x (h x (X x)) - S.η x (X x) • S.φ x (h x (Y x))) +
        (mvfderiv I (fun y ↦ 3 * f₂ y + (2 * (n : ℝ) - 1) * f₃ y) x (X x) * S.η x (Y x) -
          mvfderiv I (fun y ↦ 3 * f₂ y + (2 * (n : ℝ) - 1) * f₃ y) x (Y x) * S.η x (X x)) •
          S.ξ x +
        ((2 * (n : ℝ) - 1) * f₄ x - f₆ x) • (covDerivH h Y X x - covDerivH h X Y x) +
        (mvfderiv I (fun y ↦ (2 * (n : ℝ) - 1) * f₄ y - f₆ y) x (Y x) • h x (X x) -
          mvfderiv I (fun y ↦ (2 * (n : ℝ) - 1) * f₄ y - f₆ y) x (X x) • h x (Y x)) := by
  rw [lemma_3_4_general hgm hdim hr hsol hX hY x, hp_const x (Y x), hp_const x (X x)]
  simp only [zero_smul, sub_self, smul_zero, zero_add]

/-! ### 2. Constancy of the Soliton Potential and Soliton Classification -/

private theorem mgradient_eq_zero_of_theorem_3_5
    {S : TauCeti.Manifold.AlmostContactMetricStructure I M}
    {h : ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x}
    {f₁ f₂ f₃ f₄ f₅ f₆ : M → ℝ}
    (hgm : IsGeneralizedKappaMuSpaceForm S h f₁ f₂ f₃ f₄ f₅ f₆)
    {n : ℕ} (hdim : Module.finrank ℝ E = 2 * n + 1) (hn : 1 ≤ n)
    (hr : HasReebDerivativeFormula S h f₁ f₃ f₄ f₆)
    {f : M → ℝ} {lam : ℝ} {p : M → ℝ}
    (hsol : IsConformalGradientRicciSoliton I f lam p)
    (hh_grad : ∀ (x : M) (u : TangentSpace I x),
      inner ℝ (h x u) (TauCeti.Manifold.mgradient I f x) = 0)
    (hf₁ : ∀ x y : M, f₁ x = f₁ y)
    (hf₃ : ∀ x y : M, f₃ x = f₃ y)
    (hf₁₃ : ∀ x : M, f₁ x ≠ f₃ x)
    (hp_ξ : ∀ (x : M) (u : TangentSpace I x),
      mvfderiv I p x u = mvfderiv I p x (S.ξ x) * S.η x u)
    (x : M) :
    TauCeti.Manifold.mgradient I f x = 0 := by
  let _ : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  have hf : ContMDiff I 𝓘(ℝ) ∞ f :=
    (isConformalGradientRicciSoliton_iff.mp hsol).1
  have ha := hgm.isAdaptedPhiTensor
  have hcurv_ξ : ∀ (y : M) (u : TangentSpace I y),
      inner ℝ ((leviCivitaConnection I M).curvatureTensor y (S.ξ y) u
        (TauCeti.Manifold.mgradient I f y)) (S.ξ y) = 0 := by
    intro y u
    obtain ⟨Y, hY, hYu⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ u
    have hlem := congrArg (fun w ↦ inner ℝ w (S.ξ y))
      (lemma_3_4_general hgm hdim hr hsol S.contMDiff_ξ hY y)
    rw [hYu, S.inner_ξ_right, S.inner_ξ_right] at hlem
    change S.η y (((leviCivitaConnection I M).curvatureTensor y (S.ξ y) u)
        (TauCeti.Manifold.mgradient I f y)) =
      S.η y ((1 / 2 : ℝ) • (mvfderiv I p y u • S.ξ y - mvfderiv I p y (S.ξ y) • u) +
        (mvfderiv I (fun z ↦ 2 * (n : ℝ) * f₁ z + 3 * f₂ z - f₃ z) y u • S.ξ y -
          mvfderiv I (fun z ↦ 2 * (n : ℝ) * f₁ z + 3 * f₂ z - f₃ z) y (S.ξ y) • u) +
        ((3 * f₂ y + (2 * (n : ℝ) - 1) * f₃ y) * (f₃ y - f₁ y)) •
          ((2 * inner ℝ (S.φ y (S.ξ y)) u) • S.ξ y +
            S.η y u • S.φ y (S.ξ y) - S.η y (S.ξ y) • S.φ y u) +
        ((3 * f₂ y + (2 * (n : ℝ) - 1) * f₃ y) * (f₆ y - f₄ y)) •
          (S.η y u • S.φ y (h y (S.ξ y)) - S.η y (S.ξ y) • S.φ y (h y u)) +
        (mvfderiv I (fun z ↦ 3 * f₂ z + (2 * (n : ℝ) - 1) * f₃ z) y (S.ξ y) * S.η y u -
          mvfderiv I (fun z ↦ 3 * f₂ z + (2 * (n : ℝ) - 1) * f₃ z) y u * S.η y (S.ξ y)) •
          S.ξ y +
        ((2 * (n : ℝ) - 1) * f₄ y - f₆ y) • (covDerivH h Y S.ξ y - covDerivH h S.ξ Y y) +
        (mvfderiv I (fun z ↦ (2 * (n : ℝ) - 1) * f₄ z - f₆ z) y u • h y (S.ξ y) -
          mvfderiv I (fun z ↦ (2 * (n : ℝ) - 1) * f₄ z - f₆ z) y (S.ξ y) • h y u)) at hlem
    simp only [map_add, map_sub, map_smul, smul_eq_mul, S.η_ξ, S.φ_ξ, inner_zero_left,
      mul_zero, zero_smul, zero_add, S.η_φ, ha.h_ξ, ha.η_apply] at hlem
    have hγ_ξ : S.η y (covDerivH h Y S.ξ y - covDerivH h S.ξ Y y) = 0 := by
      rw [covDerivH_def, covDerivH_def,
        TauCeti.Manifold.covDerivEndo_apply (fun _ hU ↦ hgm.contMDiff_h_apply hU)
          (S.mdifferentiableAt_ξ y) (Y y),
        TauCeti.Manifold.covDerivEndo_apply (fun _ hU ↦ hgm.contMDiff_h_apply hU)
          (hY.contMDiffAt.mdifferentiableAt (by simp)) (S.ξ y)]
      have h1 : (fun z ↦ h z (S.ξ z)) = 0 := funext fun z ↦ ha.h_ξ z
      have h2 : S.η y (leviCivitaConnection I M (fun z ↦ h z (Y z)) y (S.ξ y)) = 0 := by
        rw [← hr.mvfderiv_η_apply_ξ ha (hgm.contMDiff_h_apply hY) y]
        have hηh : (fun z ↦ S.η z (h z (Y z))) = fun _ ↦ (0 : ℝ) :=
          funext fun z ↦ ha.η_apply z (Y z)
        rw [hηh, mvfderiv_const, zero_apply]
      have hz0 : (0 : TangentSpace I y →L[ℝ] TangentSpace I y) (Y y) = 0 := rfl
      simp only [h1, (leviCivitaConnection I M).zero, Pi.zero_apply, hz0,
        map_sub, (S.η y).map_zero, ha.η_apply, h2]
      ring
    have hαβ_const :
        (fun z ↦ 2 * (n : ℝ) * f₁ z + 3 * f₂ z - f₃ z) -
          (fun z ↦ 3 * f₂ z + (2 * (n : ℝ) - 1) * f₃ z) =
        fun _ ↦ 2 * (n : ℝ) * (f₁ y - f₃ y) := funext fun z ↦ by
      simp only [Pi.sub_apply]
      rw [hf₁ z y, hf₃ z y]
      ring
    have hmd_α : MDifferentiableAt I 𝓘(ℝ)
        (fun z ↦ 2 * (n : ℝ) * f₁ z + 3 * f₂ z - f₃ z) y :=
      (((mdifferentiableAt_const.mul (hgm.1.contMDiffAt.mdifferentiableAt (by simp))).add
        (mdifferentiableAt_const.mul (hgm.2.1.contMDiffAt.mdifferentiableAt (by simp)))).sub
        (hgm.2.2.1.contMDiffAt.mdifferentiableAt (by simp)))
    have hmd_β : MDifferentiableAt I 𝓘(ℝ)
        (fun z ↦ 3 * f₂ z + (2 * (n : ℝ) - 1) * f₃ z) y :=
      ((mdifferentiableAt_const.mul (hgm.2.1.contMDiffAt.mdifferentiableAt (by simp))).add
        (mdifferentiableAt_const.mul (hgm.2.2.1.contMDiffAt.mdifferentiableAt (by simp))))
    have hd_sub : ∀ w : TangentSpace I y,
        mvfderiv I (fun z ↦ 2 * (n : ℝ) * f₁ z + 3 * f₂ z - f₃ z) y w =
          mvfderiv I (fun z ↦ 3 * f₂ z + (2 * (n : ℝ) - 1) * f₃ z) y w := fun w ↦ by
      have hsub := mvfderiv_sub hmd_α hmd_β (x := y)
      rw [hαβ_const, mvfderiv_const] at hsub
      have hw := congrArg (fun L ↦ L w) hsub
      simp only [sub_apply] at hw
      exact sub_eq_zero.mp hw.symm
    rw [map_sub] at hγ_ξ
    rw [S.inner_ξ_right, hlem, hp_ξ y u, hd_sub u, hd_sub (S.ξ y), hγ_ξ]
    simp only [(S.η y).map_zero, mul_zero, sub_zero, add_zero]
    ring
  let a : M → ℝ := fun y ↦ mvfderiv I f y (S.ξ y)
  have hgrad_col : ∀ y : M, TauCeti.Manifold.mgradient I f y = a y • S.ξ y := by
    intro y
    apply ext_inner_right ℝ
    intro u
    have hhξ : inner ℝ (h y u) (S.ξ y) = 0 := by
      rw [ha.symm, ha.h_ξ, inner_zero_right]
    have hhf : mvfderiv I f y (h y u) = 0 := by
      rw [← TauCeti.Manifold.inner_mgradient, real_inner_comm, hh_grad y u]
    have h0 := hcurv_ξ y u
    rw [(isMetricCompatible_leviCivitaConnection (I := I) (M := M)).inner_curvatureTensor_eq_neg,
      hgm.curvatureTensor_ξ_left y u (S.ξ y), S.inner_ξ_right, S.η_ξ] at h0
    simp only [map_add, map_sub, map_smul, one_smul, smul_eq_mul, hhξ, hhf,
      TauCeti.Manifold.inner_mgradient] at h0
    have hfac : (f₁ y - f₃ y) * (S.η y u * a y - mvfderiv I f y u) = 0 := by
      dsimp only [a]; linarith
    have heq : mvfderiv I f y u = a y * S.η y u := by
      rcases mul_eq_zero.mp hfac with h1 | h2
      · exact absurd (sub_eq_zero.mp h1) (hf₁₃ y)
      · linarith [sub_eq_zero.mp h2]
    rw [TauCeti.Manifold.inner_mgradient, heq, inner_smul_left, RCLike.conj_to_real,
      S.inner_ξ_left, mul_comm]
  have ha_diff : ContMDiff I 𝓘(ℝ) ∞ a := by
    have hfun : a = fun y ↦ inner ℝ (TauCeti.Manifold.mgradient I f y) (S.ξ y) :=
      funext fun y ↦ (TauCeti.Manifold.inner_mgradient (S.ξ y)).symm
    rw [hfun]
    exact ContMDiff.inner_bundle (IB := I) (F := E) (E := fun y : M ↦ TangentSpace I y)
      (TauCeti.Manifold.contMDiff_mgradient hf) S.contMDiff_ξ
  have hhoriz_rel : ∀ u : TangentSpace I x, S.η x u = 0 →
      a x * ((f₃ x - f₁ x) * inner ℝ u u + (f₆ x - f₄ x) * inner ℝ (h x u) u) =
        -((2 * (n : ℝ) - 1) * f₄ x - f₆ x) * inner ℝ (h x u) (S.φ x u) := by
    intro u huη
    have hcov := (leviCivitaConnection I M).isCovariantDerivativeOn (s := Set.univ)
    have h1 := leviCivitaConnection_mgradient_eq_of_isConformalGradientRicciSoliton hsol x u
    have hfun : TauCeti.Manifold.mgradient I f = a • S.ξ := funext hgrad_col
    rw [hfun, hcov.leibniz (S.mdifferentiableAt_ξ x)
      (ha_diff.contMDiffAt.mdifferentiableAt (by simp)) (Set.mem_univ x), add_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, hr x u, hgm.ricciOperator_eq hdim x u, huη] at h1
    have hself : inner ℝ u (S.φ x u) = 0 := by
      have hsym : inner ℝ u (S.φ x u) = -inner ℝ u (S.φ x u) := by
        nth_rw 1 [S.inner_φ_right, real_inner_comm]
      linarith
    have h2 := congrArg (fun w ↦ inner ℝ w (S.φ x u)) h1
    simp only [inner_add_left, inner_sub_left, inner_smul_left, RCLike.conj_to_real,
      S.inner_ξ_left, S.η_φ, mul_zero, zero_smul, sub_zero, S.inner_φ_φ', huη,
      ha.η_apply, hself] at h2
    linarith
  obtain ⟨u, huη, hunorm⟩ := exists_horiz_nonnull S hdim hn x
  have heq1 := hhoriz_rel u huη
  have heq2 := hhoriz_rel (S.φ x u) (S.η_φ x u)
  have hφ2 : S.φ x (S.φ x u) = -u := by rw [S.φ_apply_φ, huη, zero_smul, add_zero]
  have hcancel : inner ℝ (h x (S.φ x u)) (S.φ x (S.φ x u)) = -inner ℝ (h x u) (S.φ x u) := by
    rw [ha.h_φ, hφ2, inner_neg_left, inner_neg_right, neg_neg, S.inner_φ_right, neg_neg]
  rw [hcancel, S.inner_φ_φ', huη, mul_zero, sub_zero, ha.h_φ, inner_neg_left, S.inner_φ_φ',
    ha.η_apply, zero_mul, sub_zero] at heq2
  have hsum : 2 * a x * (f₃ x - f₁ x) * inner ℝ u u = 0 := by linarith
  have ha0 : a x = 0 := by
    rcases mul_eq_zero.mp hsum with h1 | h2
    · rcases mul_eq_zero.mp h1 with h1' | h3
      · linarith
      · exact absurd (sub_eq_zero.mp h3).symm (hf₁₃ x)
    · exact absurd h2 hunorm
  rw [hgrad_col x, ha0, zero_smul]

/-- On a `(2n + 1)`-dimensional (`n ≥ 1`) preconnected generalized `(κ, μ)`-space form with
constant `f₁ ≠ f₃`, `g(h ·, grad f) = 0`, and `dp = ξ(p) η`, any conformal gradient Ricci soliton
has constant potential `f`. -/
theorem theorem_3_5
    [PreconnectedSpace M]
    {S : TauCeti.Manifold.AlmostContactMetricStructure I M}
    {h : ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x}
    {f₁ f₂ f₃ f₄ f₅ f₆ : M → ℝ}
    (hgm : IsGeneralizedKappaMuSpaceForm S h f₁ f₂ f₃ f₄ f₅ f₆)
    {n : ℕ} (hdim : Module.finrank ℝ E = 2 * n + 1) (hn : 1 ≤ n)
    (hr : HasReebDerivativeFormula S h f₁ f₃ f₄ f₆)
    {f : M → ℝ} {lam : ℝ} {p : M → ℝ}
    (hsol : IsConformalGradientRicciSoliton I f lam p)
    (hh_grad : ∀ (x : M) (u : TangentSpace I x),
      inner ℝ (h x u) (TauCeti.Manifold.mgradient I f x) = 0)
    (hf₁ : ∀ x y : M, f₁ x = f₁ y)
    (hf₃ : ∀ x y : M, f₃ x = f₃ y)
    (hf₁₃ : ∀ x : M, f₁ x ≠ f₃ x)
    (hp_ξ : ∀ (x : M) (u : TangentSpace I x),
      mvfderiv I p x u = mvfderiv I p x (S.ξ x) * S.η x u)
    (x y : M) :
    f x = f y := by
  have hf : ContMDiff I 𝓘(ℝ) ∞ f :=
    (isConformalGradientRicciSoliton_iff.mp hsol).1
  refine apply_eq_of_mvfderiv_eq_zero hf (fun z u ↦ ?_) x y
  rw [← TauCeti.Manifold.inner_mgradient,
    mgradient_eq_zero_of_theorem_3_5 hgm hdim hn hr hsol hh_grad hf₁ hf₃ hf₁₃ hp_ξ z,
    inner_zero_left]

/-- Constant conformal pressure specialization (`dp = 0`) of `theorem_3_5`. -/
theorem theorem_3_5_of_const_pressure
    [PreconnectedSpace M]
    {S : TauCeti.Manifold.AlmostContactMetricStructure I M}
    {h : ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x}
    {f₁ f₂ f₃ f₄ f₅ f₆ : M → ℝ}
    (hgm : IsGeneralizedKappaMuSpaceForm S h f₁ f₂ f₃ f₄ f₅ f₆)
    {n : ℕ} (hdim : Module.finrank ℝ E = 2 * n + 1) (hn : 1 ≤ n)
    (hr : HasReebDerivativeFormula S h f₁ f₃ f₄ f₆)
    {f : M → ℝ} {lam : ℝ} {p : M → ℝ}
    (hsol : IsConformalGradientRicciSoliton I f lam p)
    (hh_grad : ∀ (x : M) (u : TangentSpace I x),
      inner ℝ (h x u) (TauCeti.Manifold.mgradient I f x) = 0)
    (hf₁ : ∀ x y : M, f₁ x = f₁ y)
    (hf₃ : ∀ x y : M, f₃ x = f₃ y)
    (hf₁₃ : ∀ x : M, f₁ x ≠ f₃ x)
    (hp_const : ∀ (x : M) (u : TangentSpace I x), mvfderiv I p x u = 0)
    (x y : M) :
    f x = f y :=
  theorem_3_5 hgm hdim hn hr hsol hh_grad hf₁ hf₃ hf₁₃
    (fun z u ↦ by rw [hp_const z u, hp_const z (S.ξ z), zero_mul]) x y

private theorem gradient_soliton_lambda_eq
    {S : TauCeti.Manifold.AlmostContactMetricStructure I M}
    {h : ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x}
    {f₁ f₂ f₃ f₄ f₅ f₆ : M → ℝ}
    (hgm : IsGeneralizedKappaMuSpaceForm S h f₁ f₂ f₃ f₄ f₅ f₆)
    {n : ℕ} (hdim : Module.finrank ℝ E = 2 * n + 1) (hn : 1 ≤ n)
    (hr : HasReebDerivativeFormula S h f₁ f₃ f₄ f₆)
    {f : M → ℝ} {lam : ℝ} {p : M → ℝ}
    (hsol : IsConformalGradientRicciSoliton I f lam p)
    (hh_grad : ∀ (x : M) (u : TangentSpace I x),
      inner ℝ (h x u) (TauCeti.Manifold.mgradient I f x) = 0)
    (hf₁ : ∀ x y : M, f₁ x = f₁ y)
    (hf₃ : ∀ x y : M, f₃ x = f₃ y)
    (hf₁₃ : ∀ x : M, f₁ x ≠ f₃ x)
    (hp_ξ : ∀ (x : M) (u : TangentSpace I x),
      mvfderiv I p x u = mvfderiv I p x (S.ξ x) * S.η x u)
    (x : M) :
    lam = 2 * (n : ℝ) * f₁ x + 3 * f₂ x - f₃ x + p x / 2 + 1 / (2 * (n : ℝ) + 1) := by
  have ha := hgm.isAdaptedPhiTensor
  have hgrad0 : TauCeti.Manifold.mgradient I f = 0 :=
    funext (mgradient_eq_zero_of_theorem_3_5 hgm hdim hn hr hsol hh_grad hf₁ hf₃ hf₁₃ hp_ξ)
  have hQ : ∀ u : TangentSpace I x,
      TauCeti.Manifold.ricciOperator I x u =
        (lam - (p x / 2 + 1 / (2 * (n : ℝ) + 1))) • u := by
    intro u
    have h1 := leviCivitaConnection_mgradient_eq_of_isConformalGradientRicciSoliton hsol x u
    simp only [hgrad0, (leviCivitaConnection I M).zero, Pi.zero_apply,
      zero_apply, hdim, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at h1
    exact (sub_eq_zero.mp h1.symm).symm
  have hhoriz : ∀ u : TangentSpace I x, S.η x u = 0 →
      (2 * (n : ℝ) * f₁ x + 3 * f₂ x - f₃ x) * inner ℝ u u +
        ((2 * (n : ℝ) - 1) * f₄ x - f₆ x) * inner ℝ (h x u) u =
      (lam - (p x / 2 + 1 / (2 * (n : ℝ) + 1))) * inner ℝ u u := by
    intro u huη
    have h1 := congrArg (fun w ↦ inner ℝ w u) (hQ u)
    rw [hgm.ricciOperator_eq hdim x u, huη] at h1
    simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real,
      mul_zero, zero_smul, sub_zero] at h1
    exact h1
  obtain ⟨u, huη, hunorm⟩ := exists_horiz_nonnull S hdim hn x
  have heq1 := hhoriz u huη
  have heq2 := hhoriz (S.φ x u) (S.η_φ x u)
  rw [S.inner_φ_φ', huη, mul_zero, sub_zero, ha.h_φ, inner_neg_left, S.inner_φ_φ',
    ha.η_apply, zero_mul, sub_zero] at heq2
  have hdiff : (2 * (n : ℝ) * f₁ x + 3 * f₂ x - f₃ x -
      (lam - (p x / 2 + 1 / (2 * (n : ℝ) + 1)))) * inner ℝ u u = 0 := by linarith
  rcases mul_eq_zero.mp hdiff with h1 | h2
  · linear_combination -h1
  · exact absurd h2 hunorm

private theorem theorem_3_6_lambda_half
    {S : TauCeti.Manifold.AlmostContactMetricStructure I M}
    {h : ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x}
    {f₁ f₂ f₃ f₄ f₅ f₆ : M → ℝ}
    (hgm : IsGeneralizedKappaMuSpaceForm S h f₁ f₂ f₃ f₄ f₅ f₆)
    {n : ℕ} (hdim : Module.finrank ℝ E = 2 * n + 1) (hn : 1 ≤ n)
    (hr : HasReebDerivativeFormula S h f₁ f₃ f₄ f₆)
    {f : M → ℝ} {lam : ℝ} {p : M → ℝ}
    (hsol : IsConformalGradientRicciSoliton I f lam p)
    (hh_grad : ∀ (x : M) (u : TangentSpace I x),
      inner ℝ (h x u) (TauCeti.Manifold.mgradient I f x) = 0)
    (hf₁ : ∀ x y : M, f₁ x = f₁ y)
    (hf₃ : ∀ x y : M, f₃ x = f₃ y)
    (hf₁₃ : ∀ x : M, f₁ x ≠ f₃ x)
    (hp_ξ : ∀ (x : M) (u : TangentSpace I x),
      mvfderiv I p x u = mvfderiv I p x (S.ξ x) * S.η x u)
    (x : M) :
    lam = (p x - (2 * f₃ x - 6 * f₂ x - 4 * (n : ℝ) * f₁ x - 2 / (2 * (n : ℝ) + 1))) / 2 := by
  have hlam :=
    gradient_soliton_lambda_eq hgm hdim hn hr hsol hh_grad hf₁ hf₃ hf₁₃ hp_ξ x
  rw [hlam]
  ring

/-- Repaired shrinking case of the conformal gradient Ricci soliton classification, with
threshold `2 f₃ - 6 f₂ - 4n f₁ - 2 / (2n + 1)` and inequality direction under `(1.1)`. -/
theorem theorem_3_6_shrinking
    {S : TauCeti.Manifold.AlmostContactMetricStructure I M}
    {h : ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x}
    {f₁ f₂ f₃ f₄ f₅ f₆ : M → ℝ}
    (hgm : IsGeneralizedKappaMuSpaceForm S h f₁ f₂ f₃ f₄ f₅ f₆)
    {n : ℕ} (hdim : Module.finrank ℝ E = 2 * n + 1) (hn : 1 ≤ n)
    (hr : HasReebDerivativeFormula S h f₁ f₃ f₄ f₆)
    {f : M → ℝ} {lam : ℝ} {p : M → ℝ}
    (hsol : IsConformalGradientRicciSoliton I f lam p)
    (hh_grad : ∀ (x : M) (u : TangentSpace I x),
      inner ℝ (h x u) (TauCeti.Manifold.mgradient I f x) = 0)
    (hf₁ : ∀ x y : M, f₁ x = f₁ y)
    (hf₃ : ∀ x y : M, f₃ x = f₃ y)
    (hf₁₃ : ∀ x : M, f₁ x ≠ f₃ x)
    (hp_ξ : ∀ (x : M) (u : TangentSpace I x),
      mvfderiv I p x u = mvfderiv I p x (S.ξ x) * S.η x u)
    (x : M) :
    IsShrinking lam ↔
      2 * f₃ x - 6 * f₂ x - 4 * (n : ℝ) * f₁ x - 2 / (2 * (n : ℝ) + 1) < p x := by
  rw [isShrinking_iff, theorem_3_6_lambda_half hgm hdim hn hr hsol hh_grad hf₁ hf₃ hf₁₃ hp_ξ x]
  constructor <;> intro h <;> linarith

/-- Repaired steady case of the conformal gradient Ricci soliton classification, with threshold
`2 f₃ - 6 f₂ - 4n f₁ - 2 / (2n + 1)`. -/
theorem theorem_3_6_steady
    {S : TauCeti.Manifold.AlmostContactMetricStructure I M}
    {h : ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x}
    {f₁ f₂ f₃ f₄ f₅ f₆ : M → ℝ}
    (hgm : IsGeneralizedKappaMuSpaceForm S h f₁ f₂ f₃ f₄ f₅ f₆)
    {n : ℕ} (hdim : Module.finrank ℝ E = 2 * n + 1) (hn : 1 ≤ n)
    (hr : HasReebDerivativeFormula S h f₁ f₃ f₄ f₆)
    {f : M → ℝ} {lam : ℝ} {p : M → ℝ}
    (hsol : IsConformalGradientRicciSoliton I f lam p)
    (hh_grad : ∀ (x : M) (u : TangentSpace I x),
      inner ℝ (h x u) (TauCeti.Manifold.mgradient I f x) = 0)
    (hf₁ : ∀ x y : M, f₁ x = f₁ y)
    (hf₃ : ∀ x y : M, f₃ x = f₃ y)
    (hf₁₃ : ∀ x : M, f₁ x ≠ f₃ x)
    (hp_ξ : ∀ (x : M) (u : TangentSpace I x),
      mvfderiv I p x u = mvfderiv I p x (S.ξ x) * S.η x u)
    (x : M) :
    IsSteady lam ↔
      p x = 2 * f₃ x - 6 * f₂ x - 4 * (n : ℝ) * f₁ x - 2 / (2 * (n : ℝ) + 1) := by
  rw [isSteady_iff, theorem_3_6_lambda_half hgm hdim hn hr hsol hh_grad hf₁ hf₃ hf₁₃ hp_ξ x]
  constructor <;> intro h <;> linarith

/-- Repaired expanding case of the conformal gradient Ricci soliton classification, with
threshold `2 f₃ - 6 f₂ - 4n f₁ - 2 / (2n + 1)` and inequality direction under `(1.1)`. -/
theorem theorem_3_6_expanding
    {S : TauCeti.Manifold.AlmostContactMetricStructure I M}
    {h : ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x}
    {f₁ f₂ f₃ f₄ f₅ f₆ : M → ℝ}
    (hgm : IsGeneralizedKappaMuSpaceForm S h f₁ f₂ f₃ f₄ f₅ f₆)
    {n : ℕ} (hdim : Module.finrank ℝ E = 2 * n + 1) (hn : 1 ≤ n)
    (hr : HasReebDerivativeFormula S h f₁ f₃ f₄ f₆)
    {f : M → ℝ} {lam : ℝ} {p : M → ℝ}
    (hsol : IsConformalGradientRicciSoliton I f lam p)
    (hh_grad : ∀ (x : M) (u : TangentSpace I x),
      inner ℝ (h x u) (TauCeti.Manifold.mgradient I f x) = 0)
    (hf₁ : ∀ x y : M, f₁ x = f₁ y)
    (hf₃ : ∀ x y : M, f₃ x = f₃ y)
    (hf₁₃ : ∀ x : M, f₁ x ≠ f₃ x)
    (hp_ξ : ∀ (x : M) (u : TangentSpace I x),
      mvfderiv I p x u = mvfderiv I p x (S.ξ x) * S.η x u)
    (x : M) :
    IsExpanding lam ↔
      p x < 2 * f₃ x - 6 * f₂ x - 4 * (n : ℝ) * f₁ x - 2 / (2 * (n : ℝ) + 1) := by
  rw [isExpanding_iff, theorem_3_6_lambda_half hgm hdim hn hr hsol hh_grad hf₁ hf₃ hf₁₃ hp_ξ x]
  constructor <;> intro h <;> linarith

/-- Repaired shrinking, steady, and expanding classification for conformal gradient Ricci solitons
on a `(2n + 1)`-dimensional generalized `(κ, μ)`-space form. -/
theorem theorem_3_6
    {S : TauCeti.Manifold.AlmostContactMetricStructure I M}
    {h : ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x}
    {f₁ f₂ f₃ f₄ f₅ f₆ : M → ℝ}
    (hgm : IsGeneralizedKappaMuSpaceForm S h f₁ f₂ f₃ f₄ f₅ f₆)
    {n : ℕ} (hdim : Module.finrank ℝ E = 2 * n + 1) (hn : 1 ≤ n)
    (hr : HasReebDerivativeFormula S h f₁ f₃ f₄ f₆)
    {f : M → ℝ} {lam : ℝ} {p : M → ℝ}
    (hsol : IsConformalGradientRicciSoliton I f lam p)
    (hh_grad : ∀ (x : M) (u : TangentSpace I x),
      inner ℝ (h x u) (TauCeti.Manifold.mgradient I f x) = 0)
    (hf₁ : ∀ x y : M, f₁ x = f₁ y)
    (hf₃ : ∀ x y : M, f₃ x = f₃ y)
    (hf₁₃ : ∀ x : M, f₁ x ≠ f₃ x)
    (hp_ξ : ∀ (x : M) (u : TangentSpace I x),
      mvfderiv I p x u = mvfderiv I p x (S.ξ x) * S.η x u)
    (x : M) :
    (IsShrinking lam ↔
        2 * f₃ x - 6 * f₂ x - 4 * (n : ℝ) * f₁ x - 2 / (2 * (n : ℝ) + 1) < p x) ∧
      (IsSteady lam ↔
        p x = 2 * f₃ x - 6 * f₂ x - 4 * (n : ℝ) * f₁ x - 2 / (2 * (n : ℝ) + 1)) ∧
      (IsExpanding lam ↔
        p x < 2 * f₃ x - 6 * f₂ x - 4 * (n : ℝ) * f₁ x - 2 / (2 * (n : ℝ) + 1)) :=
  ⟨theorem_3_6_shrinking hgm hdim hn hr hsol hh_grad hf₁ hf₃ hf₁₃ hp_ξ x,
    theorem_3_6_steady hgm hdim hn hr hsol hh_grad hf₁ hf₃ hf₁₃ hp_ξ x,
    theorem_3_6_expanding hgm hdim hn hr hsol hh_grad hf₁ hf₃ hf₁₃ hp_ξ x⟩

/-- Constant conformal pressure specialization (`dp = 0`) of `theorem_3_6`. -/
theorem theorem_3_6_of_const_pressure
    {S : TauCeti.Manifold.AlmostContactMetricStructure I M}
    {h : ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x}
    {f₁ f₂ f₃ f₄ f₅ f₆ : M → ℝ}
    (hgm : IsGeneralizedKappaMuSpaceForm S h f₁ f₂ f₃ f₄ f₅ f₆)
    {n : ℕ} (hdim : Module.finrank ℝ E = 2 * n + 1) (hn : 1 ≤ n)
    (hr : HasReebDerivativeFormula S h f₁ f₃ f₄ f₆)
    {f : M → ℝ} {lam : ℝ} {p : M → ℝ}
    (hsol : IsConformalGradientRicciSoliton I f lam p)
    (hh_grad : ∀ (x : M) (u : TangentSpace I x),
      inner ℝ (h x u) (TauCeti.Manifold.mgradient I f x) = 0)
    (hf₁ : ∀ x y : M, f₁ x = f₁ y)
    (hf₃ : ∀ x y : M, f₃ x = f₃ y)
    (hf₁₃ : ∀ x : M, f₁ x ≠ f₃ x)
    (hp_const : ∀ (x : M) (u : TangentSpace I x), mvfderiv I p x u = 0)
    (x : M) :
    (IsShrinking lam ↔
        2 * f₃ x - 6 * f₂ x - 4 * (n : ℝ) * f₁ x - 2 / (2 * (n : ℝ) + 1) < p x) ∧
      (IsSteady lam ↔
        p x = 2 * f₃ x - 6 * f₂ x - 4 * (n : ℝ) * f₁ x - 2 / (2 * (n : ℝ) + 1)) ∧
      (IsExpanding lam ↔
        p x < 2 * f₃ x - 6 * f₂ x - 4 * (n : ℝ) * f₁ x - 2 / (2 * (n : ℝ) + 1)) :=
  theorem_3_6 hgm hdim hn hr hsol hh_grad hf₁ hf₃ hf₁₃
    (fun z u ↦ by rw [hp_const z u, hp_const z (S.ξ z), zero_mul]) x

end GradientConformalSolitons

end Papers.arxiv_2303_10159

end
