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

public import Papers.arxiv_2301_02632.Defs
public import PaperLib.Geometry.PseudoRiemannian.ContractedBianchi

import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Endomorphism
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LocalFrame
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Preliminaries on Lorentzian Para-Kenmotsu Manifolds

Fundamental connection, curvature, Ricci-tensor, Ricci-operator, and scalar-curvature identities
for Lorentzian para-Kenmotsu ($LP$-Kenmotsu) manifolds.

## Main declarations

- `Papers.arxiv_2301_02632.finrank_eq_succ_of_isLorentzianMetric`: dimension `n = m + 1` of a
  Lorentzian manifold of signature `(m, 1)`.
- `LorentzianAlmostParacontactMetric.IsLPKenmotsu.leviCivitaConnection_zeta` (`(2.10)`),
  `mvfderiv_nu_sub_nu_covDeriv` (`(2.11)`), `apply_curvatureTensor_zeta` (`(2.12)`),
  `curvatureTensor_zeta_left` (`(2.13)`), `curvatureTensor_zeta_right` (`(2.14)`),
  `curvatureTensor_zeta_left_right` (`(2.15)`), `ricciTensor_zeta_right` (`(2.16)`),
  `ricciTensor_zeta_zeta` (`(2.16)`), `ricciOpCLM_zeta` (`(2.17)`), and
  `hom_ricciOpCLM_zeta` (`(2.21)`): unconditional connection and curvature identities on any
  $LP$-Kenmotsu manifold.
- `LorentzianAlmostParacontactMetric.IsLPKenmotsu.hom_ricciOpCLM_of_hasCanonicalRicciForm`,
  `mvfderiv_scalarCurvature_zeta` (`(2.20)`), `hom_ricciOpCLM_zeta_left` (`(2.22)`), and
  `scalarCurvature_eq_and_ricciTensor_eq_of_const` (Remark 2.5): scalar-curvature differential
  equation and Einstein specialization under the canonical $\nu$-Einstein Ricci form (`(2.19)`).

## Source correspondence

- `main.tex` (`arXiv:2301.02632v1`), Section 2:
  - `\label{2.10}`, `\label{2.11}`: `leviCivitaConnection_zeta`, `mvfderiv_nu_sub_nu_covDeriv`.
  - `\label{2.12}`--`\label{2.17}`: `apply_curvatureTensor_zeta`, `curvatureTensor_zeta_left`,
    `curvatureTensor_zeta_right`, `curvatureTensor_zeta_left_right`, `ricciTensor_zeta_right`,
    `ricciTensor_zeta_zeta`, `ricciOpCLM_zeta`.
  - Lemma 2.4 (`\label{2.20}`--`\label{2.23}`): `mvfderiv_scalarCurvature_zeta`,
    `hom_ricciOpCLM_zeta`, `hom_ricciOpCLM_zeta_left`.
  - Remark 2.5: `scalarCurvature_eq_and_ricciTensor_eq_of_const`.

## Formalization Notes

Lemma 2.4 (`(2.20)` and `(2.22)`) and Remark 2.5 rely on Remark 2.3 (`(2.19)`), which holds on
$LP$-Kenmotsu manifolds of canonical $\nu$-Einstein Ricci form (`HasCanonicalRicciForm`) rather
than arbitrary $LP$-Kenmotsu manifolds in dimension `≥ 4` (see `README.md#formalization-notes`).
Equation `(2.21)` (`hom_ricciOpCLM_zeta`) holds unconditionally on every $LP$-Kenmotsu manifold.
-/

public section

open Bundle CovariantDerivative FiberBundle Manifold TauCeti TauCeti.Manifold VectorField
open scoped ContDiff Manifold Topology

noncomputable section

namespace Papers.arxiv_2301_02632

section Dimension

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] in
/-- On a Lorentzian manifold of signature `(m, 1)` admitting a point `x : M`, the manifold
dimension `finrank ℝ E` equals `m + 1`. -/
theorem finrank_eq_succ_of_isLorentzianMetric {m : ℕ}
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    (hlor : IsLorentzianMetric m g) (x : M) :
    Module.finrank ℝ E = m + 1 := by
  have hsig := (isLorentzianMetric_iff m g).mp hlor x
  have hpos : sigPos (g x).toBilinForm.toQuadraticMap = m := by
    simpa [ContMDiffNondegenerateMetric.signature_fst] using congrArg Prod.fst hsig
  have hneg : sigNeg (g x).toBilinForm.toQuadraticMap = 1 := by
    simpa [ContMDiffNondegenerateMetric.signature_snd] using congrArg Prod.snd hsig
  have hnd : (g x).toBilinForm.toQuadraticMap.Nondegenerate := by
    apply QuadraticMap.nondegenerate_of_ker_polarBilin_eq_bot
    rw [Submodule.eq_bot_iff]
    intro v hv
    refine (g.nondegenerate x).1 v fun w ↦ ?_
    have hw := LinearMap.congr_fun (LinearMap.mem_ker.mp hv) w
    rw [LinearMap.BilinMap.polarBilin_toQuadraticMap] at hw
    have hsym : (g x).toBilinForm v w = (g x).toBilinForm w v := (g.symm x).eq v w
    change (g x).toBilinForm v w + (g x).toBilinForm w v = 0 at hw
    linarith
  have hsum := QuadraticForm.sigPos_add_sigNeg_of_nondegenerate
    (g x).toBilinForm.toQuadraticMap hnd
  change sigPos _ + sigNeg _ = Module.finrank ℝ E at hsum
  rw [hpos, hneg] at hsum
  exact hsum.symm

omit [FiniteDimensional ℝ E] in
/-- For spatial dimension `1 ≤ m` (total dimension `n = m + 1 ≥ 2`),
`(finrank ℝ E : ℝ) - 1 ≠ 0`. -/
theorem finrank_sub_one_ne_zero_of_isLorentzianMetric {m : ℕ} (hm : 1 ≤ m)
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    (hlor : IsLorentzianMetric m g) (x : M) :
    (Module.finrank ℝ E : ℝ) - 1 ≠ 0 := by
  have hdim := finrank_eq_succ_of_isLorentzianMetric hlor x
  have h2 : (2 : ℝ) ≤ (Module.finrank ℝ E : ℝ) := by
    exact_mod_cast (by omega : 2 ≤ Module.finrank ℝ E)
  linarith

end Dimension

namespace LorentzianAlmostParacontactMetric

section UnconditionalIdentities

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {m : ℕ} {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
  {hlor : IsLorentzianMetric m g}
  {S : LorentzianAlmostParacontactMetric g hlor}

private lemma phi_leviCivitaConnection_zeta (hS : S.IsLPKenmotsu)
    (x : M) (u : TangentSpace I x) :
    S.φ x (g.leviCivitaConnection S.ζ x u) = -S.φ x u := by
  have hφd : MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun z ↦ TangentSpace I z →L[ℝ] TangentSpace I z) y (S.φ y)) x :=
    (S.contMDiff_φ x).mdifferentiableAt (by simp)
  have hζd : MDiffAt (T% S.ζ) x := (S.contMDiff_ζ x).mdifferentiableAt (by simp)
  have hhom := g.leviCivitaConnection.hom_apply g.leviCivitaConnection hφd hζd u
  have hzero : (fun y ↦ S.φ y (S.ζ y)) = 0 := funext S.phi_apply_zeta
  rw [hS.hom_phi x u (S.ζ x), hzero, g.leviCivitaConnection.zero, Pi.zero_apply,
    S.g_phi_left, S.phi_apply_zeta, map_zero, S.nu_zeta] at hhom
  have h1 : S.φ x u = -S.φ x (g.leviCivitaConnection S.ζ x u) := by
    simpa [neg_smul, sub_eq_add_neg] using hhom
  exact neg_eq_iff_eq_neg.mp h1.symm

/-- **Equation `(2.10)`**: on an $LP$-Kenmotsu manifold, `∇_u ζ = -u - ν(u) • ζ`. -/
theorem IsLPKenmotsu.leviCivitaConnection_zeta (hS : S.IsLPKenmotsu)
    (x : M) (u : TangentSpace I x) :
    g.leviCivitaConnection S.ζ x u = -u - S.ν x u • S.ζ x := by
  have hζd : MDiffAt (T% S.ζ) x := (S.contMDiff_ζ x).mdifferentiableAt (by simp)
  have hortho : S.ν x (g.leviCivitaConnection S.ζ x u) = 0 := by
    rw [← S.g_apply_zeta_left]
    exact g.apply_leviCivitaConnection_self_eq_zero_of_const_norm hζd S.g_zeta_zeta u
  have hφ2 := congrArg (S.φ x) (phi_leviCivitaConnection_zeta hS x u)
  rw [S.phi_apply_phi, hortho, zero_smul, add_zero, map_neg, S.phi_apply_phi] at hφ2
  rw [hφ2]; abel

/-- **Equation `(2.11)`**: covariant derivative of `ν` along a differentiable vector field `V`,
`(∇_u ν)(V) = d(ν(V))_x(u) - ν_x(∇_u V) = -g_x(u, V_x) - ν_x(u) ν_x(V_x)`. -/
theorem IsLPKenmotsu.mvfderiv_nu_sub_nu_covDeriv (hS : S.IsLPKenmotsu)
    {V : Π y : M, TangentSpace I y} {x : M} (hV : MDiffAt (T% V) x)
    (u : TangentSpace I x) :
    mvfderiv I (fun y ↦ S.ν y (V y)) x u - S.ν x (g.leviCivitaConnection V x u) =
      -g x u (V x) - S.ν x u * S.ν x (V x) := by
  have hζd : MDiffAt (T% S.ζ) x := (S.contMDiff_ζ x).mdifferentiableAt (by simp)
  have hfun : (fun y ↦ S.ν y (V y)) = fun y ↦ g y (V y) (S.ζ y) :=
    funext fun y ↦ (S.g_apply_zeta_right y (V y)).symm
  have hm := g.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible.mvfderiv_eq hV hζd u
  rw [hfun, hm, S.g_apply_zeta_right, hS.leviCivitaConnection_zeta x u,
    map_sub, map_neg, map_smul, smul_eq_mul, g.apply_comm x (V x) u, S.g_apply_zeta_right]
  ring

section CurvatureAndRicci

variable [T2Space M]

/-- **Equation `(2.14)`**: on an $LP$-Kenmotsu manifold, `R(u, v) ζ = ν(v) • u - ν(u) • v`. -/
theorem IsLPKenmotsu.curvatureTensor_zeta_right (hS : S.IsLPKenmotsu)
    (x : M) (u v : TangentSpace I x) :
    g.leviCivitaConnection.curvatureTensor x u v (S.ζ x) =
      S.ν x v • u - S.ν x u • v := by
  let P : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y := fun y ↦
    -ContinuousLinearMap.id ℝ (TangentSpace I y) - (S.ν y).smulRight (S.ζ y)
  have hP_apply : ∀ (y : M) (w : TangentSpace I y), P y w = -w - S.ν y w • S.ζ y := by
    intro y w; simp [P, sub_eq_add_neg]
  have hPsmooth : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] E) y (P y)) := by
    refine (contMDiff_hom_iff P).2 fun σ hσ ↦ ?_
    have hpair : ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ S.ν y (σ y)) := fun y ↦
      (contMDiffAt_totalSpace_iff.mp ((S.contMDiff_ν y).clm_bundle_apply (hσ y))).2
    refine ((hσ.neg_section).sub_section (hpair.smul_section S.contMDiff_ζ)).congr fun y ↦ ?_
    dsimp only [Pi.sub_apply, Pi.neg_apply, Pi.smul_apply']
    exact congrArg (TotalSpace.mk' E y) (hP_apply y (σ y)).symm
  have hPd : MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun z ↦ TangentSpace I z →L[ℝ] TangentSpace I z) y (P y)) x :=
    (hPsmooth x).mdifferentiableAt (by simp)
  have hζP : ∀ (y : M) (w : TangentSpace I y), g.leviCivitaConnection S.ζ y w = P y w :=
    fun y w ↦ by rw [hS.leviCivitaConnection_zeta y w, hP_apply y w]
  obtain ⟨U, hU, rfl⟩ := exists_contMDiff_section_eq I E ∞ u
  obtain ⟨V, hV, rfl⟩ := exists_contMDiff_section_eq I E ∞ v
  rw [g.leviCivitaConnection.curvatureTensor_apply x hU hV S.contMDiff_ζ,
    g.curvatureOperator_of_leviCivitaConnection_eq hPsmooth hζP hU hV x]
  have hhom (a b : TangentSpace I x) :
      g.leviCivitaConnection.hom g.leviCivitaConnection P x a b =
        (g x a b + 2 * S.ν x a * S.ν x b) • S.ζ x + S.ν x b • a := by
    obtain ⟨B, hBsmooth, rfl⟩ := exists_contMDiff_section_eq I E ∞ b
    have hB : MDiffAt (T% B) x := (hBsmooth x).mdifferentiableAt (by simp)
    have hBneg : MDiffAt (T% (-B)) x := (hBsmooth.neg_section x).mdifferentiableAt (by simp)
    have hζd : MDiffAt (T% S.ζ) x := (S.contMDiff_ζ x).mdifferentiableAt (by simp)
    have hνBsmooth : ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ S.ν y (B y)) := fun y ↦
      (contMDiffAt_totalSpace_iff.mp ((S.contMDiff_ν y).clm_bundle_apply (hBsmooth y))).2
    have hνBd : MDiffAt (fun y ↦ S.ν y (B y)) x := (hνBsmooth x).mdifferentiableAt (by simp)
    have hPB : (fun y ↦ P y (B y)) = -B - (fun y ↦ S.ν y (B y)) • S.ζ :=
      funext fun y ↦ hP_apply y (B y)
    have hleib := g.leviCivitaConnection.isCovariantDerivativeOnUniv.leibniz hζd hνBd
    have hsub := g.leviCivitaConnection.isCovariantDerivativeOnUniv.sub hBneg
      (hνBd.smul_section hζd)
    rw [g.leviCivitaConnection.hom_apply g.leviCivitaConnection hPd hB a]
    change g.leviCivitaConnection (fun y ↦ P y (B y)) x a - P x (g.leviCivitaConnection B x a) = _
    rw [hPB, hsub, sub_apply, g.leviCivitaConnection.isCovariantDerivativeOnUniv.neg hB,
      neg_apply, hleib, add_apply,
      smul_apply, ContinuousLinearMap.smulRight_apply, hP_apply x (g.leviCivitaConnection B x a),
      hS.leviCivitaConnection_zeta x a]
    have h1 := hS.mvfderiv_nu_sub_nu_covDeriv hB a
    have h2 : mvfderiv I (fun y ↦ S.ν y (B y)) x a =
        S.ν x (g.leviCivitaConnection B x a) - g x a (B x) - S.ν x a * S.ν x (B x) := by
      linarith
    rw [h2]; module
  rw [hhom (U x) (V x), hhom (V x) (U x), g.apply_comm x (V x) (U x)]
  module

/-- **Equation `(2.12)`**: `g(R(u, v) w, ζ) = ν(R(u, v) w) = g(v, w) ν(u) - g(u, w) ν(v)`. -/
theorem IsLPKenmotsu.apply_curvatureTensor_zeta (hS : S.IsLPKenmotsu)
    (x : M) (u v w : TangentSpace I x) :
    g x (g.leviCivitaConnection.curvatureTensor x u v w) (S.ζ x) =
      g x v w * S.ν x u - g x u w * S.ν x v := by
  rw [g.isLeviCivitaConnection_leviCivitaConnection.apply_curvatureTensor_eq_neg x u v w (S.ζ x),
    hS.curvatureTensor_zeta_right x u v, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    g.apply_comm x w u, g.apply_comm x w v]
  ring

/-- **Equation `(2.13)`**: `R(ζ, u) v = g(u, v) • ζ - ν(v) • u`. -/
theorem IsLPKenmotsu.curvatureTensor_zeta_left (hS : S.IsLPKenmotsu)
    (x : M) (u v : TangentSpace I x) :
    g.leviCivitaConnection.curvatureTensor x (S.ζ x) u v =
      g x u v • S.ζ x - S.ν x v • u := by
  rw [← sub_eq_zero]; refine (g.nondegenerate x).1 _ fun w ↦ ?_
  change g x (g.leviCivitaConnection.curvatureTensor x (S.ζ x) u v -
    (g x u v • S.ζ x - S.ν x v • u)) w = 0
  rw [map_sub, map_sub, map_smul, map_smul, sub_apply, sub_apply, smul_apply, smul_apply,
    smul_eq_mul, smul_eq_mul,
    g.isLeviCivitaConnection_leviCivitaConnection.apply_curvatureTensor_swap_pairs x (S.ζ x) u v w,
    hS.curvatureTensor_zeta_right x v w, map_sub, map_smul, map_smul, sub_apply, smul_apply,
    smul_apply, smul_eq_mul, smul_eq_mul, S.g_apply_zeta_left, g.apply_comm x w u,
    g.apply_comm x v u]
  ring

/-- **Equation `(2.15)`**: `R(ζ, u) ζ = u + ν(u) • ζ`. -/
theorem IsLPKenmotsu.curvatureTensor_zeta_left_right (hS : S.IsLPKenmotsu)
    (x : M) (u : TangentSpace I x) :
    g.leviCivitaConnection.curvatureTensor x (S.ζ x) u (S.ζ x) =
      u + S.ν x u • S.ζ x := by
  rw [hS.curvatureTensor_zeta_left x u (S.ζ x), S.g_apply_zeta_right, S.nu_zeta]
  module

/-- **Equation `(2.16)` (first part)**: `Ric(u, ζ) = (n - 1) ν(u)` where `n = finrank ℝ E`. -/
theorem IsLPKenmotsu.ricciTensor_zeta_right (hS : S.IsLPKenmotsu)
    (x : M) (u : TangentSpace I x) :
    g.leviCivitaConnection.ricciTensor x u (S.ζ x) =
      ((Module.finrank ℝ E : ℝ) - 1) * S.ν x u := by
  rw [g.leviCivitaConnection.ricciTensor_apply]
  let L : TangentSpace I x →ₗ[ℝ] TangentSpace I x :=
    S.ν x u • LinearMap.id - (S.ν x).toLinearMap.smulRight u
  have hmap : ((g.leviCivitaConnection.curvatureTensor x).flip u).flip (S.ζ x) = L := by
    ext w
    change g.leviCivitaConnection.curvatureTensor x w u (S.ζ x) = L w
    rw [hS.curvatureTensor_zeta_right x w u]
    simp [L, sub_eq_add_neg]
  rw [hmap]
  simp only [L, map_sub, map_smul, LinearMap.trace_id, LinearMap.trace_smulRight,
    ContinuousLinearMap.coe_coe, smul_eq_mul]
  change S.ν x u * (Module.finrank ℝ E : ℝ) - S.ν x u = _
  ring

/-- **Equation `(2.16)` (second part)**: `Ric(ζ, ζ) = -(n - 1)` where `n = finrank ℝ E`. -/
theorem IsLPKenmotsu.ricciTensor_zeta_zeta (hS : S.IsLPKenmotsu) (x : M) :
    g.leviCivitaConnection.ricciTensor x (S.ζ x) (S.ζ x) =
      -((Module.finrank ℝ E : ℝ) - 1) := by
  rw [hS.ricciTensor_zeta_right x (S.ζ x), S.nu_zeta]; ring

/-- **Equation `(2.17)`**: `Q ζ = (n - 1) • ζ` where `n = finrank ℝ E`. -/
theorem IsLPKenmotsu.ricciOpCLM_zeta (hS : S.IsLPKenmotsu) (x : M) :
    g.ricciOpCLM x (S.ζ x) = ((Module.finrank ℝ E : ℝ) - 1) • S.ζ x := by
  refine ((g.eq_ricciOpCLM_iff x (S.ζ x) _).2 fun v ↦ ?_).symm
  rw [map_smul, smul_apply, smul_eq_mul, S.g_apply_zeta_left,
    g.isLeviCivitaConnection_leviCivitaConnection.ricciTensor_comm x (S.ζ x) v,
    hS.ricciTensor_zeta_right x v]

/-- **Equation `(2.21)`**: `(∇_u Q)(ζ) = Q u - (n - 1) • u` unconditionally on every
$LP$-Kenmotsu manifold. -/
theorem IsLPKenmotsu.hom_ricciOpCLM_zeta (hS : S.IsLPKenmotsu)
    (x : M) (u : TangentSpace I x) :
    g.leviCivitaConnection.hom g.leviCivitaConnection g.ricciOpCLM x u (S.ζ x) =
      g.ricciOpCLM x u - ((Module.finrank ℝ E : ℝ) - 1) • u := by
  have hQd : MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun z ↦ TangentSpace I z →L[ℝ] TangentSpace I z) y (g.ricciOpCLM y)) x :=
    (g.contMDiff_ricciOpCLM x).mdifferentiableAt (by simp)
  have hζd : MDiffAt (T% S.ζ) x := (S.contMDiff_ζ x).mdifferentiableAt (by simp)
  have hhom := g.leviCivitaConnection.hom_apply g.leviCivitaConnection hQd hζd u
  have hQζ : (fun y ↦ g.ricciOpCLM y (S.ζ y)) =
      (fun _ : M ↦ (Module.finrank ℝ E : ℝ) - 1) • S.ζ :=
    funext fun y ↦ hS.ricciOpCLM_zeta y
  have hleib := g.leviCivitaConnection.isCovariantDerivativeOnUniv.leibniz hζd
    (mdifferentiableAt_const (c := (Module.finrank ℝ E : ℝ) - 1))
  rw [hQζ, hleib, add_apply, smul_apply, mvfderiv_const, ContinuousLinearMap.smulRight_apply,
    zero_apply, zero_smul, add_zero, hS.leviCivitaConnection_zeta x u,
    map_sub, map_neg, map_smul, hS.ricciOpCLM_zeta x] at hhom
  rw [hhom]; module

end CurvatureAndRicci

end UnconditionalIdentities

section CanonicalRicciIdentities

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {m : ℕ} {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
  {hlor : IsLorentzianMetric m g}
  {S : LorentzianAlmostParacontactMetric g hlor}

/-- **Equation `(2.23)`**: under `HasCanonicalRicciForm`, the Ricci operator has the rank-1
plus scalar decomposition `Q u = (r / (n - 1) - 1) • u + ((r / (n - 1) - n) * ν(u)) • ζ`. -/
theorem HasCanonicalRicciForm.ricciOpCLM_eq (hRic : S.HasCanonicalRicciForm)
    (x : M) (u : TangentSpace I x) :
    let n : ℝ := (Module.finrank ℝ E : ℝ)
    let r : ℝ := g.scalarCurvature g.leviCivitaConnection x
    g.ricciOpCLM x u = (r / (n - 1) - 1) • u + ((r / (n - 1) - n) * S.ν x u) • S.ζ x := by
  dsimp only
  refine ((g.eq_ricciOpCLM_iff x u _).2 fun v ↦ ?_).symm
  rw [map_add, map_smul, map_smul, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    S.g_apply_zeta_left, hRic.ricciTensor_eq x u v]

/-- Smoothness of the scalar curvature `r` on a smooth pseudo-Riemannian manifold. -/
theorem contMDiff_scalarCurvature
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) :
    ContMDiff I 𝓘(ℝ) ∞ (g.scalarCurvature g.leviCivitaConnection) := by
  intro x
  let e := trivializationAt E (fun y : M ↦ TangentSpace I y) x
  let b := Module.finBasis ℝ E
  have hx : x ∈ e.baseSet := mem_baseSet_trivializationAt E _ x
  have hnear : g.scalarCurvature g.leviCivitaConnection =ᶠ[𝓝 x]
      fun y ↦ ∑ i, e.localFrameCoeff I b i y (g.ricciOpCLM y (e.localFrame b i y)) :=
    Filter.eventually_of_mem (e.open_baseSet.mem_nhds hx) fun y hy ↦ by
      rw [← g.trace_ricciOpCLM y]
      exact trace_eq_sum_localFrameCoeff I b hy (g.ricciOpCLM y)
  refine (ContMDiffAt.sum fun i _ ↦ ?_).congr_of_eventuallyEq hnear
  exact contMDiffAt_localFrameCoeff b hx
    ((g.contMDiff_ricciOpCLM x).clm_bundle_apply
      (contMDiffAt_localFrame_of_mem (n := ∞) e b i hx)) i

private lemma mvfderiv_div_sub_const
    (hr : ContMDiff I 𝓘(ℝ) ∞ (g.scalarCurvature g.leviCivitaConnection))
    (n c : ℝ) (x : M) (w : TangentSpace I x) :
    mvfderiv I (fun y ↦ g.scalarCurvature g.leviCivitaConnection y / (n - 1) - c) x w =
      mvfderiv I (g.scalarCurvature g.leviCivitaConnection) x w / (n - 1) := by
  have hd1 : MDiffAt (fun y ↦ g.scalarCurvature g.leviCivitaConnection y / (n - 1)) x :=
    ((hr.div_const (n - 1)) x).mdifferentiableAt (by simp)
  have hmul : (fun y ↦ g.scalarCurvature g.leviCivitaConnection y / (n - 1)) =
      fun y ↦ (n - 1)⁻¹ • g.scalarCurvature g.leviCivitaConnection y :=
    funext fun y ↦ by simp [div_eq_inv_mul]
  rw [mvfderiv_fun_sub hd1 (mdifferentiableAt_const (c := c)), hmul,
    mvfderiv_const_smul ((hr x).mdifferentiableAt (by simp)), mvfderiv_const]
  simp only [sub_zero, smul_apply, smul_eq_mul]; ring

/-- **Covariant derivative of `Q` (`(4.6)`)** on an $LP$-Kenmotsu manifold with canonical
$\nu$-Einstein Ricci form:
`(∇_w Q)(u) = (dr(w)/(n-1)) • (u + ν(u) • ζ) -`
`(r/(n-1) - n) • (g(u, w) • ζ + 2 ν(u)ν(w) • ζ + ν(u) • w)`. -/
theorem IsLPKenmotsu.hom_ricciOpCLM_of_hasCanonicalRicciForm (hS : S.IsLPKenmotsu)
    (hRic : S.HasCanonicalRicciForm) (x : M) (w u : TangentSpace I x) :
    let n : ℝ := (Module.finrank ℝ E : ℝ)
    let r : ℝ := g.scalarCurvature g.leviCivitaConnection x
    g.leviCivitaConnection.hom g.leviCivitaConnection g.ricciOpCLM x w u =
      (mvfderiv I (g.scalarCurvature g.leviCivitaConnection) x w / (n - 1)) •
        (u + S.ν x u • S.ζ x) -
        (r / (n - 1) - n) •
          (g x u w • S.ζ x + (2 * S.ν x u * S.ν x w) • S.ζ x + S.ν x u • w) := by
  dsimp only
  let n : ℝ := (Module.finrank ℝ E : ℝ)
  let α₁ : M → ℝ := fun y ↦ g.scalarCurvature g.leviCivitaConnection y / (n - 1) - n
  let α₂ : M → ℝ := fun y ↦ g.scalarCurvature g.leviCivitaConnection y / (n - 1) - 1
  have hr : ContMDiff I 𝓘(ℝ) ∞ (g.scalarCurvature g.leviCivitaConnection) :=
    contMDiff_scalarCurvature g
  have hα₁ : ContMDiff I 𝓘(ℝ) ∞ α₁ := (hr.div_const (n - 1)).sub contMDiff_const
  have hα₂ : ContMDiff I 𝓘(ℝ) ∞ α₂ := (hr.div_const (n - 1)).sub contMDiff_const
  have hQ : ∀ (y : M) (v : TangentSpace I y),
      g.ricciOpCLM y v = (α₁ y * g y v (S.ζ y)) • S.ζ y + α₂ y • v := by
    intro y v
    rw [hRic.ricciOpCLM_eq y v, S.g_apply_zeta_right]; dsimp only [α₁, α₂]; abel
  rw [g.hom_eq_of_rankOne_add_smul hα₁ hα₂ S.contMDiff_ζ hQ x w u,
    mvfderiv_div_sub_const hr n n x w, mvfderiv_div_sub_const hr n 1 x w,
    hS.leviCivitaConnection_zeta x w, S.g_apply_zeta_right, map_sub, map_neg, map_smul,
    g.apply_comm x u w, S.g_apply_zeta_right]
  dsimp only [α₁]
  module

/-- **Equation `(2.24)`**: contracted Bianchi identity specialized to `(2.19)` on an
$LP$-Kenmotsu manifold of spatial dimension `1 ≤ m` (`n = m + 1 ≥ 2`). -/
theorem IsLPKenmotsu.scalarCurvature_grad_relation (hS : S.IsLPKenmotsu)
    (hRic : S.HasCanonicalRicciForm) (hm : 1 ≤ m) (x : M) (u : TangentSpace I x) :
    let n : ℝ := (Module.finrank ℝ E : ℝ)
    let r : ℝ := g.scalarCurvature g.leviCivitaConnection x
    ((n - 3) / (2 * (n - 1))) * mvfderiv I (g.scalarCurvature g.leviCivitaConnection) x u =
      (mvfderiv I (g.scalarCurvature g.leviCivitaConnection) x (S.ζ x) / (n - 1) -
        (r - n * (n - 1))) * S.ν x u := by
  dsimp only
  let n : ℝ := (Module.finrank ℝ E : ℝ)
  let r : ℝ := g.scalarCurvature g.leviCivitaConnection x
  have hn1 : n - 1 ≠ 0 := finrank_sub_one_ne_zero_of_isLorentzianMetric hm hlor x
  let α₁ : M → ℝ := fun y ↦ g.scalarCurvature g.leviCivitaConnection y / (n - 1) - n
  let α₂ : M → ℝ := fun y ↦ g.scalarCurvature g.leviCivitaConnection y / (n - 1) - 1
  have hr : ContMDiff I 𝓘(ℝ) ∞ (g.scalarCurvature g.leviCivitaConnection) :=
    contMDiff_scalarCurvature g
  have hα₁ : ContMDiff I 𝓘(ℝ) ∞ α₁ := (hr.div_const (n - 1)).sub contMDiff_const
  have hα₂ : ContMDiff I 𝓘(ℝ) ∞ α₂ := (hr.div_const (n - 1)).sub contMDiff_const
  have hQ : ∀ (y : M) (v : TangentSpace I y),
      g.ricciOpCLM y v = (α₁ y * g y v (S.ζ y)) • S.ζ y + α₂ y • v := by
    intro y v
    rw [hRic.ricciOpCLM_eq y v, S.g_apply_zeta_right]; dsimp only [α₁, α₂]; abel
  have htr1 := g.trace_hom_sub_swap_ricciOpCLM x u
  have htr2 := g.trace_hom_sub_swap_of_rankOne_add_smul hα₁ hα₂ S.contMDiff_ζ hQ x u
  have hdivζ : divVec g.leviCivitaConnection S.ζ x = -(n - 1) := by
    rw [divVec_def]
    let L : TangentSpace I x →ₗ[ℝ] TangentSpace I x :=
      -LinearMap.id - (S.ν x).toLinearMap.smulRight (S.ζ x)
    have hmap : (g.leviCivitaConnection S.ζ x).toLinearMap = L := by
      ext w; change g.leviCivitaConnection S.ζ x w = L w
      rw [hS.leviCivitaConnection_zeta x w]; simp [L, sub_eq_add_neg]
    rw [hmap]
    simp only [L, map_sub, map_neg, LinearMap.trace_id, LinearMap.trace_smulRight,
      ContinuousLinearMap.coe_coe, S.nu_zeta]
    change -(Module.finrank ℝ E : ℝ) - (-1) = -(n - 1)
    dsimp only [n]; ring
  have hζζ : g.leviCivitaConnection S.ζ x (S.ζ x) = 0 := by
    rw [hS.leviCivitaConnection_zeta x (S.ζ x), S.nu_zeta]; module
  have hortho : g x (S.ζ x) (g.leviCivitaConnection S.ζ x u) = 0 := by
    rw [hS.leviCivitaConnection_zeta x u, map_sub, map_neg, map_smul]
    simp only [smul_eq_mul, S.g_apply_zeta_left, S.nu_zeta]
    ring
  rw [htr1, mvfderiv_div_sub_const hr n n x (S.ζ x), mvfderiv_div_sub_const hr n n x u,
    mvfderiv_div_sub_const hr n 1 x u, S.g_apply_zeta_right, S.g_zeta_zeta,
    hζζ, map_zero, hdivζ, hortho] at htr2
  dsimp only [α₁, n, r] at htr2 ⊢
  have hc : (Module.finrank ℝ E : ℝ) - 1 ≠ 0 := hn1
  field_simp [hc] at htr2 ⊢
  linarith

/-- **Lemma 2.4 (`(2.20)`)**: `ζ(r) = 2 (r - n (n - 1))` on an $LP$-Kenmotsu manifold of
spatial dimension `1 ≤ m` with canonical $\nu$-Einstein Ricci form. -/
theorem IsLPKenmotsu.mvfderiv_scalarCurvature_zeta (hS : S.IsLPKenmotsu)
    (hRic : S.HasCanonicalRicciForm) (hm : 1 ≤ m) (x : M) :
    let n : ℝ := (Module.finrank ℝ E : ℝ)
    let r : ℝ := g.scalarCurvature g.leviCivitaConnection x
    mvfderiv I (g.scalarCurvature g.leviCivitaConnection) x (S.ζ x) =
      2 * (r - n * (n - 1)) := by
  dsimp only
  have hn1 : (Module.finrank ℝ E : ℝ) - 1 ≠ 0 :=
    finrank_sub_one_ne_zero_of_isLorentzianMetric hm hlor x
  have h := hS.scalarCurvature_grad_relation hRic hm x (S.ζ x)
  rw [S.nu_zeta] at h
  dsimp only at h
  field_simp [hn1] at h
  have hmul : ((Module.finrank ℝ E : ℝ) - 1) *
      mvfderiv I (g.scalarCurvature g.leviCivitaConnection) x (S.ζ x) =
      ((Module.finrank ℝ E : ℝ) - 1) *
        (2 * (g.scalarCurvature g.leviCivitaConnection x -
          (Module.finrank ℝ E : ℝ) * ((Module.finrank ℝ E : ℝ) - 1))) := by
    linear_combination h
  exact mul_left_cancel₀ hn1 hmul

/-- **Lemma 2.4 (`(2.22)`)**: `(∇_ζ Q)(u) = 2 • Q u - (2 * (n - 1)) • u` on an $LP$-Kenmotsu
manifold of spatial dimension `1 ≤ m` with canonical $\nu$-Einstein Ricci form. -/
theorem IsLPKenmotsu.hom_ricciOpCLM_zeta_left (hS : S.IsLPKenmotsu)
    (hRic : S.HasCanonicalRicciForm) (hm : 1 ≤ m) (x : M) (u : TangentSpace I x) :
    g.leviCivitaConnection.hom g.leviCivitaConnection g.ricciOpCLM x (S.ζ x) u =
      (2 : ℝ) • g.ricciOpCLM x u - (2 * ((Module.finrank ℝ E : ℝ) - 1)) • u := by
  have hn1 : (Module.finrank ℝ E : ℝ) - 1 ≠ 0 :=
    finrank_sub_one_ne_zero_of_isLorentzianMetric hm hlor x
  have h1 := hS.hom_ricciOpCLM_of_hasCanonicalRicciForm hRic x (S.ζ x) u
  have h2 := hS.mvfderiv_scalarCurvature_zeta hRic hm x
  have hQ := hRic.ricciOpCLM_eq x u
  rw [h2, S.g_apply_zeta_right, S.nu_zeta] at h1
  dsimp only at h1 hQ
  rw [h1, hQ]
  have hc : (2 * (g.scalarCurvature g.leviCivitaConnection x -
      (Module.finrank ℝ E : ℝ) * ((Module.finrank ℝ E : ℝ) - 1))) /
      ((Module.finrank ℝ E : ℝ) - 1) =
      2 * (g.scalarCurvature g.leviCivitaConnection x / ((Module.finrank ℝ E : ℝ) - 1) -
        (Module.finrank ℝ E : ℝ)) := by
    field_simp [hn1]
  rw [hc]; module

/-- **Remark 2.5**: an $LP$-Kenmotsu manifold of spatial dimension `1 ≤ m` with canonical
$\nu$-Einstein Ricci form and constant scalar curvature `r₀` has `r₀ = n (n - 1)` and is
Einstein with `Ric(u, v) = (n - 1) g(u, v)`. -/
theorem IsLPKenmotsu.scalarCurvature_eq_and_ricciTensor_eq_of_const (hS : S.IsLPKenmotsu)
    (hRic : S.HasCanonicalRicciForm) (hm : 1 ≤ m) {r₀ : ℝ}
    (hR : ∀ y : M, g.scalarCurvature g.leviCivitaConnection y = r₀) (x : M) :
    let n : ℝ := (Module.finrank ℝ E : ℝ)
    r₀ = n * (n - 1) ∧
      ∀ u v : TangentSpace I x, g.leviCivitaConnection.ricciTensor x u v = (n - 1) * g x u v := by
  dsimp only
  let n : ℝ := (Module.finrank ℝ E : ℝ)
  have hn1 : n - 1 ≠ 0 := finrank_sub_one_ne_zero_of_isLorentzianMetric hm hlor x
  have hζr := hS.mvfderiv_scalarCurvature_zeta hRic hm x
  have hconst : g.scalarCurvature g.leviCivitaConnection = fun _ : M ↦ r₀ := funext hR
  rw [hconst, mvfderiv_const, zero_apply] at hζr
  have hr₀ : r₀ = n * (n - 1) := by dsimp only [n] at hζr ⊢; linarith
  refine ⟨hr₀, fun u v ↦ ?_⟩
  have hric := hRic.ricciTensor_eq x u v
  rw [hR x, hr₀] at hric
  have hc1 : n * (n - 1) / (n - 1) - 1 = n - 1 := by field_simp [hn1]
  have hc2 : n * (n - 1) / (n - 1) - n = 0 := by field_simp [hn1]; ring
  rw [hric, hc1, hc2]; ring

end CanonicalRicciIdentities

end LorentzianAlmostParacontactMetric

end Papers.arxiv_2301_02632
