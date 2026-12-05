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
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-!
# Ricci-Yamabe Solitons on Lorentzian Para-Kenmotsu Manifolds

Formalization of Section 3 of Ahmad--Gazala--Bilal (`arXiv:2301.02632v1`), establishing the
soliton constant formula for general Ricci-Yamabe solitons `(g, K, Λ, σ, ρ)` on $LP$-Kenmotsu
manifolds of constant scalar curvature (Theorem 3.1), its specializations to Ricci, Yamabe, and
Einstein solitons (Corollaries 3.2--3.4), and the $\nu$-Einstein and regime characterization when
the soliton vector field is the characteristic Reeb field `K = ζ` (Theorem 3.5).

## Main declarations

- `Papers.arxiv_2301_02632.ricciYamabeSoliton_lambda_eq_of_const_scalarCurvature` (Theorem 3.1):
  `Λ = ρ n (n - 1) / 2 - σ (n - 1)` on an $LP$-Kenmotsu manifold with constant scalar curvature
  and canonical $\nu$-Einstein Ricci form.
- `Papers.arxiv_2301_02632.ricciSoliton_isShrinkingSoliton` (Corollary 3.2),
  `yamabeSoliton_isExpandingSoliton` (Corollary 3.3, repaired), and
  `einsteinSoliton_isShrinkingSoliton` (Corollary 3.4).
- `Papers.arxiv_2301_02632.ricciYamabeSoliton_zeta_ricci_and_lambda` and
  `ricciYamabeSoliton_zeta_regime` (Theorem 3.5).

## Source correspondence

- `main.tex` (`arXiv:2301.02632v1`), Section 3:
  - Equations `\label{3.1}`--`\label{3.15}` and Theorem 3.1:
    `ricciYamabeSoliton_lambda_eq_of_const_scalarCurvature`.
  - Corollaries 3.2, 3.3, 3.4: `ricciSoliton_isShrinkingSoliton`,
    `yamabeSoliton_isExpandingSoliton`, `einsteinSoliton_isShrinkingSoliton`.
  - Equations `\label{3.13}`--`\label{3.14}` (second numbering) and Theorem 3.5:
    `ricciYamabeSoliton_zeta_ricci_and_lambda`, `ricciYamabeSoliton_zeta_regime`.

## Formalization Notes

- **Corollary 3.3 (`main.tex:300--303`)**: for `σ = 0, ρ = 1` (Yamabe soliton), the paper computes
  `Λ = n(n - 1)/2` from `(3.15)` yet concludes that the soliton is shrinking (`Λ < 0`). The
  repaired statement `yamabeSoliton_isExpandingSoliton` proves `IsExpandingSoliton Λ` (`n ≥ 2`).
  See `README.md#formalization-notes`.
-/

public section

open Bundle CovariantDerivative FiberBundle Manifold TauCeti TauCeti.Manifold VectorField
open scoped ContDiff Manifold Topology

noncomputable section

namespace Papers.arxiv_2301_02632

section HomotheticCurvatureInvariance

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

omit [T2Space M] in
private lemma mlieBracket_add_right_of_torsion_free
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    (ht : cov.torsion = 0) {K A B : Π x : M, TangentSpace I x} {x : M}
    (hK : MDiffAt (T% K) x) (hA : ContMDiffAt I I.tangent ∞ (T% A) x)
    (hB : ContMDiffAt I I.tangent ∞ (T% B) x) :
    mlieBracket I K (A + B) x = mlieBracket I K A x + mlieBracket I K B x := by
  have htf {X Y : Π y : M, TangentSpace I y} (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x) :
      cov Y x (X x) - cov X x (Y x) = mlieBracket I X Y x :=
    (torsion_eq_zero_iff cov).1 ht hX hY
  have hAd := hA.mdifferentiableAt (by simp)
  have hBd := hB.mdifferentiableAt (by simp)
  have hABd := (hA.add_section hB).mdifferentiableAt (by simp)
  rw [← htf hK hABd, ← htf hK hAd, ← htf hK hBd,
    cov.isCovariantDerivativeOnUniv.add hAd hBd, add_apply, Pi.add_apply, map_add]
  abel

omit [T2Space M] in
private lemma mlieBracket_smul_right_of_torsion_free
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    (ht : cov.torsion = 0) {K V : Π x : M, TangentSpace I x} {f : M → ℝ} {x : M}
    (hK : MDiffAt (T% K) x) (hV : MDiffAt (T% V) x) (hf : MDiffAt f x) :
    mlieBracket I K (f • V) x = f x • mlieBracket I K V x + mvfderiv I f x (K x) • V x := by
  have htf {X Y : Π y : M, TangentSpace I y} (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x) :
      cov Y x (X x) - cov X x (Y x) = mlieBracket I X Y x :=
    (torsion_eq_zero_iff cov).1 ht hX hY
  rw [← htf hK (hf.smul_section hV), ← htf hK hV,
    cov.isCovariantDerivativeOnUniv.leibniz hV hf]
  change f x • (cov V x (K x)) + mvfderiv I f x (K x) • V x - cov K x (f x • V x) =
    f x • (cov V x (K x) - cov K x (V x)) + mvfderiv I f x (K x) • V x
  rw [map_smul]
  module

omit [T2Space M] in
private lemma contMDiff_leviCivita_apply
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {X Y : Π x : M, TangentSpace I x} (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) :
    CMDiff ∞ (T% fun y ↦ g.leviCivitaConnection Y y (X y)) := by
  have hcov := g.isLeviCivitaConnection_leviCivitaConnection.contMDiffCovariantDerivative le_rfl
  intro y
  exact ((hcov.contMDiff.contMDiff hY.contMDiffOn).contMDiffAt Filter.univ_mem).clm_bundle_apply
    (hX y)

private lemma mlieBracket_leviCivitaConnection_of_homothetic
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {K : Π x : M, TangentSpace I x} (hK : CMDiff ∞ (T% K)) {c₀ : ℝ}
    (hhom : ∀ (y : M) (u v : TangentSpace I y),
      g.lieDerivMetric g.leviCivitaConnection K y u v = c₀ * g y u v)
    {U V : Π x : M, TangentSpace I x} (hU : CMDiff ∞ (T% U)) (hV : CMDiff ∞ (T% V)) (x : M) :
    mlieBracket I K (fun y ↦ g.leviCivitaConnection V y (U y)) x =
      g.leviCivitaConnection (mlieBracket I K V) x (U x) +
        g.leviCivitaConnection V x (mlieBracket I K U x) := by
  let _ : IsManifold I (minSmoothness ℝ 2) M :=
    IsManifold.of_le (m := minSmoothness ℝ 2) (n := ∞) (by simp)
  let _ : IsManifold I (minSmoothness ℝ 3) M :=
    IsManifold.of_le (m := minSmoothness ℝ 3) (n := ∞) (by simp)
  have hlc := g.isLeviCivitaConnection_leviCivitaConnection
  have hmc := hlc.isMetricCompatible
  have ht {X Y : Π y : M, TangentSpace I y} (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x) :
      g.leviCivitaConnection Y x (X x) - g.leviCivitaConnection X x (Y x) =
        mlieBracket I X Y x :=
    (torsion_eq_zero_iff g.leviCivitaConnection).1 hlc.torsion hX hY
  have hKd : MDiffAt (T% K) x := (hK x).mdifferentiableAt (by simp)
  have hUd : MDiffAt (T% U) x := (hU x).mdifferentiableAt (by simp)
  have hVd : MDiffAt (T% V) x := (hV x).mdifferentiableAt (by simp)
  have hKU : CMDiff ∞ (T% (mlieBracket I K U)) := VectorField.contMDiff_mlieBracket hK hU
  have hKV : CMDiff ∞ (T% (mlieBracket I K V)) := VectorField.contMDiff_mlieBracket hK hV
  have hKUd : MDiffAt (T% (mlieBracket I K U)) x := (hKU x).mdifferentiableAt (by simp)
  have hKVd : MDiffAt (T% (mlieBracket I K V)) x := (hKV x).mdifferentiableAt (by simp)
  have hUV : CMDiff ∞ (T% (fun y ↦ g.leviCivitaConnection V y (U y))) :=
    contMDiff_leviCivita_apply g hU hV
  have hUVd : MDiffAt (T% (fun y ↦ g.leviCivitaConnection V y (U y))) x :=
    (hUV x).mdifferentiableAt (by simp)
  rw [← sub_eq_zero]; refine (g.nondegenerate x).1 _ fun w ↦ ?_
  obtain ⟨W, hW, rfl⟩ := exists_contMDiff_section_eq I E ∞ w
  have hWd : MDiffAt (T% W) x := (hW x).mdifferentiableAt (by simp)
  have hKW : CMDiff ∞ (T% (mlieBracket I K W)) := VectorField.contMDiff_mlieBracket hK hW
  have hKWd : MDiffAt (T% (mlieBracket I K W)) x := (hKW x).mdifferentiableAt (by simp)
  have hlie (A B : Π y : M, TangentSpace I y) (hA : MDiffAt (T% A) x) (hB : MDiffAt (T% B) x) :
      mvfderiv I (fun y ↦ g y (A y) (B y)) x (K x) =
        c₀ * g x (A x) (B x) + g x (mlieBracket I K A x) (B x) +
          g x (A x) (mlieBracket I K B x) := by
    have h1 := hlc.lieDerivMetric_eq_mvfderiv hKd hA hB
    rw [hhom x (A x) (B x)] at h1; linarith
  have hkosz1 : (fun y ↦ 2 * g y (g.leviCivitaConnection V y (U y)) (W y)) =
      g.koszul U V W :=
    funext fun y ↦ hlc.two_apply_eq_koszul
      ((hU y).mdifferentiableAt (by simp)) ((hV y).mdifferentiableAt (by simp))
      ((hW y).mdifferentiableAt (by simp))
  have hkosz2 := hlc.two_apply_eq_koszul hKUd hVd hWd
  have hkosz3 := hlc.two_apply_eq_koszul hUd hKVd hWd
  have hkosz4 := hlc.two_apply_eq_koszul hUd hVd hKWd
  have hd_kosz := congrArg (fun f ↦ mvfderiv I f x (K x)) hkosz1
  have hsmul_d : mvfderiv I (fun y ↦ 2 * g y (g.leviCivitaConnection V y (U y)) (W y)) x (K x) =
      2 * mvfderiv I (fun y ↦ g y (g.leviCivitaConnection V y (U y)) (W y)) x (K x) := by
    have hp := g.mdifferentiableAt_apply hUVd hWd
    have hmul : (fun y ↦ 2 * g y (g.leviCivitaConnection V y (U y)) (W y)) =
        fun y ↦ (2 : ℝ) • g y (g.leviCivitaConnection V y (U y)) (W y) :=
      funext fun y ↦ by simp
    rw [hmul, mvfderiv_const_smul hp, smul_apply, smul_eq_mul]
  have hbr_comm (A B : Π y : M, TangentSpace I y) (hA : CMDiff ∞ (T% A)) (hB : CMDiff ∞ (T% B)) :
      mlieBracket I K (mlieBracket I A B) x =
        mlieBracket I (mlieBracket I K A) B x + mlieBracket I A (mlieBracket I K B) x := by
    have hj := VectorField.jacobi_identity_mlieBracket_apply
      ((hK x).of_le (by simp)) ((hA x).of_le (by simp)) ((hB x).of_le (by simp))
    have hs1 : mlieBracket I A (mlieBracket I B K) x =
        -mlieBracket I A (mlieBracket I K B) x := by
      rw [mlieBracket_swap (V := B) (W := K), VectorField.mlieBracket_neg_right]
    have hs2 : mlieBracket I B (mlieBracket I K A) x =
        -mlieBracket I (mlieBracket I K A) B x := by
      rw [mlieBracket_swap_apply (V := B)]
    rw [hs1, hs2] at hj
    have hgoal : mlieBracket I K (mlieBracket I A B) x -
        mlieBracket I A (mlieBracket I K B) x -
        mlieBracket I (mlieBracket I K A) B x = 0 := by
      simpa [sub_eq_add_neg] using hj
    abel_nf at hgoal
    simp only [neg_smul, one_smul] at hgoal
    exact eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using hgoal)
  have hcomm_deriv (A B C : Π y : M, TangentSpace I y)
      (hA : CMDiff ∞ (T% A)) (hB : CMDiff ∞ (T% B)) (hC : CMDiff ∞ (T% C)) :
      mvfderiv I (fun y ↦ mvfderiv I (fun z ↦ g z (B z) (C z)) y (A y)) x (K x) =
        mvfderiv I (fun y ↦ g y (B y) (C y)) x (mlieBracket I K A x) +
          c₀ * mvfderiv I (fun y ↦ g y (B y) (C y)) x (A x) +
          mvfderiv I (fun y ↦ g y (mlieBracket I K B y) (C y)) x (A x) +
          mvfderiv I (fun y ↦ g y (B y) (mlieBracket I K C y)) x (A x) := by
    have hAd := (hA x).mdifferentiableAt (by simp)
    have hBd := (hB x).mdifferentiableAt (by simp)
    have hCd := (hC x).mdifferentiableAt (by simp)
    have hKBd := ((VectorField.contMDiff_mlieBracket hK hB) x).mdifferentiableAt (by simp)
    have hKCd := ((VectorField.contMDiff_mlieBracket hK hC) x).mdifferentiableAt (by simp)
    have hgBC : ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ g y (B y) (C y)) := fun y ↦
      (contMDiffAt_totalSpace_iff.mp ((g.contMDiff y).clm_bundle_apply₂ (hB y) (hC y))).2
    have hbr := mvfderiv_mlieBracket (hgBC x) (by simp) hKd hAd
    have hfun : (fun y ↦ mvfderiv I (fun z ↦ g z (B z) (C z)) y (K y)) =
        fun y ↦ c₀ • g y (B y) (C y) +
          (g y (mlieBracket I K B y) (C y) + g y (B y) (mlieBracket I K C y)) := by
      ext y
      have hBy := (hB y).mdifferentiableAt (by simp)
      have hCy := (hC y).mdifferentiableAt (by simp)
      have hKy := (hK y).mdifferentiableAt (by simp)
      have hly := hlc.lieDerivMetric_eq_mvfderiv hKy hBy hCy
      rw [hhom y (B y) (C y)] at hly
      simp only [smul_eq_mul]; linarith
    have hp1 : MDiffAt (fun y ↦ c₀ • g y (B y) (C y)) x :=
      (hgBC x).mdifferentiableAt (by simp) |>.const_smul c₀
    have hp2 : MDiffAt (fun y ↦ g y (mlieBracket I K B y) (C y)) x :=
      g.mdifferentiableAt_apply hKBd hCd
    have hp3 : MDiffAt (fun y ↦ g y (B y) (mlieBracket I K C y)) x :=
      g.mdifferentiableAt_apply hBd hKCd
    have hp23 : MDiffAt (fun y ↦ g y (mlieBracket I K B y) (C y) +
        g y (B y) (mlieBracket I K C y)) x := hp2.add hp3
    rw [hfun, mvfderiv_fun_add hp1 hp23, mvfderiv_fun_add hp2 hp3,
      mvfderiv_const_smul ((hgBC x).mdifferentiableAt (by simp))] at hbr
    simp only [add_apply, smul_apply, smul_eq_mul] at hbr
    linarith
  have hd_rhs : mvfderiv I (fun y ↦ g.koszul U V W y) x (K x) =
      c₀ * g.koszul U V W x +
        g.koszul (mlieBracket I K U) V W x +
        g.koszul U (mlieBracket I K V) W x +
        g.koszul U V (mlieBracket I K W) x := by
    have hkfun : g.koszul U V W =
        (((((fun y ↦ mvfderiv I (fun z ↦ g z (V z) (W z)) y (U y)) +
          fun y ↦ mvfderiv I (fun z ↦ g z (W z) (U z)) y (V y)) -
          fun y ↦ mvfderiv I (fun z ↦ g z (U z) (V z)) y (W y)) +
          fun y ↦ g y (mlieBracket I U V y) (W y)) -
          fun y ↦ g y (mlieBracket I U W y) (V y)) -
          fun y ↦ g y (mlieBracket I V W y) (U y) :=
      funext fun y ↦ by simp only [Pi.add_apply, Pi.sub_apply, g.koszul_apply]
    have hUVb := VectorField.contMDiff_mlieBracket hU hV
    have hUWb := VectorField.contMDiff_mlieBracket hU hW
    have hVWb := VectorField.contMDiff_mlieBracket hV hW
    have hd1 : MDiffAt (fun y ↦ mvfderiv I (fun z ↦ g z (V z) (W z)) y (U y)) x := by
      have hg : ContMDiff I 𝓘(ℝ) ∞ (fun z ↦ g z (V z) (W z)) := fun z ↦
        (contMDiffAt_totalSpace_iff.mp ((g.contMDiff z).clm_bundle_apply₂ (hV z) (hW z))).2
      exact TauCeti.mdifferentiableAt_mvfderiv_apply (hg x) (by simp)
        ((hU x).mdifferentiableAt (by simp))
    have hd2 : MDiffAt (fun y ↦ mvfderiv I (fun z ↦ g z (W z) (U z)) y (V y)) x := by
      have hg : ContMDiff I 𝓘(ℝ) ∞ (fun z ↦ g z (W z) (U z)) := fun z ↦
        (contMDiffAt_totalSpace_iff.mp ((g.contMDiff z).clm_bundle_apply₂ (hW z) (hU z))).2
      exact TauCeti.mdifferentiableAt_mvfderiv_apply (hg x) (by simp)
        ((hV x).mdifferentiableAt (by simp))
    have hd3 : MDiffAt (fun y ↦ mvfderiv I (fun z ↦ g z (U z) (V z)) y (W y)) x := by
      have hg : ContMDiff I 𝓘(ℝ) ∞ (fun z ↦ g z (U z) (V z)) := fun z ↦
        (contMDiffAt_totalSpace_iff.mp ((g.contMDiff z).clm_bundle_apply₂ (hU z) (hV z))).2
      exact TauCeti.mdifferentiableAt_mvfderiv_apply (hg x) (by simp)
        ((hW x).mdifferentiableAt (by simp))
    have hd4 : MDiffAt (fun y ↦ g y (mlieBracket I U V y) (W y)) x :=
      g.mdifferentiableAt_apply ((hUVb x).mdifferentiableAt (by simp)) hWd
    have hd5 : MDiffAt (fun y ↦ g y (mlieBracket I U W y) (V y)) x :=
      g.mdifferentiableAt_apply ((hUWb x).mdifferentiableAt (by simp)) hVd
    have hd6 : MDiffAt (fun y ↦ g y (mlieBracket I V W y) (U y)) x :=
      g.mdifferentiableAt_apply ((hVWb x).mdifferentiableAt (by simp)) hUd
    have hsub12 := hd1.add hd2
    have hsub123 := hsub12.sub hd3
    have hsub1234 := hsub123.add hd4
    have hsub12345 := hsub1234.sub hd5
    rw [hkfun, Pi.sub_def, mvfderiv_fun_sub hsub12345 hd6, Pi.sub_def,
      mvfderiv_fun_sub hsub1234 hd5, Pi.add_def, mvfderiv_fun_add hsub123 hd4,
      Pi.sub_def, mvfderiv_fun_sub hsub12 hd3, Pi.add_def, mvfderiv_fun_add hd1 hd2]
    simp only [add_apply, sub_apply]
    rw [hcomm_deriv U V W hU hV hW, hcomm_deriv V W U hV hW hU, hcomm_deriv W U V hW hU hV,
      hlie (mlieBracket I U V) W ((hUVb x).mdifferentiableAt (by simp)) hWd,
      hlie (mlieBracket I U W) V ((hUWb x).mdifferentiableAt (by simp)) hVd,
      hlie (mlieBracket I V W) U ((hVWb x).mdifferentiableAt (by simp)) hUd,
      hbr_comm U V hU hV, hbr_comm U W hU hW, hbr_comm V W hV hW,
      g.koszul_apply (mlieBracket I K U) V W x,
      g.koszul_apply U (mlieBracket I K V) W x, g.koszul_apply U V (mlieBracket I K W) x]
    simp only [map_add, add_apply]
    ring
  rw [hsmul_d, hlie (fun y ↦ g.leviCivitaConnection V y (U y)) W hUVd hWd,
    hd_rhs, ← hkosz2, ← hkosz3, ← hkosz4] at hd_kosz
  have hkosz1_x := congrFun hkosz1 x
  rw [← hkosz1_x] at hd_kosz
  have h_ident : g x (mlieBracket I K (fun y ↦ g.leviCivitaConnection V y (U y)) x) (W x) =
      g x (g.leviCivitaConnection (mlieBracket I K V) x (U x) +
        g.leviCivitaConnection V x (mlieBracket I K U x)) (W x) := by
    rw [map_add, add_apply]; linarith
  change g x (mlieBracket I K (fun y ↦ g.leviCivitaConnection V y (U y)) x -
    (g.leviCivitaConnection (mlieBracket I K V) x (U x) +
      g.leviCivitaConnection V x (mlieBracket I K U x))) (W x) = 0
  rw [map_sub, sub_apply]; linarith

private lemma mlieBracket_curvatureOperator_of_homothetic
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {K : Π x : M, TangentSpace I x} (hK : CMDiff ∞ (T% K)) {c₀ : ℝ}
    (hhom : ∀ (y : M) (u v : TangentSpace I y),
      g.lieDerivMetric g.leviCivitaConnection K y u v = c₀ * g y u v)
    {U V Z : Π x : M, TangentSpace I x}
    (hU : CMDiff ∞ (T% U)) (hV : CMDiff ∞ (T% V)) (hZ : CMDiff ∞ (T% Z)) (x : M) :
    mlieBracket I K (g.leviCivitaConnection.curvatureOperator U V Z) x =
      g.leviCivitaConnection.curvatureOperator (mlieBracket I K U) V Z x +
        g.leviCivitaConnection.curvatureOperator U (mlieBracket I K V) Z x +
        g.leviCivitaConnection.curvatureOperator U V (mlieBracket I K Z) x := by
  let _ : IsManifold I (minSmoothness ℝ 2) M :=
    IsManifold.of_le (m := minSmoothness ℝ 2) (n := ∞) (by simp)
  let _ : IsManifold I (minSmoothness ℝ 3) M :=
    IsManifold.of_le (m := minSmoothness ℝ 3) (n := ∞) (by simp)
  have htf := g.isLeviCivitaConnection_leviCivitaConnection.torsion
  have hKU := VectorField.contMDiff_mlieBracket hK hU
  have hKV := VectorField.contMDiff_mlieBracket hK hV
  have hKZ := VectorField.contMDiff_mlieBracket hK hZ
  have hUV := VectorField.contMDiff_mlieBracket hU hV
  have hVZ := contMDiff_leviCivita_apply g hV hZ
  have hUZ := contMDiff_leviCivita_apply g hU hZ
  have hUVZ := contMDiff_leviCivita_apply g hUV hZ
  have hfun : g.leviCivitaConnection.curvatureOperator U V Z =
      (fun y ↦ g.leviCivitaConnection (fun z ↦ g.leviCivitaConnection Z z (V z)) y (U y)) -
        ((fun y ↦ g.leviCivitaConnection (fun z ↦ g.leviCivitaConnection Z z (U z)) y (V y)) +
          fun y ↦ g.leviCivitaConnection Z y (mlieBracket I U V y)) := by
    ext y
    simp only [Pi.sub_apply, Pi.add_apply,
      g.leviCivitaConnection.curvatureOperator_apply U V Z y]
    abel
  have hc1 := contMDiff_leviCivita_apply g hU hVZ x
  have hc2 := contMDiff_leviCivita_apply g hV hUZ x
  have hc3 := hUVZ x
  have hc23 := hc2.add_section hc3
  have hKd : MDiffAt (T% K) x := (hK x).mdifferentiableAt (by simp)
  have hbr_sub {A B : Π y : M, TangentSpace I y}
      (hA : ContMDiffAt I I.tangent ∞ (T% A) x) (hB : ContMDiffAt I I.tangent ∞ (T% B) x) :
      mlieBracket I K (A - B) x = mlieBracket I K A x - mlieBracket I K B x := by
    have hsub : A - B = A + -B := sub_eq_add_neg A B
    rw [hsub, mlieBracket_add_right_of_torsion_free htf hKd hA hB.neg_section,
      VectorField.mlieBracket_neg_right, ← sub_eq_add_neg]
  rw [hfun, hbr_sub hc1 hc23, mlieBracket_add_right_of_torsion_free htf hKd hc2 hc3,
    mlieBracket_leviCivitaConnection_of_homothetic g hK hhom hU hVZ x,
    mlieBracket_leviCivitaConnection_of_homothetic g hK hhom hV hUZ x,
    mlieBracket_leviCivitaConnection_of_homothetic g hK hhom hUV hZ x]
  have h1 : g.leviCivitaConnection (mlieBracket I K (fun z ↦ g.leviCivitaConnection Z z (V z)))
      x (U x) =
      g.leviCivitaConnection (fun z ↦ g.leviCivitaConnection (mlieBracket I K Z) z (V z) +
        g.leviCivitaConnection Z z (mlieBracket I K V z)) x (U x) := by
    congr 2; ext z
    exact mlieBracket_leviCivitaConnection_of_homothetic g hK hhom hV hZ z
  have h2 : g.leviCivitaConnection (mlieBracket I K (fun z ↦ g.leviCivitaConnection Z z (U z)))
      x (V x) =
      g.leviCivitaConnection (fun z ↦ g.leviCivitaConnection (mlieBracket I K Z) z (U z) +
        g.leviCivitaConnection Z z (mlieBracket I K U z)) x (V x) := by
    congr 2; ext z
    exact mlieBracket_leviCivitaConnection_of_homothetic g hK hhom hU hZ z
  have hj := VectorField.jacobi_identity_mlieBracket_apply
    ((hK x).of_le (by simp)) ((hU x).of_le (by simp)) ((hV x).of_le (by simp))
  have hs1 : mlieBracket I U (mlieBracket I V K) x =
      -mlieBracket I U (mlieBracket I K V) x := by
    rw [mlieBracket_swap (V := V) (W := K), VectorField.mlieBracket_neg_right]
  have hs2 : mlieBracket I V (mlieBracket I K U) x =
      -mlieBracket I (mlieBracket I K U) V x := by
    rw [mlieBracket_swap_apply (V := V)]
  rw [hs1, hs2, add_right_comm] at hj
  have hbr_uv : mlieBracket I K (mlieBracket I U V) x =
      mlieBracket I (mlieBracket I K U) V x + mlieBracket I U (mlieBracket I K V) x := by
    have hgoal : mlieBracket I K (mlieBracket I U V) x +
        (-mlieBracket I (mlieBracket I K U) V x + -mlieBracket I U (mlieBracket I K V) x) = 0 := by
      simpa [add_assoc] using hj
    calc mlieBracket I K (mlieBracket I U V) x
        = mlieBracket I K (mlieBracket I U V) x +
            (-mlieBracket I (mlieBracket I K U) V x + -mlieBracket I U (mlieBracket I K V) x) +
            (mlieBracket I (mlieBracket I K U) V x + mlieBracket I U (mlieBracket I K V) x) := by
          abel
      _ = mlieBracket I (mlieBracket I K U) V x + mlieBracket I U (mlieBracket I K V) x := by
          rw [hgoal, zero_add]
  have haddV : g.leviCivitaConnection (fun z ↦ g.leviCivitaConnection (mlieBracket I K Z) z (V z) +
      g.leviCivitaConnection Z z (mlieBracket I K V z)) x (U x) =
      g.leviCivitaConnection (fun z ↦ g.leviCivitaConnection (mlieBracket I K Z) z (V z)) x (U x) +
      g.leviCivitaConnection (fun z ↦ g.leviCivitaConnection Z z (mlieBracket I K V z))
        x (U x) := by
    have h := g.leviCivitaConnection.isCovariantDerivativeOnUniv.add
      (((contMDiff_leviCivita_apply g hV hKZ) x).mdifferentiableAt (by simp))
      (((contMDiff_leviCivita_apply g hKV hZ) x).mdifferentiableAt (by simp))
    simpa only [Pi.add_def, add_apply] using congrArg (fun L ↦ L (U x)) h
  have haddU : g.leviCivitaConnection (fun z ↦ g.leviCivitaConnection (mlieBracket I K Z) z (U z) +
      g.leviCivitaConnection Z z (mlieBracket I K U z)) x (V x) =
      g.leviCivitaConnection (fun z ↦ g.leviCivitaConnection (mlieBracket I K Z) z (U z)) x (V x) +
      g.leviCivitaConnection (fun z ↦ g.leviCivitaConnection Z z (mlieBracket I K U z))
        x (V x) := by
    have h := g.leviCivitaConnection.isCovariantDerivativeOnUniv.add
      (((contMDiff_leviCivita_apply g hU hKZ) x).mdifferentiableAt (by simp))
      (((contMDiff_leviCivita_apply g hKU hZ) x).mdifferentiableAt (by simp))
    simpa only [Pi.add_def, add_apply] using congrArg (fun L ↦ L (V x)) h
  rw [h1, h2, hbr_uv, haddV, haddU, map_add,
    g.leviCivitaConnection.curvatureOperator_apply,
    g.leviCivitaConnection.curvatureOperator_apply,
    g.leviCivitaConnection.curvatureOperator_apply]
  abel

end HomotheticCurvatureInvariance

section Section3Theorems

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {m : ℕ} {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
  {hlor : IsLorentzianMetric m g}
  {S : LorentzianAlmostParacontactMetric g hlor}

/-- **Theorem 3.1 (`(3.15)`)**: if an $LP$-Kenmotsu manifold of spatial dimension `1 ≤ m`
(`n = finrank ℝ E = m + 1 ≥ 2`) with canonical $\nu$-Einstein Ricci form and constant scalar
curvature admits a Ricci-Yamabe soliton `(g, K, Λ, σ, ρ)`, then
`Λ = ρ * n * (n - 1) / 2 - σ * (n - 1)`. -/
theorem ricciYamabeSoliton_lambda_eq_of_const_scalarCurvature
    (hS : S.IsLPKenmotsu) (hRic : S.HasCanonicalRicciForm) (hm : 1 ≤ m)
    {K : Π x : M, TangentSpace I x} {Λ σ ρ r₀ : ℝ}
    (hR : ∀ y : M, g.scalarCurvature g.leviCivitaConnection y = r₀)
    (hsol : IsRicciYamabeSoliton g K Λ σ ρ) (x : M) :
    let n : ℝ := (Module.finrank ℝ E : ℝ)
    Λ = ρ * n * (n - 1) / 2 - σ * (n - 1) := by
  dsimp only
  let n : ℝ := (Module.finrank ℝ E : ℝ)
  let c₀ : ℝ := ρ * n * (n - 1) - 2 * Λ - 2 * σ * (n - 1)
  have htf := g.isLeviCivitaConnection_leviCivitaConnection.torsion
  have hhom : ∀ (y : M) (u v : TangentSpace I y),
      g.lieDerivMetric g.leviCivitaConnection K y u v = c₀ * g y u v := by
    intro y u v
    obtain ⟨hr₀, hric⟩ := hS.scalarCurvature_eq_and_ricciTensor_eq_of_const hRic hm hR y
    have hse := hsol.soliton_eq y u v
    rw [hric u v, hR y, hr₀] at hse
    dsimp only [c₀, n]; linarith
  have hKd : MDiffAt (T% K) x := (hsol.contMDiff x).mdifferentiableAt (by simp)
  have hζd : MDiffAt (T% S.ζ) x := (S.contMDiff_ζ x).mdifferentiableAt (by simp)
  -- Equation `(3.13)` and `(3.14)`: `ν([K, ζ]) = c₀ / 2`
  have hν_br_ζ : S.ν x (mlieBracket I K S.ζ x) = c₀ / 2 := by
    have h1 := g.isLeviCivitaConnection_leviCivitaConnection.lieDerivMetric_eq_mvfderiv
      hKd hζd hζd
    have hfun : (fun y ↦ g y (S.ζ y) (S.ζ y)) = fun _ : M ↦ (-1 : ℝ) :=
      funext S.g_zeta_zeta
    rw [hhom x (S.ζ x) (S.ζ x), S.g_zeta_zeta, hfun, mvfderiv_const, zero_apply,
      S.g_apply_zeta_left, S.g_apply_zeta_right] at h1
    linarith
  -- Equation `(3.11)`: `K(ν(U)) - ν([K, U]) = g(U, [K, ζ]) + c₀ ν(U)`
  have hν_lie {U : Π y : M, TangentSpace I y} (hUd : MDiffAt (T% U) x) :
      mvfderiv I (fun y ↦ S.ν y (U y)) x (K x) - S.ν x (mlieBracket I K U x) =
        g x (U x) (mlieBracket I K S.ζ x) + c₀ * S.ν x (U x) := by
    have hfun : (fun y ↦ S.ν y (U y)) = fun y ↦ g y (U y) (S.ζ y) :=
      funext fun y ↦ (S.g_apply_zeta_right y (U y)).symm
    have h1 := g.isLeviCivitaConnection_leviCivitaConnection.lieDerivMetric_eq_mvfderiv
      hKd hUd hζd
    rw [hhom x (U x) (S.ζ x), S.g_apply_zeta_right x (U x),
      S.g_apply_zeta_right x (mlieBracket I K U x), ← hfun] at h1
    linarith
  -- Equations `(3.8)`--`(3.10)`: Lie derivative of `R(U, ζ) ζ = -U - ν(U) ζ` along `K`
  have h_key (u : TangentSpace I x) : (c₀ * S.ν x u) • S.ζ x = (-c₀) • u := by
    obtain ⟨U, hU, hUx⟩ := exists_contMDiff_section_eq I E ∞ u
    rw [← hUx]
    have hUd : MDiffAt (T% U) x := (hU x).mdifferentiableAt (by simp)
    have hKU := VectorField.contMDiff_mlieBracket hsol.contMDiff hU
    have hbrR := mlieBracket_curvatureOperator_of_homothetic g hsol.contMDiff hhom
      hU S.contMDiff_ζ S.contMDiff_ζ x
    have hRfun : g.leviCivitaConnection.curvatureOperator U S.ζ S.ζ =
        -U - (fun y ↦ S.ν y (U y)) • S.ζ := by
      ext y
      rw [← g.leviCivitaConnection.curvatureTensor_apply y hU S.contMDiff_ζ S.contMDiff_ζ,
        g.leviCivitaConnection.curvatureTensor_antisymm y (U y) (S.ζ y),
        LinearMap.neg_apply, hS.curvatureTensor_zeta_left_right y (U y)]
      simp only [Pi.sub_apply, Pi.neg_apply, Pi.smul_apply']; abel
    have hνU : ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ S.ν y (U y)) := fun y ↦
      (contMDiffAt_totalSpace_iff.mp ((S.contMDiff_ν y).clm_bundle_apply (hU y))).2
    have hνUd : MDiffAt (fun y ↦ S.ν y (U y)) x := (hνU x).mdifferentiableAt (by simp)
    have hUneg : ContMDiffAt I I.tangent ∞ (T% (-U)) x := hU.neg_section x
    have hνUζneg : ContMDiffAt I I.tangent ∞ (T% (-((fun y ↦ S.ν y (U y)) • S.ζ))) x :=
      ((hνU.smul_section S.contMDiff_ζ).neg_section) x
    have hsub : (-U - (fun y ↦ S.ν y (U y)) • S.ζ) = -U + -((fun y ↦ S.ν y (U y)) • S.ζ) :=
      sub_eq_add_neg _ _
    have h_lhs : mlieBracket I K (g.leviCivitaConnection.curvatureOperator U S.ζ S.ζ) x =
        -mlieBracket I K U x - mvfderiv I (fun y ↦ S.ν y (U y)) x (K x) • S.ζ x -
          S.ν x (U x) • mlieBracket I K S.ζ x := by
      rw [hRfun, hsub, mlieBracket_add_right_of_torsion_free htf hKd hUneg hνUζneg,
        VectorField.mlieBracket_neg_right, VectorField.mlieBracket_neg_right,
        mlieBracket_smul_right_of_torsion_free htf hKd hζd hνUd]
      abel
    have h_rhs1 : g.leviCivitaConnection.curvatureOperator (mlieBracket I K U) S.ζ S.ζ x =
        -mlieBracket I K U x - S.ν x (mlieBracket I K U x) • S.ζ x := by
      rw [← g.leviCivitaConnection.curvatureTensor_apply x hKU S.contMDiff_ζ S.contMDiff_ζ,
        g.leviCivitaConnection.curvatureTensor_antisymm x (mlieBracket I K U x) (S.ζ x),
        LinearMap.neg_apply, hS.curvatureTensor_zeta_left_right x (mlieBracket I K U x)]
      abel
    have hKζ := VectorField.contMDiff_mlieBracket hsol.contMDiff S.contMDiff_ζ
    have h_rhs2 : g.leviCivitaConnection.curvatureOperator U (mlieBracket I K S.ζ) S.ζ x =
        S.ν x (mlieBracket I K S.ζ x) • U x - S.ν x (U x) • mlieBracket I K S.ζ x := by
      rw [← g.leviCivitaConnection.curvatureTensor_apply x hU hKζ S.contMDiff_ζ,
        hS.curvatureTensor_zeta_right x (U x) (mlieBracket I K S.ζ x)]
    have h_rhs3 : g.leviCivitaConnection.curvatureOperator U S.ζ (mlieBracket I K S.ζ) x =
        -g x (U x) (mlieBracket I K S.ζ x) • S.ζ x + S.ν x (mlieBracket I K S.ζ x) • U x := by
      rw [← g.leviCivitaConnection.curvatureTensor_apply x hU S.contMDiff_ζ hKζ,
        g.leviCivitaConnection.curvatureTensor_antisymm x (U x) (S.ζ x),
        LinearMap.neg_apply, hS.curvatureTensor_zeta_left x (U x) (mlieBracket I K S.ζ x)]
      module
    rw [h_lhs, h_rhs1, h_rhs2, h_rhs3] at hbrR
    have hvec : (mvfderiv I (fun y ↦ S.ν y (U y)) x (K x) - S.ν x (mlieBracket I K U x)) • S.ζ x =
        (-(2 * S.ν x (mlieBracket I K S.ζ x))) • U x +
          g x (U x) (mlieBracket I K S.ζ x) • S.ζ x := by
      have h0 : (-mlieBracket I K U x - mvfderiv I (fun y ↦ S.ν y (U y)) x (K x) • S.ζ x -
          S.ν x (U x) • mlieBracket I K S.ζ x) -
          (-mlieBracket I K U x - S.ν x (mlieBracket I K U x) • S.ζ x +
            (S.ν x (mlieBracket I K S.ζ x) • U x - S.ν x (U x) • mlieBracket I K S.ζ x) +
            (-g x (U x) (mlieBracket I K S.ζ x) • S.ζ x +
              S.ν x (mlieBracket I K S.ζ x) • U x)) = 0 := sub_eq_zero.mpr hbrR
      rw [← add_zero ((mvfderiv I (fun y ↦ S.ν y (U y)) x (K x) -
        S.ν x (mlieBracket I K U x)) • S.ζ x), ← h0]
      module
    have h2c : 2 * (c₀ / 2) = c₀ := by ring
    rw [hν_lie hUd, hν_br_ζ, h2c, add_smul, neg_smul] at hvec
    rw [← neg_smul, add_comm (-c₀ • U x)] at hvec
    exact add_left_cancel hvec
  have hdim := finrank_eq_succ_of_isLorentzianMetric hlor x
  have hker_ne : LinearMap.ker (S.ν x).toLinearMap ≠ ⊥ := by
    intro hbot
    have hinj : Function.Injective (S.ν x).toLinearMap :=
      LinearMap.ker_eq_bot.mp hbot
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    change Module.finrank ℝ (TangentSpace I x) ≤ Module.finrank ℝ ℝ at hle
    rw [Module.finrank_self] at hle
    change Module.finrank ℝ E ≤ 1 at hle
    omega
  obtain ⟨u, hu_mem, hu_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  have hνu : S.ν x u = 0 := hu_mem
  have hk0 := h_key u
  rw [hνu, mul_zero, zero_smul, neg_smul, eq_comm, neg_eq_zero, smul_eq_zero] at hk0
  have hc0 : c₀ = 0 := hk0.resolve_right hu_ne
  dsimp only [c₀] at hc0
  linarith

/-- **Corollary 3.2**: an $LP$-Kenmotsu manifold of spatial dimension `1 ≤ m` (`n ≥ 2`) with
canonical $\nu$-Einstein Ricci form and constant scalar curvature admitting a Ricci soliton
(`σ = 1, ρ = 0`) is shrinking (`Λ = -(n - 1) < 0`). -/
theorem ricciSoliton_isShrinkingSoliton
    (hS : S.IsLPKenmotsu) (hRic : S.HasCanonicalRicciForm) (hm : 1 ≤ m)
    {K : Π x : M, TangentSpace I x} {Λ r₀ : ℝ}
    (hR : ∀ y : M, g.scalarCurvature g.leviCivitaConnection y = r₀)
    (hsol : IsRicciYamabeSoliton g K Λ 1 0) (x : M) :
    Λ = -((Module.finrank ℝ E : ℝ) - 1) ∧ IsShrinkingSoliton Λ := by
  have hlam := ricciYamabeSoliton_lambda_eq_of_const_scalarCurvature hS hRic hm hR hsol x
  dsimp only at hlam
  have hlam' : Λ = -((Module.finrank ℝ E : ℝ) - 1) := by linarith
  have hdim := finrank_eq_succ_of_isLorentzianMetric hlor x
  have h2 : (2 : ℝ) ≤ (Module.finrank ℝ E : ℝ) := by
    exact_mod_cast (by omega : 2 ≤ Module.finrank ℝ E)
  refine ⟨hlam', ?_⟩
  rw [isShrinkingSoliton_iff]; linarith

/-- **Corollary 3.3 (repaired)**: an $LP$-Kenmotsu manifold of spatial dimension `1 ≤ m` (`n ≥ 2`)
with canonical $\nu$-Einstein Ricci form and constant scalar curvature admitting a Yamabe soliton
(`σ = 0, ρ = 1`) has `Λ = n (n - 1) / 2 > 0`, hence is **expanding** (`IsExpandingSoliton Λ`). -/
theorem yamabeSoliton_isExpandingSoliton
    (hS : S.IsLPKenmotsu) (hRic : S.HasCanonicalRicciForm) (hm : 1 ≤ m)
    {K : Π x : M, TangentSpace I x} {Λ r₀ : ℝ}
    (hR : ∀ y : M, g.scalarCurvature g.leviCivitaConnection y = r₀)
    (hsol : IsRicciYamabeSoliton g K Λ 0 1) (x : M) :
    let n : ℝ := (Module.finrank ℝ E : ℝ)
    Λ = n * (n - 1) / 2 ∧ IsExpandingSoliton Λ := by
  dsimp only
  have hlam := ricciYamabeSoliton_lambda_eq_of_const_scalarCurvature hS hRic hm hR hsol x
  dsimp only at hlam
  have hlam' : Λ = (Module.finrank ℝ E : ℝ) * ((Module.finrank ℝ E : ℝ) - 1) / 2 := by
    linarith
  have hdim := finrank_eq_succ_of_isLorentzianMetric hlor x
  have h2 : (2 : ℝ) ≤ (Module.finrank ℝ E : ℝ) := by
    exact_mod_cast (by omega : 2 ≤ Module.finrank ℝ E)
  refine ⟨hlam', ?_⟩
  rw [isExpandingSoliton_iff, hlam']
  nlinarith

/-- **Corollary 3.4**: an $LP$-Kenmotsu manifold of spatial dimension `1 ≤ m` (`n ≥ 2`) with
canonical $\nu$-Einstein Ricci form and constant scalar curvature admitting an Einstein soliton
(`σ = 1, ρ = -1`) has `Λ = -(n - 1)(n + 2) / 2 < 0`, hence is shrinking (`IsShrinkingSoliton Λ`). -/
theorem einsteinSoliton_isShrinkingSoliton
    (hS : S.IsLPKenmotsu) (hRic : S.HasCanonicalRicciForm) (hm : 1 ≤ m)
    {K : Π x : M, TangentSpace I x} {Λ r₀ : ℝ}
    (hR : ∀ y : M, g.scalarCurvature g.leviCivitaConnection y = r₀)
    (hsol : IsRicciYamabeSoliton g K Λ 1 (-1)) (x : M) :
    let n : ℝ := (Module.finrank ℝ E : ℝ)
    Λ = -((n - 1) * (n + 2) / 2) ∧ IsShrinkingSoliton Λ := by
  dsimp only
  have hlam := ricciYamabeSoliton_lambda_eq_of_const_scalarCurvature hS hRic hm hR hsol x
  dsimp only at hlam
  have hlam' : Λ = -(((Module.finrank ℝ E : ℝ) - 1) * ((Module.finrank ℝ E : ℝ) + 2) / 2) := by
    linarith
  have hdim := finrank_eq_succ_of_isLorentzianMetric hlor x
  have h2 : (2 : ℝ) ≤ (Module.finrank ℝ E : ℝ) := by
    exact_mod_cast (by omega : 2 ≤ Module.finrank ℝ E)
  refine ⟨hlam', ?_⟩
  rw [isShrinkingSoliton_iff, hlam']
  nlinarith

/-- **Theorem 3.5 (structural part, `(3.13')`--`(3.14')`)**: an $LP$-Kenmotsu manifold of
spatial dimension `1 ≤ m` admitting a Ricci-Yamabe soliton `(g, ζ, Λ, σ, ρ)` with `σ ≠ 0`
satisfies the canonical $\nu$-Einstein Ricci formula with scalar curvature
`r(x) = (n - 1) / σ + n (n - 1)` and `Λ = -σ (n - 1) + ρ (n - 1) (1 + n σ) / (2 σ)`. -/
theorem ricciYamabeSoliton_zeta_ricci_and_lambda
    (hS : S.IsLPKenmotsu) (hm : 1 ≤ m)
    {Λ σ ρ : ℝ} (hσ : σ ≠ 0)
    (hsol : IsRicciYamabeSoliton g S.ζ Λ σ ρ) (x : M) :
    let n : ℝ := (Module.finrank ℝ E : ℝ)
    let r : ℝ := g.scalarCurvature g.leviCivitaConnection x
    (∀ u v : TangentSpace I x,
      g.leviCivitaConnection.ricciTensor x u v =
        -((Λ - 1 - ρ * r / 2) / σ) * g x u v + (1 / σ) * S.ν x u * S.ν x v) ∧
      r = (n - 1) / σ + n * (n - 1) ∧
      Λ = -σ * (n - 1) + ρ * (n - 1) * (1 + n * σ) / (2 * σ) := by
  dsimp only
  let n : ℝ := (Module.finrank ℝ E : ℝ)
  let r : ℝ := g.scalarCurvature g.leviCivitaConnection x
  have hn1 : n - 1 ≠ 0 := finrank_sub_one_ne_zero_of_isLorentzianMetric hm hlor x
  have hlie_ζ (u v : TangentSpace I x) :
      g.lieDerivMetric g.leviCivitaConnection S.ζ x u v =
        -2 * g x u v - 2 * S.ν x u * S.ν x v := by
    rw [g.lieDerivMetric_apply, hS.leviCivitaConnection_zeta x u, hS.leviCivitaConnection_zeta x v,
      map_sub, map_neg, map_smul, sub_apply, neg_apply, smul_apply, smul_eq_mul,
      map_sub, map_neg, map_smul, smul_eq_mul, S.g_apply_zeta_left, S.g_apply_zeta_right]
    ring
  have hric_eq (u v : TangentSpace I x) :
      g.leviCivitaConnection.ricciTensor x u v =
        -((Λ - 1 - ρ * r / 2) / σ) * g x u v + (1 / σ) * S.ν x u * S.ν x v := by
    have hse := hsol.soliton_eq x u v
    rw [hlie_ζ u v] at hse
    dsimp only [r]
    field_simp at hse ⊢
    linarith
  have hlam_r : Λ = ρ * r / 2 - σ * (n - 1) := by
    have h1 := hric_eq (S.ζ x) (S.ζ x)
    rw [hS.ricciTensor_zeta_zeta x, S.g_zeta_zeta, S.nu_zeta] at h1
    dsimp only [n, r] at h1 ⊢
    field_simp at h1 ⊢
    linarith
  have hQ_eq (u : TangentSpace I x) :
      g.ricciOpCLM x u =
        -((Λ - 1 - ρ * r / 2) / σ) • u + ((1 / σ) * S.ν x u) • S.ζ x := by
    refine ((g.eq_ricciOpCLM_iff x u _).2 fun v ↦ ?_).symm
    rw [map_add, map_smul, map_smul, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      S.g_apply_zeta_left, hric_eq u v]
  have hr_tr : r = -n * ((Λ - 1 - ρ * r / 2) / σ) - 1 / σ := by
    have htr_lhs : r = LinearMap.trace ℝ (TangentSpace I x) (g.ricciOpCLM x).toLinearMap :=
      (g.trace_ricciOpCLM x).symm
    clear_value r
    let L : TangentSpace I x →ₗ[ℝ] TangentSpace I x :=
      -((Λ - 1 - ρ * r / 2) / σ) • LinearMap.id +
        ((1 / σ) • (S.ν x).toLinearMap).smulRight (S.ζ x)
    have hmap : (g.ricciOpCLM x).toLinearMap = L := by
      ext u
      change g.ricciOpCLM x u = L u
      rw [hQ_eq u]
      simp [L, sub_eq_add_neg]
    conv_lhs => rw [htr_lhs, hmap]
    simp only [L, map_add, map_smul, LinearMap.trace_id, LinearMap.trace_smulRight,
      LinearMap.smul_apply, ContinuousLinearMap.coe_coe, smul_eq_mul, S.nu_zeta]
    rw [show (Module.finrank ℝ (TangentSpace I x) : ℝ) = n from rfl]
    ring
  have hr_val : r = (n - 1) / σ + n * (n - 1) := by
    have h1 : r * σ = -n * (Λ - 1 - ρ * r / 2) - 1 := by
      dsimp only [n, r] at hr_tr ⊢
      field_simp at hr_tr ⊢
      linarith
    have h2 : Λ - ρ * r / 2 = -σ * (n - 1) := by linarith [hlam_r]
    have h2' : -n * (Λ - 1 - ρ * r / 2) - 1 = -n * (-σ * (n - 1) - 1) - 1 := by
      rw [← h2]; ring
    have h3 : r * σ = (n - 1) + n * (n - 1) * σ := by
      linarith [h1, h2']
    dsimp only [n, r] at h3 ⊢
    field_simp
    linarith [h3]
  have hlam_val : Λ = -σ * (n - 1) + ρ * (n - 1) * (1 + n * σ) / (2 * σ) := by
    rw [hlam_r, hr_val]
    field_simp
    ring
  exact ⟨hric_eq, hr_val, hlam_val⟩

/-- **Theorem 3.5 (regime characterization)**: for an $LP$-Kenmotsu manifold of spatial dimension
`1 ≤ m` (`n ≥ 2`) admitting a Ricci-Yamabe soliton `(g, ζ, Λ, σ, ρ)` with `σ ≠ 0`, `S` has
canonical $\nu$-Einstein Ricci form (hence is $\nu$-Einstein), and the soliton is expanding
(`Λ > 0`), steady (`Λ = 0`), or shrinking (`Λ < 0`) according to
`ρ / σ > 2 * σ - ρ * n`, `ρ / σ = 2 * σ - ρ * n`, or `ρ / σ < 2 * σ - ρ * n`. -/
theorem ricciYamabeSoliton_zeta_regime
    (hS : S.IsLPKenmotsu) (hm : 1 ≤ m)
    {Λ σ ρ : ℝ} (hσ : σ ≠ 0)
    (hsol : IsRicciYamabeSoliton g S.ζ Λ σ ρ) (x : M) :
    let n : ℝ := (Module.finrank ℝ E : ℝ)
    S.HasCanonicalRicciForm ∧
      (IsExpandingSoliton Λ ↔ 2 * σ - ρ * n < ρ / σ) ∧
      (IsSteadySoliton Λ ↔ ρ / σ = 2 * σ - ρ * n) ∧
      (IsShrinkingSoliton Λ ↔ ρ / σ < 2 * σ - ρ * n) := by
  dsimp only
  let n : ℝ := (Module.finrank ℝ E : ℝ)
  have hdim := finrank_eq_succ_of_isLorentzianMetric hlor x
  have hn_pos : (0 : ℝ) < n - 1 := by
    have h2 : (2 : ℝ) ≤ n := by dsimp only [n]; exact_mod_cast (by omega : 2 ≤ Module.finrank ℝ E)
    linarith
  have hcanon : S.HasCanonicalRicciForm := by
    rw [LorentzianAlmostParacontactMetric.hasCanonicalRicciForm_def]
    dsimp only
    intro y u v
    obtain ⟨hric_y, hr_y, hlam_y⟩ := ricciYamabeSoliton_zeta_ricci_and_lambda hS hm hσ hsol y
    have hn1_y : (Module.finrank ℝ E : ℝ) - 1 ≠ 0 :=
      finrank_sub_one_ne_zero_of_isLorentzianMetric hm hlor y
    rw [hric_y u v, hlam_y, hr_y]
    field_simp
    ring
  obtain ⟨_, _, hlam⟩ := ricciYamabeSoliton_zeta_ricci_and_lambda hS hm hσ hsol x
  have hfac : Λ = ((n - 1) / 2) * (ρ / σ - (2 * σ - ρ * n)) := by
    dsimp only [n]
    rw [hlam]
    field_simp
    ring
  have hc_pos : 0 < (n - 1) / 2 := by positivity
  refine ⟨hcanon, ?_, ?_, ?_⟩
  · rw [isExpandingSoliton_iff, hfac]
    exact ⟨fun h ↦ sub_pos.mp (pos_of_mul_pos_right h hc_pos.le),
      fun h ↦ mul_pos hc_pos (sub_pos.mpr h)⟩
  · rw [isSteadySoliton_iff, hfac, mul_eq_zero, sub_eq_zero]
    exact ⟨fun h ↦ h.resolve_left hc_pos.ne', fun h ↦ Or.inr h⟩
  · rw [isShrinkingSoliton_iff, hfac]
    exact ⟨fun h ↦ sub_neg.mp (neg_of_mul_neg_right h hc_pos.le),
      fun h ↦ mul_neg_of_pos_of_neg hc_pos (sub_neg.mpr h)⟩

end Section3Theorems

end Papers.arxiv_2301_02632
