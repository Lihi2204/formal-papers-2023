module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roman Kozlov, "Conservation laws of mean
   field games equations", arXiv:2305.06871 (v1), https://arxiv.org/abs/2305.06871. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_06871.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Noether and Bessel–Hagen Theorems for 1D Mean Field Games

Establishes the analytic total-derivative bridge, the exact off-shell Noether identity for the
one-dimensional state-independent Mean Field Games (MFG) Lagrangian, both halves of Noether's
theorem and Bessel–Hagen's divergence extension (every divergence symmetry yields a local
conservation law on classical solutions and is an infinitesimal Lie point symmetry of the
Euler–Lagrange MFG system), and the Lagrangian-scaling obstruction to divergence symmetries.

## Main declarations

- `pt_comp_field`, `px_comp_field`: chain-rule bridge between spacetime partial derivatives of
  `g(t, x, u(t, x), m(t, x))` and the 1-jet total derivatives `jetDt` and `jetDx`.
- `noether_identity`: exact pointwise off-shell identity expressing `divSymResidual` in terms of
  the MFG PDE residuals `mfgF1`, `mfgF2` and the spacetime divergence of the modified Noether flux.
- `bessel_hagen_conservation_law`, `noether_conservation_law`: conservation-law half of the
  Bessel–Hagen and Noether theorems on classical `C^2` MFG solutions.
- `bessel_hagen_isLieSymmetry`, `noether_isLieSymmetry`: algebraic proof that every `C^3`
  divergence (or variational) symmetry of the MFG Lagrangian is a Lie point symmetry of the MFG
  PDE system.
- `bessel_hagen_theorem`, `noether_theorem`: combined statements yielding both Lie point symmetry
  and local conservation laws.
- `not_isDivergenceSymmetry_of_scale_lagrangian`: obstruction showing that a generator scaling
  the MFG Lagrangian by a nonzero constant modulo a divergence cannot be a divergence symmetry.

## Source correspondence

Corresponds to Section 3, Theorem 3.1 and
Remark 3.2 of Roman Kozlov, *Conservation laws of mean field games
equations* (`arXiv:2305.06871v1`, `main.tex`).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2305_06871

public section

/-! ### Total Derivative Analytic-to-Jet Bridge -/

private lemma pt_eq_of_hasDerivAt {g : ℝ × ℝ → ℝ} {q : ℝ × ℝ} {d : ℝ}
    (h : HasDerivAt (fun t' ↦ g (t', q.2)) d q.1) : pt g q = d := by
  rw [pt_def]; exact h.deriv

private lemma px_eq_of_hasDerivAt {g : ℝ × ℝ → ℝ} {q : ℝ × ℝ} {d : ℝ}
    (h : HasDerivAt (fun x' ↦ g (q.1, x')) d q.2) : px g q = d := by
  rw [px_def]; exact h.deriv

private lemma hasDerivAt_pt {g : ℝ × ℝ → ℝ} {q : ℝ × ℝ} (hg : DifferentiableAt ℝ g q) :
    HasDerivAt (fun t' ↦ g (t', q.2)) (pt g q) q.1 := by
  have h1 : HasDerivAt (fun t' : ℝ ↦ (t', q.2)) (1, 0) q.1 :=
    (hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2)
  have h := hg.hasFDerivAt.comp_hasDerivAt q.1 h1
  rwa [pt_eq_fderiv hg]

private lemma hasDerivAt_px {g : ℝ × ℝ → ℝ} {q : ℝ × ℝ} (hg : DifferentiableAt ℝ g q) :
    HasDerivAt (fun x' ↦ g (q.1, x')) (px g q) q.2 := by
  have h1 : HasDerivAt (fun x' : ℝ ↦ (q.1, x')) (0, 1) q.2 :=
    (hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2)
  have h := hg.hasFDerivAt.comp_hasDerivAt q.2 h1
  rwa [px_eq_fderiv hg]

private lemma hasDerivAt_comp_field_t {g : ℝ × ℝ × ℝ × ℝ → ℝ} {u m : ℝ × ℝ → ℝ} {q : ℝ × ℝ}
    (hg : DifferentiableAt ℝ g (q.1, q.2, u q, m q))
    (hu : DifferentiableAt ℝ u q) (hm : DifferentiableAt ℝ m q) :
    HasDerivAt (fun t' ↦ g (t', q.2, u (t', q.2), m (t', q.2)))
      (jetDt g (q.1, q.2, u q, m q) (pt u q) (pt m q)) q.1 := by
  have hγ : HasDerivAt (fun t' ↦ (t', q.2, u (t', q.2), m (t', q.2)))
      (1, 0, pt u q, pt m q) q.1 :=
    (hasDerivAt_id q.1).prodMk
      ((hasDerivAt_const q.1 q.2).prodMk ((hasDerivAt_pt hu).prodMk (hasDerivAt_pt hm)))
  have hcomp := hg.hasFDerivAt.comp_hasDerivAt q.1 hγ
  have hv : ((1 : ℝ), (0 : ℝ), pt u q, pt m q) =
      (1, 0, 0, 0) + pt u q • (0, 0, 1, 0) + pt m q • (0, 0, 0, 1) := by ext <;> simp
  have hval : fderiv ℝ g (q.1, q.2, u q, m q) (1, 0, pt u q, pt m q) =
      jetDt g (q.1, q.2, u q, m q) (pt u q) (pt m q) := by
    rw [hv, map_add, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      ← pT_eq_fderiv hg, ← pU_eq_fderiv hg, ← pM_eq_fderiv hg, jetDt_apply]
  rwa [hval] at hcomp

private lemma hasDerivAt_comp_field_x {g : ℝ × ℝ × ℝ × ℝ → ℝ} {u m : ℝ × ℝ → ℝ} {q : ℝ × ℝ}
    (hg : DifferentiableAt ℝ g (q.1, q.2, u q, m q))
    (hu : DifferentiableAt ℝ u q) (hm : DifferentiableAt ℝ m q) :
    HasDerivAt (fun x' ↦ g (q.1, x', u (q.1, x'), m (q.1, x')))
      (jetDx g (q.1, q.2, u q, m q) (px u q) (px m q)) q.2 := by
  have hγ : HasDerivAt (fun x' ↦ (q.1, x', u (q.1, x'), m (q.1, x')))
      (0, 1, px u q, px m q) q.2 :=
    (hasDerivAt_const q.2 q.1).prodMk
      ((hasDerivAt_id q.2).prodMk ((hasDerivAt_px hu).prodMk (hasDerivAt_px hm)))
  have hcomp := hg.hasFDerivAt.comp_hasDerivAt q.2 hγ
  have hv : ((0 : ℝ), (1 : ℝ), px u q, px m q) =
      (0, 1, 0, 0) + px u q • (0, 0, 1, 0) + px m q • (0, 0, 0, 1) := by ext <;> simp
  have hval : fderiv ℝ g (q.1, q.2, u q, m q) (0, 1, px u q, px m q) =
      jetDx g (q.1, q.2, u q, m q) (px u q) (px m q) := by
    rw [hv, map_add, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      ← pX_eq_fderiv hg, ← pU_eq_fderiv hg, ← pM_eq_fderiv hg, jetDx_apply]
  rwa [hval] at hcomp

/-- The time partial derivative of `g(t, x, u(t, x), m(t, x))` equals the 1-jet total time
derivative `jetDt g` evaluated at `(t, x, u, m; u_t, m_t)`. -/
theorem pt_comp_field {g : ℝ × ℝ × ℝ × ℝ → ℝ} {u m : ℝ × ℝ → ℝ} {q : ℝ × ℝ}
    (hg : DifferentiableAt ℝ g (q.1, q.2, u q, m q))
    (hu : DifferentiableAt ℝ u q) (hm : DifferentiableAt ℝ m q) :
    pt (fun r ↦ g (r.1, r.2, u r, m r)) q =
      jetDt g (q.1, q.2, u q, m q) (pt u q) (pt m q) :=
  pt_eq_of_hasDerivAt (hasDerivAt_comp_field_t hg hu hm)

/-- The spatial partial derivative of `g(t, x, u(t, x), m(t, x))` equals the 1-jet total spatial
derivative `jetDx g` evaluated at `(t, x, u, m; u_x, m_x)`. -/
theorem px_comp_field {g : ℝ × ℝ × ℝ × ℝ → ℝ} {u m : ℝ × ℝ → ℝ} {q : ℝ × ℝ}
    (hg : DifferentiableAt ℝ g (q.1, q.2, u q, m q))
    (hu : DifferentiableAt ℝ u q) (hm : DifferentiableAt ℝ m q) :
    px (fun r ↦ g (r.1, r.2, u r, m r)) q =
      jetDx g (q.1, q.2, u q, m q) (px u q) (px m q) :=
  px_eq_of_hasDerivAt (hasDerivAt_comp_field_x hg hu hm)

/-! ### Exact Analytic Noether Identity -/

private lemma contDiffAt_deriv_real {g : ℝ → ℝ} {x : ℝ} {n : ℕ}
    (hg : ContDiffAt ℝ (n + 1 : ℕ) g x) : ContDiffAt ℝ n (deriv g) x := by
  have hev : deriv g =ᶠ[nhds x] fun y ↦ fderiv ℝ g y 1 := by
    have hdiff : ∀ᶠ y in nhds x, DifferentiableAt ℝ g y :=
      (hg.eventually (by simp)).mono fun y hy ↦ hy.differentiableAt (by simp)
    exact hdiff.mono fun y hy ↦ (hy.hasFDerivAt.comp_hasDerivAt y (hasDerivAt_id y)).deriv
  exact ((hg.fderiv_right (by norm_cast)).clm_apply contDiffAt_const).congr_of_eventuallyEq hev

/-- Exact pointwise off-shell Noether identity for the 1D MFG Lagrangian: the divergence-symmetry
residual equals the characteristic-weighted Euler–Lagrange residuals plus the spacetime divergence
of the modified Noether flux `(T^t - V^t, T^x - V^x)`. -/
theorem noether_identity {ε : ℝ} {H F f : ℝ → ℝ} {X : PointGenerator}
    {Vt Vx : ℝ × ℝ × ℝ × ℝ → ℝ} {u m : ℝ × ℝ → ℝ} {q : ℝ × ℝ}
    (hu : ContDiffAt ℝ 2 u q) (hm : ContDiffAt ℝ 2 m q)
    (hH : ContDiffAt ℝ 2 H (px u q)) (hF : HasDerivAt F (f (m q)) (m q))
    (hξt : DifferentiableAt ℝ X.ξt (q.1, q.2, u q, m q))
    (hξx : DifferentiableAt ℝ X.ξx (q.1, q.2, u q, m q))
    (hηu : DifferentiableAt ℝ X.ηu (q.1, q.2, u q, m q))
    (hηm : DifferentiableAt ℝ X.ηm (q.1, q.2, u q, m q))
    (hVt : DifferentiableAt ℝ Vt (q.1, q.2, u q, m q))
    (hVx : DifferentiableAt ℝ Vx (q.1, q.2, u q, m q)) :
    divSymResidual ε H F X Vt Vx (q.1, q.2, u q, m q) (pt u q) (pt m q) (px u q) (px m q) =
      (X.ηu (q.1, q.2, u q, m q) - X.ξt (q.1, q.2, u q, m q) * pt u q -
          X.ξx (q.1, q.2, u q, m q) * px u q) * mfgF2 ε H u m q +
        (X.ηm (q.1, q.2, u q, m q) - X.ξt (q.1, q.2, u q, m q) * pt m q -
          X.ξx (q.1, q.2, u q, m q) * px m q) * mfgF1 ε H f u m q +
        pt (fun r ↦ noetherTt ε H F X u m r - Vt (r.1, r.2, u r, m r)) q +
        px (fun r ↦ noetherTx ε H F X u m r - Vx (r.1, r.2, u r, m r)) q := by
  have hu_d := hu.differentiableAt (by simp)
  have hm_d := hm.differentiableAt (by simp)
  have hptu_d := (contDiffAt_pt (m := 1) hu).differentiableAt (by simp)
  have hpxu_d := (contDiffAt_px (m := 1) hu).differentiableAt (by simp)
  have hptm_d := (contDiffAt_pt (m := 1) hm).differentiableAt (by simp)
  have hpxm_d := (contDiffAt_px (m := 1) hm).differentiableAt (by simp)
  have hH_d : HasDerivAt H (deriv H (px u q)) (px u q) :=
    (hH.differentiableAt (by simp)).hasDerivAt
  have hH'_d : HasDerivAt (deriv H) (deriv (deriv H) (px u q)) (px u q) :=
    ((contDiffAt_deriv_real (n := 1) hH).differentiableAt (by simp)).hasDerivAt
  have h_mt := hasDerivAt_pt hm_d
  have h_ptut := hasDerivAt_pt hptu_d
  have h_pxut := hasDerivAt_pt hpxu_d
  have h_pxmt := hasDerivAt_pt hpxm_d
  have h_ξt_t := hasDerivAt_comp_field_t hξt hu_d hm_d
  have h_ξx_t := hasDerivAt_comp_field_t hξx hu_d hm_d
  have h_ηu_t := hasDerivAt_comp_field_t hηu hu_d hm_d
  have h_Vt_t := hasDerivAt_comp_field_t hVt hu_d hm_d
  have h_Lt := (((h_mt.neg.mul h_ptut).add (((hasDerivAt_const q.1 ε).mul h_pxmt).mul h_pxut)).add
    (h_mt.mul (hH_d.comp q.1 h_pxut))).sub (hF.comp q.1 h_mt)
  have h_Tt_d := ((h_ξt_t.mul h_Lt).add
    (((h_ηu_t.sub (h_ξt_t.mul h_ptut)).sub (h_ξx_t.mul h_pxut)).mul h_mt.neg)).sub h_Vt_t
  let gTt : ℝ × ℝ → ℝ := fun r ↦
    X.ξt (r.1, r.2, u r, m r) * (-m r * pt u r + ε * px m r * px u r +
        m r * H (px u r) - F (m r)) +
      (X.ηu (r.1, r.2, u r, m r) - X.ξt (r.1, r.2, u r, m r) * pt u r -
        X.ξx (r.1, r.2, u r, m r) * px u r) * (-m r) -
      Vt (r.1, r.2, u r, m r)
  have h_Tt_fun : (fun r ↦ noetherTt ε H F X u m r - Vt (r.1, r.2, u r, m r)) = gTt := by
    funext r; simp only [gTt, noetherTt_apply, mfgLagrangian_apply]
  have h_mx := hasDerivAt_px hm_d
  have h_ptux := hasDerivAt_px hptu_d
  have h_pxux := hasDerivAt_px hpxu_d
  have h_ptmx := hasDerivAt_px hptm_d
  have h_pxmx := hasDerivAt_px hpxm_d
  have h_ξt_x := hasDerivAt_comp_field_x hξt hu_d hm_d
  have h_ξx_x := hasDerivAt_comp_field_x hξx hu_d hm_d
  have h_ηu_x := hasDerivAt_comp_field_x hηu hu_d hm_d
  have h_ηm_x := hasDerivAt_comp_field_x hηm hu_d hm_d
  have h_Vx_x := hasDerivAt_comp_field_x hVx hu_d hm_d
  have h_Lx := (((h_mx.neg.mul h_ptux).add (((hasDerivAt_const q.2 ε).mul h_pxmx).mul h_pxux)).add
    (h_mx.mul (hH_d.comp q.2 h_pxux))).sub (hF.comp q.2 h_mx)
  have h_Tx_d := (((h_ξx_x.mul h_Lx).add
    (((h_ηu_x.sub (h_ξt_x.mul h_ptux)).sub (h_ξx_x.mul h_pxux)).mul
      (((hasDerivAt_const q.2 ε).mul h_pxmx).add (h_mx.mul (hH'_d.comp q.2 h_pxux))))).add
    (((h_ηm_x.sub (h_ξt_x.mul h_ptmx)).sub (h_ξx_x.mul h_pxmx)).mul
      ((hasDerivAt_const q.2 ε).mul h_pxux))).sub h_Vx_x
  let gTx : ℝ × ℝ → ℝ := fun r ↦
    X.ξx (r.1, r.2, u r, m r) * (-m r * pt u r + ε * px m r * px u r +
        m r * H (px u r) - F (m r)) +
      (X.ηu (r.1, r.2, u r, m r) - X.ξt (r.1, r.2, u r, m r) * pt u r -
        X.ξx (r.1, r.2, u r, m r) * px u r) * (ε * px m r + m r * deriv H (px u r)) +
      (X.ηm (r.1, r.2, u r, m r) - X.ξt (r.1, r.2, u r, m r) * pt m r -
        X.ξx (r.1, r.2, u r, m r) * px m r) * (ε * px u r) -
      Vx (r.1, r.2, u r, m r)
  have h_Tx_fun : (fun r ↦ noetherTx ε H F X u m r - Vx (r.1, r.2, u r, m r)) = gTx := by
    funext r; simp only [gTx, noetherTx_apply, mfgLagrangian_apply]
  have hsch_u : px (pt u) q = pt (px u) q := by
    have h := (ptx_eq_pxt hu).symm; rwa [ptx_def, pxt_def] at h
  have hsch_m : px (pt m) q = pt (px m) q := by
    have h := (ptx_eq_pxt hm).symm; rwa [ptx_def, pxt_def] at h
  rw [h_Tt_fun, h_Tx_fun, pt_eq_of_hasDerivAt (g := gTt) h_Tt_d,
    px_eq_of_hasDerivAt (g := gTx) h_Tx_d]
  dsimp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.neg_apply, Function.comp_apply]
  rw [hsch_u, hsch_m]
  simp only [divSymResidual_apply, zetaUt_apply, zetaUx_apply, zetaMx_apply,
    mfgLagrangian_apply, mfgF1_apply, mfgF2_apply, pxx_def, hF.deriv]
  ring

/-! ### Conservation-Law Half of Bessel–Hagen and Noether Theorems -/

/-- Conservation-law half of the Bessel–Hagen theorem: every `C^3` divergence symmetry of the
MFG Lagrangian yields a local conservation law `D_t[T^t - V^t] + D_x[T^x - V^x] = 0` on every
classical `C^2` solution whose graph stays inside the symmetry domain `Ω`. -/
theorem bessel_hagen_conservation_law {ε : ℝ} {H F f : ℝ → ℝ}
    {Ω : Set (ℝ × ℝ × ℝ × ℝ)} {U : Set (ℝ × ℝ)} {I_H I_f : Set ℝ}
    {X : PointGenerator} {Vt Vx : ℝ × ℝ × ℝ × ℝ → ℝ} {u m : ℝ × ℝ → ℝ}
    (hU : IsOpen U) (hΩ : IsOpen Ω) (hIH : IsOpen I_H)
    (hH : ContDiffOn ℝ 2 H I_H) (hF : ∀ m' ∈ I_f, HasDerivAt F (f m') m')
    (hdiv : IsDivergenceSymmetry ε H F Ω I_H X Vt Vx)
    (hsol : IsMfgSolution ε H f U I_H I_f u m)
    (hmap : ∀ q ∈ U, (q.1, q.2, u q, m q) ∈ Ω) :
    IsConservationLaw
      (fun r ↦ noetherTt ε H F X u m r - Vt (r.1, r.2, u r, m r))
      (fun r ↦ noetherTx ε H F X u m r - Vx (r.1, r.2, u r, m r)) U := by
  rw [isConservationLaw_iff]
  rw [isDivergenceSymmetry_iff, isSmoothGenerator_iff] at hdiv
  rw [isMfgSolution_iff] at hsol
  intro q hq
  rcases hdiv with ⟨⟨hξt, hξx, hηu, hηm⟩, hVt, hVx, hres⟩
  rcases hsol with ⟨hu, hm, hpts⟩
  rcases hpts q hq with ⟨hux, hmf, hF1, hF2⟩
  have hp : (q.1, q.2, u q, m q) ∈ Ω := hmap q hq
  have hΩn := hΩ.mem_nhds hp
  have hid := noether_identity (ε := ε)
    (hu.contDiffAt (hU.mem_nhds hq)) (hm.contDiffAt (hU.mem_nhds hq))
    (hH.contDiffAt (hIH.mem_nhds hux)) (hF (m q) hmf)
    ((hξt.contDiffAt hΩn).differentiableAt (by simp))
    ((hξx.contDiffAt hΩn).differentiableAt (by simp))
    ((hηu.contDiffAt hΩn).differentiableAt (by simp))
    ((hηm.contDiffAt hΩn).differentiableAt (by simp))
    ((hVt.contDiffAt hΩn).differentiableAt (by simp))
    ((hVx.contDiffAt hΩn).differentiableAt (by simp))
  rw [hres _ hp _ hux (pt u q) (pt m q) (px m q), hF1, hF2] at hid
  linarith

/-- Conservation-law half of Noether's theorem: every `C^3` variational symmetry of the MFG
Lagrangian yields the local conservation law `D_t[T^t] + D_x[T^x] = 0` on classical `C^2`
solutions. -/
theorem noether_conservation_law {ε : ℝ} {H F f : ℝ → ℝ}
    {Ω : Set (ℝ × ℝ × ℝ × ℝ)} {U : Set (ℝ × ℝ)} {I_H I_f : Set ℝ}
    {X : PointGenerator} {u m : ℝ × ℝ → ℝ}
    (hU : IsOpen U) (hΩ : IsOpen Ω) (hIH : IsOpen I_H)
    (hH : ContDiffOn ℝ 2 H I_H) (hF : ∀ m' ∈ I_f, HasDerivAt F (f m') m')
    (hvar : IsVariationalSymmetry ε H F Ω I_H X)
    (hsol : IsMfgSolution ε H f U I_H I_f u m)
    (hmap : ∀ q ∈ U, (q.1, q.2, u q, m q) ∈ Ω) :
    IsConservationLaw (noetherTt ε H F X u m) (noetherTx ε H F X u m) U := by
  rw [isVariationalSymmetry_iff] at hvar
  simpa [isConservationLaw_iff] using bessel_hagen_conservation_law hU hΩ hIH hH hF hvar hsol hmap

/-! ### Symmetry Half of Bessel–Hagen and Noether Theorems -/

private lemma eq_zero_of_mul_ne {a b : ℝ} (ha : a ≠ 0) (h : a * b = 0) : b = 0 :=
  (mul_eq_zero.mp h).resolve_left ha

private lemma eq_zero_of_quad_on_open {S : Set ℝ} {z₀ a b c : ℝ}
    (hS : IsOpen S) (hz₀ : z₀ ∈ S) (h : ∀ z ∈ S, a + b * z + c * z ^ 2 = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  rcases Metric.isOpen_iff.mp hS z₀ hz₀ with ⟨r, hr, hball⟩
  have hδ : 0 < r / 2 := half_pos hr
  have hz1 : z₀ + r / 2 ∈ S := hball (by
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos hδ]; linarith)
  have hz2 : z₀ - r / 2 ∈ S := hball (by
    rw [Metric.mem_ball, Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hδ]; linarith)
  have h0 := h z₀ hz₀; have h1 := h (z₀ + r / 2) hz1; have h2 := h (z₀ - r / 2) hz2
  have hc : c = 0 := eq_zero_of_mul_ne (by positivity : (2 : ℝ) * (r / 2) ^ 2 ≠ 0) (by linarith)
  subst hc
  have hb : b = 0 := eq_zero_of_mul_ne (by positivity : (2 : ℝ) * (r / 2) ≠ 0) (by linarith)
  subst hb
  exact ⟨by linarith, rfl, rfl⟩

private lemma deriv_congr_curve {Ω : Set (ℝ × ℝ × ℝ × ℝ)} {g₁ g₂ : ℝ × ℝ × ℝ × ℝ → ℝ}
    {γ : ℝ → ℝ × ℝ × ℝ × ℝ} {a : ℝ} (hΩ : IsOpen Ω) (hc : Continuous γ) (ha : γ a ∈ Ω)
    (h : ∀ q ∈ Ω, g₁ q = g₂ q) : deriv (fun s ↦ g₁ (γ s)) a = deriv (fun s ↦ g₂ (γ s)) a :=
  Filter.EventuallyEq.deriv_eq
    (Filter.eventually_of_mem (hc.continuousAt.preimage_mem_nhds (hΩ.mem_nhds ha))
      fun _ hs ↦ h _ hs)

private lemma pT_congr_on {Ω : Set (ℝ × ℝ × ℝ × ℝ)} {g₁ g₂ : ℝ × ℝ × ℝ × ℝ → ℝ}
    {p : ℝ × ℝ × ℝ × ℝ} (hΩ : IsOpen Ω) (hp : p ∈ Ω) (h : ∀ q ∈ Ω, g₁ q = g₂ q) :
    pT g₁ p = pT g₂ p := by
  rw [pT_def, pT_def]; exact deriv_congr_curve hΩ (by fun_prop) hp h

private lemma pX_congr_on {Ω : Set (ℝ × ℝ × ℝ × ℝ)} {g₁ g₂ : ℝ × ℝ × ℝ × ℝ → ℝ}
    {p : ℝ × ℝ × ℝ × ℝ} (hΩ : IsOpen Ω) (hp : p ∈ Ω) (h : ∀ q ∈ Ω, g₁ q = g₂ q) :
    pX g₁ p = pX g₂ p := by
  rw [pX_def, pX_def]; exact deriv_congr_curve hΩ (by fun_prop) hp h

private lemma pU_congr_on {Ω : Set (ℝ × ℝ × ℝ × ℝ)} {g₁ g₂ : ℝ × ℝ × ℝ × ℝ → ℝ}
    {p : ℝ × ℝ × ℝ × ℝ} (hΩ : IsOpen Ω) (hp : p ∈ Ω) (h : ∀ q ∈ Ω, g₁ q = g₂ q) :
    pU g₁ p = pU g₂ p := by
  rw [pU_def, pU_def]; exact deriv_congr_curve hΩ (by fun_prop) hp h

private lemma pM_congr_on {Ω : Set (ℝ × ℝ × ℝ × ℝ)} {g₁ g₂ : ℝ × ℝ × ℝ × ℝ → ℝ}
    {p : ℝ × ℝ × ℝ × ℝ} (hΩ : IsOpen Ω) (hp : p ∈ Ω) (h : ∀ q ∈ Ω, g₁ q = g₂ q) :
    pM g₁ p = pM g₂ p := by
  rw [pM_def, pM_def]; exact deriv_congr_curve hΩ (by fun_prop) hp h

private lemma pT_zero_on {Ω : Set (ℝ × ℝ × ℝ × ℝ)} {g : ℝ × ℝ × ℝ × ℝ → ℝ} {p : ℝ × ℝ × ℝ × ℝ}
    (hΩ : IsOpen Ω) (hp : p ∈ Ω) (h : ∀ q ∈ Ω, g q = 0) : pT g p = 0 := by
  rw [pT_congr_on hΩ hp h, pT_def]; exact deriv_const p.1 (0 : ℝ)

private lemma pX_zero_on {Ω : Set (ℝ × ℝ × ℝ × ℝ)} {g : ℝ × ℝ × ℝ × ℝ → ℝ} {p : ℝ × ℝ × ℝ × ℝ}
    (hΩ : IsOpen Ω) (hp : p ∈ Ω) (h : ∀ q ∈ Ω, g q = 0) : pX g p = 0 := by
  rw [pX_congr_on hΩ hp h, pX_def]; exact deriv_const p.2.1 (0 : ℝ)

private lemma pU_zero_on {Ω : Set (ℝ × ℝ × ℝ × ℝ)} {g : ℝ × ℝ × ℝ × ℝ → ℝ} {p : ℝ × ℝ × ℝ × ℝ}
    (hΩ : IsOpen Ω) (hp : p ∈ Ω) (h : ∀ q ∈ Ω, g q = 0) : pU g p = 0 := by
  rw [pU_congr_on hΩ hp h, pU_def]; exact deriv_const p.2.2.1 (0 : ℝ)

private lemma pM_zero_on {Ω : Set (ℝ × ℝ × ℝ × ℝ)} {g : ℝ × ℝ × ℝ × ℝ → ℝ} {p : ℝ × ℝ × ℝ × ℝ}
    (hΩ : IsOpen Ω) (hp : p ∈ Ω) (h : ∀ q ∈ Ω, g q = 0) : pM g p = 0 := by
  rw [pM_congr_on hΩ hp h, pM_def]; exact deriv_const p.2.2.2 (0 : ℝ)

private lemma pT_eq_of_hasDerivAt {g : ℝ × ℝ × ℝ × ℝ → ℝ} {p : ℝ × ℝ × ℝ × ℝ} {d : ℝ}
    (h : HasDerivAt (fun t' ↦ g (t', p.2.1, p.2.2.1, p.2.2.2)) d p.1) : pT g p = d := by
  rw [pT_def]; exact h.deriv

private lemma pX_eq_of_hasDerivAt {g : ℝ × ℝ × ℝ × ℝ → ℝ} {p : ℝ × ℝ × ℝ × ℝ} {d : ℝ}
    (h : HasDerivAt (fun x' ↦ g (p.1, x', p.2.2.1, p.2.2.2)) d p.2.1) : pX g p = d := by
  rw [pX_def]; exact h.deriv

private lemma pU_eq_of_hasDerivAt {g : ℝ × ℝ × ℝ × ℝ → ℝ} {p : ℝ × ℝ × ℝ × ℝ} {d : ℝ}
    (h : HasDerivAt (fun u' ↦ g (p.1, p.2.1, u', p.2.2.2)) d p.2.2.1) : pU g p = d := by
  rw [pU_def]; exact h.deriv

private lemma pM_eq_of_hasDerivAt {g : ℝ × ℝ × ℝ × ℝ → ℝ} {p : ℝ × ℝ × ℝ × ℝ} {d : ℝ}
    (h : HasDerivAt (fun m' ↦ g (p.1, p.2.1, p.2.2.1, m')) d p.2.2.2) : pM g p = d := by
  rw [pM_def]; exact h.deriv

private lemma hasDerivAt_pT {g : ℝ × ℝ × ℝ × ℝ → ℝ} {p : ℝ × ℝ × ℝ × ℝ}
    (hg : DifferentiableAt ℝ g p) :
    HasDerivAt (fun t' ↦ g (t', p.2.1, p.2.2.1, p.2.2.2)) (pT g p) p.1 := by
  have h1 : HasDerivAt (fun t' : ℝ ↦ (t', p.2.1, p.2.2.1, p.2.2.2)) (1, 0, 0, 0) p.1 :=
    (hasDerivAt_id p.1).prodMk ((hasDerivAt_const p.1 p.2.1).prodMk
      ((hasDerivAt_const p.1 p.2.2.1).prodMk (hasDerivAt_const p.1 p.2.2.2)))
  have h := hg.hasFDerivAt.comp_hasDerivAt p.1 h1; rwa [pT_eq_fderiv hg]

private lemma hasDerivAt_pX {g : ℝ × ℝ × ℝ × ℝ → ℝ} {p : ℝ × ℝ × ℝ × ℝ}
    (hg : DifferentiableAt ℝ g p) :
    HasDerivAt (fun x' ↦ g (p.1, x', p.2.2.1, p.2.2.2)) (pX g p) p.2.1 := by
  have h1 : HasDerivAt (fun x' : ℝ ↦ (p.1, x', p.2.2.1, p.2.2.2)) (0, 1, 0, 0) p.2.1 :=
    (hasDerivAt_const p.2.1 p.1).prodMk ((hasDerivAt_id p.2.1).prodMk
      ((hasDerivAt_const p.2.1 p.2.2.1).prodMk (hasDerivAt_const p.2.1 p.2.2.2)))
  have h := hg.hasFDerivAt.comp_hasDerivAt p.2.1 h1; rwa [pX_eq_fderiv hg]

private lemma hasDerivAt_pU {g : ℝ × ℝ × ℝ × ℝ → ℝ} {p : ℝ × ℝ × ℝ × ℝ}
    (hg : DifferentiableAt ℝ g p) :
    HasDerivAt (fun u' ↦ g (p.1, p.2.1, u', p.2.2.2)) (pU g p) p.2.2.1 := by
  have h1 : HasDerivAt (fun u' : ℝ ↦ (p.1, p.2.1, u', p.2.2.2)) (0, 0, 1, 0) p.2.2.1 :=
    (hasDerivAt_const p.2.2.1 p.1).prodMk ((hasDerivAt_const p.2.2.1 p.2.1).prodMk
      ((hasDerivAt_id p.2.2.1).prodMk (hasDerivAt_const p.2.2.1 p.2.2.2)))
  have h := hg.hasFDerivAt.comp_hasDerivAt p.2.2.1 h1; rwa [pU_eq_fderiv hg]

private lemma hasDerivAt_pM {g : ℝ × ℝ × ℝ × ℝ → ℝ} {p : ℝ × ℝ × ℝ × ℝ}
    (hg : DifferentiableAt ℝ g p) :
    HasDerivAt (fun m' ↦ g (p.1, p.2.1, p.2.2.1, m')) (pM g p) p.2.2.2 := by
  have h1 : HasDerivAt (fun m' : ℝ ↦ (p.1, p.2.1, p.2.2.1, m')) (0, 0, 0, 1) p.2.2.2 :=
    (hasDerivAt_const p.2.2.2 p.1).prodMk ((hasDerivAt_const p.2.2.2 p.2.1).prodMk
      ((hasDerivAt_const p.2.2.2 p.2.2.1).prodMk (hasDerivAt_id p.2.2.2)))
  have h := hg.hasFDerivAt.comp_hasDerivAt p.2.2.2 h1; rwa [pM_eq_fderiv hg]

private lemma diff_pT {g : ℝ × ℝ × ℝ × ℝ → ℝ} {p : ℝ × ℝ × ℝ × ℝ} (hg : ContDiffAt ℝ 2 g p) :
    DifferentiableAt ℝ (pT g) p := (contDiffAt_pT (m := 1) hg).differentiableAt (by simp)

private lemma diff_pX {g : ℝ × ℝ × ℝ × ℝ → ℝ} {p : ℝ × ℝ × ℝ × ℝ} (hg : ContDiffAt ℝ 2 g p) :
    DifferentiableAt ℝ (pX g) p := (contDiffAt_pX (m := 1) hg).differentiableAt (by simp)

private lemma diff_pU {g : ℝ × ℝ × ℝ × ℝ → ℝ} {p : ℝ × ℝ × ℝ × ℝ} (hg : ContDiffAt ℝ 2 g p) :
    DifferentiableAt ℝ (pU g) p := (contDiffAt_pU (m := 1) hg).differentiableAt (by simp)

private lemma divSym_contDiffAt2 {Ω : Set (ℝ × ℝ × ℝ × ℝ)} {X : PointGenerator}
    {Vt Vx : ℝ × ℝ × ℝ × ℝ → ℝ} {p : ℝ × ℝ × ℝ × ℝ} (hΩ : IsOpen Ω) (hp : p ∈ Ω)
    (hX : IsSmoothGenerator 3 Ω X) (hVt : ContDiffOn ℝ 3 Vt Ω) (hVx : ContDiffOn ℝ 3 Vx Ω) :
    ContDiffAt ℝ 2 X.ξt p ∧ ContDiffAt ℝ 2 X.ξx p ∧ ContDiffAt ℝ 2 X.ηu p ∧
      ContDiffAt ℝ 2 X.ηm p ∧ ContDiffAt ℝ 2 Vt p ∧ ContDiffAt ℝ 2 Vx p := by
  rw [isSmoothGenerator_iff] at hX
  have hΩn := hΩ.mem_nhds hp
  exact ⟨(hX.1.contDiffAt hΩn).of_le (by norm_num), (hX.2.1.contDiffAt hΩn).of_le (by norm_num),
    (hX.2.2.1.contDiffAt hΩn).of_le (by norm_num), (hX.2.2.2.contDiffAt hΩn).of_le (by norm_num),
    (hVt.contDiffAt hΩn).of_le (by norm_num), (hVx.contDiffAt hΩn).of_le (by norm_num)⟩

private structure DivSymFirstOrder (ε : ℝ) (Ω : Set (ℝ × ℝ × ℝ × ℝ))
    (X : PointGenerator) (Vt Vx : ℝ × ℝ × ℝ × ℝ → ℝ) : Prop where
  xit_M : ∀ q ∈ Ω, pM X.ξt q = 0
  xix_M : ∀ q ∈ Ω, pM X.ξx q = 0
  etau_M : ∀ q ∈ Ω, pM X.ηu q = 0
  xit_X : ∀ q ∈ Ω, pX X.ξt q = 0
  xit_U : ∀ q ∈ Ω, pU X.ξt q = 0
  Vt_M : ∀ q ∈ Ω, pM Vt q = 0
  Vt_U : ∀ q ∈ Ω, pU Vt q = -X.ηm q - q.2.2.2 * (pU X.ηu q + pX X.ξx q)
  etam_M : ∀ q ∈ Ω, pM X.ηm q = -(pU X.ηu q + pX X.ξx q)
  xix_U : ∀ q ∈ Ω, pU X.ξx q = 0
  xit_T : ∀ q ∈ Ω, pT X.ξt q = 2 * pX X.ξx q
  Vx_M : ∀ q ∈ Ω, pM Vx q = ε * pX X.ηu q

private lemma divSym_first_order {ε : ℝ} {H F : ℝ → ℝ}
    {Ω : Set (ℝ × ℝ × ℝ × ℝ)} {I_H : Set ℝ} {z₀ : ℝ}
    {X : PointGenerator} {Vt Vx : ℝ × ℝ × ℝ × ℝ → ℝ}
    (hΩ : IsOpen Ω) (hIH : IsOpen I_H) (hz₀ : z₀ ∈ I_H) (hε : ε ≠ 0)
    (hdiv : IsDivergenceSymmetry ε H F Ω I_H X Vt Vx) :
    DivSymFirstOrder ε Ω X Vt Vx := by
  rw [isDivergenceSymmetry_iff] at hdiv
  rcases hdiv with ⟨hX, hVt, hVx, hres⟩
  have h2ε : (2 : ℝ) * ε ≠ 0 := mul_ne_zero two_ne_zero hε
  have hm2ε : -(2 : ℝ) * ε ≠ 0 := by intro h; apply hε; linarith
  have hxit_M : ∀ q ∈ Ω, pM X.ξt q = 0 := by
    intro q hq
    let R := divSymResidual ε H F X Vt Vx q
    have hdiff : (-2 * ε) * pM X.ξt q =
        (R 1 0 z₀ 1 + R 1 0 z₀ (-1) - 2 * R 1 0 z₀ 0) -
        (R 0 0 z₀ 1 + R 0 0 z₀ (-1) - 2 * R 0 0 z₀ 0) := by
      simp only [R, divSymResidual_apply, zetaUt_apply, zetaUx_apply, zetaMx_apply,
        jetDt_apply, jetDx_apply, mfgLagrangian_apply]; ring
    simp only [R, hres q hq z₀ hz₀ 1 0 1, hres q hq z₀ hz₀ 1 0 (-1), hres q hq z₀ hz₀ 1 0 0,
      hres q hq z₀ hz₀ 0 0 1, hres q hq z₀ hz₀ 0 0 (-1), hres q hq z₀ hz₀ 0 0 0] at hdiff
    exact eq_zero_of_mul_ne hm2ε (by linarith)
  have h_etau_xix_M : ∀ q ∈ Ω, pM X.ηu q = 0 ∧ pM X.ξx q = 0 := by
    intro q hq
    have hq_poly : ∀ z ∈ I_H, (2 * ε * pM X.ηu q) + (-2 * ε * pM X.ξx q) * z + 0 * z ^ 2 = 0 := by
      intro z hz
      let R := divSymResidual ε H F X Vt Vx q
      have hdiff : (2 * ε * pM X.ηu q) + (-2 * ε * pM X.ξx q) * z + 0 * z ^ 2 =
          R 0 0 z 1 + R 0 0 z (-1) - 2 * R 0 0 z 0 := by
        simp only [R, divSymResidual_apply, zetaUt_apply, zetaUx_apply, zetaMx_apply,
          jetDt_apply, jetDx_apply, mfgLagrangian_apply]; ring
      rw [hdiff]
      simp only [R, hres q hq z hz 0 0 1, hres q hq z hz 0 0 (-1), hres q hq z hz 0 0 0]; ring
    rcases eq_zero_of_quad_on_open hIH hz₀ hq_poly with ⟨ha, hb, _⟩
    exact ⟨eq_zero_of_mul_ne h2ε (by linarith), eq_zero_of_mul_ne hm2ε (by linarith)⟩
  have hetau_M : ∀ q ∈ Ω, pM X.ηu q = 0 := fun q hq ↦ (h_etau_xix_M q hq).1
  have hxix_M : ∀ q ∈ Ω, pM X.ξx q = 0 := fun q hq ↦ (h_etau_xix_M q hq).2
  have hxit_X : ∀ q ∈ Ω, pX X.ξt q = 0 := by
    intro q hq
    let R := divSymResidual ε H F X Vt Vx q
    have hdiff : (-ε) * pX X.ξt q =
        (R 1 0 z₀ 1 - R 1 0 z₀ 0) - (R 0 0 z₀ 1 - R 0 0 z₀ 0) := by
      simp only [R, divSymResidual_apply, zetaUt_apply, zetaUx_apply, zetaMx_apply,
        jetDt_apply, jetDx_apply, mfgLagrangian_apply, hxit_M q hq, hxix_M q hq]; ring
    simp only [R, hres q hq z₀ hz₀ 1 0 1, hres q hq z₀ hz₀ 1 0 0,
      hres q hq z₀ hz₀ 0 0 1, hres q hq z₀ hz₀ 0 0 0] at hdiff
    exact eq_zero_of_mul_ne (neg_ne_zero.mpr hε) (by linarith)
  have h_Vt_xitU : ∀ q ∈ Ω, pM Vt q = 0 ∧ pU X.ξt q = 0 := by
    intro q hq
    have hq_poly : ∀ z ∈ I_H, (-pM Vt q) + 0 * z + (-ε * pU X.ξt q) * z ^ 2 = 0 := by
      intro z hz
      let R := divSymResidual ε H F X Vt Vx q
      have hdiff : (-pM Vt q) + 0 * z + (-ε * pU X.ξt q) * z ^ 2 = R 0 1 z 0 - R 0 0 z 0 := by
        simp only [R, divSymResidual_apply, zetaUt_apply, zetaUx_apply, zetaMx_apply,
          jetDt_apply, jetDx_apply, mfgLagrangian_apply,
          hxit_M q hq, hxix_M q hq, hetau_M q hq, hxit_X q hq]; ring
      rw [hdiff]; simp only [R, hres q hq z hz 0 1 0, hres q hq z hz 0 0 0, sub_self]
    rcases eq_zero_of_quad_on_open hIH hz₀ hq_poly with ⟨ha, _, hc⟩
    exact ⟨by linarith, eq_zero_of_mul_ne (neg_ne_zero.mpr hε) (by linarith)⟩
  have hVt_M : ∀ q ∈ Ω, pM Vt q = 0 := fun q hq ↦ (h_Vt_xitU q hq).1
  have hxit_U : ∀ q ∈ Ω, pU X.ξt q = 0 := fun q hq ↦ (h_Vt_xitU q hq).2
  have hVt_U : ∀ q ∈ Ω, pU Vt q = -X.ηm q - q.2.2.2 * (pU X.ηu q + pX X.ξx q) := by
    intro q hq
    let R := divSymResidual ε H F X Vt Vx q
    have hdiff : -pU Vt q - X.ηm q - q.2.2.2 * (pU X.ηu q + pX X.ξx q) =
        R 1 0 z₀ 0 - R 0 0 z₀ 0 := by
      simp only [R, divSymResidual_apply, zetaUt_apply, zetaUx_apply, zetaMx_apply,
        jetDt_apply, jetDx_apply, mfgLagrangian_apply, hxit_X q hq, hxit_U q hq]; ring
    simp only [R, hres q hq z₀ hz₀ 1 0 0, hres q hq z₀ hz₀ 0 0 0, sub_self] at hdiff
    linarith
  have hetam_M : ∀ q ∈ Ω, pM X.ηm q = -(pU X.ηu q + pX X.ξx q) := by
    intro q hq
    rcases divSym_contDiffAt2 hΩ hq hX hVt hVx with ⟨_, hξx2, hηu2, hηm2, hVt2, _⟩
    have hlhs : pM (pU Vt) q = 0 := by rw [← pU_pM_comm hVt2]; exact pU_zero_on hΩ hq hVt_M
    have hrhs_d := (hasDerivAt_pM (hηm2.differentiableAt (by simp))).neg.sub
      ((hasDerivAt_id q.2.2.2).mul ((hasDerivAt_pM (diff_pU hηu2)).add
        (hasDerivAt_pM (diff_pX hξx2))))
    have hrhs := (pM_congr_on hΩ hq hVt_U).trans
      (pM_eq_of_hasDerivAt (g := fun r ↦ -X.ηm r - r.2.2.2 * (pU X.ηu r + pX X.ξx r)) hrhs_d)
    have h1 : pM (pU X.ηu) q = 0 := by rw [← pU_pM_comm hηu2]; exact pU_zero_on hΩ hq hetau_M
    have h2 : pM (pX X.ξx) q = 0 := by rw [← pX_pM_comm hξx2]; exact pX_zero_on hΩ hq hxix_M
    dsimp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.neg_apply, id_eq] at hrhs
    rw [hlhs, h1, h2] at hrhs; linarith
  have h_mx_quad : ∀ q ∈ Ω,
      pM Vx q = ε * pX X.ηu q ∧ pT X.ξt q = 2 * pX X.ξx q ∧ pU X.ξx q = 0 := by
    intro q hq
    have hq_poly : ∀ z ∈ I_H, (-pM Vx q + ε * pX X.ηu q) +
        (ε * (pT X.ξt q - 2 * pX X.ξx q)) * z + (-ε * pU X.ξx q) * z ^ 2 = 0 := by
      intro z hz
      let R := divSymResidual ε H F X Vt Vx q
      have hdiff : (-pM Vx q + ε * pX X.ηu q) + (ε * (pT X.ξt q - 2 * pX X.ξx q)) * z +
          (-ε * pU X.ξx q) * z ^ 2 = R 0 0 z 1 - R 0 0 z 0 := by
        simp only [R, divSymResidual_apply, zetaUt_apply, zetaUx_apply, zetaMx_apply,
          jetDt_apply, jetDx_apply, mfgLagrangian_apply,
          hxix_M q hq, hetau_M q hq, hetam_M q hq]; ring
      rw [hdiff]; simp only [R, hres q hq z hz 0 0 1, hres q hq z hz 0 0 0, sub_self]
    rcases eq_zero_of_quad_on_open hIH hz₀ hq_poly with ⟨ha, hb, hc⟩
    exact ⟨by linarith, by linarith [eq_zero_of_mul_ne hε hb],
      eq_zero_of_mul_ne (neg_ne_zero.mpr hε) (by linarith)⟩
  exact ⟨hxit_M, hxix_M, hetau_M, hxit_X, hxit_U, hVt_M, hVt_U, hetam_M,
    fun q hq ↦ (h_mx_quad q hq).2.2, fun q hq ↦ (h_mx_quad q hq).2.1,
    fun q hq ↦ (h_mx_quad q hq).1⟩

private noncomputable def divSymJ0 (ε : ℝ) (H F : ℝ → ℝ) (X : PointGenerator)
    (Vt Vx : ℝ × ℝ × ℝ × ℝ → ℝ) (q : ℝ × ℝ × ℝ × ℝ) (z : ℝ) : ℝ :=
  X.ηm q * (H z - deriv F q.2.2.2) +
    (pT X.ηu q - z * pT X.ξx q) * (-q.2.2.2) +
    (pX X.ηu q + z * pU X.ηu q - z * pX X.ξx q) * (q.2.2.2 * deriv H z) +
    (pX X.ηm q + z * pU X.ηm q) * (ε * z) +
    (q.2.2.2 * H z - F q.2.2.2) * (3 * pX X.ξx q) -
    (pT Vt q + pX Vx q + z * pU Vx q)

private noncomputable def divSymJ0Ux (ε : ℝ) (H : ℝ → ℝ) (X : PointGenerator)
    (Vx : ℝ × ℝ × ℝ × ℝ → ℝ) (q : ℝ × ℝ × ℝ × ℝ) (z : ℝ) : ℝ :=
  X.ηm q * deriv H z + q.2.2.2 * pT X.ξx q +
    (pU X.ηu q + 2 * pX X.ξx q) * (q.2.2.2 * deriv H z) +
    (pX X.ηu q + z * pU X.ηu q - z * pX X.ξx q) * (q.2.2.2 * deriv (deriv H) z) +
    ε * pX X.ηm q + 2 * ε * z * pU X.ηm q - pU Vx q

private lemma divSymJ0_eq_zero {ε : ℝ} {H F : ℝ → ℝ}
    {Ω : Set (ℝ × ℝ × ℝ × ℝ)} {I_H : Set ℝ} {X : PointGenerator}
    {Vt Vx : ℝ × ℝ × ℝ × ℝ → ℝ} (h1 : DivSymFirstOrder ε Ω X Vt Vx)
    (hres : ∀ q ∈ Ω, ∀ z ∈ I_H, ∀ ut mt mx : ℝ, divSymResidual ε H F X Vt Vx q ut mt z mx = 0)
    {q : ℝ × ℝ × ℝ × ℝ} {z : ℝ} (hq : q ∈ Ω) (hz : z ∈ I_H) :
    divSymJ0 ε H F X Vt Vx q z = 0 := by
  have hdiff : divSymJ0 ε H F X Vt Vx q z = divSymResidual ε H F X Vt Vx q 0 0 z 0 := by
    simp only [divSymJ0, divSymResidual_apply, zetaUt_apply, zetaUx_apply, zetaMx_apply,
      jetDt_apply, jetDx_apply, mfgLagrangian_apply, h1.xit_T q hq, h1.xix_U q hq]; ring
  rw [hdiff, hres q hq z hz 0 0 0]

private lemma divSymJ0Ux_eq_zero {ε : ℝ} {H F : ℝ → ℝ}
    {Ω : Set (ℝ × ℝ × ℝ × ℝ)} {I_H : Set ℝ} {X : PointGenerator}
    {Vt Vx : ℝ × ℝ × ℝ × ℝ → ℝ} (hIH : IsOpen I_H) (hH : ContDiffOn ℝ 2 H I_H)
    (hJ0 : ∀ q ∈ Ω, ∀ z ∈ I_H, divSymJ0 ε H F X Vt Vx q z = 0)
    {q : ℝ × ℝ × ℝ × ℝ} {z : ℝ} (hq : q ∈ Ω) (hz : z ∈ I_H) :
    divSymJ0Ux ε H X Vx q z = 0 := by
  have hH_at : ContDiffAt ℝ 2 H z := hH.contDiffAt (hIH.mem_nhds hz)
  have hH_d : HasDerivAt H (deriv H z) z := (hH_at.differentiableAt (by simp)).hasDerivAt
  have hH'_d : HasDerivAt (deriv H) (deriv (deriv H) z) z :=
    ((contDiffAt_deriv_real (n := 1) hH_at).differentiableAt (by simp)).hasDerivAt
  have hA := (hasDerivAt_const z (X.ηm q)).mul (hH_d.sub (hasDerivAt_const z (deriv F q.2.2.2)))
  have hB := ((hasDerivAt_const z (pT X.ηu q)).sub
    ((hasDerivAt_id z).mul (hasDerivAt_const z (pT X.ξx q)))).mul (hasDerivAt_const z (-q.2.2.2))
  have hC := (((hasDerivAt_const z (pX X.ηu q)).add
    ((hasDerivAt_id z).mul (hasDerivAt_const z (pU X.ηu q)))).sub
    ((hasDerivAt_id z).mul (hasDerivAt_const z (pX X.ξx q)))).mul
    ((hasDerivAt_const z q.2.2.2).mul hH'_d)
  have hD := ((hasDerivAt_const z (pX X.ηm q)).add
    ((hasDerivAt_id z).mul (hasDerivAt_const z (pU X.ηm q)))).mul
    ((hasDerivAt_const z ε).mul (hasDerivAt_id z))
  have hE := (((hasDerivAt_const z q.2.2.2).mul hH_d).sub
    (hasDerivAt_const z (F q.2.2.2))).mul (hasDerivAt_const z (3 * pX X.ξx q))
  have hG := ((hasDerivAt_const z (pT Vt q)).add (hasDerivAt_const z (pX Vx q))).add
    ((hasDerivAt_id z).mul (hasDerivAt_const z (pU Vx q)))
  have hd := ((((hA.add hB).add hC).add hD).add hE).sub hG
  have hev : (fun z' ↦ divSymJ0 ε H F X Vt Vx q z') =ᶠ[nhds z] fun _ ↦ 0 :=
    Filter.eventually_of_mem (hIH.mem_nhds hz) fun z' hz' ↦ hJ0 q hq z' hz'
  have hzero : _ = (0 : ℝ) := hd.deriv.symm.trans (hev.deriv_eq.trans (deriv_const z (0 : ℝ)))
  dsimp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, id_eq] at hzero
  dsimp only [divSymJ0Ux]; linarith

private structure DivSymSecondOrder (ε : ℝ) (X : PointGenerator)
    (Vt Vx : ℝ × ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ × ℝ) : Prop where
  xit_XX : pX (pX X.ξt) p = 0
  xit_XU : pX (pU X.ξt) p = 0
  xit_XM : pX (pM X.ξt) p = 0
  xit_UU : pU (pU X.ξt) p = 0
  xit_UM : pU (pM X.ξt) p = 0
  xit_MM : pM (pM X.ξt) p = 0
  xix_XX : pX (pX X.ξx) p = 0
  xix_XU : pX (pU X.ξx) p = 0
  xix_XM : pX (pM X.ξx) p = 0
  xix_UU : pU (pU X.ξx) p = 0
  xix_UM : pU (pM X.ξx) p = 0
  xix_MM : pM (pM X.ξx) p = 0
  xix_TU : pU (pT X.ξx) p = 0
  xix_TM : pM (pT X.ξx) p = 0
  etau_TM : pM (pT X.ηu) p = 0
  etau_XM : pX (pM X.ηu) p = 0
  etau_UM : pU (pM X.ηu) p = 0
  etau_MM : pM (pM X.ηu) p = 0
  Vt_TM : pM (pT Vt) p = 0
  etam_XM : pX (pM X.ηm) p = -pX (pU X.ηu) p
  etam_UM : pU (pM X.ηm) p = -pU (pU X.ηu) p
  etam_MM : pM (pM X.ηm) p = 0
  Vx_XM : pM (pX Vx) p = ε * pX (pX X.ηu) p
  Vx_UM : pM (pU Vx) p = ε * pX (pU X.ηu) p
  Vt_TU : pU (pT Vt) p = -pT X.ηm p - p.2.2.2 * (pU (pT X.ηu) p + pX (pT X.ξx) p)

private lemma divSym_second_order {ε : ℝ} {Ω : Set (ℝ × ℝ × ℝ × ℝ)}
    {X : PointGenerator} {Vt Vx : ℝ × ℝ × ℝ × ℝ → ℝ} {p : ℝ × ℝ × ℝ × ℝ}
    (hΩ : IsOpen Ω) (hp : p ∈ Ω)
    (hξt2 : ContDiffAt ℝ 2 X.ξt p) (hξx2 : ContDiffAt ℝ 2 X.ξx p)
    (hηu2 : ContDiffAt ℝ 2 X.ηu p) (hηm2 : ContDiffAt ℝ 2 X.ηm p)
    (hVt2 : ContDiffAt ℝ 2 Vt p) (hVx2 : ContDiffAt ℝ 2 Vx p)
    (h1 : DivSymFirstOrder ε Ω X Vt Vx) :
    DivSymSecondOrder ε X Vt Vx p := by
  have hxix_XX : pX (pX X.ξx) p = 0 := by
    have hT : pX (pT X.ξt) p = 0 := by rw [← pT_pX_comm hξt2]; exact pT_zero_on hΩ hp h1.xit_X
    have h2 := (pX_congr_on hΩ hp h1.xit_T).trans
      (pX_eq_of_hasDerivAt (g := fun q ↦ 2 * pX X.ξx q)
        ((hasDerivAt_const p.2.1 (2 : ℝ)).mul (hasDerivAt_pX (diff_pX hξx2))))
    linarith
  have hxix_XU : pX (pU X.ξx) p = 0 := pX_zero_on hΩ hp h1.xix_U
  have hxix_XM : pX (pM X.ξx) p = 0 := pX_zero_on hΩ hp h1.xix_M
  have hetau_UM : pU (pM X.ηu) p = 0 := pU_zero_on hΩ hp h1.etau_M
  have hetam_XM : pX (pM X.ηm) p = -pX (pU X.ηu) p := by
    have h := (pX_congr_on hΩ hp h1.etam_M).trans
      (pX_eq_of_hasDerivAt (g := fun q ↦ -(pU X.ηu q + pX X.ξx q))
        (((hasDerivAt_pX (diff_pU hηu2)).add (hasDerivAt_pX (diff_pX hξx2))).neg))
    rw [h, hxix_XX, add_zero]
  have hetam_UM : pU (pM X.ηm) p = -pU (pU X.ηu) p := by
    have h := (pU_congr_on hΩ hp h1.etam_M).trans
      (pU_eq_of_hasDerivAt (g := fun q ↦ -(pU X.ηu q + pX X.ξx q))
        (((hasDerivAt_pU (diff_pU hηu2)).add (hasDerivAt_pU (diff_pX hξx2))).neg))
    rw [h, ← pX_pU_comm hξx2, hxix_XU, add_zero]
  have hetam_MM : pM (pM X.ηm) p = 0 := by
    have h := (pM_congr_on hΩ hp h1.etam_M).trans
      (pM_eq_of_hasDerivAt (g := fun q ↦ -(pU X.ηu q + pX X.ξx q))
        (((hasDerivAt_pM (diff_pU hηu2)).add (hasDerivAt_pM (diff_pX hξx2))).neg))
    rw [h, ← pU_pM_comm hηu2, hetau_UM, ← pX_pM_comm hξx2, hxix_XM]; ring
  have hVx_XM : pM (pX Vx) p = ε * pX (pX X.ηu) p := by
    have h := (pX_congr_on hΩ hp h1.Vx_M).trans
      (pX_eq_of_hasDerivAt (g := fun q ↦ ε * pX X.ηu q)
        ((hasDerivAt_const p.2.1 ε).mul (hasDerivAt_pX (diff_pX hηu2))))
    rw [← pX_pM_comm hVx2, h]; ring
  have hVx_UM : pM (pU Vx) p = ε * pX (pU X.ηu) p := by
    have h := (pU_congr_on hΩ hp h1.Vx_M).trans
      (pU_eq_of_hasDerivAt (g := fun q ↦ ε * pX X.ηu q)
        ((hasDerivAt_const p.2.2.1 ε).mul (hasDerivAt_pU (diff_pX hηu2))))
    rw [← pU_pM_comm hVx2, h, ← pX_pU_comm hηu2]; ring
  have hVt_TU : pU (pT Vt) p = -pT X.ηm p - p.2.2.2 * (pU (pT X.ηu) p + pX (pT X.ξx) p) := by
    have hd := (hasDerivAt_pT (hηm2.differentiableAt (by simp))).neg.sub
      ((hasDerivAt_const p.1 p.2.2.2).mul
        ((hasDerivAt_pT (diff_pU hηu2)).add (hasDerivAt_pT (diff_pX hξx2))))
    have h := (pT_congr_on hΩ hp h1.Vt_U).trans
      (pT_eq_of_hasDerivAt (g := fun q ↦ -X.ηm q - q.2.2.2 * (pU X.ηu q + pX X.ξx q)) hd)
    rw [← pT_pU_comm hVt2, h, pT_pU_comm hηu2, pT_pX_comm hξx2]
    dsimp only [Pi.add_apply]; ring
  exact {
    xit_XX := pX_zero_on hΩ hp h1.xit_X, xit_XU := pX_zero_on hΩ hp h1.xit_U
    xit_XM := pX_zero_on hΩ hp h1.xit_M, xit_UU := pU_zero_on hΩ hp h1.xit_U
    xit_UM := pU_zero_on hΩ hp h1.xit_M, xit_MM := pM_zero_on hΩ hp h1.xit_M
    xix_XX := hxix_XX, xix_XU := hxix_XU, xix_XM := hxix_XM
    xix_UU := pU_zero_on hΩ hp h1.xix_U, xix_UM := pU_zero_on hΩ hp h1.xix_M
    xix_MM := pM_zero_on hΩ hp h1.xix_M
    xix_TU := by rw [← pT_pU_comm hξx2]; exact pT_zero_on hΩ hp h1.xix_U
    xix_TM := by rw [← pT_pM_comm hξx2]; exact pT_zero_on hΩ hp h1.xix_M
    etau_TM := by rw [← pT_pM_comm hηu2]; exact pT_zero_on hΩ hp h1.etau_M
    etau_XM := pX_zero_on hΩ hp h1.etau_M, etau_UM := hetau_UM
    etau_MM := pM_zero_on hΩ hp h1.etau_M
    Vt_TM := by rw [← pT_pM_comm hVt2]; exact pT_zero_on hΩ hp h1.Vt_M
    etam_XM := hetam_XM, etam_UM := hetam_UM, etam_MM := hetam_MM
    Vx_XM := hVx_XM, Vx_UM := hVx_UM, Vt_TU := hVt_TU }

private lemma divSymJ0_pM_eq_zero {ε : ℝ} {H F f : ℝ → ℝ}
    {Ω : Set (ℝ × ℝ × ℝ × ℝ)} {I_f : Set ℝ}
    {X : PointGenerator} {Vt Vx : ℝ × ℝ × ℝ × ℝ → ℝ} {p : ℝ × ℝ × ℝ × ℝ} {z : ℝ}
    (hΩ : IsOpen Ω) (hIf : IsOpen I_f) (hp : p ∈ Ω) (hmf : p.2.2.2 ∈ I_f)
    (hξx2 : ContDiffAt ℝ 2 X.ξx p) (hηu2 : ContDiffAt ℝ 2 X.ηu p)
    (hηm2 : ContDiffAt ℝ 2 X.ηm p) (hVt2 : ContDiffAt ℝ 2 Vt p) (hVx2 : ContDiffAt ℝ 2 Vx p)
    (hF : ContDiffOn ℝ 2 F I_f) (hFf : ∀ m' ∈ I_f, deriv F m' = f m')
    (h1 : DivSymFirstOrder ε Ω X Vt Vx) (h2 : DivSymSecondOrder ε X Vt Vx p)
    (hJ0 : ∀ q ∈ Ω, divSymJ0 ε H F X Vt Vx q z = 0) :
    -H z * pU X.ηu p + 2 * H z * pX X.ξx p +
      deriv H z * (pX X.ηu p + z * pU X.ηu p - z * pX X.ξx p) -
      ε * (pU (pU X.ηu) p * z ^ 2 + 2 * pX (pU X.ηu) p * z + pX (pX X.ηu) p) -
      X.ηm p * deriv f p.2.2.2 - pT X.ηu p +
      (pU X.ηu p - 2 * pX X.ξx p) * f p.2.2.2 + z * pT X.ξx p = 0 := by
  have hF2 : ContDiffAt ℝ 2 F p.2.2.2 := hF.contDiffAt (hIf.mem_nhds hmf)
  have hF_d : HasDerivAt F (f p.2.2.2) p.2.2.2 := by
    rw [← hFf p.2.2.2 hmf]; exact (hF2.differentiableAt (by simp)).hasDerivAt
  have hF'_d : HasDerivAt (deriv F) (deriv f p.2.2.2) p.2.2.2 := by
    have hev : deriv F =ᶠ[nhds p.2.2.2] f := Filter.eventually_of_mem (hIf.mem_nhds hmf) hFf
    rw [← hev.deriv_eq]
    exact ((contDiffAt_deriv_real (n := 1) hF2).differentiableAt (by simp)).hasDerivAt
  have hA := (hasDerivAt_pM (hηm2.differentiableAt (by simp))).mul
    ((hasDerivAt_const p.2.2.2 (H z)).sub hF'_d)
  have hB := ((hasDerivAt_pM (diff_pT hηu2)).sub
    ((hasDerivAt_const p.2.2.2 z).mul (hasDerivAt_pM (diff_pT hξx2)))).mul
    (hasDerivAt_id p.2.2.2).neg
  have hC := (((hasDerivAt_pM (diff_pX hηu2)).add
    ((hasDerivAt_const p.2.2.2 z).mul (hasDerivAt_pM (diff_pU hηu2)))).sub
    ((hasDerivAt_const p.2.2.2 z).mul (hasDerivAt_pM (diff_pX hξx2)))).mul
    ((hasDerivAt_id p.2.2.2).mul (hasDerivAt_const p.2.2.2 (deriv H z)))
  have hD := ((hasDerivAt_pM (diff_pX hηm2)).add
    ((hasDerivAt_const p.2.2.2 z).mul (hasDerivAt_pM (diff_pU hηm2)))).mul
    (hasDerivAt_const p.2.2.2 (ε * z))
  have hE := (((hasDerivAt_id p.2.2.2).mul (hasDerivAt_const p.2.2.2 (H z))).sub hF_d).mul
    ((hasDerivAt_const p.2.2.2 (3 : ℝ)).mul (hasDerivAt_pM (diff_pX hξx2)))
  have hG := ((hasDerivAt_pM (diff_pT hVt2)).add (hasDerivAt_pM (diff_pX hVx2))).add
    ((hasDerivAt_const p.2.2.2 z).mul (hasDerivAt_pM (diff_pU hVx2)))
  have hzero := (pM_eq_of_hasDerivAt (g := fun q ↦ divSymJ0 ε H F X Vt Vx q z)
    (((((hA.add hB).add hC).add hD).add hE).sub hG)).symm.trans (pM_zero_on hΩ hp hJ0)
  dsimp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.neg_apply, id_eq] at hzero
  have h_etauXM : pM (pX X.ηu) p = 0 := by rw [← pX_pM_comm hηu2, h2.etau_XM]
  have h_etauUM : pM (pU X.ηu) p = 0 := by rw [← pU_pM_comm hηu2, h2.etau_UM]
  have h_xixXM : pM (pX X.ξx) p = 0 := by rw [← pX_pM_comm hξx2, h2.xix_XM]
  have h_etamXM : pM (pX X.ηm) p = -pX (pU X.ηu) p := by rw [← pX_pM_comm hηm2, h2.etam_XM]
  have h_etamUM : pM (pU X.ηm) p = -pU (pU X.ηu) p := by rw [← pU_pM_comm hηm2, h2.etam_UM]
  rw [h1.etam_M p hp, h2.etau_TM, h2.xix_TM, h_etauXM, h_etauUM, h_xixXM,
    h_etamXM, h_etamUM, h2.Vt_TM, h2.Vx_XM, h2.Vx_UM, hFf p.2.2.2 hmf] at hzero
  linarith

private lemma divSymJ0Ux_hasDerivAt_curve {ε z a : ℝ} {H : ℝ → ℝ} {X : PointGenerator}
    {Vx : ℝ × ℝ × ℝ × ℝ → ℝ} {γ : ℝ → ℝ × ℝ × ℝ × ℝ} {p : ℝ × ℝ × ℝ × ℝ}
    {d_ηm d_ξxT d_ηuU d_ξxX d_ηuX d_ηmX d_ηmU d_VxU : ℝ}
    (hm : ∀ s, (γ s).2.2.2 = p.2.2.2)
    (h_ηm : HasDerivAt (fun s ↦ X.ηm (γ s)) d_ηm a)
    (h_ξxT : HasDerivAt (fun s ↦ pT X.ξx (γ s)) d_ξxT a)
    (h_ηuU : HasDerivAt (fun s ↦ pU X.ηu (γ s)) d_ηuU a)
    (h_ξxX : HasDerivAt (fun s ↦ pX X.ξx (γ s)) d_ξxX a)
    (h_ηuX : HasDerivAt (fun s ↦ pX X.ηu (γ s)) d_ηuX a)
    (h_ηmX : HasDerivAt (fun s ↦ pX X.ηm (γ s)) d_ηmX a)
    (h_ηmU : HasDerivAt (fun s ↦ pU X.ηm (γ s)) d_ηmU a)
    (h_VxU : HasDerivAt (fun s ↦ pU Vx (γ s)) d_VxU a) :
    HasDerivAt (fun s ↦ divSymJ0Ux ε H X Vx (γ s) z)
      (d_ηm * deriv H z + p.2.2.2 * d_ξxT +
        (d_ηuU + 2 * d_ξxX) * (p.2.2.2 * deriv H z) +
        (d_ηuX + z * d_ηuU - z * d_ξxX) * (p.2.2.2 * deriv (deriv H) z) +
        ε * d_ηmX + 2 * ε * z * d_ηmU - d_VxU) a := by
  have h1 := (h_ηm.mul (hasDerivAt_const a (deriv H z))).add
    ((hasDerivAt_const a p.2.2.2).mul h_ξxT)
  have h2 := (h_ηuU.add ((hasDerivAt_const a (2 : ℝ)).mul h_ξxX)).mul
    (hasDerivAt_const a (p.2.2.2 * deriv H z))
  have h3 := ((h_ηuX.add ((hasDerivAt_const a z).mul h_ηuU)).sub
    ((hasDerivAt_const a z).mul h_ξxX)).mul (hasDerivAt_const a (p.2.2.2 * deriv (deriv H) z))
  have h4 := (hasDerivAt_const a ε).mul h_ηmX
  have h5 := (hasDerivAt_const a (2 * ε * z)).mul h_ηmU
  have hd := ((((h1.add h2).add h3).add h4).add h5).sub h_VxU
  have hfun : (fun s ↦ divSymJ0Ux ε H X Vx (γ s) z) =
      (((((fun s ↦ X.ηm (γ s)) * (fun _ ↦ deriv H z) +
          (fun _ ↦ p.2.2.2) * (fun s ↦ pT X.ξx (γ s))) +
        ((fun s ↦ pU X.ηu (γ s)) + (fun _ ↦ (2 : ℝ)) * (fun s ↦ pX X.ξx (γ s))) *
          (fun _ ↦ p.2.2.2 * deriv H z)) +
        (((fun s ↦ pX X.ηu (γ s)) + (fun _ ↦ z) * (fun s ↦ pU X.ηu (γ s))) -
          (fun _ ↦ z) * (fun s ↦ pX X.ξx (γ s))) * (fun _ ↦ p.2.2.2 * deriv (deriv H) z)) +
        (fun _ ↦ ε) * (fun s ↦ pX X.ηm (γ s)) +
        (fun _ ↦ 2 * ε * z) * (fun s ↦ pU X.ηm (γ s))) - (fun s ↦ pU Vx (γ s)) := by
    funext s; simp only [divSymJ0Ux, hm s, Pi.add_apply, Pi.sub_apply, Pi.mul_apply]
  rw [hfun]
  exact hd.congr_deriv (by dsimp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply]; ring)

private lemma divSymJ0_comb_eq_zero {ε : ℝ} {H F f : ℝ → ℝ}
    {Ω : Set (ℝ × ℝ × ℝ × ℝ)} {I_f : Set ℝ}
    {X : PointGenerator} {Vt Vx : ℝ × ℝ × ℝ × ℝ → ℝ} {p : ℝ × ℝ × ℝ × ℝ} {z : ℝ}
    (hΩ : IsOpen Ω) (hp : p ∈ Ω) (hmf : p.2.2.2 ∈ I_f)
    (hξx2 : ContDiffAt ℝ 2 X.ξx p) (hηu2 : ContDiffAt ℝ 2 X.ηu p)
    (hηm2 : ContDiffAt ℝ 2 X.ηm p) (hVt2 : ContDiffAt ℝ 2 Vt p) (hVx2 : ContDiffAt ℝ 2 Vx p)
    (hFf : ∀ m' ∈ I_f, deriv F m' = f m') (h2 : DivSymSecondOrder ε X Vt Vx p)
    (hJ0 : ∀ q ∈ Ω, divSymJ0 ε H F X Vt Vx q z = 0)
    (hJ0ux : ∀ q ∈ Ω, divSymJ0Ux ε H X Vx q z = 0) :
    H z * pU X.ηm p - deriv H z * (pX X.ηm p + z * pU X.ηm p) -
      deriv (deriv H) z * p.2.2.2 *
        (pX (pX X.ηu) p + 2 * z * pX (pU X.ηu) p + z ^ 2 * pU (pU X.ηu) p) -
      ε * (pX (pX X.ηm) p + 2 * z * pX (pU X.ηm) p + z ^ 2 * pU (pU X.ηm) p) +
      pT X.ηm p - pU X.ηm p * f p.2.2.2 = 0 := by
  have hU1 := (hasDerivAt_pU (hηm2.differentiableAt (by simp))).mul
    (hasDerivAt_const p.2.2.1 (H z - deriv F p.2.2.2))
  have hU2 := ((hasDerivAt_pU (diff_pT hηu2)).sub
    ((hasDerivAt_const p.2.2.1 z).mul (hasDerivAt_pU (diff_pT hξx2)))).mul
    (hasDerivAt_const p.2.2.1 (-p.2.2.2))
  have hU3 := (((hasDerivAt_pU (diff_pX hηu2)).add
    ((hasDerivAt_const p.2.2.1 z).mul (hasDerivAt_pU (diff_pU hηu2)))).sub
    ((hasDerivAt_const p.2.2.1 z).mul (hasDerivAt_pU (diff_pX hξx2)))).mul
    (hasDerivAt_const p.2.2.1 (p.2.2.2 * deriv H z))
  have hU4 := ((hasDerivAt_pU (diff_pX hηm2)).add
    ((hasDerivAt_const p.2.2.1 z).mul (hasDerivAt_pU (diff_pU hηm2)))).mul
    (hasDerivAt_const p.2.2.1 (ε * z))
  have hU5 := (hasDerivAt_const p.2.2.1 (p.2.2.2 * H z - F p.2.2.2)).mul
    ((hasDerivAt_const p.2.2.1 (3 : ℝ)).mul (hasDerivAt_pU (diff_pX hξx2)))
  have hU6 := ((hasDerivAt_pU (diff_pT hVt2)).add (hasDerivAt_pU (diff_pX hVx2))).add
    ((hasDerivAt_const p.2.2.1 z).mul (hasDerivAt_pU (diff_pU hVx2)))
  have hJ0U := (pU_eq_of_hasDerivAt (g := fun q ↦ divSymJ0 ε H F X Vt Vx q z)
    (((((hU1.add hU2).add hU3).add hU4).add hU5).sub hU6)).symm.trans (pU_zero_on hΩ hp hJ0)
  have hJ0uxX := (pX_eq_of_hasDerivAt (g := fun q ↦ divSymJ0Ux ε H X Vx q z)
    (divSymJ0Ux_hasDerivAt_curve (p := p) (fun _ ↦ rfl)
      (hasDerivAt_pX (hηm2.differentiableAt (by simp))) (hasDerivAt_pX (diff_pT hξx2))
      (hasDerivAt_pX (diff_pU hηu2)) (hasDerivAt_pX (diff_pX hξx2))
      (hasDerivAt_pX (diff_pX hηu2)) (hasDerivAt_pX (diff_pX hηm2))
      (hasDerivAt_pX (diff_pU hηm2)) (hasDerivAt_pX (diff_pU hVx2)))).symm.trans
    (pX_zero_on hΩ hp hJ0ux)
  have hJ0uxU := (pU_eq_of_hasDerivAt (g := fun q ↦ divSymJ0Ux ε H X Vx q z)
    (divSymJ0Ux_hasDerivAt_curve (p := p) (fun _ ↦ rfl)
      (hasDerivAt_pU (hηm2.differentiableAt (by simp))) (hasDerivAt_pU (diff_pT hξx2))
      (hasDerivAt_pU (diff_pU hηu2)) (hasDerivAt_pU (diff_pX hξx2))
      (hasDerivAt_pU (diff_pX hηu2)) (hasDerivAt_pU (diff_pX hηm2))
      (hasDerivAt_pU (diff_pU hηm2)) (hasDerivAt_pU (diff_pU hVx2)))).symm.trans
    (pU_zero_on hΩ hp hJ0ux)
  dsimp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply] at hJ0U
  have hxix_UX : pU (pX X.ξx) p = 0 := by rw [← pX_pU_comm hξx2, h2.xix_XU]
  have hVx_UX : pU (pX Vx) p = pX (pU Vx) p := (pX_pU_comm hVx2).symm
  have hηu_UX : pU (pX X.ηu) p = pX (pU X.ηu) p := (pX_pU_comm hηu2).symm
  have hηm_UX : pU (pX X.ηm) p = pX (pU X.ηm) p := (pX_pU_comm hηm2).symm
  simp only [h2.xix_TU, h2.xix_XX, hxix_UX, h2.Vt_TU, hVx_UX, hηu_UX, hηm_UX, hFf p.2.2.2 hmf]
    at hJ0U hJ0uxX hJ0uxU
  linear_combination hJ0U - hJ0uxX - z * hJ0uxU

/-- Symmetry half of the Bessel–Hagen theorem: every `C^3` divergence symmetry of the 1D MFG
Lagrangian with `ε ≠ 0` is an infinitesimal Lie point symmetry of the Euler–Lagrange MFG PDE
system. -/
theorem bessel_hagen_isLieSymmetry {ε : ℝ} {H F f : ℝ → ℝ}
    {Ω : Set (ℝ × ℝ × ℝ × ℝ)} {I_H I_f : Set ℝ} {X : PointGenerator}
    {Vt Vx : ℝ × ℝ × ℝ × ℝ → ℝ}
    (hΩ : IsOpen Ω) (hIH : IsOpen I_H) (hIf : IsOpen I_f)
    (hΩm : ∀ p ∈ Ω, p.2.2.2 ∈ I_f) (hε : ε ≠ 0)
    (hH : ContDiffOn ℝ 3 H I_H) (hF : ContDiffOn ℝ 2 F I_f)
    (hFf : ∀ m' ∈ I_f, deriv F m' = f m')
    (hdiv : IsDivergenceSymmetry ε H F Ω I_H X Vt Vx) :
    IsLieSymmetry ε H f Ω I_H X := by
  have hdiv_raw := hdiv
  rw [isDivergenceSymmetry_iff] at hdiv_raw
  rcases hdiv_raw with ⟨hX, hVt, hVx, hres⟩
  rw [isLieSymmetry_iff]
  refine ⟨hX, ?_⟩
  intro p hp ux hux ut mt mx utx mtx
  rcases divSym_contDiffAt2 hΩ hp hX hVt hVx with ⟨hξt2, hξx2, hηu2, hηm2, hVt2, hVx2⟩
  have h1 := divSym_first_order hΩ hIH hux hε hdiv
  have h2 := divSym_second_order hΩ hp hξt2 hξx2 hηu2 hηm2 hVt2 hVx2 h1
  have hJ0 : ∀ q ∈ Ω, ∀ z ∈ I_H, divSymJ0 ε H F X Vt Vx q z = 0 :=
    fun q hq z hz ↦ divSymJ0_eq_zero h1 hres hq hz
  have hJ0ux : ∀ q ∈ Ω, ∀ z ∈ I_H, divSymJ0Ux ε H X Vx q z = 0 :=
    fun q hq z hz ↦ divSymJ0Ux_eq_zero hIH (hH.of_le (by norm_num)) hJ0 hq hz
  have hJ0M_all : ∀ z ∈ I_H,
      -H z * pU X.ηu p + 2 * H z * pX X.ξx p +
        deriv H z * (pX X.ηu p + z * pU X.ηu p - z * pX X.ξx p) -
        ε * (pU (pU X.ηu) p * z ^ 2 + 2 * pX (pU X.ηu) p * z + pX (pX X.ηu) p) -
        X.ηm p * deriv f p.2.2.2 - pT X.ηu p +
        (pU X.ηu p - 2 * pX X.ξx p) * f p.2.2.2 + z * pT X.ξx p = 0 :=
    fun z hz ↦ divSymJ0_pM_eq_zero hΩ hIf hp (hΩm p hp) hξx2 hηu2 hηm2 hVt2 hVx2
      hF hFf h1 h2 (fun q hq ↦ hJ0 q hq z hz)
  have hJ0M := hJ0M_all ux hux
  have hE1 : detE1 ε H f X p ut mt ux mx utx = 0 := by
    simp only [detE1_apply, zetaUt_apply, zetaUx_apply, zetaUxx_apply, jetDt_apply, jetDx_apply,
      jetDxx_apply, mfgUxxSubst_apply,
      h1.xit_X p hp, h1.xit_U p hp, h1.xit_M p hp, h1.xix_U p hp, h1.xix_M p hp,
      h1.etau_M p hp, h1.xit_T p hp, h2.xit_XX, h2.xit_XU, h2.xit_XM, h2.xit_UU,
      h2.xit_UM, h2.xit_MM, h2.xix_XX, h2.xix_XU, h2.xix_XM, h2.xix_UU, h2.xix_UM,
      h2.xix_MM, h2.etau_XM, h2.etau_UM, h2.etau_MM]
    field_simp [hε]; linear_combination hJ0M
  have hH_at : ContDiffAt ℝ 3 H ux := hH.contDiffAt (hIH.mem_nhds hux)
  have hH_d : HasDerivAt H (deriv H ux) ux := (hH_at.differentiableAt (by simp)).hasDerivAt
  have hH'_at : ContDiffAt ℝ 2 (deriv H) ux := contDiffAt_deriv_real (n := 2) hH_at
  have hH'_d : HasDerivAt (deriv H) (deriv (deriv H) ux) ux :=
    (hH'_at.differentiableAt (by simp)).hasDerivAt
  have hH''_d : HasDerivAt (deriv (deriv H)) (deriv (deriv (deriv H)) ux) ux :=
    ((contDiffAt_deriv_real (n := 1) hH'_at).differentiableAt (by simp)).hasDerivAt
  have hJ0Mux :
      deriv H ux * pX X.ξx p +
        deriv (deriv H) ux * (pX X.ηu p + ux * pU X.ηu p - ux * pX X.ξx p) -
        2 * ε * (pU (pU X.ηu) p * ux + pX (pU X.ηu) p) + pT X.ξx p = 0 := by
    have hA := hH_d.neg.mul (hasDerivAt_const ux (pU X.ηu p))
    have hB := ((hasDerivAt_const ux (2 : ℝ)).mul hH_d).mul (hasDerivAt_const ux (pX X.ξx p))
    have hC := hH'_d.mul (((hasDerivAt_const ux (pX X.ηu p)).add
      ((hasDerivAt_id ux).mul (hasDerivAt_const ux (pU X.ηu p)))).sub
      ((hasDerivAt_id ux).mul (hasDerivAt_const ux (pX X.ξx p))))
    have hD := (hasDerivAt_const ux ε).mul
      ((((hasDerivAt_const ux (pU (pU X.ηu) p)).mul ((hasDerivAt_id ux).pow 2)).add
        ((hasDerivAt_const ux (2 * pX (pU X.ηu) p)).mul (hasDerivAt_id ux))).add
        (hasDerivAt_const ux (pX (pX X.ηu) p)))
    have hd := (((((hA.add hB).add hC).sub hD).sub
      (hasDerivAt_const ux (X.ηm p * deriv f p.2.2.2))).sub
      (hasDerivAt_const ux (pT X.ηu p))).add
      ((hasDerivAt_const ux ((pU X.ηu p - 2 * pX X.ξx p) * f p.2.2.2)).add
        ((hasDerivAt_id ux).mul (hasDerivAt_const ux (pT X.ξx p))))
    have hev : (fun z ↦
        -H z * pU X.ηu p + 2 * H z * pX X.ξx p +
          deriv H z * (pX X.ηu p + z * pU X.ηu p - z * pX X.ξx p) -
          ε * (pU (pU X.ηu) p * z ^ 2 + 2 * pX (pU X.ηu) p * z + pX (pX X.ηu) p) -
          X.ηm p * deriv f p.2.2.2 - pT X.ηu p +
          ((pU X.ηu p - 2 * pX X.ξx p) * f p.2.2.2 + z * pT X.ξx p)) =ᶠ[nhds ux] fun _ ↦ 0 :=
      Filter.eventually_of_mem (hIH.mem_nhds hux) fun z hz ↦ by linarith [hJ0M_all z hz]
    have hzero : _ = (0 : ℝ) := hd.deriv.symm.trans (hev.deriv_eq.trans (deriv_const ux (0 : ℝ)))
    dsimp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.neg_apply, Pi.pow_apply, id_eq]
      at hzero
    norm_num at hzero; linarith
  have hJ0uxux :
      deriv (deriv H) ux * (X.ηm p + p.2.2.2 * (2 * pU X.ηu p + pX X.ξx p)) +
        deriv (deriv (deriv H)) ux * p.2.2.2 *
          (pX X.ηu p + ux * pU X.ηu p - ux * pX X.ξx p) +
        2 * ε * pU X.ηm p = 0 := by
    have hd := (((((((hasDerivAt_const ux (X.ηm p)).mul hH'_d).add
      (hasDerivAt_const ux (p.2.2.2 * pT X.ξx p))).add
      ((hasDerivAt_const ux (pU X.ηu p + 2 * pX X.ξx p)).mul
        ((hasDerivAt_const ux p.2.2.2).mul hH'_d))).add
      ((((hasDerivAt_const ux (pX X.ηu p)).add
        ((hasDerivAt_id ux).mul (hasDerivAt_const ux (pU X.ηu p)))).sub
        ((hasDerivAt_id ux).mul (hasDerivAt_const ux (pX X.ξx p)))).mul
        ((hasDerivAt_const ux p.2.2.2).mul hH''_d))).add
      (hasDerivAt_const ux (ε * pX X.ηm p))).add
      (((hasDerivAt_const ux (2 * ε)).mul (hasDerivAt_id ux)).mul
        (hasDerivAt_const ux (pU X.ηm p)))).sub
      (hasDerivAt_const ux (pU Vx p))
    have hev : (fun z ↦ divSymJ0Ux ε H X Vx p z) =ᶠ[nhds ux] fun _ ↦ 0 :=
      Filter.eventually_of_mem (hIH.mem_nhds hux) fun z hz ↦ hJ0ux p hp z hz
    have hzero : _ = (0 : ℝ) := hd.deriv.symm.trans (hev.deriv_eq.trans (deriv_const ux (0 : ℝ)))
    dsimp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, id_eq] at hzero
    linarith
  have hcomb := divSymJ0_comb_eq_zero hΩ hp (hΩm p hp) hξx2 hηu2 hηm2 hVt2 hVx2 hFf h2
    (fun q hq ↦ hJ0 q hq ux hux) (fun q hq ↦ hJ0ux q hq ux hux)
  have hE2 : detE2 ε H f X p ut mt ux mx utx mtx = 0 := by
    simp only [detE2_apply, zetaMt_apply, zetaMxx_apply, zetaMx_apply, zetaUx_apply, zetaUxx_apply,
      jetDt_apply, jetDx_apply, jetDxx_apply, mfgMxxSubst_apply, mfgUxxSubst_apply,
      h1.xit_X p hp, h1.xit_U p hp, h1.xit_M p hp, h1.xix_U p hp, h1.xix_M p hp,
      h1.etau_M p hp, h1.xit_T p hp, h1.etam_M p hp,
      h2.xit_XX, h2.xit_XU, h2.xit_XM, h2.xit_UU, h2.xit_UM, h2.xit_MM,
      h2.xix_XX, h2.xix_XU, h2.xix_XM, h2.xix_UU, h2.xix_UM, h2.xix_MM,
      h2.etau_XM, h2.etau_UM, h2.etau_MM, h2.etam_XM, h2.etam_UM, h2.etam_MM]
    field_simp [hε]
    linear_combination ε ^ 2 * hcomb - ε ^ 2 * mx * hJ0Mux + ε * (ut - H ux + f p.2.2.2) * hJ0uxux
  exact ⟨hE1, hE2⟩

/-- Symmetry half of Noether's theorem: every `C^3` variational symmetry of the 1D MFG Lagrangian
with `ε ≠ 0` is an infinitesimal Lie point symmetry of the Euler–Lagrange MFG PDE system. -/
theorem noether_isLieSymmetry {ε : ℝ} {H F f : ℝ → ℝ}
    {Ω : Set (ℝ × ℝ × ℝ × ℝ)} {I_H I_f : Set ℝ} {X : PointGenerator}
    (hΩ : IsOpen Ω) (hIH : IsOpen I_H) (hIf : IsOpen I_f)
    (hΩm : ∀ p ∈ Ω, p.2.2.2 ∈ I_f) (hε : ε ≠ 0)
    (hH : ContDiffOn ℝ 3 H I_H) (hF : ContDiffOn ℝ 2 F I_f)
    (hFf : ∀ m' ∈ I_f, deriv F m' = f m')
    (hvar : IsVariationalSymmetry ε H F Ω I_H X) :
    IsLieSymmetry ε H f Ω I_H X := by
  rw [isVariationalSymmetry_iff] at hvar
  exact bessel_hagen_isLieSymmetry hΩ hIH hIf hΩm hε hH hF hFf hvar

/-- Combined Bessel–Hagen theorem for the 1D MFG system: every `C^3` divergence symmetry is both
an infinitesimal Lie point symmetry of the Euler–Lagrange PDE system and a generator of a local
conservation law `D_t[T^t - V^t] + D_x[T^x - V^x] = 0` on classical `C^2` solutions. -/
theorem bessel_hagen_theorem {ε : ℝ} {H F f : ℝ → ℝ}
    {Ω : Set (ℝ × ℝ × ℝ × ℝ)} {I_H I_f : Set ℝ} {X : PointGenerator}
    {Vt Vx : ℝ × ℝ × ℝ × ℝ → ℝ}
    (hΩ : IsOpen Ω) (hIH : IsOpen I_H) (hIf : IsOpen I_f)
    (hΩm : ∀ p ∈ Ω, p.2.2.2 ∈ I_f) (hε : ε ≠ 0)
    (hH : ContDiffOn ℝ 3 H I_H) (hF : ContDiffOn ℝ 2 F I_f)
    (hFf : ∀ m' ∈ I_f, deriv F m' = f m')
    (hdiv : IsDivergenceSymmetry ε H F Ω I_H X Vt Vx) :
    IsLieSymmetry ε H f Ω I_H X ∧
      ∀ {U : Set (ℝ × ℝ)} {u m : ℝ × ℝ → ℝ}, IsOpen U →
        IsMfgSolution ε H f U I_H I_f u m →
        (∀ q ∈ U, (q.1, q.2, u q, m q) ∈ Ω) →
        IsConservationLaw
          (fun r ↦ noetherTt ε H F X u m r - Vt (r.1, r.2, u r, m r))
          (fun r ↦ noetherTx ε H F X u m r - Vx (r.1, r.2, u r, m r)) U := by
  refine ⟨bessel_hagen_isLieSymmetry hΩ hIH hIf hΩm hε hH hF hFf hdiv, ?_⟩
  intro U u m hU hsol hmap
  have hF_deriv : ∀ m' ∈ I_f, HasDerivAt F (f m') m' := by
    intro m' hm'
    rw [← hFf m' hm']
    exact ((hF.contDiffAt (hIf.mem_nhds hm')).differentiableAt (by simp)).hasDerivAt
  exact bessel_hagen_conservation_law hU hΩ hIH (hH.of_le (by norm_num)) hF_deriv hdiv hsol hmap

/-- Combined Noether theorem for the 1D MFG system: every `C^3` variational symmetry is both an
infinitesimal Lie point symmetry of the Euler–Lagrange PDE system and a generator of the local
conservation law `D_t[T^t] + D_x[T^x] = 0` on classical `C^2` solutions. -/
theorem noether_theorem {ε : ℝ} {H F f : ℝ → ℝ}
    {Ω : Set (ℝ × ℝ × ℝ × ℝ)} {I_H I_f : Set ℝ} {X : PointGenerator}
    (hΩ : IsOpen Ω) (hIH : IsOpen I_H) (hIf : IsOpen I_f)
    (hΩm : ∀ p ∈ Ω, p.2.2.2 ∈ I_f) (hε : ε ≠ 0)
    (hH : ContDiffOn ℝ 3 H I_H) (hF : ContDiffOn ℝ 2 F I_f)
    (hFf : ∀ m' ∈ I_f, deriv F m' = f m')
    (hvar : IsVariationalSymmetry ε H F Ω I_H X) :
    IsLieSymmetry ε H f Ω I_H X ∧
      ∀ {U : Set (ℝ × ℝ)} {u m : ℝ × ℝ → ℝ}, IsOpen U →
        IsMfgSolution ε H f U I_H I_f u m →
        (∀ q ∈ U, (q.1, q.2, u q, m q) ∈ Ω) →
        IsConservationLaw (noetherTt ε H F X u m) (noetherTx ε H F X u m) U := by
  rw [isVariationalSymmetry_iff] at hvar
  have hbh := bessel_hagen_theorem hΩ hIH hIf hΩm hε hH hF hFf hvar
  refine ⟨hbh.1, fun hU hsol hmap ↦ ?_⟩
  simpa [isConservationLaw_iff] using hbh.2 hU hsol hmap

/-! ### Non-Divergence Scaling Obstruction -/

/-- If the prolonged action of `X` scales the 1D MFG Lagrangian by a nonzero constant `c` modulo
a total divergence `D_t W^t + D_x W^x` at a point `p ∈ Ω` across at least two distinct values
`ux₁, ux₂ ∈ I_H` (with `ε ≠ 0`), then `X` cannot be a divergence symmetry for any gauge potentials
`Vt, Vx`. -/
theorem not_isDivergenceSymmetry_of_scale_lagrangian {ε c : ℝ} {H F : ℝ → ℝ}
    {Ω : Set (ℝ × ℝ × ℝ × ℝ)} {I_H : Set ℝ} {X : PointGenerator}
    {Wt Wx : ℝ × ℝ × ℝ × ℝ → ℝ} {p : ℝ × ℝ × ℝ × ℝ} {ux₁ ux₂ : ℝ}
    (hε : ε ≠ 0) (hc : c ≠ 0) (hp : p ∈ Ω)
    (hux₁ : ux₁ ∈ I_H) (hux₂ : ux₂ ∈ I_H) (hne : ux₁ ≠ ux₂)
    (hscale : ∀ ux ∈ I_H, ∀ ut mt mx : ℝ,
      divSymResidual ε H F X Wt Wx p ut mt ux mx =
        c * mfgLagrangian ε H F p.1 p.2.1 p.2.2.1 p.2.2.2 ut mt ux mx) :
    ¬ ∃ Vt Vx, IsDivergenceSymmetry ε H F Ω I_H X Vt Vx := by
  rintro ⟨Vt, Vx, hdiv⟩
  rw [isDivergenceSymmetry_iff] at hdiv
  rcases hdiv with ⟨_, _, _, hres⟩
  let D (ux mx : ℝ) :=
    divSymResidual ε H F X Wt Wx p 0 0 ux mx - divSymResidual ε H F X Vt Vx p 0 0 ux mx
  have hlhs : c * ε * (ux₁ - ux₂) = D ux₁ 1 - D ux₁ 0 - D ux₂ 1 + D ux₂ 0 := by
    simp only [D, hscale ux₁ hux₁ 0 0 1, hscale ux₁ hux₁ 0 0 0,
      hscale ux₂ hux₂ 0 0 1, hscale ux₂ hux₂ 0 0 0,
      hres p hp ux₁ hux₁ 0 0 1, hres p hp ux₁ hux₁ 0 0 0,
      hres p hp ux₂ hux₂ 0 0 1, hres p hp ux₂ hux₂ 0 0 0, mfgLagrangian_apply]
    ring
  have hrhs : D ux₁ 1 - D ux₁ 0 - D ux₂ 1 + D ux₂ 0 = 0 := by
    simp only [D, divSymResidual_apply, jetDt_apply, jetDx_apply]
    ring
  rw [hrhs] at hlhs
  exact mul_ne_zero (mul_ne_zero hc hε) (sub_ne_zero.mpr hne) hlhs

end

end Papers.arxiv_2305_06871
