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

public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Algebra.Module.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Mean Field Games Symmetry and Conservation-Law Analysis

Core analytic definitions for the one-dimensional state-independent second-order Mean Field Games
(MFG) PDE system, its first-order Lagrangian, Lie point symmetry generators, jet prolongations,
determining equations, variational/divergence symmetries, and Noether conservation-law fluxes.

## Main declarations

- `pt`, `px`, `pxx`, `ptx`, `pxt`, `ptx_eq_pxt`: spacetime partial derivatives on `ℝ × ℝ → ℝ` and
  Schwarz symmetry for `C^2` functions.
- `pT`, `pX`, `pU`, `pM`: coordinate partial derivatives on `(ℝ × ℝ × ℝ × ℝ) → ℝ` and their
  mixed-partial commutation lemmas for `C^2` functions.
- `mfgF1`, `mfgF2`, `IsMfgSolution`, `IsGenuinelyCoupled`, `mfgLagrangian`: the 1D MFG system,
  genuine-coupling condition, and first-order Lagrangian.
- `PointGenerator`, `IsSmoothGenerator`, `jetDt`, `jetDx`, `jetDxx`, `zetaUt`, `zetaUx`,
  `zetaUxx`, `zetaMt`, `zetaMx`, `zetaMxx`: Lie point symmetry generators and second-order
  prolongations.
- `mfgUxxSubst`, `mfgMxxSubst`, `detE1`, `detE2`, `IsLieSymmetry`: determining equations and
  infinitesimal invariance criterion on the PDE manifold.
- `divSymResidual`, `IsDivergenceSymmetry`, `IsVariationalSymmetry`, `noetherTt`, `noetherTx`,
  `IsConservationLaw`: variational/divergence symmetries and Noether conservation laws.

## Source correspondence

Corresponds to Sections 2.2, 3, 4, and 5 of Roman Kozlov, *Conservation laws of mean field games
equations* (`arXiv:2305.06871v1`, `main.tex`, equations
`\label{system_mu}`, and `\label{substitution_m}`–`\label{substitution_u}`).
See `README.md#formalization-notes` for formalization notes and source discrepancies.
-/

namespace Papers.arxiv_2305_06871

public section

/-! ### 2D Spacetime Partial Derivatives -/

/-- Partial derivative with respect to time `t` of a function `g : ℝ × ℝ → ℝ`. -/
noncomputable def pt (g : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  deriv (fun t' ↦ g (t', q.2)) q.1

/-- Partial derivative with respect to space `x` of a function `g : ℝ × ℝ → ℝ`. -/
noncomputable def px (g : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  deriv (fun x' ↦ g (q.1, x')) q.2

/-- Second spatial partial derivative `∂_{xx} g` of a function `g : ℝ × ℝ → ℝ`. -/
noncomputable def pxx (g : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  px (px g) q

/-- Mixed partial derivative `∂_t (∂_x g)` of a function `g : ℝ × ℝ → ℝ`. -/
noncomputable def ptx (g : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  pt (px g) q

/-- Mixed partial derivative `∂_x (∂_t g)` of a function `g : ℝ × ℝ → ℝ`. -/
noncomputable def pxt (g : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  px (pt g) q

lemma pt_def (g : ℝ × ℝ → ℝ) : pt g = fun q ↦ deriv (fun t' ↦ g (t', q.2)) q.1 := by rfl

lemma px_def (g : ℝ × ℝ → ℝ) : px g = fun q ↦ deriv (fun x' ↦ g (q.1, x')) q.2 := by rfl

lemma pxx_def (g : ℝ × ℝ → ℝ) : pxx g = fun q ↦ px (px g) q := by rfl

lemma ptx_def (g : ℝ × ℝ → ℝ) : ptx g = fun q ↦ pt (px g) q := by rfl

lemma pxt_def (g : ℝ × ℝ → ℝ) : pxt g = fun q ↦ px (pt g) q := by rfl

@[simp]
lemma pt_apply (g : ℝ × ℝ → ℝ) (t x : ℝ) : pt g (t, x) = deriv (fun t' ↦ g (t', x)) t := by rfl

@[simp]
lemma px_apply (g : ℝ × ℝ → ℝ) (t x : ℝ) : px g (t, x) = deriv (fun x' ↦ g (t, x')) x := by rfl

@[simp]
lemma pxx_apply (g : ℝ × ℝ → ℝ) (t x : ℝ) : pxx g (t, x) = px (px g) (t, x) := by rfl

@[simp]
lemma ptx_apply (g : ℝ × ℝ → ℝ) (t x : ℝ) : ptx g (t, x) = pt (px g) (t, x) := by rfl

@[simp]
lemma pxt_apply (g : ℝ × ℝ → ℝ) (t x : ℝ) : pxt g (t, x) = px (pt g) (t, x) := by rfl

/-- Time partial derivative expressed via Fréchet derivative at `(1, 0)`. -/
theorem pt_eq_fderiv {g : ℝ × ℝ → ℝ} {q : ℝ × ℝ} (hg : DifferentiableAt ℝ g q) :
    pt g q = fderiv ℝ g q (1, 0) := by
  have h1 : HasDerivAt (fun t' : ℝ ↦ (t', q.2)) (1, 0) q.1 :=
    (hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2)
  exact (hg.hasFDerivAt.comp_hasDerivAt q.1 h1).deriv

/-- Space partial derivative expressed via Fréchet derivative at `(0, 1)`. -/
theorem px_eq_fderiv {g : ℝ × ℝ → ℝ} {q : ℝ × ℝ} (hg : DifferentiableAt ℝ g q) :
    px g q = fderiv ℝ g q (0, 1) := by
  have h1 : HasDerivAt (fun x' : ℝ ↦ (q.1, x')) (0, 1) q.2 :=
    (hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2)
  exact (hg.hasFDerivAt.comp_hasDerivAt q.2 h1).deriv

/-- `pt g` is `C^m` at `q` whenever `g` is `C^{m+1}` at `q`. -/
theorem contDiffAt_pt {g : ℝ × ℝ → ℝ} {q : ℝ × ℝ} {m : ℕ}
    (hg : ContDiffAt ℝ (m + 1 : ℕ) g q) : ContDiffAt ℝ m (pt g) q := by
  have hev : pt g =ᶠ[nhds q] fun p ↦ fderiv ℝ g p (1, 0) := by
    have hdiff : ∀ᶠ p in nhds q, DifferentiableAt ℝ g p :=
      (hg.eventually (by simp)).mono fun p hp ↦ hp.differentiableAt (by simp)
    exact hdiff.mono fun p hp ↦ pt_eq_fderiv hp
  have hfd : ContDiffAt ℝ m (fun p ↦ fderiv ℝ g p (1, 0)) q :=
    (hg.fderiv_right (by norm_cast)).clm_apply contDiffAt_const
  exact hfd.congr_of_eventuallyEq hev

/-- `px g` is `C^m` at `q` whenever `g` is `C^{m+1}` at `q`. -/
theorem contDiffAt_px {g : ℝ × ℝ → ℝ} {q : ℝ × ℝ} {m : ℕ}
    (hg : ContDiffAt ℝ (m + 1 : ℕ) g q) : ContDiffAt ℝ m (px g) q := by
  have hev : px g =ᶠ[nhds q] fun p ↦ fderiv ℝ g p (0, 1) := by
    have hdiff : ∀ᶠ p in nhds q, DifferentiableAt ℝ g p :=
      (hg.eventually (by simp)).mono fun p hp ↦ hp.differentiableAt (by simp)
    exact hdiff.mono fun p hp ↦ px_eq_fderiv hp
  have hfd : ContDiffAt ℝ m (fun p ↦ fderiv ℝ g p (0, 1)) q :=
    (hg.fderiv_right (by norm_cast)).clm_apply contDiffAt_const
  exact hfd.congr_of_eventuallyEq hev

/-- Schwarz's theorem: mixed partial derivatives `ptx` and `pxt` coincide for `C^2` functions. -/
theorem ptx_eq_pxt {g : ℝ × ℝ → ℝ} {q : ℝ × ℝ} (hg : ContDiffAt ℝ 2 g q) :
    ptx g q = pxt g q := by
  have hsymm : IsSymmSndFDerivAt ℝ g q := hg.isSymmSndFDerivAt (by simp)
  have hdiff : ∀ᶠ p in nhds q, DifferentiableAt ℝ g p :=
    (hg.eventually (by simp)).mono fun p hp ↦ hp.differentiableAt (by simp)
  have hpx_ev : px g =ᶠ[nhds q] fun p ↦ fderiv ℝ g p (0, 1) :=
    hdiff.mono fun p hp ↦ px_eq_fderiv hp
  have hpt_ev : pt g =ᶠ[nhds q] fun p ↦ fderiv ℝ g p (1, 0) :=
    hdiff.mono fun p hp ↦ pt_eq_fderiv hp
  have hfd : DifferentiableAt ℝ (fderiv ℝ g) q :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have h1 : ptx g q = fderiv ℝ (fderiv ℝ g) q (1, 0) (0, 1) := by
    have hd := hfd.hasFDerivAt.clm_apply (hasFDerivAt_const ((0 : ℝ), (1 : ℝ)) q)
    have hpx_fd := hd.congr_of_eventuallyEq hpx_ev
    rw [ptx_def]
    dsimp only
    rw [pt_eq_fderiv hpx_fd.differentiableAt, hpx_fd.fderiv]
    simp
  have h2 : pxt g q = fderiv ℝ (fderiv ℝ g) q (0, 1) (1, 0) := by
    have hd := hfd.hasFDerivAt.clm_apply (hasFDerivAt_const ((1 : ℝ), (0 : ℝ)) q)
    have hpt_fd := hd.congr_of_eventuallyEq hpt_ev
    rw [pxt_def]
    dsimp only
    rw [px_eq_fderiv hpt_fd.differentiableAt, hpt_fd.fderiv]
    simp
  rw [h1, h2, hsymm.eq]

/-! ### 4D Coordinate Partial Derivatives on `(t, x, u, m)` -/

/-- Partial derivative with respect to `t` on `ℝ × ℝ × ℝ × ℝ`. -/
noncomputable def pT (g : ℝ × ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ × ℝ) : ℝ :=
  deriv (fun t' ↦ g (t', p.2.1, p.2.2.1, p.2.2.2)) p.1

/-- Partial derivative with respect to `x` on `ℝ × ℝ × ℝ × ℝ`. -/
noncomputable def pX (g : ℝ × ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ × ℝ) : ℝ :=
  deriv (fun x' ↦ g (p.1, x', p.2.2.1, p.2.2.2)) p.2.1

/-- Partial derivative with respect to `u` on `ℝ × ℝ × ℝ × ℝ`. -/
noncomputable def pU (g : ℝ × ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ × ℝ) : ℝ :=
  deriv (fun u' ↦ g (p.1, p.2.1, u', p.2.2.2)) p.2.2.1

/-- Partial derivative with respect to `m` on `ℝ × ℝ × ℝ × ℝ`. -/
noncomputable def pM (g : ℝ × ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ × ℝ) : ℝ :=
  deriv (fun m' ↦ g (p.1, p.2.1, p.2.2.1, m')) p.2.2.2

lemma pT_def (g : ℝ × ℝ × ℝ × ℝ → ℝ) :
    pT g = fun p ↦ deriv (fun t' ↦ g (t', p.2.1, p.2.2.1, p.2.2.2)) p.1 := by rfl

lemma pX_def (g : ℝ × ℝ × ℝ × ℝ → ℝ) :
    pX g = fun p ↦ deriv (fun x' ↦ g (p.1, x', p.2.2.1, p.2.2.2)) p.2.1 := by rfl

lemma pU_def (g : ℝ × ℝ × ℝ × ℝ → ℝ) :
    pU g = fun p ↦ deriv (fun u' ↦ g (p.1, p.2.1, u', p.2.2.2)) p.2.2.1 := by rfl

lemma pM_def (g : ℝ × ℝ × ℝ × ℝ → ℝ) :
    pM g = fun p ↦ deriv (fun m' ↦ g (p.1, p.2.1, p.2.2.1, m')) p.2.2.2 := by rfl

@[simp]
lemma pT_apply (g : ℝ × ℝ × ℝ × ℝ → ℝ) (t x u m : ℝ) :
    pT g (t, x, u, m) = deriv (fun t' ↦ g (t', x, u, m)) t := by rfl

@[simp]
lemma pX_apply (g : ℝ × ℝ × ℝ × ℝ → ℝ) (t x u m : ℝ) :
    pX g (t, x, u, m) = deriv (fun x' ↦ g (t, x', u, m)) x := by rfl

@[simp]
lemma pU_apply (g : ℝ × ℝ × ℝ × ℝ → ℝ) (t x u m : ℝ) :
    pU g (t, x, u, m) = deriv (fun u' ↦ g (t, x, u', m)) u := by rfl

@[simp]
lemma pM_apply (g : ℝ × ℝ × ℝ × ℝ → ℝ) (t x u m : ℝ) :
    pM g (t, x, u, m) = deriv (fun m' ↦ g (t, x, u, m')) m := by rfl

/-- `pT g` equals `fderiv ℝ g` evaluated on the first basis vector `(1, 0, 0, 0)`. -/
theorem pT_eq_fderiv {g : ℝ × ℝ × ℝ × ℝ → ℝ} {p : ℝ × ℝ × ℝ × ℝ}
    (hg : DifferentiableAt ℝ g p) : pT g p = fderiv ℝ g p (1, 0, 0, 0) := by
  have h1 : HasDerivAt (fun t' : ℝ ↦ (t', p.2.1, p.2.2.1, p.2.2.2)) (1, 0, 0, 0) p.1 :=
    (hasDerivAt_id p.1).prodMk
      ((hasDerivAt_const p.1 p.2.1).prodMk
        ((hasDerivAt_const p.1 p.2.2.1).prodMk (hasDerivAt_const p.1 p.2.2.2)))
  exact (hg.hasFDerivAt.comp_hasDerivAt p.1 h1).deriv

/-- `pX g` equals `fderiv ℝ g` evaluated on the second basis vector `(0, 1, 0, 0)`. -/
theorem pX_eq_fderiv {g : ℝ × ℝ × ℝ × ℝ → ℝ} {p : ℝ × ℝ × ℝ × ℝ}
    (hg : DifferentiableAt ℝ g p) : pX g p = fderiv ℝ g p (0, 1, 0, 0) := by
  have h1 : HasDerivAt (fun x' : ℝ ↦ (p.1, x', p.2.2.1, p.2.2.2)) (0, 1, 0, 0) p.2.1 :=
    (hasDerivAt_const p.2.1 p.1).prodMk
      ((hasDerivAt_id p.2.1).prodMk
        ((hasDerivAt_const p.2.1 p.2.2.1).prodMk (hasDerivAt_const p.2.1 p.2.2.2)))
  exact (hg.hasFDerivAt.comp_hasDerivAt p.2.1 h1).deriv

/-- `pU g` equals `fderiv ℝ g` evaluated on the third basis vector `(0, 0, 1, 0)`. -/
theorem pU_eq_fderiv {g : ℝ × ℝ × ℝ × ℝ → ℝ} {p : ℝ × ℝ × ℝ × ℝ}
    (hg : DifferentiableAt ℝ g p) : pU g p = fderiv ℝ g p (0, 0, 1, 0) := by
  have h1 : HasDerivAt (fun u' : ℝ ↦ (p.1, p.2.1, u', p.2.2.2)) (0, 0, 1, 0) p.2.2.1 :=
    (hasDerivAt_const p.2.2.1 p.1).prodMk
      ((hasDerivAt_const p.2.2.1 p.2.1).prodMk
        ((hasDerivAt_id p.2.2.1).prodMk (hasDerivAt_const p.2.2.1 p.2.2.2)))
  exact (hg.hasFDerivAt.comp_hasDerivAt p.2.2.1 h1).deriv

/-- `pM g` equals `fderiv ℝ g` evaluated on the fourth basis vector `(0, 0, 0, 1)`. -/
theorem pM_eq_fderiv {g : ℝ × ℝ × ℝ × ℝ → ℝ} {p : ℝ × ℝ × ℝ × ℝ}
    (hg : DifferentiableAt ℝ g p) : pM g p = fderiv ℝ g p (0, 0, 0, 1) := by
  have h1 : HasDerivAt (fun m' : ℝ ↦ (p.1, p.2.1, p.2.2.1, m')) (0, 0, 0, 1) p.2.2.2 :=
    (hasDerivAt_const p.2.2.2 p.1).prodMk
      ((hasDerivAt_const p.2.2.2 p.2.1).prodMk
        ((hasDerivAt_const p.2.2.2 p.2.2.1).prodMk (hasDerivAt_id p.2.2.2)))
  exact (hg.hasFDerivAt.comp_hasDerivAt p.2.2.2 h1).deriv

private theorem contDiffAt_p_of_eq_fderiv {g : ℝ × ℝ × ℝ × ℝ → ℝ}
    {dg : (ℝ × ℝ × ℝ × ℝ → ℝ) → ℝ × ℝ × ℝ × ℝ → ℝ}
    {v : ℝ × ℝ × ℝ × ℝ} {p : ℝ × ℝ × ℝ × ℝ} {m : ℕ}
    (hspec : ∀ q, DifferentiableAt ℝ g q → dg g q = fderiv ℝ g q v)
    (hg : ContDiffAt ℝ (m + 1 : ℕ) g p) : ContDiffAt ℝ m (dg g) p := by
  have hev : dg g =ᶠ[nhds p] fun q ↦ fderiv ℝ g q v := by
    have hdiff : ∀ᶠ q in nhds p, DifferentiableAt ℝ g q :=
      (hg.eventually (by simp)).mono fun q hq ↦ hq.differentiableAt (by simp)
    exact hdiff.mono hspec
  exact ((hg.fderiv_right (by norm_cast)).clm_apply contDiffAt_const).congr_of_eventuallyEq hev

/-- `pT g` is `C^m` at `p` whenever `g` is `C^{m+1}` at `p`. -/
theorem contDiffAt_pT {g : ℝ × ℝ × ℝ × ℝ → ℝ} {p : ℝ × ℝ × ℝ × ℝ} {m : ℕ}
    (hg : ContDiffAt ℝ (m + 1 : ℕ) g p) : ContDiffAt ℝ m (pT g) p :=
  contDiffAt_p_of_eq_fderiv (fun _ h ↦ pT_eq_fderiv h) hg

/-- `pX g` is `C^m` at `p` whenever `g` is `C^{m+1}` at `p`. -/
theorem contDiffAt_pX {g : ℝ × ℝ × ℝ × ℝ → ℝ} {p : ℝ × ℝ × ℝ × ℝ} {m : ℕ}
    (hg : ContDiffAt ℝ (m + 1 : ℕ) g p) : ContDiffAt ℝ m (pX g) p :=
  contDiffAt_p_of_eq_fderiv (fun _ h ↦ pX_eq_fderiv h) hg

/-- `pU g` is `C^m` at `p` whenever `g` is `C^{m+1}` at `p`. -/
theorem contDiffAt_pU {g : ℝ × ℝ × ℝ × ℝ → ℝ} {p : ℝ × ℝ × ℝ × ℝ} {m : ℕ}
    (hg : ContDiffAt ℝ (m + 1 : ℕ) g p) : ContDiffAt ℝ m (pU g) p :=
  contDiffAt_p_of_eq_fderiv (fun _ h ↦ pU_eq_fderiv h) hg

/-- `pM g` is `C^m` at `p` whenever `g` is `C^{m+1}` at `p`. -/
theorem contDiffAt_pM {g : ℝ × ℝ × ℝ × ℝ → ℝ} {p : ℝ × ℝ × ℝ × ℝ} {m : ℕ}
    (hg : ContDiffAt ℝ (m + 1 : ℕ) g p) : ContDiffAt ℝ m (pM g) p :=
  contDiffAt_p_of_eq_fderiv (fun _ h ↦ pM_eq_fderiv h) hg

private theorem p_comm_of_eq_fderiv {g : ℝ × ℝ × ℝ × ℝ → ℝ}
    {d₁ d₂ : (ℝ × ℝ × ℝ × ℝ → ℝ) → ℝ × ℝ × ℝ × ℝ → ℝ}
    {v₁ v₂ : ℝ × ℝ × ℝ × ℝ} {p : ℝ × ℝ × ℝ × ℝ}
    (h1 : ∀ {f q}, DifferentiableAt ℝ f q → d₁ f q = fderiv ℝ f q v₁)
    (h2 : ∀ {f q}, DifferentiableAt ℝ f q → d₂ f q = fderiv ℝ f q v₂)
    (hg : ContDiffAt ℝ 2 g p) : d₁ (d₂ g) p = d₂ (d₁ g) p := by
  have hsymm : IsSymmSndFDerivAt ℝ g p := hg.isSymmSndFDerivAt (by simp)
  have hdiff : ∀ᶠ q in nhds p, DifferentiableAt ℝ g q :=
    (hg.eventually (by simp)).mono fun q hq ↦ hq.differentiableAt (by simp)
  have hfd : DifferentiableAt ℝ (fderiv ℝ g) p :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have hd2 := (hfd.hasFDerivAt.clm_apply (hasFDerivAt_const v₂ p)).congr_of_eventuallyEq
    (hdiff.mono fun _ hq ↦ h2 hq)
  have hd1 := (hfd.hasFDerivAt.clm_apply (hasFDerivAt_const v₁ p)).congr_of_eventuallyEq
    (hdiff.mono fun _ hq ↦ h1 hq)
  rw [h1 hd2.differentiableAt, hd2.fderiv, h2 hd1.differentiableAt, hd1.fderiv]
  simpa using hsymm.eq v₁ v₂

/-- Mixed partial commutation `pT (pX g) = pX (pT g)` for `C^2` functions. -/
theorem pT_pX_comm {g : ℝ × ℝ × ℝ × ℝ → ℝ} {p : ℝ × ℝ × ℝ × ℝ} (hg : ContDiffAt ℝ 2 g p) :
    pT (pX g) p = pX (pT g) p :=
  p_comm_of_eq_fderiv (fun h ↦ pT_eq_fderiv h) (fun h ↦ pX_eq_fderiv h) hg

/-- Mixed partial commutation `pT (pU g) = pU (pT g)` for `C^2` functions. -/
theorem pT_pU_comm {g : ℝ × ℝ × ℝ × ℝ → ℝ} {p : ℝ × ℝ × ℝ × ℝ} (hg : ContDiffAt ℝ 2 g p) :
    pT (pU g) p = pU (pT g) p :=
  p_comm_of_eq_fderiv (fun h ↦ pT_eq_fderiv h) (fun h ↦ pU_eq_fderiv h) hg

/-- Mixed partial commutation `pT (pM g) = pM (pT g)` for `C^2` functions. -/
theorem pT_pM_comm {g : ℝ × ℝ × ℝ × ℝ → ℝ} {p : ℝ × ℝ × ℝ × ℝ} (hg : ContDiffAt ℝ 2 g p) :
    pT (pM g) p = pM (pT g) p :=
  p_comm_of_eq_fderiv (fun h ↦ pT_eq_fderiv h) (fun h ↦ pM_eq_fderiv h) hg

/-- Mixed partial commutation `pX (pU g) = pU (pX g)` for `C^2` functions. -/
theorem pX_pU_comm {g : ℝ × ℝ × ℝ × ℝ → ℝ} {p : ℝ × ℝ × ℝ × ℝ} (hg : ContDiffAt ℝ 2 g p) :
    pX (pU g) p = pU (pX g) p :=
  p_comm_of_eq_fderiv (fun h ↦ pX_eq_fderiv h) (fun h ↦ pU_eq_fderiv h) hg

/-- Mixed partial commutation `pX (pM g) = pM (pX g)` for `C^2` functions. -/
theorem pX_pM_comm {g : ℝ × ℝ × ℝ × ℝ → ℝ} {p : ℝ × ℝ × ℝ × ℝ} (hg : ContDiffAt ℝ 2 g p) :
    pX (pM g) p = pM (pX g) p :=
  p_comm_of_eq_fderiv (fun h ↦ pX_eq_fderiv h) (fun h ↦ pM_eq_fderiv h) hg

/-- Mixed partial commutation `pU (pM g) = pM (pU g)` for `C^2` functions. -/
theorem pU_pM_comm {g : ℝ × ℝ × ℝ × ℝ → ℝ} {p : ℝ × ℝ × ℝ × ℝ} (hg : ContDiffAt ℝ 2 g p) :
    pU (pM g) p = pM (pU g) p :=
  p_comm_of_eq_fderiv (fun h ↦ pU_eq_fderiv h) (fun h ↦ pM_eq_fderiv h) hg

/-! ### 1D State-Independent Mean Field Games System and Lagrangian -/

/-- The Hamilton–Jacobi–Bellman residual `F_1 = -u_t - ε u_{xx} + H(u_x) - f(m)`. -/
noncomputable def mfgF1 (ε : ℝ) (H f : ℝ → ℝ) (u m : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  -pt u q - ε * pxx u q + H (px u q) - f (m q)

/-- The forward Kolmogorov residual `F_2 = m_t - ε m_{xx} - m_x H'(u_x) - m H''(u_x) u_{xx}`. -/
noncomputable def mfgF2 (ε : ℝ) (H : ℝ → ℝ) (u m : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  pt m q - ε * pxx m q - px m q * deriv H (px u q) - m q * deriv (deriv H) (px u q) * pxx u q

lemma mfgF1_def (ε : ℝ) (H f : ℝ → ℝ) (u m : ℝ × ℝ → ℝ) :
    mfgF1 ε H f u m = fun q ↦ -pt u q - ε * pxx u q + H (px u q) - f (m q) := by rfl

lemma mfgF2_def (ε : ℝ) (H : ℝ → ℝ) (u m : ℝ × ℝ → ℝ) :
    mfgF2 ε H u m = fun q ↦
      pt m q - ε * pxx m q - px m q * deriv H (px u q)
        - m q * deriv (deriv H) (px u q) * pxx u q := by rfl

@[simp]
lemma mfgF1_apply (ε : ℝ) (H f : ℝ → ℝ) (u m : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    mfgF1 ε H f u m q = -pt u q - ε * pxx u q + H (px u q) - f (m q) := by rfl

@[simp]
lemma mfgF2_apply (ε : ℝ) (H : ℝ → ℝ) (u m : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    mfgF2 ε H u m q =
      pt m q - ε * pxx m q - px m q * deriv H (px u q)
        - m q * deriv (deriv H) (px u q) * pxx u q := by rfl

/-- A classical `C^2` solution `(u, m)` of the 1D MFG system on an open spacetime set `U`,
taking values with `u_x ∈ I_H` and `m ∈ I_f`. -/
def IsMfgSolution (ε : ℝ) (H f : ℝ → ℝ) (U : Set (ℝ × ℝ)) (I_H I_f : Set ℝ)
    (u m : ℝ × ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 2 u U ∧ ContDiffOn ℝ 2 m U ∧
    ∀ q ∈ U, px u q ∈ I_H ∧ m q ∈ I_f ∧ mfgF1 ε H f u m q = 0 ∧ mfgF2 ε H u m q = 0

lemma isMfgSolution_def (ε : ℝ) (H f : ℝ → ℝ) (U : Set (ℝ × ℝ)) (I_H I_f : Set ℝ)
    (u m : ℝ × ℝ → ℝ) :
    IsMfgSolution ε H f U I_H I_f u m =
      (ContDiffOn ℝ 2 u U ∧ ContDiffOn ℝ 2 m U ∧
        ∀ q ∈ U, px u q ∈ I_H ∧ m q ∈ I_f ∧ mfgF1 ε H f u m q = 0 ∧ mfgF2 ε H u m q = 0) := by
  rfl

@[simp]
lemma isMfgSolution_iff {ε : ℝ} {H f : ℝ → ℝ} {U : Set (ℝ × ℝ)} {I_H I_f : Set ℝ}
    {u m : ℝ × ℝ → ℝ} :
    IsMfgSolution ε H f U I_H I_f u m ↔
      ContDiffOn ℝ 2 u U ∧ ContDiffOn ℝ 2 m U ∧
        ∀ q ∈ U, px u q ∈ I_H ∧ m q ∈ I_f ∧ mfgF1 ε H f u m q = 0 ∧ mfgF2 ε H u m q = 0 := by
  rfl

/-- Genuine-coupling nondegeneracy assumptions `H'' ≢ 0` on `I_H` and `f' ≢ 0` on `I_f`. -/
def IsGenuinelyCoupled (H f : ℝ → ℝ) (I_H I_f : Set ℝ) : Prop :=
  (∃ z ∈ I_H, deriv (deriv H) z ≠ 0) ∧ (∃ m ∈ I_f, deriv f m ≠ 0)

lemma isGenuinelyCoupled_def (H f : ℝ → ℝ) (I_H I_f : Set ℝ) :
    IsGenuinelyCoupled H f I_H I_f =
      ((∃ z ∈ I_H, deriv (deriv H) z ≠ 0) ∧ (∃ m ∈ I_f, deriv f m ≠ 0)) := by rfl

@[simp]
lemma isGenuinelyCoupled_iff {H f : ℝ → ℝ} {I_H I_f : Set ℝ} :
    IsGenuinelyCoupled H f I_H I_f ↔
      (∃ z ∈ I_H, deriv (deriv H) z ≠ 0) ∧ (∃ m ∈ I_f, deriv f m ≠ 0) := by rfl

/-- First-order MFG Lagrangian `L = -m u_t + ε m_x u_x + m H(u_x) - F(m)` on 1-jets. -/
def mfgLagrangian (ε : ℝ) (H F : ℝ → ℝ) (_t _x _u m ut _mt ux mx : ℝ) : ℝ :=
  -m * ut + ε * mx * ux + m * H ux - F m

lemma mfgLagrangian_def (ε : ℝ) (H F : ℝ → ℝ) :
    mfgLagrangian ε H F =
      fun _ _ _ m ut _ ux mx ↦ -m * ut + ε * mx * ux + m * H ux - F m := by rfl

@[simp]
lemma mfgLagrangian_apply (ε : ℝ) (H F : ℝ → ℝ) (t x u m ut mt ux mx : ℝ) :
    mfgLagrangian ε H F t x u m ut mt ux mx = -m * ut + ε * mx * ux + m * H ux - F m := by rfl

/-! ### Lie Point Symmetry Generators and Jet Prolongations -/

/-- An infinitesimal Lie point symmetry generator
`X = ξ^t ∂_t + ξ^x ∂_x + η^u ∂_u + η^m ∂_m` on `(t, x, u, m) ∈ ℝ^4`. -/
@[ext]
structure PointGenerator where
  /-- Coefficient `ξ^t(t, x, u, m)` of `∂/∂t`. -/
  ξt : ℝ × ℝ × ℝ × ℝ → ℝ
  /-- Coefficient `ξ^x(t, x, u, m)` of `∂/∂x`. -/
  ξx : ℝ × ℝ × ℝ × ℝ → ℝ
  /-- Coefficient `η^u(t, x, u, m)` of `∂/∂u`. -/
  ηu : ℝ × ℝ × ℝ × ℝ → ℝ
  /-- Coefficient `η^m(t, x, u, m)` of `∂/∂m`. -/
  ηm : ℝ × ℝ × ℝ × ℝ → ℝ

instance instZeroPointGenerator : Zero PointGenerator where
  zero := ⟨0, 0, 0, 0⟩

instance instAddPointGenerator : Add PointGenerator where
  add X Y := ⟨X.ξt + Y.ξt, X.ξx + Y.ξx, X.ηu + Y.ηu, X.ηm + Y.ηm⟩

instance instNegPointGenerator : Neg PointGenerator where
  neg X := ⟨-X.ξt, -X.ξx, -X.ηu, -X.ηm⟩

instance instSubPointGenerator : Sub PointGenerator where
  sub X Y := ⟨X.ξt - Y.ξt, X.ξx - Y.ξx, X.ηu - Y.ηu, X.ηm - Y.ηm⟩

instance instSMulRealPointGenerator : SMul ℝ PointGenerator where
  smul c X := ⟨c • X.ξt, c • X.ξx, c • X.ηu, c • X.ηm⟩

@[simp] lemma zero_ξt : (0 : PointGenerator).ξt = 0 := by rfl
@[simp] lemma zero_ξx : (0 : PointGenerator).ξx = 0 := by rfl
@[simp] lemma zero_ηu : (0 : PointGenerator).ηu = 0 := by rfl
@[simp] lemma zero_ηm : (0 : PointGenerator).ηm = 0 := by rfl

@[simp] lemma add_ξt (X Y : PointGenerator) : (X + Y).ξt = X.ξt + Y.ξt := by rfl
@[simp] lemma add_ξx (X Y : PointGenerator) : (X + Y).ξx = X.ξx + Y.ξx := by rfl
@[simp] lemma add_ηu (X Y : PointGenerator) : (X + Y).ηu = X.ηu + Y.ηu := by rfl
@[simp] lemma add_ηm (X Y : PointGenerator) : (X + Y).ηm = X.ηm + Y.ηm := by rfl

@[simp] lemma neg_ξt (X : PointGenerator) : (-X).ξt = -X.ξt := by rfl
@[simp] lemma neg_ξx (X : PointGenerator) : (-X).ξx = -X.ξx := by rfl
@[simp] lemma neg_ηu (X : PointGenerator) : (-X).ηu = -X.ηu := by rfl
@[simp] lemma neg_ηm (X : PointGenerator) : (-X).ηm = -X.ηm := by rfl

@[simp] lemma sub_ξt (X Y : PointGenerator) : (X - Y).ξt = X.ξt - Y.ξt := by rfl
@[simp] lemma sub_ξx (X Y : PointGenerator) : (X - Y).ξx = X.ξx - Y.ξx := by rfl
@[simp] lemma sub_ηu (X Y : PointGenerator) : (X - Y).ηu = X.ηu - Y.ηu := by rfl
@[simp] lemma sub_ηm (X Y : PointGenerator) : (X - Y).ηm = X.ηm - Y.ηm := by rfl

@[simp] lemma smul_ξt (c : ℝ) (X : PointGenerator) : (c • X).ξt = c • X.ξt := by rfl
@[simp] lemma smul_ξx (c : ℝ) (X : PointGenerator) : (c • X).ξx = c • X.ξx := by rfl
@[simp] lemma smul_ηu (c : ℝ) (X : PointGenerator) : (c • X).ηu = c • X.ηu := by rfl
@[simp] lemma smul_ηm (c : ℝ) (X : PointGenerator) : (c • X).ηm = c • X.ηm := by rfl

instance instAddCommGroupPointGenerator : AddCommGroup PointGenerator where
  add_assoc X Y Z := by ext <;> simp [add_assoc]
  zero_add X := by ext <;> simp
  add_zero X := by ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel X := by ext <;> simp
  add_comm X Y := by ext <;> simp [add_comm]
  sub_eq_add_neg X Y := by ext <;> simp [sub_eq_add_neg]

instance instModuleRealPointGenerator : Module ℝ PointGenerator where
  one_smul X := by ext <;> simp
  mul_smul a b X := by ext <;> simp [mul_assoc]
  smul_zero a := by ext <;> simp
  smul_add a X Y := by ext <;> simp [mul_add]
  add_smul a b X := by ext <;> simp [add_mul]
  zero_smul X := by ext <;> simp

/-- Regularity predicate: all four generator coefficients are `C^k` on `Ω`. -/
def IsSmoothGenerator (k : WithTop ℕ∞) (Ω : Set (ℝ × ℝ × ℝ × ℝ)) (X : PointGenerator) : Prop :=
  ContDiffOn ℝ k X.ξt Ω ∧ ContDiffOn ℝ k X.ξx Ω ∧
    ContDiffOn ℝ k X.ηu Ω ∧ ContDiffOn ℝ k X.ηm Ω

lemma isSmoothGenerator_def (k : WithTop ℕ∞) (Ω : Set (ℝ × ℝ × ℝ × ℝ)) (X : PointGenerator) :
    IsSmoothGenerator k Ω X =
      (ContDiffOn ℝ k X.ξt Ω ∧ ContDiffOn ℝ k X.ξx Ω ∧
        ContDiffOn ℝ k X.ηu Ω ∧ ContDiffOn ℝ k X.ηm Ω) := by rfl

@[simp]
lemma isSmoothGenerator_iff {k : WithTop ℕ∞} {Ω : Set (ℝ × ℝ × ℝ × ℝ)} {X : PointGenerator} :
    IsSmoothGenerator k Ω X ↔
      ContDiffOn ℝ k X.ξt Ω ∧ ContDiffOn ℝ k X.ξx Ω ∧
        ContDiffOn ℝ k X.ηu Ω ∧ ContDiffOn ℝ k X.ηm Ω := by rfl

/-- Total time derivative `D_t g = g_t + u_t g_u + m_t g_m` on 1-jets. -/
noncomputable def jetDt (g : ℝ × ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ × ℝ) (ut mt : ℝ) : ℝ :=
  pT g p + ut * pU g p + mt * pM g p

/-- Total spatial derivative `D_x g = g_x + u_x g_u + m_x g_m` on 1-jets. -/
noncomputable def jetDx (g : ℝ × ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ × ℝ) (ux mx : ℝ) : ℝ :=
  pX g p + ux * pU g p + mx * pM g p

/-- Second total spatial derivative `D_x^2 g` on 2-jets. -/
noncomputable def jetDxx (g : ℝ × ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ × ℝ)
    (ux mx uxx mxx : ℝ) : ℝ :=
  pX (pX g) p + 2 * ux * pX (pU g) p + 2 * mx * pX (pM g) p +
    ux ^ 2 * pU (pU g) p + 2 * ux * mx * pU (pM g) p + mx ^ 2 * pM (pM g) p +
    uxx * pU g p + mxx * pM g p

lemma jetDt_def (g : ℝ × ℝ × ℝ × ℝ → ℝ) :
    jetDt g = fun p ut mt ↦ pT g p + ut * pU g p + mt * pM g p := by rfl

lemma jetDx_def (g : ℝ × ℝ × ℝ × ℝ → ℝ) :
    jetDx g = fun p ux mx ↦ pX g p + ux * pU g p + mx * pM g p := by rfl

lemma jetDxx_def (g : ℝ × ℝ × ℝ × ℝ → ℝ) :
    jetDxx g = fun p ux mx uxx mxx ↦
      pX (pX g) p + 2 * ux * pX (pU g) p + 2 * mx * pX (pM g) p +
        ux ^ 2 * pU (pU g) p + 2 * ux * mx * pU (pM g) p + mx ^ 2 * pM (pM g) p +
        uxx * pU g p + mxx * pM g p := by rfl

@[simp]
lemma jetDt_apply (g : ℝ × ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ × ℝ) (ut mt : ℝ) :
    jetDt g p ut mt = pT g p + ut * pU g p + mt * pM g p := by rfl

@[simp]
lemma jetDx_apply (g : ℝ × ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ × ℝ) (ux mx : ℝ) :
    jetDx g p ux mx = pX g p + ux * pU g p + mx * pM g p := by rfl

@[simp]
lemma jetDxx_apply (g : ℝ × ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ × ℝ) (ux mx uxx mxx : ℝ) :
    jetDxx g p ux mx uxx mxx =
      pX (pX g) p + 2 * ux * pX (pU g) p + 2 * mx * pX (pM g) p +
        ux ^ 2 * pU (pU g) p + 2 * ux * mx * pU (pM g) p + mx ^ 2 * pM (pM g) p +
        uxx * pU g p + mxx * pM g p := by rfl

/-- Prolonged coefficient `ζ_t^u = D_t(η^u) - u_t D_t(ξ^t) - u_x D_t(ξ^x)`. -/
noncomputable def zetaUt (X : PointGenerator) (p : ℝ × ℝ × ℝ × ℝ) (ut mt ux : ℝ) : ℝ :=
  jetDt X.ηu p ut mt - ut * jetDt X.ξt p ut mt - ux * jetDt X.ξx p ut mt

/-- Prolonged coefficient `ζ_t^m = D_t(η^m) - m_t D_t(ξ^t) - m_x D_t(ξ^x)`. -/
noncomputable def zetaMt (X : PointGenerator) (p : ℝ × ℝ × ℝ × ℝ) (ut mt mx : ℝ) : ℝ :=
  jetDt X.ηm p ut mt - mt * jetDt X.ξt p ut mt - mx * jetDt X.ξx p ut mt

/-- Prolonged coefficient `ζ_x^u = D_x(η^u) - u_t D_x(ξ^t) - u_x D_x(ξ^x)`. -/
noncomputable def zetaUx (X : PointGenerator) (p : ℝ × ℝ × ℝ × ℝ) (ut ux mx : ℝ) : ℝ :=
  jetDx X.ηu p ux mx - ut * jetDx X.ξt p ux mx - ux * jetDx X.ξx p ux mx

/-- Prolonged coefficient `ζ_x^m = D_x(η^m) - m_t D_x(ξ^t) - m_x D_x(ξ^x)`. -/
noncomputable def zetaMx (X : PointGenerator) (p : ℝ × ℝ × ℝ × ℝ) (mt ux mx : ℝ) : ℝ :=
  jetDx X.ηm p ux mx - mt * jetDx X.ξt p ux mx - mx * jetDx X.ξx p ux mx

/-- Second-order prolonged coefficient
`ζ_{xx}^u = D_x(ζ_x^u) - u_{tx} D_x(ξ^t) - u_{xx} D_x(ξ^x)`. -/
noncomputable def zetaUxx (X : PointGenerator) (p : ℝ × ℝ × ℝ × ℝ)
    (ut ux mx utx uxx mxx : ℝ) : ℝ :=
  jetDxx X.ηu p ux mx uxx mxx - 2 * utx * jetDx X.ξt p ux mx -
    ut * jetDxx X.ξt p ux mx uxx mxx - 2 * uxx * jetDx X.ξx p ux mx -
    ux * jetDxx X.ξx p ux mx uxx mxx

/-- Second-order prolonged coefficient
`ζ_{xx}^m = D_x(ζ_x^m) - m_{tx} D_x(ξ^t) - m_{xx} D_x(ξ^x)`. -/
noncomputable def zetaMxx (X : PointGenerator) (p : ℝ × ℝ × ℝ × ℝ)
    (mt ux mx mtx uxx mxx : ℝ) : ℝ :=
  jetDxx X.ηm p ux mx uxx mxx - 2 * mtx * jetDx X.ξt p ux mx -
    mt * jetDxx X.ξt p ux mx uxx mxx - 2 * mxx * jetDx X.ξx p ux mx -
    mx * jetDxx X.ξx p ux mx uxx mxx

@[simp]
lemma zetaUt_apply (X : PointGenerator) (p : ℝ × ℝ × ℝ × ℝ) (ut mt ux : ℝ) :
    zetaUt X p ut mt ux =
      jetDt X.ηu p ut mt - ut * jetDt X.ξt p ut mt - ux * jetDt X.ξx p ut mt := by rfl

@[simp]
lemma zetaMt_apply (X : PointGenerator) (p : ℝ × ℝ × ℝ × ℝ) (ut mt mx : ℝ) :
    zetaMt X p ut mt mx =
      jetDt X.ηm p ut mt - mt * jetDt X.ξt p ut mt - mx * jetDt X.ξx p ut mt := by rfl

@[simp]
lemma zetaUx_apply (X : PointGenerator) (p : ℝ × ℝ × ℝ × ℝ) (ut ux mx : ℝ) :
    zetaUx X p ut ux mx =
      jetDx X.ηu p ux mx - ut * jetDx X.ξt p ux mx - ux * jetDx X.ξx p ux mx := by rfl

@[simp]
lemma zetaMx_apply (X : PointGenerator) (p : ℝ × ℝ × ℝ × ℝ) (mt ux mx : ℝ) :
    zetaMx X p mt ux mx =
      jetDx X.ηm p ux mx - mt * jetDx X.ξt p ux mx - mx * jetDx X.ξx p ux mx := by rfl

@[simp]
lemma zetaUxx_apply (X : PointGenerator) (p : ℝ × ℝ × ℝ × ℝ) (ut ux mx utx uxx mxx : ℝ) :
    zetaUxx X p ut ux mx utx uxx mxx =
      jetDxx X.ηu p ux mx uxx mxx - 2 * utx * jetDx X.ξt p ux mx -
        ut * jetDxx X.ξt p ux mx uxx mxx - 2 * uxx * jetDx X.ξx p ux mx -
        ux * jetDxx X.ξx p ux mx uxx mxx := by rfl

@[simp]
lemma zetaMxx_apply (X : PointGenerator) (p : ℝ × ℝ × ℝ × ℝ) (mt ux mx mtx uxx mxx : ℝ) :
    zetaMxx X p mt ux mx mtx uxx mxx =
      jetDxx X.ηm p ux mx uxx mxx - 2 * mtx * jetDx X.ξt p ux mx -
        mt * jetDxx X.ξt p ux mx uxx mxx - 2 * mxx * jetDx X.ξx p ux mx -
        mx * jetDxx X.ξx p ux mx uxx mxx := by rfl

/-! ### Determining Equations on the MFG PDE Manifold -/

/-- Elimination of `u_{xx}` from `F_1 = 0`: `u_{xx} = (-u_t + H(u_x) - f(m)) / ε`. -/
noncomputable def mfgUxxSubst (ε : ℝ) (H f : ℝ → ℝ) (m ut ux : ℝ) : ℝ :=
  (-ut + H ux - f m) / ε

/-- Elimination of `m_{xx}` from `F_2 = 0` and `F_1 = 0`:
`m_{xx} = (m_t - m_x H'(u_x) - m H''(u_x) u_{xx}) / ε`. -/
noncomputable def mfgMxxSubst (ε : ℝ) (H f : ℝ → ℝ) (m ut mt ux mx : ℝ) : ℝ :=
  (mt - mx * deriv H ux - m * deriv (deriv H) ux * mfgUxxSubst ε H f m ut ux) / ε

@[simp]
lemma mfgUxxSubst_apply (ε : ℝ) (H f : ℝ → ℝ) (m ut ux : ℝ) :
    mfgUxxSubst ε H f m ut ux = (-ut + H ux - f m) / ε := by rfl

@[simp]
lemma mfgMxxSubst_apply (ε : ℝ) (H f : ℝ → ℝ) (m ut mt ux mx : ℝ) :
    mfgMxxSubst ε H f m ut mt ux mx =
      (mt - mx * deriv H ux - m * deriv (deriv H) ux * mfgUxxSubst ε H f m ut ux) / ε := by rfl

/-- First determining expression `E_1 = X^{(2)}(F_1)|_{F_1=0, F_2=0}`. -/
noncomputable def detE1 (ε : ℝ) (H f : ℝ → ℝ) (X : PointGenerator)
    (p : ℝ × ℝ × ℝ × ℝ) (ut mt ux mx utx : ℝ) : ℝ :=
  -zetaUt X p ut mt ux -
    ε * zetaUxx X p ut ux mx utx (mfgUxxSubst ε H f p.2.2.2 ut ux)
      (mfgMxxSubst ε H f p.2.2.2 ut mt ux mx) +
    deriv H ux * zetaUx X p ut ux mx - deriv f p.2.2.2 * X.ηm p

/-- Second determining expression `E_2 = X^{(2)}(F_2)|_{F_1=0, F_2=0}`. -/
noncomputable def detE2 (ε : ℝ) (H f : ℝ → ℝ) (X : PointGenerator)
    (p : ℝ × ℝ × ℝ × ℝ) (ut mt ux mx utx mtx : ℝ) : ℝ :=
  zetaMt X p ut mt mx -
    ε * zetaMxx X p mt ux mx mtx (mfgUxxSubst ε H f p.2.2.2 ut ux)
      (mfgMxxSubst ε H f p.2.2.2 ut mt ux mx) -
    zetaMx X p mt ux mx * deriv H ux - mx * deriv (deriv H) ux * zetaUx X p ut ux mx -
    X.ηm p * deriv (deriv H) ux * mfgUxxSubst ε H f p.2.2.2 ut ux -
    p.2.2.2 * deriv (deriv (deriv H)) ux * zetaUx X p ut ux mx *
      mfgUxxSubst ε H f p.2.2.2 ut ux -
    p.2.2.2 * deriv (deriv H) ux *
      zetaUxx X p ut ux mx utx (mfgUxxSubst ε H f p.2.2.2 ut ux)
        (mfgMxxSubst ε H f p.2.2.2 ut mt ux mx)

lemma detE1_apply (ε : ℝ) (H f : ℝ → ℝ) (X : PointGenerator)
    (p : ℝ × ℝ × ℝ × ℝ) (ut mt ux mx utx : ℝ) :
    detE1 ε H f X p ut mt ux mx utx =
      -zetaUt X p ut mt ux -
        ε * zetaUxx X p ut ux mx utx (mfgUxxSubst ε H f p.2.2.2 ut ux)
          (mfgMxxSubst ε H f p.2.2.2 ut mt ux mx) +
        deriv H ux * zetaUx X p ut ux mx - deriv f p.2.2.2 * X.ηm p := by rfl

lemma detE2_apply (ε : ℝ) (H f : ℝ → ℝ) (X : PointGenerator)
    (p : ℝ × ℝ × ℝ × ℝ) (ut mt ux mx utx mtx : ℝ) :
    detE2 ε H f X p ut mt ux mx utx mtx =
      zetaMt X p ut mt mx -
        ε * zetaMxx X p mt ux mx mtx (mfgUxxSubst ε H f p.2.2.2 ut ux)
          (mfgMxxSubst ε H f p.2.2.2 ut mt ux mx) -
        zetaMx X p mt ux mx * deriv H ux - mx * deriv (deriv H) ux * zetaUx X p ut ux mx -
        X.ηm p * deriv (deriv H) ux * mfgUxxSubst ε H f p.2.2.2 ut ux -
        p.2.2.2 * deriv (deriv (deriv H)) ux * zetaUx X p ut ux mx *
          mfgUxxSubst ε H f p.2.2.2 ut ux -
        p.2.2.2 * deriv (deriv H) ux *
          zetaUxx X p ut ux mx utx (mfgUxxSubst ε H f p.2.2.2 ut ux)
            (mfgMxxSubst ε H f p.2.2.2 ut mt ux mx) := by rfl

/-- Infinitesimal Lie point symmetry criterion (`E_1 = 0` and `E_2 = 0` on the PDE manifold). -/
def IsLieSymmetry (ε : ℝ) (H f : ℝ → ℝ) (Ω : Set (ℝ × ℝ × ℝ × ℝ)) (I_H : Set ℝ)
    (X : PointGenerator) : Prop :=
  IsSmoothGenerator 3 Ω X ∧
    ∀ p ∈ Ω, ∀ ux ∈ I_H, ∀ ut mt mx utx mtx : ℝ,
      detE1 ε H f X p ut mt ux mx utx = 0 ∧ detE2 ε H f X p ut mt ux mx utx mtx = 0

lemma isLieSymmetry_def (ε : ℝ) (H f : ℝ → ℝ) (Ω : Set (ℝ × ℝ × ℝ × ℝ)) (I_H : Set ℝ)
    (X : PointGenerator) :
    IsLieSymmetry ε H f Ω I_H X =
      (IsSmoothGenerator 3 Ω X ∧
        ∀ p ∈ Ω, ∀ ux ∈ I_H, ∀ ut mt mx utx mtx : ℝ,
          detE1 ε H f X p ut mt ux mx utx = 0 ∧ detE2 ε H f X p ut mt ux mx utx mtx = 0) := by
  rfl

@[simp]
lemma isLieSymmetry_iff {ε : ℝ} {H f : ℝ → ℝ} {Ω : Set (ℝ × ℝ × ℝ × ℝ)} {I_H : Set ℝ}
    {X : PointGenerator} :
    IsLieSymmetry ε H f Ω I_H X ↔
      IsSmoothGenerator 3 Ω X ∧
        ∀ p ∈ Ω, ∀ ux ∈ I_H, ∀ ut mt mx utx mtx : ℝ,
          detE1 ε H f X p ut mt ux mx utx = 0 ∧ detE2 ε H f X p ut mt ux mx utx mtx = 0 := by
  rfl

/-! ### Variational/Divergence Symmetries and Noether Conservation Laws -/

/-- Prolonged action of `X` on the MFG Lagrangian plus divergence term minus gauge divergence:
`X^{(1)} L + L (D_t ξ^t + D_x ξ^x) - (D_t V^t + D_x V^x)`. -/
noncomputable def divSymResidual (ε : ℝ) (H F : ℝ → ℝ) (X : PointGenerator)
    (Vt Vx : ℝ × ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ × ℝ) (ut mt ux mx : ℝ) : ℝ :=
  (X.ηm p * (-ut + H ux - deriv F p.2.2.2) +
    zetaUt X p ut mt ux * (-p.2.2.2) +
    zetaUx X p ut ux mx * (ε * mx + p.2.2.2 * deriv H ux) +
    zetaMx X p mt ux mx * (ε * ux)) +
  mfgLagrangian ε H F p.1 p.2.1 p.2.2.1 p.2.2.2 ut mt ux mx *
    (jetDt X.ξt p ut mt + jetDx X.ξx p ux mx) -
  (jetDt Vt p ut mt + jetDx Vx p ux mx)

lemma divSymResidual_apply (ε : ℝ) (H F : ℝ → ℝ) (X : PointGenerator)
    (Vt Vx : ℝ × ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ × ℝ) (ut mt ux mx : ℝ) :
    divSymResidual ε H F X Vt Vx p ut mt ux mx =
      (X.ηm p * (-ut + H ux - deriv F p.2.2.2) +
        zetaUt X p ut mt ux * (-p.2.2.2) +
        zetaUx X p ut ux mx * (ε * mx + p.2.2.2 * deriv H ux) +
        zetaMx X p mt ux mx * (ε * ux)) +
      mfgLagrangian ε H F p.1 p.2.1 p.2.2.1 p.2.2.2 ut mt ux mx *
        (jetDt X.ξt p ut mt + jetDx X.ξx p ux mx) -
      (jetDt Vt p ut mt + jetDx Vx p ux mx) := by rfl

/-- Bessel–Hagen divergence symmetry criterion for the MFG Lagrangian with potentials `Vt, Vx`. -/
def IsDivergenceSymmetry (ε : ℝ) (H F : ℝ → ℝ) (Ω : Set (ℝ × ℝ × ℝ × ℝ)) (I_H : Set ℝ)
    (X : PointGenerator) (Vt Vx : ℝ × ℝ × ℝ × ℝ → ℝ) : Prop :=
  IsSmoothGenerator 3 Ω X ∧ ContDiffOn ℝ 3 Vt Ω ∧ ContDiffOn ℝ 3 Vx Ω ∧
    ∀ p ∈ Ω, ∀ ux ∈ I_H, ∀ ut mt mx : ℝ, divSymResidual ε H F X Vt Vx p ut mt ux mx = 0

/-- Variational symmetry criterion (divergence symmetry with zero gauge potentials). -/
def IsVariationalSymmetry (ε : ℝ) (H F : ℝ → ℝ) (Ω : Set (ℝ × ℝ × ℝ × ℝ)) (I_H : Set ℝ)
    (X : PointGenerator) : Prop :=
  IsDivergenceSymmetry ε H F Ω I_H X 0 0

lemma isDivergenceSymmetry_def (ε : ℝ) (H F : ℝ → ℝ) (Ω : Set (ℝ × ℝ × ℝ × ℝ)) (I_H : Set ℝ)
    (X : PointGenerator) (Vt Vx : ℝ × ℝ × ℝ × ℝ → ℝ) :
    IsDivergenceSymmetry ε H F Ω I_H X Vt Vx =
      (IsSmoothGenerator 3 Ω X ∧ ContDiffOn ℝ 3 Vt Ω ∧ ContDiffOn ℝ 3 Vx Ω ∧
        ∀ p ∈ Ω, ∀ ux ∈ I_H, ∀ ut mt mx : ℝ,
          divSymResidual ε H F X Vt Vx p ut mt ux mx = 0) := by rfl

lemma isVariationalSymmetry_def (ε : ℝ) (H F : ℝ → ℝ) (Ω : Set (ℝ × ℝ × ℝ × ℝ)) (I_H : Set ℝ)
    (X : PointGenerator) :
    IsVariationalSymmetry ε H F Ω I_H X = IsDivergenceSymmetry ε H F Ω I_H X 0 0 := by rfl

@[simp]
lemma isDivergenceSymmetry_iff {ε : ℝ} {H F : ℝ → ℝ} {Ω : Set (ℝ × ℝ × ℝ × ℝ)} {I_H : Set ℝ}
    {X : PointGenerator} {Vt Vx : ℝ × ℝ × ℝ × ℝ → ℝ} :
    IsDivergenceSymmetry ε H F Ω I_H X Vt Vx ↔
      IsSmoothGenerator 3 Ω X ∧ ContDiffOn ℝ 3 Vt Ω ∧ ContDiffOn ℝ 3 Vx Ω ∧
        ∀ p ∈ Ω, ∀ ux ∈ I_H, ∀ ut mt mx : ℝ,
          divSymResidual ε H F X Vt Vx p ut mt ux mx = 0 := by rfl

@[simp]
lemma isVariationalSymmetry_iff {ε : ℝ} {H F : ℝ → ℝ} {Ω : Set (ℝ × ℝ × ℝ × ℝ)} {I_H : Set ℝ}
    {X : PointGenerator} :
    IsVariationalSymmetry ε H F Ω I_H X ↔ IsDivergenceSymmetry ε H F Ω I_H X 0 0 := by rfl

/-- Time component `T^t` of the Noether conservation law for the MFG Lagrangian. -/
noncomputable def noetherTt (ε : ℝ) (H F : ℝ → ℝ) (X : PointGenerator)
    (u m : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  X.ξt (q.1, q.2, u q, m q) *
      mfgLagrangian ε H F q.1 q.2 (u q) (m q) (pt u q) (pt m q) (px u q) (px m q) +
    (X.ηu (q.1, q.2, u q, m q) - X.ξt (q.1, q.2, u q, m q) * pt u q -
      X.ξx (q.1, q.2, u q, m q) * px u q) * (-m q)

/-- Spatial component `T^x` of the Noether conservation law for the MFG Lagrangian. -/
noncomputable def noetherTx (ε : ℝ) (H F : ℝ → ℝ) (X : PointGenerator)
    (u m : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  X.ξx (q.1, q.2, u q, m q) *
      mfgLagrangian ε H F q.1 q.2 (u q) (m q) (pt u q) (pt m q) (px u q) (px m q) +
    (X.ηu (q.1, q.2, u q, m q) - X.ξt (q.1, q.2, u q, m q) * pt u q -
      X.ξx (q.1, q.2, u q, m q) * px u q) * (ε * px m q + m q * deriv H (px u q)) +
    (X.ηm (q.1, q.2, u q, m q) - X.ξt (q.1, q.2, u q, m q) * pt m q -
      X.ξx (q.1, q.2, u q, m q) * px m q) * (ε * px u q)

@[simp]
lemma noetherTt_apply (ε : ℝ) (H F : ℝ → ℝ) (X : PointGenerator)
    (u m : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    noetherTt ε H F X u m q =
      X.ξt (q.1, q.2, u q, m q) *
          mfgLagrangian ε H F q.1 q.2 (u q) (m q) (pt u q) (pt m q) (px u q) (px m q) +
        (X.ηu (q.1, q.2, u q, m q) - X.ξt (q.1, q.2, u q, m q) * pt u q -
          X.ξx (q.1, q.2, u q, m q) * px u q) * (-m q) := by rfl

@[simp]
lemma noetherTx_apply (ε : ℝ) (H F : ℝ → ℝ) (X : PointGenerator)
    (u m : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    noetherTx ε H F X u m q =
      X.ξx (q.1, q.2, u q, m q) *
          mfgLagrangian ε H F q.1 q.2 (u q) (m q) (pt u q) (pt m q) (px u q) (px m q) +
        (X.ηu (q.1, q.2, u q, m q) - X.ξt (q.1, q.2, u q, m q) * pt u q -
          X.ξx (q.1, q.2, u q, m q) * px u q) * (ε * px m q + m q * deriv H (px u q)) +
        (X.ηm (q.1, q.2, u q, m q) - X.ξt (q.1, q.2, u q, m q) * pt m q -
          X.ξx (q.1, q.2, u q, m q) * px m q) * (ε * px u q) := by rfl

/-- Local conservation law predicate `D_t[T^t] + D_x[T^x] = 0` on `U`. -/
def IsConservationLaw (Tt Tx : ℝ × ℝ → ℝ) (U : Set (ℝ × ℝ)) : Prop :=
  ∀ q ∈ U, pt Tt q + px Tx q = 0

lemma isConservationLaw_def (Tt Tx : ℝ × ℝ → ℝ) (U : Set (ℝ × ℝ)) :
    IsConservationLaw Tt Tx U = ∀ q ∈ U, pt Tt q + px Tx q = 0 := by rfl

@[simp]
lemma isConservationLaw_iff {Tt Tx : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)} :
    IsConservationLaw Tt Tx U ↔ ∀ q ∈ U, pt Tt q + px Tx q = 0 := by rfl

end

end Papers.arxiv_2305_06871
