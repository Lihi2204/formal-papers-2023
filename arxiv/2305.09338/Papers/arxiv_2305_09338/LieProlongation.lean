module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhammad Al-Zafar Khan, Mervlyn Moodley,
   Francesco Petruccione, "Soliton Solutions and Conservation Laws for a Self-interacting Scalar
   Field in \(\phi^{4}\) Theory", arXiv:2305.09338 (v1), https://arxiv.org/abs/2305.09338v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_09338.Defs
public import Papers.arxiv_2305_09338.LieSymmetries

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow

/-!
# Second-Order Jet Prolongation, Eq. `(D.3.4)` Erratum, and Standing Non-Vacuity

Formalization of Appendix D (`\label{LS}`, Eqs. `(D.1)`–`(D.5)`) of Khan, Moodley, and
Petruccione (`arXiv:2305.09338v1`) under standard Lean axioms, together with $(1+d)$-dimensional
global smooth non-constant `sech` soliton witnesses verifying non-vacuity of the standing PDE
hypotheses.

## Main declarations

* `Papers.arxiv_2305_09338.totalDerivX`, `Papers.arxiv_2305_09338.totalDerivT`,
  `Papers.arxiv_2305_09338.zetaX`, `Papers.arxiv_2305_09338.zetaT`,
  `Papers.arxiv_2305_09338.zetaXX`, `Papers.arxiv_2305_09338.zetaTT`,
  `Papers.arxiv_2305_09338.phi4JetResidual`,
  `Papers.arxiv_2305_09338.prolongation2Apply`: second-order prolongation operators on 2-jet
  coordinates, infinitesimal invariance of $\Phi^4$ under $\Gamma_1, \Gamma_2, \Gamma_3$
  (`prolongation2Apply_phi4_gamma1`, `_gamma2`, `_gamma3`), and refutation of the printed typo in
  Eq. `(D.3.4)` (`printedZetaXX`, `printedProlongation2_gamma3_counterexample`).
* `Papers.arxiv_2305_09338.sechSoliton`,
  `Papers.arxiv_2305_09338.standing_nonvacuity_nd`,
  `Papers.arxiv_2305_09338.standing_nonvacuity_1d`,
  `Papers.arxiv_2305_09338.standing_nonvacuity_2d`,
  `Papers.arxiv_2305_09338.standing_nonvacuity_3d`: smooth global non-constant $\Phi^4$
  soliton witnesses in $(1+d)$, $(1+1)$, $(2+1)$, and $(3+1)$ dimensions.

## Source correspondence

Read against `arXiv:2305.09338v1`: Appendix `\label{LS}`, Eqs. `\label{D.1}`–`\label{D.5}`.

## Formalization Notes

* Appendix `\label{LS}`, Eq. `(D.3.4)` prints the middle term of $\zeta_{xx}$ as
  $-D_x(\zeta_x)\phi_{xx}$ instead of $-D_x(\xi)\phi_{xx}$, which fails to preserve the
  $\Phi^4$ equation under $\Gamma_3$ even on the PDE locus `phi4JetResidual = 0`
  (`printedProlongation2_gamma3_counterexample`).
-/

public section

namespace Papers.arxiv_2305_09338

open Real
open scoped Topology

/-! ### Appendix D: Second-Order Prolongation Formulas and Eq. `(D.3.4)` Erratum -/

/-- Eq. `(D.4)` total derivative $D_x$ on 1-jet functions `F ((x, t, u), (ux, ut))`. -/
noncomputable def totalDerivX (F : (ℝ × ℝ × ℝ) × (ℝ × ℝ) → ℝ)
    (x t u ux ut uxx uxt : ℝ) : ℝ :=
  partialDir F ((1, 0, 0), (0, 0)) ((x, t, u), (ux, ut)) +
    ux * partialDir F ((0, 0, 1), (0, 0)) ((x, t, u), (ux, ut)) +
    uxx * partialDir F ((0, 0, 0), (1, 0)) ((x, t, u), (ux, ut)) +
    uxt * partialDir F ((0, 0, 0), (0, 1)) ((x, t, u), (ux, ut))

theorem totalDerivX_def (F : (ℝ × ℝ × ℝ) × (ℝ × ℝ) → ℝ) (x t u ux ut uxx uxt : ℝ) :
    totalDerivX F x t u ux ut uxx uxt =
      partialDir F ((1, 0, 0), (0, 0)) ((x, t, u), (ux, ut)) +
        ux * partialDir F ((0, 0, 1), (0, 0)) ((x, t, u), (ux, ut)) +
        uxx * partialDir F ((0, 0, 0), (1, 0)) ((x, t, u), (ux, ut)) +
        uxt * partialDir F ((0, 0, 0), (0, 1)) ((x, t, u), (ux, ut)) := by
  rfl

/-- Eq. `(D.4)` total derivative $D_t$ on 1-jet functions `F ((x, t, u), (ux, ut))`. -/
noncomputable def totalDerivT (F : (ℝ × ℝ × ℝ) × (ℝ × ℝ) → ℝ)
    (x t u ux ut uxt utt : ℝ) : ℝ :=
  partialDir F ((0, 1, 0), (0, 0)) ((x, t, u), (ux, ut)) +
    ut * partialDir F ((0, 0, 1), (0, 0)) ((x, t, u), (ux, ut)) +
    uxt * partialDir F ((0, 0, 0), (1, 0)) ((x, t, u), (ux, ut)) +
    utt * partialDir F ((0, 0, 0), (0, 1)) ((x, t, u), (ux, ut))

theorem totalDerivT_def (F : (ℝ × ℝ × ℝ) × (ℝ × ℝ) → ℝ) (x t u ux ut uxt utt : ℝ) :
    totalDerivT F x t u ux ut uxt utt =
      partialDir F ((0, 1, 0), (0, 0)) ((x, t, u), (ux, ut)) +
        ut * partialDir F ((0, 0, 1), (0, 0)) ((x, t, u), (ux, ut)) +
        uxt * partialDir F ((0, 0, 0), (1, 0)) ((x, t, u), (ux, ut)) +
        utt * partialDir F ((0, 0, 0), (0, 1)) ((x, t, u), (ux, ut)) := by
  rfl

@[simp]
theorem totalDerivX_lift0 (f : ℝ × ℝ × ℝ → ℝ) (x t u ux ut uxx uxt : ℝ)
    (hf : DifferentiableAt ℝ f (x, t, u)) :
    totalDerivX (fun j ↦ f j.1) x t u ux ut uxx uxt =
      partialDir f (1, 0, 0) (x, t, u) + ux * partialDir f (0, 0, 1) (x, t, u) := by
  have hf1 : partialDir (fun j : (ℝ × ℝ × ℝ) × (ℝ × ℝ) ↦ f j.1) ((1, 0, 0), (0, 0))
      ((x, t, u), (ux, ut)) = partialDir f (1, 0, 0) (x, t, u) :=
    partialDir_comp_clm (ContinuousLinearMap.fst ℝ (ℝ × ℝ × ℝ) (ℝ × ℝ)) hf
  have hf2 : partialDir (fun j : (ℝ × ℝ × ℝ) × (ℝ × ℝ) ↦ f j.1) ((0, 0, 1), (0, 0))
      ((x, t, u), (ux, ut)) = partialDir f (0, 0, 1) (x, t, u) :=
    partialDir_comp_clm (ContinuousLinearMap.fst ℝ (ℝ × ℝ × ℝ) (ℝ × ℝ)) hf
  have hf3 : partialDir (fun j : (ℝ × ℝ × ℝ) × (ℝ × ℝ) ↦ f j.1) ((0, 0, 0), (1, 0))
      ((x, t, u), (ux, ut)) = 0 := by
    have h : partialDir (fun j : (ℝ × ℝ × ℝ) × (ℝ × ℝ) ↦ f j.1) ((0, 0, 0), (1, 0))
        ((x, t, u), (ux, ut)) = partialDir f (0, 0, 0) (x, t, u) :=
      partialDir_comp_clm (ContinuousLinearMap.fst ℝ (ℝ × ℝ × ℝ) (ℝ × ℝ)) hf
    rw [h, partialDir_def]
    exact (fderiv ℝ f (x, t, u)).map_zero
  have hf4 : partialDir (fun j : (ℝ × ℝ × ℝ) × (ℝ × ℝ) ↦ f j.1) ((0, 0, 0), (0, 1))
      ((x, t, u), (ux, ut)) = 0 := by
    have h : partialDir (fun j : (ℝ × ℝ × ℝ) × (ℝ × ℝ) ↦ f j.1) ((0, 0, 0), (0, 1))
        ((x, t, u), (ux, ut)) = partialDir f (0, 0, 0) (x, t, u) :=
      partialDir_comp_clm (ContinuousLinearMap.fst ℝ (ℝ × ℝ × ℝ) (ℝ × ℝ)) hf
    rw [h, partialDir_def]
    exact (fderiv ℝ f (x, t, u)).map_zero
  rw [totalDerivX_def, hf1, hf2, hf3, hf4]
  ring

@[simp]
theorem totalDerivT_lift0 (f : ℝ × ℝ × ℝ → ℝ) (x t u ux ut uxt utt : ℝ)
    (hf : DifferentiableAt ℝ f (x, t, u)) :
    totalDerivT (fun j ↦ f j.1) x t u ux ut uxt utt =
      partialDir f (0, 1, 0) (x, t, u) + ut * partialDir f (0, 0, 1) (x, t, u) := by
  have hf1 : partialDir (fun j : (ℝ × ℝ × ℝ) × (ℝ × ℝ) ↦ f j.1) ((0, 1, 0), (0, 0))
      ((x, t, u), (ux, ut)) = partialDir f (0, 1, 0) (x, t, u) :=
    partialDir_comp_clm (ContinuousLinearMap.fst ℝ (ℝ × ℝ × ℝ) (ℝ × ℝ)) hf
  have hf2 : partialDir (fun j : (ℝ × ℝ × ℝ) × (ℝ × ℝ) ↦ f j.1) ((0, 0, 1), (0, 0))
      ((x, t, u), (ux, ut)) = partialDir f (0, 0, 1) (x, t, u) :=
    partialDir_comp_clm (ContinuousLinearMap.fst ℝ (ℝ × ℝ × ℝ) (ℝ × ℝ)) hf
  have hf3 : partialDir (fun j : (ℝ × ℝ × ℝ) × (ℝ × ℝ) ↦ f j.1) ((0, 0, 0), (1, 0))
      ((x, t, u), (ux, ut)) = 0 := by
    have h : partialDir (fun j : (ℝ × ℝ × ℝ) × (ℝ × ℝ) ↦ f j.1) ((0, 0, 0), (1, 0))
        ((x, t, u), (ux, ut)) = partialDir f (0, 0, 0) (x, t, u) :=
      partialDir_comp_clm (ContinuousLinearMap.fst ℝ (ℝ × ℝ × ℝ) (ℝ × ℝ)) hf
    rw [h, partialDir_def]
    exact (fderiv ℝ f (x, t, u)).map_zero
  have hf4 : partialDir (fun j : (ℝ × ℝ × ℝ) × (ℝ × ℝ) ↦ f j.1) ((0, 0, 0), (0, 1))
      ((x, t, u), (ux, ut)) = 0 := by
    have h : partialDir (fun j : (ℝ × ℝ × ℝ) × (ℝ × ℝ) ↦ f j.1) ((0, 0, 0), (0, 1))
        ((x, t, u), (ux, ut)) = partialDir f (0, 0, 0) (x, t, u) :=
      partialDir_comp_clm (ContinuousLinearMap.fst ℝ (ℝ × ℝ × ℝ) (ℝ × ℝ)) hf
    rw [h, partialDir_def]
    exact (fderiv ℝ f (x, t, u)).map_zero
  rw [totalDerivT_def, hf1, hf2, hf3, hf4]
  ring

/-- Total derivative `totalDerivX` matches `∂_x` along any `ContDiffAt ℝ 2` field `φ`. -/
theorem partialDir_comp_jet1_x (F : (ℝ × ℝ × ℝ) × (ℝ × ℝ) → ℝ) {φ : ℝ × ℝ → ℝ}
    {x t : ℝ} (hφ : ContDiffAt ℝ 2 φ (x, t))
    (hF : DifferentiableAt ℝ F
      ((x, t, φ (x, t)), (partialDir φ (1, 0) (x, t), partialDir φ (0, 1) (x, t)))) :
    partialDir (fun q : ℝ × ℝ ↦
        F ((q.1, q.2, φ q), (partialDir φ (1, 0) q, partialDir φ (0, 1) q))) (1, 0) (x, t) =
      totalDerivX F x t (φ (x, t)) (partialDir φ (1, 0) (x, t)) (partialDir φ (0, 1) (x, t))
        (partialDir (partialDir φ (1, 0)) (1, 0) (x, t))
        (partialDir (partialDir φ (0, 1)) (1, 0) (x, t)) := by
  let g : ℝ × ℝ → (ℝ × ℝ × ℝ) × (ℝ × ℝ) :=
    fun q ↦ ((q.1, q.2, φ q), (partialDir φ (1, 0) q, partialDir φ (0, 1) q))
  have hdφ : DifferentiableAt ℝ φ (x, t) := hφ.differentiableAt (by norm_num)
  have hdx : DifferentiableAt ℝ (partialDir φ (1, 0)) (x, t) := differentiableAt_partialDir hφ
  have hdt : DifferentiableAt ℝ (partialDir φ (0, 1)) (x, t) := differentiableAt_partialDir hφ
  have hg : HasFDerivAt g
      (((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
          ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod (fderiv ℝ φ (x, t)))).prod
        ((fderiv ℝ (partialDir φ (1, 0)) (x, t)).prod
          (fderiv ℝ (partialDir φ (0, 1)) (x, t)))) (x, t) :=
    ((hasFDerivAt_fst.prodMk (hasFDerivAt_snd.prodMk hdφ.hasFDerivAt))).prodMk
      (hdx.hasFDerivAt.prodMk hdt.hasFDerivAt)
  have hcomp : HasFDerivAt
      (fun q : ℝ × ℝ ↦ F ((q.1, q.2, φ q), (partialDir φ (1, 0) q, partialDir φ (0, 1) q)))
      ((fderiv ℝ F ((x, t, φ (x, t)),
        (partialDir φ (1, 0) (x, t), partialDir φ (0, 1) (x, t)))).comp
          (((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
              ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod (fderiv ℝ φ (x, t)))).prod
            ((fderiv ℝ (partialDir φ (1, 0)) (x, t)).prod
              (fderiv ℝ (partialDir φ (0, 1)) (x, t)))))
      (x, t) := hF.hasFDerivAt.comp (x, t) hg
  have hv : fderiv ℝ g (x, t) (1, 0) =
      ((1, 0, partialDir φ (1, 0) (x, t)),
        (partialDir (partialDir φ (1, 0)) (1, 0) (x, t),
         partialDir (partialDir φ (0, 1)) (1, 0) (x, t))) := by
    rw [hg.fderiv]
    refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ ?_)) (Prod.ext ?_ ?_) <;> simp [partialDir_def]
  have hsplit : ((1, 0, partialDir φ (1, 0) (x, t)),
        (partialDir (partialDir φ (1, 0)) (1, 0) (x, t),
         partialDir (partialDir φ (0, 1)) (1, 0) (x, t))) =
      (((1, 0, 0), (0, 0)) : (ℝ × ℝ × ℝ) × (ℝ × ℝ)) +
      partialDir φ (1, 0) (x, t) • (((0, 0, 1), (0, 0)) : (ℝ × ℝ × ℝ) × (ℝ × ℝ)) +
      partialDir (partialDir φ (1, 0)) (1, 0) (x, t) •
        (((0, 0, 0), (1, 0)) : (ℝ × ℝ × ℝ) × (ℝ × ℝ)) +
      partialDir (partialDir φ (0, 1)) (1, 0) (x, t) •
        (((0, 0, 0), (0, 1)) : (ℝ × ℝ × ℝ) × (ℝ × ℝ)) := by
    refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ ?_)) (Prod.ext ?_ ?_) <;> simp
  rw [partialDir_def, hcomp.fderiv, ContinuousLinearMap.comp_apply, ← hg.fderiv, hv, hsplit]
  simp only [map_add, map_smul, smul_eq_mul, totalDerivX_def, partialDir_def]

/-- Eq. `(D.3.2)`: first prolongation coefficient $\zeta_x$ for `(ξ, τ, η)`. -/
noncomputable def zetaX (ξ τ η : ℝ × ℝ × ℝ → ℝ) (j : (ℝ × ℝ × ℝ) × (ℝ × ℝ)) : ℝ :=
  totalDerivX (fun p ↦ η p.1) j.1.1 j.1.2.1 j.1.2.2 j.2.1 j.2.2 0 0 -
    totalDerivX (fun p ↦ ξ p.1) j.1.1 j.1.2.1 j.1.2.2 j.2.1 j.2.2 0 0 * j.2.1 -
    totalDerivX (fun p ↦ τ p.1) j.1.1 j.1.2.1 j.1.2.2 j.2.1 j.2.2 0 0 * j.2.2

theorem zetaX_def (ξ τ η : ℝ × ℝ × ℝ → ℝ) (j : (ℝ × ℝ × ℝ) × (ℝ × ℝ)) :
    zetaX ξ τ η j =
      totalDerivX (fun p ↦ η p.1) j.1.1 j.1.2.1 j.1.2.2 j.2.1 j.2.2 0 0 -
        totalDerivX (fun p ↦ ξ p.1) j.1.1 j.1.2.1 j.1.2.2 j.2.1 j.2.2 0 0 * j.2.1 -
        totalDerivX (fun p ↦ τ p.1) j.1.1 j.1.2.1 j.1.2.2 j.2.1 j.2.2 0 0 * j.2.2 := by
  rfl

/-- Eq. `(D.3.3)`: first prolongation coefficient $\zeta_t$ for `(ξ, τ, η)`. -/
noncomputable def zetaT (ξ τ η : ℝ × ℝ × ℝ → ℝ) (j : (ℝ × ℝ × ℝ) × (ℝ × ℝ)) : ℝ :=
  totalDerivT (fun p ↦ η p.1) j.1.1 j.1.2.1 j.1.2.2 j.2.1 j.2.2 0 0 -
    totalDerivT (fun p ↦ ξ p.1) j.1.1 j.1.2.1 j.1.2.2 j.2.1 j.2.2 0 0 * j.2.1 -
    totalDerivT (fun p ↦ τ p.1) j.1.1 j.1.2.1 j.1.2.2 j.2.1 j.2.2 0 0 * j.2.2

theorem zetaT_def (ξ τ η : ℝ × ℝ × ℝ → ℝ) (j : (ℝ × ℝ × ℝ) × (ℝ × ℝ)) :
    zetaT ξ τ η j =
      totalDerivT (fun p ↦ η p.1) j.1.1 j.1.2.1 j.1.2.2 j.2.1 j.2.2 0 0 -
        totalDerivT (fun p ↦ ξ p.1) j.1.1 j.1.2.1 j.1.2.2 j.2.1 j.2.2 0 0 * j.2.1 -
        totalDerivT (fun p ↦ τ p.1) j.1.1 j.1.2.1 j.1.2.2 j.2.1 j.2.2 0 0 * j.2.2 := by
  rfl

/-- Repaired Eq. `(D.3.4)`: second prolongation coefficient $\zeta_{xx}$ with `- D_x(ξ) * uxx`. -/
noncomputable def zetaXX (ξ τ η : ℝ × ℝ × ℝ → ℝ) (x t u ux ut uxx uxt : ℝ) : ℝ :=
  totalDerivX (zetaX ξ τ η) x t u ux ut uxx uxt -
    totalDerivX (fun p ↦ ξ p.1) x t u ux ut uxx uxt * uxx -
    totalDerivX (fun p ↦ τ p.1) x t u ux ut uxx uxt * uxt

theorem zetaXX_def (ξ τ η : ℝ × ℝ × ℝ → ℝ) (x t u ux ut uxx uxt : ℝ) :
    zetaXX ξ τ η x t u ux ut uxx uxt =
      totalDerivX (zetaX ξ τ η) x t u ux ut uxx uxt -
        totalDerivX (fun p ↦ ξ p.1) x t u ux ut uxx uxt * uxx -
        totalDerivX (fun p ↦ τ p.1) x t u ux ut uxx uxt * uxt := by
  rfl

/-- Printed Eq. `(D.3.4)` containing the typo `- D_x(ζ_x) * uxx` instead of `- D_x(ξ) * uxx`. -/
noncomputable def printedZetaXX (ξ τ η : ℝ × ℝ × ℝ → ℝ) (x t u ux ut uxx uxt : ℝ) : ℝ :=
  totalDerivX (zetaX ξ τ η) x t u ux ut uxx uxt -
    totalDerivX (zetaX ξ τ η) x t u ux ut uxx uxt * uxx -
    totalDerivX (fun p ↦ τ p.1) x t u ux ut uxx uxt * uxt

theorem printedZetaXX_def (ξ τ η : ℝ × ℝ × ℝ → ℝ) (x t u ux ut uxx uxt : ℝ) :
    printedZetaXX ξ τ η x t u ux ut uxx uxt =
      totalDerivX (zetaX ξ τ η) x t u ux ut uxx uxt -
        totalDerivX (zetaX ξ τ η) x t u ux ut uxx uxt * uxx -
        totalDerivX (fun p ↦ τ p.1) x t u ux ut uxx uxt * uxt := by
  rfl

/-- Eq. `(D.3.5)`: second prolongation coefficient $\zeta_{tt}$ for `(ξ, τ, η)`. -/
noncomputable def zetaTT (ξ τ η : ℝ × ℝ × ℝ → ℝ) (x t u ux ut uxt utt : ℝ) : ℝ :=
  totalDerivT (zetaT ξ τ η) x t u ux ut uxt utt -
    totalDerivT (fun p ↦ ξ p.1) x t u ux ut uxt utt * uxt -
    totalDerivT (fun p ↦ τ p.1) x t u ux ut uxt utt * utt

theorem zetaTT_def (ξ τ η : ℝ × ℝ × ℝ → ℝ) (x t u ux ut uxt utt : ℝ) :
    zetaTT ξ τ η x t u ux ut uxt utt =
      totalDerivT (zetaT ξ τ η) x t u ux ut uxt utt -
        totalDerivT (fun p ↦ ξ p.1) x t u ux ut uxt utt * uxt -
        totalDerivT (fun p ↦ τ p.1) x t u ux ut uxt utt * utt := by
  rfl

/-- Eq. `(D.1)` jet-bundle $\Phi^4$ PDE function `Θ((x,t,u),(ux,ut),(uxx,uxt,utt))`. -/
def phi4JetResidual (m c : ℝ) (j : (ℝ × ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ × ℝ)) : ℝ :=
  j.2.2.2.2 - j.2.2.1 + m ^ 2 * j.1.2.2 + c * j.1.2.2 ^ 3

theorem phi4JetResidual_def (m c : ℝ) (j : (ℝ × ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ × ℝ)) :
    phi4JetResidual m c j = j.2.2.2.2 - j.2.2.1 + m ^ 2 * j.1.2.2 + c * j.1.2.2 ^ 3 := by
  rfl

@[simp]
theorem phi4JetResidual_apply (m c x t u ux ut uxx uxt utt : ℝ) :
    phi4JetResidual m c ((x, t, u), (ux, ut), (uxx, uxt, utt)) =
      utt - uxx + m ^ 2 * u + c * u ^ 3 := by
  rfl

/-- Eq. `(D.5)`: action of $\mathrm{pr}^{[2]}\Gamma$ on a 2nd-order PDE `Θ` (repaired `(D.3.4)`). -/
noncomputable def prolongation2Apply
    (Θ : (ℝ × ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ × ℝ) → ℝ) (ξ τ η : ℝ × ℝ × ℝ → ℝ)
    (x t u ux ut uxx uxt utt : ℝ) : ℝ :=
  let j : (ℝ × ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ × ℝ) := ((x, t, u), (ux, ut), (uxx, uxt, utt))
  ξ (x, t, u) * partialDir Θ ((1, 0, 0), (0, 0), (0, 0, 0)) j +
    τ (x, t, u) * partialDir Θ ((0, 1, 0), (0, 0), (0, 0, 0)) j +
    η (x, t, u) * partialDir Θ ((0, 0, 1), (0, 0), (0, 0, 0)) j +
    zetaX ξ τ η ((x, t, u), (ux, ut)) * partialDir Θ ((0, 0, 0), (1, 0), (0, 0, 0)) j +
    zetaT ξ τ η ((x, t, u), (ux, ut)) * partialDir Θ ((0, 0, 0), (0, 1), (0, 0, 0)) j +
    zetaXX ξ τ η x t u ux ut uxx uxt * partialDir Θ ((0, 0, 0), (0, 0), (1, 0, 0)) j +
    zetaTT ξ τ η x t u ux ut uxt utt * partialDir Θ ((0, 0, 0), (0, 0), (0, 0, 1)) j

theorem prolongation2Apply_def
    (Θ : (ℝ × ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ × ℝ) → ℝ) (ξ τ η : ℝ × ℝ × ℝ → ℝ)
    (x t u ux ut uxx uxt utt : ℝ) :
    prolongation2Apply Θ ξ τ η x t u ux ut uxx uxt utt =
      let j : (ℝ × ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ × ℝ) := ((x, t, u), (ux, ut), (uxx, uxt, utt))
      ξ (x, t, u) * partialDir Θ ((1, 0, 0), (0, 0), (0, 0, 0)) j +
        τ (x, t, u) * partialDir Θ ((0, 1, 0), (0, 0), (0, 0, 0)) j +
        η (x, t, u) * partialDir Θ ((0, 0, 1), (0, 0), (0, 0, 0)) j +
        zetaX ξ τ η ((x, t, u), (ux, ut)) * partialDir Θ ((0, 0, 0), (1, 0), (0, 0, 0)) j +
        zetaT ξ τ η ((x, t, u), (ux, ut)) * partialDir Θ ((0, 0, 0), (0, 1), (0, 0, 0)) j +
        zetaXX ξ τ η x t u ux ut uxx uxt * partialDir Θ ((0, 0, 0), (0, 0), (1, 0, 0)) j +
        zetaTT ξ τ η x t u ux ut uxt utt * partialDir Θ ((0, 0, 0), (0, 0), (0, 0, 1)) j := by
  rfl

/-- Eq. `(D.5)` using the printed typo `printedZetaXX` from Eq. `(D.3.4)`. -/
noncomputable def printedProlongation2Apply
    (Θ : (ℝ × ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ × ℝ) → ℝ) (ξ τ η : ℝ × ℝ × ℝ → ℝ)
    (x t u ux ut uxx uxt utt : ℝ) : ℝ :=
  let j : (ℝ × ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ × ℝ) := ((x, t, u), (ux, ut), (uxx, uxt, utt))
  ξ (x, t, u) * partialDir Θ ((1, 0, 0), (0, 0), (0, 0, 0)) j +
    τ (x, t, u) * partialDir Θ ((0, 1, 0), (0, 0), (0, 0, 0)) j +
    η (x, t, u) * partialDir Θ ((0, 0, 1), (0, 0), (0, 0, 0)) j +
    zetaX ξ τ η ((x, t, u), (ux, ut)) * partialDir Θ ((0, 0, 0), (1, 0), (0, 0, 0)) j +
    zetaT ξ τ η ((x, t, u), (ux, ut)) * partialDir Θ ((0, 0, 0), (0, 1), (0, 0, 0)) j +
    printedZetaXX ξ τ η x t u ux ut uxx uxt * partialDir Θ ((0, 0, 0), (0, 0), (1, 0, 0)) j +
    zetaTT ξ τ η x t u ux ut uxt utt * partialDir Θ ((0, 0, 0), (0, 0), (0, 0, 1)) j

theorem printedProlongation2Apply_def
    (Θ : (ℝ × ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ × ℝ) → ℝ) (ξ τ η : ℝ × ℝ × ℝ → ℝ)
    (x t u ux ut uxx uxt utt : ℝ) :
    printedProlongation2Apply Θ ξ τ η x t u ux ut uxx uxt utt =
      let j : (ℝ × ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ × ℝ) := ((x, t, u), (ux, ut), (uxx, uxt, utt))
      ξ (x, t, u) * partialDir Θ ((1, 0, 0), (0, 0), (0, 0, 0)) j +
        τ (x, t, u) * partialDir Θ ((0, 1, 0), (0, 0), (0, 0, 0)) j +
        η (x, t, u) * partialDir Θ ((0, 0, 1), (0, 0), (0, 0, 0)) j +
        zetaX ξ τ η ((x, t, u), (ux, ut)) * partialDir Θ ((0, 0, 0), (1, 0), (0, 0, 0)) j +
        zetaT ξ τ η ((x, t, u), (ux, ut)) * partialDir Θ ((0, 0, 0), (0, 1), (0, 0, 0)) j +
        printedZetaXX ξ τ η x t u ux ut uxx uxt *
          partialDir Θ ((0, 0, 0), (0, 0), (1, 0, 0)) j +
        zetaTT ξ τ η x t u ux ut uxt utt * partialDir Θ ((0, 0, 0), (0, 0), (0, 0, 1)) j := by
  rfl

private theorem hasFDerivAt_phi4JetResidual (m c x t u ux ut uxx uxt utt : ℝ) :
    HasFDerivAt (phi4JetResidual m c)
      ((m ^ 2 + 3 * c * u ^ 2) •
          ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).comp
            (ContinuousLinearMap.fst ℝ (ℝ × ℝ × ℝ) ((ℝ × ℝ) × (ℝ × ℝ × ℝ))) +
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).comp
          ((ContinuousLinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ × ℝ)).comp
            (ContinuousLinearMap.snd ℝ (ℝ × ℝ × ℝ) ((ℝ × ℝ) × (ℝ × ℝ × ℝ)))) -
        (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp
          ((ContinuousLinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ × ℝ)).comp
            (ContinuousLinearMap.snd ℝ (ℝ × ℝ × ℝ) ((ℝ × ℝ) × (ℝ × ℝ × ℝ)))))
      ((x, t, u), (ux, ut), (uxx, uxt, utt)) := by
  let pU : ((ℝ × ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ × ℝ)) →L[ℝ] ℝ :=
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).comp
      (ContinuousLinearMap.fst ℝ (ℝ × ℝ × ℝ) ((ℝ × ℝ) × (ℝ × ℝ × ℝ)))
  let pXX : ((ℝ × ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ × ℝ)) →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp
      ((ContinuousLinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ × ℝ)).comp
        (ContinuousLinearMap.snd ℝ (ℝ × ℝ × ℝ) ((ℝ × ℝ) × (ℝ × ℝ × ℝ))))
  let pTT : ((ℝ × ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ × ℝ)) →L[ℝ] ℝ :=
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).comp
      ((ContinuousLinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ × ℝ)).comp
        (ContinuousLinearMap.snd ℝ (ℝ × ℝ × ℝ) ((ℝ × ℝ) × (ℝ × ℝ × ℝ))))
  have hpow : HasFDerivAt (fun j ↦ c * pU j ^ 3) ((3 * c * u ^ 2) • pU)
      ((x, t, u), (ux, ut), (uxx, uxt, utt)) := by
    have hp := (pU.hasFDerivAt (x := ((x, t, u), (ux, ut), (uxx, uxt, utt)))).pow 3
    convert hp.const_mul c using 1
    refine ContinuousLinearMap.ext fun v ↦ ?_
    simp [pU, smul_eq_mul]
    ring
  have hlin : HasFDerivAt (fun j ↦ pTT j - pXX j + m ^ 2 * pU j)
      (pTT - pXX + m ^ 2 • pU) ((x, t, u), (ux, ut), (uxx, uxt, utt)) :=
    (pTT.hasFDerivAt.sub pXX.hasFDerivAt).add (pU.hasFDerivAt.const_mul (m ^ 2))
  have hderiv : (m ^ 2 + 3 * c * u ^ 2) • pU + pTT - pXX =
      (pTT - pXX + m ^ 2 • pU) + (3 * c * u ^ 2) • pU := by
    refine ContinuousLinearMap.ext fun v ↦ ?_
    simp only [FunLike.coe_sub, FunLike.coe_add, FunLike.coe_smul, Pi.sub_apply, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    ring
  rw [hderiv]
  exact hlin.add hpow

private theorem prolongation2Apply_phi4_eq (m c : ℝ) (ξ τ η : ℝ × ℝ × ℝ → ℝ)
    (x t u ux ut uxx uxt utt : ℝ) :
    prolongation2Apply (phi4JetResidual m c) ξ τ η x t u ux ut uxx uxt utt =
      η (x, t, u) * (m ^ 2 + 3 * c * u ^ 2) +
        zetaTT ξ τ η x t u ux ut uxt utt - zetaXX ξ τ η x t u ux ut uxx uxt := by
  have hf := (hasFDerivAt_phi4JetResidual m c x t u ux ut uxx uxt utt).fderiv
  simp only [prolongation2Apply_def, partialDir_def, hf]
  simp only [FunLike.coe_sub, FunLike.coe_add, FunLike.coe_smul,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

private theorem printedProlongation2Apply_phi4_eq (m c : ℝ) (ξ τ η : ℝ × ℝ × ℝ → ℝ)
    (x t u ux ut uxx uxt utt : ℝ) :
    printedProlongation2Apply (phi4JetResidual m c) ξ τ η x t u ux ut uxx uxt utt =
      η (x, t, u) * (m ^ 2 + 3 * c * u ^ 2) +
        zetaTT ξ τ η x t u ux ut uxt utt - printedZetaXX ξ τ η x t u ux ut uxx uxt := by
  have hf := (hasFDerivAt_phi4JetResidual m c x t u ux ut uxx uxt utt).fderiv
  simp only [printedProlongation2Apply_def, partialDir_def, hf]
  simp only [FunLike.coe_sub, FunLike.coe_add, FunLike.coe_smul,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

private theorem totalDerivX_const (c x t u ux ut uxx uxt : ℝ) :
    totalDerivX (fun _ ↦ c) x t u ux ut uxx uxt = 0 := by
  simp [totalDerivX_def, partialDir_const]

private theorem totalDerivT_const (c x t u ux ut uxt utt : ℝ) :
    totalDerivT (fun _ ↦ c) x t u ux ut uxt utt = 0 := by
  simp [totalDerivT_def, partialDir_const]

private theorem zetaX_const (a b d : ℝ) (j : (ℝ × ℝ × ℝ) × (ℝ × ℝ)) :
    zetaX (fun _ ↦ a) (fun _ ↦ b) (fun _ ↦ d) j = 0 := by
  rw [zetaX_def, totalDerivX_const, totalDerivX_const, totalDerivX_const]
  ring

private theorem zetaT_const (a b d : ℝ) (j : (ℝ × ℝ × ℝ) × (ℝ × ℝ)) :
    zetaT (fun _ ↦ a) (fun _ ↦ b) (fun _ ↦ d) j = 0 := by
  rw [zetaT_def, totalDerivT_const, totalDerivT_const, totalDerivT_const]
  ring

/-- Eq. `(D.5)` infinitesimal invariance of $\Phi^4$ under `Γ₁` (`ξ = 1, τ = 0, η = 0`). -/
theorem prolongation2Apply_phi4_gamma1 (m c x t u ux ut uxx uxt utt : ℝ) :
    prolongation2Apply (phi4JetResidual m c)
      (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0) x t u ux ut uxx uxt utt = 0 := by
  rw [prolongation2Apply_phi4_eq, zetaXX_def, zetaTT_def]
  have hzx : zetaX (fun _ : ℝ × ℝ × ℝ ↦ (1 : ℝ)) (fun _ ↦ 0) (fun _ ↦ 0) = fun _ ↦ 0 :=
    funext (zetaX_const 1 0 0)
  have hzt : zetaT (fun _ : ℝ × ℝ × ℝ ↦ (1 : ℝ)) (fun _ ↦ 0) (fun _ ↦ 0) = fun _ ↦ 0 :=
    funext (zetaT_const 1 0 0)
  simp only [hzx, hzt, totalDerivX_const, totalDerivT_const]
  ring

/-- Eq. `(D.5)` infinitesimal invariance of $\Phi^4$ under `Γ₂` (`ξ = 0, τ = 1, η = 0`). -/
theorem prolongation2Apply_phi4_gamma2 (m c x t u ux ut uxx uxt utt : ℝ) :
    prolongation2Apply (phi4JetResidual m c)
      (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 0) x t u ux ut uxx uxt utt = 0 := by
  rw [prolongation2Apply_phi4_eq, zetaXX_def, zetaTT_def]
  have hzx : zetaX (fun _ : ℝ × ℝ × ℝ ↦ (0 : ℝ)) (fun _ ↦ 1) (fun _ ↦ 0) = fun _ ↦ 0 :=
    funext (zetaX_const 0 1 0)
  have hzt : zetaT (fun _ : ℝ × ℝ × ℝ ↦ (0 : ℝ)) (fun _ ↦ 1) (fun _ ↦ 0) = fun _ ↦ 0 :=
    funext (zetaT_const 0 1 0)
  simp only [hzx, hzt, totalDerivX_const, totalDerivT_const]
  ring

private def gamma3Xi : ℝ × ℝ × ℝ → ℝ := fun p ↦ p.2.1
private def gamma3Tau : ℝ × ℝ × ℝ → ℝ := fun p ↦ p.1

private theorem differentiableAt_gamma3Xi (p : ℝ × ℝ × ℝ) : DifferentiableAt ℝ gamma3Xi p :=
  ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).differentiableAt

private theorem differentiableAt_gamma3Tau (p : ℝ × ℝ × ℝ) : DifferentiableAt ℝ gamma3Tau p :=
  (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).differentiableAt

private theorem partialDir_gamma3Xi (v p : ℝ × ℝ × ℝ) :
    partialDir gamma3Xi v p = v.2.1 :=
  partialDir_clm ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) v p

private theorem partialDir_gamma3Tau (v p : ℝ × ℝ × ℝ) :
    partialDir gamma3Tau v p = v.1 :=
  partialDir_clm (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) v p

private theorem partialDir_neg_ut (v j : (ℝ × ℝ × ℝ) × (ℝ × ℝ)) :
    partialDir (fun k : (ℝ × ℝ × ℝ) × (ℝ × ℝ) ↦ -k.2.2) v j = -v.2.2 := by
  rw [partialDir_neg (fun k : (ℝ × ℝ × ℝ) × (ℝ × ℝ) ↦ k.2.2) v j]
  have h : partialDir
      ⇑((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ (ℝ × ℝ × ℝ) (ℝ × ℝ)))
      v j = v.2.2 := by
    rw [partialDir_clm]
    rfl
  exact congrArg Neg.neg h

private theorem partialDir_neg_ux (v j : (ℝ × ℝ × ℝ) × (ℝ × ℝ)) :
    partialDir (fun k : (ℝ × ℝ × ℝ) × (ℝ × ℝ) ↦ -k.2.1) v j = -v.2.1 := by
  rw [partialDir_neg (fun k : (ℝ × ℝ × ℝ) × (ℝ × ℝ) ↦ k.2.1) v j]
  have h : partialDir
      ⇑((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ (ℝ × ℝ × ℝ) (ℝ × ℝ)))
      v j = v.2.1 := by
    rw [partialDir_clm]
    rfl
  exact congrArg Neg.neg h

private theorem zetaX_gamma3 :
    zetaX gamma3Xi gamma3Tau (fun _ ↦ 0) = fun j ↦ -j.2.2 := by
  ext j
  rw [zetaX_def, totalDerivX_lift0 _ _ _ _ _ _ _ _ (differentiableAt_const _),
    totalDerivX_lift0 _ _ _ _ _ _ _ _ (differentiableAt_gamma3Xi _),
    totalDerivX_lift0 _ _ _ _ _ _ _ _ (differentiableAt_gamma3Tau _)]
  simp only [partialDir_const, partialDir_gamma3Xi, partialDir_gamma3Tau]
  ring

private theorem zetaT_gamma3 :
    zetaT gamma3Xi gamma3Tau (fun _ ↦ 0) = fun j ↦ -j.2.1 := by
  ext j
  rw [zetaT_def, totalDerivT_lift0 _ _ _ _ _ _ _ _ (differentiableAt_const _),
    totalDerivT_lift0 _ _ _ _ _ _ _ _ (differentiableAt_gamma3Xi _),
    totalDerivT_lift0 _ _ _ _ _ _ _ _ (differentiableAt_gamma3Tau _)]
  simp only [partialDir_const, partialDir_gamma3Xi, partialDir_gamma3Tau]
  ring

private theorem totalDerivX_zetaX_gamma3 (x t u ux ut uxx uxt : ℝ) :
    totalDerivX (zetaX gamma3Xi gamma3Tau (fun _ ↦ 0)) x t u ux ut uxx uxt = -uxt := by
  rw [zetaX_gamma3, totalDerivX_def]
  simp only [partialDir_neg_ut]
  ring

private theorem totalDerivT_zetaT_gamma3 (x t u ux ut uxt utt : ℝ) :
    totalDerivT (zetaT gamma3Xi gamma3Tau (fun _ ↦ 0)) x t u ux ut uxt utt = -uxt := by
  rw [zetaT_gamma3, totalDerivT_def]
  simp only [partialDir_neg_ux]
  ring

theorem zetaXX_gamma3_eq (x t u ux ut uxx uxt : ℝ) :
    zetaXX (fun p ↦ p.2.1) (fun p ↦ p.1) (fun _ ↦ 0) x t u ux ut uxx uxt = -2 * uxt := by
  change zetaXX gamma3Xi gamma3Tau (fun _ ↦ 0) x t u ux ut uxx uxt = -2 * uxt
  rw [zetaXX_def, totalDerivX_zetaX_gamma3,
    totalDerivX_lift0 _ _ _ _ _ _ _ _ (differentiableAt_gamma3Xi _),
    totalDerivX_lift0 _ _ _ _ _ _ _ _ (differentiableAt_gamma3Tau _)]
  simp only [partialDir_gamma3Xi, partialDir_gamma3Tau]
  ring

theorem zetaTT_gamma3_eq (x t u ux ut uxt utt : ℝ) :
    zetaTT (fun p ↦ p.2.1) (fun p ↦ p.1) (fun _ ↦ 0) x t u ux ut uxt utt = -2 * uxt := by
  change zetaTT gamma3Xi gamma3Tau (fun _ ↦ 0) x t u ux ut uxt utt = -2 * uxt
  rw [zetaTT_def, totalDerivT_zetaT_gamma3,
    totalDerivT_lift0 _ _ _ _ _ _ _ _ (differentiableAt_gamma3Xi _),
    totalDerivT_lift0 _ _ _ _ _ _ _ _ (differentiableAt_gamma3Tau _)]
  simp only [partialDir_gamma3Xi, partialDir_gamma3Tau]
  ring

/-- Eq. `(D.5)` infinitesimal invariance of $\Phi^4$ under `Γ₃` (`ξ = t, τ = x, η = 0`) using the
repaired prolongation coefficient `zetaXX`. -/
theorem prolongation2Apply_phi4_gamma3 (m c x t u ux ut uxx uxt utt : ℝ) :
    prolongation2Apply (phi4JetResidual m c)
      (fun p ↦ p.2.1) (fun p ↦ p.1) (fun _ ↦ 0) x t u ux ut uxx uxt utt = 0 := by
  rw [prolongation2Apply_phi4_eq, zetaXX_gamma3_eq, zetaTT_gamma3_eq]
  ring

/-- Explicit evaluation of printed Eq. `(D.3.4)` on `Γ₃`. -/
theorem printedZetaXX_gamma3_eq (x t u ux ut uxx uxt : ℝ) :
    printedZetaXX (fun p ↦ p.2.1) (fun p ↦ p.1) (fun _ ↦ 0) x t u ux ut uxx uxt =
      -2 * uxt + uxt * uxx := by
  change printedZetaXX gamma3Xi gamma3Tau (fun _ ↦ 0) x t u ux ut uxx uxt =
    -2 * uxt + uxt * uxx
  rw [printedZetaXX_def, totalDerivX_zetaX_gamma3,
    totalDerivX_lift0 _ _ _ _ _ _ _ _ (differentiableAt_gamma3Tau _)]
  simp only [partialDir_gamma3Tau]
  ring

theorem printedProlongation2Apply_phi4_gamma3_eq (m c x t u ux ut uxx uxt utt : ℝ) :
    printedProlongation2Apply (phi4JetResidual m c)
      (fun p ↦ p.2.1) (fun p ↦ p.1) (fun _ ↦ 0) x t u ux ut uxx uxt utt = -(uxt * uxx) := by
  rw [printedProlongation2Apply_phi4_eq, printedZetaXX_gamma3_eq, zetaTT_gamma3_eq]
  ring

/-- Erratum refuting the printed typo `- D_x(ζ_x) φ_{xx}` in Eq. `(D.3.4)`: even on the
$\Phi^4$ PDE locus `phi4JetResidual m c = 0`, `Γ₃` fails Eq. `(D.5)` at `ux = uxx = uxt = utt = 1`.
-/
theorem printedProlongation2_gamma3_counterexample (m c : ℝ) :
    ∃ x t u ux ut uxx uxt utt : ℝ,
      phi4JetResidual m c ((x, t, u), (ux, ut), (uxx, uxt, utt)) = 0 ∧
      printedProlongation2Apply (phi4JetResidual m c)
        (fun p ↦ p.2.1) (fun p ↦ p.1) (fun _ ↦ 0) x t u ux ut uxx uxt utt ≠ 0 := by
  refine ⟨0, 0, 0, 1, 0, 1, 1, 1, ?_, ?_⟩
  · simp
  · rw [printedProlongation2Apply_phi4_gamma3_eq]
    norm_num

/-! ### Standing-Hypothesis Non-Vacuity Witnesses -/

/-- Smooth global `sech` soliton `φ(t, x) = √2 / cosh(x_0)` on `MinkowskiSpace d` for `d ≥ 1`. -/
noncomputable def sechSoliton (d : ℕ) [NeZero d] (p : MinkowskiSpace d) : ℝ :=
  sechProfile (p.2 0)

theorem sechSoliton_def (d : ℕ) [NeZero d] (p : MinkowskiSpace d) :
    sechSoliton d p = sechProfile (p.2 0) := by
  rfl

theorem contDiff_sechSoliton (d : ℕ) [NeZero d] : ContDiff ℝ ⊤ (sechSoliton d) := by
  have hsol : sechSoliton d = fun p ↦ sechProfile (spaceCoordCLM (0 : Fin d) p) := by
    ext p
    simp [sechSoliton_def]
  rw [hsol]
  exact contDiff_sechProfile.comp (spaceCoordCLM (0 : Fin d)).contDiff

theorem sechSoliton_nonconstant (d : ℕ) [NeZero d] :
    sechSoliton d (spaceDir 0) ≠ sechSoliton d 0 := by
  have h1 : (spaceDir (0 : Fin d)).2 0 = 1 := by
    rw [← spaceCoordCLM_apply, spaceCoordCLM_spaceDir]
    simp
  have h0 : (0 : MinkowskiSpace d).2 0 = 0 := rfl
  rw [sechSoliton_def, sechSoliton_def, h1, h0, sechProfile_def, sechProfile_def, Real.cosh_zero]
  have hcosh1 : 1 < Real.cosh 1 := by
    have hsq : Real.cosh 1 ^ 2 - Real.sinh 1 ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq 1
    have hsinh : 0 < Real.sinh 1 := by
      have hexp : Real.exp (-1) < Real.exp 1 := Real.exp_lt_exp.mpr (by norm_num)
      rw [Real.sinh_eq]
      linarith
    nlinarith [Real.cosh_pos 1]
  have hinv : (Real.cosh 1)⁻¹ < (1 : ℝ)⁻¹ := by
    rw [inv_one]
    exact inv_lt_one_of_one_lt₀ hcosh1
  have hsqrt : 0 < Real.sqrt 2 := by positivity
  exact ne_of_lt (by simpa using mul_lt_mul_of_pos_left hinv hsqrt)

theorem isPhi4Sol_sechSoliton (d : ℕ) [NeZero d] (p : MinkowskiSpace d) :
    IsPhi4Sol d 1 (-1) (sechSoliton d) p := by
  have hsol : sechSoliton d = fun q ↦ sechProfile (spaceCoordCLM (0 : Fin d) q) := by
    ext q
    simp [sechSoliton_def]
  have hdt1 : dt (sechSoliton d) = fun _ ↦ 0 := by
    ext q
    rw [dt_apply, hsol, partialDir_comp_linear_real (spaceCoordCLM (0 : Fin d))
      (contDiff_sechProfile.differentiable (by simp) _), spaceCoordCLM_timeDir, zero_smul]
  have hdt2 : dt (dt (sechSoliton d)) p = 0 := by
    rw [dt_apply, hdt1]
    simp
  have hdspace_other : ∀ i : Fin d, i ≠ 0 →
      dspace (dspace (sechSoliton d) i) i p = 0 := by
    intro i hi
    have hdi : dspace (sechSoliton d) i = fun _ ↦ 0 := by
      ext q
      rw [dspace_apply, hsol, partialDir_comp_linear_real (spaceCoordCLM (0 : Fin d))
        (contDiff_sechProfile.differentiable (by simp) _), spaceCoordCLM_spaceDir,
        ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hi), zero_smul]
    rw [dspace_apply, hdi]
    simp
  have hdspace_zero : dspace (dspace (sechSoliton d) 0) 0 p =
      deriv (deriv sechProfile) (p.2 0) := by
    have hd0 : dspace (sechSoliton d) 0 =
        fun q ↦ deriv sechProfile (spaceCoordCLM (0 : Fin d) q) := by
      ext q
      rw [dspace_apply, hsol, partialDir_comp_linear_real (spaceCoordCLM (0 : Fin d))
        (contDiff_sechProfile.differentiable (by simp) _), spaceCoordCLM_spaceDir,
        ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), one_smul]
    rw [dspace_apply, hd0, partialDir_comp_linear_real (spaceCoordCLM (0 : Fin d))
      (differentiableAt_deriv_sechProfile _), spaceCoordCLM_spaceDir,
      ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), one_smul, spaceCoordCLM_apply]
  have hsum : ∑ i : Fin d, dspace (dspace (sechSoliton d) i) i p =
      deriv (deriv sechProfile) (p.2 0) := by
    rw [Finset.sum_eq_single 0]
    · exact hdspace_zero
    · intro i _ hi
      exact hdspace_other i hi
    · intro hmem
      exact absurd (Finset.mem_univ 0) hmem
  rw [isPhi4Sol_iff, phi4Residual_def, dalembert_def, hdt2, hsum, deriv_deriv_sechProfile,
    sechSoliton_def]
  ring

/-- Joint non-vacuity in $(1+d)$ dimensions for any `d ≥ 1`. -/
theorem standing_nonvacuity_nd (d : ℕ) [NeZero d] :
    ∃ φ : MinkowskiSpace d → ℝ, ContDiff ℝ 2 φ ∧ (∃ p q, φ p ≠ φ q) ∧
      ∀ p, IsPhi4Sol d 1 (-1) φ p :=
  ⟨sechSoliton d, (contDiff_sechSoliton d).of_le (by simp),
    ⟨spaceDir 0, 0, sechSoliton_nonconstant d⟩, isPhi4Sol_sechSoliton d⟩

/-- Standing-hypothesis non-vacuity in $(1+1)$ dimensions (`d = 1, m = 1, c = -1`). -/
theorem standing_nonvacuity_1d :
    ∃ φ : MinkowskiSpace 1 → ℝ, ContDiff ℝ 2 φ ∧ (∃ p q, φ p ≠ φ q) ∧
      ∀ p, IsPhi4Sol 1 1 (-1) φ p :=
  standing_nonvacuity_nd 1

/-- Standing-hypothesis non-vacuity in $(2+1)$ dimensions (`d = 2, m = 1, c = -1`). -/
theorem standing_nonvacuity_2d :
    ∃ φ : MinkowskiSpace 2 → ℝ, ContDiff ℝ 2 φ ∧ (∃ p q, φ p ≠ φ q) ∧
      ∀ p, IsPhi4Sol 2 1 (-1) φ p :=
  standing_nonvacuity_nd 2

/-- Standing-hypothesis non-vacuity in $(3+1)$ dimensions (`d = 3, m = 1, c = -1`). -/
theorem standing_nonvacuity_3d :
    ∃ φ : MinkowskiSpace 3 → ℝ, ContDiff ℝ 2 φ ∧ (∃ p q, φ p ≠ φ q) ∧
      ∀ p, IsPhi4Sol 3 1 (-1) φ p :=
  standing_nonvacuity_nd 3

end Papers.arxiv_2305_09338

end
