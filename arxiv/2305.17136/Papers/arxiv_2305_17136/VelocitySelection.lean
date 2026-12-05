module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Federico Talamucci, "A simple approach to
   nonlinear nonholonomic systems with several examples", arXiv:2305.17136 (v1),
   https://arxiv.org/abs/2305.17136. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Hamiltonian.Nonholonomic.Basic
public import PaperLib.Dynamics.Hamiltonian.Nonholonomic.Nonlinear
public import Papers.arxiv_2305_17136.AmbientMechanics
public import Papers.arxiv_2305_17136.VirtualDisplacements
public import Papers.arxiv_2305_17136.KineticProjection
public import Papers.arxiv_2305_17136.VoronecEquations

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Selection of Independent Velocities and Transformation of Equations (Proposition 2)

Formalizes Section 3.2 of Talamucci's paper `arXiv:2305.17136v1`: permuted explicit constraints,
four-block velocity splitting,
the block-structured transposed Jacobian `velChangeJacobianT` including
`\ell = 0` and `\ell = m`, and Proposition 2 in both ambient Newtonian and
pure Voronec LHS forms.

## Main declarations

- `Papers.arxiv_2305_17136.permVec`, `Papers.arxiv_2305_17136.permFirst`,
  `Papers.arxiv_2305_17136.permLast`, `Papers.arxiv_2305_17136.permParam`,
  `Papers.arxiv_2305_17136.permAlpha`, `Papers.arxiv_2305_17136.permConstraint`,
  `Papers.arxiv_2305_17136.embedPerm`, `Papers.arxiv_2305_17136.velChangeMap`:
  coordinate-permutation framework and permuted explicit constraints.
- `Papers.arxiv_2305_17136.IsSplitPerm`, `Papers.arxiv_2305_17136.splitPerm`,
  `Papers.arxiv_2305_17136.velChangeMap_eq_of_lt`,
  `Papers.arxiv_2305_17136.velChangeMap_eq_of_le`,
  `Papers.arxiv_2305_17136.alpha_eq_alphaSig_of_lt`,
  `Papers.arxiv_2305_17136.permFirst_addCases_eq_of_lt`,
  `Papers.arxiv_2305_17136.permFirst_addCases_eq_of_le`:
  four-block velocity splitting.
- `Papers.arxiv_2305_17136.velChangeJacobianT`,
  `Papers.arxiv_2305_17136.velChangeJacobianT_eq_block`,
  `Papers.arxiv_2305_17136.velChangeJacobianT_reindex_eq_fromBlocks`,
  `Papers.arxiv_2305_17136.velChangeJacobianT_eq_one_of_eq`,
  `Papers.arxiv_2305_17136.velChangeJacobianT_eq_of_zero`:
  block-structured Jacobian and extreme cases `\ell = m`, `\ell = 0`.
- `Papers.arxiv_2305_17136.permutedNNCTangentVec`,
  `Papers.arxiv_2305_17136.nncEquationResidual`,
  `Papers.arxiv_2305_17136.permutedNNCEquationResidual`,
  `Papers.arxiv_2305_17136.permutedNNC_equations_eq_mulVec`,
  `Papers.arxiv_2305_17136.voronecResidual`,
  `Papers.arxiv_2305_17136.voronecEquationsResidual_permuted_eq_mulVec`:
  Proposition 2 in ambient Newtonian and pure Voronec LHS forms.

## Source correspondence

`nonolesempi.tex`, Section 3.2 (lines 1839–1929).

## Formalization Notes

- `nonolesempi.tex:1877`: `\alpha^{(\sigma)}_{\sigma_{h+1}}, \dots, \alpha^{(\sigma)}_{\sigma_k}`
  has extraneous `\sigma` subscripts for `\alpha^{(\sigma)}_{h+1}, \dots, \alpha^{(\sigma)}_k`.
- `nonolesempi.tex:1926`: summation dummy index written `i=1` instead of `r=1`.
-/

public section

namespace Papers.arxiv_2305_17136

open PaperLib.Dynamics
open scoped Matrix Topology

section CoordinatePermutations

variable {D m κ n : ℕ}

/-- Permutes coordinates of `v : Fin n → ℝ` via `σ : Equiv.Perm (Fin n)`. -/
def permVec (σ : Equiv.Perm (Fin n)) (v : Fin n → ℝ) : Fin n → ℝ := fun j ↦ v (σ j)

theorem permVec_def (σ : Equiv.Perm (Fin n)) (v : Fin n → ℝ) :
    permVec σ v = fun j ↦ v (σ j) := by rfl

@[simp] theorem permVec_apply (σ : Equiv.Perm (Fin n)) (v : Fin n → ℝ) (j : Fin n) :
    permVec σ v j = v (σ j) := by rfl

@[simp] theorem permVec_symm_permVec (σ : Equiv.Perm (Fin n)) (v : Fin n → ℝ) :
    permVec σ.symm (permVec σ v) = v := by ext j; simp

@[simp] theorem permVec_permVec_symm (σ : Equiv.Perm (Fin n)) (v : Fin n → ℝ) :
    permVec σ (permVec σ.symm v) = v := by ext j; simp

private def permVecCLM (σ : Equiv.Perm (Fin n)) : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) where
  toFun := permVec σ
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_pi fun j ↦ continuous_apply (σ j)

private lemma permVecCLM_apply (σ : Equiv.Perm (Fin n)) (v : Fin n → ℝ) :
    permVecCLM σ v = permVec σ v := rfl

private lemma permVecCLM_single (σ : Equiv.Perm (Fin n)) (j : Fin n) :
    permVecCLM σ (Pi.single j (1 : ℝ)) = Pi.single (σ.symm j) (1 : ℝ) := by
  ext k
  change (Pi.single (M := fun _ : Fin n ↦ ℝ) j (1 : ℝ)) (σ k) =
    (Pi.single (M := fun _ : Fin n ↦ ℝ) (σ.symm j) (1 : ℝ)) k
  by_cases hk : k = σ.symm j
  · subst hk; simp
  · have hne : σ k ≠ j := fun h ↦ hk (σ.eq_symm_apply.mpr h)
    rw [Pi.single_eq_of_ne (M := fun _ : Fin n ↦ ℝ) hne,
      Pi.single_eq_of_ne (M := fun _ : Fin n ↦ ℝ) hk]

private lemma differentiableAt_comp_permVec_iff (σ : Equiv.Perm (Fin n))
    (g : (Fin n → ℝ) → ℝ) (q : Fin n → ℝ) :
    DifferentiableAt ℝ (fun q' ↦ g (permVec σ.symm q')) (permVec σ q) ↔
      DifferentiableAt ℝ g q := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hcomp : (fun q' ↦ g (permVec σ.symm q')) ∘ permVecCLM σ = g := funext fun x ↦ by
      simp [permVecCLM_apply]
    have h' : DifferentiableAt ℝ (fun q' ↦ g (permVec σ.symm q')) (permVecCLM σ q) := h
    exact hcomp ▸ h'.comp q (permVecCLM σ).differentiableAt
  · have hq : permVec σ.symm (permVec σ q) = q := permVec_symm_permVec σ q
    exact (hq ▸ h).comp (permVec σ q) (permVecCLM σ.symm).differentiableAt

private lemma partialDeriv_comp_permVec_symm (σ : Equiv.Perm (Fin n))
    (g : (Fin n → ℝ) → ℝ) (q : Fin n → ℝ) (j : Fin n) :
    partialDeriv j (fun q' ↦ g (permVec σ.symm q')) (permVec σ q) = partialDeriv (σ j) g q := by
  by_cases hg : DifferentiableAt ℝ g q
  · have hq : permVecCLM σ.symm (permVec σ q) = q := permVec_symm_permVec σ q
    have hg' : HasFDerivAt g (fderiv ℝ g q) (permVecCLM σ.symm (permVec σ q)) := by
      rw [hq]; exact hg.hasFDerivAt
    have hc : HasFDerivAt (fun q' ↦ g (permVec σ.symm q'))
        ((fderiv ℝ g q).comp (permVecCLM σ.symm)) (permVec σ q) :=
      hg'.comp (permVec σ q) (permVecCLM σ.symm).hasFDerivAt
    rw [partialDeriv_apply, hc.fderiv, ContinuousLinearMap.comp_apply, permVecCLM_single,
      Equiv.symm_symm, partialDeriv_apply]
  · have hnot : ¬ DifferentiableAt ℝ (fun q' ↦ g (permVec σ.symm q')) (permVec σ q) :=
      fun h ↦ hg ((differentiableAt_comp_permVec_iff σ g q).mp h)
    rw [partialDeriv_apply, partialDeriv_apply, fderiv_zero_of_not_differentiableAt hnot,
      fderiv_zero_of_not_differentiableAt hg, zero_apply, zero_apply]

private lemma deriv_permVec {σ : Equiv.Perm (Fin n)} {q : ℝ → Fin n → ℝ} {t : ℝ}
    (hq : DifferentiableAt ℝ q t) :
    deriv (fun s ↦ permVec σ (q s)) t = permVec σ (deriv q t) :=
  ((permVecCLM σ).hasFDerivAt.comp_hasDerivAt t hq.hasDerivAt).deriv

/-- First `m` permuted coordinates `(v (\sigma 0), ..., v (\sigma (m - 1)))`. -/
def permFirst (σ : Equiv.Perm (Fin (m + κ))) (v : Fin (m + κ) → ℝ) : Fin m → ℝ :=
  fun i ↦ v (σ (Fin.castAdd κ i))

theorem permFirst_def (σ : Equiv.Perm (Fin (m + κ))) (v : Fin (m + κ) → ℝ) :
    permFirst σ v = fun i ↦ v (σ (Fin.castAdd κ i)) := by rfl

@[simp] theorem permFirst_apply (σ : Equiv.Perm (Fin (m + κ))) (v : Fin (m + κ) → ℝ)
    (i : Fin m) : permFirst σ v i = v (σ (Fin.castAdd κ i)) := by rfl

theorem permFirst_eq_projFirst_permVec (σ : Equiv.Perm (Fin (m + κ))) (v : Fin (m + κ) → ℝ) :
    permFirst σ v = projFirst m κ (permVec σ v) := by
  ext i; simp [permFirst_apply, projFirst_apply, permVec_apply]

/-- Last `\kappa` permuted coordinates `(v (\sigma m), ..., v (\sigma (m + \kappa - 1)))`. -/
def permLast (σ : Equiv.Perm (Fin (m + κ))) (v : Fin (m + κ) → ℝ) : Fin κ → ℝ :=
  fun ν ↦ v (σ (Fin.natAdd m ν))

theorem permLast_def (σ : Equiv.Perm (Fin (m + κ))) (v : Fin (m + κ) → ℝ) :
    permLast σ v = fun ν ↦ v (σ (Fin.natAdd m ν)) := by rfl

@[simp] theorem permLast_apply (σ : Equiv.Perm (Fin (m + κ))) (v : Fin (m + κ) → ℝ)
    (ν : Fin κ) : permLast σ v ν = v (σ (Fin.natAdd m ν)) := by rfl

theorem permLast_eq_projLast_permVec (σ : Equiv.Perm (Fin (m + κ))) (v : Fin (m + κ) → ℝ) :
    permLast σ v = projLast m κ (permVec σ v) := by
  ext ν; simp [permLast_apply, projLast_apply, permVec_apply]

/-- Configuration parametrization re-indexed by permuted generalized coordinates `\tilde{q}`. -/
def permParam (σ : Equiv.Perm (Fin (m + κ))) (X : (Fin (m + κ) → ℝ) → ℝ → Fin D → ℝ) :
    (Fin (m + κ) → ℝ) → ℝ → Fin D → ℝ := fun q t ↦ X (permVec σ.symm q) t

theorem permParam_def (σ : Equiv.Perm (Fin (m + κ)))
    (X : (Fin (m + κ) → ℝ) → ℝ → Fin D → ℝ) :
    permParam σ X = fun q t ↦ X (permVec σ.symm q) t := by rfl

@[simp] theorem permParam_apply (σ : Equiv.Perm (Fin (m + κ)))
    (X : (Fin (m + κ) → ℝ) → ℝ → Fin D → ℝ) (q : Fin (m + κ) → ℝ) (t : ℝ) :
    permParam σ X q t = X (permVec σ.symm q) t := by rfl

/-- Permuted explicit constraint functions re-indexed on `\tilde{q} = q \circ \sigma`. -/
def permAlpha (σ : Equiv.Perm (Fin (m + κ)))
    (αSig : Fin κ → (Fin (m + κ) → ℝ) → (Fin m → ℝ) → ℝ → ℝ) :
    Fin κ → (Fin (m + κ) → ℝ) → (Fin m → ℝ) → ℝ → ℝ :=
  fun ν q u_m t ↦ αSig ν (permVec σ.symm q) u_m t

theorem permAlpha_def (σ : Equiv.Perm (Fin (m + κ)))
    (αSig : Fin κ → (Fin (m + κ) → ℝ) → (Fin m → ℝ) → ℝ → ℝ) :
    permAlpha σ αSig = fun ν q u_m t ↦ αSig ν (permVec σ.symm q) u_m t := by rfl

@[simp] theorem permAlpha_apply (σ : Equiv.Perm (Fin (m + κ)))
    (αSig : Fin κ → (Fin (m + κ) → ℝ) → (Fin m → ℝ) → ℝ → ℝ)
    (ν : Fin κ) (q : Fin (m + κ) → ℝ) (u_m : Fin m → ℝ) (t : ℝ) :
    permAlpha σ αSig ν q u_m t = αSig ν (permVec σ.symm q) u_m t := by rfl

/-- Permuted explicit constraint
`\dot{q}_{\sigma_{m+\nu}} - \alpha_\nu^{(\sigma)}(q, \dot{q}_{\sigma_1}, \dots,
\dot{q}_{\sigma_m}, t)`. -/
def permConstraint (σ : Equiv.Perm (Fin (m + κ)))
    (αSig : Fin κ → (Fin (m + κ) → ℝ) → (Fin m → ℝ) → ℝ → ℝ) :
    Fin κ → (Fin (m + κ) → ℝ) → (Fin (m + κ) → ℝ) → ℝ → ℝ :=
  fun ν q v t ↦ v (σ (Fin.natAdd m ν)) - αSig ν q (permFirst σ v) t

theorem permConstraint_def (σ : Equiv.Perm (Fin (m + κ)))
    (αSig : Fin κ → (Fin (m + κ) → ℝ) → (Fin m → ℝ) → ℝ → ℝ) :
    permConstraint σ αSig =
      fun ν q v t ↦ v (σ (Fin.natAdd m ν)) - αSig ν q (permFirst σ v) t := by rfl

@[simp] theorem permConstraint_apply (σ : Equiv.Perm (Fin (m + κ)))
    (αSig : Fin κ → (Fin (m + κ) → ℝ) → (Fin m → ℝ) → ℝ → ℝ)
    (ν : Fin κ) (q v : Fin (m + κ) → ℝ) (t : ℝ) :
    permConstraint σ αSig ν q v t = v (σ (Fin.natAdd m ν)) - αSig ν q (permFirst σ v) t := by rfl

theorem permConstraint_eq_explicitConstraint_perm (σ : Equiv.Perm (Fin (m + κ)))
    (αSig : Fin κ → (Fin (m + κ) → ℝ) → (Fin m → ℝ) → ℝ → ℝ)
    (ν : Fin κ) (q v : Fin (m + κ) → ℝ) (t : ℝ) :
    permConstraint σ αSig ν q v t =
      explicitConstraint (permAlpha σ αSig) ν (permVec σ q) (permVec σ v) t := by
  simp [permFirst_eq_projFirst_permVec]

/-- Full velocity vector in `\mathbb{R}^{m+\kappa}` reconstructed from permuted independent
velocities `u_m = (\dot{q}_{\sigma_1}, \dots, \dot{q}_{\sigma_m})` via `\label{constrexpl2}`. -/
def embedPerm (σ : Equiv.Perm (Fin (m + κ)))
    (αSig : Fin κ → (Fin (m + κ) → ℝ) → (Fin m → ℝ) → ℝ → ℝ)
    (q : Fin (m + κ) → ℝ) (u_m : Fin m → ℝ) (t : ℝ) : Fin (m + κ) → ℝ :=
  (Fin.addCases u_m fun ν ↦ αSig ν q u_m t) ∘ σ.symm

theorem embedPerm_def (σ : Equiv.Perm (Fin (m + κ)))
    (αSig : Fin κ → (Fin (m + κ) → ℝ) → (Fin m → ℝ) → ℝ → ℝ)
    (q : Fin (m + κ) → ℝ) (u_m : Fin m → ℝ) (t : ℝ) :
    embedPerm σ αSig q u_m t = (Fin.addCases u_m fun ν ↦ αSig ν q u_m t) ∘ σ.symm := by rfl

@[simp] theorem embedPerm_apply (σ : Equiv.Perm (Fin (m + κ)))
    (αSig : Fin κ → (Fin (m + κ) → ℝ) → (Fin m → ℝ) → ℝ → ℝ)
    (q : Fin (m + κ) → ℝ) (u_m : Fin m → ℝ) (t : ℝ) (j : Fin (m + κ)) :
    embedPerm σ αSig q u_m t j = Fin.addCases u_m (fun ν ↦ αSig ν q u_m t) (σ.symm j) := by rfl

theorem embedPerm_apply_perm_castAdd (σ : Equiv.Perm (Fin (m + κ)))
    (αSig : Fin κ → (Fin (m + κ) → ℝ) → (Fin m → ℝ) → ℝ → ℝ)
    (q : Fin (m + κ) → ℝ) (u_m : Fin m → ℝ) (t : ℝ) (i : Fin m) :
    embedPerm σ αSig q u_m t (σ (Fin.castAdd κ i)) = u_m i := by simp [Fin.addCases_left]

theorem embedPerm_apply_perm_natAdd (σ : Equiv.Perm (Fin (m + κ)))
    (αSig : Fin κ → (Fin (m + κ) → ℝ) → (Fin m → ℝ) → ℝ → ℝ)
    (q : Fin (m + κ) → ℝ) (u_m : Fin m → ℝ) (t : ℝ) (ν : Fin κ) :
    embedPerm σ αSig q u_m t (σ (Fin.natAdd m ν)) = αSig ν q u_m t := by simp [Fin.addCases_right]

theorem permFirst_embedPerm (σ : Equiv.Perm (Fin (m + κ)))
    (αSig : Fin κ → (Fin (m + κ) → ℝ) → (Fin m → ℝ) → ℝ → ℝ)
    (q : Fin (m + κ) → ℝ) (u_m : Fin m → ℝ) (t : ℝ) :
    permFirst σ (embedPerm σ αSig q u_m t) = u_m := by
  ext i; exact embedPerm_apply_perm_castAdd σ αSig q u_m t i

theorem permLast_embedPerm (σ : Equiv.Perm (Fin (m + κ)))
    (αSig : Fin κ → (Fin (m + κ) → ℝ) → (Fin m → ℝ) → ℝ → ℝ)
    (q : Fin (m + κ) → ℝ) (u_m : Fin m → ℝ) (t : ℝ) :
    permLast σ (embedPerm σ αSig q u_m t) = fun ν ↦ αSig ν q u_m t := by
  ext ν; exact embedPerm_apply_perm_natAdd σ αSig q u_m t ν

theorem permVec_embedPerm (σ : Equiv.Perm (Fin (m + κ)))
    (αSig : Fin κ → (Fin (m + κ) → ℝ) → (Fin m → ℝ) → ℝ → ℝ)
    (q : Fin (m + κ) → ℝ) (u_m : Fin m → ℝ) (t : ℝ) :
    permVec σ (embedPerm σ αSig q u_m t) = Fin.addCases u_m fun ν ↦ αSig ν q u_m t := by
  ext j; simp

/-- Velocity `v` satisfies `\label{constrexpl2}` iff
`v = embedPerm \sigma \alpha^{(\sigma)} q (permFirst \sigma v) t`. -/
theorem permConstraint_eq_zero_iff (σ : Equiv.Perm (Fin (m + κ)))
    (αSig : Fin κ → (Fin (m + κ) → ℝ) → (Fin m → ℝ) → ℝ → ℝ)
    (q v : Fin (m + κ) → ℝ) (t : ℝ) :
    (∀ ν : Fin κ, permConstraint σ αSig ν q v t = 0) ↔
      v = embedPerm σ αSig q (permFirst σ v) t := by
  constructor
  · intro h; ext j
    have hperm : permVec σ v =
        Fin.addCases (permFirst σ v) (fun ν ↦ αSig ν q (permFirst σ v) t) := by
      ext k
      induction k using Fin.addCases with
      | left i => simp [Fin.addCases_left]
      | right ν =>
        have hν := h ν
        simp only [permConstraint_apply, sub_eq_zero] at hν
        simp [Fin.addCases_right, hν]
    simpa using congrFun hperm (σ.symm j)
  · intro h ν
    have hν := congrFun h (σ (Fin.natAdd m ν))
    rw [embedPerm_apply_perm_natAdd] at hν
    simp [hν]

/-- Original independent velocities `(\dot{q}_1, \dots, \dot{q}_m)` as a function of
`u_m = (\dot{q}_{\sigma_1}, \dots, \dot{q}_{\sigma_m})`. -/
def velChangeMap (σ : Equiv.Perm (Fin (m + κ)))
    (αSig : Fin κ → (Fin (m + κ) → ℝ) → (Fin m → ℝ) → ℝ → ℝ)
    (q : Fin (m + κ) → ℝ) (u_m : Fin m → ℝ) (t : ℝ) : Fin m → ℝ :=
  projFirst m κ (embedPerm σ αSig q u_m t)

theorem velChangeMap_def (σ : Equiv.Perm (Fin (m + κ)))
    (αSig : Fin κ → (Fin (m + κ) → ℝ) → (Fin m → ℝ) → ℝ → ℝ)
    (q : Fin (m + κ) → ℝ) (u_m : Fin m → ℝ) (t : ℝ) :
    velChangeMap σ αSig q u_m t = projFirst m κ (embedPerm σ αSig q u_m t) := by rfl

@[simp] theorem velChangeMap_apply (σ : Equiv.Perm (Fin (m + κ)))
    (αSig : Fin κ → (Fin (m + κ) → ℝ) → (Fin m → ℝ) → ℝ → ℝ)
    (q : Fin (m + κ) → ℝ) (u_m : Fin m → ℝ) (t : ℝ) (r : Fin m) :
    velChangeMap σ αSig q u_m t r = embedPerm σ αSig q u_m t (Fin.castAdd κ r) := by
  rw [velChangeMap_def, projFirst_apply]

theorem velChangeMap_permFirst_eq_projFirst (σ : Equiv.Perm (Fin (m + κ)))
    (αSig : Fin κ → (Fin (m + κ) → ℝ) → (Fin m → ℝ) → ℝ → ℝ)
    {q v : Fin (m + κ) → ℝ} {t : ℝ}
    (hv : ∀ ν : Fin κ, permConstraint σ αSig ν q v t = 0) :
    velChangeMap σ αSig q (permFirst σ v) t = projFirst m κ v := by
  rw [velChangeMap_def, ← (permConstraint_eq_zero_iff σ αSig q v t).mp hv]

theorem eventually_embedPerm_eq_addCases_iff_explicitConstraint
    (σ : Equiv.Perm (Fin (m + κ)))
    (α αSig : Fin κ → (Fin (m + κ) → ℝ) → (Fin m → ℝ) → ℝ → ℝ)
    (q : Fin (m + κ) → ℝ) (u_m : Fin m → ℝ) (t : ℝ) :
    ((fun u ↦ embedPerm σ αSig q u t) =ᶠ[𝓝 u_m]
      fun u ↦ Fin.addCases (velChangeMap σ αSig q u t)
        fun ν ↦ α ν q (velChangeMap σ αSig q u t) t) ↔
      (∀ᶠ u in 𝓝 u_m,
        ∀ ν : Fin κ, explicitConstraint α ν q (embedPerm σ αSig q u t) t = 0) :=
  ⟨fun h ↦ h.mono fun u hu ↦
    (explicitConstraint_eq_zero_iff α q (embedPerm σ αSig q u t) t).mpr hu,
   fun h ↦ h.mono fun u hu ↦
    (explicitConstraint_eq_zero_iff α q (embedPerm σ αSig q u t) t).mp hu⟩

end CoordinatePermutations

section BlockSplittingAndJacobian

variable {m κ ℓ h : ℕ}

/-- Four-block velocity-splitting predicate on `σ : Equiv.Perm (Fin (m + κ))` with `0 ≤ ℓ ≤ m`,
`0 ≤ h ≤ κ`, and `m - ℓ = κ - h`. -/
def IsSplitPerm (ℓ h : ℕ) (σ : Equiv.Perm (Fin (m + κ))) : Prop :=
  ℓ ≤ m ∧ h ≤ κ ∧ m - ℓ = κ - h ∧
    (∀ i : Fin m, i.val < ℓ → σ (Fin.castAdd κ i) = Fin.castAdd κ i) ∧
    (∀ ν : Fin κ, ν.val < h → σ (Fin.natAdd m ν) = Fin.natAdd m ν) ∧
    (∀ i : Fin m, ℓ ≤ i.val → ∀ hb : h + (i.val - ℓ) < κ,
      σ (Fin.natAdd m ⟨h + (i.val - ℓ), hb⟩) = Fin.castAdd κ i) ∧
    (∀ ν : Fin κ, h ≤ ν.val → ∀ hb : ℓ + (ν.val - h) < m,
      σ (Fin.castAdd κ ⟨ℓ + (ν.val - h), hb⟩) = Fin.natAdd m ν)

theorem isSplitPerm_def (ℓ h : ℕ) (σ : Equiv.Perm (Fin (m + κ))) :
    IsSplitPerm ℓ h σ ↔ ℓ ≤ m ∧ h ≤ κ ∧ m - ℓ = κ - h ∧
      (∀ i : Fin m, i.val < ℓ → σ (Fin.castAdd κ i) = Fin.castAdd κ i) ∧
      (∀ ν : Fin κ, ν.val < h → σ (Fin.natAdd m ν) = Fin.natAdd m ν) ∧
      (∀ i : Fin m, ℓ ≤ i.val → ∀ hb : h + (i.val - ℓ) < κ,
        σ (Fin.natAdd m ⟨h + (i.val - ℓ), hb⟩) = Fin.castAdd κ i) ∧
      (∀ ν : Fin κ, h ≤ ν.val → ∀ hb : ℓ + (ν.val - h) < m,
        σ (Fin.castAdd κ ⟨ℓ + (ν.val - h), hb⟩) = Fin.natAdd m ν) := by rfl

@[simp] theorem isSplitPerm_iff (ℓ h : ℕ) (σ : Equiv.Perm (Fin (m + κ))) :
    IsSplitPerm ℓ h σ ↔ ℓ ≤ m ∧ h ≤ κ ∧ m - ℓ = κ - h ∧
      (∀ i : Fin m, i.val < ℓ → σ (Fin.castAdd κ i) = Fin.castAdd κ i) ∧
      (∀ ν : Fin κ, ν.val < h → σ (Fin.natAdd m ν) = Fin.natAdd m ν) ∧
      (∀ i : Fin m, ℓ ≤ i.val → ∀ hb : h + (i.val - ℓ) < κ,
        σ (Fin.natAdd m ⟨h + (i.val - ℓ), hb⟩) = Fin.castAdd κ i) ∧
      (∀ ν : Fin κ, h ≤ ν.val → ∀ hb : ℓ + (ν.val - h) < m,
        σ (Fin.castAdd κ ⟨ℓ + (ν.val - h), hb⟩) = Fin.natAdd m ν) := by rfl

private lemma splitPerm_invol {m κ ℓ h : ℕ} (hℓ : ℓ ≤ m) (hh : h ≤ κ)
    (hmatch : m - ℓ = κ - h) (x : Fin (m + κ)) :
    let f : Fin (m + κ) → Fin (m + κ) := fun y ↦
      if h1 : y.val < ℓ then y else if h2 : y.val < m then ⟨m + h + (y.val - ℓ), by omega⟩
      else if h3 : y.val < m + h then y else ⟨ℓ + (y.val - (m + h)), by omega⟩
    f (f x) = x := by
  intro f; dsimp only [f]
  by_cases h1 : x.val < ℓ
  · simp only [h1, ↓reduceDIte]
  · by_cases h2 : x.val < m
    · have ha : ¬ m + h + (x.val - ℓ) < ℓ := by omega
      have hb : ¬ m + h + (x.val - ℓ) < m := by omega
      have hc : ¬ m + h + (x.val - ℓ) < m + h := by omega
      simp only [h1, ↓reduceDIte, h2, Fin.val_mk, ha, hb, hc]; ext; dsimp only; omega
    · by_cases h3 : x.val < m + h
      · simp only [h1, ↓reduceDIte, h2, h3]
      · have ha : ¬ ℓ + (x.val - (m + h)) < ℓ := by omega
        have hb : ℓ + (x.val - (m + h)) < m := by omega
        simp only [h1, ↓reduceDIte, h2, h3, Fin.val_mk, ha, hb]; ext; dsimp only; omega

/-- Canonical involution on `Fin (m + κ)` implementing the four-block velocity splitting for any
`ℓ ≤ m`, `h ≤ κ` with `m - ℓ = κ - h`. -/
def splitPerm (m κ ℓ h : ℕ) (hℓ : ℓ ≤ m) (hh : h ≤ κ) (hmatch : m - ℓ = κ - h) :
    Equiv.Perm (Fin (m + κ)) where
  toFun x :=
    if h1 : x.val < ℓ then x else if h2 : x.val < m then ⟨m + h + (x.val - ℓ), by omega⟩
    else if h3 : x.val < m + h then x else ⟨ℓ + (x.val - (m + h)), by omega⟩
  invFun x :=
    if h1 : x.val < ℓ then x else if h2 : x.val < m then ⟨m + h + (x.val - ℓ), by omega⟩
    else if h3 : x.val < m + h then x else ⟨ℓ + (x.val - (m + h)), by omega⟩
  left_inv := splitPerm_invol hℓ hh hmatch
  right_inv := splitPerm_invol hℓ hh hmatch

theorem splitPerm_def (m κ ℓ h : ℕ) (hℓ : ℓ ≤ m) (hh : h ≤ κ) (hmatch : m - ℓ = κ - h) :
    (splitPerm m κ ℓ h hℓ hh hmatch : Fin (m + κ) → Fin (m + κ)) = fun x ↦
      if h1 : x.val < ℓ then x else if h2 : x.val < m then ⟨m + h + (x.val - ℓ), by omega⟩
      else if h3 : x.val < m + h then x else ⟨ℓ + (x.val - (m + h)), by omega⟩ := by rfl

@[simp] theorem splitPerm_apply (m κ ℓ h : ℕ) (hℓ : ℓ ≤ m) (hh : h ≤ κ)
    (hmatch : m - ℓ = κ - h) (x : Fin (m + κ)) :
    splitPerm m κ ℓ h hℓ hh hmatch x =
      if h1 : x.val < ℓ then x else if h2 : x.val < m then ⟨m + h + (x.val - ℓ), by omega⟩
      else if h3 : x.val < m + h then x else ⟨ℓ + (x.val - (m + h)), by omega⟩ := by rfl

theorem splitPerm_symm_apply (m κ ℓ h : ℕ) (hℓ : ℓ ≤ m) (hh : h ≤ κ)
    (hmatch : m - ℓ = κ - h) (x : Fin (m + κ)) :
    (splitPerm m κ ℓ h hℓ hh hmatch).symm x = splitPerm m κ ℓ h hℓ hh hmatch x := by
  rw [(splitPerm m κ ℓ h hℓ hh hmatch).symm_apply_eq]
  exact (splitPerm_invol hℓ hh hmatch x).symm

theorem isSplitPerm_splitPerm (m κ ℓ h : ℕ) (hℓ : ℓ ≤ m) (hh : h ≤ κ)
    (hmatch : m - ℓ = κ - h) : IsSplitPerm ℓ h (splitPerm m κ ℓ h hℓ hh hmatch) := by
  refine ⟨hℓ, hh, hmatch, ?_, ?_, ?_, ?_⟩
  · intro i hi; simp only [splitPerm_apply, Fin.val_castAdd, hi, ↓reduceDIte]
  · intro ν hν
    have h1 : ¬ m + ν.val < ℓ := by omega
    have h2 : ¬ m + ν.val < m := by omega
    have h3 : m + ν.val < m + h := by omega
    simp only [splitPerm_apply, Fin.val_natAdd, h1, ↓reduceDIte, h2, h3]
  · intro i hi hb
    have h1 : ¬ m + (h + (i.val - ℓ)) < ℓ := by omega
    have h2 : ¬ m + (h + (i.val - ℓ)) < m := by omega
    have h3 : ¬ m + (h + (i.val - ℓ)) < m + h := by omega
    simp only [splitPerm_apply, Fin.val_natAdd, h1, ↓reduceDIte, h2, h3]; ext; simp; omega
  · intro ν hν hb
    have h1 : ¬ ℓ + (ν.val - h) < ℓ := by omega
    have h2 : ℓ + (ν.val - h) < m := by omega
    simp only [splitPerm_apply, Fin.val_castAdd, h1, ↓reduceDIte, h2]; ext; simp; omega

/-- First block of `\label{unoelle}`: for `r < \ell`, `\dot{q}_r = \dot{q}_{\sigma_r}`. -/
theorem velChangeMap_eq_of_lt {σ : Equiv.Perm (Fin (m + κ))} (hσ : IsSplitPerm ℓ h σ)
    (αSig : Fin κ → (Fin (m + κ) → ℝ) → (Fin m → ℝ) → ℝ → ℝ)
    (q : Fin (m + κ) → ℝ) (u_m : Fin m → ℝ) (t : ℝ) {r : Fin m} (hr : r.val < ℓ) :
    velChangeMap σ αSig q u_m t r = u_m r := by
  have hfix : σ.symm (Fin.castAdd κ r) = Fin.castAdd κ r :=
    σ.symm_apply_eq.mpr (hσ.2.2.2.1 r hr).symm
  rw [velChangeMap_apply, embedPerm_apply, hfix, Fin.addCases_left]

/-- Second block of `\label{unoelle}`: for `\ell \le r < m`,
`\dot{q}_r = \alpha_{h + (r - \ell)}^{(\sigma)}(q, \dot{q}_{\sigma_1}, \dots,
\dot{q}_{\sigma_m}, t)`. -/
theorem velChangeMap_eq_of_le {σ : Equiv.Perm (Fin (m + κ))} (hσ : IsSplitPerm ℓ h σ)
    (αSig : Fin κ → (Fin (m + κ) → ℝ) → (Fin m → ℝ) → ℝ → ℝ)
    (q : Fin (m + κ) → ℝ) (u_m : Fin m → ℝ) (t : ℝ) {r : Fin m} (hr : ℓ ≤ r.val) :
    velChangeMap σ αSig q u_m t r =
      αSig ⟨h + (r.val - ℓ), by obtain ⟨hℓ, hh, hmatch, _⟩ := hσ; omega⟩ q u_m t := by
  obtain ⟨hℓ, hh, hmatch, _, _, hswap, _⟩ := hσ
  have hb : h + (r.val - ℓ) < κ := by omega
  have hsymm : σ.symm (Fin.castAdd κ r) = Fin.natAdd m ⟨h + (r.val - ℓ), hb⟩ :=
    σ.symm_apply_eq.mpr (hswap r hr hb).symm
  rw [velChangeMap_apply, embedPerm_apply, hsymm, Fin.addCases_right]

/-- First block of `\label{ellepiuunom}`: `\alpha_\nu` and `\alpha_\nu^{(\sigma)}` agree for
`0 \le \nu < h` on compatible velocities. -/
theorem alpha_eq_alphaSig_of_lt {σ : Equiv.Perm (Fin (m + κ))} (hσ : IsSplitPerm ℓ h σ)
    (α αSig : Fin κ → (Fin (m + κ) → ℝ) → (Fin m → ℝ) → ℝ → ℝ)
    {q : Fin (m + κ) → ℝ} {u_m : Fin m → ℝ} {t : ℝ}
    (hcompat : ∀ ν : Fin κ, explicitConstraint α ν q (embedPerm σ αSig q u_m t) t = 0)
    {ν : Fin κ} (hν : ν.val < h) :
    α ν q (velChangeMap σ αSig q u_m t) t = αSig ν q u_m t := by
  have hc := hcompat ν
  simp only [explicitConstraint_apply, sub_eq_zero] at hc
  have hfix : σ.symm (Fin.natAdd m ν) = Fin.natAdd m ν :=
    σ.symm_apply_eq.mpr (hσ.2.2.2.2.1 ν hν).symm
  rw [velChangeMap_def, ← hc, embedPerm_apply, hfix, Fin.addCases_right]

/-- First `\ell` components of `permFirst \sigma` on a constraint-compatible velocity vector. -/
theorem permFirst_addCases_eq_of_lt {σ : Equiv.Perm (Fin (m + κ))} (hσ : IsSplitPerm ℓ h σ)
    (α : Fin κ → (Fin (m + κ) → ℝ) → (Fin m → ℝ) → ℝ → ℝ)
    (q : Fin (m + κ) → ℝ) (v_m : Fin m → ℝ) (t : ℝ) {i : Fin m} (hi : i.val < ℓ) :
    permFirst σ (Fin.addCases v_m fun ν ↦ α ν q v_m t) i = v_m i := by
  rw [permFirst_apply, hσ.2.2.2.1 i hi, Fin.addCases_left]

/-- Second block of `\label{ellepiuunom}`: for `\ell \le i < m`,
`\dot{q}_{\sigma_i} = \alpha_{h + (i - \ell)}(q, \dot{q}_1, \dots, \dot{q}_m, t)`. -/
theorem permFirst_addCases_eq_of_le {σ : Equiv.Perm (Fin (m + κ))} (hσ : IsSplitPerm ℓ h σ)
    (α : Fin κ → (Fin (m + κ) → ℝ) → (Fin m → ℝ) → ℝ → ℝ)
    (q : Fin (m + κ) → ℝ) (v_m : Fin m → ℝ) (t : ℝ) {i : Fin m} (hi : ℓ ≤ i.val) :
    permFirst σ (Fin.addCases v_m fun ν ↦ α ν q v_m t) i =
      α ⟨h + (i.val - ℓ), by obtain ⟨hℓ, hh, hmatch, _⟩ := hσ; omega⟩ q v_m t := by
  obtain ⟨hℓ, hh, hmatch, _, _, _, hswap⟩ := hσ
  have hb1 : h + (i.val - ℓ) < κ := by omega
  have hge : h ≤ (⟨h + (i.val - ℓ), hb1⟩ : Fin κ).val := by simp
  have hb2 : ℓ + ((⟨h + (i.val - ℓ), hb1⟩ : Fin κ).val - h) < m := by simp; omega
  have hid : (⟨ℓ + ((⟨h + (i.val - ℓ), hb1⟩ : Fin κ).val - h), hb2⟩ : Fin m) = i := by
    ext; simp; omega
  have heq := hswap ⟨h + (i.val - ℓ), hb1⟩ hge hb2
  rw [hid] at heq
  rw [permFirst_apply, heq, Fin.addCases_right]

/-- Dual form of the first block of `\label{ellepiuunom}` from `v_m` to `permFirst \sigma v`. -/
theorem alphaSig_eq_alpha_of_lt {σ : Equiv.Perm (Fin (m + κ))} (hσ : IsSplitPerm ℓ h σ)
    (α αSig : Fin κ → (Fin (m + κ) → ℝ) → (Fin m → ℝ) → ℝ → ℝ)
    {q : Fin (m + κ) → ℝ} {v_m : Fin m → ℝ} {t : ℝ}
    (hcompat : ∀ ν : Fin κ,
      permConstraint σ αSig ν q (Fin.addCases v_m fun μ ↦ α μ q v_m t) t = 0)
    {ν : Fin κ} (hν : ν.val < h) :
    α ν q v_m t = αSig ν q (permFirst σ (Fin.addCases v_m fun μ ↦ α μ q v_m t)) t := by
  have hc := hcompat ν
  simp only [permConstraint_apply, hσ.2.2.2.2.1 ν hν, Fin.addCases_right, sub_eq_zero] at hc
  exact hc

/-- Transposed Jacobian matrix
`J^T_{(\dot{q}_{\sigma_1}, \dots, \dot{q}_{\sigma_m})}(\dot{q}_1, \dots, \dot{q}_m)` with
`(i, r)`-entry `\partial \dot{q}_r / \partial \dot{q}_{\sigma_i}`. -/
noncomputable def velChangeJacobianT (σ : Equiv.Perm (Fin (m + κ)))
    (αSig : Fin κ → (Fin (m + κ) → ℝ) → (Fin m → ℝ) → ℝ → ℝ)
    (q : Fin (m + κ) → ℝ) (u_m : Fin m → ℝ) (t : ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i r ↦ partialDeriv i (fun u ↦ velChangeMap σ αSig q u t r) u_m

theorem velChangeJacobianT_def (σ : Equiv.Perm (Fin (m + κ)))
    (αSig : Fin κ → (Fin (m + κ) → ℝ) → (Fin m → ℝ) → ℝ → ℝ)
    (q : Fin (m + κ) → ℝ) (u_m : Fin m → ℝ) (t : ℝ) :
    velChangeJacobianT σ αSig q u_m t =
      Matrix.of fun i r ↦ partialDeriv i (fun u ↦ velChangeMap σ αSig q u t r) u_m := by rfl

@[simp] theorem velChangeJacobianT_apply (σ : Equiv.Perm (Fin (m + κ)))
    (αSig : Fin κ → (Fin (m + κ) → ℝ) → (Fin m → ℝ) → ℝ → ℝ)
    (q : Fin (m + κ) → ℝ) (u_m : Fin m → ℝ) (t : ℝ) (i r : Fin m) :
    velChangeJacobianT σ αSig q u_m t i r =
      partialDeriv i (fun u ↦ velChangeMap σ αSig q u t r) u_m := by rfl

/-- Entrywise block characterization of `velChangeJacobianT`. -/
theorem velChangeJacobianT_eq_block {σ : Equiv.Perm (Fin (m + κ))} (hσ : IsSplitPerm ℓ h σ)
    (αSig : Fin κ → (Fin (m + κ) → ℝ) → (Fin m → ℝ) → ℝ → ℝ)
    (q : Fin (m + κ) → ℝ) (u_m : Fin m → ℝ) (t : ℝ) (i r : Fin m) :
    velChangeJacobianT σ αSig q u_m t i r =
      if hr : r.val < ℓ then (if i = r then 1 else 0)
      else partialDeriv i
        (fun u ↦ αSig ⟨h + (r.val - ℓ), by obtain ⟨_, hh, hmatch, _⟩ := hσ; omega⟩ q u t)
        u_m := by
  rw [velChangeJacobianT_apply]
  by_cases hr : r.val < ℓ
  · simp only [hr, ↓reduceDIte]
    have hfn : (fun u ↦ velChangeMap σ αSig q u t r) = fun u ↦ u r :=
      funext fun u ↦ velChangeMap_eq_of_lt hσ αSig q u t hr
    rw [hfn, partialDeriv_coord]
  · simp only [hr, ↓reduceDIte]
    have hfn : (fun u ↦ velChangeMap σ αSig q u t r) =
        fun u ↦ αSig ⟨h + (r.val - ℓ), by obtain ⟨_, hh, hmatch, _⟩ := hσ; omega⟩ q u t :=
      funext fun u ↦ velChangeMap_eq_of_le hσ αSig q u t (Nat.le_of_not_lt hr)
    rw [hfn]

/-- Explicit `Matrix.fromBlocks` representation of `velChangeJacobianT`. -/
theorem velChangeJacobianT_reindex_eq_fromBlocks {σ : Equiv.Perm (Fin (m + κ))}
    (hσ : IsSplitPerm ℓ h σ) (αSig : Fin κ → (Fin (m + κ) → ℝ) → (Fin m → ℝ) → ℝ → ℝ)
    (q : Fin (m + κ) → ℝ) (u_m : Fin m → ℝ) (t : ℝ) :
    let e : Fin ℓ ⊕ Fin (m - ℓ) ≃ Fin m :=
      finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le (isSplitPerm_iff ℓ h σ |>.mp hσ).1))
    let B_TR : Matrix (Fin ℓ) (Fin (m - ℓ)) ℝ := Matrix.of fun i j ↦
      partialDeriv (e (Sum.inl i))
        (fun u ↦ αSig ⟨h + j.val, by obtain ⟨_, _, hmatch, _⟩ := hσ; omega⟩ q u t) u_m
    let B_BR : Matrix (Fin (m - ℓ)) (Fin (m - ℓ)) ℝ := Matrix.of fun i j ↦
      partialDeriv (e (Sum.inr i))
        (fun u ↦ αSig ⟨h + j.val, by obtain ⟨_, _, hmatch, _⟩ := hσ; omega⟩ q u t) u_m
    Matrix.reindex e.symm e.symm (velChangeJacobianT σ αSig q u_m t) =
      Matrix.fromBlocks (1 : Matrix (Fin ℓ) (Fin ℓ) ℝ) B_TR
        (0 : Matrix (Fin (m - ℓ)) (Fin ℓ) ℝ) B_BR := by
  intro e B_TR B_BR; ext row col
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm]
  have hinl : ∀ a : Fin ℓ, (e (Sum.inl a)).val = a.val := fun a ↦ by simp [e]
  have hinr : ∀ b : Fin (m - ℓ), (e (Sum.inr b)).val = ℓ + b.val := fun b ↦ by simp [e]
  cases row with
  | inl i =>
    cases col with
    | inl r =>
      have hr : (e (Sum.inl r)).val < ℓ := by rw [hinl]; exact r.isLt
      rw [velChangeJacobianT_eq_block hσ]
      simp only [hr, ↓reduceDIte, Matrix.fromBlocks_apply₁₁, Matrix.one_apply,
        e.apply_eq_iff_eq, Sum.inl.injEq]
    | inr j =>
      have hj : ¬ (e (Sum.inr j)).val < ℓ := by rw [hinr]; omega
      rw [velChangeJacobianT_eq_block hσ]
      simp only [hj, ↓reduceDIte, Matrix.fromBlocks_apply₁₂, B_TR, Matrix.of_apply]
      congr 2; ext; simp [hinr]
  | inr i =>
    cases col with
    | inl r =>
      have hr : (e (Sum.inl r)).val < ℓ := by rw [hinl]; exact r.isLt
      have hne : e (Sum.inr i) ≠ e (Sum.inl r) := fun h' ↦ by cases e.injective h'
      rw [velChangeJacobianT_eq_block hσ]
      simp only [hr, ↓reduceDIte, hne, ↓reduceIte, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
    | inr j =>
      have hj : ¬ (e (Sum.inr j)).val < ℓ := by rw [hinr]; omega
      rw [velChangeJacobianT_eq_block hσ]
      simp only [hj, ↓reduceDIte, Matrix.fromBlocks_apply₂₂, B_BR, Matrix.of_apply]
      congr 2; ext; simp [hinr]

/-- Extreme case `\ell = m` of `\label{iacvel}`: `velChangeJacobianT = 1`. -/
theorem velChangeJacobianT_eq_one_of_eq {σ : Equiv.Perm (Fin (m + κ))} (hσ : IsSplitPerm m h σ)
    (αSig : Fin κ → (Fin (m + κ) → ℝ) → (Fin m → ℝ) → ℝ → ℝ)
    (q : Fin (m + κ) → ℝ) (u_m : Fin m → ℝ) (t : ℝ) :
    velChangeJacobianT σ αSig q u_m t = 1 := by
  ext i r; rw [velChangeJacobianT_eq_block hσ]; simp only [r.isLt, ↓reduceDIte, Matrix.one_apply]

/-- Extreme case `\ell = 0` of `\label{iacvel}`: every column is given by partials of
`\alpha_{h+r}^{(\sigma)}`. -/
theorem velChangeJacobianT_eq_of_zero {σ : Equiv.Perm (Fin (m + κ))} (hσ : IsSplitPerm 0 h σ)
    (αSig : Fin κ → (Fin (m + κ) → ℝ) → (Fin m → ℝ) → ℝ → ℝ)
    (q : Fin (m + κ) → ℝ) (u_m : Fin m → ℝ) (t : ℝ) (i r : Fin m) :
    velChangeJacobianT σ αSig q u_m t i r =
      partialDeriv i
        (fun u ↦ αSig ⟨h + r.val, by obtain ⟨_, _, hmatch, _⟩ := hσ; omega⟩ q u t) u_m := by
  have hnot : ¬ r.val < 0 := Nat.not_lt_zero _
  rw [velChangeJacobianT_eq_block hσ]; simp only [hnot, ↓reduceDIte, Nat.sub_zero]

end BlockSplittingAndJacobian

section PermutedEquationsOfMotion

variable {D m κ : ℕ}

/-- Permuted `(NNC)` tangent vector `X_{\sigma_i}` obtained by differentiating ambient velocity
along `embedPerm \sigma \alpha^{(\sigma)} q u t` with respect to `u_i = \dot{q}_{\sigma_i}`. -/
noncomputable def permutedNNCTangentVec (X : (Fin (m + κ) → ℝ) → ℝ → Fin D → ℝ)
    (σ : Equiv.Perm (Fin (m + κ))) (αSig : Fin κ → (Fin (m + κ) → ℝ) → (Fin m → ℝ) → ℝ → ℝ)
    (q : Fin (m + κ) → ℝ) (u_m : Fin m → ℝ) (t : ℝ) (i : Fin m) : Fin D → ℝ :=
  fun a ↦ partialDeriv i (fun u ↦ lagrangianVel X q (embedPerm σ αSig q u t) t a) u_m

theorem permutedNNCTangentVec_def (X : (Fin (m + κ) → ℝ) → ℝ → Fin D → ℝ)
    (σ : Equiv.Perm (Fin (m + κ))) (αSig : Fin κ → (Fin (m + κ) → ℝ) → (Fin m → ℝ) → ℝ → ℝ)
    (q : Fin (m + κ) → ℝ) (u_m : Fin m → ℝ) (t : ℝ) (i : Fin m) :
    permutedNNCTangentVec X σ αSig q u_m t i =
      fun a ↦ partialDeriv i (fun u ↦ lagrangianVel X q (embedPerm σ αSig q u t) t a) u_m :=
  by rfl

@[simp] theorem permutedNNCTangentVec_apply (X : (Fin (m + κ) → ℝ) → ℝ → Fin D → ℝ)
    (σ : Equiv.Perm (Fin (m + κ))) (αSig : Fin κ → (Fin (m + κ) → ℝ) → (Fin m → ℝ) → ℝ → ℝ)
    (q : Fin (m + κ) → ℝ) (u_m : Fin m → ℝ) (t : ℝ) (i : Fin m) (a : Fin D) :
    permutedNNCTangentVec X σ αSig q u_m t i a =
      partialDeriv i (fun u ↦ lagrangianVel X q (embedPerm σ αSig q u t) t a) u_m := by rfl

private lemma posParamPartial_permParam (σ : Equiv.Perm (Fin (m + κ)))
    (X : (Fin (m + κ) → ℝ) → ℝ → Fin D → ℝ) (q : Fin (m + κ) → ℝ) (t : ℝ) (j : Fin (m + κ)) :
    posParamPartial (permParam σ X) (permVec σ q) t j = posParamPartial X q t (σ j) := by
  ext a; rw [posParamPartial_apply, posParamPartial_apply]
  exact partialDeriv_comp_permVec_symm σ (fun q'' ↦ X q'' t a) q j

private lemma timeParamPartial_permParam (σ : Equiv.Perm (Fin (m + κ)))
    (X : (Fin (m + κ) → ℝ) → ℝ → Fin D → ℝ) (q : Fin (m + κ) → ℝ) (t : ℝ) :
    timeParamPartial (permParam σ X) (permVec σ q) t = timeParamPartial X q t := by
  ext a; simp [timeParamPartial_apply]

private lemma explicitVel_permParam_eq_lagrangianVel_embedPerm
    (X : (Fin (m + κ) → ℝ) → ℝ → Fin D → ℝ) (σ : Equiv.Perm (Fin (m + κ)))
    (αSig : Fin κ → (Fin (m + κ) → ℝ) → (Fin m → ℝ) → ℝ → ℝ)
    (q : Fin (m + κ) → ℝ) (u : Fin m → ℝ) (t : ℝ) :
    explicitVel (permParam σ X) (permAlpha σ αSig) (permVec σ q) u t =
      lagrangianVel X q (embedPerm σ αSig q u t) t := by
  ext a
  rw [explicitVel_def, lagrangianVel_apply, lagrangianVel_apply, timeParamPartial_permParam]
  refine congrArg (· + timeParamPartial X q t a) ?_
  have hsum :
      (∑ j : Fin (m + κ),
        posParamPartial (permParam σ X) (permVec σ q) t j a *
          Fin.addCases u (fun ν ↦ permAlpha σ αSig ν (permVec σ q) u t) j) =
      ∑ j : Fin (m + κ), posParamPartial X q t (σ j) a * embedPerm σ αSig q u t (σ j) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [posParamPartial_permParam]
    induction j using Fin.addCases with
    | left i => rw [Fin.addCases_left, embedPerm_apply_perm_castAdd]
    | right ν =>
      rw [Fin.addCases_right, embedPerm_apply_perm_natAdd, permAlpha_apply, permVec_symm_permVec]
  rw [hsum]
  exact Fintype.sum_equiv σ _ _ fun _ ↦ rfl

/-- Explicit formula for `permutedNNCTangentVec`:
`X_{\sigma_i} = \partial_{q_{\sigma_i}} X +
\sum_\nu (\partial_{u_i} \alpha_\nu^{(\sigma)}) \partial_{q_{\sigma_{m+\nu}}} X`. -/
theorem permutedNNCTangentVec_eq_sum (X : (Fin (m + κ) → ℝ) → ℝ → Fin D → ℝ)
    (σ : Equiv.Perm (Fin (m + κ))) (αSig : Fin κ → (Fin (m + κ) → ℝ) → (Fin m → ℝ) → ℝ → ℝ)
    {q : Fin (m + κ) → ℝ} {u_m : Fin m → ℝ} {t : ℝ}
    (hαSig : ∀ ν : Fin κ, DifferentiableAt ℝ (fun u ↦ αSig ν q u t) u_m)
    (i : Fin m) (a : Fin D) :
    permutedNNCTangentVec X σ αSig q u_m t i a =
      posParamPartial X q t (σ (Fin.castAdd κ i)) a +
        ∑ ν : Fin κ, partialDeriv i (fun u ↦ αSig ν q u t) u_m *
          posParamPartial X q t (σ (Fin.natAdd m ν)) a := by
  have hfun : (fun u ↦ lagrangianVel X q (embedPerm σ αSig q u t) t a) =
      fun u ↦ explicitVel (permParam σ X) (permAlpha σ αSig) (permVec σ q) u t a :=
    funext fun u ↦
      congrFun (explicitVel_permParam_eq_lagrangianVel_embedPerm X σ αSig q u t).symm a
  have hα' : ∀ ν : Fin κ,
      DifferentiableAt ℝ (fun u ↦ permAlpha σ αSig ν (permVec σ q) u t) u_m := fun ν ↦ by
    simpa [permAlpha_apply] using hαSig ν
  rw [permutedNNCTangentVec_apply, hfun,
    partialDeriv_explicitVel_eq_nncTangentVec (permParam σ X) (permAlpha σ αSig) hα' i a,
    nncTangentVec_apply]
  simp only [posParamPartial_permParam, permAlpha_apply, permVec_symm_permVec]

/-- Identification of `permutedNNCTangentVec` with `nncTangentVec` on permuted coordinates. -/
theorem permutedNNCTangentVec_eq_nncTangentVec (X : (Fin (m + κ) → ℝ) → ℝ → Fin D → ℝ)
    (σ : Equiv.Perm (Fin (m + κ))) (αSig : Fin κ → (Fin (m + κ) → ℝ) → (Fin m → ℝ) → ℝ → ℝ)
    {q : Fin (m + κ) → ℝ} {u_m : Fin m → ℝ} {t : ℝ}
    (hαSig : ∀ ν : Fin κ, DifferentiableAt ℝ (fun u ↦ αSig ν q u t) u_m) (i : Fin m) :
    permutedNNCTangentVec X σ αSig q u_m t i =
      nncTangentVec (permParam σ X) (permAlpha σ αSig) (permVec σ q) u_m t i := by
  ext a; rw [permutedNNCTangentVec_eq_sum X σ αSig hαSig i a, nncTangentVec_apply]
  simp only [posParamPartial_permParam, permAlpha_apply, permVec_symm_permVec]

/-- Linear transformation of `(NNC)` tangent vectors under a velocity selection change:
`X_{\sigma_i} = \sum_r (\partial \dot{q}_r / \partial \dot{q}_{\sigma_i}) X_r`. -/
theorem permutedNNCTangentVec_eq_sum_velChangeJacobianT
    (X : (Fin (m + κ) → ℝ) → ℝ → Fin D → ℝ) (σ : Equiv.Perm (Fin (m + κ)))
    (α αSig : Fin κ → (Fin (m + κ) → ℝ) → (Fin m → ℝ) → ℝ → ℝ)
    {q : Fin (m + κ) → ℝ} {u_m : Fin m → ℝ} {t : ℝ}
    (hα : ∀ ν : Fin κ, DifferentiableAt ℝ (fun w ↦ α ν q w t) (velChangeMap σ αSig q u_m t))
    (hαSig : ∀ ν : Fin κ, DifferentiableAt ℝ (fun u ↦ αSig ν q u t) u_m)
    (hcompat : ∀ᶠ u in 𝓝 u_m,
      ∀ ν : Fin κ, explicitConstraint α ν q (embedPerm σ αSig q u t) t = 0) (i : Fin m) :
    permutedNNCTangentVec X σ αSig q u_m t i =
      fun a ↦ ∑ r : Fin m, velChangeJacobianT σ αSig q u_m t i r *
        nncTangentVec X α q (velChangeMap σ αSig q u_m t) t r a := by
  have hev_add :=
    (eventually_embedPerm_eq_addCases_iff_explicitConstraint σ α αSig q u_m t).mpr hcompat
  have hev_vel : ∀ a : Fin D,
      (fun u ↦ lagrangianVel X q (embedPerm σ αSig q u t) t a) =ᶠ[𝓝 u_m]
        fun u ↦ explicitVel X α q (velChangeMap σ αSig q u t) t a := fun a ↦
    hev_add.mono fun u hu ↦ by dsimp only at hu ⊢; rw [explicitVel_def, ← hu]
  let ψ : (Fin m → ℝ) → Fin (m + κ) → ℝ := fun u ↦ Fin.addCases u fun ν ↦ αSig ν q u t
  have hψ : DifferentiableAt ℝ ψ u_m := by
    rw [differentiableAt_pi]; intro j
    induction j using Fin.addCases with
    | left k =>
      simpa only [ψ, Fin.addCases_left] using differentiableAt_pi.mp differentiableAt_id k
    | right ν =>
      simpa only [ψ, Fin.addCases_right] using hαSig ν
  have hφ_diff : DifferentiableAt ℝ (fun u ↦ velChangeMap σ αSig q u t) u_m :=
    differentiableAt_pi.mpr fun r ↦ by
      simpa only [velChangeMap_apply, embedPerm_apply] using
        differentiableAt_pi.mp hψ (σ.symm (Fin.castAdd κ r))
  have hex_diff : ∀ a : Fin D,
      DifferentiableAt ℝ (fun w ↦ explicitVel X α q w t a) (velChangeMap σ αSig q u_m t) :=
    fun a ↦ by
      have hfun : (fun w ↦ explicitVel X α q w t a) =
          fun w ↦ ∑ r : Fin m, posParamPartial X q t (Fin.castAdd κ r) a * w r +
            ∑ ν : Fin κ, posParamPartial X q t (Fin.natAdd m ν) a * α ν q w t +
            timeParamPartial X q t a := funext fun w ↦ explicitVel_apply X α q w t a
      rw [hfun]
      exact ((DifferentiableAt.fun_sum fun r _ ↦
        (differentiableAt_pi.mp differentiableAt_id r).const_mul _).add
        (DifferentiableAt.fun_sum fun ν _ ↦ (hα ν).const_mul _)).add (differentiableAt_const _)
  ext a
  rw [permutedNNCTangentVec_apply, partialDeriv_congr_eventuallyEq i (hev_vel a)]
  have hchain := @partialDeriv_comp_fin m m (fun w ↦ explicitVel X α q w t a)
    (fun u ↦ velChangeMap σ αSig q u t) u_m (hex_diff a) hφ_diff i
  rw [hchain]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [partialDeriv_explicitVel_eq_nncTangentVec X α hα r a, velChangeJacobianT_apply, mul_comm]

/-- Left-hand residual `E_r = (\dot{Q} - F) \cdot X_r` of the `(NNC)` equations of motion. -/
noncomputable def nncEquationResidual (mMass : Fin D → ℝ)
    (X : (Fin (m + κ) → ℝ) → ℝ → Fin D → ℝ)
    (α : Fin κ → (Fin (m + κ) → ℝ) → (Fin m → ℝ) → ℝ → ℝ)
    (q : ℝ → Fin (m + κ) → ℝ) (F : ℝ → Fin D → ℝ) (t : ℝ) (r : Fin m) : ℝ :=
  dotProduct (deriv (fun s ↦ linearMomentum mMass (deriv (fun τ ↦ X (q τ) τ) s)) t - F t)
    (nncTangentVec X α (q t) (projFirst m κ (deriv q t)) t r)

theorem nncEquationResidual_def (mMass : Fin D → ℝ) (X : (Fin (m + κ) → ℝ) → ℝ → Fin D → ℝ)
    (α : Fin κ → (Fin (m + κ) → ℝ) → (Fin m → ℝ) → ℝ → ℝ)
    (q : ℝ → Fin (m + κ) → ℝ) (F : ℝ → Fin D → ℝ) (t : ℝ) (r : Fin m) :
    nncEquationResidual mMass X α q F t r =
      dotProduct (deriv (fun s ↦ linearMomentum mMass (deriv (fun τ ↦ X (q τ) τ) s)) t - F t)
        (nncTangentVec X α (q t) (projFirst m κ (deriv q t)) t r) := by rfl

@[simp] theorem nncEquationResidual_apply (mMass : Fin D → ℝ)
    (X : (Fin (m + κ) → ℝ) → ℝ → Fin D → ℝ)
    (α : Fin κ → (Fin (m + κ) → ℝ) → (Fin m → ℝ) → ℝ → ℝ)
    (q : ℝ → Fin (m + κ) → ℝ) (F : ℝ → Fin D → ℝ) (t : ℝ) (r : Fin m) :
    nncEquationResidual mMass X α q F t r =
      dotProduct (deriv (fun s ↦ linearMomentum mMass (deriv (fun τ ↦ X (q τ) τ) s)) t - F t)
        (nncTangentVec X α (q t) (projFirst m κ (deriv q t)) t r) := by rfl

/-- Permuted `(NNC)` residual `E_{\sigma_i} = (\dot{Q} - F) \cdot X_{\sigma_i}`. -/
noncomputable def permutedNNCEquationResidual (mMass : Fin D → ℝ)
    (X : (Fin (m + κ) → ℝ) → ℝ → Fin D → ℝ) (σ : Equiv.Perm (Fin (m + κ)))
    (αSig : Fin κ → (Fin (m + κ) → ℝ) → (Fin m → ℝ) → ℝ → ℝ)
    (q : ℝ → Fin (m + κ) → ℝ) (F : ℝ → Fin D → ℝ) (t : ℝ) (i : Fin m) : ℝ :=
  dotProduct (deriv (fun s ↦ linearMomentum mMass (deriv (fun τ ↦ X (q τ) τ) s)) t - F t)
    (permutedNNCTangentVec X σ αSig (q t) (permFirst σ (deriv q t)) t i)

theorem permutedNNCEquationResidual_def (mMass : Fin D → ℝ)
    (X : (Fin (m + κ) → ℝ) → ℝ → Fin D → ℝ) (σ : Equiv.Perm (Fin (m + κ)))
    (αSig : Fin κ → (Fin (m + κ) → ℝ) → (Fin m → ℝ) → ℝ → ℝ)
    (q : ℝ → Fin (m + κ) → ℝ) (F : ℝ → Fin D → ℝ) (t : ℝ) (i : Fin m) :
    permutedNNCEquationResidual mMass X σ αSig q F t i =
      dotProduct (deriv (fun s ↦ linearMomentum mMass (deriv (fun τ ↦ X (q τ) τ) s)) t - F t)
        (permutedNNCTangentVec X σ αSig (q t) (permFirst σ (deriv q t)) t i) := by rfl

@[simp] theorem permutedNNCEquationResidual_apply (mMass : Fin D → ℝ)
    (X : (Fin (m + κ) → ℝ) → ℝ → Fin D → ℝ) (σ : Equiv.Perm (Fin (m + κ)))
    (αSig : Fin κ → (Fin (m + κ) → ℝ) → (Fin m → ℝ) → ℝ → ℝ)
    (q : ℝ → Fin (m + κ) → ℝ) (F : ℝ → Fin D → ℝ) (t : ℝ) (i : Fin m) :
    permutedNNCEquationResidual mMass X σ αSig q F t i =
      dotProduct (deriv (fun s ↦ linearMomentum mMass (deriv (fun τ ↦ X (q τ) τ) s)) t - F t)
        (permutedNNCTangentVec X σ αSig (q t) (permFirst σ (deriv q t)) t i) := by rfl

/-- **Proposition 2, ambient Newtonian pointwise form**:
`E_{\sigma_i} = \sum_{r=1}^m (\partial \dot{q}_r / \partial \dot{q}_{\sigma_i}) E_r`. -/
theorem permutedNNC_equations_eq (mMass : Fin D → ℝ) (X : (Fin (m + κ) → ℝ) → ℝ → Fin D → ℝ)
    (σ : Equiv.Perm (Fin (m + κ))) (α αSig : Fin κ → (Fin (m + κ) → ℝ) → (Fin m → ℝ) → ℝ → ℝ)
    (q : ℝ → Fin (m + κ) → ℝ) (F : ℝ → Fin D → ℝ) (t : ℝ)
    (hα : ∀ ν : Fin κ, DifferentiableAt ℝ (fun w ↦ α ν (q t) w t) (projFirst m κ (deriv q t)))
    (hαSig : ∀ ν : Fin κ,
      DifferentiableAt ℝ (fun u ↦ αSig ν (q t) u t) (permFirst σ (deriv q t)))
    (hconstr_sig : ∀ ν : Fin κ, permConstraint σ αSig ν (q t) (deriv q t) t = 0)
    (hcompat : ∀ᶠ u in 𝓝 (permFirst σ (deriv q t)),
      ∀ ν : Fin κ, explicitConstraint α ν (q t) (embedPerm σ αSig (q t) u t) t = 0)
    (i : Fin m) :
    permutedNNCEquationResidual mMass X σ αSig q F t i =
      ∑ r : Fin m, velChangeJacobianT σ αSig (q t) (permFirst σ (deriv q t)) t i r *
        nncEquationResidual mMass X α q F t r := by
  have hvel : velChangeMap σ αSig (q t) (permFirst σ (deriv q t)) t = projFirst m κ (deriv q t) :=
    velChangeMap_permFirst_eq_projFirst σ αSig hconstr_sig
  have hα' : ∀ ν : Fin κ, DifferentiableAt ℝ (fun w ↦ α ν (q t) w t)
      (velChangeMap σ αSig (q t) (permFirst σ (deriv q t)) t) := by rwa [hvel]
  have htan := permutedNNCTangentVec_eq_sum_velChangeJacobianT X σ α αSig hα' hαSig hcompat i
  rw [hvel] at htan
  simp only [permutedNNCEquationResidual_apply, nncEquationResidual_apply, htan, dotProduct,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
  ring

/-- **Proposition 2, ambient Newtonian matrix-vector form**:
`E_\sigma = J^T E`. -/
theorem permutedNNC_equations_eq_mulVec (mMass : Fin D → ℝ)
    (X : (Fin (m + κ) → ℝ) → ℝ → Fin D → ℝ) (σ : Equiv.Perm (Fin (m + κ)))
    (α αSig : Fin κ → (Fin (m + κ) → ℝ) → (Fin m → ℝ) → ℝ → ℝ)
    (q : ℝ → Fin (m + κ) → ℝ) (F : ℝ → Fin D → ℝ) (t : ℝ)
    (hα : ∀ ν : Fin κ, DifferentiableAt ℝ (fun w ↦ α ν (q t) w t) (projFirst m κ (deriv q t)))
    (hαSig : ∀ ν : Fin κ,
      DifferentiableAt ℝ (fun u ↦ αSig ν (q t) u t) (permFirst σ (deriv q t)))
    (hconstr_sig : ∀ ν : Fin κ, permConstraint σ αSig ν (q t) (deriv q t) t = 0)
    (hcompat : ∀ᶠ u in 𝓝 (permFirst σ (deriv q t)),
      ∀ ν : Fin κ, explicitConstraint α ν (q t) (embedPerm σ αSig (q t) u t) t = 0) :
    permutedNNCEquationResidual mMass X σ αSig q F t =
      (velChangeJacobianT σ αSig (q t) (permFirst σ (deriv q t)) t).mulVec
        (nncEquationResidual mMass X α q F t) := by
  ext i; exact permutedNNC_equations_eq mMass X σ α αSig q F t hα hαSig hconstr_sig hcompat i

/-- Newton's equation and ideal `(NNC)` constraints imply `permutedNNCEquationResidual = 0`. -/
theorem permutedNNC_equations_eq_zero_of_newton (mMass : Fin D → ℝ)
    (X : (Fin (m + κ) → ℝ) → ℝ → Fin D → ℝ) (σ : Equiv.Perm (Fin (m + κ)))
    (α αSig : Fin κ → (Fin (m + κ) → ℝ) → (Fin m → ℝ) → ℝ → ℝ)
    (q : ℝ → Fin (m + κ) → ℝ) (F Φ : ℝ → Fin D → ℝ) (t : ℝ)
    (hα : ∀ ν : Fin κ, DifferentiableAt ℝ (fun w ↦ α ν (q t) w t) (projFirst m κ (deriv q t)))
    (hαSig : ∀ ν : Fin κ,
      DifferentiableAt ℝ (fun u ↦ αSig ν (q t) u t) (permFirst σ (deriv q t)))
    (hconstr_sig : ∀ ν : Fin κ, permConstraint σ αSig ν (q t) (deriv q t) t = 0)
    (hcompat : ∀ᶠ u in 𝓝 (permFirst σ (deriv q t)),
      ∀ ν : Fin κ, explicitConstraint α ν (q t) (embedPerm σ αSig (q t) u t) t = 0)
    (hnewton : SatisfiesNewton mMass (fun s ↦ X (q s) s) F Φ t)
    (hideal : ∀ w : Fin m → ℝ,
      dotProduct (Φ t) (nncVirtualDisp X α (q t) (projFirst m κ (deriv q t)) t w) = 0)
    (i : Fin m) : permutedNNCEquationResidual mMass X σ αSig q F t i = 0 := by
  rw [permutedNNC_equations_eq mMass X σ α αSig q F t hα hαSig hconstr_sig hcompat i]
  refine Finset.sum_eq_zero fun r _ ↦ ?_
  rw [nncEquationResidual_apply,
    nncEquationsOfMotion_of_newton mMass X α q F Φ t hnewton hideal r, mul_zero]

/-- Pure Voronec equation residual `E_r` (`\label{vnl}` with generalized forces moved to LHS). -/
noncomputable def voronecResidual (mMass : Fin D → ℝ) (X : (Fin (m + κ) → ℝ) → ℝ → Fin D → ℝ)
    (α : Fin κ → (Fin (m + κ) → ℝ) → (Fin m → ℝ) → ℝ → ℝ)
    (q : ℝ → Fin (m + κ) → ℝ) (F : ℝ → Fin D → ℝ) (t : ℝ) (r : Fin m) : ℝ :=
  voronecLHS (lagrangianKineticEnergy mMass X) α r q t -
    (generalizedForce (F t) X (q t) t (Fin.castAdd κ r) +
      ∑ ν : Fin κ, partialDeriv r (fun w ↦ α ν (q t) w t) (projFirst m κ (deriv q t)) *
        generalizedForce (F t) X (q t) t (Fin.natAdd m ν))

theorem voronecResidual_def (mMass : Fin D → ℝ) (X : (Fin (m + κ) → ℝ) → ℝ → Fin D → ℝ)
    (α : Fin κ → (Fin (m + κ) → ℝ) → (Fin m → ℝ) → ℝ → ℝ)
    (q : ℝ → Fin (m + κ) → ℝ) (F : ℝ → Fin D → ℝ) (t : ℝ) (r : Fin m) :
    voronecResidual mMass X α q F t r =
      voronecLHS (lagrangianKineticEnergy mMass X) α r q t -
        (generalizedForce (F t) X (q t) t (Fin.castAdd κ r) +
          ∑ ν : Fin κ, partialDeriv r (fun w ↦ α ν (q t) w t) (projFirst m κ (deriv q t)) *
            generalizedForce (F t) X (q t) t (Fin.natAdd m ν)) := by rfl

@[simp] theorem voronecResidual_apply (mMass : Fin D → ℝ) (X : (Fin (m + κ) → ℝ) → ℝ → Fin D → ℝ)
    (α : Fin κ → (Fin (m + κ) → ℝ) → (Fin m → ℝ) → ℝ → ℝ)
    (q : ℝ → Fin (m + κ) → ℝ) (F : ℝ → Fin D → ℝ) (t : ℝ) (r : Fin m) :
    voronecResidual mMass X α q F t r =
      voronecLHS (lagrangianKineticEnergy mMass X) α r q t -
        (generalizedForce (F t) X (q t) t (Fin.castAdd κ r) +
          ∑ ν : Fin κ, partialDeriv r (fun w ↦ α ν (q t) w t) (projFirst m κ (deriv q t)) *
            generalizedForce (F t) X (q t) t (Fin.natAdd m ν)) := by rfl

/-- Identification of the pure Voronec residual with `(\dot{Q} - F) \cdot X_r`. -/
theorem voronecResidual_eq_nncEquationResidual (mMass : Fin D → ℝ)
    (X : (Fin (m + κ) → ℝ) → ℝ → Fin D → ℝ)
    (α : Fin κ → (Fin (m + κ) → ℝ) → (Fin m → ℝ) → ℝ → ℝ)
    (q : ℝ → Fin (m + κ) → ℝ) (F : ℝ → Fin D → ℝ) (t : ℝ)
    (hX : ∀ a : Fin D,
      ContDiffAt ℝ 3 (fun p : (Fin (m + κ) → ℝ) × ℝ ↦ X p.1 p.2 a) (q t, t))
    (hα : ∀ ν : Fin κ, ContDiffAt ℝ 2
      (fun p : (Fin (m + κ) → ℝ) × (Fin m → ℝ) × ℝ ↦ α ν p.1 p.2.1 p.2.2)
      (q t, projFirst m κ (deriv q t), t))
    (hq : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ q s)
    (hdq : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ (deriv q) s)
    (hconstr : ∀ᶠ s in 𝓝 t, ∀ ν : Fin κ, explicitConstraint α ν (q s) (deriv q s) s = 0)
    (r : Fin m) :
    voronecResidual mMass X α q F t r = nncEquationResidual mMass X α q F t r := by
  have hX2 : ∀ a : Fin D,
      ContDiffAt ℝ 2 (fun p : (Fin (m + κ) → ℝ) × ℝ ↦ X p.1 p.2 a) (q t, t) :=
    fun a ↦ (hX a).of_le (by norm_num)
  have hT2 := contDiffAt_lagrangianKineticEnergy mMass X hX
  have heq_vnl := lagrangianDeriv_add_sum_velPartial_eq_voronecLHS
    (lagrangianKineticEnergy mMass X) α hT2 hα hq hdq hconstr r
  have hqxr := dotProduct_deriv_momentum_nncTangentVec_eq mMass X α hX2 hq hdq.self_of_nhds r
  have hF_split :
      dotProduct (F t) (nncTangentVec X α (q t) (projFirst m κ (deriv q t)) t r) =
        generalizedForce (F t) X (q t) t (Fin.castAdd κ r) +
          ∑ ν : Fin κ, partialDeriv r (fun w ↦ α ν (q t) w t) (projFirst m κ (deriv q t)) *
            generalizedForce (F t) X (q t) t (Fin.natAdd m ν) := by
    simp only [dotProduct, nncTangentVec_apply, generalizedForce_apply, mul_add,
      Finset.sum_add_distrib, Finset.mul_sum]
    refine congrArg₂ (· + ·) rfl ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ν _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
    ring
  have hsub :
      nncEquationResidual mMass X α q F t r =
        dotProduct (deriv (fun s ↦ linearMomentum mMass (deriv (fun τ ↦ X (q τ) τ) s)) t)
            (nncTangentVec X α (q t) (projFirst m κ (deriv q t)) t r) -
          dotProduct (F t) (nncTangentVec X α (q t) (projFirst m κ (deriv q t)) t r) := by
    simp only [nncEquationResidual_apply, dotProduct, Pi.sub_apply, sub_mul,
      Finset.sum_sub_distrib]
  rw [voronecResidual_apply, hsub, hqxr, heq_vnl, hF_split]

private lemma contDiffAt_permParam (σ : Equiv.Perm (Fin (m + κ)))
    (X : (Fin (m + κ) → ℝ) → ℝ → Fin D → ℝ) {q : Fin (m + κ) → ℝ} {t : ℝ}
    (hX : ∀ a : Fin D,
      ContDiffAt ℝ 3 (fun p : (Fin (m + κ) → ℝ) × ℝ ↦ X p.1 p.2 a) (q, t)) (a : Fin D) :
    ContDiffAt ℝ 3
      (fun p : (Fin (m + κ) → ℝ) × ℝ ↦ permParam σ X p.1 p.2 a) (permVec σ q, t) := by
  let L : (Fin (m + κ) → ℝ) × ℝ →L[ℝ] (Fin (m + κ) → ℝ) × ℝ :=
    (permVecCLM σ.symm).prodMap (ContinuousLinearMap.id ℝ ℝ)
  have hLval : L (permVec σ q, t) = (q, t) := by ext j <;> simp [L, permVecCLM_apply]
  exact (hLval ▸ hX a).comp (permVec σ q, t) L.contDiff.contDiffAt

private lemma contDiffAt_permAlpha (σ : Equiv.Perm (Fin (m + κ)))
    (αSig : Fin κ → (Fin (m + κ) → ℝ) → (Fin m → ℝ) → ℝ → ℝ)
    {q : Fin (m + κ) → ℝ} {u_m : Fin m → ℝ} {t : ℝ}
    (hαSig : ∀ ν : Fin κ, ContDiffAt ℝ 2
      (fun p : (Fin (m + κ) → ℝ) × (Fin m → ℝ) × ℝ ↦ αSig ν p.1 p.2.1 p.2.2) (q, u_m, t))
    (ν : Fin κ) :
    ContDiffAt ℝ 2
      (fun p : (Fin (m + κ) → ℝ) × (Fin m → ℝ) × ℝ ↦ permAlpha σ αSig ν p.1 p.2.1 p.2.2)
      (permVec σ q, u_m, t) := by
  let L : (Fin (m + κ) → ℝ) × (Fin m → ℝ) × ℝ →L[ℝ] (Fin (m + κ) → ℝ) × (Fin m → ℝ) × ℝ :=
    (permVecCLM σ.symm).prodMap (ContinuousLinearMap.id ℝ ((Fin m → ℝ) × ℝ))
  have hLval : L (permVec σ q, u_m, t) = (q, u_m, t) := by simp [L, permVecCLM_apply]
  exact (hLval ▸ hαSig ν).comp (permVec σ q, u_m, t) L.contDiff.contDiffAt

private lemma alpha_differentiableAt_vel {α : Fin κ → (Fin (m + κ) → ℝ) → (Fin m → ℝ) → ℝ → ℝ}
    {q : Fin (m + κ) → ℝ} {v_m : Fin m → ℝ} {t : ℝ} (ν : Fin κ)
    (hα : ContDiffAt ℝ 2
      (fun p : (Fin (m + κ) → ℝ) × (Fin m → ℝ) × ℝ ↦ α ν p.1 p.2.1 p.2.2) (q, v_m, t)) :
    DifferentiableAt ℝ (fun w ↦ α ν q w t) v_m := by
  have hd := hα.differentiableAt (by norm_num)
  rw [show (fun w ↦ α ν q w t) =
    (fun p : (Fin (m + κ) → ℝ) × (Fin m → ℝ) × ℝ ↦ α ν p.1 p.2.1 p.2.2) ∘
      (fun w ↦ (q, w, t)) from rfl]
  exact DifferentiableAt.comp (f := fun w : Fin m → ℝ ↦ (q, w, t)) v_m hd
    ((hasFDerivAt_const (𝕜 := ℝ) q v_m).prodMk
      ((hasFDerivAt_id (𝕜 := ℝ) v_m).prodMk (hasFDerivAt_const (𝕜 := ℝ) t v_m))).differentiableAt

/-- **Proposition 2, pure Voronec LHS pointwise form**:
the permuted Voronec residual equals the `J^T`-linear combination of original Voronec residuals. -/
theorem voronecEquationsResidual_permuted_eq (mMass : Fin D → ℝ)
    (X : (Fin (m + κ) → ℝ) → ℝ → Fin D → ℝ) (σ : Equiv.Perm (Fin (m + κ)))
    (α αSig : Fin κ → (Fin (m + κ) → ℝ) → (Fin m → ℝ) → ℝ → ℝ)
    (q : ℝ → Fin (m + κ) → ℝ) (F : ℝ → Fin D → ℝ) (t : ℝ)
    (hX : ∀ a : Fin D,
      ContDiffAt ℝ 3 (fun p : (Fin (m + κ) → ℝ) × ℝ ↦ X p.1 p.2 a) (q t, t))
    (hα : ∀ ν : Fin κ, ContDiffAt ℝ 2
      (fun p : (Fin (m + κ) → ℝ) × (Fin m → ℝ) × ℝ ↦ α ν p.1 p.2.1 p.2.2)
      (q t, projFirst m κ (deriv q t), t))
    (hαSig : ∀ ν : Fin κ, ContDiffAt ℝ 2
      (fun p : (Fin (m + κ) → ℝ) × (Fin m → ℝ) × ℝ ↦ αSig ν p.1 p.2.1 p.2.2)
      (q t, permFirst σ (deriv q t), t))
    (hq : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ q s)
    (hdq : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ (deriv q) s)
    (hconstr : ∀ᶠ s in 𝓝 t, ∀ ν : Fin κ, explicitConstraint α ν (q s) (deriv q s) s = 0)
    (hconstr_sig : ∀ᶠ s in 𝓝 t, ∀ ν : Fin κ, permConstraint σ αSig ν (q s) (deriv q s) s = 0)
    (hcompat : ∀ᶠ u in 𝓝 (permFirst σ (deriv q t)),
      ∀ ν : Fin κ, explicitConstraint α ν (q t) (embedPerm σ αSig (q t) u t) t = 0)
    (i : Fin m) :
    voronecResidual mMass (permParam σ X) (permAlpha σ αSig) (fun s ↦ permVec σ (q s)) F t i =
      ∑ r : Fin m, velChangeJacobianT σ αSig (q t) (permFirst σ (deriv q t)) t i r *
        voronecResidual mMass X α q F t r := by
  let qSig : ℝ → Fin (m + κ) → ℝ := fun s ↦ permVec σ (q s)
  have hqSig : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ qSig s :=
    hq.mono fun s hs ↦ (permVecCLM σ).differentiableAt.comp s hs
  have hdqSig_eq : ∀ᶠ s in 𝓝 t, deriv qSig s = permVec σ (deriv q s) :=
    hq.mono fun s hs ↦ deriv_permVec hs
  have hdqSig : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ (deriv qSig) s :=
    ((hdq.mono fun s hs ↦ (permVecCLM σ).differentiableAt.comp s hs).and
      hdqSig_eq.eventually_nhds).mono fun s ⟨hs, heq⟩ ↦ hs.congr_of_eventuallyEq heq
  have hproj_sig_t : projFirst m κ (deriv qSig t) = permFirst σ (deriv q t) := by
    rw [hdqSig_eq.self_of_nhds, permFirst_eq_projFirst_permVec]
  have hαSig_sig : ∀ ν : Fin κ, ContDiffAt ℝ 2
      (fun p : (Fin (m + κ) → ℝ) × (Fin m → ℝ) × ℝ ↦ permAlpha σ αSig ν p.1 p.2.1 p.2.2)
      (qSig t, projFirst m κ (deriv qSig t), t) := fun ν ↦ by
    rw [hproj_sig_t]; exact contDiffAt_permAlpha σ αSig hαSig ν
  have hconstr_sig' : ∀ᶠ s in 𝓝 t,
      ∀ ν : Fin κ, explicitConstraint (permAlpha σ αSig) ν (qSig s) (deriv qSig s) s = 0 :=
    (hconstr_sig.and hdqSig_eq).mono fun s ⟨hcs, hds⟩ ν ↦ by
      rw [hds, ← permConstraint_eq_explicitConstraint_perm]; exact hcs ν
  have hv_orig := voronecResidual_eq_nncEquationResidual mMass X α q F t hX hα hq hdq hconstr
  have hv_sig := voronecResidual_eq_nncEquationResidual mMass (permParam σ X)
    (permAlpha σ αSig) qSig F t (contDiffAt_permParam σ X hX) hαSig_sig hqSig hdqSig
    hconstr_sig' i
  have hα_vel : ∀ ν : Fin κ,
      DifferentiableAt ℝ (fun w ↦ α ν (q t) w t) (projFirst m κ (deriv q t)) :=
    fun ν ↦ alpha_differentiableAt_vel ν (hα ν)
  have hαSig_vel : ∀ ν : Fin κ,
      DifferentiableAt ℝ (fun u ↦ αSig ν (q t) u t) (permFirst σ (deriv q t)) :=
    fun ν ↦ alpha_differentiableAt_vel ν (hαSig ν)
  have hnnc_eq :
      nncEquationResidual mMass (permParam σ X) (permAlpha σ αSig) qSig F t i =
        permutedNNCEquationResidual mMass X σ αSig q F t i := by
    have hXcurve : (fun τ ↦ permParam σ X (qSig τ) τ) = fun τ ↦ X (q τ) τ :=
      funext fun τ ↦ by simp [qSig]
    have htan := permutedNNCTangentVec_eq_nncTangentVec X σ αSig hαSig_vel i
    simp only [nncEquationResidual_apply, permutedNNCEquationResidual_apply, hXcurve]
    rw [hproj_sig_t, htan]
  rw [hv_sig, hnnc_eq, permutedNNC_equations_eq mMass X σ α αSig q F t hα_vel hαSig_vel
    hconstr_sig.self_of_nhds hcompat i]
  exact Finset.sum_congr rfl fun r _ ↦ by rw [hv_orig r]

/-- **Proposition 2, pure Voronec LHS matrix-vector form**:
`E_\sigma = J^T E`. -/
theorem voronecEquationsResidual_permuted_eq_mulVec (mMass : Fin D → ℝ)
    (X : (Fin (m + κ) → ℝ) → ℝ → Fin D → ℝ) (σ : Equiv.Perm (Fin (m + κ)))
    (α αSig : Fin κ → (Fin (m + κ) → ℝ) → (Fin m → ℝ) → ℝ → ℝ)
    (q : ℝ → Fin (m + κ) → ℝ) (F : ℝ → Fin D → ℝ) (t : ℝ)
    (hX : ∀ a : Fin D,
      ContDiffAt ℝ 3 (fun p : (Fin (m + κ) → ℝ) × ℝ ↦ X p.1 p.2 a) (q t, t))
    (hα : ∀ ν : Fin κ, ContDiffAt ℝ 2
      (fun p : (Fin (m + κ) → ℝ) × (Fin m → ℝ) × ℝ ↦ α ν p.1 p.2.1 p.2.2)
      (q t, projFirst m κ (deriv q t), t))
    (hαSig : ∀ ν : Fin κ, ContDiffAt ℝ 2
      (fun p : (Fin (m + κ) → ℝ) × (Fin m → ℝ) × ℝ ↦ αSig ν p.1 p.2.1 p.2.2)
      (q t, permFirst σ (deriv q t), t))
    (hq : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ q s)
    (hdq : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ (deriv q) s)
    (hconstr : ∀ᶠ s in 𝓝 t, ∀ ν : Fin κ, explicitConstraint α ν (q s) (deriv q s) s = 0)
    (hconstr_sig : ∀ᶠ s in 𝓝 t, ∀ ν : Fin κ, permConstraint σ αSig ν (q s) (deriv q s) s = 0)
    (hcompat : ∀ᶠ u in 𝓝 (permFirst σ (deriv q t)),
      ∀ ν : Fin κ, explicitConstraint α ν (q t) (embedPerm σ αSig (q t) u t) t = 0) :
    voronecResidual mMass (permParam σ X) (permAlpha σ αSig) (fun s ↦ permVec σ (q s)) F t =
      (velChangeJacobianT σ αSig (q t) (permFirst σ (deriv q t)) t).mulVec
        (voronecResidual mMass X α q F t) := by
  ext i
  exact voronecEquationsResidual_permuted_eq mMass X σ α αSig q F t hX hα hαSig hq hdq hconstr
    hconstr_sig hcompat i

/-- Equivalence of original and permuted Voronec equations when `velChangeJacobianT` is
invertible (`IsUnit det`). -/
theorem forall_permuted_voronecResidual_eq_zero_iff_of_isUnit (mMass : Fin D → ℝ)
    (X : (Fin (m + κ) → ℝ) → ℝ → Fin D → ℝ) (σ : Equiv.Perm (Fin (m + κ)))
    (α αSig : Fin κ → (Fin (m + κ) → ℝ) → (Fin m → ℝ) → ℝ → ℝ)
    (q : ℝ → Fin (m + κ) → ℝ) (F : ℝ → Fin D → ℝ) (t : ℝ)
    (hX : ∀ a : Fin D,
      ContDiffAt ℝ 3 (fun p : (Fin (m + κ) → ℝ) × ℝ ↦ X p.1 p.2 a) (q t, t))
    (hα : ∀ ν : Fin κ, ContDiffAt ℝ 2
      (fun p : (Fin (m + κ) → ℝ) × (Fin m → ℝ) × ℝ ↦ α ν p.1 p.2.1 p.2.2)
      (q t, projFirst m κ (deriv q t), t))
    (hαSig : ∀ ν : Fin κ, ContDiffAt ℝ 2
      (fun p : (Fin (m + κ) → ℝ) × (Fin m → ℝ) × ℝ ↦ αSig ν p.1 p.2.1 p.2.2)
      (q t, permFirst σ (deriv q t), t))
    (hq : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ q s)
    (hdq : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ (deriv q) s)
    (hconstr : ∀ᶠ s in 𝓝 t, ∀ ν : Fin κ, explicitConstraint α ν (q s) (deriv q s) s = 0)
    (hconstr_sig : ∀ᶠ s in 𝓝 t, ∀ ν : Fin κ, permConstraint σ αSig ν (q s) (deriv q s) s = 0)
    (hcompat : ∀ᶠ u in 𝓝 (permFirst σ (deriv q t)),
      ∀ ν : Fin κ, explicitConstraint α ν (q t) (embedPerm σ αSig (q t) u t) t = 0)
    (hdet : IsUnit (velChangeJacobianT σ αSig (q t) (permFirst σ (deriv q t)) t).det) :
    (∀ i : Fin m,
      voronecResidual mMass (permParam σ X) (permAlpha σ αSig)
        (fun s ↦ permVec σ (q s)) F t i = 0) ↔
      (∀ r : Fin m, voronecResidual mMass X α q F t r = 0) := by
  let J := velChangeJacobianT σ αSig (q t) (permFirst σ (deriv q t)) t
  have hmul := voronecEquationsResidual_permuted_eq_mulVec mMass X σ α αSig q F t hX hα hαSig
    hq hdq hconstr hconstr_sig hcompat
  constructor
  · intro h
    have h0 : J.mulVec (voronecResidual mMass X α q F t) = 0 := by
      rw [← hmul]; ext i; exact h i
    have hinv := congrArg J⁻¹.mulVec h0
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul J hdet, Matrix.one_mulVec,
      Matrix.mulVec_zero] at hinv
    exact fun r ↦ congrFun hinv r
  · intro h i
    have h0 : voronecResidual mMass X α q F t = 0 := funext h
    exact congrFun (by rw [hmul, h0, Matrix.mulVec_zero] :
      voronecResidual mMass (permParam σ X) (permAlpha σ αSig)
        (fun s ↦ permVec σ (q s)) F t = 0) i

end PermutedEquationsOfMotion

end Papers.arxiv_2305_17136
