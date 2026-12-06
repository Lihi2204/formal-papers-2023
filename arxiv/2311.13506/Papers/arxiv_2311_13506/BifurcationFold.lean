module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuela Aguiar, Pedro Soares, "The
   Bifurcation Coalescence Problem for Feedforward Coalescence Networks", arXiv:2311.13506,
   https://arxiv.org/abs/2311.13506. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2311_13506.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Calculus.SecondDerivative

/-!
# Quadratic Hessian `H` and Fold-Extension Bifurcation Branches for FFCNs

Formalization of the quadratic Hessian vector `H` on the reduced `N₂ \ {c}` vector field, its
explicit expansion and network-only generic non-degeneracy characterization, the implicit fold
solution curve and its second-derivative equation, and the square-root fold-extension bifurcation
branches for feedforward coalescence networks (FFCNs), proved under standard Lean axioms.

## Main declarations

- `isDiffusive_sndDeriv_sum_eq_zero`: diffusive second-derivative identity `h₁₁ + 2 h₁₂ + h₂₂ = 0`.
- `hessianQuadH_smul`, `hessianQuadH_apply_eq`, `hessianQuadH_apply_of_eigenvector`: quadratic
  homogeneity and explicit coordinate formulas for `hessianQuadH W₂ g h v`.
- `range_dropFirstSubmatrix_eq_of_bifCond`, `hessianQuadH_notMem_range_generic_iff`: equivalence
  between open-dense generic non-degeneracy `H ∉ Im(\underline{\overline{J}}_F^{N₂})` over
  `(g_{xx}, h_{22})` and the purely network-structural condition on `Im(L_{\overline{N}_2} - μ I)`.
- `exists_fold_implicit_curve`: implicit curve `(x₂Curve, z_lam)` parameterized by a nonvanishing
  kernel coordinate `e`, together with its first derivatives, second-derivative balance equation,
  and `z_lam''(0) ≠ 0 ↔ H ∉ Im(\underline{\overline{J}}_F^{N₂})`.
- `exists_fold_branches_of_implicit_curve`, `exists_fold_extension_branches`: pairs of distinct
  `√|λ|` fold-extension bifurcation branches on `[0, δ)` (when `z_lam''(0) > 0`) or `(-δ, 0]`
  (when `z_lam''(0) < 0`).

## Source correspondence

Anchored to `main.tex` (`arXiv:2311.13506v1`, Section 3.2):
- Implicit fold curve, second-derivative balance, and half-line selection (L1613–1647):
  `exists_fold_implicit_curve`, `exists_fold_branches_of_implicit_curve`.
- Fold-extension bifurcation theorem (`\label{prop:extbifbra}`, L1651–1658):
  `exists_fold_extension_branches`.
- Diffusive Hessian expansion and network-structural genericity (Remark L1662–1677):
  `isDiffusive_sndDeriv_sum_eq_zero`, `hessianQuadH_apply_eq`, `hessianQuadH_apply_of_eigenvector`,
  `range_dropFirstSubmatrix_eq_of_bifCond`, `hessianQuadH_notMem_range_generic_iff`.

## Formalization Notes

In `arXiv:2311.13506v1`, Proposition `\label{prop:extbifbra}` (`main.tex:1651–1658`) states that
any `N₁` bifurcation branch `(b₁, b_c)` on a branch domain `D₁` extends to two fold branches on
`D₁ ∩ D₂` (`D₂ = [0, δ)` or `(-δ, 0]`), omitting the compatibility condition that `D₁` contain
the fold half-line `D₂` (automatically satisfied when `D₁ = (-ε, ε)`, but failing when `D₁` is
one-sided on the opposite half-line so `D₁ ∩ D₂ = {0}`). `exists_fold_branches_of_implicit_curve`
and `exists_fold_extension_branches` prove the sharp theorem for arbitrary `D₁` under half-line
compatibility, while `prop_extbifbra_counterexample_one_sided` (`CounterexampleShared.lean`)
exhibits an explicit one-sided counterexample.
-/

public section

namespace Papers.arxiv_2311_13506

open Matrix Finset Filter Set
open scoped Topology ContDiff

/-! ### 1. Quadratic Hessian `H` and Generic Non-Degeneracy -/

section HessianAndFold

private lemma exists_Ioo_forall_of_nhdsWithin {D : Set ℝ} {P : ℝ → Prop}
    (hP : ∀ᶠ lam in 𝓝[D] (0 : ℝ), P lam) :
    ∃ δ > (0 : ℝ), ∀ lam ∈ D ∩ Set.Ioo (-δ) δ, P lam := by
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hP
  obtain ⟨δ, hδ, h⟩ := hP
  exact ⟨δ, hδ, fun lam ⟨hD, hIoo⟩ ↦ h (by simpa [Real.dist_eq, abs_lt] using hIoo) hD⟩

private lemma continuousOn_joinVec {m₁ m₂ : ℕ} {D : Set ℝ} {b₁ : ℝ → Fin m₁ → ℝ}
    {bc : ℝ → ℝ} {b₂ : ℝ → Fin m₂ → ℝ} (h₁ : ContinuousOn b₁ D) (hc : ContinuousOn bc D)
    (h₂ : ContinuousOn b₂ D) :
    ContinuousOn (fun lam ↦ joinVec (b₁ lam) (bc lam) (b₂ lam)) D :=
  continuousOn_pi.mpr fun k ↦ by
    obtain ⟨i | j, rfl⟩ := finSumFinEquiv.surjective k
    · refine Fin.lastCases (hc.congr fun _ _ ↦ by simp [finSumFinEquiv_apply_left]) (fun p ↦ ?_) i
      exact ((continuous_apply p).comp_continuousOn h₁).congr
        fun _ _ ↦ by simp [finSumFinEquiv_apply_left]
    · exact ((continuous_apply j).comp_continuousOn h₂).congr
        fun _ _ ↦ by simp [finSumFinEquiv_apply_right]

private lemma iteratedDeriv_two_clm_comp {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) {γ : ℝ → E}
    (hγ : ContDiffAt ℝ 2 γ 0) :
    iteratedDeriv 2 (L ∘ γ) 0 = L (iteratedDeriv 2 γ 0) := by
  have hfd : fderiv ℝ (⇑L) = Function.const E L := funext fun _ ↦ L.fderiv
  have h2 : fderiv ℝ (fderiv ℝ (⇑L)) (γ 0) = 0 := by rw [hfd, fderiv_const]; rfl
  simpa [L.fderiv, h2] using TauCeti.iteratedDeriv_two_comp L.contDiff.contDiffAt hγ

private lemma iteratedDeriv_two_line {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} (hf : ContDiffAt ℝ 2 f 0) (v : E) :
    iteratedDeriv 2 (fun t : ℝ ↦ f (t • v)) 0 = fderiv ℝ (fderiv ℝ f) 0 v v := by
  let γ : ℝ → E := fun t ↦ t • v
  have hd : ∀ t : ℝ, HasDerivAt γ v t := fun t ↦ by simpa using (hasDerivAt_id t).smul_const v
  have h2 : iteratedDeriv 2 γ 0 = 0 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one,
      show deriv γ = fun _ ↦ v from funext fun t ↦ (hd t).deriv, deriv_const]
  have h := TauCeti.iteratedDeriv_two_comp
    (show ContDiffAt ℝ 2 f (γ 0) from by simpa [γ] using hf)
    (contDiffAt_id.smul contDiffAt_const)
  simpa [γ, Function.comp_def, (hd 0).deriv, h2] using h

@[simp] theorem hessianQuadH_apply {m₂ : ℕ} (W₂ : Matrix (Fin (m₂ + 1)) (Fin (m₂ + 1)) ℝ)
    (g : ℝ × ℝ → ℝ) (h : ℝ × ℝ × ℝ → ℝ) (v : Fin m₂ → ℝ) (j : Fin m₂) :
    hessianQuadH W₂ g h v j = fderiv ℝ (fun x₂ : Fin m₂ → ℝ ↦
      fderiv ℝ (fun y : Fin m₂ → ℝ ↦ tailSystem W₂ g h (0, y, 0)) x₂ v) 0 v j := rfl

@[simp] theorem hessianQuadH_zero {m₂ : ℕ} (W₂ : Matrix (Fin (m₂ + 1)) (Fin (m₂ + 1)) ℝ)
    (g : ℝ × ℝ → ℝ) (h : ℝ × ℝ × ℝ → ℝ) : hessianQuadH W₂ g h 0 = 0 := by
  simp [hessianQuadH_def]

/-- When `g` and `h` are `C²` at the origin, `hessianQuadH W₂ g h v` agrees with the second Fréchet
derivative of `y ↦ tailSystem W₂ g h (0, y, 0)` at `0` evaluated at `(v, v)`. -/
theorem hessianQuadH_eq_sndFDeriv {m₂ : ℕ} (W₂ : Matrix (Fin (m₂ + 1)) (Fin (m₂ + 1)) ℝ)
    {g : ℝ × ℝ → ℝ} {h : ℝ × ℝ × ℝ → ℝ}
    (hg : ContDiffAt ℝ 2 g (0, 0)) (hh : ContDiffAt ℝ 2 h (0, 0, 0)) (v : Fin m₂ → ℝ) :
    hessianQuadH W₂ g h v =
      fderiv ℝ (fderiv ℝ (fun y : Fin m₂ → ℝ ↦ tailSystem W₂ g h (0, y, 0))) 0 v v := by
  have hφ : ContDiffAt ℝ 2 (fun y : Fin m₂ → ℝ ↦ tailSystem W₂ g h (0, y, 0)) 0 :=
    (contDiffAt_tailSystem W₂ (fun _ ↦ hg) (fun _ ↦ hh) (fun _ _ ↦ hh)).comp (0 : Fin m₂ → ℝ)
      (contDiffAt_const.prodMk (contDiffAt_id.prodMk contDiffAt_const))
  rw [hessianQuadH_def, (hφ.hasFDerivAt_fderiv_apply le_rfl v).fderiv]; rfl

/-- Quadratic homogeneity `H(c • v) = c² • H(v)` of `hessianQuadH` when `g` and `h` are `C²` at the
origin. -/
theorem hessianQuadH_smul {m₂ : ℕ} (W₂ : Matrix (Fin (m₂ + 1)) (Fin (m₂ + 1)) ℝ)
    {g : ℝ × ℝ → ℝ} {h : ℝ × ℝ × ℝ → ℝ}
    (hg : ContDiffAt ℝ 2 g (0, 0)) (hh : ContDiffAt ℝ 2 h (0, 0, 0)) (c : ℝ) (v : Fin m₂ → ℝ) :
    hessianQuadH W₂ g h (c • v) = (c ^ 2) • hessianQuadH W₂ g h v := by
  rw [hessianQuadH_eq_sndFDeriv W₂ hg hh (c • v), hessianQuadH_eq_sndFDeriv W₂ hg hh v]
  simp [map_smul, smul_smul, sq]

private lemma hessianQuadH_apply_eq_iteratedDeriv {m₂ : ℕ}
    (W₂ : Matrix (Fin (m₂ + 1)) (Fin (m₂ + 1)) ℝ) {g : ℝ × ℝ → ℝ} {h : ℝ × ℝ × ℝ → ℝ}
    (hg : ContDiffAt ℝ 2 g (0, 0)) (hh : ContDiffAt ℝ 2 h (0, 0, 0))
    (v : Fin m₂ → ℝ) (j : Fin m₂) :
    hessianQuadH W₂ g h v j =
      iteratedDeriv 2 (fun t : ℝ ↦ tailSystem W₂ g h (0, t • v, 0) j) 0 := by
  let φ : (Fin m₂ → ℝ) → Fin m₂ → ℝ := fun y ↦ tailSystem W₂ g h (0, y, 0)
  have hφ : ContDiffAt ℝ 2 φ 0 :=
    (contDiffAt_tailSystem W₂ (fun _ ↦ hg) (fun _ ↦ hh) (fun _ _ ↦ hh)).comp (0 : Fin m₂ → ℝ)
      (contDiffAt_const.prodMk (contDiffAt_id.prodMk contDiffAt_const))
  let pj : (Fin m₂ → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) j
  have h1 := iteratedDeriv_two_line hφ v
  have h2 := iteratedDeriv_two_clm_comp pj
    ((show ContDiffAt ℝ 2 φ ((0 : ℝ) • v) from by simpa using hφ).comp 0
      (contDiffAt_id.smul contDiffAt_const))
  rw [hessianQuadH_eq_sndFDeriv W₂ hg hh v, ← h1]
  exact h2.symm

/-- For a diffusive coupling `h` that is `C²` at the origin, the spatial second partial derivatives
satisfy `h₁₁ + 2 h₁₂ + h₂₂ = 0`. -/
theorem isDiffusive_sndDeriv_sum_eq_zero {h : ℝ × ℝ × ℝ → ℝ} (hdiff : IsDiffusive h)
    (hh : ContDiffAt ℝ 2 h (0, 0, 0)) :
    fderiv ℝ (fderiv ℝ h) (0, 0, 0) (1, 0, 0) (1, 0, 0) +
      2 * fderiv ℝ (fderiv ℝ h) (0, 0, 0) (1, 0, 0) (0, 1, 0) +
      fderiv ℝ (fderiv ℝ h) (0, 0, 0) (0, 1, 0) (0, 1, 0) = 0 := by
  have hline := iteratedDeriv_two_line hh ((1 : ℝ), (1 : ℝ), (0 : ℝ))
  have hz : (fun t : ℝ ↦ h (t • ((1 : ℝ), (1 : ℝ), (0 : ℝ)))) = fun _ ↦ (0 : ℝ) :=
    funext fun t ↦ by simpa using hdiff t 0
  have hsplit : ((1 : ℝ), (1 : ℝ), (0 : ℝ)) = (1, 0, 0) + (0, 1, 0) := by ext <;> simp
  have hsymm : fderiv ℝ (fderiv ℝ h) (0, 0, 0) (0, 1, 0) (1, 0, 0) =
      fderiv ℝ (fderiv ℝ h) (0, 0, 0) (1, 0, 0) (0, 1, 0) :=
    (hh.isSymmSndFDerivAt (by norm_num)).eq _ _
  rw [hz, iteratedDeriv_const, ite_eq_right_iff.mpr (by omega), hsplit] at hline
  have he : fderiv ℝ (fderiv ℝ h) (0, 0, 0) ((1, 0, 0) + (0, 1, 0)) ((1, 0, 0) + (0, 1, 0)) = 0 :=
    hline.symm
  simp only [map_add, add_apply, hsymm] at he; linarith

private lemma iteratedDeriv_two_g_mul {g : ℝ × ℝ → ℝ} (hg : ContDiffAt ℝ 2 g (0, 0)) (a : ℝ) :
    iteratedDeriv 2 (fun t : ℝ ↦ g (t * a, 0)) 0 =
      a ^ 2 * fderiv ℝ (fderiv ℝ g) (0, 0) (1, 0) (1, 0) := by
  have h1 := iteratedDeriv_two_line hg (a, (0 : ℝ))
  have he : (fun t : ℝ ↦ g (t • (a, (0 : ℝ)))) = fun t ↦ g (t * a, 0) :=
    funext fun t ↦ by simp [Prod.smul_mk]
  have ha : (a, (0 : ℝ)) = a • ((1 : ℝ), (0 : ℝ)) := by ext <;> simp
  rw [he, ha] at h1
  change _ = fderiv ℝ (fderiv ℝ g) (0, 0) (a • (1, 0)) (a • (1, 0)) at h1
  rw [h1, map_smul, map_smul, smul_apply, smul_eq_mul, smul_eq_mul]; ring

private lemma iteratedDeriv_two_h_mul {h : ℝ × ℝ × ℝ → ℝ} (hh : ContDiffAt ℝ 2 h (0, 0, 0))
    (a b : ℝ) :
    iteratedDeriv 2 (fun t : ℝ ↦ h (t * a, t * b, 0)) 0 =
      a ^ 2 * fderiv ℝ (fderiv ℝ h) (0, 0, 0) (1, 0, 0) (1, 0, 0) +
        2 * a * b * fderiv ℝ (fderiv ℝ h) (0, 0, 0) (1, 0, 0) (0, 1, 0) +
        b ^ 2 * fderiv ℝ (fderiv ℝ h) (0, 0, 0) (0, 1, 0) (0, 1, 0) := by
  have h1 := iteratedDeriv_two_line hh (a, b, (0 : ℝ))
  have he : (fun t : ℝ ↦ h (t • (a, b, (0 : ℝ)))) = fun t ↦ h (t * a, t * b, 0) :=
    funext fun t ↦ by simp [Prod.smul_mk]
  have hab : (a, b, (0 : ℝ)) = a • ((1 : ℝ), 0, 0) + b • (0, (1 : ℝ), 0) := by ext <;> simp
  have hsymm : fderiv ℝ (fderiv ℝ h) (0, 0, 0) (0, 1, 0) (1, 0, 0) =
      fderiv ℝ (fderiv ℝ h) (0, 0, 0) (1, 0, 0) (0, 1, 0) :=
    (hh.isSymmSndFDerivAt (by norm_num)).eq _ _
  rw [he, hab] at h1
  change _ = fderiv ℝ (fderiv ℝ h) (0, 0, 0) (a • (1, 0, 0) + b • (0, 1, 0))
    (a • (1, 0, 0) + b • (0, 1, 0)) at h1
  rw [h1]; simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hsymm]; ring

/-- Explicit coordinate expansion of `hessianQuadH W₂ g h v` for any `v : Fin m₂ → ℝ` when `h` is
diffusive and `g` and `h` are `C²` at the origin. -/
theorem hessianQuadH_apply_eq {m₂ : ℕ} (W₂ : Matrix (Fin (m₂ + 1)) (Fin (m₂ + 1)) ℝ)
    {g : ℝ × ℝ → ℝ} {h : ℝ × ℝ × ℝ → ℝ} (hdiff : IsDiffusive h)
    (hg : ContDiffAt ℝ 2 g (0, 0)) (hh : ContDiffAt ℝ 2 h (0, 0, 0))
    (v : Fin m₂ → ℝ) (j : Fin m₂) :
    hessianQuadH W₂ g h v j =
      fderiv ℝ (fderiv ℝ g) (0, 0) (1, 0) (1, 0) * (v j) ^ 2 +
        fderiv ℝ (fderiv ℝ h) (0, 0, 0) (1, 0, 0) (1, 0, 0) *
          ((dropFirstSubmatrix W₂.outLaplacian *ᵥ v) j * v j) +
        fderiv ℝ (fderiv ℝ h) (0, 0, 0) (0, 1, 0) (0, 1, 0) *
          ∑ i : Fin m₂, W₂ j.succ i.succ * ((v i) ^ 2 - v j * v i) := by
  rw [hessianQuadH_apply_eq_iteratedDeriv W₂ hg hh]
  simp_rw [tailSystem_apply, Pi.smul_apply, smul_eq_mul]
  let fg : ℝ → ℝ := fun t ↦ g (t * v j, 0)
  let fhc : ℝ → ℝ := fun t ↦ W₂ j.succ 0 * h (t * v j, 0, 0)
  let fhi : Fin m₂ → ℝ → ℝ := fun i t ↦ W₂ j.succ i.succ * h (t * v j, t * v i, 0)
  have hg_cd : ContDiffAt ℝ 2 fg 0 :=
    (show ContDiffAt ℝ 2 g (0 * v j, 0) from by simpa using hg).comp
      (f := fun t : ℝ ↦ (t * v j, (0 : ℝ))) 0
      ((contDiffAt_id.mul contDiffAt_const).prodMk contDiffAt_const)
  have hhc_cd : ContDiffAt ℝ 2 fhc 0 :=
    contDiffAt_const.mul ((show ContDiffAt ℝ 2 h (0 * v j, 0, 0) from by simpa using hh).comp
      (f := fun t : ℝ ↦ (t * v j, (0 : ℝ), (0 : ℝ))) 0
      ((contDiffAt_id.mul contDiffAt_const).prodMk (contDiffAt_const.prodMk contDiffAt_const)))
  have hhi_cd : ∀ i : Fin m₂, ContDiffAt ℝ 2 (fhi i) 0 := fun i ↦
    contDiffAt_const.mul
      ((show ContDiffAt ℝ 2 h (0 * v j, 0 * v i, 0) from by simpa using hh).comp
        (f := fun t : ℝ ↦ (t * v j, t * v i, (0 : ℝ))) 0
        ((contDiffAt_id.mul contDiffAt_const).prodMk
          ((contDiffAt_id.mul contDiffAt_const).prodMk contDiffAt_const)))
  change iteratedDeriv 2 (fun t ↦ fg t + fhc t + ∑ i, fhi i t) 0 = _
  rw [iteratedDeriv_fun_add (hg_cd.add hhc_cd) (.sum fun i _ ↦ hhi_cd i),
    iteratedDeriv_fun_add hg_cd hhc_cd, iteratedDeriv_fun_sum fun i _ ↦ hhi_cd i]
  simp_rw [fhc, fhi, iteratedDeriv_const_mul_field]
  change iteratedDeriv 2 (fun t ↦ g (t * v j, 0)) 0 +
    W₂ j.succ 0 * iteratedDeriv 2 (fun t ↦ h (t * v j, 0, 0)) 0 +
    ∑ i, W₂ j.succ i.succ * iteratedDeriv 2 (fun t ↦ h (t * v j, t * v i, 0)) 0 = _
  rw [iteratedDeriv_two_g_mul hg (v j),
    show (fun t : ℝ ↦ h (t * v j, 0, 0)) = fun t : ℝ ↦ h (t * v j, t * 0, 0) by simp,
    iteratedDeriv_two_h_mul hh (v j) 0]
  simp_rw [iteratedDeriv_two_h_mul hh (v j)]
  have hrel : 2 * fderiv ℝ (fderiv ℝ h) (0, 0, 0) (1, 0, 0) (0, 1, 0) =
      -(fderiv ℝ (fderiv ℝ h) (0, 0, 0) (1, 0, 0) (1, 0, 0) +
        fderiv ℝ (fderiv ℝ h) (0, 0, 0) (0, 1, 0) (0, 1, 0)) := by
    linarith [isDiffusive_sndDeriv_sum_eq_zero hdiff hh]
  have hlap : (dropFirstSubmatrix W₂.outLaplacian *ᵥ v) j =
      (W₂ j.succ 0 + ∑ i : Fin m₂, W₂ j.succ i.succ) * v j -
        ∑ i : Fin m₂, W₂ j.succ i.succ * v i := by
    simp only [Matrix.mulVec, dotProduct, dropFirstSubmatrix_apply, Matrix.outLaplacian_apply,
      Matrix.outWeight_def, Fin.sum_univ_succ, Fin.succ_inj, sub_mul, ite_mul, zero_mul,
      Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [hlap]
  have hsum_id : ∀ i : Fin m₂,
      W₂ j.succ i.succ * ((v j) ^ 2 * fderiv ℝ (fderiv ℝ h) (0, 0, 0) (1, 0, 0) (1, 0, 0) +
        2 * v j * v i * fderiv ℝ (fderiv ℝ h) (0, 0, 0) (1, 0, 0) (0, 1, 0) +
        (v i) ^ 2 * fderiv ℝ (fderiv ℝ h) (0, 0, 0) (0, 1, 0) (0, 1, 0)) =
      fderiv ℝ (fderiv ℝ h) (0, 0, 0) (1, 0, 0) (1, 0, 0) *
        (W₂ j.succ i.succ * (v j) ^ 2 - v j * (W₂ j.succ i.succ * v i)) +
      fderiv ℝ (fderiv ℝ h) (0, 0, 0) (0, 1, 0) (0, 1, 0) *
        (W₂ j.succ i.succ * ((v i) ^ 2 - v j * v i)) := fun i ↦ by
    have hmul : 2 * v j * v i * fderiv ℝ (fderiv ℝ h) (0, 0, 0) (1, 0, 0) (0, 1, 0) =
        v j * v i * (2 * fderiv ℝ (fderiv ℝ h) (0, 0, 0) (1, 0, 0) (0, 1, 0)) := by ring
    rw [hmul, hrel]; ring
  simp_rw [hsum_id, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
    ← Finset.sum_mul, ← Finset.mul_sum]; ring

/-- When `v` is an eigenvector of `dropFirstSubmatrix W₂.outLaplacian` with eigenvalue `μ`,
`hessianQuadH W₂ g h v` simplifies into a linear combination of `j ↦ (v j)²` and
`j ↦ ∑ i, W₂ j.succ i.succ * ((v i)² - v j * v i)` weighted by `(g_{xx} + μ h₁₁)` and `h₂₂`. -/
theorem hessianQuadH_apply_of_eigenvector {m₂ : ℕ} (W₂ : Matrix (Fin (m₂ + 1)) (Fin (m₂ + 1)) ℝ)
    {g : ℝ × ℝ → ℝ} {h : ℝ × ℝ × ℝ → ℝ} (hdiff : IsDiffusive h)
    (hg : ContDiffAt ℝ 2 g (0, 0)) (hh : ContDiffAt ℝ 2 h (0, 0, 0))
    {v : Fin m₂ → ℝ} {μ : ℝ} (hv : dropFirstSubmatrix W₂.outLaplacian *ᵥ v = μ • v)
    (j : Fin m₂) :
    hessianQuadH W₂ g h v j =
      (fderiv ℝ (fderiv ℝ g) (0, 0) (1, 0) (1, 0) +
        μ * fderiv ℝ (fderiv ℝ h) (0, 0, 0) (1, 0, 0) (1, 0, 0)) * (v j) ^ 2 +
      fderiv ℝ (fderiv ℝ h) (0, 0, 0) (0, 1, 0) (0, 1, 0) *
        ∑ i : Fin m₂, W₂ j.succ i.succ * ((v i) ^ 2 - v j * v i) := by
  rw [hessianQuadH_apply_eq W₂ hdiff hg hh v j, hv, Pi.smul_apply, smul_eq_mul]; ring

/-- Under the bifurcation condition `g₀ + μ * h₁ = 0` with `h₁ ≠ 0`, the column space of
`dropFirstSubmatrix (g₀ • 1 + h₁ • W₂.outLaplacian)` coincides with that of
`dropFirstSubmatrix W₂.outLaplacian - μ • 1`. -/
theorem range_dropFirstSubmatrix_eq_of_bifCond {m₂ : ℕ}
    (W₂ : Matrix (Fin (m₂ + 1)) (Fin (m₂ + 1)) ℝ) {g₀ h₁ μ : ℝ}
    (hcond : g₀ + μ * h₁ = 0) (hh1 : h₁ ≠ 0) :
    LinearMap.range (dropFirstSubmatrix
        (g₀ • (1 : Matrix (Fin (m₂ + 1)) (Fin (m₂ + 1)) ℝ) + h₁ • W₂.outLaplacian)).toLin' =
      LinearMap.range (dropFirstSubmatrix W₂.outLaplacian - μ • 1).toLin' := by
  have hg₀ : g₀ = -(μ * h₁) := eq_neg_of_add_eq_zero_left hcond
  have hmat : dropFirstSubmatrix
      (g₀ • (1 : Matrix (Fin (m₂ + 1)) (Fin (m₂ + 1)) ℝ) + h₁ • W₂.outLaplacian) =
      h₁ • (dropFirstSubmatrix W₂.outLaplacian - μ • 1) := by
    ext i j; by_cases hij : i = j <;> simp [hg₀, hij]; ring
  rw [hmat, map_smul]; ext y; simp only [LinearMap.mem_range]
  refine ⟨fun ⟨x, hx⟩ ↦ ⟨h₁ • x, by simpa [map_smul] using hx⟩, fun ⟨x, hx⟩ ↦ ⟨h₁⁻¹ • x, ?_⟩⟩
  change h₁ • (dropFirstSubmatrix W₂.outLaplacian - μ • 1).toLin' (h₁⁻¹ • x) = y
  rw [map_smul, smul_smul, mul_inv_cancel₀ hh1, one_smul]; exact hx

private lemma notMem_submodule_add_smul_iff {E : Type*} [AddCommGroup E] [Module ℝ E]
    (S : Submodule ℝ E) (u₁ u₂ : E) :
    (∃ a b : ℝ, a • u₁ + b • u₂ ∉ S) ↔ u₁ ∉ S ∨ u₂ ∉ S := by
  refine ⟨fun ⟨a, b, hab⟩ ↦ ?_, fun hor ↦ hor.elim (fun h ↦ ⟨1, 0, by simpa⟩)
    (fun h ↦ ⟨0, 1, by simpa⟩)⟩
  by_contra hmem; rw [not_or, not_not, not_not] at hmem
  exact hab (S.add_mem (S.smul_mem a hmem.1) (S.smul_mem b hmem.2))

private lemma isOpen_dense_notMem_submodule_add_smul {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (S : Submodule ℝ E) (u₁ u₂ : E) :
    (IsOpen {p : ℝ × ℝ | p.1 • u₁ + p.2 • u₂ ∉ S} ∧
      Dense {p : ℝ × ℝ | p.1 • u₁ + p.2 • u₂ ∉ S}) ↔ u₁ ∉ S ∨ u₂ ∉ S := by
  refine ⟨fun ⟨_, hd⟩ ↦ let ⟨p, hp⟩ := hd.nonempty; (notMem_submodule_add_smul_iff S u₁ u₂).mp
    ⟨p.1, p.2, hp⟩, fun hor ↦ ⟨?_, ?_⟩⟩
  · exact (S.isClosed_of_finiteDimensional.preimage
      ((continuous_fst.smul continuous_const).add
        (continuous_snd.smul continuous_const))).isOpen_compl
  · refine Metric.dense_iff.mpr fun p ε hε ↦ ?_
    by_cases hp : p.1 • u₁ + p.2 • u₂ ∉ S
    · exact ⟨p, Metric.mem_ball_self hε, hp⟩
    · rw [not_not] at hp
      have hd₁ : dist (p.1 + ε / 2, p.2) p < ε := by
        simp [Prod.dist_eq, abs_of_pos hε, half_lt_self hε, hε]
      have hd₂ : dist (p.1, p.2 + ε / 2) p < ε := by
        simp [Prod.dist_eq, abs_of_pos hε, half_lt_self hε, hε]
      rcases hor with h₁ | h₂
      · refine ⟨(p.1 + ε / 2, p.2), hd₁, fun hmem ↦ h₁ ?_⟩
        have hsm : (ε / 2) • u₁ ∈ S := by convert S.sub_mem hmem hp using 1; dsimp only; module
        have h1 := S.smul_mem (ε / 2)⁻¹ hsm
        rwa [smul_smul, inv_mul_cancel₀ (half_pos hε).ne', one_smul] at h1
      · refine ⟨(p.1, p.2 + ε / 2), hd₂, fun hmem ↦ h₂ ?_⟩
        have hsm : (ε / 2) • u₂ ∈ S := by convert S.sub_mem hmem hp using 1; dsimp only; module
        have h2 := S.smul_mem (ε / 2)⁻¹ hsm
        rwa [smul_smul, inv_mul_cancel₀ (half_pos hε).ne', one_smul] at h2

/-- Under `g₀ + μ * h₁ = 0` (`h₁ ≠ 0`), `(g_{xx} + μ * h₁₁) • u₁ + h₂₂ • u₂` avoids the range of
`dropFirstSubmatrix (g₀ • 1 + h₁ • W₂.outLaplacian)` on an open dense set of `(g_{xx}, h₂₂) ∈ ℝ × ℝ`
(and for at least one pair) if and only if `u₁` or `u₂` lies outside
`Im(dropFirstSubmatrix W₂.outLaplacian - μ • 1)`. -/
theorem hessianQuadH_notMem_range_generic_iff {m₂ : ℕ}
    (W₂ : Matrix (Fin (m₂ + 1)) (Fin (m₂ + 1)) ℝ)
    {g₀ h₁ h₁₁ μ : ℝ} (hcond : g₀ + μ * h₁ = 0) (hh1 : h₁ ≠ 0) (v : Fin m₂ → ℝ) :
    let u₁ : Fin m₂ → ℝ := fun j ↦ (v j) ^ 2
    let u₂ : Fin m₂ → ℝ := fun j ↦ ∑ i : Fin m₂, W₂ j.succ i.succ * ((v i) ^ 2 - v j * v i)
    let S := LinearMap.range (dropFirstSubmatrix
      (g₀ • (1 : Matrix (Fin (m₂ + 1)) (Fin (m₂ + 1)) ℝ) + h₁ • W₂.outLaplacian)).toLin'
    let S' := LinearMap.range (dropFirstSubmatrix W₂.outLaplacian - μ • 1).toLin'
    ((∃ g_xx h₂₂ : ℝ, (g_xx + μ * h₁₁) • u₁ + h₂₂ • u₂ ∉ S) ↔ u₁ ∉ S' ∨ u₂ ∉ S') ∧
      ((IsOpen {p : ℝ × ℝ | (p.1 + μ * h₁₁) • u₁ + p.2 • u₂ ∉ S} ∧
        Dense {p : ℝ × ℝ | (p.1 + μ * h₁₁) • u₁ + p.2 • u₂ ∉ S}) ↔ u₁ ∉ S' ∨ u₂ ∉ S') := by
  intro u₁ u₂ S S'
  have hS : S = S' := range_dropFirstSubmatrix_eq_of_bifCond W₂ hcond hh1
  rw [hS]
  refine ⟨⟨fun ⟨g_xx, h₂₂, hmem⟩ ↦ (notMem_submodule_add_smul_iff S' u₁ u₂).mp
    ⟨g_xx + μ * h₁₁, h₂₂, hmem⟩, fun hor ↦ let ⟨a, b, hab⟩ :=
      (notMem_submodule_add_smul_iff S' u₁ u₂).mpr hor; ⟨a - μ * h₁₁, b, by simpa using hab⟩⟩, ?_⟩
  let e : ℝ × ℝ ≃ₜ ℝ × ℝ := Homeomorph.addRight (μ * h₁₁, (0 : ℝ))
  have hpre : {p : ℝ × ℝ | (p.1 + μ * h₁₁) • u₁ + p.2 • u₂ ∉ S'} =
      e ⁻¹' {q : ℝ × ℝ | q.1 • u₁ + q.2 • u₂ ∉ S'} := by ext p; simp [e]
  rw [hpre, e.isOpen_preimage, e.isOpenQuotientMap.dense_preimage_iff]
  exact isOpen_dense_notMem_submodule_add_smul S' u₁ u₂

/-! ### 2. Implicit Fold Curve and Square-Root Fold Extension Branches -/

private def insertCLE {k : ℕ} (e : Fin (k + 1)) :
    (ℝ × (Fin k → ℝ)) ≃L[ℝ] (Fin (k + 1) → ℝ) where
  toFun p := e.insertNth p.1 p.2
  invFun x := (x e, e.removeNth x)
  map_add' p q := by ext j; cases j using Fin.succAboveCases e <;> simp
  map_smul' c p := by ext j; cases j using Fin.succAboveCases e <;> simp
  left_inv p := Prod.ext (by simp) (by simp)
  right_inv x := Fin.insertNth_self_removeNth e x
  continuous_toFun := continuous_pi fun j ↦ by
    cases j using Fin.succAboveCases e with
    | x => simp only [Fin.insertNth_apply_same]; exact continuous_fst
    | p i =>
      simp only [Fin.insertNth_apply_succAbove]
      exact (continuous_apply i).comp continuous_snd
  continuous_invFun := Continuous.prodMk (continuous_apply e)
    (continuous_pi fun i ↦ continuous_apply (e.succAbove i))

private lemma exists_pos_fold_branch {φ : ℝ → ℝ} {ε : ℝ}
    (hε : 0 < ε) (hφ_cd : ContDiffAt ℝ 2 φ 0) (hφ0 : φ 0 = 0)
    (hφ1 : deriv φ 0 = 0) (hφ2 : 0 < iteratedDeriv 2 φ 0) :
    ∃ (δ : ℝ) (t : ℝ → ℝ), 0 < δ ∧ δ ≤ ε ∧ t 0 = 0 ∧ ContinuousOn t (Set.Ico 0 δ) ∧
      (∀ lam ∈ Set.Ico 0 δ, φ (t lam) = lam) ∧ (∀ lam ∈ Set.Ioo 0 δ, 0 < t lam) ∧
      Tendsto (fun lam ↦ |t lam| / Real.sqrt |lam|) (𝓝[>] 0)
        (𝓝 (Real.sqrt (2 / |iteratedDeriv 2 φ 0|))) := by
  obtain ⟨u, hu_open, h0u, hu_cd⟩ := hφ_cd.contDiffOn' le_rfl (by simp)
  replace hu_cd : ContDiffOn ℝ 2 φ u := by simpa using hu_cd
  obtain ⟨R, hR, hRu⟩ := Metric.isOpen_iff.mp hu_open 0 h0u
  have hd2_cont : ContinuousAt (iteratedDeriv 2 φ) 0 := by
    have hc := (hu_cd.continuousOn_iteratedDerivWithin le_rfl hu_open.uniqueDiffOn).congr
      fun x hx ↦ (iteratedDerivWithin_of_isOpen hu_open hx).symm
    exact (hc.continuousWithinAt h0u).continuousAt (hu_open.mem_nhds h0u)
  obtain ⟨r₁, hr₁, hr₁_pos⟩ := Metric.eventually_nhds_iff.mp
    (hd2_cont.eventually (isOpen_Ioi.mem_nhds hφ2))
  let r : ℝ := min (R / 2) (r₁ / 2)
  have hr : 0 < r := lt_min (half_pos hR) (half_pos hr₁)
  have hIcc_ball : Set.Icc (-r) r ⊆ Metric.ball (0 : ℝ) R := fun t ht ↦ by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]
    exact (abs_le.mpr ht).trans_lt ((min_le_left (R / 2) (r₁ / 2)).trans_lt (half_lt_self hR))
  have hIcc_r₁ : ∀ t ∈ Set.Icc (-r) r, 0 < iteratedDeriv 2 φ t := fun t ht ↦
    hr₁_pos (by
      rw [Real.dist_eq, sub_zero]
      exact (abs_le.mpr ht).trans_lt ((min_le_right (R / 2) (r₁ / 2)).trans_lt (half_lt_self hr₁)))
  have hu_deriv : ContinuousOn (deriv φ) u :=
    (hu_cd.continuousOn_iteratedDerivWithin (m := 1) (by norm_num) hu_open.uniqueDiffOn).congr
      fun x hx ↦ by rw [← iteratedDeriv_one, ← iteratedDerivWithin_of_isOpen hu_open hx]
  have hsub0 : Set.Icc 0 r ⊆ Set.Icc (-r) r := Set.Icc_subset_Icc_left (neg_nonpos.mpr hr.le)
  have hd_mono : StrictMonoOn (deriv φ) (Set.Icc 0 r) :=
    strictMonoOn_of_deriv_pos (convex_Icc 0 r) (hu_deriv.mono (hsub0.trans (hIcc_ball.trans hRu)))
      fun t ht ↦ by
        rw [← iteratedDeriv_one (f := φ), ← iteratedDeriv_succ]
        exact hIcc_r₁ t (hsub0 (interior_subset ht))
  have hφ_cont : ContinuousOn φ (Set.Icc (-r) r) := hu_cd.continuousOn.mono (hIcc_ball.trans hRu)
  have hmono : StrictMonoOn φ (Set.Icc 0 r) :=
    strictMonoOn_of_deriv_pos (convex_Icc 0 r) (hφ_cont.mono hsub0) fun t ht ↦ by
      rw [interior_Icc] at ht
      simpa [hφ1] using hd_mono (show (0 : ℝ) ∈ Set.Icc 0 r from ⟨le_rfl, hr.le⟩)
        ⟨ht.1.le, ht.2.le⟩ ht.1
  have hφr : 0 < φ r := by
    simpa [hφ0] using hmono (show (0 : ℝ) ∈ Set.Icc 0 r from ⟨le_rfl, hr.le⟩) ⟨hr.le, le_rfl⟩ hr
  let δ : ℝ := min (φ r) ε
  have hδ : 0 < δ := lt_min hφr hε
  have hbij : Set.BijOn φ (Set.Icc 0 r) (Set.Icc 0 (φ r)) := by
    refine ⟨fun t ht ↦ ⟨by simpa [hφ0] using hmono.monotoneOn ⟨le_rfl, hr.le⟩ ht ht.1,
      hmono.monotoneOn ht ⟨hr.le, le_rfl⟩ ht.2⟩, hmono.injOn, fun y hy ↦ ?_⟩
    rw [← hφ0] at hy; exact intermediate_value_Icc hr.le (hφ_cont.mono hsub0) hy
  let hPos : Set.Icc 0 r ≃ₜ Set.Icc 0 (φ r) := Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (hbij.mapsTo.restrict φ _ _) hbij.bijective)
    ((continuousOn_iff_continuous_domRestrict.mp (hφ_cont.mono hsub0)).subtype_mk _)
  let t : ℝ → ℝ := fun lam ↦ if h : lam ∈ Set.Icc 0 (φ r) then (hPos.symm ⟨lam, h⟩).1 else 0
  have ht0 : t 0 = 0 := by
    have h0φ : (0 : ℝ) ∈ Set.Icc 0 (φ r) := ⟨le_rfl, hφr.le⟩
    simp only [t, h0φ, ↓reduceDIte]
    exact congrArg Subtype.val (hPos.symm_apply_eq.mpr
      (Subtype.ext hφ0.symm : (⟨0, h0φ⟩ : Set.Icc 0 (φ r)) = hPos ⟨0, ⟨le_rfl, hr.le⟩⟩))
  have ht_cont : ContinuousOn t (Set.Ico 0 δ) := by
    have hsub : Set.Ico 0 δ ⊆ Set.Icc 0 (φ r) := fun l hl ↦ ⟨hl.1, hl.2.le.trans (min_le_left _ _)⟩
    rw [continuousOn_iff_continuous_domRestrict,
      show (Set.Ico 0 δ).domRestrict t = fun x ↦ (hPos.symm ⟨x.1, hsub x.2⟩).1 from
        funext fun x ↦ by simp only [t, Set.domRestrict, hsub x.2, ↓reduceDIte]]
    exact continuous_subtype_val.comp
      (hPos.symm.continuous.comp (continuous_subtype_val.subtype_mk _))
  have ht_mem : ∀ lam ∈ Set.Ico 0 δ, t lam ∈ Set.Icc 0 r ∧ φ (t lam) = lam := fun lam hl ↦ by
    have h : lam ∈ Set.Icc 0 (φ r) := ⟨hl.1, hl.2.le.trans (min_le_left _ _)⟩
    simp only [t, h, ↓reduceDIte]
    exact ⟨(hPos.symm ⟨lam, h⟩).2, congrArg Subtype.val (hPos.apply_symm_apply ⟨lam, h⟩)⟩
  have ht_gt : ∀ lam ∈ Set.Ioo 0 δ, 0 < t lam := fun lam hl ↦
    lt_of_le_of_ne (ht_mem lam ⟨hl.1.le, hl.2⟩).1.1 fun heq ↦
      hl.1.ne (by have h0 := (ht_mem lam ⟨hl.1.le, hl.2⟩).2; rwa [← heq, hφ0] at h0)
  have htay : Tendsto (fun x : ℝ ↦ φ x / x ^ 2) (𝓝[≠] 0) (𝓝 (iteratedDeriv 2 φ 0 / 2)) := by
    have ht := Real.taylor_tendsto (convex_Icc (-r) r) ⟨by linarith, hr.le⟩
      (hu_cd.mono (hIcc_ball.trans hRu))
    rw [nhdsWithin_eq_nhds.mpr (Icc_mem_nhds (by linarith) hr)] at ht
    have h0w : ∀ k ≤ 2, iteratedDerivWithin k φ (Set.Icc (-r) r) 0 = iteratedDeriv k φ 0 :=
      fun k hk ↦ iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (by linarith))
        (hφ_cd.of_le (by exact_mod_cast hk)) ⟨by linarith, hr.le⟩
    have ht' : Tendsto (fun x : ℝ ↦ (φ x - (iteratedDeriv 2 φ 0 / 2) * x ^ 2) / x ^ 2)
        (𝓝[≠] 0) (𝓝 0) := by
      refine (ht.mono_left nhdsWithin_le_nhds).congr' (Filter.Eventually.of_forall fun x ↦ ?_)
      simp only [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
        sub_zero, pow_zero, pow_one, h0w 0 (by omega), h0w 1 (by omega), h0w 2 (by omega),
        iteratedDeriv_zero, iteratedDeriv_one, hφ0, hφ1, smul_eq_mul, mul_zero, add_zero]
      norm_num; ring
    refine (ht'.add_const (iteratedDeriv 2 φ 0 / 2)).congr' (eventually_nhdsWithin_of_forall
      fun x hx ↦ by have hx0 : x ≠ 0 := hx; field_simp [hx0]; ring) |>.trans (by rw [zero_add])
  have hinv_x : Tendsto (fun x : ℝ ↦ x ^ 2 / φ x) (𝓝[≠] 0) (𝓝 (2 / iteratedDeriv 2 φ 0)) := by
    simpa [inv_div] using htay.inv₀ (div_ne_zero hφ2.ne' two_ne_zero)
  have hIoo_eq : 𝓝[Set.Ioo 0 δ] (0 : ℝ) = 𝓝[>] 0 := by
    rw [show Set.Ioo (0 : ℝ) δ = Set.Ioi 0 ∩ Set.Iio δ from rfl, Set.inter_comm]
    exact nhdsWithin_inter_of_mem (nhdsWithin_le_nhds (Iio_mem_nhds hδ))
  have htendNE : Tendsto t (𝓝[>] 0) (𝓝[≠] 0) :=
    hIoo_eq ▸ tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa [ht0] using ((ht_cont 0 ⟨le_rfl, hδ⟩).mono Set.Ioo_subset_Ico_self).tendsto)
      (eventually_nhdsWithin_of_forall fun lam hl ↦ (ht_gt lam hl).ne')
  have hsq : Tendsto (fun lam ↦ (t lam) ^ 2 / |lam|) (𝓝[>] 0) (𝓝 (2 / |iteratedDeriv 2 φ 0|)) := by
    rw [abs_of_pos hφ2, ← hIoo_eq]
    exact (hinv_x.comp (hIoo_eq ▸ htendNE)).congr' (eventually_nhdsWithin_of_forall fun lam hl ↦ by
      simp [(ht_mem lam ⟨hl.1.le, hl.2⟩).2, abs_of_pos hl.1])
  refine ⟨δ, t, hδ, min_le_right _ _, ht0, ht_cont, fun l hl ↦ (ht_mem l hl).2, ht_gt,
    (Real.continuous_sqrt.continuousAt.tendsto.comp hsq).congr' (eventually_nhdsWithin_of_forall
      fun lam _ ↦ by simp [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq_eq_abs])⟩

private lemma exists_fold_branches_of_ne_zero {φ : ℝ → ℝ} {ε : ℝ}
    (hε : 0 < ε) (hφ_cd : ContDiffAt ℝ 2 φ 0) (hφ0 : φ 0 = 0)
    (hφ1 : deriv φ 0 = 0) (hφ2 : iteratedDeriv 2 φ 0 ≠ 0) :
    ∃ (δ : ℝ) (D₂ : Set ℝ) (tPos tNeg : ℝ → ℝ),
      0 < δ ∧ δ ≤ ε ∧
      ((0 < iteratedDeriv 2 φ 0 ∧ D₂ = Set.Ico 0 δ) ∨
        (iteratedDeriv 2 φ 0 < 0 ∧ D₂ = Set.Ioc (-δ) 0)) ∧
      tPos 0 = 0 ∧ tNeg 0 = 0 ∧ ContinuousOn tPos D₂ ∧ ContinuousOn tNeg D₂ ∧
      (∀ lam ∈ D₂, φ (tPos lam) = lam ∧ φ (tNeg lam) = lam) ∧
      (∀ lam ∈ D₂ \ {0}, tPos lam ≠ tNeg lam ∧ tPos lam ≠ 0 ∧ tNeg lam ≠ 0) ∧
      Tendsto (fun lam ↦ |tPos lam| / Real.sqrt |lam|) (𝓝[D₂ \ {0}] 0)
        (𝓝 (Real.sqrt (2 / |iteratedDeriv 2 φ 0|))) ∧
      Tendsto (fun lam ↦ |tNeg lam| / Real.sqrt |lam|) (𝓝[D₂ \ {0}] 0)
        (𝓝 (Real.sqrt (2 / |iteratedDeriv 2 φ 0|))) := by
  have hpos_pair : ∀ {ψ : ℝ → ℝ}, ContDiffAt ℝ 2 ψ 0 → ψ 0 = 0 → deriv ψ 0 = 0 →
      0 < iteratedDeriv 2 ψ 0 →
      ∃ (δ : ℝ) (tP tN : ℝ → ℝ), 0 < δ ∧ δ ≤ ε ∧ tP 0 = 0 ∧ tN 0 = 0 ∧
        ContinuousOn tP (Set.Ico 0 δ) ∧ ContinuousOn tN (Set.Ico 0 δ) ∧
        (∀ lam ∈ Set.Ico 0 δ, ψ (tP lam) = lam ∧ ψ (tN lam) = lam) ∧
        (∀ lam ∈ Set.Ioo 0 δ, 0 < tP lam ∧ tN lam < 0) ∧
        Tendsto (fun lam ↦ |tP lam| / Real.sqrt |lam|) (𝓝[>] 0)
          (𝓝 (Real.sqrt (2 / |iteratedDeriv 2 ψ 0|))) ∧
        Tendsto (fun lam ↦ |tN lam| / Real.sqrt |lam|) (𝓝[>] 0)
          (𝓝 (Real.sqrt (2 / |iteratedDeriv 2 ψ 0|))) := by
    intro ψ hψ_cd hψ0 hψ1 hψ2
    obtain ⟨δ₁, tP, hδ₁, hδ₁ε, htP0, htP_cont, htP_eq, htP_gt, hrateP⟩ :=
      exists_pos_fold_branch hε hψ_cd hψ0 hψ1 hψ2
    let ψ_neg : ℝ → ℝ := fun t ↦ ψ (-t)
    have hψn_cd : ContDiffAt ℝ 2 ψ_neg 0 :=
      (show ContDiffAt ℝ 2 ψ (-0) from by simpa using hψ_cd).comp 0 contDiff_neg.contDiffAt
    have hψn1 : deriv ψ_neg 0 = 0 := by
      have hcd := (by simpa using hψ_cd.differentiableAt (by norm_num) :
        DifferentiableAt ℝ ψ (-0)).hasDerivAt.comp 0 (hasDerivAt_neg (0 : ℝ))
      simpa [ψ_neg, Function.comp_def, hψ1] using hcd.deriv
    have hψn2 : 0 < iteratedDeriv 2 ψ_neg 0 := by simpa [ψ_neg, iteratedDeriv_comp_neg] using hψ2
    obtain ⟨δ₂, uN, hδ₂, _, huN0, huN_cont, huN_eq, huN_gt, hrateN⟩ :=
      exists_pos_fold_branch hε hψn_cd (by simpa [ψ_neg] using hψ0) hψn1 hψn2
    let δ := min δ₁ δ₂
    have hsub₁ : Set.Ico 0 δ ⊆ Set.Ico 0 δ₁ := Set.Ico_subset_Ico_right (min_le_left _ _)
    have hsub₂ : Set.Ico 0 δ ⊆ Set.Ico 0 δ₂ := Set.Ico_subset_Ico_right (min_le_right _ _)
    refine ⟨δ, tP, fun lam ↦ -uN lam, lt_min hδ₁ hδ₂, (min_le_left _ _).trans hδ₁ε, htP0,
      by simp [huN0], htP_cont.mono hsub₁, (huN_cont.mono hsub₂).neg,
      fun l hl ↦ ⟨htP_eq l (hsub₁ hl), huN_eq l (hsub₂ hl)⟩,
      fun l hl ↦ ⟨htP_gt l ⟨hl.1, lt_of_lt_of_le hl.2 (min_le_left _ _)⟩,
        neg_lt_zero.mpr (huN_gt l ⟨hl.1, lt_of_lt_of_le hl.2 (min_le_right _ _)⟩)⟩,
      hrateP, by simpa [ψ_neg, iteratedDeriv_comp_neg] using hrateN.congr fun _ ↦ by simp⟩
  rcases lt_or_gt_of_ne hφ2 with hneg | hpos
  · have hnd : deriv (-φ) 0 = 0 := by
      simp [((hφ_cd.differentiableAt (by norm_num)).hasDerivAt.neg).deriv, hφ1]
    obtain ⟨δ, uP, uN, hδ, hδε, h0p, h0n, hcp, hcn, heq, hgt, hrp, hrn⟩ :=
      hpos_pair hφ_cd.neg (by simp [hφ0]) hnd (by simpa [iteratedDeriv_fun_neg] using hneg)
    let D₂ := Set.Ioc (-δ) 0
    have ht0 : Tendsto (fun lam : ℝ ↦ -lam) (𝓝[D₂ \ {0}] 0) (𝓝 0) := by
      simpa using (continuous_neg (G := ℝ)).continuousAt.tendsto.mono_left
        (nhdsWithin_le_nhds (s := D₂ \ {0}) (a := (0 : ℝ)))
    have htend_neg : Tendsto (fun lam : ℝ ↦ -lam) (𝓝[D₂ \ {0}] 0) (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ht0
        (eventually_nhdsWithin_of_forall fun l hl ↦ neg_pos.mpr (lt_of_le_of_ne hl.1.2 hl.2))
    have hneg_mem : ∀ lam ∈ D₂, -lam ∈ Set.Ico 0 δ :=
      fun l ⟨h1, h2⟩ ↦ ⟨neg_nonneg.mpr h2, neg_lt.mp h1⟩
    have hneg_Ioo : ∀ lam ∈ D₂ \ {0}, -lam ∈ Set.Ioo 0 δ := fun l ⟨⟨h1, h2⟩, hne⟩ ↦
      ⟨neg_pos.mpr (lt_of_le_of_ne h2 hne), neg_lt.mp h1⟩
    refine ⟨δ, D₂, fun l ↦ uP (-l), fun l ↦ uN (-l), hδ, hδε, .inr ⟨hneg, rfl⟩,
      by simp [h0p], by simp [h0n],
      hcp.comp continuous_neg.continuousOn hneg_mem, hcn.comp continuous_neg.continuousOn hneg_mem,
      fun l hl ↦ ⟨by simpa using neg_eq_iff_eq_neg.mp (heq (-l) (hneg_mem l hl)).1,
        by simpa using neg_eq_iff_eq_neg.mp (heq (-l) (hneg_mem l hl)).2⟩,
      fun l hl ↦ ⟨((hgt (-l) (hneg_Ioo l hl)).2.trans (hgt (-l) (hneg_Ioo l hl)).1).ne',
        (hgt (-l) (hneg_Ioo l hl)).1.ne', (hgt (-l) (hneg_Ioo l hl)).2.ne⟩,
      by simpa [iteratedDeriv_fun_neg] using (hrp.comp htend_neg).congr fun _ ↦ by simp,
      by simpa [iteratedDeriv_fun_neg] using (hrn.comp htend_neg).congr fun _ ↦ by simp⟩
  · obtain ⟨δ, tP, tN, hδ, hδε, h0p, h0n, hcp, hcn, heq, hgt, hrp, hrn⟩ :=
      hpos_pair hφ_cd hφ0 hφ1 hpos
    have hD₂_diff : Set.Ico 0 δ \ {0} = Set.Ioo 0 δ := by ext lam; simp [lt_iff_le_and_ne, eq_comm]
    refine ⟨δ, Set.Ico 0 δ, tP, tN, hδ, hδε, .inl ⟨hpos, rfl⟩, h0p, h0n, hcp, hcn, heq,
      fun l hl ↦ by
        have hl' : l ∈ Set.Ioo 0 δ := hD₂_diff ▸ hl
        exact ⟨((hgt l hl').2.trans (hgt l hl').1).ne', (hgt l hl').1.ne', (hgt l hl').2.ne⟩,
      hrp.mono_left (nhdsWithin_mono 0 fun l hl ↦ (hD₂_diff ▸ hl).1),
      hrn.mono_left (nhdsWithin_mono 0 fun l hl ↦ (hD₂_diff ▸ hl).1)⟩

private lemma fderiv_tailSystem_apply {m₂ : ℕ} (W₂ : Matrix (Fin (m₂ + 1)) (Fin (m₂ + 1)) ℝ)
    {g : ℝ × ℝ → ℝ} {h : ℝ × ℝ × ℝ → ℝ} (hdiff : IsDiffusive h)
    (hg : ContDiffAt ℝ 2 g (0, 0)) (hh : ContDiffAt ℝ 2 h (0, 0, 0))
    (hg0 : ∀ᶠ lam in 𝓝 (0 : ℝ), g (0, lam) = 0) (a : ℝ) (u : Fin m₂ → ℝ) (s : ℝ) :
    fderiv ℝ (tailSystem W₂ g h) (0, 0, 0) (a, u, s) =
      (a * fderiv ℝ h (0, 0, 0) (1, 0, 0)) • firstCol W₂.outLaplacian +
        (dropFirstSubmatrix (fderiv ℝ g (0, 0) (1, 0) • 1 +
          fderiv ℝ h (0, 0, 0) (1, 0, 0) • W₂.outLaplacian)).toLin'.toContinuousLinearMap u := by
  have hΦ_cd : ContDiffAt ℝ 2 (tailSystem W₂ g h) (0, 0, 0) :=
    contDiffAt_tailSystem W₂ (fun _ ↦ hg) (fun _ ↦ hh) (fun _ _ ↦ hh)
  have hdiff_d := eq_neg_of_add_eq_zero_right
    (isDiffusive_deriv_add_eq_zero hdiff ((hh.of_le one_le_two).differentiableAt one_ne_zero))
  have h1 : fderiv ℝ (tailSystem W₂ g h) (0, 0, 0) (1, 0, 0) =
      fderiv ℝ h (0, 0, 0) (1, 0, 0) • firstCol W₂.outLaplacian := by
    have hs := (hΦ_cd.differentiableAt (by norm_num)).hasFDerivAt.comp (0 : ℝ)
      (f := fun xc : ℝ ↦ (xc, (0 : Fin m₂ → ℝ), (0 : ℝ)))
      ((hasFDerivAt_id (0 : ℝ)).prodMk
        ((hasFDerivAt_const (0 : Fin m₂ → ℝ) (0 : ℝ)).prodMk (hasFDerivAt_const (0 : ℝ) (0 : ℝ))))
    have hEq := congrArg (fun M : ℝ →L[ℝ] _ ↦ M 1) hs.fderiv.symm
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, zero_apply] at hEq
    exact hEq.trans (fderiv_tailSystem_xc W₂ ((hh.of_le one_le_two).differentiableAt one_ne_zero)
      hdiff_d)
  have h2 : fderiv ℝ (tailSystem W₂ g h) (0, 0, 0) (0, u, 0) =
      (dropFirstSubmatrix (fderiv ℝ g (0, 0) (1, 0) • 1 +
        fderiv ℝ h (0, 0, 0) (1, 0, 0) • W₂.outLaplacian)).toLin'.toContinuousLinearMap u := by
    have hs := (hΦ_cd.differentiableAt (by norm_num)).hasFDerivAt.comp (0 : Fin m₂ → ℝ)
      (f := fun y : Fin m₂ → ℝ ↦ ((0 : ℝ), y, (0 : ℝ)))
      ((hasFDerivAt_const (0 : ℝ) (0 : Fin m₂ → ℝ)).prodMk
        ((hasFDerivAt_id (0 : Fin m₂ → ℝ)).prodMk (hasFDerivAt_const (0 : ℝ) (0 : Fin m₂ → ℝ))))
    have hEq := congrArg (fun M : _ →L[ℝ] _ ↦ M u) hs.fderiv.symm
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, zero_apply] at hEq
    exact hEq.trans (congrArg (fun M : _ →L[ℝ] _ ↦ M u)
      (fderiv_tailSystem_x2 W₂ ((hg.of_le one_le_two).differentiableAt one_ne_zero)
        ((hh.of_le one_le_two).differentiableAt one_ne_zero) hdiff_d))
  have h3 : fderiv ℝ (tailSystem W₂ g h) (0, 0, 0) (0, 0, 1) = 0 := by
    have hs := (hΦ_cd.differentiableAt (by norm_num)).hasFDerivAt.comp (0 : ℝ)
      (f := fun lam : ℝ ↦ ((0 : ℝ), (0 : Fin m₂ → ℝ), lam))
      ((hasFDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk
        ((hasFDerivAt_const (0 : Fin m₂ → ℝ) (0 : ℝ)).prodMk (hasFDerivAt_id (0 : ℝ))))
    have hEq := congrArg (fun M : ℝ →L[ℝ] _ ↦ M 1) hs.fderiv.symm
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, zero_apply] at hEq
    have hlam : fderiv ℝ (fun lam : ℝ ↦ tailSystem W₂ g h (0, 0, lam)) 0 = 0 := by
      have hzero_ev : (fun lam : ℝ ↦ tailSystem W₂ g h (0, 0, lam)) =ᶠ[𝓝 0] 0 :=
        hg0.mono fun lam hl ↦ tailSystem_zero_right W₂ hdiff hl
      rw [hzero_ev.fderiv_eq]; simp
    exact hEq.trans (congrArg (fun M : ℝ →L[ℝ] _ ↦ M 1) hlam)
  rw [show (a, u, s) = a • ((1 : ℝ), 0, 0) + ((0, u, 0) + s • (0, 0, (1 : ℝ))) by ext <;> simp,
    map_add, map_add, map_smul, map_smul, h1, h2, h3, smul_zero, add_zero, smul_smul]

/-- When `ker(dropFirstSubmatrix (g₀ • 1 + h₁ • W₂.outLaplacian))` is 1-dimensional, spanned by `v`
with `v e ≠ 0`, and `b_c'(0) • firstCol W₂.outLaplacian` lies outside its range (`h₁ ≠ 0`), solving
`tailSystem W₂ g h (b_c λ, x₂, λ) = 0` near `(0, 0)` yields a unique `C²` implicit curve
`(x₂Curve, z_lam)` parameterized by `t = x₂ e`, satisfying `z_lam'(0) = 0`,
`x₂Curve'(0) = (v e)⁻¹ • v`, the second-derivative balance equation at `0`, and
`z_lam''(0) ≠ 0 ↔ hessianQuadH W₂ g h v ∉ Im(dropFirstSubmatrix (g₀ • 1 + h₁ • W₂.outLaplacian))`.
-/
theorem exists_fold_implicit_curve {m₂ : ℕ}
    (W₂ : Matrix (Fin (m₂ + 1)) (Fin (m₂ + 1)) ℝ)
    {g : ℝ × ℝ → ℝ} {h : ℝ × ℝ × ℝ → ℝ}
    (hdiff : IsDiffusive h) (hg : ContDiffAt ℝ 2 g (0, 0)) (hh : ContDiffAt ℝ 2 h (0, 0, 0))
    (hg0 : ∀ᶠ lam in 𝓝 (0 : ℝ), g (0, lam) = 0)
    (hh1 : fderiv ℝ h (0, 0, 0) (1, 0, 0) ≠ 0)
    {b_c : ℝ → ℝ} (hbc0 : b_c 0 = 0) (hbc_cd : ContDiffAt ℝ 2 b_c 0)
    (hrank : Module.finrank ℝ (LinearMap.ker (dropFirstSubmatrix
      (fderiv ℝ g (0, 0) (1, 0) • (1 : Matrix (Fin (m₂ + 1)) (Fin (m₂ + 1)) ℝ) +
        fderiv ℝ h (0, 0, 0) (1, 0, 0) • W₂.outLaplacian)).toLin') = 1)
    (hcol_notMem : deriv b_c 0 • firstCol W₂.outLaplacian ∉ LinearMap.range (dropFirstSubmatrix
      (fderiv ℝ g (0, 0) (1, 0) • (1 : Matrix (Fin (m₂ + 1)) (Fin (m₂ + 1)) ℝ) +
        fderiv ℝ h (0, 0, 0) (1, 0, 0) • W₂.outLaplacian)).toLin')
    {v : Fin m₂ → ℝ}
    (hv_ker : v ∈ LinearMap.ker (dropFirstSubmatrix
      (fderiv ℝ g (0, 0) (1, 0) • (1 : Matrix (Fin (m₂ + 1)) (Fin (m₂ + 1)) ℝ) +
        fderiv ℝ h (0, 0, 0) (1, 0, 0) • W₂.outLaplacian)).toLin')
    {e : Fin m₂} (hve : v e ≠ 0) :
    ∃ (x₂Curve : ℝ → Fin m₂ → ℝ) (z_lam : ℝ → ℝ),
      ContDiffAt ℝ 2 x₂Curve 0 ∧ ContDiffAt ℝ 2 z_lam 0 ∧
      x₂Curve 0 = 0 ∧ z_lam 0 = 0 ∧
      (∀ t : ℝ, x₂Curve t e = t) ∧
      (∀ᶠ t in 𝓝 (0 : ℝ), tailSystem W₂ g h (b_c (z_lam t), x₂Curve t, z_lam t) = 0) ∧
      (∀ᶠ p : (Fin m₂ → ℝ) × ℝ in 𝓝 (0, 0),
        tailSystem W₂ g h (b_c p.2, p.1, p.2) = 0 ↔
          p.1 = x₂Curve (p.1 e) ∧ p.2 = z_lam (p.1 e)) ∧
      deriv z_lam 0 = 0 ∧ deriv x₂Curve 0 = (v e)⁻¹ • v ∧
      (iteratedDeriv 2 x₂Curve 0) e = 0 ∧
      (iteratedDeriv 2 z_lam 0 * deriv b_c 0 * fderiv ℝ h (0, 0, 0) (1, 0, 0)) •
          firstCol W₂.outLaplacian +
        dropFirstSubmatrix
          (fderiv ℝ g (0, 0) (1, 0) • (1 : Matrix (Fin (m₂ + 1)) (Fin (m₂ + 1)) ℝ) +
            fderiv ℝ h (0, 0, 0) (1, 0, 0) • W₂.outLaplacian) *ᵥ iteratedDeriv 2 x₂Curve 0 +
        hessianQuadH W₂ g h ((v e)⁻¹ • v) = 0 ∧
      (iteratedDeriv 2 z_lam 0 ≠ 0 ↔
        hessianQuadH W₂ g h v ∉ LinearMap.range (dropFirstSubmatrix
          (fderiv ℝ g (0, 0) (1, 0) • (1 : Matrix (Fin (m₂ + 1)) (Fin (m₂ + 1)) ℝ) +
            fderiv ℝ h (0, 0, 0) (1, 0, 0) • W₂.outLaplacian)).toLin') := by
  rcases m₂ with _ | k
  · exact Fin.elim0 e
  have hv_ne : v ≠ 0 := fun hv0 ↦ hve (by simp [hv0])
  let J₂sub := dropFirstSubmatrix (fderiv ℝ g (0, 0) (1, 0) • 1 +
    fderiv ℝ h (0, 0, 0) (1, 0, 0) • W₂.outLaplacian)
  let L₂ : (Fin (k + 1) → ℝ) →L[ℝ] (Fin (k + 1) → ℝ) := J₂sub.toLin'.toContinuousLinearMap
  have hker_span : LinearMap.ker J₂sub.toLin' = Submodule.span ℝ {v} :=
    (Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv_ker))
      (by rw [hrank, finrank_span_singleton hv_ne])).symm
  have hΦ_cd : ContDiffAt ℝ 2 (tailSystem W₂ g h) (0, 0, 0) :=
    contDiffAt_tailSystem W₂ (fun _ ↦ hg) (fun _ ↦ hh) (fun _ _ ↦ hh)
  have hΦ_fderiv := fderiv_tailSystem_apply W₂ hdiff hg hh hg0
  have hcle0 : insertCLE e (0, 0) = 0 := map_zero (insertCLE e)
  let Ψ : ℝ × ((Fin k → ℝ) × ℝ) → Fin (k + 1) → ℝ :=
    fun q ↦ tailSystem W₂ g h (b_c q.2.2, insertCLE e (q.1, q.2.1), q.2.2)
  have hΨ_cd : ContDiffAt ℝ 2 Ψ (0, (0, 0)) :=
    (by simpa [hbc0, hcle0] using hΦ_cd : ContDiffAt ℝ 2 (tailSystem W₂ g h)
      (b_c 0, insertCLE e (0, 0), 0)).comp (0, (0, 0))
      ((hbc_cd.comp (0, (0, 0)) (contDiffAt_snd.comp _ contDiffAt_snd)).prodMk
        (((insertCLE e).contDiff.contDiffAt.comp (0, (0, 0))
          (contDiffAt_fst.prodMk (contDiffAt_fst.comp _ contDiffAt_snd))).prodMk
          (contDiffAt_snd.comp _ contDiffAt_snd)))
  have hΨ0 : Ψ (0, (0, 0)) = 0 := by
    dsimp [Ψ]; rw [hbc0, hcle0, tailSystem_zero_right W₂ hdiff hg0.self_of_nhds]
  let B := fderiv ℝ Ψ (0, (0, 0)) ∘L ContinuousLinearMap.inr ℝ ℝ ((Fin k → ℝ) × ℝ)
  have hB_apply : ∀ u s, B (u, s) =
      (s * deriv b_c 0 * fderiv ℝ h (0, 0, 0) (1, 0, 0)) • firstCol W₂.outLaplacian +
        L₂ (e.insertNth 0 u) := by
    intro u s; let p₀ : (Fin k → ℝ) × ℝ := (0, 0)
    have hd1 := ((hbc_cd.differentiableAt (by norm_num)).hasDerivAt.hasFDerivAt).comp p₀
      (hasFDerivAt_snd (𝕜 := ℝ) (E := Fin k → ℝ) (F := ℝ))
    have hd2 := (insertCLE e).hasFDerivAt.comp p₀
      ((hasFDerivAt_const (0 : ℝ) p₀).prodMk (hasFDerivAt_fst (𝕜 := ℝ) (E := Fin k → ℝ) (F := ℝ)))
    have hcomp_d := ((by simpa [hbc0, hcle0] using hΦ_cd : ContDiffAt ℝ 2 (tailSystem W₂ g h)
      (b_c 0, insertCLE e (0, 0), 0)).differentiableAt (by norm_num)).hasFDerivAt.comp p₀
      (hd1.prodMk (hd2.prodMk hasFDerivAt_snd))
    have hB' : HasFDerivAt (fun p : (Fin k → ℝ) × ℝ ↦ Ψ (0, p)) B p₀ :=
      (hΨ_cd.differentiableAt (by norm_num)).hasFDerivAt.comp p₀ (hasFDerivAt_prodMk_right 0 p₀)
    simpa [hbc0, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, zero_apply,
      insertCLE, hΦ_fderiv, L₂, J₂sub, mul_assoc] using
      congrArg (fun M : (Fin k → ℝ) × ℝ →L[ℝ] _ ↦ M (u, s)) (hB'.unique hcomp_d)
  have hker_aux : ∀ (a : ℝ) (u : Fin (k + 1) → ℝ),
      (a * deriv b_c 0 * fderiv ℝ h (0, 0, 0) (1, 0, 0)) • firstCol W₂.outLaplacian +
        L₂ u = 0 → a = 0 := by
    intro a u hau; by_contra hane
    have hah : a * fderiv ℝ h (0, 0, 0) (1, 0, 0) ≠ 0 := mul_ne_zero hane hh1
    refine hcol_notMem ⟨(-(a * fderiv ℝ h (0, 0, 0) (1, 0, 0))⁻¹) • u, ?_⟩
    change L₂ _ = _
    rw [map_smul, eq_neg_of_add_eq_zero_right hau, smul_neg, neg_smul, neg_neg, smul_smul]
    congr 1; field_simp [hah]
  have hB_ker : LinearMap.ker B.toLinearMap = ⊥ := by
    refine LinearMap.ker_eq_bot'.mpr fun ⟨u, s⟩ hus ↦ ?_
    have hEq := hB_apply u s; rw [show B (u, s) = 0 from hus] at hEq
    have hs0 : s = 0 := hker_aux s (e.insertNth 0 u) (by simpa [mul_assoc] using hEq.symm)
    rw [hs0, zero_mul, zero_mul, zero_smul, zero_add] at hEq
    have hin_ker : e.insertNth 0 u ∈ LinearMap.ker J₂sub.toLin' := hEq.symm
    rw [hker_span, Submodule.mem_span_singleton] at hin_ker; obtain ⟨c, hc⟩ := hin_ker
    have hc0 : c = 0 := (mul_eq_zero.mp (by simpa using congrFun hc e)).resolve_right hve
    rw [hc0, zero_smul] at hc
    exact Prod.ext (funext fun i ↦ by simpa using congrFun hc.symm (e.succAbove i)) hs0
  have hB_inv : B.IsInvertible := by
    have hfin : Module.finrank ℝ ((Fin k → ℝ) × ℝ) = Module.finrank ℝ (Fin (k + 1) → ℝ) :=
      ((ContinuousLinearEquiv.prodComm ℝ (Fin k → ℝ) ℝ).trans
        (insertCLE e)).toLinearEquiv.finrank_eq
    have hrg := LinearMap.finrank_range_add_finrank_ker B.toLinearMap
    rw [hB_ker, finrank_bot, add_zero, hfin] at hrg
    exact ⟨(LinearEquiv.ofBijective B.toLinearMap ⟨LinearMap.ker_eq_bot.mp hB_ker,
      LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq hrg)⟩).toContinuousLinearEquiv,
      ContinuousLinearMap.ext fun _ ↦ rfl⟩
  let z := hΨ_cd.implicitFunction (by norm_num : (2 : ℕ∞ω) ≠ 0) hB_inv
  have hz_cd : ContDiffAt ℝ 2 z 0 := hΨ_cd.contDiffAt_implicitFunction (by norm_num) hB_inv
  have hz0 : z 0 = (0, 0) := hΨ_cd.implicitFunction_apply_self (by norm_num) hB_inv
  have hz_ev : ∀ᶠ t in 𝓝 (0 : ℝ), Ψ (t, z t) = 0 := by
    simpa [hΨ0] using hΨ_cd.eventually_apply_implicitFunction (by norm_num) hB_inv
  let z_x : ℝ → Fin k → ℝ := fun t ↦ (z t).1
  let z_lam : ℝ → ℝ := fun t ↦ (z t).2
  let x₂Curve : ℝ → Fin (k + 1) → ℝ := fun t ↦ e.insertNth t (z_x t)
  have hz_x_cd : ContDiffAt ℝ 2 z_x 0 := contDiffAt_fst.comp 0 hz_cd
  have hz_lam_cd : ContDiffAt ℝ 2 z_lam 0 := contDiffAt_snd.comp 0 hz_cd
  have hx₂_cd : ContDiffAt ℝ 2 x₂Curve 0 :=
    (insertCLE e).contDiff.contDiffAt.comp 0 (contDiffAt_id.prodMk hz_x_cd)
  have hz_lam0 : z_lam 0 = 0 := by simpa [z_lam] using congrArg Prod.snd hz0
  have hx₂_0 : x₂Curve 0 = 0 := by
    ext j; cases j using Fin.succAboveCases e <;> simp [x₂Curve, z_x, hz0]
  have hev_iff : ∀ᶠ p : (Fin (k + 1) → ℝ) × ℝ in 𝓝 (0, 0),
      tailSystem W₂ g h (b_c p.2, p.1, p.2) = 0 ↔
        p.1 = x₂Curve (p.1 e) ∧ p.2 = z_lam (p.1 e) := by
    let θ : (Fin (k + 1) → ℝ) × ℝ → ℝ × ((Fin k → ℝ) × ℝ) :=
      fun p ↦ (p.1 e, (e.removeNth p.1, p.2))
    have hθ_cont : Continuous θ :=
      ((continuous_apply e).comp continuous_fst).prodMk
        ((continuous_pi fun i ↦ (continuous_apply (e.succAbove i)).comp continuous_fst).prodMk
          continuous_snd)
    have hθ0 : θ (0, 0) = (0, (0, 0)) := by
      refine Prod.ext rfl (Prod.ext ?_ rfl); ext i; rfl
    have htend : Tendsto θ (𝓝 (0, 0)) (𝓝 (0, (0, 0))) := hθ0 ▸ hθ_cont.continuousAt.tendsto
    filter_upwards [htend.eventually
      (hΨ_cd.eventually_apply_eq_iff_implicitFunction (by norm_num) hB_inv)] with p hp
    have hΨp : Ψ (θ p) = tailSystem W₂ g h (b_c p.2, p.1, p.2) := by
      simp [Ψ, θ, insertCLE]
    rw [hΨp, hΨ0] at hp
    refine hp.trans ⟨fun hz_eq ↦ ?_, fun ⟨hp1, hp2⟩ ↦ ?_⟩
    · refine ⟨?_, (congrArg Prod.snd hz_eq).symm⟩
      dsimp [x₂Curve, z_x]
      rw [congrArg Prod.fst hz_eq, Fin.insertNth_self_removeNth]
    · refine Prod.ext ?_ hp2.symm
      simpa [x₂Curve, z_x] using (congrArg e.removeNth hp1).symm
  let γ : ℝ → ℝ × (Fin (k + 1) → ℝ) × ℝ := fun t ↦ (b_c (z_lam t), x₂Curve t, z_lam t)
  have hγ0 : γ 0 = (0, 0, 0) := by simp [γ, hbc0, hz_lam0, hx₂_0]
  have hγ_cd : ContDiffAt ℝ 2 γ 0 :=
    ((by simpa [hz_lam0] using hbc_cd : ContDiffAt ℝ 2 b_c (z_lam 0)).comp 0 hz_lam_cd).prodMk
      (hx₂_cd.prodMk hz_lam_cd)
  have hΦγ_0 : (tailSystem W₂ g h ∘ γ) =ᶠ[𝓝 (0 : ℝ)] 0 := hz_ev
  have hd_Φγ : fderiv ℝ (tailSystem W₂ g h) (0, 0, 0) (deriv γ 0) = 0 := by
    have hcomp_d := ((by simpa [hγ0] using hΦ_cd :
      ContDiffAt ℝ 2 (tailSystem W₂ g h) (γ 0)).differentiableAt (by norm_num)).hasFDerivAt
      |>.comp_hasDerivAt 0 (hγ_cd.differentiableAt (by norm_num)).hasDerivAt
    simpa [hγ0] using hcomp_d.unique
      ((hasDerivAt_const (0 : ℝ) (0 : Fin (k + 1) → ℝ)).congr_of_eventuallyEq hΦγ_0)
  have hderiv_γ : deriv γ 0 = (deriv b_c 0 * deriv z_lam 0, deriv x₂Curve 0, deriv z_lam 0) := by
    have h1 := (by simpa [hz_lam0] using hbc_cd.differentiableAt (by norm_num) :
      DifferentiableAt ℝ b_c (z_lam 0)).hasDerivAt.comp 0
        (hz_lam_cd.differentiableAt (by norm_num)).hasDerivAt
    exact ((h1.prodMk ((hx₂_cd.differentiableAt (by norm_num)).hasDerivAt.prodMk
      (hz_lam_cd.differentiableAt (by norm_num)).hasDerivAt)).deriv).trans
      (by ext <;> simp [hz_lam0])
  rw [hderiv_γ, hΦ_fderiv] at hd_Φγ
  have hz_lam1 : deriv z_lam 0 = 0 := hker_aux (deriv z_lam 0) (deriv x₂Curve 0)
    (by rw [mul_comm (deriv z_lam 0) (deriv b_c 0)]; exact hd_Φγ)
  have hx₂_ker : deriv x₂Curve 0 ∈ LinearMap.ker J₂sub.toLin' := by
    simpa [L₂, J₂sub, hz_lam1] using hd_Φγ
  rw [hker_span, Submodule.mem_span_singleton] at hx₂_ker; obtain ⟨cw, hcw⟩ := hx₂_ker
  have hx₂_e : (deriv x₂Curve 0) e = 1 := by
    have hev : (fun t : ℝ ↦ x₂Curve t e) = id := funext fun t ↦ by simp [x₂Curve]
    have hp := hasDerivAt_pi.mp ((hx₂_cd.differentiableAt (by norm_num)).hasDerivAt) e
    rw [hev] at hp; exact hp.unique (hasDerivAt_id 0)
  have hcw_eq : cw = (v e)⁻¹ := by
    have hev := congrFun hcw e; rw [Pi.smul_apply, smul_eq_mul, hx₂_e] at hev
    exact eq_inv_of_mul_eq_one_left hev
  let w : Fin (k + 1) → ℝ := (v e)⁻¹ • v
  have hderiv_x₂ : deriv x₂Curve 0 = w := by rw [← hcw, hcw_eq]
  have hx₂_2_e : (iteratedDeriv 2 x₂Curve 0) e = 0 := by
    let pe : (Fin (k + 1) → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) e
    have hid : pe ∘ x₂Curve = id := funext fun t ↦ by simp [pe, x₂Curve]
    have hid2 : iteratedDeriv 2 (id : ℝ → ℝ) 0 = 0 := by
      rw [iteratedDeriv_succ, iteratedDeriv_one, deriv_id', deriv_const]
    simpa [pe, hid, hid2] using (iteratedDeriv_two_clm_comp pe hx₂_cd).symm
  have hsnd_eq :
      (iteratedDeriv 2 z_lam 0 * deriv b_c 0 * fderiv ℝ h (0, 0, 0) (1, 0, 0)) •
          firstCol W₂.outLaplacian +
        J₂sub *ᵥ iteratedDeriv 2 x₂Curve 0 + hessianQuadH W₂ g h w = 0 := by
    have hcomp := TauCeti.iteratedDeriv_two_comp (by simpa [hγ0] using hΦ_cd) hγ_cd
    rw [hΦγ_0.iteratedDeriv_eq 2, show (0 : ℝ → Fin (k + 1) → ℝ) = fun _ ↦ 0 from rfl,
      iteratedDeriv_const, ite_eq_right_iff.mpr (by omega), hγ0,
      hderiv_γ, hz_lam1, mul_zero, hderiv_x₂] at hcomp
    have hfst : (iteratedDeriv 2 γ 0).1 = iteratedDeriv 2 z_lam 0 * deriv b_c 0 := by
      have h1 : (iteratedDeriv 2 γ 0).1 = iteratedDeriv 2 (b_c ∘ z_lam) 0 :=
        (iteratedDeriv_two_clm_comp (ContinuousLinearMap.fst ℝ ℝ _) hγ_cd).symm
      have hc := TauCeti.iteratedDeriv_two_comp (by simpa [hz_lam0] using hbc_cd) hz_lam_cd
      have hfd_bc : fderiv ℝ b_c 0 = (ContinuousLinearMap.id ℝ ℝ).smulRight (deriv b_c 0) :=
        ((hbc_cd.differentiableAt (by norm_num)).hasDerivAt.hasFDerivAt).fderiv
      rw [h1]; simpa [hz_lam0, hz_lam1, hfd_bc] using hc
    let π₂ : ℝ × (Fin (k + 1) → ℝ) × ℝ →L[ℝ] (Fin (k + 1) → ℝ) :=
      (ContinuousLinearMap.fst ℝ (Fin (k + 1) → ℝ) ℝ).comp (ContinuousLinearMap.snd ℝ ℝ _)
    have hsnd : (iteratedDeriv 2 γ 0).2.1 = iteratedDeriv 2 x₂Curve 0 :=
      (iteratedDeriv_two_clm_comp π₂ hγ_cd).symm
    have hlin : fderiv ℝ (tailSystem W₂ g h) (0, 0, 0) (iteratedDeriv 2 γ 0) =
        (iteratedDeriv 2 z_lam 0 * deriv b_c 0 * fderiv ℝ h (0, 0, 0) (1, 0, 0)) •
          firstCol W₂.outLaplacian + J₂sub *ᵥ iteratedDeriv 2 x₂Curve 0 := by
      have he := hΦ_fderiv (iteratedDeriv 2 γ 0).1 (iteratedDeriv 2 γ 0).2.1
        (iteratedDeriv 2 γ 0).2.2
      change fderiv ℝ (tailSystem W₂ g h) (0, 0, 0) (iteratedDeriv 2 γ 0) = _ at he
      rw [hfst, hsnd] at he
      exact he
    have hbilin : fderiv ℝ (fderiv ℝ (tailSystem W₂ g h)) (0, 0, 0) (0, w, 0) (0, w, 0) =
        hessianQuadH W₂ g h w := by
      let ι : (Fin (k + 1) → ℝ) →L[ℝ] ℝ × (Fin (k + 1) → ℝ) × ℝ :=
        (0 : _ →L[ℝ] ℝ).prod ((ContinuousLinearMap.id ℝ _).prod 0)
      have hff' := TauCeti.fderiv_fderiv_comp_apply (f := tailSystem W₂ g h) (φ := ι) (b := 0)
        (by simpa [ι] using hΦ_cd) ι.contDiff.contDiffAt w w
      have hfd : fderiv ℝ (⇑ι) = Function.const _ ι := funext fun _ ↦ ι.fderiv
      have hι2 : fderiv ℝ (fderiv ℝ (⇑ι)) 0 = 0 := by rw [hfd, fderiv_const]; rfl
      rw [hι2] at hff'
      simp only [ι.fderiv, zero_apply, map_zero, add_zero] at hff'
      rw [show (tailSystem W₂ g h ∘ ι) = fun y ↦ tailSystem W₂ g h (0, y, 0) from rfl,
        ← hessianQuadH_eq_sndFDeriv W₂ hg hh w] at hff'
      exact hff'.symm
    rw [hlin, hbilin] at hcomp
    exact (add_comm (hessianQuadH W₂ g h w) _).symm.trans hcomp.symm
  have hz_lam2_iff :
      iteratedDeriv 2 z_lam 0 ≠ 0 ↔ hessianQuadH W₂ g h v ∉ LinearMap.range J₂sub.toLin' := by
    constructor
    · rintro hz2 ⟨u, hu⟩
      have hw_u : hessianQuadH W₂ g h w = J₂sub *ᵥ (((v e)⁻¹ ^ 2) • u) := by
        rw [hessianQuadH_smul W₂ hg hh (v e)⁻¹ v, ← hu, Matrix.mulVec_smul]; rfl
      have hsum : (iteratedDeriv 2 z_lam 0 * deriv b_c 0 * fderiv ℝ h (0, 0, 0) (1, 0, 0)) •
          firstCol W₂.outLaplacian +
          L₂ (iteratedDeriv 2 x₂Curve 0 + ((v e)⁻¹ ^ 2) • u) = 0 := by
        change _ + J₂sub *ᵥ _ = 0
        rw [Matrix.mulVec_add, ← hw_u, ← add_assoc]
        exact hsnd_eq
      exact hz2 (hker_aux (iteratedDeriv 2 z_lam 0) _ hsum)
    · intro hH hz2
      have h0 := hsnd_eq
      rw [hz2, zero_mul, zero_mul, zero_smul, zero_add,
        hessianQuadH_smul W₂ hg hh (v e)⁻¹ v] at h0
      have hinv_eq : hessianQuadH W₂ g h v =
          (-((v e) ^ 2)) • (J₂sub *ᵥ iteratedDeriv 2 x₂Curve 0) := by
        have h := congrArg (((v e) ^ 2) • ·) (eq_neg_of_add_eq_zero_right h0)
        simpa [smul_smul, inv_pow, mul_inv_cancel₀ (pow_ne_zero 2 hve)] using h
      refine hH ⟨(-((v e) ^ 2)) • iteratedDeriv 2 x₂Curve 0, ?_⟩
      change J₂sub *ᵥ ((-((v e) ^ 2)) • iteratedDeriv 2 x₂Curve 0) = hessianQuadH W₂ g h v
      rw [Matrix.mulVec_smul, hinv_eq]
  exact ⟨x₂Curve, z_lam, hx₂_cd, hz_lam_cd, hx₂_0, hz_lam0,
    fun t ↦ by simp [x₂Curve], hz_ev, hev_iff, hz_lam1, hderiv_x₂, hx₂_2_e, hsnd_eq, hz_lam2_iff⟩

/-- Given a `C²` implicit curve `(x₂Curve, z_lam)` solving
`tailSystem W₂ g h (b_c (z_lam t), x₂Curve t, z_lam t) = 0` near `0` with `z_lam'(0) = 0`,
`z_lam''(0) ≠ 0`, and `x₂Curve'(0) = (v e)⁻¹ • v`, a bifurcation branch `(b₁, b_c)` of `F^{N₁}` on
any branch domain `D₁` containing the fold half-line (`[0, ε)` when `z_lam''(0) > 0`, `(-ε, 0]`
when `z_lam''(0) < 0`) extends to two distinct fold bifurcation branches of `F^{N₁ ∘ N₂}` on
`D₁ ∩ D₂ = D₂` with `√|λ|` growth on every coordinate where `v d ≠ 0`. -/
theorem exists_fold_branches_of_implicit_curve {m₁ m₂ : ℕ}
    (W₁ : Matrix (Fin (m₁ + 1)) (Fin (m₁ + 1)) ℝ)
    {W₂ : Matrix (Fin (m₂ + 1)) (Fin (m₂ + 1)) ℝ} (hff : IsFFCN W₂)
    {g : ℝ × ℝ → ℝ} {h : ℝ × ℝ × ℝ → ℝ} (hdiff : IsDiffusive h)
    {D₁ : Set ℝ} {b₁ : ℝ → Fin m₁ → ℝ} {b_c : ℝ → ℝ}
    (hb₁ : IsBifurcationBranch (admissibleSystem W₁ g h) D₁
      (fun lam ↦ Fin.snoc (α := fun _ ↦ ℝ) (b₁ lam) (b_c lam)))
    {v : Fin m₂ → ℝ} {e : Fin m₂} (hve : v e ≠ 0)
    {x₂Curve : ℝ → Fin m₂ → ℝ} {z_lam : ℝ → ℝ}
    (hx₂_cd : ContDiffAt ℝ 2 x₂Curve 0) (hz_lam_cd : ContDiffAt ℝ 2 z_lam 0)
    (hx₂_0 : x₂Curve 0 = 0) (hz_lam0 : z_lam 0 = 0)
    (hx₂_coord : ∀ t : ℝ, x₂Curve t e = t)
    (hz_ev : ∀ᶠ t in 𝓝 (0 : ℝ), tailSystem W₂ g h (b_c (z_lam t), x₂Curve t, z_lam t) = 0)
    (hz_lam1 : deriv z_lam 0 = 0) (hderiv_x₂ : deriv x₂Curve 0 = (v e)⁻¹ • v)
    (hz_lam2 : iteratedDeriv 2 z_lam 0 ≠ 0)
    (hcompat : (0 < iteratedDeriv 2 z_lam 0 → ∃ ε > (0 : ℝ), Set.Ico 0 ε ⊆ D₁) ∧
      (iteratedDeriv 2 z_lam 0 < 0 → ∃ ε > (0 : ℝ), Set.Ioc (-ε) 0 ⊆ D₁)) :
    ∃ (δ : ℝ) (D₂ : Set ℝ) (b₂₁ b₂₂ : ℝ → Fin m₂ → ℝ),
      0 < δ ∧ D₂ ⊆ D₁ ∧
      ((0 < iteratedDeriv 2 z_lam 0 ∧ D₂ = Set.Ico 0 δ) ∨
        (iteratedDeriv 2 z_lam 0 < 0 ∧ D₂ = Set.Ioc (-δ) 0)) ∧
      IsBifurcationBranch (admissibleSystem (coalesceMatrix W₁ W₂) g h)
        (D₁ ∩ D₂) (fun lam ↦ joinVec (b₁ lam) (b_c lam) (b₂₁ lam)) ∧
      IsBifurcationBranch (admissibleSystem (coalesceMatrix W₁ W₂) g h)
        (D₁ ∩ D₂) (fun lam ↦ joinVec (b₁ lam) (b_c lam) (b₂₂ lam)) ∧
      (∀ lam ∈ D₂ \ {0}, b₂₁ lam ≠ b₂₂ lam) ∧
      ∀ d : Fin m₂, v d ≠ 0 →
        ∃ c > (0 : ℝ),
          Tendsto (fun lam ↦ |b₂₁ lam d| / Real.sqrt |lam|) (𝓝[D₂ \ {0}] 0) (𝓝 c) ∧
          Tendsto (fun lam ↦ |b₂₂ lam d| / Real.sqrt |lam|) (𝓝[D₂ \ {0}] 0) (𝓝 c) := by
  have hbc0 : b_c 0 = 0 := by simpa using congrFun hb₁.1.2.1 (Fin.last m₁)
  obtain ⟨ε, hε, hside⟩ : ∃ ε > (0 : ℝ),
      (0 < iteratedDeriv 2 z_lam 0 → Set.Ico 0 ε ⊆ D₁) ∧
      (iteratedDeriv 2 z_lam 0 < 0 → Set.Ioc (-ε) 0 ⊆ D₁) := by
    rcases lt_or_gt_of_ne hz_lam2 with hneg | hpos
    · obtain ⟨ε, hε, hsub⟩ := hcompat.2 hneg
      exact ⟨ε, hε, fun hp ↦ absurd hp hneg.asymm, fun _ ↦ hsub⟩
    · obtain ⟨ε, hε, hsub⟩ := hcompat.1 hpos
      exact ⟨ε, hε, fun _ ↦ hsub, fun hn ↦ absurd hn hpos.asymm⟩
  obtain ⟨δ, D₂, tPos, tNeg, hδ, hδε, hD₂_sign, htPos0, htNeg0, htPos_cont, htNeg_cont,
    hz_inv, ht_ne, hratePos, hrateNeg⟩ :=
    exists_fold_branches_of_ne_zero hε hz_lam_cd hz_lam0 hz_lam1 hz_lam2
  have hD₂_form : D₂ = Set.Ico 0 δ ∨ D₂ = Set.Ioc (-δ) 0 :=
    hD₂_sign.imp And.right And.right
  have hx₂_ca : ∀ᶠ t in 𝓝 (0 : ℝ), ContinuousAt x₂Curve t :=
    (hx₂_cd.eventually (by simp)).mono fun _ ht ↦ ht.continuousAt
  obtain ⟨r₀, hr₀, hr₀_good⟩ := Metric.eventually_nhds_iff.mp (hz_ev.and hx₂_ca)
  have h0D₂ : (0 : ℝ) ∈ D₂ := by rcases hD₂_form with rfl | rfl <;> simp [hδ]
  obtain ⟨δ₁, hδ₁, hδ₁_good⟩ := exists_Ioo_forall_of_nhdsWithin
    (((by simpa [htPos0] using (htPos_cont 0 h0D₂).tendsto :
      Tendsto tPos (𝓝[D₂] 0) (𝓝 0)).eventually (Metric.ball_mem_nhds 0 hr₀)).and
     ((by simpa [htNeg0] using (htNeg_cont 0 h0D₂).tendsto :
      Tendsto tNeg (𝓝[D₂] 0) (𝓝 0)).eventually (Metric.ball_mem_nhds 0 hr₀)))
  let δ' : ℝ := min δ δ₁
  have hδ' : 0 < δ' := lt_min hδ hδ₁
  have hδ'ε : δ' ≤ ε := (min_le_left _ _).trans hδε
  let D₂' : Set ℝ := D₂ ∩ Set.Ioo (-δ') δ'
  have hD₂'_sign :
      (0 < iteratedDeriv 2 z_lam 0 ∧ D₂' = Set.Ico 0 δ') ∨
        (iteratedDeriv 2 z_lam 0 < 0 ∧ D₂' = Set.Ioc (-δ') 0) := by
    rcases hD₂_sign with ⟨hpos, rfl⟩ | ⟨hneg, rfl⟩
    · refine .inl ⟨hpos, ?_⟩
      ext l; simp only [D₂', Set.mem_inter_iff, Set.mem_Ico, Set.mem_Ioo]
      exact ⟨fun ⟨a, b⟩ ↦ ⟨a.1, b.2⟩,
        fun ⟨a, b⟩ ↦ ⟨⟨a, b.trans_le (min_le_left _ _)⟩, ⟨by linarith, b⟩⟩⟩
    · refine .inr ⟨hneg, ?_⟩
      ext l; simp only [D₂', Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ioo]
      exact ⟨fun ⟨a, b⟩ ↦ ⟨b.1, a.2⟩,
        fun ⟨a, b⟩ ↦ ⟨⟨lt_of_le_of_lt (neg_le_neg (min_le_left _ _)) a, b⟩, ⟨a, by linarith⟩⟩⟩
  have hD₂'_form : D₂' = Set.Ico 0 δ' ∨ D₂' = Set.Ioc (-δ') 0 :=
    hD₂'_sign.imp And.right And.right
  have hD₂'_sub_D₁ : D₂' ⊆ D₁ := by
    rcases hD₂'_sign with ⟨hpos, hD⟩ | ⟨hneg, hD⟩
    · rw [hD]; exact (Set.Ico_subset_Ico_right hδ'ε).trans (hside.1 hpos)
    · rw [hD]; exact (Set.Ioc_subset_Ioc_left (neg_le_neg hδ'ε)).trans (hside.2 hneg)
  have hD₂'_mem : ∀ lam ∈ D₂', dist (tPos lam) 0 < r₀ ∧ dist (tNeg lam) 0 < r₀ :=
    fun lam ⟨hD, hIoo⟩ ↦ hδ₁_good lam ⟨hD, lt_of_le_of_lt (neg_le_neg (min_le_right _ _)) hIoo.1,
      lt_of_lt_of_le hIoo.2 (min_le_right _ _)⟩
  have hD₂'_freq : ∃ᶠ lam in 𝓝[D₂'] (0 : ℝ), lam ∈ D₂' \ {0} := by
    intro hev; obtain ⟨ρ, hρ, hbad⟩ := exists_Ioo_forall_of_nhdsWithin hev
    let η : ℝ := min ρ δ' / 2; have hη : 0 < η := half_pos (lt_min hρ hδ')
    have hηρ : η < ρ := (half_lt_self (lt_min hρ hδ')).trans_le (min_le_left _ _)
    have hηδ : η < δ' := (half_lt_self (lt_min hρ hδ')).trans_le (min_le_right _ _)
    rcases hD₂'_form with hD | hD <;> rw [hD] at hbad
    · exact hbad η ⟨⟨hη.le, hηδ⟩, ⟨(neg_lt_zero.mpr hρ).trans hη, hηρ⟩⟩ ⟨⟨hη.le, hηδ⟩, hη.ne'⟩
    · exact hbad (-η) ⟨⟨neg_lt_neg hηδ, neg_nonpos.mpr hη.le⟩,
        ⟨neg_lt_neg hηρ, (neg_lt_zero.mpr hη).trans hρ⟩⟩
        ⟨⟨neg_lt_neg hηδ, neg_nonpos.mpr hη.le⟩, neg_ne_zero.mpr hη.ne'⟩
  have hb₁_0 : b₁ 0 = 0 := by ext i; simpa using congrFun hb₁.1.2.1 i.castSucc
  have hb₁_cont : ContinuousOn b₁ D₂' := continuousOn_pi.mpr fun i ↦
    ((continuous_apply i.castSucc).comp_continuousOn
      (hb₁.1.2.2.1.mono hD₂'_sub_D₁)).congr fun _ _ ↦ by simp
  have hbc_cont : ContinuousOn b_c D₂' :=
    ((continuous_apply (Fin.last m₁)).comp_continuousOn
      (hb₁.1.2.2.1.mono hD₂'_sub_D₁)).congr fun _ _ ↦ by simp
  have hbranch : ∀ tFn : ℝ → ℝ, tFn 0 = 0 → ContinuousOn tFn D₂' →
      (∀ lam ∈ D₂', z_lam (tFn lam) = lam) → (∀ lam ∈ D₂', dist (tFn lam) 0 < r₀) →
      (∀ lam ∈ D₂' \ {0}, tFn lam ≠ 0) →
      IsBifurcationBranch (admissibleSystem (coalesceMatrix W₁ W₂) g h)
        (D₁ ∩ D₂') (fun lam ↦ joinVec (b₁ lam) (b_c lam) (x₂Curve (tFn lam))) := by
    intro tFn ht0 ht_cont hz_lam_eq ht_r₀ ht_ne0
    rw [Set.inter_eq_right.mpr hD₂'_sub_D₁]
    refine ⟨⟨?_, by simp [hb₁_0, hbc0, ht0, hx₂_0], ?_, ?_⟩, ?_⟩
    · rcases hD₂'_form with h | h
      · rw [h]; exact .Ico hδ'
      · rw [h]; exact .Ioc hδ'
    · exact continuousOn_joinVec hb₁_cont hbc_cont fun lam hl ↦
        (hr₀_good (ht_r₀ lam hl)).2.comp_continuousWithinAt (ht_cont lam hl)
    · intro lam hlam
      rw [admissibleSystem_coalesce_eq_zero_iff_of_isFFCN W₁ hff g hdiff]
      refine ⟨hb₁.1.2.2.2 lam (hD₂'_sub_D₁ hlam), ?_⟩
      simpa [hz_lam_eq lam hlam] using (hr₀_good (ht_r₀ lam hlam)).1
    · refine hD₂'_freq.mono fun lam hlam h0 ↦ ht_ne0 lam hlam ?_
      obtain ⟨-, -, h2⟩ := joinVec_eq_zero_iff.mp h0
      simpa [hx₂_coord] using congrFun h2 e
  refine ⟨δ', D₂', fun lam ↦ x₂Curve (tPos lam), fun lam ↦ x₂Curve (tNeg lam), hδ', hD₂'_sub_D₁,
    hD₂'_sign,
    hbranch tPos htPos0 (htPos_cont.mono Set.inter_subset_left) (fun l hl ↦ (hz_inv l hl.1).1)
      (fun l hl ↦ (hD₂'_mem l hl).1) (fun l hl ↦ (ht_ne l ⟨hl.1.1, hl.2⟩).2.1),
    hbranch tNeg htNeg0 (htNeg_cont.mono Set.inter_subset_left) (fun l hl ↦ (hz_inv l hl.1).2)
      (fun l hl ↦ (hD₂'_mem l hl).2) (fun l hl ↦ (ht_ne l ⟨hl.1.1, hl.2⟩).2.2),
    fun lam hlam hEq ↦ (ht_ne lam ⟨hlam.1.1, hlam.2⟩).1
      (by simpa [hx₂_coord] using congrFun hEq e), ?_⟩
  intro d hd
  have hx₂_d : HasDerivAt (fun t : ℝ ↦ x₂Curve t d) ((v e)⁻¹ * v d) 0 := by
    simpa [hderiv_x₂] using hasDerivAt_pi.mp (hx₂_cd.differentiableAt (by norm_num)).hasDerivAt d
  have hslope : Tendsto (fun t : ℝ ↦ |x₂Curve t d| / |t|) (𝓝[≠] 0) (𝓝 |(v e)⁻¹ * v d|) := by
    have hs := hx₂_d.tendsto_slope_zero
    simp only [hx₂_0, Pi.zero_apply, sub_zero, smul_eq_mul, zero_add] at hs
    exact (continuous_abs.continuousAt.tendsto.comp hs).congr'
      (eventually_nhdsWithin_of_forall fun t _ ↦ by simp [abs_mul, abs_inv, div_eq_inv_mul])
  let c : ℝ := |(v e)⁻¹ * v d| * Real.sqrt (2 / |iteratedDeriv 2 z_lam 0|)
  have hc : 0 < c := mul_pos (abs_pos.mpr (mul_ne_zero (inv_ne_zero hve) hd))
    (Real.sqrt_pos.mpr (div_pos two_pos (abs_pos.mpr hz_lam2)))
  have hrate_fn : ∀ tFn : ℝ → ℝ, tFn 0 = 0 → ContinuousOn tFn D₂' →
      (∀ lam ∈ D₂' \ {0}, tFn lam ≠ 0) →
      Tendsto (fun lam ↦ |tFn lam| / Real.sqrt |lam|) (𝓝[D₂ \ {0}] 0)
        (𝓝 (Real.sqrt (2 / |iteratedDeriv 2 z_lam 0|))) →
      Tendsto (fun lam ↦ |x₂Curve (tFn lam) d| / Real.sqrt |lam|) (𝓝[D₂' \ {0}] 0) (𝓝 c) := by
    intro tFn ht0 ht_cont ht_ne0 hrate
    have h0D₂' : (0 : ℝ) ∈ D₂' := by rcases hD₂'_form with h | h <;> rw [h] <;> simp [hδ']
    have ht_tendNE : Tendsto tFn (𝓝[D₂' \ {0}] 0) (𝓝[≠] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by simpa [ht0] using ((ht_cont 0 h0D₂').mono Set.sdiff_subset).tendsto)
        (eventually_nhdsWithin_of_forall ht_ne0)
    have hsub := nhdsWithin_mono (0 : ℝ)
      (Set.sdiff_subset_sdiff_left (t := ({0} : Set ℝ)) (Set.inter_subset_left : D₂' ⊆ D₂))
    refine ((hslope.comp ht_tendNE).mul (hrate.mono_left hsub)).congr' ?_
    exact eventually_nhdsWithin_of_forall fun lam hlam ↦ by
      dsimp only [Function.comp_apply]
      have ht_abs : |tFn lam| ≠ 0 := abs_ne_zero.mpr (ht_ne0 lam hlam)
      field_simp [ht_abs]
  exact ⟨c, hc,
    hrate_fn tPos htPos0 (htPos_cont.mono Set.inter_subset_left)
      (fun l hl ↦ (ht_ne l ⟨hl.1.1, hl.2⟩).2.1) hratePos,
    hrate_fn tNeg htNeg0 (htNeg_cont.mono Set.inter_subset_left)
      (fun l hl ↦ (ht_ne l ⟨hl.1.1, hl.2⟩).2.2) hrateNeg⟩

/-- Repaired Proposition `\label{prop:extbifbra}`: when
`ker(dropFirstSubmatrix (g₀ • 1 + h₁ • W₂.outLaplacian))` is 1-dimensional with spanning vector
`v`, `b_c'(0) • firstCol W₂.outLaplacian` and `hessianQuadH W₂ g h v` both lie outside its range,
`h₁ ≠ 0`, and the `N₁` branch domain `D₁` contains the fold half-line determined by the sign of
the unique scalar `s` with `s (b_c'(0) h₁ L_{N₂}^c) + H(v) ∈ Im` (automatically satisfied when
`D₁ = (-ε, ε)`), a `C²` bifurcation branch `(b₁, b_c)` of `F^{N₁}` on `D₁` spawns two distinct
fold-extension bifurcation branches of `F^{N₁ ∘ N₂}` on `D₁ ∩ D₂ = D₂` (`D₂ = [0, δ)` or
`(-δ, 0]`), each growing at rate `c √|λ|` (`c > 0`) on every coordinate `d` with `v d ≠ 0`. -/
theorem exists_fold_extension_branches {m₁ m₂ : ℕ}
    (W₁ : Matrix (Fin (m₁ + 1)) (Fin (m₁ + 1)) ℝ)
    {W₂ : Matrix (Fin (m₂ + 1)) (Fin (m₂ + 1)) ℝ} (hff : IsFFCN W₂)
    {g : ℝ × ℝ → ℝ} {h : ℝ × ℝ × ℝ → ℝ}
    (hdiff : IsDiffusive h) (hg : ContDiffAt ℝ 2 g (0, 0)) (hh : ContDiffAt ℝ 2 h (0, 0, 0))
    (hg0 : ∀ᶠ lam in 𝓝 (0 : ℝ), g (0, lam) = 0)
    (hh1 : fderiv ℝ h (0, 0, 0) (1, 0, 0) ≠ 0)
    {D₁ : Set ℝ} {b₁ : ℝ → Fin m₁ → ℝ} {b_c : ℝ → ℝ}
    (hb₁ : IsBifurcationBranch (admissibleSystem W₁ g h) D₁
      (fun lam ↦ Fin.snoc (α := fun _ ↦ ℝ) (b₁ lam) (b_c lam)))
    (hbc_cd : ContDiffAt ℝ 2 b_c 0)
    (hrank : Module.finrank ℝ (LinearMap.ker (dropFirstSubmatrix
      (fderiv ℝ g (0, 0) (1, 0) • (1 : Matrix (Fin (m₂ + 1)) (Fin (m₂ + 1)) ℝ) +
        fderiv ℝ h (0, 0, 0) (1, 0, 0) • W₂.outLaplacian)).toLin') = 1)
    (hcol_notMem : deriv b_c 0 • firstCol W₂.outLaplacian ∉ LinearMap.range (dropFirstSubmatrix
      (fderiv ℝ g (0, 0) (1, 0) • (1 : Matrix (Fin (m₂ + 1)) (Fin (m₂ + 1)) ℝ) +
        fderiv ℝ h (0, 0, 0) (1, 0, 0) • W₂.outLaplacian)).toLin')
    {v : Fin m₂ → ℝ}
    (hv_ker : v ∈ LinearMap.ker (dropFirstSubmatrix
      (fderiv ℝ g (0, 0) (1, 0) • (1 : Matrix (Fin (m₂ + 1)) (Fin (m₂ + 1)) ℝ) +
        fderiv ℝ h (0, 0, 0) (1, 0, 0) • W₂.outLaplacian)).toLin')
    (hH_notMem : hessianQuadH W₂ g h v ∉ LinearMap.range (dropFirstSubmatrix
      (fderiv ℝ g (0, 0) (1, 0) • (1 : Matrix (Fin (m₂ + 1)) (Fin (m₂ + 1)) ℝ) +
        fderiv ℝ h (0, 0, 0) (1, 0, 0) • W₂.outLaplacian)).toLin')
    (hcompat : ∀ s : ℝ,
      s • ((deriv b_c 0 * fderiv ℝ h (0, 0, 0) (1, 0, 0)) • firstCol W₂.outLaplacian) +
        hessianQuadH W₂ g h v ∈ LinearMap.range (dropFirstSubmatrix
          (fderiv ℝ g (0, 0) (1, 0) • (1 : Matrix (Fin (m₂ + 1)) (Fin (m₂ + 1)) ℝ) +
            fderiv ℝ h (0, 0, 0) (1, 0, 0) • W₂.outLaplacian)).toLin' →
      (0 < s → ∃ ε > (0 : ℝ), Set.Ico 0 ε ⊆ D₁) ∧
      (s < 0 → ∃ ε > (0 : ℝ), Set.Ioc (-ε) 0 ⊆ D₁)) :
    ∃ (δ : ℝ) (D₂ : Set ℝ) (b₂₁ b₂₂ : ℝ → Fin m₂ → ℝ),
      0 < δ ∧ D₂ ⊆ D₁ ∧ (D₂ = Set.Ico 0 δ ∨ D₂ = Set.Ioc (-δ) 0) ∧
      IsBifurcationBranch (admissibleSystem (coalesceMatrix W₁ W₂) g h)
        (D₁ ∩ D₂) (fun lam ↦ joinVec (b₁ lam) (b_c lam) (b₂₁ lam)) ∧
      IsBifurcationBranch (admissibleSystem (coalesceMatrix W₁ W₂) g h)
        (D₁ ∩ D₂) (fun lam ↦ joinVec (b₁ lam) (b_c lam) (b₂₂ lam)) ∧
      (∀ lam ∈ D₂ \ {0}, b₂₁ lam ≠ b₂₂ lam) ∧
      ∀ d : Fin m₂, v d ≠ 0 →
        ∃ c > (0 : ℝ),
          Tendsto (fun lam ↦ |b₂₁ lam d| / Real.sqrt |lam|) (𝓝[D₂ \ {0}] 0) (𝓝 c) ∧
          Tendsto (fun lam ↦ |b₂₂ lam d| / Real.sqrt |lam|) (𝓝[D₂ \ {0}] 0) (𝓝 c) := by
  have hv_ne : v ≠ 0 := fun hv0 ↦
    hH_notMem (by rw [hv0, hessianQuadH_zero]; exact Submodule.zero_mem _)
  obtain ⟨e, hve⟩ : ∃ e : Fin m₂, v e ≠ 0 := Function.ne_iff.mp hv_ne
  have hbc0 : b_c 0 = 0 := by simpa using congrFun hb₁.1.2.1 (Fin.last m₁)
  obtain ⟨x₂Curve, z_lam, hx₂_cd, hz_lam_cd, hx₂_0, hz_lam0, hx₂_coord, hz_ev, -, hz_lam1,
    hderiv_x₂, -, hsnd_eq, hz_lam2_iff⟩ :=
    exists_fold_implicit_curve W₂ hdiff hg hh hg0 hh1 hbc0 hbc_cd hrank hcol_notMem hv_ker hve
  have hve2 : 0 < (v e) ^ 2 := sq_pos_of_ne_zero hve
  have hs_mem : ((v e) ^ 2 * iteratedDeriv 2 z_lam 0) •
        ((deriv b_c 0 * fderiv ℝ h (0, 0, 0) (1, 0, 0)) • firstCol W₂.outLaplacian) +
      hessianQuadH W₂ g h v ∈ LinearMap.range (dropFirstSubmatrix
        (fderiv ℝ g (0, 0) (1, 0) • (1 : Matrix (Fin (m₂ + 1)) (Fin (m₂ + 1)) ℝ) +
          fderiv ℝ h (0, 0, 0) (1, 0, 0) • W₂.outLaplacian)).toLin' := by
    refine ⟨-((v e) ^ 2) • iteratedDeriv 2 x₂Curve 0, ?_⟩
    have hsm := congrArg ((v e) ^ 2 • ·) hsnd_eq
    rw [smul_zero, smul_add, smul_add, hessianQuadH_smul W₂ hg hh, smul_smul, smul_smul,
      show (v e) ^ 2 * (v e)⁻¹ ^ 2 = 1 by field_simp [hve], one_smul] at hsm
    have hmul : (dropFirstSubmatrix (fderiv ℝ g (0, 0) (1, 0) • 1 +
          fderiv ℝ h (0, 0, 0) (1, 0, 0) • W₂.outLaplacian)).toLin'
        (-((v e) ^ 2) • iteratedDeriv 2 x₂Curve 0) =
        -((v e) ^ 2 • (dropFirstSubmatrix (fderiv ℝ g (0, 0) (1, 0) • 1 +
          fderiv ℝ h (0, 0, 0) (1, 0, 0) • W₂.outLaplacian) *ᵥ iteratedDeriv 2 x₂Curve 0)) := by
      rw [Matrix.toLin'_apply, neg_smul, Matrix.mulVec_neg, Matrix.mulVec_smul]
    rw [hmul, neg_eq_iff_add_eq_zero, smul_smul]
    convert hsm using 1
    ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hcompat_z : (0 < iteratedDeriv 2 z_lam 0 → ∃ ε > (0 : ℝ), Set.Ico 0 ε ⊆ D₁) ∧
      (iteratedDeriv 2 z_lam 0 < 0 → ∃ ε > (0 : ℝ), Set.Ioc (-ε) 0 ⊆ D₁) :=
    ⟨fun hpos ↦ (hcompat _ hs_mem).1 (mul_pos hve2 hpos),
      fun hneg ↦ (hcompat _ hs_mem).2 (mul_neg_of_pos_of_neg hve2 hneg)⟩
  obtain ⟨δ, D₂, b₂₁, b₂₂, hδ, hD₂_sub, hD₂_sign, hb₂₁, hb₂₂, hne, hrate⟩ :=
    exists_fold_branches_of_implicit_curve W₁ hff hdiff hb₁ hve hx₂_cd hz_lam_cd hx₂_0 hz_lam0
      hx₂_coord hz_ev hz_lam1 hderiv_x₂ (hz_lam2_iff.mpr hH_notMem) hcompat_z
  exact ⟨δ, D₂, b₂₁, b₂₂, hδ, hD₂_sub, hD₂_sign.imp And.right And.right, hb₂₁, hb₂₂, hne, hrate⟩

end HessianAndFold

end Papers.arxiv_2311_13506
