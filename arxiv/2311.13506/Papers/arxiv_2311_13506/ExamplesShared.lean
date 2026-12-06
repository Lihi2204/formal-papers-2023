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
public import Papers.arxiv_2311_13506.BifurcationFold
public import Papers.arxiv_2311_13506.BifurcationShared
public import Papers.arxiv_2311_13506.BifurcationSimple
public import Papers.arxiv_2311_13506.Defs
public import Papers.arxiv_2311_13506.ExamplesFold
public import Papers.arxiv_2311_13506.ExamplesSpectrum
public import Papers.arxiv_2311_13506.LyapunovSchmidtTail
public import Papers.arxiv_2311_13506.Spectrum

import PaperLib.Analysis.Bifurcation.LyapunovSchmidt
import PaperLib.Analysis.Bifurcation.ScalarNormalForm
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Calculus.Deriv.Second
import TauCeti.Analysis.Calculus.ParametricFDeriv
import TauCeti.Analysis.Calculus.SecondDerivative

/-!
# Shared Core Helpers and Figure 3 Trivial-Branch Linear Extension

Shared higher-order derivative/synchrony helpers for Section 3.2 of Aguiar and Soares
(`arXiv:2311.13506v1`), together with the Figure 3 trivial-branch
linear extension and three-branch classification (`L1956–1969`), proved under standard Lean axioms
(Figure 6 `L1889–1951` and Network 6 `L1985–2023` are formalized in `ExamplesFig6.lean` and
`ExamplesNet6.lean`):

1. **Shared higher-order chain & two-cell core helpers (`SharedCore`)**: mixed-partial and
   three-variable composition helpers (`fderiv_g_xlam_eq`, `fderiv_h_1lam_eq`,
   `sndFDeriv_tailSystem_eq_half_hessianQuadH`, `linear_rate_of_deriv_ne_zero`,
   `linear_norm_rate_of_deriv_ne_zero`, `iteratedDeriv_two_comp_prod`,
   `iteratedDeriv_three_comp_prod`, `isDiffusive_thirdDeriv_sum_eq_zero`, `fderiv_h_slice_eq`),
   `exists_sync_scalar_tail`, `exists_twoCell_core_branches`, and
   `tailReducedPsi_eq_zero_of_tailSystem`.
2. **Figure 3 trivial-branch extension (`L1956–1969`)**: `exists_fig3_trivial_linear_branch` and
   `exists_fig3_all_three_bifurcation_branches` classifying all three bifurcation branches (two
   `√|λ|`-rate branches from `ExamplesFold.lean` plus one linear-rate branch over `0`).

## Source correspondence

Anchored to `main.tex` (`arXiv:2311.13506v1`, Section 3.2):
- Example L1956–1969: `exists_fig3_trivial_linear_branch`,
  `exists_fig3_all_three_bifurcation_branches`.

## Formalization Notes

None in the trivial-branch linear extension on Figure 3 (`L1956–1969`, proved via the repaired
`prop_extbif2_of_morse_condition` and `prop_extbif2_of_bc_eventually_zero`); see
`ExamplesFold.lean` for the fold-direction sign erratum on the nontrivial Figure 3 branch and
`ExamplesNet6.lean` for the Network 6 errata.
-/

public section

namespace Papers.arxiv_2311_13506

open Matrix Finset Filter Set Polynomial
open scoped Topology ContDiff

/-! ### 1. Higher-Order Chain Helpers, Shared 2-Cell Core, and Synchrony Solver -/

section SharedCore

/-- Mixed second derivative `∂_{xλ} g(0, 0)` in terms of `fderiv ℝ (fderiv ℝ g)`. -/
lemma fderiv_g_xlam_eq {g : ℝ × ℝ → ℝ} (hg : ContDiffAt ℝ 2 g (0, 0)) :
    fderiv ℝ (fderiv ℝ g) (0, 0) (1, 0) (0, 1) =
      deriv (fun p ↦ deriv (fun x ↦ g (x, p)) 0) 0 := by
  have h1 := ((hg.hasFDerivAt_fderiv le_rfl).comp 0 ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk
    (hasDerivAt_id (0 : ℝ))).hasFDerivAt).clm_apply
    (hasFDerivAt_const ((1 : ℝ), (0 : ℝ)) (0 : ℝ))
  have hev : (fun p : ℝ ↦ deriv (fun x ↦ g (x, p)) 0) =ᶠ[𝓝 0]
      fun p ↦ fderiv ℝ g (0, p) (1, 0) := by
    have hev_g := ((continuousAt_const.prodMk continuousAt_id).eventually
      ((hg.of_le one_le_two).eventually (by simp))).mono fun p hp ↦
      hp.differentiableAt one_ne_zero
    filter_upwards [hev_g] with p hp
    exact (hp.hasFDerivAt.comp_hasDerivAt 0
      ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) p))).deriv
  rw [hev.deriv_eq, (hg.isSymmSndFDerivAt (by simp)).eq (1, 0) (0, 1)]
  simpa using h1.hasDerivAt.deriv.symm

/-- Mixed second derivative `∂_{1λ} h(0, 0, 0)` in terms of `fderiv ℝ (fderiv ℝ h)`. -/
lemma fderiv_h_1lam_eq {h : ℝ × ℝ × ℝ → ℝ} (hh : ContDiffAt ℝ 2 h (0, 0, 0)) :
    fderiv ℝ (fderiv ℝ h) (0, 0, 0) (1, 0, 0) (0, 0, 1) =
      deriv (fun p ↦ deriv (fun u ↦ h (u, 0, p)) 0) 0 := by
  have hp0 : HasDerivAt (fun p : ℝ ↦ ((0 : ℝ), (0 : ℝ), p)) ((0 : ℝ), (0 : ℝ), (1 : ℝ)) 0 :=
    (hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk
      ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk (hasDerivAt_id' (0 : ℝ)))
  have h1 := ((hh.hasFDerivAt_fderiv le_rfl).comp (0 : ℝ)
    (f := fun p : ℝ ↦ ((0 : ℝ), (0 : ℝ), p)) hp0.hasFDerivAt).clm_apply
    (hasFDerivAt_const ((1 : ℝ), (0 : ℝ), (0 : ℝ)) (0 : ℝ))
  have hev : (fun p : ℝ ↦ deriv (fun u ↦ h (u, 0, p)) 0) =ᶠ[𝓝 0]
      fun p ↦ fderiv ℝ h (0, 0, p) (1, 0, 0) := by
    have hev_h := ((continuousAt_const.prodMk
      (continuousAt_const.prodMk continuousAt_id)).eventually
      ((hh.of_le one_le_two).eventually (by simp))).mono fun p hp ↦
      hp.differentiableAt one_ne_zero
    filter_upwards [hev_h] with p hp
    exact (hp.hasFDerivAt.comp_hasDerivAt 0 ((hasDerivAt_id (0 : ℝ)).prodMk
      ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) p)))).deriv
  rw [hev.deriv_eq, (hh.isSymmSndFDerivAt (by simp)).eq (1, 0, 0) (0, 0, 1)]
  simpa using h1.hasDerivAt.deriv.symm

/-- Polarization identity expressing the bilinear second derivative of
`x₂ ↦ tailSystem W₂ g h (0, x₂, 0)` at `0` in terms of `hessianQuadH W₂ g h`. -/
lemma sndFDeriv_tailSystem_eq_half_hessianQuadH {m₂ : ℕ}
    (W₂ : Matrix (Fin (m₂ + 1)) (Fin (m₂ + 1)) ℝ)
    {g : ℝ × ℝ → ℝ} {h : ℝ × ℝ × ℝ → ℝ}
    (hg : ContDiffAt ℝ 2 g (0, 0)) (hh : ContDiffAt ℝ 2 h (0, 0, 0)) (v u : Fin m₂ → ℝ) :
    fderiv ℝ (fderiv ℝ (fun x₂ ↦ tailSystem W₂ g h (0, x₂, 0))) 0 v u =
      (1 / 2 : ℝ) • (hessianQuadH W₂ g h (v + u) - hessianQuadH W₂ g h v -
        hessianQuadH W₂ g h u) := by
  have htail2 : ContDiffAt ℝ 2 (fun x₂ : Fin m₂ → ℝ ↦ tailSystem W₂ g h (0, x₂, 0)) 0 :=
    (contDiffAt_tailSystem W₂ (fun _ ↦ hg) (fun _ ↦ hh) (fun _ _ ↦ hh)).comp
      (0 : Fin m₂ → ℝ) (f := fun x₂ : Fin m₂ → ℝ ↦ ((0 : ℝ), x₂, (0 : ℝ)))
      ((contDiffAt_const (c := (0 : ℝ))).prodMk
        ((contDiffAt_id (E := Fin m₂ → ℝ)).prodMk (contDiffAt_const (c := (0 : ℝ)))))
  rw [hessianQuadH_eq_sndFDeriv W₂ hg hh (v + u), hessianQuadH_eq_sndFDeriv W₂ hg hh v,
    hessianQuadH_eq_sndFDeriv W₂ hg hh u]
  simp only [map_add, add_apply, (htail2.isSymmSndFDerivAt (by simp)).eq u v]
  ext j; simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul]; ring

/-- Positive linear-rate asymptotics `|f λ| / |λ| → |f'(0)| > 0` from `f 0 = 0` and
`deriv f 0 ≠ 0`. -/
lemma linear_rate_of_deriv_ne_zero {f : ℝ → ℝ} {D : Set ℝ}
    (hf_diff : DifferentiableAt ℝ f 0) (hf0 : f 0 = 0) (hf_ne : deriv f 0 ≠ 0) :
    0 < |deriv f 0| ∧
      Tendsto (fun lam ↦ |f lam| / |lam|) (𝓝[D \ {0}] 0) (𝓝 |deriv f 0|) := by
  refine ⟨abs_pos.mpr hf_ne, ?_⟩
  have hslope := (hasDerivAt_iff_tendsto_slope.mp hf_diff.hasDerivAt).abs
  refine (hslope.mono_left (nhdsWithin_mono 0 fun _ (h : _ ∈ D \ {0}) ↦ h.2)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with lam hlam
  have hne : lam ≠ 0 := hlam.2
  simp [slope, hf0, div_eq_mul_inv, abs_mul, abs_inv, mul_comm]

/-- Positive norm linear-rate asymptotics `‖f λ‖ / |λ| → ‖f'(0)‖ > 0` for vector-valued maps with
`f 0 = 0` and `deriv f 0 ≠ 0`. -/
lemma linear_norm_rate_of_deriv_ne_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {D : Set ℝ} (hf_diff : DifferentiableAt ℝ f 0) (hf0 : f 0 = 0)
    (hf_ne : deriv f 0 ≠ 0) :
    0 < ‖deriv f 0‖ ∧
      Tendsto (fun lam ↦ ‖f lam‖ / |lam|) (𝓝[D \ {0}] 0) (𝓝 ‖deriv f 0‖) := by
  refine ⟨norm_pos_iff.mpr hf_ne, ?_⟩
  have hslope := (hasDerivAt_iff_tendsto_slope.mp hf_diff.hasDerivAt).norm
  refine (hslope.mono_left (nhdsWithin_mono 0 fun _ (h : _ ∈ D \ {0}) ↦ h.2)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with lam hlam
  simp only [slope, vsub_eq_sub, hf0, sub_zero, norm_smul, Real.norm_eq_abs,
    abs_inv, div_eq_mul_inv, mul_comm]

private lemma fderiv_three_symm_12 {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {x : E}
    (hf : ContDiffAt ℝ 3 f x) (u v w : E) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x u v w = fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x v u w :=
  congrArg (fun L : E →L[ℝ] F ↦ L w)
    (((hf.fderiv_right (m := 2) (by norm_num)).isSymmSndFDerivAt (by simp)).eq u v)

private lemma fderiv_three_symm_23 {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {x : E}
    (hf : ContDiffAt ℝ 3 f x) (u v w : E) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x u v w = fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x u w v := by
  have h2_ev : ∀ᶠ p in 𝓝 x, ContDiffAt ℝ 2 f p :=
    (hf.of_le (by norm_num : (2 : ℕ∞ω) ≤ 3)).eventually (by simp)
  have hev : (fun p : E ↦ fderiv ℝ (fderiv ℝ f) p v w) =ᶠ[𝓝 x]
      fun p : E ↦ fderiv ℝ (fderiv ℝ f) p w v :=
    h2_ev.mono fun p hp ↦ (hp.isSymmSndFDerivAt (by simp)).eq v w
  have happ (a b : E) : fderiv ℝ (fun p ↦ fderiv ℝ (fderiv ℝ f) p a b) x u =
      fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x u a b := by
    have h2 : ContDiffAt ℝ 2 (fderiv ℝ f) x := hf.fderiv_right (m := 2) (by norm_num)
    have hd := ((h2.hasFDerivAt_fderiv (by norm_num)).clm_apply
      (hasFDerivAt_const a x)).clm_apply (hasFDerivAt_const b x)
    simpa using DFunLike.congr_fun hd.fderiv u
  rw [← happ v w, hev.fderiv_eq, happ w v]

private lemma fderiv_dir_second_eq {f : ℝ × ℝ → ℝ} (hf : ContDiffAt ℝ 3 f (0, 0))
    (d u v : ℝ × ℝ) :
    fderiv ℝ (fderiv ℝ (fun p ↦ fderiv ℝ f p d)) (0, 0) u v =
      fderiv ℝ (fderiv ℝ (fderiv ℝ f)) (0, 0) u v d := by
  let fx : ℝ × ℝ → ℝ := fun p ↦ fderiv ℝ f p d
  have h2_ev : ∀ᶠ p in 𝓝 ((0 : ℝ), (0 : ℝ)), ContDiffAt ℝ 2 (fderiv ℝ f) p :=
    (hf.fderiv_right (m := 2) (by norm_num)).eventually (by simp)
  have hev_u : (fun p ↦ fderiv ℝ fx p u) =ᶠ[𝓝 ((0 : ℝ), (0 : ℝ))]
      fun p ↦ fderiv ℝ (fderiv ℝ f) p u d :=
    h2_ev.mono fun p hp ↦ by
      have hd := (hp.differentiableAt (by norm_num)).hasFDerivAt.clm_apply
        (hasFDerivAt_const d p)
      simpa [fx] using DFunLike.congr_fun hd.fderiv u
  have hfx2 : ContDiffAt ℝ 2 fx (0, 0) :=
    (hf.fderiv_right (m := 2) (by norm_num)).clm_apply contDiffAt_const
  have hl : fderiv ℝ (fun p ↦ fderiv ℝ fx p u) (0, 0) v = fderiv ℝ (fderiv ℝ fx) (0, 0) v u := by
    have hd := (hfx2.hasFDerivAt_fderiv (by norm_num)).clm_apply (hasFDerivAt_const u (0, 0))
    simpa using DFunLike.congr_fun hd.fderiv v
  have hr : fderiv ℝ (fun p ↦ fderiv ℝ (fderiv ℝ f) p u d) (0, 0) v =
      fderiv ℝ (fderiv ℝ (fderiv ℝ f)) (0, 0) v u d := by
    have h2 : ContDiffAt ℝ 2 (fderiv ℝ f) (0, 0) := hf.fderiv_right (m := 2) (by norm_num)
    have hd := ((h2.hasFDerivAt_fderiv (by norm_num)).clm_apply
      (hasFDerivAt_const u (0, 0))).clm_apply (hasFDerivAt_const d (0, 0))
    simpa using DFunLike.congr_fun hd.fderiv v
  rw [← (hfx2.isSymmSndFDerivAt (by norm_num)).eq u v] at hl
  rw [fderiv_three_symm_12 hf u v d, ← hr, ← hev_u.fderiv_eq, hl]

/-- Second derivative of `y ↦ f (α y, β y)` at `0` for `α 0 = 0, β 0 = 0`. -/
lemma iteratedDeriv_two_comp_prod {f : ℝ × ℝ → ℝ} {α β : ℝ → ℝ}
    (hf : ContDiffAt ℝ 2 f (0, 0)) (hα : ContDiffAt ℝ 2 α 0) (hβ : ContDiffAt ℝ 2 β 0)
    (hα0 : α 0 = 0) (hβ0 : β 0 = 0) :
    iteratedDeriv 2 (fun y : ℝ ↦ f (α y, β y)) 0 =
      (deriv α 0) ^ 2 * fderiv ℝ (fderiv ℝ f) (0, 0) (1, 0) (1, 0) +
      2 * deriv α 0 * deriv β 0 * fderiv ℝ (fderiv ℝ f) (0, 0) (1, 0) (0, 1) +
      (deriv β 0) ^ 2 * fderiv ℝ (fderiv ℝ f) (0, 0) (0, 1) (0, 1) +
      fderiv ℝ f (0, 0) (1, 0) * iteratedDeriv 2 α 0 +
      fderiv ℝ f (0, 0) (0, 1) * iteratedDeriv 2 β 0 := by
  let γ : ℝ → ℝ × ℝ := fun y ↦ (α y, β y)
  have hγ_cd : ContDiffAt ℝ 2 γ 0 := hα.prodMk hβ
  have hγ0 : γ 0 = (0, 0) := Prod.ext hα0 hβ0
  have hdγ : deriv γ 0 = (deriv α 0, deriv β 0) :=
    ((hα.differentiableAt (by norm_num)).hasDerivAt.prodMk
      (hβ.differentiableAt (by norm_num)).hasDerivAt).deriv
  have h2γ : iteratedDeriv 2 γ 0 = (iteratedDeriv 2 α 0, iteratedDeriv 2 β 0) := Prod.ext
    (iteratedDeriv_two_clm_comp (ContinuousLinearMap.fst ℝ ℝ ℝ) hγ_cd).symm
    (iteratedDeriv_two_clm_comp (ContinuousLinearMap.snd ℝ ℝ ℝ) hγ_cd).symm
  have hcomp : iteratedDeriv 2 (f ∘ γ) 0 =
      fderiv ℝ (fderiv ℝ f) (0, 0) (deriv γ 0) (deriv γ 0) +
        fderiv ℝ f (0, 0) (iteratedDeriv 2 γ 0) := by
    simpa [hγ0] using TauCeti.iteratedDeriv_two_comp (by rwa [hγ0]) hγ_cd
  have hsymm : fderiv ℝ (fderiv ℝ f) (0, 0) (0, 1) (1, 0) =
      fderiv ℝ (fderiv ℝ f) (0, 0) (1, 0) (0, 1) :=
    (hf.isSymmSndFDerivAt (by norm_num)).eq _ _
  rw [hdγ, h2γ,
    show (deriv α 0, deriv β 0) = deriv α 0 • ((1 : ℝ), 0) + deriv β 0 • (0, (1 : ℝ)) by
      ext <;> simp,
    show (iteratedDeriv 2 α 0, iteratedDeriv 2 β 0) =
      iteratedDeriv 2 α 0 • ((1 : ℝ), 0) + iteratedDeriv 2 β 0 • (0, (1 : ℝ)) by ext <;> simp]
    at hcomp
  simp only [map_add, map_smul, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, hsymm] at hcomp
  change iteratedDeriv 2 (f ∘ γ) 0 = _
  rw [hcomp]; ring

/-- Third derivative of `y ↦ f (α y, β y)` at `0` for `α 0 = 0, β 0 = 0`. -/
lemma iteratedDeriv_three_comp_prod {f : ℝ × ℝ → ℝ} {α β : ℝ → ℝ}
    (hf : ContDiffAt ℝ 3 f (0, 0)) (hα : ContDiffAt ℝ 3 α 0) (hβ : ContDiffAt ℝ 3 β 0)
    (hα0 : α 0 = 0) (hβ0 : β 0 = 0) {c₁ c₂ a₂ b₂ a₃ b₃ : ℝ}
    (hα1 : deriv α 0 = c₁) (hβ1 : deriv β 0 = c₂)
    (hα2 : iteratedDeriv 2 α 0 = a₂) (hβ2 : iteratedDeriv 2 β 0 = b₂)
    (hα3 : iteratedDeriv 3 α 0 = a₃) (hβ3 : iteratedDeriv 3 β 0 = b₃) :
    iteratedDeriv 3 (fun y : ℝ ↦ f (α y, β y)) 0 =
      c₁ ^ 3 * fderiv ℝ (fderiv ℝ (fderiv ℝ f)) (0, 0) (1, 0) (1, 0) (1, 0) +
      3 * c₁ ^ 2 * c₂ * fderiv ℝ (fderiv ℝ (fderiv ℝ f)) (0, 0) (1, 0) (1, 0) (0, 1) +
      3 * c₁ * c₂ ^ 2 * fderiv ℝ (fderiv ℝ (fderiv ℝ f)) (0, 0) (1, 0) (0, 1) (0, 1) +
      c₂ ^ 3 * fderiv ℝ (fderiv ℝ (fderiv ℝ f)) (0, 0) (0, 1) (0, 1) (0, 1) +
      3 * c₁ * a₂ * fderiv ℝ (fderiv ℝ f) (0, 0) (1, 0) (1, 0) +
      3 * (c₁ * b₂ + c₂ * a₂) * fderiv ℝ (fderiv ℝ f) (0, 0) (1, 0) (0, 1) +
      3 * c₂ * b₂ * fderiv ℝ (fderiv ℝ f) (0, 0) (0, 1) (0, 1) +
      fderiv ℝ f (0, 0) (1, 0) * a₃ + fderiv ℝ f (0, 0) (0, 1) * b₃ := by
  let γ : ℝ → ℝ × ℝ := fun y ↦ (α y, β y)
  have hγ_cd : ContDiffAt ℝ 3 γ 0 := hα.prodMk hβ
  have hγ0 : γ 0 = (0, 0) := Prod.ext hα0 hβ0
  let fx : ℝ × ℝ → ℝ := fun p ↦ fderiv ℝ f p (1, 0)
  let fy : ℝ × ℝ → ℝ := fun p ↦ fderiv ℝ f p (0, 1)
  have hfx_cd : ContDiffAt ℝ 2 fx (0, 0) :=
    (hf.fderiv_right (m := 2) (by norm_num)).clm_apply contDiffAt_const
  have hfy_cd : ContDiffAt ℝ 2 fy (0, 0) :=
    (hf.fderiv_right (m := 2) (by norm_num)).clm_apply contDiffAt_const
  have hcomp_eq : deriv (fun y : ℝ ↦ f (α y, β y)) =ᶠ[𝓝 0]
      fun y ↦ fx (γ y) * deriv α y + fy (γ y) * deriv β y := by
    have hf_ev := ((hf.of_le (by norm_num : (1 : ℕ∞ω) ≤ 3)).eventually (by simp)).mono
      fun p hp ↦ hp.differentiableAt one_ne_zero
    have hγ_ev := ((hγ_cd.of_le (by norm_num : (1 : ℕ∞ω) ≤ 3)).eventually (by simp)).mono
      fun y hy ↦ hy.differentiableAt one_ne_zero
    have hα_ev := ((hα.of_le (by norm_num : (1 : ℕ∞ω) ≤ 3)).eventually (by simp)).mono
      fun y hy ↦ hy.differentiableAt one_ne_zero
    have hβ_ev := ((hβ.of_le (by norm_num : (1 : ℕ∞ω) ≤ 3)).eventually (by simp)).mono
      fun y hy ↦ hy.differentiableAt one_ne_zero
    have hg_tend : Tendsto γ (𝓝 0) (𝓝 (0, 0)) := hγ0 ▸ hγ_cd.continuousAt.tendsto
    filter_upwards [hg_tend.eventually hf_ev, hγ_ev, hα_ev, hβ_ev] with y hfy hγy hαy hβy
    have hd := (hfy.hasFDerivAt.comp_hasDerivAt y (hαy.hasDerivAt.prodMk hβy.hasDerivAt)).deriv
    change deriv (fun y ↦ f (α y, β y)) y = fderiv ℝ f (γ y) (deriv α y, deriv β y) at hd
    rw [hd, show (deriv α y, deriv β y) = deriv α y • ((1 : ℝ), 0) + deriv β y • (0, (1 : ℝ)) by
      ext <;> simp, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    simp [fx, fy, mul_comm]
  have hd_cd (u : ℝ → ℝ) (hu : ContDiffAt ℝ 3 u 0) : ContDiffAt ℝ 2 (deriv u) 0 := by
    rw [show deriv u = fun s ↦ fderiv ℝ u s 1 from funext fun _ ↦ fderiv_apply_one_eq_deriv.symm]
    exact (hu.fderiv_right (m := 2) (by norm_num)).clm_apply contDiffAt_const
  have hfxγ_cd : ContDiffAt ℝ 2 (fun y ↦ fx (γ y)) 0 :=
    (by rwa [hγ0] : ContDiffAt ℝ 2 fx (γ 0)).comp 0 (hγ_cd.of_le (by norm_num))
  have hfyγ_cd : ContDiffAt ℝ 2 (fun y ↦ fy (γ y)) 0 :=
    (by rwa [hγ0] : ContDiffAt ℝ 2 fy (γ 0)).comp 0 (hγ_cd.of_le (by norm_num))
  have h2α : deriv (deriv α) 0 = a₂ := by
    rw [← iteratedDeriv_one (f := α), ← iteratedDeriv_succ]; exact hα2
  have h2β : deriv (deriv β) 0 = b₂ := by
    rw [← iteratedDeriv_one (f := β), ← iteratedDeriv_succ]; exact hβ2
  have h3α : iteratedDeriv 2 (deriv α) 0 = a₃ := by rw [← iteratedDeriv_succ']; exact hα3
  have h3β : iteratedDeriv 2 (deriv β) 0 = b₃ := by rw [← iteratedDeriv_succ']; exact hβ3
  have hd_val (F : ℝ × ℝ → ℝ) (hF : ContDiffAt ℝ 2 F (0, 0)) :
      deriv (F ∘ γ) 0 = c₁ * fderiv ℝ F (0, 0) (1, 0) + c₂ * fderiv ℝ F (0, 0) (0, 1) := by
    have hdc := ((by rwa [hγ0] : ContDiffAt ℝ 2 F (γ 0)).differentiableAt
      (by norm_num)).hasFDerivAt.comp_hasDerivAt 0 ((hα.differentiableAt
        (by norm_num)).hasDerivAt.prodMk (hβ.differentiableAt (by norm_num)).hasDerivAt)
    rw [hdc.deriv, hγ0, hα1, hβ1,
      show (c₁, c₂) = c₁ • ((1 : ℝ), 0) + c₂ • (0, (1 : ℝ)) by ext <;> simp,
      map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have h2_val (F : ℝ × ℝ → ℝ) (hF : ContDiffAt ℝ 2 F (0, 0)) :
      iteratedDeriv 2 (F ∘ γ) 0 =
        c₁ ^ 2 * fderiv ℝ (fderiv ℝ F) (0, 0) (1, 0) (1, 0) +
        2 * c₁ * c₂ * fderiv ℝ (fderiv ℝ F) (0, 0) (1, 0) (0, 1) +
        c₂ ^ 2 * fderiv ℝ (fderiv ℝ F) (0, 0) (0, 1) (0, 1) +
        a₂ * fderiv ℝ F (0, 0) (1, 0) + b₂ * fderiv ℝ F (0, 0) (0, 1) := by
    rw [show F ∘ γ = fun y ↦ F (α y, β y) from rfl,
      iteratedDeriv_two_comp_prod hF (hα.of_le (by norm_num)) (hβ.of_le (by norm_num)) hα0 hβ0,
      hα1, hβ1, hα2, hβ2]
    ring
  have hfd_1 (d u : ℝ × ℝ) :
      fderiv ℝ (fun p ↦ fderiv ℝ f p d) (0, 0) u = fderiv ℝ (fderiv ℝ f) (0, 0) u d := by
    have hd := ((hf.fderiv_right (m := 2) (by norm_num)).differentiableAt
      (by norm_num)).hasFDerivAt.clm_apply (hasFDerivAt_const d (0, 0))
    simpa using DFunLike.congr_fun hd.fderiv u
  have hs1 : fderiv ℝ (fderiv ℝ f) (0, 0) (0, 1) (1, 0) =
      fderiv ℝ (fderiv ℝ f) (0, 0) (1, 0) (0, 1) :=
    ((hf.of_le (by norm_num : (2 : ℕ∞ω) ≤ 3)).isSymmSndFDerivAt (by norm_num)).eq _ _
  have hs_121 : fderiv ℝ (fderiv ℝ (fderiv ℝ f)) (0, 0) (1, 0) (0, 1) (1, 0) =
      fderiv ℝ (fderiv ℝ (fderiv ℝ f)) (0, 0) (1, 0) (1, 0) (0, 1) :=
    fderiv_three_symm_23 hf _ _ _
  have hs_011 : fderiv ℝ (fderiv ℝ (fderiv ℝ f)) (0, 0) (0, 1) (1, 0) (1, 0) =
      fderiv ℝ (fderiv ℝ (fderiv ℝ f)) (0, 0) (1, 0) (1, 0) (0, 1) := by
    rw [fderiv_three_symm_12 hf, hs_121]
  have hs_010 : fderiv ℝ (fderiv ℝ (fderiv ℝ f)) (0, 0) (0, 1) (1, 0) (0, 1) =
      fderiv ℝ (fderiv ℝ (fderiv ℝ f)) (0, 0) (1, 0) (0, 1) (0, 1) :=
    fderiv_three_symm_12 hf _ _ _
  have hs_001 : fderiv ℝ (fderiv ℝ (fderiv ℝ f)) (0, 0) (0, 1) (0, 1) (1, 0) =
      fderiv ℝ (fderiv ℝ (fderiv ℝ f)) (0, 0) (1, 0) (0, 1) (0, 1) := by
    rw [fderiv_three_symm_23 hf, hs_010]
  have hterm₁ : ContDiffAt ℝ 2 (fun y ↦ fx (γ y) * deriv α y) 0 := hfxγ_cd.mul (hd_cd α hα)
  have hterm₂ : ContDiffAt ℝ 2 (fun y ↦ fy (γ y) * deriv β y) 0 := hfyγ_cd.mul (hd_cd β hβ)
  conv_lhs =>
    rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ', hcomp_eq.iteratedDeriv_eq 2,
      iteratedDeriv_fun_add hterm₁ hterm₂,
      iteratedDeriv_fun_mul hfxγ_cd (hd_cd α hα),
      iteratedDeriv_fun_mul hfyγ_cd (hd_cd β hβ)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  norm_num [Nat.choose]
  simp only [hγ0, hα1, hβ1, h2α, h2β, h3α, h3β]
  rw [show (fun y ↦ fx (γ y)) = fx ∘ γ from rfl, show (fun y ↦ fy (γ y)) = fy ∘ γ from rfl]
  rw [hd_val fx hfx_cd, hd_val fy hfy_cd, h2_val fx hfx_cd, h2_val fy hfy_cd]
  simp only [fx, fy, hfd_1, fderiv_dir_second_eq hf, hs1, hs_121, hs_001]
  ring

/-- Third-order diffusive identity `h₁₁₁ + 3 h₁₁₂ + 3 h₁₂₂ + h₂₂₂ = 0` at `λ = 0`. -/
lemma isDiffusive_thirdDeriv_sum_eq_zero {h : ℝ × ℝ × ℝ → ℝ} (hdiff : IsDiffusive h)
    (hh : ContDiffAt ℝ 3 h (0, 0, 0)) :
    let f : ℝ × ℝ → ℝ := fun q ↦ h (q.1, q.2, 0)
    fderiv ℝ (fderiv ℝ (fderiv ℝ f)) (0, 0) (1, 0) (1, 0) (1, 0) +
      3 * fderiv ℝ (fderiv ℝ (fderiv ℝ f)) (0, 0) (1, 0) (1, 0) (0, 1) +
      3 * fderiv ℝ (fderiv ℝ (fderiv ℝ f)) (0, 0) (1, 0) (0, 1) (0, 1) +
      fderiv ℝ (fderiv ℝ (fderiv ℝ f)) (0, 0) (0, 1) (0, 1) (0, 1) = 0 := by
  intro f
  have hf_cd : ContDiffAt ℝ 3 f (0, 0) :=
    hh.comp (0, 0) (f := fun q : ℝ × ℝ ↦ (q.1, q.2, (0 : ℝ)))
      (contDiffAt_fst.prodMk (contDiffAt_snd.prodMk contDiffAt_const))
  have hz : (fun y : ℝ ↦ f (y, y)) = 0 := funext fun y ↦ by simpa [f] using hdiff y 0
  have h1 : iteratedDeriv 3 (fun y : ℝ ↦ f (y, y)) 0 = 0 := by rw [hz]; simp
  have hcomp := iteratedDeriv_three_comp_prod hf_cd (α := id) (β := id)
    contDiffAt_id contDiffAt_id rfl rfl (c₁ := 1) (c₂ := 1) (a₂ := 0) (b₂ := 0) (a₃ := 0) (b₃ := 0)
    (by simp) (by simp) (by simp [iteratedDeriv_succ])
    (by simp [iteratedDeriv_succ])
    (by simp [iteratedDeriv_succ])
    (by simp [iteratedDeriv_succ])
  simp only [id_eq] at hcomp
  rw [h1] at hcomp; linarith

/-- Identification of second and third partial derivatives of `(u, v) ↦ h(u, v, 0)` with those
of `h`. -/
lemma fderiv_h_slice_eq {h : ℝ × ℝ × ℝ → ℝ} (hh : ContDiffAt ℝ 3 h (0, 0, 0)) :
    let f : ℝ × ℝ → ℝ := fun q ↦ h (q.1, q.2, 0)
    fderiv ℝ (fderiv ℝ f) (0, 0) (1, 0) (1, 0) =
      fderiv ℝ (fderiv ℝ h) (0, 0, 0) (1, 0, 0) (1, 0, 0) ∧
    fderiv ℝ (fderiv ℝ f) (0, 0) (1, 0) (0, 1) =
      fderiv ℝ (fderiv ℝ h) (0, 0, 0) (1, 0, 0) (0, 1, 0) ∧
    fderiv ℝ (fderiv ℝ f) (0, 0) (0, 1) (0, 1) =
      fderiv ℝ (fderiv ℝ h) (0, 0, 0) (0, 1, 0) (0, 1, 0) ∧
    fderiv ℝ (fderiv ℝ (fderiv ℝ f)) (0, 0) (1, 0) (1, 0) (1, 0) =
      fderiv ℝ (fderiv ℝ (fderiv ℝ h)) (0, 0, 0) (1, 0, 0) (1, 0, 0) (1, 0, 0) ∧
    fderiv ℝ (fderiv ℝ (fderiv ℝ f)) (0, 0) (1, 0) (0, 1) (0, 1) =
      fderiv ℝ (fderiv ℝ (fderiv ℝ h)) (0, 0, 0) (1, 0, 0) (0, 1, 0) (0, 1, 0) := by
  intro f
  let ι : ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).prod ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod 0)
  have hι0 : ι (0, 0) = (0, 0, 0) := rfl
  have hf_eq : f = h ∘ ι := rfl
  have hh2 := hh.of_le (by norm_num : (2 : ℕ∞ω) ≤ 3)
  have hd2 (u v : ℝ × ℝ) : fderiv ℝ (fderiv ℝ f) (0, 0) u v =
      fderiv ℝ (fderiv ℝ h) (0, 0, 0) (ι u) (ι v) := by
    have hι2 : fderiv ℝ (fderiv ℝ (⇑ι)) (0, 0) = 0 := by
      rw [show fderiv ℝ (⇑ι) = Function.const _ ι from funext fun _ ↦ ι.fderiv, fderiv_const]; rfl
    have hc := TauCeti.fderiv_fderiv_comp_apply (b := (0, 0))
      (by rwa [hι0]) ι.contDiff.contDiffAt u v
    rw [← hf_eq, hι2, hι0] at hc; simpa [ι.fderiv] using hc
  have hd3 (u v w : ℝ × ℝ) : fderiv ℝ (fderiv ℝ (fderiv ℝ f)) (0, 0) u v w =
      fderiv ℝ (fderiv ℝ (fderiv ℝ h)) (0, 0, 0) (ι u) (ι v) (ι w) := by
    have h2_ev : ∀ᶠ p in 𝓝 ((0 : ℝ), (0 : ℝ)), ContDiffAt ℝ 2 h (ι p) :=
      ι.continuous.continuousAt.tendsto.eventually
        (by rw [hι0]; exact hh2.eventually (by simp))
    have hev : (fun p : ℝ × ℝ ↦ fderiv ℝ (fderiv ℝ f) p v w) =ᶠ[𝓝 ((0 : ℝ), (0 : ℝ))]
        fun p : ℝ × ℝ ↦ fderiv ℝ (fderiv ℝ h) (ι p) (ι v) (ι w) :=
      h2_ev.mono fun p hp ↦ by
        have hι2 : fderiv ℝ (fderiv ℝ (⇑ι)) p = 0 := by
          rw [show fderiv ℝ (⇑ι) = Function.const _ ι from funext fun _ ↦ ι.fderiv, fderiv_const]
          rfl
        have hc := TauCeti.fderiv_fderiv_comp_apply (b := p) hp ι.contDiff.contDiffAt v w
        rw [← hf_eq, hι2] at hc; simpa [ι.fderiv] using hc
    have hl : fderiv ℝ (fun p ↦ fderiv ℝ (fderiv ℝ f) p v w) (0, 0) u =
        fderiv ℝ (fderiv ℝ (fderiv ℝ f)) (0, 0) u v w := by
      have hff : ContDiffAt ℝ 3 f (0, 0) :=
        (show ContDiffAt ℝ 3 h (ι (0, 0)) from by rw [hι0]; exact hh).comp (0, 0)
          ι.contDiff.contDiffAt
      have hd := (((hff.fderiv_right (m := 2) (by norm_num)).hasFDerivAt_fderiv
        (by norm_num)).clm_apply (hasFDerivAt_const v (0, 0))).clm_apply
          (hasFDerivAt_const w (0, 0))
      simpa using DFunLike.congr_fun hd.fderiv u
    have hr : fderiv ℝ (fun p ↦ fderiv ℝ (fderiv ℝ h) (ι p) (ι v) (ι w)) (0, 0) u =
        fderiv ℝ (fderiv ℝ (fderiv ℝ h)) (0, 0, 0) (ι u) (ι v) (ι w) := by
      have hh3 : ContDiffAt ℝ 2 (fderiv ℝ h) (0, 0, 0) := hh.fderiv_right (m := 2) (by norm_num)
      have hfd : HasFDerivAt (fderiv ℝ (fderiv ℝ h))
          (fderiv ℝ (fderiv ℝ (fderiv ℝ h)) (0, 0, 0)) (ι (0, 0)) := by
        rw [hι0]; exact hh3.hasFDerivAt_fderiv (by norm_num)
      have hd := ((hfd.comp ((0 : ℝ), (0 : ℝ)) ι.hasFDerivAt).clm_apply
        (hasFDerivAt_const (ι v) ((0 : ℝ), (0 : ℝ)))).clm_apply
          (hasFDerivAt_const (ι w) ((0 : ℝ), (0 : ℝ)))
      simpa using DFunLike.congr_fun hd.fderiv u
    rw [← hl, hev.fderiv_eq, hr]
  exact ⟨hd2 (1, 0) (1, 0), hd2 (1, 0) (0, 1), hd2 (0, 1) (0, 1),
    hd3 (1, 0) (1, 0) (1, 0), hd3 (1, 0) (0, 1) (0, 1)⟩

/-- Implicit synchronized scalar tail solver for `g(s, λ) + c h(s, b_c(λ), λ) = 0` when
`g_x + c h₁ ≠ 0`. -/
lemma exists_sync_scalar_tail {g : ℝ × ℝ → ℝ} {h : ℝ × ℝ × ℝ → ℝ} {b_c : ℝ → ℝ}
    {k : ℕ} (hk : 1 ≤ k) (c : ℝ) (hdiff : IsDiffusive h)
    (hg : ContDiffAt ℝ k g (0, 0)) (hh : ContDiffAt ℝ k h (0, 0, 0))
    (hg0 : ∀ᶠ p in 𝓝 (0 : ℝ), g (0, p) = 0) (hbc_cd : ContDiffAt ℝ k b_c 0) (hbc0 : b_c 0 = 0)
    (hne : fderiv ℝ g (0, 0) (1, 0) + c * fderiv ℝ h (0, 0, 0) (1, 0, 0) ≠ 0) :
    ∃ s : ℝ → ℝ, ContDiffAt ℝ k s 0 ∧ s 0 = 0 ∧
      deriv s 0 =
        (c * fderiv ℝ h (0, 0, 0) (1, 0, 0) /
          (fderiv ℝ g (0, 0) (1, 0) + c * fderiv ℝ h (0, 0, 0) (1, 0, 0))) * deriv b_c 0 ∧
      (∀ᶠ lam in 𝓝 (0 : ℝ), g (s lam, lam) + c * h (s lam, b_c lam, lam) = 0) ∧
      (∀ᶠ q : ℝ × ℝ in 𝓝 (0, 0), g (q.2, q.1) + c * h (q.2, b_c q.1, q.1) = 0 ↔ q.2 = s q.1) := by
  have hk0 : ((k : ℕ) : ℕ∞ω) ≠ 0 := (one_pos.trans_le (by exact_mod_cast hk : (1 : ℕ∞ω) ≤ k)).ne'
  let Φ : ℝ × ℝ → ℝ := fun q ↦ g (q.2, q.1) + c * h (q.2, b_c q.1, q.1)
  have hΦ_cd : ContDiffAt ℝ k Φ (0, 0) :=
    (hg.comp (0, 0) (contDiffAt_snd.prodMk contDiffAt_fst)).add
      (contDiffAt_const.mul ((by simpa [hbc0] using hh : ContDiffAt ℝ k h (0, b_c 0, 0)).comp
        (0, 0) (contDiffAt_snd.prodMk ((hbc_cd.comp (0, 0) contDiffAt_fst).prodMk
          contDiffAt_fst))))
  have hΦ0 : Φ (0, 0) = 0 := by simp [Φ, hbc0, hg0.self_of_nhds, hdiff 0 0]
  have hΦ_y : fderiv ℝ Φ (0, 0) (0, 1) =
      fderiv ℝ g (0, 0) (1, 0) + c * fderiv ℝ h (0, 0, 0) (1, 0, 0) := by
    have hfd := (hΦ_cd.differentiableAt hk0).hasFDerivAt.comp_hasDerivAt 0
      (f := fun y : ℝ ↦ ((0 : ℝ), y))
      ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk (hasDerivAt_id' (0 : ℝ)))
    have hg_d := (hg.differentiableAt hk0).hasFDerivAt.comp_hasDerivAt 0
      (f := fun u : ℝ ↦ (u, (0 : ℝ)))
      ((hasDerivAt_id' (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) (0 : ℝ)))
    have hh_d0 : HasFDerivAt h (fderiv ℝ h (0, 0, 0)) (0, b_c 0, 0) := by
      rw [hbc0]; exact (hh.differentiableAt hk0).hasFDerivAt
    have hh_d := (hh_d0.comp_hasDerivAt 0 (f := fun u : ℝ ↦ (u, b_c 0, (0 : ℝ)))
      ((hasDerivAt_id' (0 : ℝ)).prodMk ((hasDerivAt_const (0 : ℝ) (b_c 0)).prodMk
        (hasDerivAt_const (0 : ℝ) (0 : ℝ))))).const_mul c
    exact hfd.unique ((hg_d.fun_add hh_d).congr_deriv (by simp))
  have hB := clm_inr_isInvertible_of_ne_zero (hΦ_y.symm ▸ hne)
  let s := hΦ_cd.implicitFunction hk0 hB
  have hs_cd := hΦ_cd.contDiffAt_implicitFunction hk0 hB
  have hs0 : s 0 = 0 := hΦ_cd.implicitFunction_apply_self hk0 hB
  have hs_ev : ∀ᶠ lam in 𝓝 (0 : ℝ), Φ (lam, s lam) = 0 := by
    simpa [s, hΦ0] using hΦ_cd.eventually_apply_implicitFunction hk0 hB
  have hs_der : deriv s 0 =
      (c * fderiv ℝ h (0, 0, 0) (1, 0, 0) /
        (fderiv ℝ g (0, 0) (1, 0) + c * fderiv ℝ h (0, 0, 0) (1, 0, 0))) * deriv b_c 0 := by
    have hh_d := hh.differentiableAt hk0
    have hdiff_2 : fderiv ℝ h (0, 0, 0) (0, 1, 0) = -fderiv ℝ h (0, 0, 0) (1, 0, 0) :=
      eq_neg_of_add_eq_zero_right (isDiffusive_deriv_add_eq_zero hdiff hh_d)
    have hh_lam : fderiv ℝ h (0, 0, 0) (0, 0, 1) = 0 :=
      (hh_d.hasFDerivAt.comp_hasDerivAt 0 ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk
        ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk (hasDerivAt_id (0 : ℝ))))).unique
        ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq
          (Eventually.of_forall fun p ↦ hdiff 0 p))
    have hg_lam : fderiv ℝ g (0, 0) (0, 1) = 0 :=
      ((hg.differentiableAt hk0).hasFDerivAt.comp_hasDerivAt 0
        ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk (hasDerivAt_id (0 : ℝ)))).unique
        ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hg0)
    have hΦ_lam : fderiv ℝ Φ (0, 0) (1, 0) =
        -(c * fderiv ℝ h (0, 0, 0) (1, 0, 0) * deriv b_c 0) := by
      have hfd := (hΦ_cd.differentiableAt hk0).hasFDerivAt.comp_hasDerivAt 0
        (f := fun lam : ℝ ↦ (lam, (0 : ℝ)))
        ((hasDerivAt_id' (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) (0 : ℝ)))
      have hg_d := ((hg.differentiableAt hk0).hasFDerivAt.comp_hasDerivAt 0
        (f := fun lam : ℝ ↦ ((0 : ℝ), lam))
        ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk (hasDerivAt_id' (0 : ℝ)))).congr_deriv
          (by simpa using hg_lam)
      have hh_d0 : HasFDerivAt h (fderiv ℝ h (0, 0, 0)) (0, b_c 0, 0) := by
        rw [hbc0]; exact hh_d.hasFDerivAt
      have hh_d' := (hh_d0.comp_hasDerivAt 0 (f := fun lam : ℝ ↦ ((0 : ℝ), b_c lam, lam))
        ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk
          ((hbc_cd.differentiableAt hk0).hasDerivAt.prodMk (hasDerivAt_id' (0 : ℝ))))).const_mul c
      rw [hfd.unique (hg_d.fun_add hh_d'),
        show ((0 : ℝ), deriv b_c 0, (1 : ℝ)) = deriv b_c 0 • (0, 1, 0) + (0, 0, (1 : ℝ)) by
          ext <;> simp, map_add, map_smul, smul_eq_mul, hdiff_2, hh_lam]
      ring
    have hs_d : HasDerivAt (fun lam ↦ Φ (lam, s lam)) 0 0 :=
      (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hs_ev
    have hΦ_d0 : HasFDerivAt Φ (fderiv ℝ Φ (0, 0)) (0, s 0) := by
      rw [hs0]; exact (hΦ_cd.differentiableAt hk0).hasFDerivAt
    have hs_comp := (hΦ_d0.comp_hasDerivAt 0 (f := fun lam : ℝ ↦ (lam, s lam))
      ((hasDerivAt_id' (0 : ℝ)).prodMk (hs_cd.differentiableAt hk0).hasDerivAt)).unique hs_d
    rw [show ((1 : ℝ), deriv s 0) = (1, 0) + deriv s 0 • (0, (1 : ℝ)) by ext <;> simp,
      map_add, map_smul, smul_eq_mul, hΦ_lam, hΦ_y] at hs_comp
    field_simp [hne]; linarith
  refine ⟨s, hs_cd, hs0, hs_der, hs_ev,
    (hΦ_cd.eventually_apply_eq_iff_implicitFunction hk0 hB).mono fun q hq ↦ ?_⟩
  rw [hΦ0] at hq
  exact hq.trans eq_comm

/-- Transcritical branch solver for the 2-variable core system `g(u, λ) + h(u, w, λ) = 0`,
`g(w, λ) + 2 h(w, u, λ) = 0` shared by `fig6W1` and the `S₃`-symmetric branches of `net6W1`. -/
lemma exists_twoCell_core_branches {k : ℕ} (hk : 1 ≤ k)
    {g : ℝ × ℝ → ℝ} {h : ℝ × ℝ × ℝ → ℝ} (hdiff : IsDiffusive h)
    (hg : ContDiffAt ℝ ((k + 1 : ℕ) : ℕ∞ω) g (0, 0))
    (hh : ContDiffAt ℝ ((k + 1 : ℕ) : ℕ∞ω) h (0, 0, 0))
    (hg0 : ∀ᶠ p in 𝓝 (0 : ℝ), g (0, p) = 0)
    (hcond : deriv (fun x ↦ g (x, 0)) 0 + 3 * deriv (fun u ↦ h (u, 0, 0)) 0 = 0)
    (hh1 : deriv (fun u ↦ h (u, 0, 0)) 0 ≠ 0)
    (hxx : iteratedDeriv 2 (fun x ↦ g (x, 0)) 0 +
      3 * iteratedDeriv 2 (fun u ↦ h (u, 0, 0)) 0 ≠ 0)
    (hxlam : deriv (fun p ↦ deriv (fun x ↦ g (x, p)) 0) 0 +
      3 * deriv (fun p ↦ deriv (fun u ↦ h (u, 0, p)) 0) 0 ≠ 0) :
    ∃ (δ : ℝ) (b_u b_w : ℝ → ℝ), 0 < δ ∧
      ContDiffOn ℝ k b_u (Set.Ioo (-δ) δ) ∧ ContDiffOn ℝ k b_w (Set.Ioo (-δ) δ) ∧
      b_u 0 = 0 ∧ b_w 0 = 0 ∧
      deriv b_u 0 =
        2 * (deriv (fun p ↦ deriv (fun x ↦ g (x, p)) 0) 0 +
          3 * deriv (fun p ↦ deriv (fun u ↦ h (u, 0, p)) 0) 0) /
        (iteratedDeriv 2 (fun x ↦ g (x, 0)) 0 + 3 * iteratedDeriv 2 (fun u ↦ h (u, 0, 0)) 0) ∧
      deriv b_w 0 = -2 * deriv b_u 0 ∧ deriv b_u 0 ≠ 0 ∧ deriv b_w 0 ≠ 0 ∧
      (∀ p ∈ Set.Ioo (-δ) δ, p ≠ 0 → b_u p ≠ 0 ∧ b_w p ≠ 0 ∧ b_u p ≠ b_w p) ∧
      (∀ p ∈ Set.Ioo (-δ) δ, g (0, p) = 0) ∧
      (∀ p ∈ Set.Ioo (-δ) δ,
        g (b_u p, p) + h (b_u p, b_w p, p) = 0 ∧
        g (b_w p, p) + 2 * h (b_w p, b_u p, p) = 0) := by
  have hk1 : (1 : ℕ∞ω) ≤ ((k + 1 : ℕ) : ℕ∞ω) := by norm_cast; omega
  have hle2 : (2 : ℕ∞ω) ≤ ((k + 1 : ℕ) : ℕ∞ω) := by norm_cast; omega
  have hk1_ne : ((k + 1 : ℕ) : ℕ∞ω) ≠ 0 := by norm_cast
  obtain ⟨Ug, hUg_o, h0Ug, hUg_cd⟩ := hg.contDiffOn' le_rfl (by simp)
  obtain ⟨Uh, hUh_o, h0Uh, hUh_cd⟩ := hh.contDiffOn' le_rfl (by simp)
  replace hUg_cd : ContDiffOn ℝ ((k + 1 : ℕ) : ℕ∞ω) g Ug := by simpa using hUg_cd
  replace hUh_cd : ContDiffOn ℝ ((k + 1 : ℕ) : ℕ∞ω) h Uh := by simpa using hUh_cd
  obtain ⟨r₀, hr₀, hr₀_g0⟩ := Metric.eventually_nhds_iff.mp hg0
  have hg_d := (hg.of_le hk1).differentiableAt one_ne_zero
  have hh_d := (hh.of_le hk1).differentiableAt one_ne_zero
  have hgx_eq : fderiv ℝ g (0, 0) (1, 0) = deriv (fun x ↦ g (x, 0)) 0 :=
    (deriv_g_eq_fderiv hg_d).symm
  have hh1_eq : fderiv ℝ h (0, 0, 0) (1, 0, 0) = deriv (fun u ↦ h (u, 0, 0)) 0 :=
    (deriv_h_eq_fderiv hh_d).symm
  have hh2_eq : fderiv ℝ h (0, 0, 0) (0, 1, 0) = -fderiv ℝ h (0, 0, 0) (1, 0, 0) :=
    eq_neg_of_add_eq_zero_right (isDiffusive_deriv_add_eq_zero hdiff hh_d)
  let G : (ℝ × ℝ) × ℝ → ℝ := fun q ↦ g (q.2, q.1.2) + 2 * h (q.2, q.1.1, q.1.2)
  let U_G : Set ((ℝ × ℝ) × ℝ) := ((fun q : (ℝ × ℝ) × ℝ ↦ (q.2, q.1.2)) ⁻¹' Ug) ∩
    ((fun q : (ℝ × ℝ) × ℝ ↦ (q.2, q.1.1, q.1.2)) ⁻¹' Uh)
  have hUG_o : IsOpen U_G := (hUg_o.preimage (continuous_snd.prodMk (continuous_snd.comp
    continuous_fst))).inter (hUh_o.preimage (continuous_snd.prodMk
      ((continuous_fst.comp continuous_fst).prodMk (continuous_snd.comp continuous_fst))))
  have h0UG : ((0, 0), (0 : ℝ)) ∈ U_G := ⟨h0Ug, h0Uh⟩
  have hG_cd : ContDiffAt ℝ ((k + 1 : ℕ) : ℕ∞ω) G ((0, 0), 0) :=
    ((hUg_cd.comp (s := U_G) (contDiff_snd.prodMk (contDiff_snd.comp contDiff_fst)).contDiffOn
      fun _ hq ↦ hq.1).add (contDiffOn_const.mul (hUh_cd.comp (s := U_G)
        (contDiff_snd.prodMk ((contDiff_fst.comp contDiff_fst).prodMk
          (contDiff_snd.comp contDiff_fst))).contDiffOn fun _ hq ↦ hq.2))).contDiffAt
            (hUG_o.mem_nhds h0UG)
  have hG0 : G ((0, 0), 0) = 0 := by simp [G, hr₀_g0 (Metric.mem_ball_self hr₀), hdiff 0 0]
  have hG_w : fderiv ℝ G ((0, 0), 0) ((0, 0), 1) = -deriv (fun u ↦ h (u, 0, 0)) 0 := by
    have hd := (hG_cd.differentiableAt hk1_ne).hasFDerivAt.comp_hasDerivAt 0
      ((hasDerivAt_const (0 : ℝ) ((0 : ℝ), (0 : ℝ))).prodMk (hasDerivAt_id (0 : ℝ)))
    have h1 := ((hg_d.hasFDerivAt.comp_hasDerivAt 0 (f := fun x : ℝ ↦ (x, (0 : ℝ)))
      ((hasDerivAt_id' (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) (0 : ℝ)))).fun_add
      ((hh_d.hasFDerivAt.comp_hasDerivAt 0 (f := fun u : ℝ ↦ (u, (0 : ℝ), (0 : ℝ)))
        ((hasDerivAt_id' (0 : ℝ)).prodMk ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk
          (hasDerivAt_const (0 : ℝ) (0 : ℝ))))).const_mul 2)).congr_deriv
            (show fderiv ℝ g (0, 0) (1, 0) + 2 * fderiv ℝ h (0, 0, 0) (1, 0, 0) =
              -deriv (fun u ↦ h (u, 0, 0)) 0 by rw [hgx_eq, hh1_eq]; linarith)
    exact hd.unique h1
  have hG_inr : (fderiv ℝ G ((0, 0), 0) ∘L ContinuousLinearMap.inr ℝ (ℝ × ℝ) ℝ) 1 =
      -deriv (fun u ↦ h (u, 0, 0)) 0 := by
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply]
    exact hG_w
  have hBG : (fderiv ℝ G ((0, 0), 0) ∘L ContinuousLinearMap.inr ℝ (ℝ × ℝ) ℝ).IsInvertible :=
    ⟨Units.mk0 _ (hG_inr.symm ▸ neg_ne_zero.mpr hh1) • ContinuousLinearEquiv.refl ℝ ℝ,
      ContinuousLinearMap.ext_ring (mul_one _)⟩
  let w := hG_cd.implicitFunction hk1_ne hBG
  have hw_cd : ContDiffAt ℝ ((k + 1 : ℕ) : ℕ∞ω) w (0, 0) :=
    hG_cd.contDiffAt_implicitFunction hk1_ne hBG
  have hw0 : w (0, 0) = 0 := hG_cd.implicitFunction_apply_self hk1_ne hBG
  have hw_ev : ∀ᶠ q : ℝ × ℝ in 𝓝 (0, 0), g (w q, q.2) + 2 * h (w q, q.1, q.2) = 0 := by
    simpa [w, G, hG0] using hG_cd.eventually_apply_implicitFunction hk1_ne hBG
  have hw_iff := hG_cd.eventually_apply_eq_iff_implicitFunction hk1_ne hBG
  have hw_lam_zero : ∀ᶠ p : ℝ in 𝓝 0, w (0, p) = 0 := by
    filter_upwards [((continuous_const.prodMk continuous_id).prodMk
      continuous_const).continuousAt.tendsto.eventually hw_iff, hg0] with p hp hgp
    have hzero : G ((0, p), 0) = G ((0, 0), 0) := by simp [G, hG0, hgp, hdiff 0 p]
    simpa [w] using hp.mp hzero
  obtain ⟨r₁, hr₁, hr₁_w0⟩ := Metric.eventually_nhds_iff.mp hw_lam_zero
  have hw_u0 : fderiv ℝ w (0, 0) (1, 0) = -2 := by
    have hev : (fun u : ℝ ↦ g (w (u, 0), 0) + 2 * h (w (u, 0), u, 0)) =ᶠ[𝓝 0] 0 :=
      (continuousAt_id.prodMk continuousAt_const).tendsto.eventually hw_ev
    have hw_d : HasDerivAt (fun u : ℝ ↦ w (u, 0)) (fderiv ℝ w (0, 0) (1, 0)) 0 :=
      ((hw_cd.of_le hk1).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt 0
        (f := fun u : ℝ ↦ (u, (0 : ℝ)))
        ((hasDerivAt_id' (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) (0 : ℝ)))
    have hgd0 : HasFDerivAt g (fderiv ℝ g (0, 0)) (w (0, 0), 0) := by
      rw [hw0]; exact hg_d.hasFDerivAt
    have hhd0 : HasFDerivAt h (fderiv ℝ h (0, 0, 0)) (w (0, 0), 0, 0) := by
      rw [hw0]; exact hh_d.hasFDerivAt
    have hcomp : HasDerivAt (fun u : ℝ ↦ g (w (u, 0), 0) + 2 * h (w (u, 0), u, 0))
        (fderiv ℝ g (0, 0) (fderiv ℝ w (0, 0) (1, 0), 0) +
          2 * fderiv ℝ h (0, 0, 0) (fderiv ℝ w (0, 0) (1, 0), 1, 0)) 0 :=
      (hgd0.comp_hasDerivAt 0 (f := fun u : ℝ ↦ (w (u, 0), (0 : ℝ)))
        (hw_d.prodMk (hasDerivAt_const (0 : ℝ) (0 : ℝ)))).fun_add
      ((hhd0.comp_hasDerivAt 0 (f := fun u : ℝ ↦ (w (u, 0), u, (0 : ℝ)))
        (hw_d.prodMk ((hasDerivAt_id' (0 : ℝ)).prodMk
          (hasDerivAt_const (0 : ℝ) (0 : ℝ))))).const_mul 2)
    have hcomp_eq := hcomp.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hev)
    rw [show (fderiv ℝ w (0, 0) (1, 0), (0 : ℝ)) = fderiv ℝ w (0, 0) (1, 0) • (1, 0) by
        ext <;> simp,
      show (fderiv ℝ w (0, 0) (1, 0), (1 : ℝ), (0 : ℝ)) =
        fderiv ℝ w (0, 0) (1, 0) • (1, 0, 0) + (0, 1, 0) by ext <;> simp,
      map_smul, map_add, map_smul, smul_eq_mul, smul_eq_mul, hh2_eq, hgx_eq, hh1_eq] at hcomp_eq
    have h_eq : deriv (fun u ↦ h (u, 0, 0)) 0 * (fderiv ℝ w (0, 0) (1, 0) + 2) = 0 := by
      linear_combination -hcomp_eq + hcond * fderiv ℝ w (0, 0) (1, 0)
    linarith [(mul_eq_zero.mp h_eq).resolve_left hh1]
  have hw_lam0 : fderiv ℝ w (0, 0) (0, 1) = 0 := by
    have hd := ((hw_cd.of_le hk1).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt 0
      ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk (hasDerivAt_id (0 : ℝ)))
    exact hd.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hw_lam_zero)
  let r_min := min r₀ r₁
  have hr_min : 0 < r_min := lt_min hr₀ hr₁
  let Φ : ℝ × ℝ → ℝ := fun q ↦ g (q.2, q.1) + h (q.2, w (q.2, q.1), q.1)
  obtain ⟨Uw, hUw_o, h0Uw, hUw_cd⟩ := hw_cd.contDiffOn' le_rfl (by simp)
  replace hUw_cd : ContDiffOn ℝ ((k + 1 : ℕ) : ℕ∞ω) w Uw := by simpa using hUw_cd
  let Ω : Set (ℝ × ℝ) := ((fun q : ℝ × ℝ ↦ (q.2, q.1)) ⁻¹' Ug) ∩
    (((fun q : ℝ × ℝ ↦ (q.2, q.1)) ⁻¹' Uw) ∩
      ((fun q : ℝ × ℝ ↦ (q.2, w (q.2, q.1), q.1)) ⁻¹' Uh)) ∩
    (Metric.ball (0 : ℝ) r_min ×ˢ Set.univ)
  have hΩ_o : IsOpen Ω := by
    have hw_cont : ContinuousOn (fun q : ℝ × ℝ ↦ (q.2, w (q.2, q.1), q.1))
        ((fun q : ℝ × ℝ ↦ (q.2, q.1)) ⁻¹' Uw) :=
      continuousOn_snd.prodMk ((hUw_cd.continuousOn.comp (continuous_snd.prodMk
        continuous_fst).continuousOn fun _ hq ↦ hq).prodMk continuousOn_fst)
    exact ((hUg_o.preimage (continuous_snd.prodMk continuous_fst)).inter
      (hw_cont.isOpen_inter_preimage (hUw_o.preimage (continuous_snd.prodMk continuous_fst))
        hUh_o)).inter ((Metric.isOpen_ball (x := (0 : ℝ)) (ε := r_min)).prod isOpen_univ)
  have h0Ω : ((0 : ℝ), (0 : ℝ)) ∈ Ω :=
    ⟨⟨h0Ug, ⟨h0Uw, by simpa [hw0] using h0Uh⟩⟩, ⟨Metric.mem_ball_self hr_min, Set.mem_univ _⟩⟩
  have hΦ_cd : ContDiffOn ℝ (((k : ℕ∞) + 1 : ℕ∞) : ℕ∞ω) Φ Ω := by
    simpa [Nat.cast_add, Nat.cast_one] using
      (hUg_cd.comp (s := Ω) (contDiff_snd.prodMk contDiff_fst).contDiffOn
        fun _ hq ↦ hq.1.1).add
        (hUh_cd.comp (s := Ω) (contDiffOn_snd.prodMk ((hUw_cd.comp (s := Ω)
          (contDiff_snd.prodMk contDiff_fst).contDiffOn fun _ hq ↦ hq.1.2.1).prodMk
          contDiffOn_fst)) fun _ hq ↦ hq.1.2.2)
  have hΦ0 : ∀ p, (p, (0 : ℝ)) ∈ Ω → Φ (p, 0) = 0 := fun p hp ↦ by
    have hpr : dist p 0 < r_min := hp.2.1
    have hgp := hr₀_g0 (lt_of_lt_of_le hpr (min_le_left r₀ r₁))
    have hwp := hr₁_w0 (lt_of_lt_of_le hpr (min_le_right r₀ r₁))
    simp [Φ, hgp, hwp, hdiff 0 p]
  have hΦ_u0 : deriv (fun u ↦ Φ (0, u)) 0 = 0 := by
    have hw_d : HasDerivAt (fun u : ℝ ↦ w (u, 0)) (fderiv ℝ w (0, 0) (1, 0)) 0 :=
      ((hw_cd.of_le hk1).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt 0
        (f := fun u : ℝ ↦ (u, (0 : ℝ)))
        ((hasDerivAt_id' (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) (0 : ℝ)))
    have hh_d0 : HasFDerivAt h (fderiv ℝ h (0, 0, 0)) (0, w (0, 0), 0) := by
      rw [hw0]; exact hh_d.hasFDerivAt
    have hcomp : HasDerivAt (fun u ↦ Φ (0, u))
        (fderiv ℝ g (0, 0) (1, 0) + fderiv ℝ h (0, 0, 0) (1, fderiv ℝ w (0, 0) (1, 0), 0)) 0 :=
      (hg_d.hasFDerivAt.comp_hasDerivAt 0 (f := fun u : ℝ ↦ (u, (0 : ℝ)))
        ((hasDerivAt_id' (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) (0 : ℝ)))).fun_add
        (hh_d0.comp_hasDerivAt 0 ((hasDerivAt_id' (0 : ℝ)).prodMk
          (hw_d.prodMk (hasDerivAt_const (0 : ℝ) (0 : ℝ)))))
    rw [hcomp.deriv, hw_u0,
      show ((1 : ℝ), (-2 : ℝ), (0 : ℝ)) = (1, 0, 0) + (-2 : ℝ) • (0, 1, 0) by ext <;> simp,
      map_add, map_smul, smul_eq_mul, hh2_eq, hgx_eq, hh1_eq]
    linarith
  have hUg_n : ∀ᶠ p : ℝ in 𝓝 0, (0, p) ∈ Ug :=
    (hUg_o.preimage (continuous_const.prodMk continuous_id)).mem_nhds h0Ug
  have hUw_n : ∀ᶠ p : ℝ in 𝓝 0, (0, p) ∈ Uw :=
    (hUw_o.preimage (continuous_const.prodMk continuous_id)).mem_nhds h0Uw
  have hUh_n : ∀ᶠ p : ℝ in 𝓝 0, (0, 0, p) ∈ Uh :=
    (hUh_o.preimage (continuous_const.prodMk (continuous_const.prodMk continuous_id))).mem_nhds h0Uh
  have hΦ_ulam : deriv (fun p ↦ deriv (fun u ↦ Φ (p, u)) 0) 0 =
      3 * (deriv (fun p ↦ deriv (fun x ↦ g (x, p)) 0) 0 +
        3 * deriv (fun p ↦ deriv (fun u ↦ h (u, 0, p)) 0) 0) := by
    let gx : ℝ → ℝ := fun p ↦ fderiv ℝ g (0, p) (1, 0)
    let h1 : ℝ → ℝ := fun p ↦ fderiv ℝ h (0, 0, p) (1, 0, 0)
    let wu : ℝ → ℝ := fun p ↦ fderiv ℝ w (0, p) (1, 0)
    have hgx_cd : ContDiffAt ℝ 1 gx 0 :=
      (((hg.of_le hle2).fderiv_right (m := 1) (by norm_num)).comp (0 : ℝ)
        (f := fun p : ℝ ↦ ((0 : ℝ), p))
        ((contDiffAt_const (c := (0 : ℝ))).prodMk (contDiffAt_id (E := ℝ)))).clm_apply
        contDiffAt_const
    have hh1_cd : ContDiffAt ℝ 1 h1 0 :=
      (((hh.of_le hle2).fderiv_right (m := 1) (by norm_num)).comp (0 : ℝ)
        (f := fun p : ℝ ↦ ((0 : ℝ), (0 : ℝ), p))
        ((contDiffAt_const (c := (0 : ℝ))).prodMk
          ((contDiffAt_const (c := (0 : ℝ))).prodMk (contDiffAt_id (E := ℝ))))).clm_apply
        contDiffAt_const
    have hwu_cd : ContDiffAt ℝ 1 wu 0 :=
      (((hw_cd.of_le hle2).fderiv_right (m := 1) (by norm_num)).comp (0 : ℝ)
        (f := fun p : ℝ ↦ ((0 : ℝ), p))
        ((contDiffAt_const (c := (0 : ℝ))).prodMk (contDiffAt_id (E := ℝ)))).clm_apply
        contDiffAt_const
    have hgx_ev' : (fun p ↦ deriv (fun x ↦ g (x, p)) 0) =ᶠ[𝓝 0] gx := by
      filter_upwards [hUg_n] with p hp
      have hg_p := ((hUg_cd.contDiffAt (hUg_o.mem_nhds hp)).of_le hk1).differentiableAt one_ne_zero
      exact (hg_p.hasFDerivAt.comp_hasDerivAt 0 (f := fun x : ℝ ↦ (x, p))
        ((hasDerivAt_id' (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) p))).deriv
    have hh1_ev' : (fun p ↦ deriv (fun u ↦ h (u, 0, p)) 0) =ᶠ[𝓝 0] h1 := by
      filter_upwards [hUh_n] with p hp
      have hh_p := ((hUh_cd.contDiffAt (hUh_o.mem_nhds hp)).of_le hk1).differentiableAt one_ne_zero
      exact (hh_p.hasFDerivAt.comp_hasDerivAt 0 (f := fun u : ℝ ↦ (u, (0 : ℝ), p))
        ((hasDerivAt_id' (0 : ℝ)).prodMk ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk
          (hasDerivAt_const (0 : ℝ) p)))).deriv
    have hdiff_ev : ∀ᶠ p in 𝓝 (0 : ℝ), fderiv ℝ h (0, 0, p) (0, 1, 0) = -h1 p := by
      filter_upwards [hUh_n] with p hp
      have hh_p := ((hUh_cd.contDiffAt (hUh_o.mem_nhds hp)).of_le hk1).differentiableAt one_ne_zero
      have h0 := (hh_p.hasFDerivAt.comp_hasDerivAt 0 (f := fun z : ℝ ↦ (z, z, p))
        ((hasDerivAt_id' (0 : ℝ)).prodMk ((hasDerivAt_id' (0 : ℝ)).prodMk
          (hasDerivAt_const (0 : ℝ) p)))).unique
        ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq
          (Eventually.of_forall fun z ↦ hdiff z p))
      rw [show ((1 : ℝ), (1 : ℝ), (0 : ℝ)) = (1, 0, 0) + (0, 1, 0) by ext <;> simp, map_add] at h0
      exact eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact h0)
    have hwu_rel : ∀ᶠ p in 𝓝 (0 : ℝ), (gx p + 2 * h1 p) * wu p - 2 * h1 p = 0 := by
      have hev_u : ∀ᶠ p : ℝ in 𝓝 0, ∀ᶠ u : ℝ in 𝓝 0, g (w (u, p), p) + 2 * h (w (u, p), u, p) = 0 :=
        ((continuousAt_const.prodMk continuousAt_id : ContinuousAt (fun p : ℝ ↦ ((0 : ℝ), p)) 0
          ).eventually (eventually_eventually_nhds.mpr hw_ev)).mono fun p hp ↦
          (continuousAt_id.prodMk continuousAt_const).eventually hp
      filter_upwards [hUg_n, hUw_n, hUh_n, hw_lam_zero, hdiff_ev, hev_u] with
          p hgp hwp hhp hw0p hd2p hevp
      have hgd := ((hUg_cd.contDiffAt (hUg_o.mem_nhds hgp)).of_le hk1).differentiableAt one_ne_zero
      have hwd := ((hUw_cd.contDiffAt (hUw_o.mem_nhds hwp)).of_le hk1).differentiableAt one_ne_zero
      have hhd := ((hUh_cd.contDiffAt (hUh_o.mem_nhds hhp)).of_le hk1).differentiableAt one_ne_zero
      have hw_du : HasDerivAt (fun u : ℝ ↦ w (u, p)) (wu p) 0 :=
        hwd.hasFDerivAt.comp_hasDerivAt 0 (f := fun u : ℝ ↦ (u, p))
          ((hasDerivAt_id' (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) p))
      have hgd' : HasFDerivAt g (fderiv ℝ g (0, p)) (w (0, p), p) := by
        rw [hw0p]; exact hgd.hasFDerivAt
      have hhd' : HasFDerivAt h (fderiv ℝ h (0, 0, p)) (w (0, p), 0, p) := by
        rw [hw0p]; exact hhd.hasFDerivAt
      have h0 := ((hgd'.comp_hasDerivAt 0 (hw_du.prodMk (hasDerivAt_const (0 : ℝ) p))).fun_add
        ((hhd'.comp_hasDerivAt 0 (hw_du.prodMk ((hasDerivAt_id' (0 : ℝ)).prodMk
          (hasDerivAt_const (0 : ℝ) p)))).const_mul 2)).unique
        ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hevp)
      change fderiv ℝ g (0, p) (wu p, 0) + 2 * fderiv ℝ h (0, 0, p) (wu p, 1, 0) = 0 at h0
      rw [show (wu p, (0 : ℝ)) = wu p • (1, 0) by ext <;> simp,
        show (wu p, (1 : ℝ), (0 : ℝ)) = wu p • (1, 0, 0) + (0, 1, 0) by ext <;> simp,
        map_smul, map_add, map_smul, smul_eq_mul, smul_eq_mul, hd2p] at h0
      linarith
    have hΦ_ev : (fun p ↦ deriv (fun u ↦ Φ (p, u)) 0) =ᶠ[𝓝 0]
        fun p ↦ gx p + h1 p - h1 p * wu p := by
      filter_upwards [hUg_n, hUw_n, hUh_n, hw_lam_zero, hdiff_ev] with p hgp hwp hhp hw0p hd2p
      have hgd := ((hUg_cd.contDiffAt (hUg_o.mem_nhds hgp)).of_le hk1).differentiableAt one_ne_zero
      have hwd := ((hUw_cd.contDiffAt (hUw_o.mem_nhds hwp)).of_le hk1).differentiableAt one_ne_zero
      have hhd := ((hUh_cd.contDiffAt (hUh_o.mem_nhds hhp)).of_le hk1).differentiableAt one_ne_zero
      have hw_du : HasDerivAt (fun u : ℝ ↦ w (u, p)) (wu p) 0 :=
        hwd.hasFDerivAt.comp_hasDerivAt 0 (f := fun u : ℝ ↦ (u, p))
          ((hasDerivAt_id' (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) p))
      have hhd' : HasFDerivAt h (fderiv ℝ h (0, 0, p)) (0, w (0, p), p) := by
        rw [hw0p]; exact hhd.hasFDerivAt
      have hc : HasDerivAt (fun u ↦ Φ (p, u))
          (fderiv ℝ g (0, p) (1, 0) + fderiv ℝ h (0, 0, p) (1, wu p, 0)) 0 :=
        (hgd.hasFDerivAt.comp_hasDerivAt 0 (f := fun u : ℝ ↦ (u, p))
          ((hasDerivAt_id' (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) p))).fun_add
          (hhd'.comp_hasDerivAt 0
            ((hasDerivAt_id' (0 : ℝ)).prodMk (hw_du.prodMk (hasDerivAt_const (0 : ℝ) p))))
      rw [hc.deriv,
        show ((1 : ℝ), wu p, (0 : ℝ)) = (1, 0, 0) + wu p • (0, 1, 0) by ext <;> simp,
        map_add, map_smul, smul_eq_mul, hd2p]
      dsimp only [gx, h1]; ring
    have hgx_d := hgx_cd.differentiableAt one_ne_zero
    have hh1_d := hh1_cd.differentiableAt one_ne_zero
    have hwu_d := hwu_cd.differentiableAt one_ne_zero
    have hrel_d := (((hgx_d.hasDerivAt.fun_add (hh1_d.hasDerivAt.const_mul 2)).fun_mul
      hwu_d.hasDerivAt).fun_sub (hh1_d.hasDerivAt.const_mul 2)).unique
      ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hwu_rel)
    have hgx0' : gx 0 = -3 * h1 0 := by
      dsimp only [gx, h1]; rw [hgx_eq, hh1_eq]; linarith
    have hwu0 : wu 0 = -2 := hw_u0
    have hwu_der : h1 0 * deriv wu 0 = -2 * deriv gx 0 - 6 * deriv h1 0 := by
      rw [hgx0', hwu0] at hrel_d; linarith
    have hΦ_d := ((hgx_d.hasDerivAt.fun_add hh1_d.hasDerivAt).fun_sub
      (hh1_d.hasDerivAt.fun_mul hwu_d.hasDerivAt)).deriv
    rw [hΦ_ev.deriv_eq, hΦ_d, hgx_ev'.deriv_eq, hh1_ev'.deriv_eq, hwu0]
    linear_combination -hwu_der
  have hΦ_uu : deriv (deriv (fun u ↦ Φ (0, u))) 0 =
      -3 * (iteratedDeriv 2 (fun x ↦ g (x, 0)) 0 +
        3 * iteratedDeriv 2 (fun u ↦ h (u, 0, 0)) 0) := by
    let α : ℝ → ℝ := fun u ↦ w (u, 0)
    have hα_cd : ContDiffAt ℝ 2 α 0 :=
      (hw_cd.of_le hle2).comp (0 : ℝ) (f := fun u : ℝ ↦ (u, (0 : ℝ)))
        ((contDiffAt_id (E := ℝ)).prodMk (contDiffAt_const (c := (0 : ℝ))))
    have hα0 : α 0 = 0 := hw0
    have hα1 : deriv α 0 = -2 := by
      rw [← hw_u0]
      exact ((hw_cd.of_le hk1).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt 0
        (f := fun u : ℝ ↦ (u, (0 : ℝ)))
        ((hasDerivAt_id' (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) (0 : ℝ))) |>.deriv
    let fh : ℝ × ℝ → ℝ := fun q ↦ h (q.1, q.2, 0)
    have hfh_cd : ContDiffAt ℝ 2 fh (0, 0) := (hh.of_le hle2).comp (0, 0)
      (f := fun q : ℝ × ℝ ↦ (q.1, q.2, (0 : ℝ)))
      (contDiffAt_fst.prodMk (contDiffAt_snd.prodMk contDiffAt_const))
    have hfh_s := isDiffusive_sndDeriv_sum_eq_zero hdiff (hh.of_le hle2)
    have hfh_d (u v : ℝ × ℝ) : fderiv ℝ (fderiv ℝ fh) (0, 0) u v =
        fderiv ℝ (fderiv ℝ h) (0, 0, 0) (u.1, u.2, 0) (v.1, v.2, 0) := by
      let ι : ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ :=
        (ContinuousLinearMap.fst ℝ ℝ ℝ).prod ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod 0)
      have hι0 : ι (0, 0) = (0, 0, 0) := rfl
      have hι2 : fderiv ℝ (fderiv ℝ (⇑ι)) (0, 0) = 0 := by
        rw [show fderiv ℝ (⇑ι) = Function.const _ ι from funext fun _ ↦ ι.fderiv, fderiv_const]; rfl
      have hc := TauCeti.fderiv_fderiv_comp_apply (b := (0, 0))
        (by rw [hι0]; exact hh.of_le hle2) ι.contDiff.contDiffAt u v
      change fderiv ℝ (fderiv ℝ fh) (0, 0) u v = _
      rw [show h ∘ ι = fh from rfl, hι2, hι0] at hc; simpa [ι, ι.fderiv] using hc
    have hfh_1 (u : ℝ × ℝ) : fderiv ℝ fh (0, 0) u = fderiv ℝ h (0, 0, 0) (u.1, u.2, 0) := by
      let ι : ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ :=
        (ContinuousLinearMap.fst ℝ ℝ ℝ).prod ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod 0)
      have hι0 : ι (0, 0) = (0, 0, 0) := rfl
      have hh_d0 : HasFDerivAt h (fderiv ℝ h (0, 0, 0)) (ι (0, 0)) := by
        rw [hι0]; exact hh_d.hasFDerivAt
      exact DFunLike.congr_fun ((hh_d0.comp (0, 0) ι.hasFDerivAt).fderiv) u
    have hev_g : (fun u : ℝ ↦ g (α u, 0) + 2 * h (α u, u, 0)) =ᶠ[𝓝 0] 0 :=
      (continuousAt_id.prodMk continuousAt_const).tendsto.eventually hw_ev
    have hgα_cd : ContDiffAt ℝ 2 (fun u : ℝ ↦ g (α u, 0)) 0 :=
      (show ContDiffAt ℝ 2 g (α 0, 0) by rw [hα0]; exact hg.of_le hle2).comp (0 : ℝ)
        (f := fun u : ℝ ↦ (α u, (0 : ℝ)))
        (hα_cd.prodMk (contDiffAt_const (c := (0 : ℝ))))
    have hhα_cd : ContDiffAt ℝ 2 (fun u : ℝ ↦ h (α u, u, 0)) 0 :=
      (show ContDiffAt ℝ 2 fh (α 0, (0 : ℝ)) by rw [hα0]; exact hfh_cd).comp (0 : ℝ)
        (f := fun u : ℝ ↦ (α u, u))
        (hα_cd.prodMk (contDiffAt_id (E := ℝ)))
    have h2_G := iteratedDeriv_fun_add hgα_cd ((contDiffAt_const (c := (2 : ℝ))).mul hhα_cd)
    rw [iteratedDeriv_const_mul_field] at h2_G
    have h2_G0 : iteratedDeriv 2 (fun u ↦ g (α u, 0)) 0 +
        2 * iteratedDeriv 2 (fun u ↦ h (α u, u, 0)) 0 = 0 := by
      rw [← h2_G, hev_g.iteratedDeriv_eq 2]; simp
    have h_g_w := iteratedDeriv_two_comp_prod (hg.of_le hle2) hα_cd
      (contDiffAt_const (c := (0 : ℝ))) hα0 rfl
    have h_h_w := iteratedDeriv_two_comp_prod hfh_cd hα_cd (contDiffAt_id (E := ℝ)) hα0 rfl
    have h_u_h := iteratedDeriv_two_comp_prod hfh_cd (contDiffAt_id (E := ℝ)) hα_cd rfl hα0
    have hid1 : deriv (id : ℝ → ℝ) 0 = 1 := by simp
    have hid2 : iteratedDeriv 2 (id : ℝ → ℝ) 0 = 0 := by
      rw [iteratedDeriv_succ, iteratedDeriv_one, show deriv (id : ℝ → ℝ) = fun _ ↦ (1 : ℝ) from
        funext fun _ ↦ by simp, deriv_const]
    have hconst2 : iteratedDeriv 2 (fun _ : ℝ ↦ (0 : ℝ)) 0 = 0 := by simp
    simp only [hα1, hid1, hid2, hconst2, deriv_const', mul_zero, zero_mul, add_zero,
      zero_pow two_ne_zero, one_pow, one_mul, mul_one, hfh_d, hfh_1] at h_g_w h_h_w h_u_h
    change iteratedDeriv 2 (fun u ↦ h (α u, u, 0)) 0 = _ at h_h_w
    change iteratedDeriv 2 (fun u ↦ h (u, α u, 0)) 0 = _ at h_u_h
    have hg_xx_eq : iteratedDeriv 2 (fun x ↦ g (x, 0)) 0 =
        fderiv ℝ (fderiv ℝ g) (0, 0) (1, 0) (1, 0) :=
      iteratedDeriv_two_g_eq_fderiv (hg.of_le hle2)
    have hh_11_eq : iteratedDeriv 2 (fun u ↦ h (u, 0, 0)) 0 =
        fderiv ℝ (fderiv ℝ h) (0, 0, 0) (1, 0, 0) (1, 0, 0) :=
      iteratedDeriv_two_h_eq_fderiv (hh.of_le hle2)
    have hw2_eq : fderiv ℝ h (0, 0, 0) (1, 0, 0) * iteratedDeriv 2 α 0 =
        4 * fderiv ℝ (fderiv ℝ g) (0, 0) (1, 0) (1, 0) +
        6 * fderiv ℝ (fderiv ℝ h) (0, 0, 0) (1, 0, 0) (1, 0, 0) -
        12 * fderiv ℝ (fderiv ℝ h) (0, 0, 0) (1, 0, 0) (0, 1, 0) := by
      have hlin : fderiv ℝ g (0, 0) (1, 0) = -3 * fderiv ℝ h (0, 0, 0) (1, 0, 0) := by
        rw [hgx_eq, hh1_eq]; linarith
      rw [h_g_w, h_h_w, hlin] at h2_G0
      linear_combination -h2_G0 + 2 * hfh_s
    have h2_Phi : iteratedDeriv 2 (fun u ↦ Φ (0, u)) 0 =
        iteratedDeriv 2 (fun x ↦ g (x, 0)) 0 + iteratedDeriv 2 (fun u ↦ h (u, α u, 0)) 0 := by
      have hg0_cd := (hg.of_le hle2).comp (0 : ℝ) (f := fun u : ℝ ↦ (u, (0 : ℝ)))
        ((contDiffAt_id (E := ℝ)).prodMk (contDiffAt_const (c := (0 : ℝ))))
      have hh0_cd := (show ContDiffAt ℝ 2 fh (0, α 0) from by rw [hα0]; exact hfh_cd).comp
        (0 : ℝ) (f := fun u : ℝ ↦ (u, α u)) ((contDiffAt_id (E := ℝ)).prodMk hα_cd)
      rw [show (fun u ↦ Φ (0, u)) = fun u ↦ g (u, 0) + h (u, α u, 0) from rfl]
      exact iteratedDeriv_fun_add hg0_cd hh0_cd
    rw [← iteratedDeriv_one (f := fun u ↦ Φ (0, u)), ← iteratedDeriv_succ, h2_Phi, hg_xx_eq,
      h_u_h, hh2_eq, hh_11_eq]
    linear_combination -hw2_eq + 4 * hfh_s
  obtain ⟨ε, hε, η, hη, hsub_Ω, b_u, hb_u_cd, hb_u0, _, hb_u_ne, hb_u_eq, _,
      hb_u_deriv, hb_u_der_ne, _⟩ :=
    Bifurcation.exists_transcritical_branch hΩ_o h0Ω (Nat.cast_le.mpr hk) hΦ_cd hΦ0
      hΦ_u0 (by rw [hΦ_ulam]; exact mul_ne_zero three_ne_zero hxlam)
      (by rw [hΦ_uu]; exact mul_ne_zero (by norm_num) hxx)
  simp only [zero_sub, zero_add] at hsub_Ω hb_u_cd hb_u_ne hb_u_eq
  rw [hΦ_ulam, hΦ_uu] at hb_u_deriv
  have hb_u_deriv' : deriv b_u 0 =
      2 * (deriv (fun p ↦ deriv (fun x ↦ g (x, p)) 0) 0 +
        3 * deriv (fun p ↦ deriv (fun u ↦ h (u, 0, p)) 0) 0) /
      (iteratedDeriv 2 (fun x ↦ g (x, 0)) 0 + 3 * iteratedDeriv 2 (fun u ↦ h (u, 0, 0)) 0) := by
    rw [hb_u_deriv]; field_simp
  have hpre_w : (fun p : ℝ ↦ (b_u p, p)) ⁻¹' {q | g (w q, q.2) + 2 * h (w q, q.1, q.2) = 0} ∈
      𝓝 (0 : ℝ) :=
    ((hb_u_cd.continuousOn.continuousAt (isOpen_Ioo.mem_nhds ⟨neg_lt_zero.mpr hη, hη⟩)).prodMk
      continuousAt_id).tendsto.eventually (by simpa [hb_u0] using hw_ev)
  have hmem_Uw : (fun p : ℝ ↦ (b_u p, p)) ⁻¹' Uw ∈ 𝓝 (0 : ℝ) :=
    ((hb_u_cd.continuousOn.continuousAt (isOpen_Ioo.mem_nhds ⟨neg_lt_zero.mpr hη, hη⟩)).prodMk
      continuousAt_id).tendsto.eventually (by simpa [hb_u0] using hUw_o.mem_nhds h0Uw)
  obtain ⟨r₂, hr₂, hr₂_ball⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hpre_w hmem_Uw)
  let δ := min (min η r_min) r₂
  have hδ : 0 < δ := lt_min (lt_min hη hr_min) hr₂
  have hsub_η : Set.Ioo (-δ) δ ⊆ Set.Ioo (-η) η := fun p hp ↦
    ⟨by linarith [hp.1, min_le_left (min η r_min) r₂, min_le_left η r_min],
     by linarith [hp.2, min_le_left (min η r_min) r₂, min_le_left η r_min]⟩
  have hk_ne : ((k : ℕ) : ℕ∞ω) ≠ 0 := by norm_cast; omega
  have hle_k : ((k : ℕ) : ℕ∞ω) ≤ ((k + 1 : ℕ) : ℕ∞ω) := by norm_cast; omega
  let b_w : ℝ → ℝ := fun p ↦ w (b_u p, p)
  have hbw_cd : ContDiffOn ℝ k b_w (Set.Ioo (-δ) δ) :=
    (hUw_cd.of_le hle_k).comp ((hb_u_cd.mono hsub_η).prodMk contDiffOn_id)
      fun p hp ↦ (hr₂_ball (by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
        exact ⟨by linarith [hp.1, min_le_right (min η r_min) r₂],
               by linarith [hp.2, min_le_right (min η r_min) r₂]⟩)).2
  have hbw0 : b_w 0 = 0 := by simp [b_w, hb_u0, hw0]
  have hbw_deriv : deriv b_w 0 = -2 * deriv b_u 0 := by
    have hu_d := ((hb_u_cd.mono hsub_η).contDiffAt (isOpen_Ioo.mem_nhds
      ⟨neg_lt_zero.mpr hδ, hδ⟩)).differentiableAt hk_ne
    have hw_d' : HasFDerivAt w (fderiv ℝ w (0, 0)) (b_u 0, (0 : ℝ)) := by
      simpa [hb_u0] using (hw_cd.of_le hk1).differentiableAt one_ne_zero |>.hasFDerivAt
    have hd := hw_d'.comp_hasDerivAt 0 (f := fun p : ℝ ↦ (b_u p, p))
      (hu_d.hasDerivAt.prodMk (hasDerivAt_id' (0 : ℝ)))
    rw [show b_w = w ∘ fun p ↦ (b_u p, p) from rfl, hd.deriv,
      show (deriv b_u 0, (1 : ℝ)) = deriv b_u 0 • (1, 0) + (0, 1) by ext <;> simp,
      map_add, map_smul, smul_eq_mul, hw_u0, hw_lam0, add_zero]
    ring
  have hbw_der_ne : deriv b_w 0 ≠ 0 := by
    rw [hbw_deriv]; exact mul_ne_zero (by norm_num) hb_u_der_ne
  obtain ⟨r₃, hr₃, hr₃_ne⟩ := Metric.eventually_nhds_iff.mp <| by
    have hbw0_ev : ∀ᶠ p in 𝓝 (0 : ℝ), p ≠ 0 → b_w p ≠ 0 := by
      have hb2 := (hbw_cd.contDiffAt (isOpen_Ioo.mem_nhds
        ⟨neg_lt_zero.mpr hδ, hδ⟩)).differentiableAt hk_ne
      have hsl := (hasDerivAt_iff_tendsto_slope.mp hb2.hasDerivAt).eventually_ne hbw_der_ne
      rw [eventually_nhdsWithin_iff] at hsl
      exact hsl.mono fun p hp hne h0 ↦ hp hne (by simp [slope, hbw0, h0])
    have hdiff_ev' : ∀ᶠ p in 𝓝 (0 : ℝ), p ≠ 0 → b_u p ≠ b_w p := by
      have hb1 := ((hb_u_cd.mono hsub_η).contDiffAt (isOpen_Ioo.mem_nhds
        ⟨neg_lt_zero.mpr hδ, hδ⟩)).differentiableAt hk_ne
      have hb2 := (hbw_cd.contDiffAt (isOpen_Ioo.mem_nhds
        ⟨neg_lt_zero.mpr hδ, hδ⟩)).differentiableAt hk_ne
      have hd_ne : deriv (fun p ↦ b_u p - b_w p) 0 ≠ 0 := by
        rw [(hb1.hasDerivAt.fun_sub hb2.hasDerivAt).deriv, hbw_deriv]
        intro h0; exact hb_u_der_ne (by linarith)
      have hsl := (hasDerivAt_iff_tendsto_slope.mp
        (hb1.sub hb2).hasDerivAt).eventually_ne hd_ne
      rw [eventually_nhdsWithin_iff] at hsl
      exact hsl.mono fun p hp hne heq ↦ hp hne (by simp [slope, hb_u0, hbw0, heq])
    exact hbw0_ev.and hdiff_ev'
  let δ' := min δ r₃
  have hδ' : 0 < δ' := lt_min hδ hr₃
  have hsub_δ : Set.Ioo (-δ') δ' ⊆ Set.Ioo (-δ) δ := fun p hp ↦
    ⟨by linarith [hp.1, min_le_left δ r₃], by linarith [hp.2, min_le_left δ r₃]⟩
  refine ⟨δ', b_u, b_w, hδ', (hb_u_cd.mono hsub_η).mono hsub_δ, hbw_cd.mono hsub_δ, hb_u0, hbw0,
    hb_u_deriv', hbw_deriv, hb_u_der_ne, hbw_der_ne, fun p hp hne ↦ ?_, fun p hp ↦ ?_,
    fun p hp ↦ ⟨?_, ?_⟩⟩
  · have hbu_ne := hb_u_ne p (hsub_η (hsub_δ hp)) hne
    have hr3 := hr₃_ne (y := p) (by simpa [Real.dist_eq, abs_lt] using
      ⟨by linarith [hp.1, min_le_right δ r₃], by linarith [hp.2, min_le_right δ r₃]⟩)
    exact ⟨hbu_ne, hr3.1 hne, hr3.2 hne⟩
  · exact hr₀_g0 (y := p) (by simpa [Real.dist_eq, abs_lt] using
      ⟨by linarith [(hsub_δ hp).1, min_le_right η r_min, min_le_left (min η r_min) r₂,
          min_le_left r₀ r₁],
       by linarith [(hsub_δ hp).2, min_le_right η r_min, min_le_left (min η r_min) r₂,
          min_le_left r₀ r₁]⟩)
  · exact hb_u_eq p (hsub_η (hsub_δ hp))
  · exact (hr₂_ball (a := p) (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
      exact ⟨by linarith [(hsub_δ hp).1, min_le_right (min η r_min) r₂],
             by linarith [(hsub_δ hp).2, min_le_right (min η r_min) r₂]⟩)).1

end SharedCore

/-! ### 2. Figure 3 Trivial-Branch Linear Extension & All Three Branches (`L1956–1969`) -/

section Fig3Trivial

/-- Figure 3 (`L1956–1969`): even though `L_{N₂}^c ∉ Im(\underline{\overline{J}}_F^{N₂})`, the
trivial equilibrium branch `(0, 0, 0)` of `fig3W1` satisfies `b_c = 0` and extends via
`prop_extbif2_of_bc_eventually_zero` to the trivial branch `0` plus a `C¹` bifurcation branch
`(0, 0, 0, b₂(λ))` of `admissibleSystem (coalesceMatrix fig3W1 fig3W2) g h` with linear growth rate
`O(|λ|)` in every tail cell. -/
theorem exists_fig3_trivial_linear_branch {g : ℝ × ℝ → ℝ} {h : ℝ × ℝ × ℝ → ℝ}
    (hdiff : IsDiffusive h) (hg : ContDiffAt ℝ 2 g (0, 0)) (hh : ContDiffAt ℝ 2 h (0, 0, 0))
    (hg0 : ∀ᶠ p in 𝓝 (0 : ℝ), g (0, p) = 0)
    (hcond : deriv (fun x ↦ g (x, 0)) 0 + deriv (fun u ↦ h (u, 0, 0)) 0 = 0)
    (hh1 : deriv (fun u ↦ h (u, 0, 0)) 0 ≠ 0)
    (hxx : iteratedDeriv 2 (fun x ↦ g (x, 0)) 0 + iteratedDeriv 2 (fun u ↦ h (u, 0, 0)) 0 ≠ 0)
    (hxlam : deriv (fun p ↦ deriv (fun x ↦ g (x, p)) 0) 0 +
      deriv (fun p ↦ deriv (fun u ↦ h (u, 0, p)) 0) 0 ≠ 0) :
    ∃ (δ : ℝ) (b₂ : ℝ → Fin 2 → ℝ), 0 < δ ∧ ContDiffOn ℝ 1 b₂ (Set.Ioo (-δ) δ) ∧
      b₂ 0 = 0 ∧ deriv b₂ 0 ≠ 0 ∧ (∀ lam ∈ Set.Ioo (-δ) δ, lam ≠ 0 → b₂ lam ≠ 0) ∧
      IsEquilibriumBranch (admissibleSystem (coalesceMatrix fig3W1 fig3W2) g h)
        (Set.Ioo (-δ) δ) (fun _ ↦ 0) ∧
      IsBifurcationBranch (admissibleSystem (coalesceMatrix fig3W1 fig3W2) g h)
        (Set.Ioo (-δ) δ) (fun lam ↦ joinVec 0 0 (b₂ lam)) ∧
      ∀ d : Fin 2, ∃ c > (0 : ℝ),
        Tendsto (fun lam ↦ |b₂ lam d| / |lam|) (𝓝[Set.Ioo (-δ) δ \ {0}] 0) (𝓝 c) := by
  have hg_d := hg.differentiableAt (by norm_num)
  have hh_d := hh.differentiableAt (by norm_num)
  have hcond_f : fderiv ℝ g (0, 0) (1, 0) + 1 * fderiv ℝ h (0, 0, 0) (1, 0, 0) = 0 := by
    rw [one_mul, ← deriv_g_eq_fderiv hg_d, ← deriv_h_eq_fderiv hh_d]; exact hcond
  have hh1_f : fderiv ℝ h (0, 0, 0) (1, 0, 0) ≠ 0 := by
    rw [← deriv_h_eq_fderiv hh_d]; exact hh1
  have hmult : (dropFirstSubmatrix fig3W2.outLaplacian).charpoly.rootMultiplicity 1 = 1 := by
    have hcp : (dropFirstSubmatrix fig3W2.outLaplacian).charpoly = (X - C 1) * (X - C 4) := by
      rw [dropFirstSubmatrix_fig3W2_outLaplacian, Matrix.charpoly, Matrix.det_fin_two]
      simp only [Matrix.charmatrix_apply_eq,
        Matrix.charmatrix_apply_ne _ _ _ (by decide : (0 : Fin 2) ≠ 1),
        Matrix.charmatrix_apply_ne _ _ _ (by decide : (1 : Fin 2) ≠ 0),
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, map_neg, map_one, map_ofNat]
      ring
    rw [hcp, Polynomial.rootMultiplicity_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero 1)
      (Polynomial.X_sub_C_ne_zero 4)), Polynomial.rootMultiplicity_X_sub_C,
      Polynomial.rootMultiplicity_eq_zero (by norm_num [Polynomial.IsRoot])]
    norm_num
  have hxlam_f : fderiv ℝ (fderiv ℝ g) (0, 0) (1, 0) (0, 1) +
      1 * fderiv ℝ (fderiv ℝ h) (0, 0, 0) (1, 0, 0) (0, 0, 1) ≠ 0 := by
    rw [one_mul, fderiv_g_xlam_eq hg, fderiv_h_1lam_eq hh]; exact hxlam
  have hv_span : ∀ v : Fin 2 → ℝ, dropFirstSubmatrix fig3W2.outLaplacian *ᵥ v = (1 : ℝ) • v →
      v = v 0 • ![1, 1] := fun v hv ↦ by
    have h0 := congrFun hv 1
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      dropFirstSubmatrix_fig3W2_outLaplacian, Matrix.of_apply, Matrix.cons_val_one,
      Matrix.cons_val_zero, Pi.smul_apply, smul_eq_mul, one_mul] at h0
    ext i; fin_cases i <;> [simp; simpa using (by linarith : v 1 = v 0)]
  have hH_all : ∀ v : Fin 2 → ℝ, v ≠ 0 → dropFirstSubmatrix fig3W2.outLaplacian *ᵥ v = (1 : ℝ) • v →
      hessianQuadH fig3W2 g h v ∉ LinearMap.range (tailJacobianMatrix fig3W2 g h).toLin' := by
    intro v hv0 hv
    have hv_eq := hv_span v hv
    have hv0_ne : v 0 ≠ 0 := fun h0 ↦ hv0 (by rw [hv_eq, h0, zero_smul])
    rw [hv_eq, hessianQuadH_smul fig3W2 hg hh]
    intro hmem
    have hmem1 := (LinearMap.range (tailJacobianMatrix fig3W2 g h).toLin').smul_mem
      ((v 0 ^ 2)⁻¹) hmem
    rw [smul_smul, inv_mul_cancel₀ (pow_ne_zero 2 hv0_ne), one_smul] at hmem1
    exact (hessianQuadH_fig3W2 hdiff hg hh).2 (by simpa using hcond_f) hh1_f hxx
      (by simpa [tailJacobianMatrix_def] using hmem1)
  obtain ⟨Ug, hr0, hball_g0⟩ := Metric.eventually_nhds_iff.mp hg0
  have hb_eq_0 : IsEquilibriumBranch (admissibleSystem fig3W1 g h) (Set.Ioo (-Ug) Ug)
      (fun lam ↦ Fin.snoc (α := fun _ ↦ ℝ) 0 0) := by
    have hsnoc : Fin.snoc (α := fun _ ↦ ℝ) (0 : Fin 2 → ℝ) 0 = 0 := by
      ext i; fin_cases i <;> rfl
    refine ⟨.Ioo hr0, hsnoc, continuousOn_const, fun lam hlam ↦ ?_⟩
    have hg_lam : g (0, lam) = 0 :=
      hball_g0 (by rw [Real.dist_eq, sub_zero, abs_lt]; exact hlam)
    rw [admissibleSystem_fig3W1 g hdiff, hsnoc]
    ext i; fin_cases i <;> simp [hg_lam, hdiff 0 lam]
  obtain ⟨δ, hδ, b₂, hb₂_cd, hb0_eq, hb_bif, hb₂_ne, hb₂_der⟩ :=
    prop_extbif2_of_bc_eventually_zero fig3W1 isFFCN_fig3W2 hdiff hg hh hg0 hb_eq_0
      (Eventually.of_forall fun _ ↦ rfl) hcond_f hh1_f hmult hxlam_f hH_all
  let η := min Ug δ
  have hη : 0 < η := lt_min hr0 hδ
  have hinter : Set.Ioo (-Ug) Ug ∩ Set.Ioo (-δ) δ = Set.Ioo (-η) η := by
    ext p; simp only [η, Set.mem_inter_iff, Set.mem_Ioo, lt_min_iff, neg_lt]
    constructor <;> rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ <;>
      exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  have hsub_δ : Set.Ioo (-η) η ⊆ Set.Ioo (-δ) δ := fun p hp ↦
    ⟨by linarith [hp.1, min_le_right Ug δ], by linarith [hp.2, min_le_right Ug δ]⟩
  rw [hinter] at hb0_eq hb_bif
  have hb0_eq' : IsEquilibriumBranch (admissibleSystem (coalesceMatrix fig3W1 fig3W2) g h)
      (Set.Ioo (-η) η) (fun _ ↦ 0) := by
    simpa only [joinVec_zero] using hb0_eq
  have hb₂_0 : b₂ 0 = 0 := by
    ext j; have h0 := congrFun hb_bif.1.2.1 (Fin.natAdd 3 j)
    dsimp only at h0; rwa [joinVec_natAdd, Pi.zero_apply] at h0
  have hIoo_mem : Set.Ioo (-η) η ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (neg_lt_zero.mpr hη) hη
  have hb₂_cd' : ContDiffOn ℝ 1 b₂ (Set.Ioo (-η) η) := hb₂_cd.mono hsub_δ
  have hb₂_diff : DifferentiableAt ℝ b₂ 0 :=
    (hb₂_cd'.contDiffAt hIoo_mem).differentiableAt one_ne_zero
  have hb₂_eig : dropFirstSubmatrix fig3W2.outLaplacian *ᵥ deriv b₂ 0 = (1 : ℝ) • deriv b₂ 0 := by
    have hsol : ∀ᶠ lam in 𝓝 (0 : ℝ), tailSystem fig3W2 g h (0, b₂ lam, lam) = 0 := by
      filter_upwards [hIoo_mem] with lam hlam
      exact ((admissibleSystem_coalesce_eq_zero_iff_of_isFFCN fig3W1 isFFCN_fig3W2 g hdiff _ _ _
        lam).mp (hb_bif.1.2.2.2 lam hlam)).2
    have htail_diff : HasFDerivAt (tailSystem fig3W2 g h)
        (fderiv ℝ (tailSystem fig3W2 g h) (0, 0, 0)) (0, b₂ 0, 0) := by
      rw [hb₂_0]
      exact ((contDiffAt_tailSystem fig3W2 (fun _ ↦ hg) (fun _ ↦ hh)
        (fun _ _ ↦ hh)).differentiableAt (by norm_num)).hasFDerivAt
    have hcomp_d : HasDerivAt (fun lam : ℝ ↦ tailSystem fig3W2 g h (0, b₂ lam, lam))
        (fderiv ℝ (tailSystem fig3W2 g h) (0, 0, 0) (0, deriv b₂ 0, 1)) 0 := by
      simpa [Function.comp_def] using htail_diff.comp_hasDerivAt (0 : ℝ)
        ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk
          (hb₂_diff.hasDerivAt.prodMk (hasDerivAt_id' (0 : ℝ))))
    have hconst_d : HasDerivAt (fun lam : ℝ ↦ tailSystem fig3W2 g h (0, b₂ lam, lam))
        (0 : Fin 2 → ℝ) 0 :=
      (hasDerivAt_const (0 : ℝ) (0 : Fin 2 → ℝ)).congr_of_eventuallyEq hsol
    have hcomp := hcomp_d.unique hconst_d
    change fderiv ℝ (tailSystem fig3W2 g h) (0, 0, 0) (0, deriv b₂ 0, 1) = 0 at hcomp
    rw [fderiv_tailSystem_apply fig3W2 hdiff hg hh hg0 0 (deriv b₂ 0) 1, zero_mul, zero_smul,
      zero_add, ← tailJacobianMatrix_def, LinearMap.coe_toContinuousLinearMap',
      Matrix.toLin'_apply] at hcomp
    rw [tailJacobianMatrix_eq_smul fig3W2 hcond_f, Matrix.smul_mulVec,
      Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, smul_eq_zero] at hcomp
    exact sub_eq_zero.mp (hcomp.resolve_left hh1_f)
  have hder0_ne : deriv b₂ 0 0 ≠ 0 := fun h0 ↦
    hb₂_der (by rw [hv_span (deriv b₂ 0) hb₂_eig, h0, zero_smul])
  refine ⟨η, b₂, hη, hb₂_cd', hb₂_0, hb₂_der, fun lam hlam hne ↦ hb₂_ne lam (hsub_δ hlam) hne,
    hb0_eq', hb_bif, fun d ↦ ?_⟩
  have hder_d : deriv (fun lam ↦ b₂ lam d) 0 ≠ 0 := by
    have hcoord := congrFun (hv_span (deriv b₂ 0) hb₂_eig) d
    have hp := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ)
      d).hasFDerivAt.comp_hasDerivAt 0 hb₂_diff.hasDerivAt).deriv
    change deriv (fun lam ↦ b₂ lam d) 0 = deriv b₂ 0 d at hp
    rw [hp, hcoord]; fin_cases d <;> simpa using hder0_ne
  have ⟨hc_pos, hlim⟩ := linear_rate_of_deriv_ne_zero (D := Set.Ioo (-η) η)
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) d).differentiableAt.comp
      0 hb₂_diff)
    (congrFun hb₂_0 d) hder_d
  exact ⟨|deriv (fun lam ↦ b₂ lam d) 0|, hc_pos, hlim⟩

/-- Figure 3 (`L1968–1969`): combining the two fold extensions from `exists_fig3_fold_branches`
with the linear-rate extension of the trivial branch from `exists_fig3_trivial_linear_branch`,
any generic `N`-admissible diffusive system on `coalesceMatrix fig3W1 fig3W2` with `g_x + h₁ = 0`
admits three pairwise distinct bifurcation branches: two with `√|λ|` growth rate and one with `|λ|`
linear growth rate in cells `3` and `4` (`Fin.natAdd 3 d`). -/
theorem exists_fig3_all_three_bifurcation_branches {g : ℝ × ℝ → ℝ} {h : ℝ × ℝ × ℝ → ℝ}
    (hdiff : IsDiffusive h) (hg : ContDiffAt ℝ 3 g (0, 0)) (hh : ContDiffAt ℝ 3 h (0, 0, 0))
    (hg0 : ∀ᶠ p in 𝓝 (0 : ℝ), g (0, p) = 0)
    (hcond : deriv (fun x ↦ g (x, 0)) 0 + deriv (fun u ↦ h (u, 0, 0)) 0 = 0)
    (hh1 : deriv (fun u ↦ h (u, 0, 0)) 0 ≠ 0)
    (hxx : iteratedDeriv 2 (fun x ↦ g (x, 0)) 0 + iteratedDeriv 2 (fun u ↦ h (u, 0, 0)) 0 ≠ 0)
    (hxlam : deriv (fun p ↦ deriv (fun x ↦ g (x, p)) 0) 0 +
      deriv (fun p ↦ deriv (fun u ↦ h (u, 0, p)) 0) 0 ≠ 0) :
    ∃ (δ : ℝ) (D₃ : Set ℝ) (B₁ B₂ B₃ : ℝ → Fin 5 → ℝ),
      0 < δ ∧
      ((deriv (fun u ↦ h (u, 0, 0)) 0 *
          (deriv (fun p ↦ deriv (fun x ↦ g (x, p)) 0) 0 +
            deriv (fun p ↦ deriv (fun u ↦ h (u, 0, p)) 0) 0) < 0 ∧ D₃ = Set.Ico 0 δ) ∨
        (0 < deriv (fun u ↦ h (u, 0, 0)) 0 *
          (deriv (fun p ↦ deriv (fun x ↦ g (x, p)) 0) 0 +
            deriv (fun p ↦ deriv (fun u ↦ h (u, 0, p)) 0) 0) ∧ D₃ = Set.Ioc (-δ) 0)) ∧
      IsBifurcationBranch (admissibleSystem (coalesceMatrix fig3W1 fig3W2) g h) D₃ B₁ ∧
      IsBifurcationBranch (admissibleSystem (coalesceMatrix fig3W1 fig3W2) g h) D₃ B₂ ∧
      IsBifurcationBranch (admissibleSystem (coalesceMatrix fig3W1 fig3W2) g h) D₃ B₃ ∧
      (∀ lam ∈ D₃ \ {0}, B₁ lam ≠ B₂ lam ∧ B₁ lam ≠ B₃ lam ∧ B₂ lam ≠ B₃ lam) ∧
      (∀ d : Fin 2, ∃ c > (0 : ℝ),
        Tendsto (fun lam ↦ |B₁ lam (Fin.natAdd 3 d)| / Real.sqrt |lam|) (𝓝[D₃ \ {0}] 0) (𝓝 c) ∧
        Tendsto (fun lam ↦ |B₂ lam (Fin.natAdd 3 d)| / Real.sqrt |lam|) (𝓝[D₃ \ {0}] 0) (𝓝 c)) ∧
      (∀ d : Fin 2, ∃ c > (0 : ℝ),
        Tendsto (fun lam ↦ |B₃ lam (Fin.natAdd 3 d)| / |lam|) (𝓝[D₃ \ {0}] 0) (𝓝 c)) := by
  obtain ⟨δ₁, D₂, b, b₂₁, b₂₂, hδ₁, hb_cd, hb0, hb_der, hD₂_sign, hB₁, hB₂, hb_ne, hsqrt_rate⟩ :=
    exists_fig3_fold_branches hdiff hg hh hg0 hcond hh1 hxx hxlam
  obtain ⟨δ₂, b₂₃, hδ₂, _, _, _, hb₂₃_ne, _, hB₃, hlin_rate⟩ :=
    exists_fig3_trivial_linear_branch hdiff (hg.of_le (by norm_num)) (hh.of_le (by norm_num)) hg0
      hcond hh1 hxx hxlam
  have hb_ev_ne : ∀ᶠ lam in 𝓝 (0 : ℝ), lam ≠ 0 → b lam ≠ 0 := by
    have hb_diff := (hb_cd.contDiffAt (Ioo_mem_nhds (neg_lt_zero.mpr hδ₁) hδ₁)).differentiableAt
      (by norm_num)
    have hsl := (hasDerivAt_iff_tendsto_slope.mp hb_diff.hasDerivAt).eventually_ne hb_der
    rw [eventually_nhdsWithin_iff] at hsl
    exact hsl.mono fun lam hlam hne h0 ↦ hlam hne (by simp [slope, hb0, h0])
  obtain ⟨r, hr, hr_ball⟩ := Metric.eventually_nhds_iff.mp hb_ev_ne
  let δ := min (min δ₁ δ₂) r
  have hδ : 0 < δ := lt_min (lt_min hδ₁ hδ₂) hr
  have hδ₁' : δ ≤ δ₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hδ₂' : δ ≤ δ₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hδr : δ ≤ r := min_le_right _ _
  let D₃ : Set ℝ := if deriv (fun u ↦ h (u, 0, 0)) 0 *
      (deriv (fun p ↦ deriv (fun x ↦ g (x, p)) 0) 0 +
        deriv (fun p ↦ deriv (fun u ↦ h (u, 0, p)) 0) 0) < 0 then Set.Ico 0 δ else Set.Ioc (-δ) 0
  have hD₃_dom : IsBranchDomain D₃ := by
    dsimp only [D₃]; split_ifs <;> [exact .Ico hδ; exact .Ioc hδ]
  have hD₃_sub_D₂ : D₃ ⊆ D₂ := by
    rcases hD₂_sign with ⟨hs, rfl⟩ | ⟨hs, rfl⟩
    · simp only [D₃, hs, ↓reduceIte]; exact Ico_subset_Ico_right hδ₁'
    · have hnot : ¬ deriv (fun u ↦ h (u, 0, 0)) 0 *
          (deriv (fun p ↦ deriv (fun x ↦ g (x, p)) 0) 0 +
            deriv (fun p ↦ deriv (fun u ↦ h (u, 0, p)) 0) 0) < 0 := by linarith
      simp only [D₃, hnot, ↓reduceIte]; exact Ioc_subset_Ioc_left (neg_le_neg hδ₁')
  have hD₃_sub_Ioo : D₃ ⊆ Set.Ioo (-δ₂) δ₂ := fun lam hlam ↦ by
    dsimp only [D₃] at hlam
    split_ifs at hlam <;> exact ⟨by linarith [hlam.1], by linarith [hlam.2]⟩
  have hD₃_sub_r : ∀ lam ∈ D₃, lam ∈ Metric.ball (0 : ℝ) r := fun lam hlam ↦ by
    rw [Real.ball_eq_Ioo]; dsimp only [D₃] at hlam; split_ifs at hlam <;>
      exact ⟨by linarith [hlam.1], by linarith [hlam.2]⟩
  let B₁ : ℝ → Fin 5 → ℝ := fun lam ↦ joinVec ![0, b lam] (b lam) (b₂₁ lam)
  let B₂ : ℝ → Fin 5 → ℝ := fun lam ↦ joinVec ![0, b lam] (b lam) (b₂₂ lam)
  let B₃ : ℝ → Fin 5 → ℝ := fun lam ↦ joinVec 0 0 (b₂₃ lam)
  have hB₁' : IsBifurcationBranch (admissibleSystem (coalesceMatrix fig3W1 fig3W2) g h) D₃ B₁ :=
    ⟨⟨hD₃_dom, hB₁.1.2.1, hB₁.1.2.2.1.mono hD₃_sub_D₂,
      fun lam hl ↦ hB₁.1.2.2.2 lam (hD₃_sub_D₂ hl)⟩,
      frequently_ne_zero_nhdsWithin_of_isBranchDomain hD₃_dom fun lam hlam hne h0 ↦
        (hr_ball (hD₃_sub_r lam hlam) hne) (by
          have hc := congrFun h0 (Fin.castAdd 2 (Fin.last 2))
          dsimp only [B₁] at hc; rwa [joinVec_castAdd, Fin.snoc_last] at hc)⟩
  have hB₂' : IsBifurcationBranch (admissibleSystem (coalesceMatrix fig3W1 fig3W2) g h) D₃ B₂ :=
    ⟨⟨hD₃_dom, hB₂.1.2.1, hB₂.1.2.2.1.mono hD₃_sub_D₂,
      fun lam hl ↦ hB₂.1.2.2.2 lam (hD₃_sub_D₂ hl)⟩,
      frequently_ne_zero_nhdsWithin_of_isBranchDomain hD₃_dom fun lam hlam hne h0 ↦
        (hr_ball (hD₃_sub_r lam hlam) hne) (by
          have hc := congrFun h0 (Fin.castAdd 2 (Fin.last 2))
          dsimp only [B₂] at hc; rwa [joinVec_castAdd, Fin.snoc_last] at hc)⟩
  have hB₃' : IsBifurcationBranch (admissibleSystem (coalesceMatrix fig3W1 fig3W2) g h) D₃ B₃ :=
    ⟨⟨hD₃_dom, hB₃.1.2.1, hB₃.1.2.2.1.mono hD₃_sub_Ioo,
      fun lam hl ↦ hB₃.1.2.2.2 lam (hD₃_sub_Ioo hl)⟩,
      frequently_ne_zero_nhdsWithin_of_isBranchDomain hD₃_dom fun lam hlam hne h0 ↦
        hb₂₃_ne lam (hD₃_sub_Ioo hlam) hne (funext fun j : Fin 2 ↦ by
          have hc := congrFun h0 (Fin.natAdd (2 + 1) j)
          dsimp only [B₃] at hc; rwa [joinVec_natAdd, Pi.zero_apply] at hc)⟩
  refine ⟨δ, D₃, B₁, B₂, B₃, hδ, ?_, hB₁', hB₂', hB₃', fun lam ⟨hlam, hne⟩ ↦ ?_,
    fun d ↦ ?_, fun d ↦ ?_⟩
  · rcases hD₂_sign with ⟨hs, _⟩ | ⟨hs, _⟩
    · left; refine ⟨hs, ?_⟩; dsimp only [D₃]; simp [hs]
    · right; refine ⟨hs, ?_⟩; dsimp only [D₃]
      have hnot : ¬ deriv (fun u ↦ h (u, 0, 0)) 0 *
          (deriv (fun p ↦ deriv (fun x ↦ g (x, p)) 0) 0 +
            deriv (fun p ↦ deriv (fun u ↦ h (u, 0, p)) 0) 0) < 0 := by linarith
      simp [hnot]
  · refine ⟨fun h12 ↦ hb_ne lam ⟨hD₃_sub_D₂ hlam, hne⟩ (funext fun d : Fin 2 ↦ ?_),
      fun h13 ↦ hr_ball (hD₃_sub_r lam hlam) hne ?_,
      fun h23 ↦ hr_ball (hD₃_sub_r lam hlam) hne ?_⟩
    · simpa [B₁, B₂, joinVec_natAdd] using congrFun h12 (Fin.natAdd 3 d)
    · have hc := congrFun h13 (Fin.castAdd 2 (Fin.last 2))
      dsimp only [B₁, B₃] at hc
      rw [joinVec_castAdd, joinVec_castAdd, Fin.snoc_last, Fin.snoc_last] at hc
      exact hc
    · have hc := congrFun h23 (Fin.castAdd 2 (Fin.last 2))
      dsimp only [B₂, B₃] at hc
      rw [joinVec_castAdd, joinVec_castAdd, Fin.snoc_last, Fin.snoc_last] at hc
      exact hc
  · obtain ⟨c, hc_pos, hl₁, hl₂⟩ := hsqrt_rate d
    have hnh : 𝓝[D₃ \ {0}] (0 : ℝ) ≤ 𝓝[D₂ \ {0}] (0 : ℝ) :=
      nhdsWithin_mono 0 fun lam ⟨hl, hne⟩ ↦ ⟨hD₃_sub_D₂ hl, hne⟩
    refine ⟨c, hc_pos, ?_, ?_⟩
    · simpa [B₁, joinVec_natAdd] using hl₁.mono_left hnh
    · simpa [B₂, joinVec_natAdd] using hl₂.mono_left hnh
  · obtain ⟨c, hc_pos, hl⟩ := hlin_rate d
    have hnh : 𝓝[D₃ \ {0}] (0 : ℝ) ≤ 𝓝[Set.Ioo (-δ₂) δ₂ \ {0}] (0 : ℝ) :=
      nhdsWithin_mono 0 fun lam ⟨hl', hne⟩ ↦ ⟨hD₃_sub_Ioo hl', hne⟩
    refine ⟨c, hc_pos, ?_⟩
    simpa [B₃, joinVec_natAdd] using hl.mono_left hnh

end Fig3Trivial

end Papers.arxiv_2311_13506

