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
public import Papers.arxiv_2311_13506.BifurcationSimple
public import Papers.arxiv_2311_13506.Defs
public import Papers.arxiv_2311_13506.ExamplesSpectrum
public import Papers.arxiv_2311_13506.Spectrum

import PaperLib.Analysis.Bifurcation.ScalarNormalForm
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Calculus.SecondDerivative

/-!
# Section 3.2 Concrete Bifurcation Examples: Simple and Fold Coalescence

Formalization of the concrete three-cell network coalescence bifurcation examples in Section 3.2
for simple and fold branches (`arXiv:2311.13506v1`), proved under standard Lean axioms:

1. **Figure 5 (`g_x + 2 h₁ = 0`)**: `exists_fig5_transcritical_branches` constructs the three
   distinct branches `(0, b(λ), 0, 0, 0)`, `(0, 0, 0, b(λ), 0)`, `(0, b(λ), 0, b(λ), 0)` of
   `F^{N₁ ∘ N₂}` and classifies all local equilibria near `(0, 0)`.
2. **Figure 3 fold (`\label{exam:ex_gener_4b}`, `g_x + h₁ = 0`)**: `admissibleSystem_fig3W1_sync`,
   `exists_fig3_transcritical_branch`, `hessianQuadH_fig3W2`, `fig3_fold_implicit_derivs`,
   `exists_fig3_fold_branches`, and `fig3_fold_direction_counterexample`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2311.13506v1`, Section 3.2):
- Figure 5 transcritical coalescence (L1575–1583): `exists_fig5_transcritical_branches`.
- Example `\label{exam:ex_gener_4b}` (L1683–1761): `admissibleSystem_fig3W1_sync`,
  `exists_fig3_transcritical_branch`, `hessianQuadH_fig3W2`, `fig3_fold_implicit_derivs`,
  `exists_fig3_fold_branches`, `fig3_fold_direction_counterexample`.

## Formalization Notes

- Example `\label{exam:ex_gener_4b}` (`main.tex:1739,1756,1760`) inverted the sign on
  `b'(0) L_{N₂}^c` and wrote `z''_λ(0) = +(g_{xx}+h_{11})^2 / (2 h₁ (g_{xλ}+h_{1λ}))`; the true
  value is negative (`fig3_fold_implicit_derivs`), reversing the fold direction
  (`fig3_fold_direction_counterexample`).
-/

public section

namespace Papers.arxiv_2311_13506

open Matrix Finset Filter Set
open scoped Topology ContDiff

/-! ### 1. Calculus and Transcritical Branch Helpers -/

section Helpers

/-- First derivative of `x ↦ g (x, 0)` at `0` in terms of `fderiv ℝ g (0, 0) (1, 0)`. -/
lemma deriv_g_eq_fderiv {g : ℝ × ℝ → ℝ} (hg : DifferentiableAt ℝ g (0, 0)) :
    deriv (fun x ↦ g (x, 0)) 0 = fderiv ℝ g (0, 0) (1, 0) :=
  (hg.hasFDerivAt.comp_hasDerivAt 0 (f := fun x : ℝ ↦ (x, (0 : ℝ)))
    ((hasDerivAt_id' 0).prodMk (hasDerivAt_const 0 0))).deriv

/-- First derivative of `u ↦ h (u, 0, 0)` at `0` in terms of `fderiv ℝ h (0, 0, 0) (1, 0, 0)`. -/
lemma deriv_h_eq_fderiv {h : ℝ × ℝ × ℝ → ℝ} (hh : DifferentiableAt ℝ h (0, 0, 0)) :
    deriv (fun u ↦ h (u, 0, 0)) 0 = fderiv ℝ h (0, 0, 0) (1, 0, 0) :=
  (hh.hasFDerivAt.comp_hasDerivAt 0 (f := fun u : ℝ ↦ (u, (0 : ℝ), (0 : ℝ)))
    ((hasDerivAt_id' 0).prodMk ((hasDerivAt_const 0 0).prodMk (hasDerivAt_const 0 0)))).deriv

/-- Second derivative along composition with a continuous linear map `L`. -/
lemma iteratedDeriv_two_clm_comp {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) {γ : ℝ → E}
    (hγ : ContDiffAt ℝ 2 γ 0) : iteratedDeriv 2 (L ∘ γ) 0 = L (iteratedDeriv 2 γ 0) := by
  have h2 : fderiv ℝ (fderiv ℝ (⇑L)) (γ 0) = 0 := by
    rw [show fderiv ℝ (⇑L) = Function.const E L from funext fun _ ↦ L.fderiv, fderiv_const]; rfl
  simpa [L.fderiv, h2] using TauCeti.iteratedDeriv_two_comp L.contDiff.contDiffAt hγ

private lemma iteratedDeriv_two_line {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} (hf : ContDiffAt ℝ 2 f 0) (v : E) :
    iteratedDeriv 2 (fun t : ℝ ↦ f (t • v)) 0 = fderiv ℝ (fderiv ℝ f) 0 v v := by
  let γ : ℝ → E := fun t ↦ t • v
  have hd (t : ℝ) : HasDerivAt γ v t := by simpa using (hasDerivAt_id t).smul_const v
  have h2 : iteratedDeriv 2 γ 0 = 0 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one,
      show deriv γ = fun _ ↦ v from funext fun t ↦ (hd t).deriv, deriv_const]
  simpa [γ, Function.comp_def, (hd 0).deriv, h2] using TauCeti.iteratedDeriv_two_comp
    (show ContDiffAt ℝ 2 f (γ 0) from by simpa [γ] using hf) (contDiffAt_id.smul contDiffAt_const)

/-- Second derivative `iteratedDeriv 2 (fun x ↦ g (x, 0)) 0` via `fderiv ℝ (fderiv ℝ g)`. -/
lemma iteratedDeriv_two_g_eq_fderiv {g : ℝ × ℝ → ℝ} (hg : ContDiffAt ℝ 2 g (0, 0)) :
    iteratedDeriv 2 (fun x ↦ g (x, 0)) 0 = fderiv ℝ (fderiv ℝ g) (0, 0) (1, 0) (1, 0) := by
  have h1 := iteratedDeriv_two_line hg ((1 : ℝ), (0 : ℝ))
  rw [show (0 : ℝ × ℝ) = (0, 0) from rfl] at h1; simpa [Prod.smul_mk] using h1

/-- Second derivative `iteratedDeriv 2 (fun u ↦ h (u, 0, 0)) 0` via `fderiv ℝ (fderiv ℝ h)`. -/
lemma iteratedDeriv_two_h_eq_fderiv {h : ℝ × ℝ × ℝ → ℝ}
    (hh : ContDiffAt ℝ 2 h (0, 0, 0)) :
    iteratedDeriv 2 (fun u ↦ h (u, 0, 0)) 0 =
      fderiv ℝ (fderiv ℝ h) (0, 0, 0) (1, 0, 0) (1, 0, 0) := by
  have h1 := iteratedDeriv_two_line hh ((1 : ℝ), (0 : ℝ), (0 : ℝ))
  rw [show (0 : ℝ × ℝ × ℝ) = (0, 0, 0) from rfl] at h1; simpa [Prod.smul_mk] using h1

/-- Invertibility of the second partial derivative `ℝ →L[ℝ] ℝ` from nonvanishing at `(0, 1)`. -/
lemma clm_inr_isInvertible_of_ne_zero {F : ℝ × ℝ → ℝ}
    (h1 : fderiv ℝ F (0, 0) (0, 1) ≠ 0) :
    (fderiv ℝ F (0, 0) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ).IsInvertible :=
  ⟨Units.mk0 ((fderiv ℝ F (0, 0) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ) 1) h1 •
    ContinuousLinearEquiv.refl ℝ ℝ, ContinuousLinearMap.ext_ring (mul_one _)⟩

/-- Continuity of `joinVec` along continuous component branches on `D`. -/
lemma continuousOn_joinVec {m₁ m₂ : ℕ} {D : Set ℝ} {b₁ : ℝ → Fin m₁ → ℝ}
    {bc : ℝ → ℝ} {b₂ : ℝ → Fin m₂ → ℝ} (h₁ : ContinuousOn b₁ D) (hc : ContinuousOn bc D)
    (h₂ : ContinuousOn b₂ D) : ContinuousOn (fun lam ↦ joinVec (b₁ lam) (bc lam) (b₂ lam)) D :=
  continuousOn_pi.mpr fun k ↦ by
    obtain ⟨i | j, rfl⟩ := finSumFinEquiv.surjective k
    · exact Fin.lastCases (hc.congr fun _ _ ↦ by simp [finSumFinEquiv_apply_left]) (fun p ↦
        ((continuous_apply p).comp_continuousOn h₁).congr fun _ _ ↦ by
          simp [finSumFinEquiv_apply_left]) i
    · exact ((continuous_apply j).comp_continuousOn h₂).congr fun _ _ ↦ by
        simp [finSumFinEquiv_apply_right]

/-- Total derivative of `tailSystem W₂ g h` at `(0, 0, 0)` when `g(0, λ) = 0` near `0`. -/
lemma fderiv_tailSystem_apply {m₂ : ℕ} (W₂ : Matrix (Fin (m₂ + 1)) (Fin (m₂ + 1)) ℝ)
    {g : ℝ × ℝ → ℝ} {h : ℝ × ℝ × ℝ → ℝ} (hdiff : IsDiffusive h)
    (hg : ContDiffAt ℝ 2 g (0, 0)) (hh : ContDiffAt ℝ 2 h (0, 0, 0))
    (hg0 : ∀ᶠ lam in 𝓝 (0 : ℝ), g (0, lam) = 0) (a : ℝ) (u : Fin m₂ → ℝ) (s : ℝ) :
    fderiv ℝ (tailSystem W₂ g h) (0, 0, 0) (a, u, s) =
      (a * fderiv ℝ h (0, 0, 0) (1, 0, 0)) • firstCol W₂.outLaplacian +
        (dropFirstSubmatrix (fderiv ℝ g (0, 0) (1, 0) • 1 +
          fderiv ℝ h (0, 0, 0) (1, 0, 0) • W₂.outLaplacian)).toLin'.toContinuousLinearMap u := by
  have hΦ_d := ((contDiffAt_tailSystem W₂ (fun _ ↦ hg) (fun _ ↦ hh)
    (fun _ _ ↦ hh)).differentiableAt (by norm_num)).hasFDerivAt
  have hg_d := (hg.of_le one_le_two).differentiableAt one_ne_zero
  have hh_d := (hh.of_le one_le_two).differentiableAt one_ne_zero
  have hdiff_d := eq_neg_of_add_eq_zero_right (isDiffusive_deriv_add_eq_zero hdiff hh_d)
  have h1 : fderiv ℝ (tailSystem W₂ g h) (0, 0, 0) (1, 0, 0) =
      fderiv ℝ h (0, 0, 0) (1, 0, 0) • firstCol W₂.outLaplacian :=
    (DFunLike.congr_fun ((hΦ_d.comp (0 : ℝ) (f := fun xc : ℝ ↦ (xc, 0, 0))
      ((hasFDerivAt_id _).prodMk ((hasFDerivAt_const _ _).prodMk
        (hasFDerivAt_const _ _)))).fderiv.symm) 1).trans
      (by simpa [Function.comp_def] using fderiv_tailSystem_xc W₂ hh_d hdiff_d)
  have h2 : fderiv ℝ (tailSystem W₂ g h) (0, 0, 0) (0, u, 0) =
      (dropFirstSubmatrix (fderiv ℝ g (0, 0) (1, 0) • 1 +
        fderiv ℝ h (0, 0, 0) (1, 0, 0) • W₂.outLaplacian)).toLin'.toContinuousLinearMap u :=
    (DFunLike.congr_fun ((hΦ_d.comp (0 : Fin m₂ → ℝ) (f := fun y ↦ (0, y, 0))
      ((hasFDerivAt_const _ _).prodMk ((hasFDerivAt_id _).prodMk
        (hasFDerivAt_const _ _)))).fderiv.symm) u).trans
      (by simpa [Function.comp_def] using
        DFunLike.congr_fun (fderiv_tailSystem_x2 W₂ hg_d hh_d hdiff_d) u)
  have h3 : fderiv ℝ (tailSystem W₂ g h) (0, 0, 0) (0, 0, 1) = 0 := by
    have hev : (fun lam : ℝ ↦ tailSystem W₂ g h (0, 0, lam)) =ᶠ[𝓝 0] fun _ ↦ 0 :=
      hg0.mono fun _ hl ↦ tailSystem_zero_right W₂ hdiff hl
    have hfd := (hΦ_d.comp (0 : ℝ) (f := fun lam : ℝ ↦ ((0 : ℝ), (0 : Fin m₂ → ℝ), lam))
      ((hasFDerivAt_const _ _).prodMk ((hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)))).fderiv
    have h0 : fderiv ℝ (tailSystem W₂ g h ∘ fun lam : ℝ ↦ ((0 : ℝ), (0 : Fin m₂ → ℝ), lam)) 0 =
        0 := by rw [Function.comp_def, hev.fderiv_eq]; exact fderiv_const_apply 0
    exact DFunLike.congr_fun (by convert hfd.symm.trans h0 :
      fderiv ℝ (tailSystem W₂ g h) (0, 0, 0) ∘L ((0 : ℝ →L[ℝ] ℝ).prod
        ((0 : ℝ →L[ℝ] Fin m₂ → ℝ).prod (ContinuousLinearMap.id ℝ ℝ))) = 0) 1
  rw [show (a, u, s) = a • ((1 : ℝ), 0, 0) + ((0, u, 0) + s • (0, 0, (1 : ℝ))) by ext <;> simp,
    map_add, map_add, map_smul, map_smul, h1, h2, h3, smul_zero, add_zero, smul_smul]

/-- Shared quadratic counterexample derivative identities for `g(x, λ) = (a + λ)x + x²/2` and
`h(u, v, λ) = u - v`. -/
lemma quad_counterexample_derivs (a c : ℝ) :
    let g : ℝ × ℝ → ℝ := fun q ↦ (a + q.2) * q.1 + q.1 ^ 2 / 2
    let h : ℝ × ℝ × ℝ → ℝ := fun q ↦ q.1 - q.2.1
    IsDiffusive h ∧ deriv (fun u ↦ h (u, 0, 0)) 0 = 1 ∧
      (deriv (fun p ↦ deriv (fun x ↦ g (x, p)) 0) 0 +
        c * deriv (fun p ↦ deriv (fun u ↦ h (u, 0, p)) 0) 0) = 1 ∧
      (iteratedDeriv 2 (fun x ↦ g (x, 0)) 0 +
        c * iteratedDeriv 2 (fun u ↦ h (u, 0, 0)) 0) = 1 := by
  intro g h
  have hd_g (p x : ℝ) : deriv (fun y : ℝ ↦ g (y, p)) x = a + p + x :=
    (((hasDerivAt_id x).const_mul (a + p)).add ((hasDerivAt_pow 2 x).div_const 2)).deriv.trans
      (by ring)
  have hd_h (p u : ℝ) : deriv (fun v : ℝ ↦ h (v, 0, p)) u = 1 :=
    ((hasDerivAt_id u).sub_const 0).deriv
  refine ⟨fun _ _ ↦ by simp [h], hd_h 0 0, by simp [hd_g, hd_h], ?_⟩
  rw [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one,
    show deriv (fun x ↦ g (x, 0)) = fun x ↦ a + x from funext fun x ↦ by simpa using hd_g 0 x,
    show deriv (fun u ↦ h (u, 0, 0)) = fun _ ↦ (1 : ℝ) from funext fun u ↦ hd_h 0 u]; simp

/-- Local uniqueness of the trivial zero branch when `∂_x F(0, 0) ≠ 0`. -/
lemma eventually_eq_zero_of_deriv_fst_ne_zero {F : ℝ × ℝ → ℝ}
    (hF : ContDiffAt ℝ 1 F (0, 0)) (hF0 : ∀ᶠ p in 𝓝 (0 : ℝ), F (0, p) = 0)
    (hFx : deriv (fun x ↦ F (x, 0)) 0 ≠ 0) : ∀ᶠ q : ℝ × ℝ in 𝓝 (0, 0), F q = 0 → q.1 = 0 := by
  let Φ : ℝ × ℝ → ℝ := fun q ↦ F (q.2, q.1)
  have hΦ_cd : ContDiffAt ℝ 1 Φ (0, 0) := hF.comp (0, 0) (contDiffAt_snd.prodMk contDiffAt_fst)
  have hΦ0 : Φ (0, 0) = 0 := hF0.self_of_nhds
  have hB := clm_inr_isInvertible_of_ne_zero <| by
    rwa [show fderiv ℝ Φ (0, 0) (0, 1) = deriv (fun x ↦ F (x, 0)) 0 from
      (((hΦ_cd.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt 0
        ((hasDerivAt_const 0 0).prodMk (hasDerivAt_id' 0))).deriv).symm]
  have hev_iff := hΦ_cd.eventually_apply_eq_iff_implicitFunction one_ne_zero hB
  filter_upwards [(continuousAt_snd.prodMk continuousAt_fst).tendsto.eventually hev_iff,
    continuousAt_snd.tendsto.eventually
      (((continuousAt_id.prodMk continuousAt_const).tendsto.eventually hev_iff).and hF0 |>.mono
        fun p ⟨hp, hFp⟩ ↦ hp.mp (by simpa [Φ, hΦ0] using hFp))]
    with q hq hψq hFq using (hq.mp (by simpa [Φ, hΦ0] using hFq)).symm.trans hψq

/-- Pullback of an eventually true property along coordinate `k` of `(Fin n → ℝ) × ℝ`. -/
lemma eventually_coord_prod {n : ℕ} {P : ℝ × ℝ → Prop} (k : Fin n)
    (hP : ∀ᶠ q : ℝ × ℝ in 𝓝 (0, 0), P q) :
    ∀ᶠ q : (Fin n → ℝ) × ℝ in 𝓝 (0, 0), P (q.1 k, q.2) :=
  (((continuous_apply (ι := Fin n) k).comp continuous_fst).prodMk continuous_snd).continuousAt
    (x := ((0 : Fin n → ℝ), (0 : ℝ))) |>.tendsto.eventually hP

private lemma differentiableAt_deriv_slice {F : ℝ × ℝ → ℝ} (hF : ContDiffAt ℝ 2 F (0, 0)) :
    DifferentiableAt ℝ (fun p ↦ deriv (fun u ↦ F (u, p)) 0) 0 := by
  obtain ⟨U, hU_o, h0U, hU_cd⟩ := hF.contDiffOn' le_rfl (by simp)
  have hU_n : ∀ᶠ p : ℝ in 𝓝 0, ((0 : ℝ), p) ∈ U :=
    (hU_o.preimage (continuous_const.prodMk continuous_id)).mem_nhds h0U
  have hev : (fun p ↦ deriv (fun u ↦ F (u, p)) 0) =ᶠ[𝓝 0] fun p ↦ fderiv ℝ F (0, p) (1, 0) :=
    hU_n.mono fun p hp ↦ ((((by simpa using hU_cd : ContDiffOn ℝ 2 F U).contDiffAt
      (hU_o.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0
        ((hasDerivAt_id' 0).prodMk (hasDerivAt_const 0 p))).deriv
  exact hev.differentiableAt_iff.mpr ((((hF.fderiv_right (m := 1) (by norm_num)).comp 0
    (contDiffAt_const.prodMk contDiffAt_id)).clm_apply
    contDiffAt_const).differentiableAt one_ne_zero)

/-- Helper constructing `IsBifurcationBranch` on `(-δ, δ)` from nonvanishing coordinate `k`. -/
lemma isBifurcationBranch_Ioo_coord {n : ℕ} {F : (Fin n → ℝ) × ℝ → Fin n → ℝ}
    {δ : ℝ} (hδ : 0 < δ) {γ : ℝ → Fin n → ℝ} (h0 : γ 0 = 0)
    (hcont : ContinuousOn γ (Set.Ioo (-δ) δ)) (hsol : ∀ p ∈ Set.Ioo (-δ) δ, F (γ p, p) = 0)
    (k : Fin n) (hne : ∀ p ∈ Set.Ioo (-δ) δ, p ≠ 0 → γ p k ≠ 0) :
    IsBifurcationBranch F (Set.Ioo (-δ) δ) γ :=
  ⟨⟨.Ioo hδ, h0, hcont, hsol⟩, by
    have hIoo := isOpen_Ioo.mem_nhds ⟨neg_lt_zero.mpr hδ, hδ⟩
    rw [nhdsWithin_eq_nhds.mpr hIoo, Filter.frequently_iff]; intro U hU
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hU hIoo)
    have hm := hball (by rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs,
      abs_of_pos (half_pos hr)]; exact half_lt_self hr)
    exact ⟨r / 2, hm.1, fun hγ0 ↦ hne (r / 2) hm.2 (half_pos hr).ne' (congrFun hγ0 k)⟩⟩

/-- Extract an interval `(-δ, δ)` on `D` from a `𝓝[D] 0` eventuality filter. -/
lemma exists_Ioo_forall_nhdsWithin {D : Set ℝ} {P : ℝ → Prop}
    (hP : ∀ᶠ lam in 𝓝[D] (0 : ℝ), P lam) :
    ∃ δ > (0 : ℝ), ∀ lam ∈ D ∩ Set.Ioo (-δ) δ, P lam := by
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hP; obtain ⟨δ, hδ, h⟩ := hP
  exact ⟨δ, hδ, fun _ ⟨hD, hIoo⟩ ↦ h (by simpa [Real.dist_eq, abs_lt] using hIoo) hD⟩

/-- Sign implication for `-c / (k * a * b)` with `c, k > 0`. -/
lemma mul_sign_of_neg_div {c k a b : ℝ} (hc : 0 < c) (hk : 0 < k) :
    (0 < -c / (k * a * b) → a * b < 0) ∧ (-c / (k * a * b) < 0 → 0 < a * b) :=
  ⟨fun hd ↦ by_contra fun h ↦ by
    have := div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le)
      (mul_assoc k a b ▸ mul_nonneg hk.le (not_lt.mp h)); linarith,
   fun hd ↦ by_contra fun h ↦ by
    have := div_nonneg_of_nonpos (neg_nonpos.mpr hc.le)
      (mul_assoc k a b ▸ mul_nonpos_of_nonneg_of_nonpos hk.le (not_lt.mp h)); linarith⟩

/-- Scalar transcritical branch of `g(x, λ) + c * h(x, 0, λ) = 0` near `(0, 0)`. -/
lemma exists_transcritical_scalar_branch {g : ℝ × ℝ → ℝ} {h : ℝ × ℝ × ℝ → ℝ} (c : ℝ)
    {k : ℕ} (hk : 1 ≤ k) (hdiff : IsDiffusive h)
    (hg : ContDiffAt ℝ ((k + 1 : ℕ) : ℕ∞ω) g (0, 0))
    (hh : ContDiffAt ℝ ((k + 1 : ℕ) : ℕ∞ω) h (0, 0, 0))
    (hg0 : ∀ᶠ p in 𝓝 (0 : ℝ), g (0, p) = 0)
    (hcond : deriv (fun x ↦ g (x, 0)) 0 + c * deriv (fun u ↦ h (u, 0, 0)) 0 = 0)
    (hxx : iteratedDeriv 2 (fun x ↦ g (x, 0)) 0 +
      c * iteratedDeriv 2 (fun u ↦ h (u, 0, 0)) 0 ≠ 0)
    (hxlam : deriv (fun p ↦ deriv (fun x ↦ g (x, p)) 0) 0 +
      c * deriv (fun p ↦ deriv (fun u ↦ h (u, 0, p)) 0) 0 ≠ 0) :
    ∃ (δ : ℝ) (b : ℝ → ℝ), 0 < δ ∧ ContDiffOn ℝ k b (Set.Ioo (-δ) δ) ∧ b 0 = 0 ∧
      deriv b 0 = -2 *
        (deriv (fun p ↦ deriv (fun x ↦ g (x, p)) 0) 0 +
          c * deriv (fun p ↦ deriv (fun u ↦ h (u, 0, p)) 0) 0) /
        (iteratedDeriv 2 (fun x ↦ g (x, 0)) 0 + c * iteratedDeriv 2 (fun u ↦ h (u, 0, 0)) 0) ∧
      deriv b 0 ≠ 0 ∧ (∀ p ∈ Set.Ioo (-δ) δ, p ≠ 0 → b p ≠ 0) ∧
      (∀ p ∈ Set.Ioo (-δ) δ, g (0, p) = 0) ∧
      (∀ p ∈ Set.Ioo (-δ) δ, g (b p, p) + c * h (b p, 0, p) = 0) ∧
      (∀ᶠ q : ℝ × ℝ in 𝓝 (0, 0),
        g (q.1, q.2) + c * h (q.1, 0, q.2) = 0 ↔ q.1 = 0 ∨ q.1 = b q.2) := by
  obtain ⟨Ug, hUg_o, h0Ug, hUg_cd⟩ := hg.contDiffOn' le_rfl (by simp)
  obtain ⟨Uh, hUh_o, h0Uh, hUh_cd⟩ := hh.contDiffOn' le_rfl (by simp)
  replace hUg_cd : ContDiffOn ℝ ((k + 1 : ℕ) : ℕ∞ω) g Ug := by simpa using hUg_cd
  replace hUh_cd : ContDiffOn ℝ ((k + 1 : ℕ) : ℕ∞ω) h Uh := by simpa using hUh_cd
  obtain ⟨r₀, hr₀, hr₀_g0⟩ := Metric.eventually_nhds_iff.mp hg0
  let f : ℝ × ℝ → ℝ := fun q ↦ g (q.2, q.1) + c * h (q.2, 0, q.1)
  let Ω : Set (ℝ × ℝ) := ((fun q : ℝ × ℝ ↦ (q.2, q.1)) ⁻¹' Ug) ∩
    ((fun q : ℝ × ℝ ↦ (q.2, (0 : ℝ), q.1)) ⁻¹' Uh) ∩ (Metric.ball (0 : ℝ) r₀ ×ˢ Set.univ)
  have hΩ_o : IsOpen Ω := ((hUg_o.preimage (continuous_snd.prodMk continuous_fst)).inter
    (hUh_o.preimage (continuous_snd.prodMk (continuous_const.prodMk continuous_fst)))).inter
    (Metric.isOpen_ball.prod isOpen_univ)
  have hf_cd : ContDiffOn ℝ (((k : ℕ∞) + 1 : ℕ∞) : ℕ∞ω) f Ω := by
    simpa [Nat.cast_add, Nat.cast_one] using
      (hUg_cd.comp (s := Ω) (contDiff_snd.prodMk contDiff_fst).contDiffOn fun _ q ↦ q.1.1).add
        (contDiffOn_const.mul (hUh_cd.comp (s := Ω)
          (contDiff_snd.prodMk (contDiff_const.prodMk contDiff_fst)).contDiffOn fun _ q ↦ q.1.2))
  have hle2 : (2 : ℕ∞ω) ≤ ((k + 1 : ℕ) : ℕ∞ω) := by norm_cast; omega
  have hgu_cd (p : ℝ) (hp : (0, p) ∈ Ug) : ContDiffAt ℝ 2 (fun u ↦ g (u, p)) 0 :=
    ((hUg_cd.contDiffAt (hUg_o.mem_nhds hp)).of_le hle2).comp 0
      (contDiffAt_id.prodMk contDiffAt_const)
  have hhu_cd (p : ℝ) (hp : (0, 0, p) ∈ Uh) : ContDiffAt ℝ 2 (fun u ↦ h (u, 0, p)) 0 :=
    ((hUh_cd.contDiffAt (hUh_o.mem_nhds hp)).of_le hle2).comp 0
      (contDiffAt_id.prodMk (contDiffAt_const.prodMk contDiffAt_const))
  have hfd_f (p : ℝ) (hgp : (0, p) ∈ Ug) (hhp : (0, 0, p) ∈ Uh) :
      deriv (fun u ↦ f (p, u)) 0 = deriv (fun u ↦ g (u, p)) 0 + c * deriv (fun u ↦ h (u, 0, p)) 0 :=
    (deriv_fun_add ((hgu_cd p hgp).differentiableAt (by norm_num))
      (((hhu_cd p hhp).differentiableAt (by norm_num)).const_mul c)).trans
      (by rw [deriv_const_mul _ ((hhu_cd p hhp).differentiableAt (by norm_num))])
  have hUg_n : ∀ᶠ p : ℝ in 𝓝 0, (0, p) ∈ Ug :=
    (hUg_o.preimage (continuous_const.prodMk continuous_id)).mem_nhds h0Ug
  have hUh_n : ∀ᶠ p : ℝ in 𝓝 0, (0, 0, p) ∈ Uh :=
    (hUh_o.preimage (continuous_const.prodMk (continuous_const.prodMk continuous_id))).mem_nhds h0Uh
  have hf_dh := differentiableAt_deriv_slice (F := fun q : ℝ × ℝ ↦ h (q.1, 0, q.2))
    ((hh.of_le hle2).comp (0, 0) (f := fun q : ℝ × ℝ ↦ (q.1, (0 : ℝ), q.2))
      (contDiffAt_fst.prodMk (contDiffAt_const.prodMk contDiffAt_snd)))
  have htrans_eq : deriv (fun p ↦ deriv (fun u ↦ f (p, u)) 0) 0 =
      deriv (fun p ↦ deriv (fun x ↦ g (x, p)) 0) 0 +
        c * deriv (fun p ↦ deriv (fun u ↦ h (u, 0, p)) 0) 0 := by
    have hev : (fun p ↦ deriv (fun u ↦ f (p, u)) 0) =ᶠ[𝓝 0]
        fun p ↦ deriv (fun u ↦ g (u, p)) 0 + c * deriv (fun u ↦ h (u, 0, p)) 0 := by
      filter_upwards [hUg_n, hUh_n] with p hgp hhp; exact hfd_f p hgp hhp
    rw [hev.deriv_eq, deriv_fun_add (differentiableAt_deriv_slice (hg.of_le hle2))
      (hf_dh.const_mul c), deriv_const_mul _ hf_dh]
  have huu_eq : deriv (deriv (fun u ↦ f (0, u))) 0 =
      iteratedDeriv 2 (fun x ↦ g (x, 0)) 0 + c * iteratedDeriv 2 (fun u ↦ h (u, 0, 0)) 0 := by
    have hadd := iteratedDeriv_fun_add (hgu_cd 0 h0Ug)
      ((contDiffAt_const (c := c)).mul (hhu_cd 0 h0Uh))
    rw [iteratedDeriv_const_mul_field] at hadd
    rwa [← iteratedDeriv_one (f := fun u ↦ f (0, u)), ← iteratedDeriv_succ]
  obtain ⟨ε, hε, η, hη, _, b, hb_cd, hb0, _, hb_ne, hb_eq, hb_iff, hb_deriv, hb_deriv_ne, _⟩ :=
    Bifurcation.exists_transcritical_branch hΩ_o
      ⟨⟨h0Ug, h0Uh⟩, ⟨Metric.mem_ball_self hr₀, Set.mem_univ _⟩⟩ (Nat.cast_le.mpr hk) hf_cd
      (fun p hp ↦ by simp [f, hr₀_g0 hp.2.1, hdiff 0 p])
      ((hfd_f 0 h0Ug h0Uh).trans hcond) (htrans_eq ▸ hxlam) (huu_eq ▸ hxx)
  simp only [zero_sub, zero_add] at hb_cd hb_ne hb_eq hb_iff; rw [htrans_eq, huu_eq] at hb_deriv
  let δ : ℝ := min η r₀
  have hδ_eta : Set.Ioo (-δ) δ ⊆ Set.Ioo (-η) η :=
    fun _ hp ↦ ⟨by linarith [hp.1, min_le_left η r₀], by linarith [hp.2, min_le_left η r₀]⟩
  have hrect : ∀ᶠ q : ℝ × ℝ in 𝓝 (0, 0), q ∈ Set.Ioo (-ε) ε ×ˢ Set.Ioo (-η) η :=
    (isOpen_Ioo.prod isOpen_Ioo).mem_nhds ⟨⟨neg_lt_zero.mpr hε, hε⟩, ⟨neg_lt_zero.mpr hη, hη⟩⟩
  exact ⟨δ, b, lt_min hη hr₀, (hb_cd.mono hδ_eta).of_le le_rfl, hb0, hb_deriv, hb_deriv_ne,
    fun p hp ↦ hb_ne p (hδ_eta hp), fun p hp ↦ hr₀_g0 (by
      simpa [Real.dist_eq, abs_lt] using
        ⟨by linarith [hp.1, min_le_right η r₀], by linarith [hp.2, min_le_right η r₀]⟩),
    fun p hp ↦ hb_eq p (hδ_eta hp), hrect.mono fun q hq ↦ hb_iff q.2 hq.2 q.1 hq.1⟩

end Helpers

/-! ### 2. Figure 5 Transcritical Coalescence (`g_x + 2 h₁ = 0`) -/

section Fig5Example

/-- Explicit diffusive input-additive ODE equations for `fig5W1` (and `fig5W2`). -/
theorem admissibleSystem_fig5W1 (g : ℝ × ℝ → ℝ) {h : ℝ × ℝ × ℝ → ℝ} (hdiff : IsDiffusive h)
    (x : Fin 3 → ℝ) (p : ℝ) :
    admissibleSystem fig5W1 g h (x, p) =
      ![g (x 0, p), g (x 1, p) + h (x 1, x 0, p) + h (x 1, x 2, p), g (x 2, p)] := by
  ext i; fin_cases i <;>
    simp [admissibleSystem_apply, Fin.sum_univ_three, fig5W1_apply, hdiff _ p, add_assoc]

/-- Explicit diffusive input-additive ODE equations for `coalesceMatrix fig5W1 fig5W2`. -/
theorem admissibleSystem_coalesceMatrix_fig5 (g : ℝ × ℝ → ℝ) {h : ℝ × ℝ × ℝ → ℝ}
    (hdiff : IsDiffusive h) (x : Fin 5 → ℝ) (p : ℝ) :
    admissibleSystem (coalesceMatrix fig5W1 fig5W2) g h (x, p) =
      ![g (x 0, p), g (x 1, p) + h (x 1, x 0, p) + h (x 1, x 2, p), g (x 2, p),
        g (x 3, p) + h (x 3, x 2, p) + h (x 3, x 4, p), g (x 4, p)] := by
  rw [coalesceMatrix_fig5]; ext i
  fin_cases i <;> simp [admissibleSystem_apply, Fin.sum_univ_five, hdiff _ p, add_assoc]

/-- Under the diffusive bifurcation condition `g_x + 2 h₁ = 0` (`g_x ≠ 0`,
`g_{xx} + 2 h_{11} ≠ 0`, `g_{xλ} + 2 h_{1λ} ≠ 0`) for `fig5W1` and `fig5W2` (`L1575–1583`), the
nontrivial transcritical branch `(0, b(λ), 0)` in each component yields three pairwise-distinct
bifurcation branches `(0, b(λ), 0, 0, 0)`, `(0, 0, 0, b(λ), 0)`, and `(0, b(λ), 0, b(λ), 0)` of
`F^{N₁ ∘ N₂}`, and every local zero `(x, λ)` near `(0, 0)` belongs to `{0, b(λ)}` on cells `1, 3`
and `0` on cells `0, 2, 4`. -/
theorem exists_fig5_transcritical_branches {g : ℝ × ℝ → ℝ} {h : ℝ × ℝ × ℝ → ℝ}
    (hdiff : IsDiffusive h) (hg : ContDiffAt ℝ 2 g (0, 0)) (hh : ContDiffAt ℝ 2 h (0, 0, 0))
    (hg0 : ∀ᶠ p in 𝓝 (0 : ℝ), g (0, p) = 0)
    (hcond : deriv (fun x ↦ g (x, 0)) 0 + 2 * deriv (fun u ↦ h (u, 0, 0)) 0 = 0)
    (hgx : deriv (fun x ↦ g (x, 0)) 0 ≠ 0)
    (hxx : iteratedDeriv 2 (fun x ↦ g (x, 0)) 0 +
      2 * iteratedDeriv 2 (fun u ↦ h (u, 0, 0)) 0 ≠ 0)
    (hxlam : deriv (fun p ↦ deriv (fun x ↦ g (x, p)) 0) 0 +
      2 * deriv (fun p ↦ deriv (fun u ↦ h (u, 0, p)) 0) 0 ≠ 0) :
    ∃ (δ : ℝ) (b : ℝ → ℝ), 0 < δ ∧ ContDiffOn ℝ 1 b (Set.Ioo (-δ) δ) ∧ b 0 = 0 ∧
      deriv b 0 = -2 *
        (deriv (fun p ↦ deriv (fun x ↦ g (x, p)) 0) 0 +
          2 * deriv (fun p ↦ deriv (fun u ↦ h (u, 0, p)) 0) 0) /
        (iteratedDeriv 2 (fun x ↦ g (x, 0)) 0 + 2 * iteratedDeriv 2 (fun u ↦ h (u, 0, 0)) 0) ∧
      deriv b 0 ≠ 0 ∧ (∀ p ∈ Set.Ioo (-δ) δ, p ≠ 0 → b p ≠ 0) ∧
      IsBifurcationBranch (admissibleSystem fig5W1 g h) (Set.Ioo (-δ) δ) (fun p ↦ ![0, b p, 0]) ∧
      IsBifurcationBranch (admissibleSystem (coalesceMatrix fig5W1 fig5W2) g h) (Set.Ioo (-δ) δ)
        (fun p ↦ ![0, b p, 0, 0, 0]) ∧
      IsBifurcationBranch (admissibleSystem (coalesceMatrix fig5W1 fig5W2) g h) (Set.Ioo (-δ) δ)
        (fun p ↦ ![0, 0, 0, b p, 0]) ∧
      IsBifurcationBranch (admissibleSystem (coalesceMatrix fig5W1 fig5W2) g h) (Set.Ioo (-δ) δ)
        (fun p ↦ ![0, b p, 0, b p, 0]) ∧
      (∀ᶠ q : (Fin 5 → ℝ) × ℝ in 𝓝 (0, 0),
        admissibleSystem (coalesceMatrix fig5W1 fig5W2) g h q = 0 →
          q.1 0 = 0 ∧ q.1 2 = 0 ∧ q.1 4 = 0 ∧
          (q.1 1 = 0 ∨ q.1 1 = b q.2) ∧ (q.1 3 = 0 ∨ q.1 3 = b q.2)) := by
  obtain ⟨δ, b, hδ, hb_cd, hb0, hb_deriv, hb_deriv_ne, hb_ne, hgp0, hbp_eq, hbp_iff⟩ :=
    exists_transcritical_scalar_branch (k := 1) 2 le_rfl hdiff hg hh hg0 hcond hxx hxlam
  have hz1 : IsEquilibriumBranch (admissibleSystem fig5W1 g h) (Set.Ioo (-δ) δ) (fun _ ↦ 0) :=
    ⟨.Ioo hδ, rfl, continuousOn_const, fun p hp ↦ by
      rw [admissibleSystem_fig5W1 g hdiff]; ext i; fin_cases i <;> simp [hgp0 p hp, hdiff 0 p]⟩
  have hb1 : IsBifurcationBranch (admissibleSystem fig5W1 g h) (Set.Ioo (-δ) δ)
      (fun p ↦ ![0, b p, 0]) :=
    isBifurcationBranch_Ioo_coord hδ (by ext i; fin_cases i <;> simp [hb0])
      (continuousOn_pi.mpr fun i ↦ by
        fin_cases i <;> first | exact continuousOn_const | exact hb_cd.continuousOn)
      (fun p hp ↦ by
        rw [admissibleSystem_fig5W1 g hdiff]; ext i; fin_cases i <;>
          simp [hgp0 p hp, show g (b p, p) + h (b p, 0, p) + h (b p, 0, p) = 0 from by
            simpa [two_mul, add_assoc] using hbp_eq p hp]) 1 (fun p hp hne ↦ by
        simpa using hb_ne p hp hne)
  have hb_s : IsBifurcationBranch (admissibleSystem fig5W1 g h) (Set.Ioo (-δ) δ)
      (fun p ↦ Fin.snoc (α := fun _ ↦ ℝ) ![0, b p] 0) := by
    convert hb1 using 1; ext p i; fin_cases i <;> rfl
  have hz_s : IsEquilibriumBranch (admissibleSystem fig5W1 g h) (Set.Ioo (-δ) δ)
      (fun p ↦ Fin.snoc (α := fun _ ↦ ℝ) ![0, 0] 0) := by
    convert hz1 using 1; ext p i; fin_cases i <;> rfl
  have hb_c : IsBifurcationBranch (admissibleSystem fig5W2 g h) (Set.Ioo (-δ) δ)
      (fun p ↦ Fin.cons (α := fun _ ↦ ℝ) 0 ![b p, 0]) := by
    rw [fig5W2_eq_fig5W1]; convert hb1 using 1; ext p i; fin_cases i <;> rfl
  have hz_c : IsEquilibriumBranch (admissibleSystem fig5W2 g h) (Set.Ioo (-δ) δ)
      (fun p ↦ Fin.cons (α := fun _ ↦ ℝ) 0 ![0, 0]) := by
    rw [fig5W2_eq_fig5W1]; convert hz1 using 1; ext p i; fin_cases i <;> rfl
  refine ⟨δ, b, hδ, hb_cd, hb0, hb_deriv, hb_deriv_ne, hb_ne, hb1,
    by convert isBifurcationBranch_coalesce_of_agree fig5W1 isFFCN_fig5W2 hdiff hb_s.1 hz_c
        (.inl hb_s) using 1; ext p k; fin_cases k <;> rfl,
    by convert isBifurcationBranch_coalesce_of_agree fig5W1 isFFCN_fig5W2 hdiff hz_s hb_c.1
        (.inr hb_c) using 1; ext p k; fin_cases k <;> rfl,
    by convert isBifurcationBranch_coalesce_of_agree fig5W1 isFFCN_fig5W2 hdiff hb_s.1 hb_c.1
        (.inl hb_s) using 1; ext p k; fin_cases k <;> rfl, ?_⟩
  have hg_ev0 := eventually_eq_zero_of_deriv_fst_ne_zero (hg.of_le one_le_two) hg0 hgx
  have hred := hbp_iff.mono fun (q : ℝ × ℝ) hq ↦ hq.mp
  filter_upwards [eventually_coord_prod (0 : Fin 5) hg_ev0,
    eventually_coord_prod (2 : Fin 5) hg_ev0, eventually_coord_prod (4 : Fin 5) hg_ev0,
    eventually_coord_prod (1 : Fin 5) hred, eventually_coord_prod (3 : Fin 5) hred]
    with q h0 h2 h4 h1 h3 hsys
  rw [admissibleSystem_coalesceMatrix_fig5 g hdiff] at hsys
  have hx0 := h0 (congrFun hsys 0); have hx2 := h2 (congrFun hsys 2)
  have hx4 := h4 (congrFun hsys 4); have hq1 := congrFun hsys 1; have hq3 := congrFun hsys 3
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val_three, Matrix.tail_cons,
    Matrix.head_cons, Pi.zero_apply] at hq1 hq3
  rw [hx0, hx2] at hq1; rw [hx2, hx4] at hq3
  exact ⟨hx0, hx2, hx4, h1 (by linarith), h3 (by linarith)⟩

end Fig5Example

/-! ### 3. Figure 3 Fold Coalescence (`\label{exam:ex_gener_4b}`, `g_x + h₁ = 0`) -/

section Fig3Example

/-- Explicit diffusive input-additive ODE equations for `fig3W1`. -/
theorem admissibleSystem_fig3W1 (g : ℝ × ℝ → ℝ) {h : ℝ × ℝ × ℝ → ℝ} (hdiff : IsDiffusive h)
    (x : Fin 3 → ℝ) (p : ℝ) :
    admissibleSystem fig3W1 g h (x, p) =
      ![g (x 0, p),
        g (x 1, p) + h (x 1, x 0, p) + h (x 1, x 2, p),
        g (x 2, p) + h (x 2, x 0, p) + h (x 2, x 1, p)] := by
  ext i; fin_cases i <;>
    simp [admissibleSystem_apply, Fin.sum_univ_three, fig3W1_apply, hdiff _ p, add_assoc]

/-- Synchrony invariance on `{x : Fin 3 → ℝ | x 1 = x 2}` for `admissibleSystem fig3W1 g h`,
reducing the synchronized coordinates to `g (x 1, p) + h (x 1, 0, p)` when `x 0 = 0` (`L1686`). -/
theorem admissibleSystem_fig3W1_sync (g : ℝ × ℝ → ℝ) {h : ℝ × ℝ × ℝ → ℝ} (hdiff : IsDiffusive h)
    {x : Fin 3 → ℝ} (h12 : x 1 = x 2) (p : ℝ) :
    admissibleSystem fig3W1 g h (x, p) 1 = admissibleSystem fig3W1 g h (x, p) 2 ∧
      (x 0 = 0 → admissibleSystem fig3W1 g h (x, p) 1 = g (x 1, p) + h (x 1, 0, p)) := by
  rw [admissibleSystem_fig3W1 g hdiff, h12]
  exact ⟨by simp [hdiff (x 2) p], fun hx0 ↦ by simp [hx0, hdiff (x 2) p]⟩

/-- Explicit diffusive input-additive ODE equations for `fig3W2`. -/
theorem admissibleSystem_fig3W2 (g : ℝ × ℝ → ℝ) {h : ℝ × ℝ × ℝ → ℝ} (hdiff : IsDiffusive h)
    (x : Fin 3 → ℝ) (p : ℝ) :
    admissibleSystem fig3W2 g h (x, p) =
      ![g (x 0, p),
        g (x 1, p) + h (x 1, x 0, p) + 2 * h (x 1, x 2, p),
        g (x 2, p) + h (x 2, x 0, p) + h (x 2, x 1, p)] := by
  ext i; fin_cases i <;>
    simp [admissibleSystem_apply, Fin.sum_univ_three, fig3W2_apply, hdiff _ p, add_assoc]

/-- Under `g_x + h₁ = 0` with `h₁ ≠ 0`, `g_{xx} + h_{11} ≠ 0`, and `g_{xλ} + h_{1λ} ≠ 0`
(`L1693–1706`), `admissibleSystem fig3W1 g h` admits a `C²` transcritical bifurcation branch
`(0, b(λ), b(λ))` with `b'(0) = -2 (g_{xλ} + h_{1λ}) / (g_{xx} + h_{11}) ≠ 0`, and near `(0, 0)`
all solutions of `g(x, λ) + h(x, 0, λ) = 0` satisfy `x = 0 ∨ x = b(λ)`. -/
theorem exists_fig3_transcritical_branch {g : ℝ × ℝ → ℝ} {h : ℝ × ℝ × ℝ → ℝ}
    (hdiff : IsDiffusive h) (hg : ContDiffAt ℝ 3 g (0, 0)) (hh : ContDiffAt ℝ 3 h (0, 0, 0))
    (hg0 : ∀ᶠ p in 𝓝 (0 : ℝ), g (0, p) = 0)
    (hcond : deriv (fun x ↦ g (x, 0)) 0 + deriv (fun u ↦ h (u, 0, 0)) 0 = 0)
    (hh1 : deriv (fun u ↦ h (u, 0, 0)) 0 ≠ 0)
    (hxx : iteratedDeriv 2 (fun x ↦ g (x, 0)) 0 + iteratedDeriv 2 (fun u ↦ h (u, 0, 0)) 0 ≠ 0)
    (hxlam : deriv (fun p ↦ deriv (fun x ↦ g (x, p)) 0) 0 +
      deriv (fun p ↦ deriv (fun u ↦ h (u, 0, p)) 0) 0 ≠ 0) :
    ∃ (δ : ℝ) (b : ℝ → ℝ), 0 < δ ∧ ContDiffOn ℝ 2 b (Set.Ioo (-δ) δ) ∧ b 0 = 0 ∧
      deriv b 0 = -2 *
        (deriv (fun p ↦ deriv (fun x ↦ g (x, p)) 0) 0 +
          deriv (fun p ↦ deriv (fun u ↦ h (u, 0, p)) 0) 0) /
        (iteratedDeriv 2 (fun x ↦ g (x, 0)) 0 + iteratedDeriv 2 (fun u ↦ h (u, 0, 0)) 0) ∧
      deriv b 0 ≠ 0 ∧ (∀ p ∈ Set.Ioo (-δ) δ, p ≠ 0 → b p ≠ 0) ∧
      IsBifurcationBranch (admissibleSystem fig3W1 g h) (Set.Ioo (-δ) δ)
        (fun p ↦ ![0, b p, b p]) ∧
      (∀ᶠ q : ℝ × ℝ in 𝓝 (0, 0), g (q.1, q.2) + h (q.1, 0, q.2) = 0 ↔ q.1 = 0 ∨ q.1 = b q.2) ∧
      (∀ᶠ q : (Fin 3 → ℝ) × ℝ in 𝓝 (0, 0),
        admissibleSystem fig3W1 g h q = 0 → q.1 1 = q.1 2 →
          q.1 0 = 0 ∧ (q.1 1 = 0 ∨ q.1 1 = b q.2)) := by
  obtain ⟨δ, b, hδ, hb_cd, hb0, hb_deriv, hb_deriv_ne, hb_ne, hgp0, hbp_eq, hbp_iff⟩ :=
    exists_transcritical_scalar_branch (k := 2) 1 (by norm_num) hdiff hg hh hg0
      (by simpa using hcond) (by simpa using hxx) (by simpa using hxlam)
  simp only [one_mul] at hb_deriv hbp_eq hbp_iff
  refine ⟨δ, b, hδ, hb_cd, hb0, hb_deriv, hb_deriv_ne, hb_ne,
    isBifurcationBranch_Ioo_coord hδ (by ext i; fin_cases i <;> simp [hb0])
      (continuousOn_pi.mpr fun i ↦ by
        fin_cases i <;> first | exact continuousOn_const | exact hb_cd.continuousOn)
      (fun p hp ↦ by
        rw [admissibleSystem_fig3W1 g hdiff]; ext i
        fin_cases i <;> simp [hgp0 p hp, show g (b p, p) + h (b p, 0, p) = 0 from hbp_eq p hp,
          hdiff (b p) p]) 1 (fun p hp hne ↦ by simpa using hb_ne p hp hne), hbp_iff, ?_⟩
  have hg_ev0 := eventually_eq_zero_of_deriv_fst_ne_zero (hg.of_le (by norm_num)) hg0
    (fun hg0' ↦ hh1 (by linarith))
  filter_upwards [eventually_coord_prod (0 : Fin 3) hg_ev0,
    eventually_coord_prod (1 : Fin 3) (hbp_iff.mono fun q hq ↦ hq.mp)] with q hq0 hq1 hsys h12
  rw [admissibleSystem_fig3W1 g hdiff] at hsys
  have hx0 := hq0 (congrFun hsys 0); have hq1' := congrFun hsys 1
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Pi.zero_apply] at hq1'
  rw [hx0, ← h12, hdiff (q.1 1) q.2, add_zero] at hq1'; exact ⟨hx0, hq1 hq1'⟩

/-- For `fig3W2`, `hessianQuadH fig3W2 g h ![1, 1] = ![g_{xx} + h_{11}, g_{xx} + h_{11}]`, and
when `h₁ ≠ 0` and `g_{xx} + h_{11} ≠ 0` it lies outside `Im(\underline{\overline{J}}_F^{N₂})`
(`L1733–1735`). -/
theorem hessianQuadH_fig3W2 {g : ℝ × ℝ → ℝ} {h : ℝ × ℝ × ℝ → ℝ}
    (hdiff : IsDiffusive h) (hg : ContDiffAt ℝ 2 g (0, 0)) (hh : ContDiffAt ℝ 2 h (0, 0, 0)) :
    hessianQuadH fig3W2 g h ![1, 1] =
        ![iteratedDeriv 2 (fun x ↦ g (x, 0)) 0 + iteratedDeriv 2 (fun u ↦ h (u, 0, 0)) 0,
          iteratedDeriv 2 (fun x ↦ g (x, 0)) 0 + iteratedDeriv 2 (fun u ↦ h (u, 0, 0)) 0] ∧
      (fderiv ℝ g (0, 0) (1, 0) + fderiv ℝ h (0, 0, 0) (1, 0, 0) = 0 →
        fderiv ℝ h (0, 0, 0) (1, 0, 0) ≠ 0 →
        iteratedDeriv 2 (fun x ↦ g (x, 0)) 0 + iteratedDeriv 2 (fun u ↦ h (u, 0, 0)) 0 ≠ 0 →
        hessianQuadH fig3W2 g h ![1, 1] ∉ LinearMap.range (dropFirstSubmatrix
          (fderiv ℝ g (0, 0) (1, 0) • (1 : Matrix (Fin 3) (Fin 3) ℝ) +
            fderiv ℝ h (0, 0, 0) (1, 0, 0) • fig3W2.outLaplacian)).toLin') := by
  have heq : hessianQuadH fig3W2 g h ![1, 1] =
      ![iteratedDeriv 2 (fun x ↦ g (x, 0)) 0 + iteratedDeriv 2 (fun u ↦ h (u, 0, 0)) 0,
        iteratedDeriv 2 (fun x ↦ g (x, 0)) 0 + iteratedDeriv 2 (fun u ↦ h (u, 0, 0)) 0] := by
    ext j; rw [hessianQuadH_apply_eq fig3W2 hdiff hg hh ![1, 1] j,
      ← iteratedDeriv_two_g_eq_fderiv hg, ← iteratedDeriv_two_h_eq_fderiv hh,
      dropFirstSubmatrix_fig3W2_outLaplacian]
    fin_cases j <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, fig3W2_apply] <;> ring
  refine ⟨heq, fun hcond _ hxx ⟨u, hu⟩ ↦ ?_⟩; rw [heq] at hu
  have hu0 := congrFun hu 0; have hu1 := congrFun hu 1
  simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    dropFirstSubmatrix_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
    fig3W2_outLaplacian, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul,
    eq_neg_of_add_eq_zero_left hcond] at hu0 hu1
  norm_num [Fin.succ_zero_eq_one, Fin.succ_one_eq_two] at hu0 hu1; exact hxx (by linarith)

/-- Implicit fold curve on `fig3W2` extending `b` with `b(0) = 0`, `b'(0) = b'`, and exact
repaired second derivatives (`main.tex:1756,1757`):
`z''_λ(0) = -(g_{xx} + h_{11}) ^ 2 / (2 * h₁ * (g_{xλ} + h_{1λ}))` and `z''_5(0) = 0`. -/
theorem fig3_fold_implicit_derivs {g : ℝ × ℝ → ℝ} {h : ℝ × ℝ × ℝ → ℝ}
    (hdiff : IsDiffusive h) (hg : ContDiffAt ℝ 2 g (0, 0)) (hh : ContDiffAt ℝ 2 h (0, 0, 0))
    (hg0 : ∀ᶠ p in 𝓝 (0 : ℝ), g (0, p) = 0)
    (hcond : deriv (fun x ↦ g (x, 0)) 0 + deriv (fun u ↦ h (u, 0, 0)) 0 = 0)
    (hh1 : deriv (fun u ↦ h (u, 0, 0)) 0 ≠ 0)
    (hxx : iteratedDeriv 2 (fun x ↦ g (x, 0)) 0 + iteratedDeriv 2 (fun u ↦ h (u, 0, 0)) 0 ≠ 0)
    (hxlam : deriv (fun p ↦ deriv (fun x ↦ g (x, p)) 0) 0 +
      deriv (fun p ↦ deriv (fun u ↦ h (u, 0, p)) 0) 0 ≠ 0)
    {b : ℝ → ℝ} (hb0 : b 0 = 0) (hb_cd : ContDiffAt ℝ 2 b 0)
    (hb_deriv : deriv b 0 = -2 *
      (deriv (fun p ↦ deriv (fun x ↦ g (x, p)) 0) 0 +
        deriv (fun p ↦ deriv (fun u ↦ h (u, 0, p)) 0) 0) /
      (iteratedDeriv 2 (fun x ↦ g (x, 0)) 0 + iteratedDeriv 2 (fun u ↦ h (u, 0, 0)) 0)) :
    ∃ (x₂Curve : ℝ → Fin 2 → ℝ) (z_lam : ℝ → ℝ),
      ContDiffAt ℝ 2 x₂Curve 0 ∧ ContDiffAt ℝ 2 z_lam 0 ∧
      x₂Curve 0 = 0 ∧ z_lam 0 = 0 ∧ (∀ t : ℝ, x₂Curve t 0 = t) ∧
      (∀ᶠ t in 𝓝 (0 : ℝ), tailSystem fig3W2 g h (b (z_lam t), x₂Curve t, z_lam t) = 0) ∧
      deriv z_lam 0 = 0 ∧ deriv x₂Curve 0 = ![1, 1] ∧
      iteratedDeriv 2 (fun t ↦ x₂Curve t 1) 0 = 0 ∧
      iteratedDeriv 2 z_lam 0 =
        -((iteratedDeriv 2 (fun x ↦ g (x, 0)) 0 + iteratedDeriv 2 (fun u ↦ h (u, 0, 0)) 0) ^ 2) /
          (2 * deriv (fun u ↦ h (u, 0, 0)) 0 *
            (deriv (fun p ↦ deriv (fun x ↦ g (x, p)) 0) 0 +
              deriv (fun p ↦ deriv (fun u ↦ h (u, 0, p)) 0) 0)) := by
  have hg_f := (deriv_g_eq_fderiv (hg.differentiableAt (by norm_num))).symm
  have hh_f := (deriv_h_eq_fderiv (hh.differentiableAt (by norm_num))).symm
  have hcond_f : fderiv ℝ g (0, 0) (1, 0) + fderiv ℝ h (0, 0, 0) (1, 0, 0) = 0 := by
    rw [hg_f, hh_f]; exact hcond
  have hh1_f : fderiv ℝ h (0, 0, 0) (1, 0, 0) ≠ 0 := by rw [hh_f]; exact hh1
  have hmat : dropFirstSubmatrix (fderiv ℝ g (0, 0) (1, 0) • (1 : Matrix (Fin 3) (Fin 3) ℝ) +
        fderiv ℝ h (0, 0, 0) (1, 0, 0) • fig3W2.outLaplacian) =
      fderiv ℝ h (0, 0, 0) (1, 0, 0) • Matrix.of ![![2, -2], ![-1, 1]] := by
    have hg_eq := eq_neg_of_add_eq_zero_left hcond_f
    ext i j; fin_cases i <;> fin_cases j <;> simp [hg_eq, fig3W2_outLaplacian] <;> ring
  have hv_ker : (![1, 1] : Fin 2 → ℝ) ∈ LinearMap.ker (dropFirstSubmatrix
      (fderiv ℝ g (0, 0) (1, 0) • (1 : Matrix (Fin 3) (Fin 3) ℝ) +
        fderiv ℝ h (0, 0, 0) (1, 0, 0) • fig3W2.outLaplacian)).toLin' := by
    rw [LinearMap.mem_ker, Matrix.toLin'_apply, hmat, Matrix.smul_mulVec]
    ext i; fin_cases i <;> simp
  have hrank : Module.finrank ℝ (LinearMap.ker (dropFirstSubmatrix
      (fderiv ℝ g (0, 0) (1, 0) • (1 : Matrix (Fin 3) (Fin 3) ℝ) +
        fderiv ℝ h (0, 0, 0) (1, 0, 0) • fig3W2.outLaplacian)).toLin') = 1 := by
    have hker_span : LinearMap.ker (dropFirstSubmatrix
        (fderiv ℝ g (0, 0) (1, 0) • (1 : Matrix (Fin 3) (Fin 3) ℝ) +
          fderiv ℝ h (0, 0, 0) (1, 0, 0) • fig3W2.outLaplacian)).toLin' =
        Submodule.span ℝ {![1, 1]} := by
      refine le_antisymm (fun u hu ↦ ?_)
        (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv_ker))
      rw [LinearMap.mem_ker, Matrix.toLin'_apply, hmat, Matrix.smul_mulVec] at hu
      have h0 := (mul_eq_zero.mp (by
        have := congrFun hu 1
        simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
          Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero, Pi.zero_apply] at this
        exact this)).resolve_left hh1_f
      rw [show u = u 1 • ![1, 1] by
        ext i; fin_cases i <;> [simpa using (by linarith : u 0 = u 1); simp]]
      exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    rw [hker_span, finrank_span_singleton (fun h0 ↦ by simpa using congrFun h0 0)]
  have hb_ne : deriv b 0 ≠ 0 := by
    rw [hb_deriv]; exact div_ne_zero (mul_ne_zero (by norm_num) hxlam) hxx
  have hcol_notMem : deriv b 0 • firstCol fig3W2.outLaplacian ∉ LinearMap.range
      (dropFirstSubmatrix (fderiv ℝ g (0, 0) (1, 0) • (1 : Matrix (Fin 3) (Fin 3) ℝ) +
        fderiv ℝ h (0, 0, 0) (1, 0, 0) • fig3W2.outLaplacian)).toLin' := by
    rintro ⟨u, hu⟩
    rw [Matrix.toLin'_apply, hmat, Matrix.smul_mulVec, firstCol_fig3W2_outLaplacian] at hu
    have h0 := congrFun hu 0; have h1 := congrFun hu 1
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    exact hb_ne (by linarith : deriv b 0 = 0)
  obtain ⟨x₂Curve, z_lam, hx₂_cd, hz_lam_cd, hx₂_0, hz_lam0, hx₂_coord, hz_ev, -, hz_lam1,
    hderiv_x₂, hx₂_2_0, hsnd, -⟩ :=
    exists_fold_implicit_curve fig3W2 hdiff hg hh hg0 hh1_f hb0 hb_cd hrank hcol_notMem hv_ker
      (e := 0) (by simp)
  have hH_eq := (hessianQuadH_fig3W2 hdiff hg hh).1
  have hderiv_x₂' : deriv x₂Curve 0 = ![1, 1] := by rw [hderiv_x₂]; ext i; fin_cases i <;> simp
  have hv1 : ((![1, 1] : Fin 2 → ℝ) 0)⁻¹ • (![1, 1] : Fin 2 → ℝ) = ![1, 1] := by
    ext i; fin_cases i <;> simp
  have hsnd0 := congrFun hsnd 0; have hsnd1 := congrFun hsnd 1
  rw [hmat, Matrix.smul_mulVec, firstCol_fig3W2_outLaplacian, hv1, hH_eq] at hsnd0 hsnd1
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, hx₂_2_0,
    mul_zero, zero_add, Pi.zero_apply] at hsnd0 hsnd1
  have hx5_zero : iteratedDeriv 2 x₂Curve 0 1 = 0 :=
    (mul_eq_zero.mp (by linarith :
      3 * fderiv ℝ h (0, 0, 0) (1, 0, 0) * iteratedDeriv 2 x₂Curve 0 1 = 0)).resolve_left
      (mul_ne_zero three_ne_zero hh1_f)
  have hx₂_2_1 : iteratedDeriv 2 (fun t ↦ x₂Curve t 1) 0 = 0 := by
    let p1 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) 1
    exact (iteratedDeriv_two_clm_comp p1 hx₂_cd).trans (by simp [p1, hx5_zero])
  have hz_lam2_eq : iteratedDeriv 2 z_lam 0 =
      -((iteratedDeriv 2 (fun x ↦ g (x, 0)) 0 + iteratedDeriv 2 (fun u ↦ h (u, 0, 0)) 0) ^ 2) /
        (2 * deriv (fun u ↦ h (u, 0, 0)) 0 *
          (deriv (fun p ↦ deriv (fun x ↦ g (x, p)) 0) 0 +
            deriv (fun p ↦ deriv (fun u ↦ h (u, 0, p)) 0) 0)) := by
    simp only [hx5_zero, mul_zero, add_zero] at hsnd1; rw [hb_deriv, hh_f] at hsnd1
    have hden : 2 * deriv (fun u ↦ h (u, 0, 0)) 0 *
        (deriv (fun p ↦ deriv (fun x ↦ g (x, p)) 0) 0 +
          deriv (fun p ↦ deriv (fun u ↦ h (u, 0, p)) 0) 0) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero hh1) hxlam
    field_simp [hxx, hden] at hsnd1 ⊢; linarith
  exact ⟨x₂Curve, z_lam, hx₂_cd, hz_lam_cd, hx₂_0, hz_lam0, hx₂_coord, hz_ev, hz_lam1,
    hderiv_x₂', hx₂_2_1, hz_lam2_eq⟩

/-- For `fig3W1` and `fig3W2` under `g_x + h₁ = 0` with `h₁ ≠ 0`, `g_{xx} + h_{11} ≠ 0`, and
`g_{xλ} + h_{1λ} ≠ 0` (`L1683–1761`), the transcritical branch `(0, b(λ), b(λ))` extends to two
distinct `√|λ|`-rate fold bifurcation branches of `F^{N₁ ∘ N₂}` on `[0, δ)` (when `z''_λ(0) > 0`,
i.e. `h₁ (g_{xλ} + h_{1λ}) < 0`) or `(-δ, 0]` (when `z''_λ(0) < 0`, i.e.
`h₁ (g_{xλ} + h_{1λ}) > 0`). -/
theorem exists_fig3_fold_branches {g : ℝ × ℝ → ℝ} {h : ℝ × ℝ × ℝ → ℝ}
    (hdiff : IsDiffusive h) (hg : ContDiffAt ℝ 3 g (0, 0)) (hh : ContDiffAt ℝ 3 h (0, 0, 0))
    (hg0 : ∀ᶠ p in 𝓝 (0 : ℝ), g (0, p) = 0)
    (hcond : deriv (fun x ↦ g (x, 0)) 0 + deriv (fun u ↦ h (u, 0, 0)) 0 = 0)
    (hh1 : deriv (fun u ↦ h (u, 0, 0)) 0 ≠ 0)
    (hxx : iteratedDeriv 2 (fun x ↦ g (x, 0)) 0 + iteratedDeriv 2 (fun u ↦ h (u, 0, 0)) 0 ≠ 0)
    (hxlam : deriv (fun p ↦ deriv (fun x ↦ g (x, p)) 0) 0 +
      deriv (fun p ↦ deriv (fun u ↦ h (u, 0, p)) 0) 0 ≠ 0) :
    ∃ (δ : ℝ) (D₂ : Set ℝ) (b : ℝ → ℝ) (b₂₁ b₂₂ : ℝ → Fin 2 → ℝ),
      0 < δ ∧ ContDiffOn ℝ 2 b (Set.Ioo (-δ) δ) ∧ b 0 = 0 ∧ deriv b 0 ≠ 0 ∧
      ((deriv (fun u ↦ h (u, 0, 0)) 0 *
          (deriv (fun p ↦ deriv (fun x ↦ g (x, p)) 0) 0 +
            deriv (fun p ↦ deriv (fun u ↦ h (u, 0, p)) 0) 0) < 0 ∧ D₂ = Set.Ico 0 δ) ∨
        (0 < deriv (fun u ↦ h (u, 0, 0)) 0 *
          (deriv (fun p ↦ deriv (fun x ↦ g (x, p)) 0) 0 +
            deriv (fun p ↦ deriv (fun u ↦ h (u, 0, p)) 0) 0) ∧ D₂ = Set.Ioc (-δ) 0)) ∧
      IsBifurcationBranch (admissibleSystem (coalesceMatrix fig3W1 fig3W2) g h)
        D₂ (fun lam ↦ joinVec ![0, b lam] (b lam) (b₂₁ lam)) ∧
      IsBifurcationBranch (admissibleSystem (coalesceMatrix fig3W1 fig3W2) g h)
        D₂ (fun lam ↦ joinVec ![0, b lam] (b lam) (b₂₂ lam)) ∧
      (∀ lam ∈ D₂ \ {0}, b₂₁ lam ≠ b₂₂ lam) ∧
      ∀ d : Fin 2, ∃ c > (0 : ℝ),
        Tendsto (fun lam ↦ |b₂₁ lam d| / Real.sqrt |lam|) (𝓝[D₂ \ {0}] 0) (𝓝 c) ∧
        Tendsto (fun lam ↦ |b₂₂ lam d| / Real.sqrt |lam|) (𝓝[D₂ \ {0}] 0) (𝓝 c) := by
  obtain ⟨ε, b, hε, hb_cd, hb0, hb_deriv, hb_deriv_ne, -, hb_bif, -, -⟩ :=
    exists_fig3_transcritical_branch hdiff hg hh hg0 hcond hh1 hxx hxlam
  obtain ⟨x₂Curve, z_lam, hx₂_cd, hz_lam_cd, hx₂_0, hz_lam0, hx₂_coord, hz_ev, hz_lam1,
    hderiv_x₂, -, hz_lam2_eq⟩ :=
    fig3_fold_implicit_derivs hdiff (hg.of_le (by norm_num)) (hh.of_le (by norm_num)) hg0 hcond
      hh1 hxx hxlam hb0 (hb_cd.contDiffAt (isOpen_Ioo.mem_nhds ⟨neg_lt_zero.mpr hε, hε⟩)) hb_deriv
  have hz_lam2_ne : iteratedDeriv 2 z_lam 0 ≠ 0 := by
    rw [hz_lam2_eq]; exact div_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 hxx))
      (mul_ne_zero (mul_ne_zero two_ne_zero hh1) hxlam)
  have hb_snoc : IsBifurcationBranch (admissibleSystem fig3W1 g h) (Set.Ioo (-ε) ε)
      (fun lam ↦ Fin.snoc (α := fun _ ↦ ℝ) ![0, b lam] (b lam)) := by
    convert hb_bif using 1; ext p i; fin_cases i <;> rfl
  obtain ⟨δ, D₂, b₂₁, b₂₂, hδ, hD₂_sub, hD₂_sign, hb₂₁, hb₂₂, hne, hrate⟩ :=
    exists_fold_branches_of_implicit_curve fig3W1 isFFCN_fig3W2 hdiff hb_snoc
      (v := ![1, 1]) (e := 0) (by simp) hx₂_cd hz_lam_cd hx₂_0 hz_lam0 hx₂_coord hz_ev hz_lam1
      (by simpa using hderiv_x₂) hz_lam2_ne
      ⟨fun _ ↦ ⟨ε, hε, fun l hl ↦ ⟨by linarith [hl.1], hl.2⟩⟩,
        fun _ ↦ ⟨ε, hε, fun l hl ↦ ⟨hl.1, by linarith [hl.2]⟩⟩⟩
  rw [Set.inter_eq_right.mpr hD₂_sub] at hb₂₁ hb₂₂
  have hδε : δ ≤ ε := by
    by_contra hlt; push Not at hlt
    rcases hD₂_sign with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact lt_irrefl ε (hD₂_sub (show ε ∈ Set.Ico 0 δ from ⟨hε.le, hlt⟩)).2
    · exact lt_irrefl (-ε) (hD₂_sub (show -ε ∈ Set.Ioc (-δ) 0 from
        ⟨neg_lt_neg hlt, neg_nonpos.mpr hε.le⟩)).1
  have hsign_aux := mul_sign_of_neg_div (sq_pos_of_ne_zero hxx) two_pos
    (a := deriv (fun u ↦ h (u, 0, 0)) 0) (b := deriv (fun p ↦ deriv (fun x ↦ g (x, p)) 0) 0 +
      deriv (fun p ↦ deriv (fun u ↦ h (u, 0, p)) 0) 0)
  refine ⟨δ, D₂, b, b₂₁, b₂₂, hδ, hb_cd.mono fun p hp ↦ ⟨by linarith [hp.1], by linarith [hp.2]⟩,
    hb0, hb_deriv_ne, ?_, hb₂₁, hb₂₂, hne, fun d ↦ hrate d (by fin_cases d <;> simp)⟩
  rcases hD₂_sign with ⟨hpos, rfl⟩ | ⟨hneg, rfl⟩
  · exact .inl ⟨hsign_aux.1 (hz_lam2_eq ▸ hpos), rfl⟩
  · exact .inr ⟨hsign_aux.2 (hz_lam2_eq ▸ hneg), rfl⟩

/-- Explicit counterexample to the sign error in `main.tex:1756,1760` for Example
`\label{exam:ex_gener_4b}`: taking `g(x, p) = (-1 + p) * x + x ^ 2 / 2` and `h(u, v, p) = u - v`,
we have `h₁ = 1 > 0`, `g_{xλ} + h_{1λ} = 1 > 0`, `g_{xx} + h_{11} = 1 ≠ 0`, and `b(p) = -2 p`, so
`main.tex:1756,1760` predicts `z''_λ(0) = +1/2 > 0` and fold branches on `p ≥ 0`; yet the true
second derivative is `z''_λ(0) = -1/2 < 0`, and `tailSystem fig3W2 g h (-2 p, ![x₄, x₅], p) = 0`
has no solutions with `0 < p < 2` and `|x₄|, |x₅| < 1`. -/
theorem fig3_fold_direction_counterexample :
    let g : ℝ × ℝ → ℝ := fun q ↦ (-1 + q.2) * q.1 + q.1 ^ 2 / 2
    let h : ℝ × ℝ × ℝ → ℝ := fun q ↦ q.1 - q.2.1
    IsDiffusive h ∧ deriv (fun u ↦ h (u, 0, 0)) 0 = 1 ∧
      (deriv (fun p ↦ deriv (fun x ↦ g (x, p)) 0) 0 +
        deriv (fun p ↦ deriv (fun u ↦ h (u, 0, p)) 0) 0) = 1 ∧
      (iteratedDeriv 2 (fun x ↦ g (x, 0)) 0 + iteratedDeriv 2 (fun u ↦ h (u, 0, 0)) 0) = 1 ∧
      (∀ (x₄ x₅ p : ℝ), tailSystem fig3W2 g h (-2 * p, ![x₄, x₅], p) = 0 →
        6 * p + p * (x₄ + 2 * x₅) + x₄ ^ 2 / 2 + x₅ ^ 2 = 0) ∧
      (∀ p ∈ Set.Ioo (0 : ℝ) 2, ∀ x₄ ∈ Set.Ioo (-1 : ℝ) 1, ∀ x₅ ∈ Set.Ioo (-1 : ℝ) 1,
        tailSystem fig3W2 g h (-2 * p, ![x₄, x₅], p) ≠ 0) := by
  intro g h; obtain ⟨hdiff, hh1, hxlam, hxx⟩ := quad_counterexample_derivs (-1) 1
  rw [one_mul] at hxlam hxx
  have hquad (x₄ x₅ p : ℝ) (hz : tailSystem fig3W2 g h (-2 * p, ![x₄, x₅], p) = 0) :
      6 * p + p * (x₄ + 2 * x₅) + x₄ ^ 2 / 2 + x₅ ^ 2 = 0 := by
    have h0 := congrFun hz 0; have h1 := congrFun hz 1
    simp [tailSystem_apply, Fin.sum_univ_two, fig3W2_apply, g, h] at h0 h1; linarith
  refine ⟨hdiff, hh1, hxlam, hxx, hquad, fun p hp x₄ hx₄ x₅ hx₅ hz ↦ ?_⟩
  have hq := hquad x₄ x₅ p hz; have hp0 : 0 < p := hp.1
  nlinarith [hx₄.1, hx₄.2, hx₅.1, hx₅.2, sq_nonneg x₄, sq_nonneg x₅]

end Fig3Example

end Papers.arxiv_2311_13506
