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

public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2311_13506.LyapunovSchmidtTail

import PaperLib.Analysis.Bifurcation.ScalarNormalForm
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FinCases
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import Papers.arxiv_2311_13506.BifurcationFold
import TauCeti.Analysis.Calculus.Deriv.Second
import TauCeti.Analysis.Calculus.ImplicitFunctionTheorem
import TauCeti.Analysis.Calculus.ParametricFDeriv
import TauCeti.Analysis.Calculus.SecondDerivative

/-!
# Shared-Eigenvalue Bifurcation Extensions and Degenerate Hessian Pitchforks

Formalization of the shared-eigenvalue bifurcation extension theorems and degenerate-Hessian
pitchfork reparametrization for feedforward coalescence networks `N = N₁ ∘ N₂` when
`b_c'(0) L_{N₂}^c ∈ Im(\underline{\overline{J}}_F^{N₂})` under standard Lean axioms.

## Main declarations

- `bc_zero_of_isEquilibriumBranch`: basepoint vanishing `b_c 0 = 0` along equilibrium branches.
- `prop_extbif2_of_eventually_reduced_zero`: transcritical shared-eigenvalue extension theorem when
  `ψ(λ, 0) = 0` near `0`.
- `prop_extbif2_of_bc_eventually_zero`: shared-eigenvalue extension when `b_c =ᶠ[𝓝 0] 0` (holding
  even when `L_{N₂}^c ∉ Im(\underline{\overline{J}}_F^{N₂})`).
- `prop_extbif2_of_morse_condition`: general nondegenerate shared-eigenvalue extension under the
  hyperbolic Morse discriminant condition `ψ_{yλ}(0, 0)² - ψ_{yy}(0, 0) ψ_{λλ}(0, 0) > 0`.
- `remark_L1971_lambda_curve`, `remark_L1971_pitchfork_extension`: implicit `Λ(y)` curve and
  three-branch extension (`b₂₀` plus two one-sided `√|λ|`-rate branches `b₂₁, b₂₂`) when
  `H ∈ Im(\underline{\overline{J}}_F^{N₂})` and `ψ_{yyy}(0, 0) ≠ 0`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2311.13506v1`, Section 3.2,
L1864–2023):
- `\label{prop:extbif2}` (L1864–1885): `prop_extbif2_of_eventually_reduced_zero`,
  `prop_extbif2_of_morse_condition`, and `prop_extbif2_counterexample_no_extension`.
- Vanishing-`b_c` observation (L1953–1969): `prop_extbif2_of_bc_eventually_zero`.
- Degenerate-Hessian remark and `√|λ|` pitchfork reparametrization (L1971–2023):
  `remark_L1971_lambda_curve` and `remark_L1971_pitchfork_extension`.

## Formalization Notes

In `arXiv:2311.13506v1`, the proof of Proposition 3.18 (`\label{prop:extbif2}`, L1841–1845) writes
`\overline{F}^{N₂}_{λ^j x_c^i} = h_{x^i λ^j} L_{N₂}^c` and infers `ψ_{λ^k} = 0` from
`L_{N₂}^c ∈ Im(\underline{\overline{J}}_F^{N₂})`. While `ψ_λ(0, 0) = 0` holds, for `k ≥ 2` the
second derivative `φ_{λλ}(0, 0)` also receives quadratic contributions from
`D²_{x₂} φ(W_λ, W_λ)` and `(b_c'(0))² h_{yy}(0, 0, 0) L_{N₂}^c`, so `ψ_{λλ}(0, 0)` need not vanish
when `b_c''(0) ≠ 0` and `L_{N₂}^c ∉ Im` or when `W_λ ≠ 0`. When
`ψ_{yλ}(0, 0)² - ψ_{yy}(0, 0) ψ_{λλ}(0, 0) < 0`, the origin is an isolated elliptic zero of `ψ`:
`prop_extbif2_counterexample_no_extension` exhibits connected nonnegative-weight networks with
polynomial `g, h` admitting no equilibrium extension of `(b₁, b_c)`, while
`prop_extbif2_of_eventually_reduced_zero` and `prop_extbif2_of_morse_condition` establish the
sharp repaired theorems.
-/

public section

namespace Papers.arxiv_2311_13506

open Filter Matrix Polynomial Set Topology
open scoped ContDiff

/-! ### 1. Repaired Shared-Eigenvalue Extension Theorems -/

section RepairedPropExtBif2

/-- The coalescence coordinate of an equilibrium branch vanishes at `λ = 0`. -/
theorem bc_zero_of_isEquilibriumBranch {m₁ : ℕ}
    {F : (Fin (m₁ + 1) → ℝ) × ℝ → Fin (m₁ + 1) → ℝ} {D : Set ℝ}
    {b₁ : ℝ → Fin m₁ → ℝ} {b_c : ℝ → ℝ}
    (hb : IsEquilibriumBranch F D (fun lam ↦ Fin.snoc (α := fun _ ↦ ℝ) (b₁ lam) (b_c lam))) :
    b_c 0 = 0 := by
  simpa using congrFun hb.2.1 (Fin.last m₁)

private lemma exists_transcritical_tail_branches {m₂ : ℕ}
    (W₂ : Matrix (Fin (m₂ + 1)) (Fin (m₂ + 1)) ℝ)
    {g : ℝ × ℝ → ℝ} {h : ℝ × ℝ × ℝ → ℝ} (hdiff : IsDiffusive h)
    (hg : ContDiffAt ℝ 2 g (0, 0)) (hh : ContDiffAt ℝ 2 h (0, 0, 0)) (hg0 : g (0, 0) = 0)
    {b_c : ℝ → ℝ} (hbc_cd : ContDiffAt ℝ 2 b_c 0) (hbc0 : b_c 0 = 0)
    {μ : ℝ} {v vstar : Fin m₂ → ℝ}
    (hcond : fderiv ℝ g (0, 0) (1, 0) + μ * fderiv ℝ h (0, 0, 0) (1, 0, 0) = 0)
    (hh1 : fderiv ℝ h (0, 0, 0) (1, 0, 0) ≠ 0)
    (hmult : (dropFirstSubmatrix W₂.outLaplacian).charpoly.rootMultiplicity μ = 1)
    (hv0 : v ≠ 0) (hv : dropFirstSubmatrix W₂.outLaplacian *ᵥ v = μ • v)
    (hvstar0 : vstar ≠ 0) (hvstar : (dropFirstSubmatrix W₂.outLaplacian)ᵀ *ᵥ vstar = μ • vstar)
    (hH : hessianQuadH W₂ g h v ∉ LinearMap.range (tailJacobianMatrix W₂ g h).toLin')
    (hpsi_ylam : deriv (fun lam ↦ deriv (fun y ↦
      tailReducedPsi 2 W₂ g h b_c μ v vstar (by decide) hg hh hdiff hbc_cd hbc0
        hcond hh1 hmult hv0 hv hvstar0 hvstar (lam, y)) 0) 0 ≠ 0)
    (hpsi_triv : ∀ᶠ lam in 𝓝 (0 : ℝ),
      tailReducedPsi 2 W₂ g h b_c μ v vstar (by decide) hg hh hdiff hbc_cd hbc0
        hcond hh1 hmult hv0 hv hvstar0 hvstar (lam, 0) = 0) :
    ∃ δ > (0 : ℝ), ∃ b₂₁ b₂₂ : ℝ → Fin m₂ → ℝ,
      ContDiffOn ℝ 1 b₂₁ (Ioo (-δ) δ) ∧ ContDiffOn ℝ 1 b₂₂ (Ioo (-δ) δ) ∧
      b₂₁ 0 = 0 ∧ b₂₂ 0 = 0 ∧
      (∀ lam ∈ Ioo (-δ) δ, tailSystem W₂ g h (b_c lam, b₂₁ lam, lam) = 0) ∧
      (∀ lam ∈ Ioo (-δ) δ, tailSystem W₂ g h (b_c lam, b₂₂ lam, lam) = 0) ∧
      (∀ lam ∈ Ioo (-δ) δ, lam ≠ 0 → b₂₁ lam ≠ b₂₂ lam) ∧
      deriv b₂₂ 0 ≠ 0 ∧
      (∀ lam ∈ Ioo (-δ) δ, b₂₁ lam =
        tailComplementW 2 W₂ g h b_c μ v vstar (by decide) hg hh hdiff hbc_cd hbc0
          hcond hh1 hmult hv0 hv hvstar0 hvstar (lam, 0)) := by
  let W := tailComplementW 2 W₂ g h b_c μ v vstar (by decide) hg hh hdiff hbc_cd hbc0
    hcond hh1 hmult hv0 hv hvstar0 hvstar
  let ψ := tailReducedPsi 2 W₂ g h b_c μ v vstar (by decide) hg hh hdiff hbc_cd hbc0
    hcond hh1 hmult hv0 hv hvstar0 hvstar
  obtain ⟨η₀, hη₀, ε₀, hε₀, hW_cd, hpsi_cd, _, hred_iff⟩ :=
    exists_rect_tailLyapunovSchmidt 2 W₂ g h b_c μ v vstar (by decide) hg hh hdiff hbc_cd hbc0
      hcond hh1 hmult hv0 hv hvstar0 hvstar hg0
  obtain ⟨r₁, hr₁, hr₁_ball⟩ := Metric.mem_nhds_iff.mp hpsi_triv
  let η₁ := min η₀ r₁
  have hη₁ : 0 < η₁ := lt_min hη₀ hr₁
  let Ω : Set (ℝ × ℝ) := Ioo (-η₁) η₁ ×ˢ Ioo (-ε₀) ε₀
  have hΩ_sub : Ω ⊆ Ioo (-η₀) η₀ ×ˢ Ioo (-ε₀) ε₀ := fun p hp ↦
    ⟨⟨by linarith [hp.1.1, min_le_left η₀ r₁], by linarith [hp.1.2, min_le_left η₀ r₁]⟩, hp.2⟩
  have hψ0 : ∀ lam : ℝ, (lam, (0 : ℝ)) ∈ Ω → ψ (lam, 0) = 0 := fun lam hlam ↦
    hr₁_ball (by
      simpa [Real.ball_eq_Ioo] using ⟨by linarith [hlam.1.1, min_le_right η₀ r₁],
        by linarith [hlam.1.2, min_le_right η₀ r₁]⟩)
  obtain ⟨ε₂, hε₂, δ, hδ, hsub_Ω, uBranch, huB_cd, huB0, huB_mem, huB_ne, huB_zero, _,
      _, huB_deriv, _, _, _⟩ :=
    Bifurcation.exists_transcritical_branch (isOpen_Ioo.prod isOpen_Ioo)
      (⟨⟨neg_lt_zero.mpr hη₁, hη₁⟩, ⟨neg_lt_zero.mpr hε₀, hε₀⟩⟩ : (0, (0 : ℝ)) ∈ Ω)
      (le_rfl : (1 : ℕ∞) ≤ 1) (by convert hpsi_cd.mono hΩ_sub; norm_num) hψ0
      (deriv_tailReducedPsi_y_zero 2 W₂ g h b_c μ v vstar (by decide) hg hh hdiff hbc_cd hbc0
        hcond hh1 hmult hv0 hv hvstar0 hvstar) hpsi_ylam
      ((deriv_deriv_tailReducedPsi_y_zero_ne_zero_iff 2 W₂ g h b_c μ v vstar le_rfl hg hh hdiff
        hbc_cd hbc0 hcond hh1 hmult hv0 hv hvstar0 hvstar).mpr hH)
  simp only [zero_sub, zero_add] at hsub_Ω huB_cd huB_mem huB_ne huB_zero
  let b₂₁ : ℝ → Fin m₂ → ℝ := fun lam ↦ W (lam, 0)
  let b₂₂ : ℝ → Fin m₂ → ℝ := fun lam ↦ uBranch lam • v + W (lam, uBranch lam)
  have h_in_rect : ∀ lam ∈ Ioo (-δ) δ, ∀ y ∈ Ioo (-ε₂) ε₂,
      (lam, y) ∈ Ioo (-η₀) η₀ ×ˢ Ioo (-ε₀) ε₀ := fun lam hlam y hy ↦ hΩ_sub (hsub_Ω ⟨hlam, hy⟩)
  have hb₂₁_cd : ContDiffOn ℝ 1 b₂₁ (Ioo (-δ) δ) :=
    (hW_cd.of_le (by norm_num)).comp (contDiffOn_id.prodMk contDiffOn_const)
      fun lam hlam ↦ h_in_rect lam hlam 0 ⟨neg_lt_zero.mpr hε₂, hε₂⟩
  have hb₂₂_cd : ContDiffOn ℝ 1 b₂₂ (Ioo (-δ) δ) :=
    (huB_cd.smul contDiffOn_const).add
      ((hW_cd.of_le (by norm_num)).comp (contDiffOn_id.prodMk huB_cd)
        fun lam hlam ↦ h_in_rect lam hlam (uBranch lam) (huB_mem lam hlam))
  have hb₂₁_0 : b₂₁ 0 = 0 :=
    tailComplementW_zero 2 W₂ g h b_c μ v vstar (by decide) hg hh hdiff hbc_cd hbc0
      hcond hh1 hmult hv0 hv hvstar0 hvstar
  have hb₂₂_deriv_ne : deriv b₂₂ 0 ≠ 0 := by
    have hW_diff := (contDiffAt_tailComplementW 2 W₂ g h b_c μ v vstar (by decide) hg hh hdiff
      hbc_cd hbc0 hcond hh1 hmult hv0 hv hvstar0 hvstar).differentiableAt (by norm_num)
    have huB_diffAt : DifferentiableAt ℝ uBranch 0 :=
      (huB_cd.contDiffAt (isOpen_Ioo.mem_nhds ⟨neg_lt_zero.mpr hδ, hδ⟩)).differentiableAt
        one_ne_zero
    have hW_comp : HasDerivAt (fun lam ↦ W (lam, uBranch lam))
        (fderiv ℝ W (0, 0) (1, deriv uBranch 0)) 0 := by
      have hW_fd : HasFDerivAt W (fderiv ℝ W (0, 0)) (0, uBranch 0) := by
        simpa [huB0] using hW_diff.hasFDerivAt
      exact hW_fd.comp_hasDerivAt 0 ((hasDerivAt_id (0 : ℝ)).prodMk huB_diffAt.hasDerivAt)
    have hb₂₂_hd : HasDerivAt b₂₂
        (deriv uBranch 0 • v + fderiv ℝ W (0, 0) (1, deriv uBranch 0)) 0 :=
      (huB_diffAt.hasDerivAt.smul_const v).add hW_comp
    have hWy0 : fderiv ℝ W (0, 0) (0, 1) = 0 :=
      fderiv_tailComplementW_apply_inr 2 W₂ g h b_c μ v vstar (by decide) hg hh hdiff
        hbc_cd hbc0 hcond hh1 hmult hv0 hv hvstar0 hvstar
    have hWlam_eq : fderiv ℝ W (0, 0) (1, 0) = deriv (fun lam ↦ W (lam, 0)) 0 :=
      ((hasDerivAt_parameterCurve hW_diff).congr_deriv (timeFDeriv_apply _ _ _)).deriv.symm
    have hfd_split : fderiv ℝ W (0, 0) (1, deriv uBranch 0) = deriv (fun lam ↦ W (lam, 0)) 0 := by
      rw [show ((1 : ℝ), deriv uBranch 0) = (1, 0) + deriv uBranch 0 • ((0 : ℝ), (1 : ℝ)) by
          ext <;> simp, map_add, map_smul, hWy0, smul_zero, add_zero, hWlam_eq]
    rw [hb₂₂_hd.deriv, hfd_split]
    intro h0
    have hdot := congrArg (v ⬝ᵥ ·) h0
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul, dotProduct_zero,
      dotProduct_deriv_tailComplementW_zero 2 W₂ g h b_c μ v vstar (by decide) hg hh hdiff
        hbc_cd hbc0 hcond hh1 hmult hv0 hv hvstar0 hvstar, add_zero, mul_eq_zero] at hdot
    exact hdot.elim huB_deriv (dotProduct_self_ne_zero_of_ne_zero hv0)
  have hb₂₂_0 : b₂₂ 0 = 0 := by
    change uBranch 0 • v + W (0, uBranch 0) = 0
    rw [huB0, zero_smul, zero_add]; exact hb₂₁_0
  refine ⟨δ, hδ, b₂₁, b₂₂, hb₂₁_cd, hb₂₂_cd, hb₂₁_0, hb₂₂_0,
    fun lam hlam ↦ ?_, fun lam hlam ↦ ?_, fun lam hlam hne heq ↦ ?_, hb₂₂_deriv_ne,
    fun _ _ ↦ rfl⟩
  · simpa [b₂₁, reducedTailPhi_apply] using
      (hred_iff (lam, 0) (h_in_rect lam hlam 0 ⟨neg_lt_zero.mpr hε₂, hε₂⟩)).mpr
        (hψ0 lam (hsub_Ω ⟨hlam, ⟨neg_lt_zero.mpr hε₂, hε₂⟩⟩))
  · simpa [b₂₂, reducedTailPhi_apply] using
      (hred_iff (lam, uBranch lam) (h_in_rect lam hlam (uBranch lam) (huB_mem lam hlam))).mpr
        (huB_zero lam hlam)
  · have hdot := congrArg (v ⬝ᵥ ·) heq
    have hd1 : v ⬝ᵥ W (lam, 0) = 0 := dotProduct_tailComplementW 2 W₂ g h b_c μ v vstar
      (by decide) hg hh hdiff hbc_cd hbc0 hcond hh1 hmult hv0 hv hvstar0 hvstar (lam, 0)
    have hd2 : v ⬝ᵥ W (lam, uBranch lam) = 0 := dotProduct_tailComplementW 2 W₂ g h b_c μ v
      vstar (by decide) hg hh hdiff hbc_cd hbc0 hcond hh1 hmult hv0 hv hvstar0 hvstar
      (lam, uBranch lam)
    dsimp only [b₂₁, b₂₂] at hdot
    rw [hd1, dotProduct_add, dotProduct_smul, smul_eq_mul, hd2, add_zero] at hdot
    exact (mul_eq_zero.mp hdot.symm).elim (huB_ne lam hlam hne)
      (dotProduct_self_ne_zero_of_ne_zero hv0)

/-- Shared-eigenvalue transcritical extension theorem in the invariant-axis regime: when
`ψ(λ, 0) = 0` near `λ = 0`, a `C²` bifurcation branch `(b₁, b_c)` of `F^{N₁}` extends to two
distinct `C¹` bifurcation branches `(b₁, b_c, b₂₁)` and `(b₁, b_c, b₂₂)` of `F^{N₁ ∘ N₂}` on
`D₁ ∩ (-δ, δ)`, with `b₂₂'(0) ≠ 0` and (when `b_c'(0) ≠ 0` and `L_{N₂}^c ≠ 0`) `b₂₁'(0) ≠ 0`. -/
theorem prop_extbif2_of_eventually_reduced_zero {m₁ m₂ : ℕ}
    (W₁ : Matrix (Fin (m₁ + 1)) (Fin (m₁ + 1)) ℝ)
    {W₂ : Matrix (Fin (m₂ + 1)) (Fin (m₂ + 1)) ℝ} (hff : IsFFCN W₂)
    {g : ℝ × ℝ → ℝ} {h : ℝ × ℝ × ℝ → ℝ} (hdiff : IsDiffusive h)
    (hg : ContDiffAt ℝ 2 g (0, 0)) (hh : ContDiffAt ℝ 2 h (0, 0, 0))
    (hg_triv : ∀ᶠ lam in 𝓝 (0 : ℝ), g (0, lam) = 0)
    {D₁ : Set ℝ} {b₁ : ℝ → Fin m₁ → ℝ} {b_c : ℝ → ℝ}
    (hb₁ : IsBifurcationBranch (admissibleSystem W₁ g h) D₁
      (fun lam ↦ Fin.snoc (α := fun _ ↦ ℝ) (b₁ lam) (b_c lam)))
    (hbc_cd : ContDiffAt ℝ 2 b_c 0)
    {μ : ℝ} {v vstar : Fin m₂ → ℝ}
    (hcond : fderiv ℝ g (0, 0) (1, 0) + μ * fderiv ℝ h (0, 0, 0) (1, 0, 0) = 0)
    (hh1 : fderiv ℝ h (0, 0, 0) (1, 0, 0) ≠ 0)
    (hmult : (dropFirstSubmatrix W₂.outLaplacian).charpoly.rootMultiplicity μ = 1)
    (hv0 : v ≠ 0) (hv : dropFirstSubmatrix W₂.outLaplacian *ᵥ v = μ • v)
    (hvstar0 : vstar ≠ 0) (hvstar : (dropFirstSubmatrix W₂.outLaplacian)ᵀ *ᵥ vstar = μ • vstar)
    (him : (deriv b_c 0) • firstCol W₂.outLaplacian ∈
      LinearMap.range (tailJacobianMatrix W₂ g h).toLin')
    (hH : hessianQuadH W₂ g h v ∉ LinearMap.range (tailJacobianMatrix W₂ g h).toLin')
    (hpsi_ylam : deriv (fun lam ↦ deriv (fun y ↦
      tailReducedPsi 2 W₂ g h b_c μ v vstar (by decide) hg hh hdiff hbc_cd
        (bc_zero_of_isEquilibriumBranch hb₁.1) hcond hh1 hmult hv0 hv hvstar0 hvstar
        (lam, y)) 0) 0 ≠ 0)
    (hpsi_triv : ∀ᶠ lam in 𝓝 (0 : ℝ),
      tailReducedPsi 2 W₂ g h b_c μ v vstar (by decide) hg hh hdiff hbc_cd
        (bc_zero_of_isEquilibriumBranch hb₁.1) hcond hh1 hmult hv0 hv hvstar0 hvstar
        (lam, 0) = 0) :
    ∃ δ > (0 : ℝ), ∃ b₂₁ b₂₂ : ℝ → Fin m₂ → ℝ,
      ContDiffOn ℝ 1 b₂₁ (Ioo (-δ) δ) ∧ ContDiffOn ℝ 1 b₂₂ (Ioo (-δ) δ) ∧
      IsBifurcationBranch (admissibleSystem (coalesceMatrix W₁ W₂) g h) (D₁ ∩ Ioo (-δ) δ)
        (fun lam ↦ joinVec (b₁ lam) (b_c lam) (b₂₁ lam)) ∧
      IsBifurcationBranch (admissibleSystem (coalesceMatrix W₁ W₂) g h) (D₁ ∩ Ioo (-δ) δ)
        (fun lam ↦ joinVec (b₁ lam) (b_c lam) (b₂₂ lam)) ∧
      (∀ lam ∈ Ioo (-δ) δ, lam ≠ 0 → b₂₁ lam ≠ b₂₂ lam) ∧
      deriv b₂₂ 0 ≠ 0 ∧
      (deriv b_c 0 ≠ 0 → firstCol W₂.outLaplacian ≠ 0 → deriv b₂₁ 0 ≠ 0) := by
  have hbc0 : b_c 0 = 0 := bc_zero_of_isEquilibriumBranch hb₁.1
  obtain ⟨δ, hδ, b₂₁, b₂₂, hb₂₁_cd, hb₂₂_cd, hb₂₁_0, hb₂₂_0, hb₂₁_tail, hb₂₂_tail, hb_ne,
      hb₂₂_der, hb₂₁_eq⟩ := exists_transcritical_tail_branches W₂ hdiff hg hh hg_triv.self_of_nhds
    hbc_cd hbc0 hcond hh1 hmult hv0 hv hvstar0 hvstar hH hpsi_ylam hpsi_triv
  refine ⟨δ, hδ, b₂₁, b₂₂, hb₂₁_cd, hb₂₂_cd,
    isBifurcationBranch_joinVec_of_left hff hdiff hb₁ hδ hb₂₁_0
      (hb₂₁_cd.continuousOn.mono Set.inter_subset_right) (fun lam hlam ↦ hb₂₁_tail lam hlam.2),
    isBifurcationBranch_joinVec_of_left hff hdiff hb₁ hδ hb₂₂_0
      (hb₂₂_cd.continuousOn.mono Set.inter_subset_right) (fun lam hlam ↦ hb₂₂_tail lam hlam.2),
    hb_ne, hb₂₂_der, fun hbc' hLc ↦ ?_⟩
  have hev_eq : b₂₁ =ᶠ[𝓝 (0 : ℝ)] fun lam ↦
      tailComplementW 2 W₂ g h b_c μ v vstar (by decide) hg hh hdiff hbc_cd hbc0
        hcond hh1 hmult hv0 hv hvstar0 hvstar (lam, 0) :=
    eventually_of_mem (Ioo_mem_nhds (neg_lt_zero.mpr hδ) hδ) fun lam hlam ↦ hb₂₁_eq lam hlam
  rw [hev_eq.deriv_eq]
  exact deriv_tailComplementW_lam_zero_ne_zero 2 W₂ g h b_c μ v vstar (by decide) hg hh hdiff
    hbc_cd hbc0 hcond hh1 hmult hv0 hv hvstar0 hvstar hg_triv him hbc' hLc

/-- Shared-eigenvalue extension when `b_c =ᶠ[𝓝 0] 0` along an equilibrium branch `(b₁, b_c)` of
`F^{N₁}`: `(b_c)'(0) L_{N₂}^c ∈ Im` holds automatically (even if `L_{N₂}^c ∉ Im`), `W(λ, 0) = 0`
and `ψ(λ, 0) = 0` near `0`, and `(b₁, b_c)` extends to `(b₁, b_c, 0)` and a `C¹` bifurcation
branch `(b₁, b_c, b₂₂)` on `D₁ ∩ (-δ, δ)` with `b₂₂'(0) ≠ 0`. -/
theorem prop_extbif2_of_bc_eventually_zero {m₁ m₂ : ℕ}
    (W₁ : Matrix (Fin (m₁ + 1)) (Fin (m₁ + 1)) ℝ)
    {W₂ : Matrix (Fin (m₂ + 1)) (Fin (m₂ + 1)) ℝ} (hff : IsFFCN W₂)
    {g : ℝ × ℝ → ℝ} {h : ℝ × ℝ × ℝ → ℝ} (hdiff : IsDiffusive h)
    (hg : ContDiffAt ℝ 2 g (0, 0)) (hh : ContDiffAt ℝ 2 h (0, 0, 0))
    (hg_triv : ∀ᶠ lam in 𝓝 (0 : ℝ), g (0, lam) = 0)
    {D₁ : Set ℝ} {b₁ : ℝ → Fin m₁ → ℝ} {b_c : ℝ → ℝ}
    (hb₁ : IsEquilibriumBranch (admissibleSystem W₁ g h) D₁
      (fun lam ↦ Fin.snoc (α := fun _ ↦ ℝ) (b₁ lam) (b_c lam)))
    (hbc_zero : b_c =ᶠ[𝓝 (0 : ℝ)] 0)
    {μ : ℝ}
    (hcond : fderiv ℝ g (0, 0) (1, 0) + μ * fderiv ℝ h (0, 0, 0) (1, 0, 0) = 0)
    (hh1 : fderiv ℝ h (0, 0, 0) (1, 0, 0) ≠ 0)
    (hmult : (dropFirstSubmatrix W₂.outLaplacian).charpoly.rootMultiplicity μ = 1)
    (hgx_lam : fderiv ℝ (fderiv ℝ g) (0, 0) (1, 0) (0, 1) +
      μ * fderiv ℝ (fderiv ℝ h) (0, 0, 0) (1, 0, 0) (0, 0, 1) ≠ 0)
    (hH_all : ∀ v : Fin m₂ → ℝ, v ≠ 0 → dropFirstSubmatrix W₂.outLaplacian *ᵥ v = μ • v →
      hessianQuadH W₂ g h v ∉ LinearMap.range (tailJacobianMatrix W₂ g h).toLin') :
    ∃ δ > (0 : ℝ), ∃ b₂₂ : ℝ → Fin m₂ → ℝ,
      ContDiffOn ℝ 1 b₂₂ (Ioo (-δ) δ) ∧
      IsEquilibriumBranch (admissibleSystem (coalesceMatrix W₁ W₂) g h) (D₁ ∩ Ioo (-δ) δ)
        (fun lam ↦ joinVec (b₁ lam) (b_c lam) 0) ∧
      IsBifurcationBranch (admissibleSystem (coalesceMatrix W₁ W₂) g h) (D₁ ∩ Ioo (-δ) δ)
        (fun lam ↦ joinVec (b₁ lam) (b_c lam) (b₂₂ lam)) ∧
      (∀ lam ∈ Ioo (-δ) δ, lam ≠ 0 → b₂₂ lam ≠ 0) ∧
      deriv b₂₂ 0 ≠ 0 := by
  obtain ⟨_, v, vstar, hv0, hv, hvstar0, hvstar, hvvstar, _, _⟩ :=
    exists_simple_eigenvectors_of_rootMultiplicity_eq_one
      (dropFirstSubmatrix W₂.outLaplacian) μ hmult
  have hbc_cd : ContDiffAt ℝ 2 b_c 0 :=
    (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq hbc_zero
  have hbc0 : b_c 0 = 0 := bc_zero_of_isEquilibriumBranch hb₁
  have hbc' : deriv b_c 0 = 0 := by rw [hbc_zero.deriv_eq]; exact deriv_const (0 : ℝ) (0 : ℝ)
  have hphi_triv : ∀ᶠ lam in 𝓝 (0 : ℝ), reducedTailPhi W₂ g h b_c (lam, 0) = 0 := by
    filter_upwards [hg_triv, hbc_zero] with lam hgl hbcl
    simp [reducedTailPhi_apply, hbcl, tailSystem_zero_right W₂ hdiff hgl]
  have hW_triv := eventually_tailComplementW_lam_zero_eq_zero 2 W₂ g h b_c μ v vstar (by decide)
    hg hh hdiff hbc_cd hbc0 hcond hh1 hmult hv0 hv hvstar0 hvstar hphi_triv
  have hpsi_triv := eventually_tailReducedPsi_lam_zero_eq_zero 2 W₂ g h b_c μ v vstar (by decide)
    hg hh hdiff hbc_cd hbc0 hcond hh1 hmult hv0 hv hvstar0 hvstar hphi_triv
  have hWlam0 : deriv (fun lam ↦
      tailComplementW 2 W₂ g h b_c μ v vstar (by decide) hg hh hdiff hbc_cd hbc0
        hcond hh1 hmult hv0 hv hvstar0 hvstar (lam, 0)) 0 = 0 := by
    rw [Filter.EventuallyEq.deriv_eq hW_triv]; exact deriv_const (0 : ℝ) (0 : Fin m₂ → ℝ)
  have hpsi_ylam : deriv (fun lam ↦ deriv (fun y ↦
      tailReducedPsi 2 W₂ g h b_c μ v vstar (by decide) hg hh hdiff hbc_cd hbc0
        hcond hh1 hmult hv0 hv hvstar0 hvstar (lam, y)) 0) 0 ≠ 0 := by
    rw [deriv_lam_deriv_y_tailReducedPsi_zero_eq_of_zero 2 W₂ g h b_c μ v vstar le_rfl hg hh hdiff
      hbc_cd hbc0 hcond hh1 hmult hv0 hv hvstar0 hvstar (.inl hbc'), hWlam0, map_zero,
      dotProduct_zero, zero_add]
    exact mul_ne_zero hgx_lam hvvstar
  obtain ⟨δ₀, hδ₀, b₂₁, b₂₂, _, hb₂₂_cd, _, hb₂₂_0, _, hb₂₂_tail, hb_ne, hb₂₂_der, hb₂₁_eq⟩ :=
    exists_transcritical_tail_branches W₂ hdiff hg hh hg_triv.self_of_nhds hbc_cd hbc0
      hcond hh1 hmult hv0 hv hvstar0 hvstar (hH_all v hv0 hv) hpsi_ylam hpsi_triv
  obtain ⟨r₂, hr₂, hr₂_ball⟩ := Metric.mem_nhds_iff.mp (hphi_triv.and hW_triv)
  let δ := min δ₀ r₂
  have hδ : 0 < δ := lt_min hδ₀ hr₂
  have hsub_δ : Ioo (-δ) δ ⊆ Ioo (-δ₀) δ₀ := fun lam hlam ↦
    ⟨by linarith [hlam.1, min_le_left δ₀ r₂], by linarith [hlam.2, min_le_left δ₀ r₂]⟩
  have hball_δ : ∀ lam ∈ Ioo (-δ) δ, lam ∈ Metric.ball (0 : ℝ) r₂ := fun lam hlam ↦ by
    simpa [Real.ball_eq_Ioo] using
      ⟨by linarith [hlam.1, min_le_right δ₀ r₂], by linarith [hlam.2, min_le_right δ₀ r₂]⟩
  have hb₂₁_zero : ∀ lam ∈ Ioo (-δ) δ, b₂₁ lam = 0 := fun lam hlam ↦
    (hb₂₁_eq lam (hsub_δ hlam)).trans (hr₂_ball (hball_δ lam hlam)).2
  refine ⟨δ, hδ, b₂₂, hb₂₂_cd.mono hsub_δ,
    isEquilibriumBranch_joinVec hff hdiff hb₁ Set.inter_subset_left (hb₁.1.inter_Ioo hδ) rfl
      continuousOn_const
      (fun lam hlam ↦ by simpa [reducedTailPhi_apply] using (hr₂_ball (hball_δ lam hlam.2)).1),
    isBifurcationBranch_joinVec_of_right hff hdiff hb₁ Set.inter_subset_left (hb₁.1.inter_Ioo hδ)
      hb₂₂_0 ((hb₂₂_cd.mono hsub_δ).continuousOn.mono Set.inter_subset_right)
      (fun lam hlam ↦ hb₂₂_tail lam (hsub_δ hlam.2))
      (fun lam hlam hne h0 ↦ hb_ne lam (hsub_δ hlam.2) hne ((hb₂₁_zero lam hlam.2).trans h0.symm)),
    fun lam hlam hne h0 ↦ hb_ne lam (hsub_δ hlam) hne ((hb₂₁_zero lam hlam).trans h0.symm),
    hb₂₂_der⟩

/-- General nondegenerate Morse shared-eigenvalue extension theorem: for `C³` `g, h, b_c` with
`H ∉ Im(\underline{\overline{J}}_F^{N₂})` and positive quadratic-jet discriminant
`ψ_{yλ}(0, 0)² - ψ_{yy}(0, 0) ψ_{λλ}(0, 0) > 0`, `(b₁, b_c)` extends to two distinct `C¹`
bifurcation branches `(b₁, b_c, b₂₁)` and `(b₁, b_c, b₂₂)` of `F^{N₁ ∘ N₂}` on `D₁ ∩ (-δ, δ)`,
both having nonzero derivative at `0` whenever `b_c'(0) ≠ 0` and `L_{N₂}^c ≠ 0`. -/
theorem prop_extbif2_of_morse_condition {m₁ m₂ : ℕ}
    (W₁ : Matrix (Fin (m₁ + 1)) (Fin (m₁ + 1)) ℝ)
    {W₂ : Matrix (Fin (m₂ + 1)) (Fin (m₂ + 1)) ℝ} (hff : IsFFCN W₂)
    {g : ℝ × ℝ → ℝ} {h : ℝ × ℝ × ℝ → ℝ} (hdiff : IsDiffusive h)
    (hg : ContDiffAt ℝ 3 g (0, 0)) (hh : ContDiffAt ℝ 3 h (0, 0, 0))
    (hg_triv : ∀ᶠ lam in 𝓝 (0 : ℝ), g (0, lam) = 0)
    {D₁ : Set ℝ} {b₁ : ℝ → Fin m₁ → ℝ} {b_c : ℝ → ℝ}
    (hb₁ : IsBifurcationBranch (admissibleSystem W₁ g h) D₁
      (fun lam ↦ Fin.snoc (α := fun _ ↦ ℝ) (b₁ lam) (b_c lam)))
    (hbc_cd : ContDiffAt ℝ 3 b_c 0)
    {μ : ℝ} {v vstar : Fin m₂ → ℝ}
    (hcond : fderiv ℝ g (0, 0) (1, 0) + μ * fderiv ℝ h (0, 0, 0) (1, 0, 0) = 0)
    (hh1 : fderiv ℝ h (0, 0, 0) (1, 0, 0) ≠ 0)
    (hmult : (dropFirstSubmatrix W₂.outLaplacian).charpoly.rootMultiplicity μ = 1)
    (hv0 : v ≠ 0) (hv : dropFirstSubmatrix W₂.outLaplacian *ᵥ v = μ • v)
    (hvstar0 : vstar ≠ 0) (hvstar : (dropFirstSubmatrix W₂.outLaplacian)ᵀ *ᵥ vstar = μ • vstar)
    (him : (deriv b_c 0) • firstCol W₂.outLaplacian ∈
      LinearMap.range (tailJacobianMatrix W₂ g h).toLin')
    (hH : hessianQuadH W₂ g h v ∉ LinearMap.range (tailJacobianMatrix W₂ g h).toLin')
    (hmorse : 0 <
      (deriv (fun lam ↦ deriv (fun y ↦
        tailReducedPsi 3 W₂ g h b_c μ v vstar (by decide) hg hh hdiff hbc_cd
          (bc_zero_of_isEquilibriumBranch hb₁.1) hcond hh1 hmult hv0 hv hvstar0 hvstar
          (lam, y)) 0) 0) ^ 2 -
      (deriv (deriv (fun y ↦
        tailReducedPsi 3 W₂ g h b_c μ v vstar (by decide) hg hh hdiff hbc_cd
          (bc_zero_of_isEquilibriumBranch hb₁.1) hcond hh1 hmult hv0 hv hvstar0 hvstar
          (0, y))) 0) *
      (deriv (deriv (fun lam ↦
        tailReducedPsi 3 W₂ g h b_c μ v vstar (by decide) hg hh hdiff hbc_cd
          (bc_zero_of_isEquilibriumBranch hb₁.1) hcond hh1 hmult hv0 hv hvstar0 hvstar
          (lam, 0))) 0)) :
    ∃ δ > (0 : ℝ), ∃ b₂₁ b₂₂ : ℝ → Fin m₂ → ℝ,
      ContDiffOn ℝ 1 b₂₁ (Ioo (-δ) δ) ∧ ContDiffOn ℝ 1 b₂₂ (Ioo (-δ) δ) ∧
      IsBifurcationBranch (admissibleSystem (coalesceMatrix W₁ W₂) g h) (D₁ ∩ Ioo (-δ) δ)
        (fun lam ↦ joinVec (b₁ lam) (b_c lam) (b₂₁ lam)) ∧
      IsBifurcationBranch (admissibleSystem (coalesceMatrix W₁ W₂) g h) (D₁ ∩ Ioo (-δ) δ)
        (fun lam ↦ joinVec (b₁ lam) (b_c lam) (b₂₂ lam)) ∧
      (∀ lam ∈ Ioo (-δ) δ, lam ≠ 0 → b₂₁ lam ≠ b₂₂ lam) ∧
      (deriv b_c 0 ≠ 0 → firstCol W₂.outLaplacian ≠ 0 →
        deriv b₂₁ 0 ≠ 0 ∧ deriv b₂₂ 0 ≠ 0) := by
  have hbc0 : b_c 0 = 0 := bc_zero_of_isEquilibriumBranch hb₁.1
  let W := tailComplementW 3 W₂ g h b_c μ v vstar (by decide) hg hh hdiff hbc_cd hbc0
    hcond hh1 hmult hv0 hv hvstar0 hvstar
  let ψ := tailReducedPsi 3 W₂ g h b_c μ v vstar (by decide) hg hh hdiff hbc_cd hbc0
    hcond hh1 hmult hv0 hv hvstar0 hvstar
  set ψyy := deriv (deriv (fun y ↦ ψ (0, y))) 0
  set ψylam := deriv (fun lam ↦ deriv (fun y ↦ ψ (lam, y)) 0) 0
  set ψlamlam := deriv (deriv (fun lam ↦ ψ (lam, 0))) 0
  have hψyy_ne : ψyy ≠ 0 :=
    (deriv_deriv_tailReducedPsi_y_zero_ne_zero_iff 3 W₂ g h b_c μ v vstar (by decide) hg hh hdiff
      hbc_cd hbc0 hcond hh1 hmult hv0 hv hvstar0 hvstar).mpr hH
  let s := Real.sqrt (ψylam ^ 2 - ψyy * ψlamlam)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hmorse
  have hs_sq : s ^ 2 = ψylam ^ 2 - ψyy * ψlamlam := Real.sq_sqrt (le_of_lt hmorse)
  let u₁ := (-ψylam - s) / ψyy
  let u₂ := (-ψylam + s) / ψyy
  have hu_ne : u₁ ≠ u₂ := fun heq ↦ by
    have hmul := congrArg (ψyy * ·) heq
    simp only [u₁, u₂, mul_div_cancel₀ _ hψyy_ne] at hmul; linarith
  have hu_root (u : ℝ) (hu : u = u₁ ∨ u = u₂) :
      (1 / 2 : ℝ) * (ψyy * u ^ 2 + 2 * ψylam * u + ψlamlam) = 0 := by
    have hlin : ψyy * u + ψylam = -s ∨ ψyy * u + ψylam = s := by
      rcases hu with rfl | rfl
      · left; dsimp [u₁]; rw [mul_div_cancel₀ _ hψyy_ne]; ring
      · right; dsimp [u₂]; rw [mul_div_cancel₀ _ hψyy_ne]; ring
    have hprod : ψyy * (ψyy * u ^ 2 + 2 * ψylam * u + ψlamlam) = 0 := by
      rcases hlin with h | h
      · have h2 : (ψyy * u + ψylam) ^ 2 = s ^ 2 := by rw [h, neg_sq]
        linear_combination h2 + hs_sq
      · have h2 : (ψyy * u + ψylam) ^ 2 = s ^ 2 := by rw [h]
        linear_combination h2 + hs_sq
    rw [(mul_eq_zero.mp hprod).resolve_left hψyy_ne, mul_zero]
  have hu_deriv_root (u : ℝ) (hu : u = u₁ ∨ u = u₂) : ψyy * u + ψylam ≠ 0 := by
    rcases hu with rfl | rfl <;> [dsimp [u₁]; dsimp [u₂]] <;>
      rw [mul_div_cancel₀ _ hψyy_ne] <;> linarith
  obtain ⟨η₀, hη₀, ε₀, hε₀, hW_cd, hpsi_cd, _, hred_iff⟩ :=
    exists_rect_tailLyapunovSchmidt 3 W₂ g h b_c μ v vstar (by decide) hg hh hdiff hbc_cd hbc0
      hcond hh1 hmult hv0 hv hvstar0 hvstar hg_triv.self_of_nhds
  let R := max |u₁| |u₂| + 1
  have hR_pos : 0 < R := by linarith [abs_nonneg u₁, le_max_left |u₁| |u₂|]
  let δ₀ := min η₀ (ε₀ / R)
  have hδ₀_pos : 0 < δ₀ := lt_min hη₀ (div_pos hε₀ hR_pos)
  let U : Set (ℝ × ℝ) := Ioo (-R) R ×ˢ Ioo (-δ₀) δ₀
  have hU_open : IsOpen U := isOpen_Ioo.prod isOpen_Ioo
  have hU_star : ∀ p ∈ U, ∀ t ∈ Icc (0 : ℝ) 1, (p.1, t * p.2) ∈ U :=
    fun ⟨_, _⟩ ⟨hu, hlam⟩ _ ht ↦
      ⟨hu, ⟨by nlinarith [hlam.1, hlam.2, ht.1, ht.2],
        by nlinarith [hlam.1, hlam.2, ht.1, ht.2]⟩⟩
  have hblow_mem : ∀ p ∈ U, (p.2, p.2 * p.1) ∈ Ioo (-η₀) η₀ ×ˢ Ioo (-ε₀) ε₀ := by
    rintro ⟨u, lam⟩ ⟨hu, hlam⟩
    have hlam_abs : |lam| < δ₀ := abs_lt.mpr hlam
    have hprod : |lam * u| < ε₀ := by
      rw [abs_mul]
      calc |lam| * |u| ≤ |lam| * R := mul_le_mul_of_nonneg_left (abs_lt.mpr hu).le (abs_nonneg _)
        _ < (ε₀ / R) * R := mul_lt_mul_of_pos_right (hlam_abs.trans_le (min_le_right _ _)) hR_pos
        _ = ε₀ := div_mul_cancel₀ _ hR_pos.ne'
    exact ⟨abs_lt.mp (hlam_abs.trans_le (min_le_left _ _)), abs_lt.mp hprod⟩
  let F₀ : ℝ × ℝ → ℝ := fun p ↦ ψ (p.2, p.2 * p.1)
  have hF₀_cd : ContDiffOn ℝ 3 F₀ U :=
    hpsi_cd.comp (contDiffOn_snd.prodMk (contDiffOn_snd.mul contDiffOn_fst)) hblow_mem
  have hF₀_0 : ∀ u : ℝ, F₀ (u, 0) = 0 := fun u ↦ by
    dsimp only [F₀, ψ]; rw [zero_mul]
    exact tailReducedPsi_zero 3 W₂ g h b_c μ v vstar (by decide) hg hh hdiff hbc_cd hbc0
      hcond hh1 hmult hv0 hv hvstar0 hvstar hg_triv.self_of_nhds
  let F₁ : ℝ × ℝ → ℝ := Bifurcation.dividedSlope F₀
  have hF₁_cd : ContDiffOn ℝ 2 F₁ U :=
    Bifurcation.contDiffOn_dividedSlope (k := 2) hU_open hU_star (by convert hF₀_cd; norm_num)
  have hF₁_0 : ∀ u : ℝ, F₁ (u, 0) = 0 := fun u ↦ by
    dsimp only [F₁]; rw [Bifurcation.dividedSlope_zero_right]
    have hpsi_diff := (contDiffAt_tailReducedPsi 3 W₂ g h b_c μ v vstar (by decide) hg hh hdiff
      hbc_cd hbc0 hcond hh1 hmult hv0 hv hvstar0 hvstar).differentiableAt (by norm_num)
    have hc : HasDerivAt (fun lam : ℝ ↦ F₀ (u, lam)) (fderiv ℝ ψ (0, 0) (1, u)) 0 := by
      have hp : HasFDerivAt ψ (fderiv ℝ ψ (0, 0)) (0, (0 : ℝ) * u) := by
        simpa [zero_mul] using hpsi_diff.hasFDerivAt
      exact hp.comp_hasDerivAt 0
        ((hasDerivAt_id (0 : ℝ)).prodMk (by simpa using (hasDerivAt_id (0 : ℝ)).mul_const u))
    have hψy0 := deriv_tailReducedPsi_y_zero 3 W₂ g h b_c μ v vstar (by decide) hg hh hdiff
      hbc_cd hbc0 hcond hh1 hmult hv0 hv hvstar0 hvstar
    have hψlam0 := deriv_tailReducedPsi_lam_zero_eq_zero 3 W₂ g h b_c μ v vstar (by decide)
      hg hh hdiff hbc_cd hbc0 hcond hh1 hmult hv0 hv hvstar0 hvstar hg_triv him
    have hfd_lam : fderiv ℝ ψ (0, 0) (1, 0) = 0 := by
      have hd := (TauCeti.hasDerivAt_parameterCurve_uncurry (u := fun lam y ↦ ψ (lam, y))
        hpsi_diff).deriv
      change deriv (fun lam ↦ ψ (lam, 0)) 0 = fderiv ℝ ψ (0, 0) (1, 0) at hd
      exact hd.symm.trans hψlam0
    have hfd_y : fderiv ℝ ψ (0, 0) (0, 1) = 0 := by
      have hd := (TauCeti.hasDerivAt_timeSlice_uncurry (u := fun lam y ↦ ψ (lam, y))
        hpsi_diff).deriv
      change deriv (fun y ↦ ψ (0, y)) 0 = fderiv ℝ ψ (0, 0) (0, 1) at hd
      exact hd.symm.trans hψy0
    rw [hc.deriv, show ((1 : ℝ), u) = (1, 0) + u • ((0 : ℝ), (1 : ℝ)) by ext <;> simp,
      map_add, map_smul, hfd_lam, hfd_y]; simp
  let F₂ : ℝ × ℝ → ℝ := Bifurcation.dividedSlope F₁
  have hF₂_cd : ContDiffOn ℝ 1 F₂ U :=
    Bifurcation.contDiffOn_dividedSlope (k := 1) hU_open hU_star (by convert hF₁_cd; norm_num)
  have hψ_fac : ∀ u lam : ℝ, (u, lam) ∈ U → ψ (lam, lam * u) = lam ^ 2 * F₂ (u, lam) := by
    intro u lam hp
    have h1 := Bifurcation.eq_mul_dividedSlope hU_open (hF₀_cd.of_le (by norm_num))
      (hU_star (u, lam) hp) (hF₀_0 u)
    have h2 := Bifurcation.eq_mul_dividedSlope hU_open (hF₁_cd.of_le (by norm_num))
      (hU_star (u, lam) hp) (hF₁_0 u)
    change F₀ (u, lam) = lam * F₁ (u, lam) at h1
    change F₁ (u, lam) = lam * F₂ (u, lam) at h2
    calc ψ (lam, lam * u) = F₀ (u, lam) := rfl
      _ = lam * (lam * F₂ (u, lam)) := by rw [h1, h2]
      _ = lam ^ 2 * F₂ (u, lam) := by ring
  have hF₂_base : ∀ u ∈ Ioo (-R) R,
      F₂ (u, 0) = (1 / 2 : ℝ) * (ψyy * u ^ 2 + 2 * ψylam * u + ψlamlam) := by
    intro u hu
    have huU : (u, (0 : ℝ)) ∈ U := ⟨hu, ⟨neg_lt_zero.mpr hδ₀_pos, hδ₀_pos⟩⟩
    dsimp only [F₂]
    rw [Bifurcation.dividedSlope_zero_right, Bifurcation.deriv_dividedSlope_snd_zero hU_open
      (hF₀_cd.of_le (by norm_num)) huU, smul_eq_mul]
    have hpsi2 : ContDiffAt ℝ 2 ψ (0, 0) := (contDiffAt_tailReducedPsi 3 W₂ g h b_c μ v vstar
      (by decide) hg hh hdiff hbc_cd hbc0 hcond hh1 hmult hv0 hv hvstar0 hvstar).of_le
        (by decide)
    have hγ : deriv (fun lam : ℝ ↦ (lam, lam * u)) = fun _ ↦ (1, u) := funext fun lam ↦
      ((hasDerivAt_id lam).prodMk (by simpa using (hasDerivAt_id lam).mul_const u)).deriv
    have hd1 : deriv (fun lam : ℝ ↦ (lam, lam * u)) 0 = (1, u) := congrFun hγ 0
    have hd2 : iteratedDeriv 2 (fun lam : ℝ ↦ (lam, lam * u)) 0 = 0 := by
      rw [iteratedDeriv_succ, iteratedDeriv_one, hγ, deriv_const]
    have hcomp2 := TauCeti.iteratedDeriv_two_comp (by simpa using hpsi2)
      (contDiffAt_id.prodMk (contDiffAt_id.mul contDiffAt_const) :
        ContDiffAt ℝ 2 (fun lam : ℝ ↦ (lam, lam * u)) 0)
    simp only [id_eq, zero_mul] at hcomp2
    rw [hd1, hd2, map_zero, add_zero, iteratedDeriv_succ, iteratedDeriv_one] at hcomp2
    change deriv (deriv (fun lam ↦ F₀ (u, lam))) 0 = fderiv ℝ (fderiv ℝ ψ) (0, 0) (1, u) (1, u)
      at hcomp2
    have hdir : ((1 : ℝ), u) = (1, 0) + u • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
    have hL : fderiv ℝ (fderiv ℝ ψ) (0, 0) ((1, 0) + u • ((0 : ℝ), (1 : ℝ))) =
        fderiv ℝ (fderiv ℝ ψ) (0, 0) (1, 0) + u • fderiv ℝ (fderiv ℝ ψ) (0, 0) (0, 1) := by
      rw [map_add, map_smul]
    rw [hcomp2, hdir, hL, map_add, map_smul, add_apply, smul_apply, add_apply, smul_apply,
      smul_eq_mul]
    have h11 : fderiv ℝ (fderiv ℝ ψ) (0, 0) (1, 0) (1, 0) = ψlamlam := by
      have hγ₀ : deriv (fun lam : ℝ ↦ (lam, (0 : ℝ))) = fun _ ↦ (1, (0 : ℝ)) := funext fun lam ↦
        ((hasDerivAt_id lam).prodMk (hasDerivAt_const lam (0 : ℝ))).deriv
      have hd1₀ : deriv (fun lam : ℝ ↦ (lam, (0 : ℝ))) 0 = (1, (0 : ℝ)) := congrFun hγ₀ 0
      have hd2₀ : iteratedDeriv 2 (fun lam : ℝ ↦ (lam, (0 : ℝ))) 0 = 0 := by
        rw [iteratedDeriv_succ, iteratedDeriv_one, hγ₀, deriv_const]
      have hc2 := TauCeti.iteratedDeriv_two_comp (by simpa using hpsi2)
        (contDiffAt_id.prodMk contDiffAt_const :
          ContDiffAt ℝ 2 (fun lam : ℝ ↦ (lam, (0 : ℝ))) 0)
      simp only [id_eq] at hc2
      rw [hd1₀, hd2₀, map_zero, add_zero, iteratedDeriv_succ, iteratedDeriv_one] at hc2
      exact hc2.symm
    have h22 : fderiv ℝ (fderiv ℝ ψ) (0, 0) (0, 1) (0, 1) = ψyy := by
      have hs := TauCeti.fderiv_fderiv_slice_right_apply hpsi2 (1 : ℝ) (1 : ℝ)
      rw [TauCeti.fderiv_fderiv_apply_eq_smul_iteratedDeriv] at hs
      simpa [iteratedDeriv_succ, iteratedDeriv_one] using hs.symm
    have h12 : fderiv ℝ (fderiv ℝ ψ) (0, 0) (1, 0) (0, 1) = ψylam := by
      rw [show ψylam = deriv (fun lam ↦ deriv (fun y ↦ ψ (lam, y)) 0) 0 from rfl,
        deriv_deriv_comm (by simpa using hpsi2), TauCeti.deriv_deriv_slice_left hpsi2 (by simp)]
    have h21 : fderiv ℝ (fderiv ℝ ψ) (0, 0) (0, 1) (1, 0) = ψylam :=
      ((hpsi2.isSymmSndFDerivAt (by simp)).eq (0, 1) (1, 0)).trans h12
    rw [h11, h12, h21, h22]; ring
  let G₂ : ℝ × ℝ → ℝ := fun q ↦ F₂ (q.2, q.1)
  let V : Set (ℝ × ℝ) := Ioo (-δ₀) δ₀ ×ˢ Ioo (-R) R
  have hV_open : IsOpen V := isOpen_Ioo.prod isOpen_Ioo
  have hG₂_cd : ContDiffOn ℝ 1 G₂ V :=
    hF₂_cd.comp (contDiff_snd.prodMk contDiff_fst).contDiffOn fun _ hq ↦ ⟨hq.2, hq.1⟩
  have h_root_branch (u₀ : ℝ) (hu₀ : u₀ = u₁ ∨ u₀ = u₂) :
      ∃ δᵢ > (0 : ℝ), ∃ uBr : ℝ → ℝ, ContDiffOn ℝ 1 uBr (Ioo (-δᵢ) δᵢ) ∧ uBr 0 = u₀ ∧
        (∀ lam ∈ Ioo (-δᵢ) δᵢ, (uBr lam, lam) ∈ U ∧ F₂ (uBr lam, lam) = 0) := by
    have hu₀_Ioo : u₀ ∈ Ioo (-R) R := abs_lt.mp (by
      rcases hu₀ with rfl | rfl <;> [linarith [le_max_left |u₁| |u₂|];
        linarith [le_max_right |u₁| |u₂|]])
    have h0u₀ : ((0 : ℝ), u₀) ∈ V := ⟨⟨neg_lt_zero.mpr hδ₀_pos, hδ₀_pos⟩, hu₀_Ioo⟩
    have hG₂At : ContDiffAt ℝ 1 G₂ (0, u₀) := hG₂_cd.contDiffAt (hV_open.mem_nhds h0u₀)
    have hG₂_0 : G₂ (0, u₀) = 0 := (hF₂_base u₀ hu₀_Ioo).trans (hu_root u₀ hu₀)
    have hG₂_u : deriv (fun u ↦ G₂ (0, u)) u₀ ≠ 0 := by
      have hev : (fun u ↦ G₂ (0, u)) =ᶠ[𝓝 u₀]
          fun u ↦ (1 / 2 : ℝ) * (ψyy * u ^ 2 + 2 * ψylam * u + ψlamlam) :=
        eventually_of_mem (isOpen_Ioo.mem_nhds hu₀_Ioo) fun u hu ↦ hF₂_base u hu
      have hd : HasDerivAt (fun u : ℝ ↦ (1 / 2 : ℝ) * (ψyy * u ^ 2 + 2 * ψylam * u + ψlamlam))
          (ψyy * u₀ + ψylam) u₀ := by
        have h1 : HasDerivAt (fun u : ℝ ↦ ψyy * u ^ 2 + 2 * ψylam * u + ψlamlam)
            (ψyy * (2 * u₀ ^ (2 - 1)) + 2 * ψylam * 1 + 0) u₀ :=
          (((hasDerivAt_pow 2 u₀).const_mul ψyy).add
            ((hasDerivAt_id u₀).const_mul (2 * ψylam))).add (hasDerivAt_const u₀ ψlamlam)
        refine (h1.const_mul (1 / 2 : ℝ)).congr_deriv ?_; simp; ring
      rw [hev.deriv_eq, hd.deriv]; exact hu_deriv_root u₀ hu₀
    have hval_r : (fderiv ℝ G₂ (0, u₀) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ) 1 =
        deriv (fun u ↦ G₂ (0, u)) u₀ := by
      simpa [spatialFDeriv_apply] using
        (hasFDerivAt_timeSlice (hG₂At.differentiableAt one_ne_zero)).hasDerivAt.deriv.symm
    have hinv : (fderiv ℝ G₂ (0, u₀) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ).IsInvertible :=
      ⟨Units.mk0 _ (hval_r.symm ▸ hG₂_u) • ContinuousLinearEquiv.refl ℝ ℝ,
        ContinuousLinearMap.ext_ring (by simp)⟩
    obtain ⟨U_imp, hU_imp_open, h0U_imp, huBr_cd⟩ :=
      hG₂_cd.exists_isOpen_contDiffOn_implicitFunction hV_open h0u₀ one_ne_zero hinv
    let uBr := hG₂At.implicitFunction one_ne_zero hinv
    have huBr0 : uBr 0 = u₀ := hG₂At.implicitFunction_apply_self one_ne_zero hinv
    have hev_sol : ∀ᶠ lam in 𝓝 (0 : ℝ), G₂ (lam, uBr lam) = 0 := by
      filter_upwards [hG₂At.eventually_apply_implicitFunction one_ne_zero hinv] with lam hlam
      simpa [uBr, hG₂_0] using hlam
    have hpre_V : (fun lam : ℝ ↦ (lam, uBr lam)) ⁻¹' V ∈ 𝓝 (0 : ℝ) :=
      (continuousAt_id.prodMk
        (hG₂At.contDiffAt_implicitFunction one_ne_zero hinv).continuousAt).preimage_mem_nhds
        (hV_open.mem_nhds (by simpa [uBr, huBr0] using h0u₀))
    obtain ⟨δᵢ, hδᵢ, hball_δᵢ⟩ := Metric.mem_nhds_iff.mp
      (Filter.inter_mem (Filter.inter_mem (hU_imp_open.mem_nhds h0U_imp) hpre_V) hev_sol)
    have hball_mem : ∀ lam ∈ Ioo (-δᵢ) δᵢ, lam ∈ Metric.ball ((0 : ℝ), u₀).1 δᵢ :=
      fun lam hlam ↦ by simpa [Real.ball_eq_Ioo] using hlam
    exact ⟨δᵢ, hδᵢ, uBr, huBr_cd.mono fun lam hlam ↦ (hball_δᵢ (hball_mem lam hlam)).1.1,
      huBr0, fun lam hlam ↦ ⟨⟨(hball_δᵢ (hball_mem lam hlam)).1.2.2,
        (hball_δᵢ (hball_mem lam hlam)).1.2.1⟩, (hball_δᵢ (hball_mem lam hlam)).2⟩⟩
  obtain ⟨δ₁, hδ₁, uBr₁, huBr₁_cd, huBr₁_0, huBr₁_prop⟩ := h_root_branch u₁ (.inl rfl)
  obtain ⟨δ₂, hδ₂, uBr₂, huBr₂_cd, huBr₂_0, huBr₂_prop⟩ := h_root_branch u₂ (.inr rfl)
  obtain ⟨r_ne, hr_ne, hball_ne⟩ := Metric.mem_nhds_iff.mp
    (((huBr₁_cd.continuousOn.continuousAt (isOpen_Ioo.mem_nhds ⟨neg_lt_zero.mpr hδ₁, hδ₁⟩)).sub
      (huBr₂_cd.continuousOn.continuousAt
        (isOpen_Ioo.mem_nhds ⟨neg_lt_zero.mpr hδ₂, hδ₂⟩))).eventually_ne
          (show uBr₁ 0 - uBr₂ 0 ≠ 0 by rw [huBr₁_0, huBr₂_0, sub_ne_zero]; exact hu_ne))
  let δ := min (min δ₁ δ₂) r_ne
  have hδ : 0 < δ := lt_min (lt_min hδ₁ hδ₂) hr_ne
  have hsub₁ : Ioo (-δ) δ ⊆ Ioo (-δ₁) δ₁ := fun lam hlam ↦
    ⟨by linarith [hlam.1, min_le_left (min δ₁ δ₂) r_ne, min_le_left δ₁ δ₂],
     by linarith [hlam.2, min_le_left (min δ₁ δ₂) r_ne, min_le_left δ₁ δ₂]⟩
  have hsub₂ : Ioo (-δ) δ ⊆ Ioo (-δ₂) δ₂ := fun lam hlam ↦
    ⟨by linarith [hlam.1, min_le_left (min δ₁ δ₂) r_ne, min_le_right δ₁ δ₂],
     by linarith [hlam.2, min_le_left (min δ₁ δ₂) r_ne, min_le_right δ₁ δ₂]⟩
  let b₂₁ : ℝ → Fin m₂ → ℝ := fun lam ↦ (lam * uBr₁ lam) • v + W (lam, lam * uBr₁ lam)
  let b₂₂ : ℝ → Fin m₂ → ℝ := fun lam ↦ (lam * uBr₂ lam) • v + W (lam, lam * uBr₂ lam)
  have hb₂_cd (uBr : ℝ → ℝ) (huBr_cd : ContDiffOn ℝ 1 uBr (Ioo (-δ) δ))
      (hmem : ∀ lam ∈ Ioo (-δ) δ, (lam, lam * uBr lam) ∈ Ioo (-η₀) η₀ ×ˢ Ioo (-ε₀) ε₀) :
      ContDiffOn ℝ 1 (fun lam ↦ (lam * uBr lam) • v + W (lam, lam * uBr lam)) (Ioo (-δ) δ) :=
    ((contDiffOn_id.mul huBr_cd).smul contDiffOn_const).add
      ((hW_cd.of_le (by norm_num)).comp (contDiffOn_id.prodMk (contDiffOn_id.mul huBr_cd)) hmem)
  have hb₂₁_cd := hb₂_cd uBr₁ (huBr₁_cd.mono hsub₁)
    fun lam hlam ↦ hblow_mem _ (huBr₁_prop lam (hsub₁ hlam)).1
  have hb₂₂_cd := hb₂_cd uBr₂ (huBr₂_cd.mono hsub₂)
    fun lam hlam ↦ hblow_mem _ (huBr₂_prop lam (hsub₂ hlam)).1
  have hW0 : W (0, 0) = 0 := tailComplementW_zero 3 W₂ g h b_c μ v vstar (by decide) hg hh hdiff
    hbc_cd hbc0 hcond hh1 hmult hv0 hv hvstar0 hvstar
  have hder_ne (uBr : ℝ → ℝ) (u₀ : ℝ) (huBr_cd : ContDiffOn ℝ 1 uBr (Ioo (-δ) δ))
      (huBr0 : uBr 0 = u₀) (hbc' : deriv b_c 0 ≠ 0) (hLc : firstCol W₂.outLaplacian ≠ 0) :
      deriv (fun lam ↦ (lam * uBr lam) • v + W (lam, lam * uBr lam)) 0 ≠ 0 := by
    have hW_diff := (contDiffAt_tailComplementW 3 W₂ g h b_c μ v vstar (by decide) hg hh hdiff
      hbc_cd hbc0 hcond hh1 hmult hv0 hv hvstar0 hvstar).differentiableAt (by norm_num)
    have huBr_diff := (huBr_cd.contDiffAt
      (isOpen_Ioo.mem_nhds ⟨neg_lt_zero.mpr hδ, hδ⟩)).differentiableAt one_ne_zero
    have hy_hd : HasDerivAt (fun lam : ℝ ↦ lam * uBr lam) u₀ 0 :=
      (((hasDerivAt_id (0 : ℝ)).mul huBr_diff.hasDerivAt).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by simp [huBr0])
    have hW_comp : HasDerivAt (fun lam ↦ W (lam, lam * uBr lam)) (fderiv ℝ W (0, 0) (1, u₀)) 0 :=
      (by simpa [zero_mul] using hW_diff.hasFDerivAt :
        HasFDerivAt W (fderiv ℝ W (0, 0)) (0, 0 * uBr 0)).comp_hasDerivAt 0
          (((hasDerivAt_id (0 : ℝ)).prodMk hy_hd).congr_of_eventuallyEq
            (Eventually.of_forall fun _ ↦ rfl))
    have hWy0 : fderiv ℝ W (0, 0) (0, 1) = 0 :=
      fderiv_tailComplementW_apply_inr 3 W₂ g h b_c μ v vstar (by decide) hg hh hdiff
        hbc_cd hbc0 hcond hh1 hmult hv0 hv hvstar0 hvstar
    have hWlam_eq : fderiv ℝ W (0, 0) (1, 0) = deriv (fun lam ↦ W (lam, 0)) 0 :=
      ((hasDerivAt_parameterCurve hW_diff).congr_deriv (timeFDeriv_apply _ _ _)).deriv.symm
    have hfd : fderiv ℝ W (0, 0) (1, u₀) = deriv (fun lam ↦ W (lam, 0)) 0 := by
      rw [show ((1 : ℝ), u₀) = (1, 0) + u₀ • ((0 : ℝ), (1 : ℝ)) by ext <;> simp,
        map_add, map_smul, hWy0, smul_zero, add_zero, hWlam_eq]
    have hb_der : deriv (fun lam ↦ (lam * uBr lam) • v + W (lam, lam * uBr lam)) 0 =
        u₀ • v + deriv (fun lam ↦ W (lam, 0)) 0 := by
      rw [((hy_hd.smul_const v).fun_add hW_comp).deriv, hfd]
    rw [hb_der]
    intro h0
    have hdot := congrArg (v ⬝ᵥ ·) h0
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul, dotProduct_zero,
      dotProduct_deriv_tailComplementW_zero 3 W₂ g h b_c μ v vstar (by decide) hg hh hdiff
        hbc_cd hbc0 hcond hh1 hmult hv0 hv hvstar0 hvstar, add_zero, mul_eq_zero] at hdot
    rcases hdot with hu0 | hv_dot
    · rw [hu0, zero_smul, zero_add] at h0
      exact deriv_tailComplementW_lam_zero_ne_zero 3 W₂ g h b_c μ v vstar (by decide) hg hh hdiff
        hbc_cd hbc0 hcond hh1 hmult hv0 hv hvstar0 hvstar hg_triv him hbc' hLc h0
    · exact dotProduct_self_ne_zero_of_ne_zero hv0 hv_dot
  refine ⟨δ, hδ, b₂₁, b₂₂, hb₂₁_cd, hb₂₂_cd,
    isBifurcationBranch_joinVec_of_left hff hdiff hb₁ hδ (by simp [b₂₁, hW0])
      (hb₂₁_cd.continuousOn.mono Set.inter_subset_right) (fun lam hlam ↦ ?_),
    isBifurcationBranch_joinVec_of_left hff hdiff hb₁ hδ (by simp [b₂₂, hW0])
      (hb₂₂_cd.continuousOn.mono Set.inter_subset_right) (fun lam hlam ↦ ?_),
    fun lam hlam hne heq ↦ ?_,
    fun hbc' hLc ↦ ⟨hder_ne uBr₁ u₁ (huBr₁_cd.mono hsub₁) huBr₁_0 hbc' hLc,
      hder_ne uBr₂ u₂ (huBr₂_cd.mono hsub₂) huBr₂_0 hbc' hLc⟩⟩
  · have hp := huBr₁_prop lam (hsub₁ hlam.2)
    simpa [b₂₁, reducedTailPhi_apply] using
      (hred_iff (lam, lam * uBr₁ lam) (hblow_mem _ hp.1)).mpr
        ((hψ_fac _ _ hp.1).trans (by rw [hp.2, mul_zero]))
  · have hp := huBr₂_prop lam (hsub₂ hlam.2)
    simpa [b₂₂, reducedTailPhi_apply] using
      (hred_iff (lam, lam * uBr₂ lam) (hblow_mem _ hp.1)).mpr
        ((hψ_fac _ _ hp.1).trans (by rw [hp.2, mul_zero]))
  · have hdot := congrArg (v ⬝ᵥ ·) heq
    have hd1 : v ⬝ᵥ W (lam, lam * uBr₁ lam) = 0 := dotProduct_tailComplementW 3 W₂ g h b_c μ v
      vstar (by decide) hg hh hdiff hbc_cd hbc0 hcond hh1 hmult hv0 hv hvstar0 hvstar
      (lam, lam * uBr₁ lam)
    have hd2 : v ⬝ᵥ W (lam, lam * uBr₂ lam) = 0 := dotProduct_tailComplementW 3 W₂ g h b_c μ v
      vstar (by decide) hg hh hdiff hbc_cd hbc0 hcond hh1 hmult hv0 hv hvstar0 hvstar
      (lam, lam * uBr₂ lam)
    dsimp only [b₂₁, b₂₂] at hdot
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul, hd1, add_zero, dotProduct_add,
      dotProduct_smul, smul_eq_mul, hd2, add_zero] at hdot
    have hu_eq : uBr₁ lam = uBr₂ lam := mul_left_cancel₀ hne
      (mul_right_cancel₀ (dotProduct_self_ne_zero_of_ne_zero hv0) hdot)
    exact (hball_ne (by simpa [Real.ball_eq_Ioo] using
      ⟨by linarith [hlam.1, min_le_right (min δ₁ δ₂) r_ne],
       by linarith [hlam.2, min_le_right (min δ₁ δ₂) r_ne]⟩)) (sub_eq_zero.mpr hu_eq)

end RepairedPropExtBif2

/-! ### 2. Degenerate Hessian Regime (`H ∈ Im`, Remark L1971) and Square-Root Branches -/

section RemarkL1971

/-- Implicit `Λ(y)` parametrization when `H ∈ Im(\underline{\overline{J}}_F^{N₂})` (so
`ψ_{yy}(0, 0) = 0`), `ψ_{yλ}(0, 0) ≠ 0`, and `ψ(λ, 0) = 0` near `λ = 0`: solving
`dividedSlope ψ (Λ(y), y) = 0` gives a `C²` function `Λ : (-ε, ε) → ℝ` with `Λ(0) = 0`,
`Λ'(0) = 0`, and `F^{\overline{N}_2}(b_c(Λ(y)), y v + W(Λ(y), y), Λ(y)) = 0`. -/
theorem remark_L1971_lambda_curve {m₂ : ℕ}
    (W₂ : Matrix (Fin (m₂ + 1)) (Fin (m₂ + 1)) ℝ)
    {g : ℝ × ℝ → ℝ} {h : ℝ × ℝ × ℝ → ℝ} (hdiff : IsDiffusive h)
    (hg : ContDiffAt ℝ 3 g (0, 0)) (hh : ContDiffAt ℝ 3 h (0, 0, 0)) (hg0 : g (0, 0) = 0)
    {b_c : ℝ → ℝ} (hbc_cd : ContDiffAt ℝ 3 b_c 0) (hbc0 : b_c 0 = 0)
    {μ : ℝ} {v vstar : Fin m₂ → ℝ}
    (hcond : fderiv ℝ g (0, 0) (1, 0) + μ * fderiv ℝ h (0, 0, 0) (1, 0, 0) = 0)
    (hh1 : fderiv ℝ h (0, 0, 0) (1, 0, 0) ≠ 0)
    (hmult : (dropFirstSubmatrix W₂.outLaplacian).charpoly.rootMultiplicity μ = 1)
    (hv0 : v ≠ 0) (hv : dropFirstSubmatrix W₂.outLaplacian *ᵥ v = μ • v)
    (hvstar0 : vstar ≠ 0) (hvstar : (dropFirstSubmatrix W₂.outLaplacian)ᵀ *ᵥ vstar = μ • vstar)
    (hH_in : hessianQuadH W₂ g h v ∈ LinearMap.range (tailJacobianMatrix W₂ g h).toLin')
    (hpsi_ylam : deriv (fun lam ↦ deriv (fun y ↦
      tailReducedPsi 3 W₂ g h b_c μ v vstar (by decide) hg hh hdiff hbc_cd hbc0
        hcond hh1 hmult hv0 hv hvstar0 hvstar (lam, y)) 0) 0 ≠ 0)
    (hpsi_triv : ∀ᶠ lam in 𝓝 (0 : ℝ),
      tailReducedPsi 3 W₂ g h b_c μ v vstar (by decide) hg hh hdiff hbc_cd hbc0
        hcond hh1 hmult hv0 hv hvstar0 hvstar (lam, 0) = 0) :
    ∃ ε > (0 : ℝ), ∃ Λ : ℝ → ℝ, ContDiffOn ℝ 2 Λ (Ioo (-ε) ε) ∧ Λ 0 = 0 ∧ deriv Λ 0 = 0 ∧
      ∀ y ∈ Ioo (-ε) ε,
        tailReducedPsi 3 W₂ g h b_c μ v vstar (by decide) hg hh hdiff hbc_cd hbc0
          hcond hh1 hmult hv0 hv hvstar0 hvstar (Λ y, y) = 0 ∧
        reducedTailPhi W₂ g h b_c (Λ y, y • v +
          tailComplementW 3 W₂ g h b_c μ v vstar (by decide) hg hh hdiff hbc_cd hbc0
            hcond hh1 hmult hv0 hv hvstar0 hvstar (Λ y, y)) = 0 := by
  let ψ := tailReducedPsi 3 W₂ g h b_c μ v vstar (by decide) hg hh hdiff hbc_cd hbc0
    hcond hh1 hmult hv0 hv hvstar0 hvstar
  obtain ⟨η₀, hη₀, ε₀, hε₀, _, hpsi_cd, _, hred_iff⟩ :=
    exists_rect_tailLyapunovSchmidt 3 W₂ g h b_c μ v vstar (by decide) hg hh hdiff hbc_cd hbc0
      hcond hh1 hmult hv0 hv hvstar0 hvstar hg0
  obtain ⟨r₁, hr₁, hr₁_ball⟩ := Metric.mem_nhds_iff.mp hpsi_triv
  let η₁ := min η₀ r₁
  have hη₁ : 0 < η₁ := lt_min hη₀ hr₁
  let Ω : Set (ℝ × ℝ) := Ioo (-η₁) η₁ ×ˢ Ioo (-ε₀) ε₀
  have hΩ_sub : Ω ⊆ Ioo (-η₀) η₀ ×ˢ Ioo (-ε₀) ε₀ := fun p hp ↦
    ⟨⟨by linarith [hp.1.1, min_le_left η₀ r₁], by linarith [hp.1.2, min_le_left η₀ r₁]⟩, hp.2⟩
  have hψ0 : ∀ lam : ℝ, (lam, (0 : ℝ)) ∈ Ω → ψ (lam, 0) = 0 := fun lam hlam ↦
    hr₁_ball (by
      simpa [Real.ball_eq_Ioo] using ⟨by linarith [hlam.1.1, min_le_right η₀ r₁],
        by linarith [hlam.1.2, min_le_right η₀ r₁]⟩)
  have hψyy0 : deriv (deriv (fun y ↦ ψ (0, y))) 0 = 0 := by
    by_contra hne
    exact ((deriv_deriv_tailReducedPsi_y_zero_ne_zero_iff 3 W₂ g h b_c μ v vstar (by decide)
      hg hh hdiff hbc_cd hbc0 hcond hh1 hmult hv0 hv hvstar0 hvstar).mp hne) hH_in
  obtain ⟨ε, hε, η, hη, hsub_Ω, Λ, hΛ_cd, hΛ0, hΛ_mem, hΛ_zero, _, _, hdΛ⟩ :=
    Bifurcation.exists_secondary_branch_of_dividedSlope (isOpen_Ioo.prod isOpen_Ioo)
      (⟨⟨neg_lt_zero.mpr hη₁, hη₁⟩, ⟨neg_lt_zero.mpr hε₀, hε₀⟩⟩ : (0, (0 : ℝ)) ∈ Ω)
      (by norm_num : (1 : ℕ∞) ≤ 2) (by convert hpsi_cd.mono hΩ_sub; norm_num) hψ0
      (deriv_tailReducedPsi_y_zero 3 W₂ g h b_c μ v vstar (by decide) hg hh hdiff hbc_cd hbc0
        hcond hh1 hmult hv0 hv hvstar0 hvstar) hpsi_ylam
  simp only [zero_sub, zero_add] at hsub_Ω hΛ_cd hΛ_mem hdΛ
  rw [hψyy0, neg_zero, zero_div] at hdΛ
  refine ⟨ε, hε, Λ, hΛ_cd, hΛ0, hdΛ, fun y hy ↦ ⟨hΛ_zero y hy, ?_⟩⟩
  exact (hred_iff (Λ y, y) (hΩ_sub (hsub_Ω ⟨hΛ_mem y hy, hy⟩))).mpr (hΛ_zero y hy)

private lemma exists_pos_sqrt_inverse {φ : ℝ → ℝ} {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (hφ_cd : ContDiffOn ℝ 2 φ (Ioo (-ε₀) ε₀)) (hφ0 : φ 0 = 0) (hdφ0 : deriv φ 0 = 0)
    (hddφ : 0 < deriv (deriv φ) 0) :
    ∃ δ > (0 : ℝ), ∃ y : ℝ → ℝ,
      ContinuousOn y (Ico 0 δ) ∧ y 0 = 0 ∧
      (∀ lam ∈ Ico 0 δ, y lam ∈ Ioo (-ε₀) ε₀ ∧ φ (y lam) = lam) ∧
      (∀ lam ∈ Ioo 0 δ, 0 < y lam) ∧
      Tendsto (fun lam ↦ |y lam| / Real.sqrt |lam|) (𝓝[Ioo 0 δ] 0)
        (𝓝 (Real.sqrt (2 / deriv (deriv φ) 0))) := by
  have hφ1 : ContDiffOn ℝ 1 (deriv φ) (Ioo (-ε₀) ε₀) :=
    hφ_cd.deriv_of_isOpen isOpen_Ioo (by norm_num)
  obtain ⟨r, hr, hr_ball⟩ := Metric.mem_nhds_iff.mp
    (((hφ1.continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl).continuousAt
      (isOpen_Ioo.mem_nhds ⟨neg_lt_zero.mpr hε₀, hε₀⟩)).eventually (lt_mem_nhds hddφ))
  let ε' := min (ε₀ / 2) (r / 2)
  have hε' : 0 < ε' := lt_min (half_pos hε₀) (half_pos hr)
  have hsub_symm : Icc (-ε') ε' ⊆ Ioo (-ε₀) ε₀ := fun y hy ↦
    ⟨by linarith [hy.1, min_le_left (ε₀ / 2) (r / 2)],
     by linarith [hy.2, min_le_left (ε₀ / 2) (r / 2)]⟩
  have hsub0 : Icc 0 ε' ⊆ Ioo (-ε₀) ε₀ := fun y hy ↦ hsub_symm ⟨by linarith [hy.1], hy.2⟩
  have hd_mono : StrictMonoOn (deriv φ) (Icc 0 ε') :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _) (hφ1.continuousOn.mono hsub0) fun y hy ↦ by
      rw [interior_Icc] at hy
      exact hr_ball (by simpa [Real.ball_eq_Ioo] using ⟨by linarith [hy.1, hr],
        by linarith [hy.2, min_le_right (ε₀ / 2) (r / 2)]⟩)
  have hφ_cont : ContinuousOn φ (Icc 0 ε') := hφ_cd.continuousOn.mono hsub0
  have hmono : StrictMonoOn φ (Icc 0 ε') :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _) hφ_cont fun y hy ↦ by
      rw [interior_Icc] at hy
      simpa [hdφ0] using hd_mono ⟨le_rfl, hε'.le⟩ ⟨hy.1.le, hy.2.le⟩ hy.1
  have hφ_pos : 0 < φ ε' := by simpa [hφ0] using hmono ⟨le_rfl, hε'.le⟩ ⟨hε'.le, le_rfl⟩ hε'
  let δ := φ ε'
  have hbij : Set.BijOn φ (Icc 0 ε') (Icc 0 δ) := by
    refine ⟨fun y hy ↦ ⟨by simpa [hφ0] using hmono.monotoneOn ⟨le_rfl, hε'.le⟩ hy hy.1,
      hmono.monotoneOn hy ⟨hε'.le, le_rfl⟩ hy.2⟩, hmono.injOn, fun lam hlam ↦ ?_⟩
    exact intermediate_value_Icc hε'.le hφ_cont ⟨by linarith [hφ0, hlam.1], hlam.2⟩
  let hPos : Icc 0 ε' ≃ₜ Icc 0 δ := Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (hbij.mapsTo.restrict φ _ _) hbij.bijective)
    ((continuousOn_iff_continuous_domRestrict.mp hφ_cont).subtype_mk _)
  let y : ℝ → ℝ := fun lam ↦ if h : lam ∈ Icc 0 δ then (hPos.symm ⟨lam, h⟩).1 else 0
  have hy0 : y 0 = 0 := by
    have h0 : (0 : ℝ) ∈ Icc 0 δ := ⟨le_rfl, hφ_pos.le⟩
    have hy0_eq : y 0 = (hPos.symm ⟨0, h0⟩).1 := by dsimp only [y]; split_ifs; rfl
    rw [hy0_eq]
    exact congrArg Subtype.val (hPos.symm_apply_eq.mpr
      (Subtype.ext hφ0.symm : (⟨0, h0⟩ : Icc 0 δ) = hPos ⟨0, ⟨le_rfl, hε'.le⟩⟩))
  have hy_cont : ContinuousOn y (Ico 0 δ) := by
    rw [continuousOn_iff_continuous_domRestrict,
      show (Ico 0 δ).domRestrict y = fun x ↦ (hPos.symm ⟨x.1, Ico_subset_Icc_self x.2⟩).1 from
        funext fun x ↦ by
          dsimp only [Set.domRestrict_apply, y]
          split_ifs with hc
          · rfl
          · exact absurd (Ico_subset_Icc_self x.2) hc]
    exact continuous_subtype_val.comp
      (hPos.symm.continuous.comp (continuous_subtype_val.subtype_mk _))
  have hy_mem : ∀ lam ∈ Ico 0 δ, y lam ∈ Icc 0 ε' ∧ φ (y lam) = lam := fun lam hlam ↦ by
    have h := Ico_subset_Icc_self hlam
    have hy_eq : y lam = (hPos.symm ⟨lam, h⟩).1 := by dsimp only [y]; split_ifs; rfl
    rw [hy_eq]
    exact ⟨(hPos.symm ⟨lam, h⟩).2, congrArg Subtype.val (hPos.apply_symm_apply ⟨lam, h⟩)⟩
  have hy_gt : ∀ lam ∈ Ioo 0 δ, 0 < y lam := fun lam hl ↦
    lt_of_le_of_ne (hy_mem lam ⟨hl.1.le, hl.2⟩).1.1 fun heq ↦
      hl.1.ne (by have h := (hy_mem lam ⟨hl.1.le, hl.2⟩).2; rwa [← heq, hφ0] at h)
  have htay : Tendsto (fun x : ℝ ↦ φ x / x ^ 2) (𝓝[≠] 0) (𝓝 (deriv (deriv φ) 0 / 2)) := by
    have ht := Real.taylor_tendsto (convex_Icc (-ε') ε') ⟨neg_nonpos.mpr hε'.le, hε'.le⟩
      (hφ_cd.mono hsub_symm)
    rw [nhdsWithin_eq_nhds.mpr (Icc_mem_nhds (neg_lt_zero.mpr hε') hε')] at ht
    have h0w : ∀ m ≤ 2, iteratedDerivWithin m φ (Icc (-ε') ε') 0 = iteratedDeriv m φ 0 :=
      fun m hm ↦ iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (by linarith))
        ((hφ_cd.contDiffAt (isOpen_Ioo.mem_nhds ⟨neg_lt_zero.mpr hε₀, hε₀⟩)).of_le
          (by exact_mod_cast hm)) ⟨neg_nonpos.mpr hε'.le, hε'.le⟩
    have ht' : Tendsto (fun x : ℝ ↦ (φ x - (deriv (deriv φ) 0 / 2) * x ^ 2) / x ^ 2)
        (𝓝[≠] 0) (𝓝 0) := by
      refine (ht.mono_left nhdsWithin_le_nhds).congr' (Filter.Eventually.of_forall fun x ↦ ?_)
      simp only [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
        sub_zero, pow_zero, pow_one, h0w 0 (by omega), h0w 1 (by omega), h0w 2 (by omega),
        iteratedDeriv_zero, iteratedDeriv_succ, hφ0, hdφ0, smul_eq_mul, mul_zero, add_zero]
      norm_num; ring
    have hadd := ht'.add_const (deriv (deriv φ) 0 / 2)
    rw [zero_add] at hadd
    exact hadd.congr' (eventually_nhdsWithin_of_forall fun x (hx : x ≠ 0) ↦ by
      field_simp [hx]; ring)
  have hinv_x : Tendsto (fun x : ℝ ↦ x ^ 2 / φ x) (𝓝[≠] 0) (𝓝 (2 / deriv (deriv φ) 0)) := by
    simpa [inv_div] using htay.inv₀ (div_ne_zero hddφ.ne' two_ne_zero)
  have hy_tend : Tendsto y (𝓝[Ioo 0 δ] 0) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((hy_cont.continuousWithinAt ⟨le_rfl, hφ_pos⟩).mono Set.Ioo_subset_Ico_self |>.trans_eq
        (by rw [hy0]))
      (eventually_nhdsWithin_of_forall fun lam hl ↦ (hy_gt lam hl).ne')
  have hsq : Tendsto (fun lam ↦ y lam ^ 2 / |lam|) (𝓝[Ioo 0 δ] 0)
      (𝓝 (2 / deriv (deriv φ) 0)) :=
    (hinv_x.comp hy_tend).congr' (eventually_nhdsWithin_of_forall fun lam hl ↦ by
      simp [(hy_mem lam ⟨hl.1.le, hl.2⟩).2, abs_of_pos hl.1])
  exact ⟨δ, hφ_pos, y, hy_cont, hy0, fun lam hl ↦ ⟨hsub0 (hy_mem lam hl).1, (hy_mem lam hl).2⟩,
    hy_gt, (Real.continuous_sqrt.continuousAt.tendsto.comp hsq).congr'
      (eventually_nhdsWithin_of_forall fun lam _ ↦ by
        simp [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq_eq_abs])⟩

private lemma exists_two_pos_sqrt_inverses {Λ : ℝ → ℝ} {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (hΛ_cd : ContDiffOn ℝ 2 Λ (Ioo (-ε₀) ε₀)) (hΛ0 : Λ 0 = 0) (hdΛ0 : deriv Λ 0 = 0)
    (hddΛ : 0 < deriv (deriv Λ) 0) :
    ∃ δ > (0 : ℝ), ∃ y₁ y₂ : ℝ → ℝ,
      ContinuousOn y₁ (Ico 0 δ) ∧ ContinuousOn y₂ (Ico 0 δ) ∧ y₁ 0 = 0 ∧ y₂ 0 = 0 ∧
      (∀ lam ∈ Ico 0 δ, y₁ lam ∈ Ioo (-ε₀) ε₀ ∧ y₂ lam ∈ Ioo (-ε₀) ε₀) ∧
      (∀ lam ∈ Ico 0 δ, Λ (y₁ lam) = lam ∧ Λ (y₂ lam) = lam) ∧
      (∀ lam ∈ Ico 0 δ \ {0}, y₁ lam ≠ y₂ lam ∧ y₁ lam ≠ 0 ∧ y₂ lam ≠ 0) ∧
      Tendsto (fun lam ↦ |y₁ lam| / Real.sqrt |lam|) (𝓝[Ico 0 δ \ {0}] 0)
        (𝓝 (Real.sqrt (2 / deriv (deriv Λ) 0))) ∧
      Tendsto (fun lam ↦ |y₂ lam| / Real.sqrt |lam|) (𝓝[Ico 0 δ \ {0}] 0)
        (𝓝 (Real.sqrt (2 / deriv (deriv Λ) 0))) := by
  obtain ⟨δ₂, hδ₂, y₂, hy₂_c, hy₂_0, hy₂_mem, hy₂_gt, hy₂_lim⟩ :=
    exists_pos_sqrt_inverse hε₀ hΛ_cd hΛ0 hdΛ0 hddΛ
  let Λn : ℝ → ℝ := fun y ↦ Λ (-y)
  have hΛn_cd : ContDiffOn ℝ 2 Λn (Ioo (-ε₀) ε₀) :=
    hΛ_cd.comp contDiff_neg.contDiffOn fun y hy ↦ ⟨by linarith [hy.2], by linarith [hy.1]⟩
  have hdΛn0 : deriv Λn 0 = 0 := by
    have h := (by simpa using ((hΛ_cd.contDiffAt
      (isOpen_Ioo.mem_nhds ⟨neg_lt_zero.mpr hε₀, hε₀⟩)).differentiableAt
        (by norm_num)).hasDerivAt : HasDerivAt Λ (deriv Λ 0) (-0)).comp 0
          (hasDerivAt_neg (0 : ℝ))
    simpa [Λn, Function.comp_def, hdΛ0] using h.deriv
  have hddΛn : deriv (deriv Λn) 0 = deriv (deriv Λ) 0 := by
    simpa [Λn] using TauCeti.deriv_deriv_comp_mul_left (-1 : ℝ) Λ 0
  obtain ⟨δ₁, hδ₁, z₁, hz₁_c, hz₁_0, hz₁_mem, hz₁_gt, hz₁_lim⟩ :=
    exists_pos_sqrt_inverse hε₀ hΛn_cd (by simpa [Λn] using hΛ0) hdΛn0 (hddΛn ▸ hddΛ)
  let δ := min δ₁ δ₂
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  have hsub₁ : Ico 0 δ ⊆ Ico 0 δ₁ := Ico_subset_Ico_right (min_le_left _ _)
  have hsub₂ : Ico 0 δ ⊆ Ico 0 δ₂ := Ico_subset_Ico_right (min_le_right _ _)
  have hdiff_eq : Ico 0 δ \ {0} = Ioo 0 δ := by ext lam; simp [lt_iff_le_and_ne, eq_comm]
  have hsub_oo₁ : Ico 0 δ \ {0} ⊆ Ioo 0 δ₁ := hdiff_eq ▸ Ioo_subset_Ioo_right (min_le_left _ _)
  have hsub_oo₂ : Ico 0 δ \ {0} ⊆ Ioo 0 δ₂ := hdiff_eq ▸ Ioo_subset_Ioo_right (min_le_right _ _)
  refine ⟨δ, hδ, fun lam ↦ -z₁ lam, y₂, (hz₁_c.mono hsub₁).neg, hy₂_c.mono hsub₂,
    by simp [hz₁_0], hy₂_0,
    fun lam hlam ↦ ⟨⟨by linarith [(hz₁_mem lam (hsub₁ hlam)).1.2],
      by linarith [(hz₁_mem lam (hsub₁ hlam)).1.1]⟩, (hy₂_mem lam (hsub₂ hlam)).1⟩,
    fun lam hlam ↦ ⟨(hz₁_mem lam (hsub₁ hlam)).2, (hy₂_mem lam (hsub₂ hlam)).2⟩,
    fun lam hlam ↦ by
      have h1 := hz₁_gt lam (hsub_oo₁ hlam)
      have h2 := hy₂_gt lam (hsub_oo₂ hlam)
      exact ⟨by linarith, by linarith, h2.ne'⟩,
    by rw [← hddΛn]; exact (hz₁_lim.mono_left (nhdsWithin_mono 0 hsub_oo₁)).congr fun _ ↦ by simp,
    hy₂_lim.mono_left (nhdsWithin_mono 0 hsub_oo₂)⟩

private lemma exists_pitchfork_scalar_branches {f : ℝ × ℝ → ℝ} {η₁ ε₀ : ℝ}
    (hη₁ : 0 < η₁) (hε₀ : 0 < ε₀) (hf : ContDiffOn ℝ 3 f (Ioo (-η₁) η₁ ×ˢ Ioo (-ε₀) ε₀))
    (hf0 : ∀ lam ∈ Ioo (-η₁) η₁, f (lam, 0) = 0)
    (hfy0 : deriv (fun y ↦ f (0, y)) 0 = 0)
    (hfylam : deriv (fun lam ↦ deriv (fun y ↦ f (lam, y)) 0) 0 ≠ 0)
    (hfyy0 : deriv (deriv (fun y ↦ f (0, y))) 0 = 0)
    (hfyyy : iteratedDeriv 3 (fun y ↦ f (0, y)) 0 ≠ 0) :
    let κ := -iteratedDeriv 3 (fun y ↦ f (0, y)) 0 /
      (3 * deriv (fun lam ↦ deriv (fun y ↦ f (lam, y)) 0) 0)
    ∃ (δ : ℝ) (D₂ : Set ℝ) (y₁ y₂ : ℝ → ℝ),
      0 < δ ∧ ((0 < κ ∧ D₂ = Ico 0 δ) ∨ (κ < 0 ∧ D₂ = Ioc (-δ) 0)) ∧
      ContinuousOn y₁ D₂ ∧ ContinuousOn y₂ D₂ ∧ y₁ 0 = 0 ∧ y₂ 0 = 0 ∧
      (∀ lam ∈ D₂, (lam, y₁ lam) ∈ Ioo (-η₁) η₁ ×ˢ Ioo (-ε₀) ε₀ ∧
        (lam, y₂ lam) ∈ Ioo (-η₁) η₁ ×ˢ Ioo (-ε₀) ε₀) ∧
      (∀ lam ∈ D₂, f (lam, y₁ lam) = 0 ∧ f (lam, y₂ lam) = 0) ∧
      (∀ lam ∈ D₂ \ {0}, y₁ lam ≠ y₂ lam ∧ y₁ lam ≠ 0 ∧ y₂ lam ≠ 0) ∧
      Tendsto (fun lam ↦ |y₁ lam| / Real.sqrt |lam|) (𝓝[D₂ \ {0}] 0)
        (𝓝 (Real.sqrt (2 / |κ|))) ∧
      Tendsto (fun lam ↦ |y₂ lam| / Real.sqrt |lam|) (𝓝[D₂ \ {0}] 0)
        (𝓝 (Real.sqrt (2 / |κ|))) := by
  intro κ
  let Ω : Set (ℝ × ℝ) := Ioo (-η₁) η₁ ×ˢ Ioo (-ε₀) ε₀
  have hΩ_open : IsOpen Ω := isOpen_Ioo.prod isOpen_Ioo
  have h0_mem : (0, (0 : ℝ)) ∈ Ω := ⟨⟨neg_lt_zero.mpr hη₁, hη₁⟩, ⟨neg_lt_zero.mpr hε₀, hε₀⟩⟩
  obtain ⟨ε₂, hε₂, η₂, hη₂, hsub_Ω, Λ, hΛ_cd, hΛ0, hΛ_mem, hΛ_f0, hG_iff, _, _⟩ :=
    Bifurcation.exists_secondary_branch_of_dividedSlope hΩ_open h0_mem
      (by norm_num : (1 : ℕ∞) ≤ 2) (by convert hf; norm_num) (fun lam hlam ↦ hf0 lam hlam.1)
      hfy0 hfylam
  simp only [zero_sub, zero_add] at hsub_Ω hΛ_cd hΛ_mem
  have hIoo_mem : Ioo (-ε₂) ε₂ ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (neg_lt_zero.mpr hε₂) hε₂
  obtain ⟨hdΛ0, hddΛ_eq, hddΛ_ne⟩ := Bifurcation.deriv_deriv_secondary_branch_of_pitchfork
    hΩ_open h0_mem hf (fun lam hlam ↦ hf0 lam hlam.1) hfylam hfyy0 hfyyy
    (hΛ_cd.contDiffAt hIoo_mem) hΛ0
    (eventually_of_mem hIoo_mem fun y hy ↦ (hG_iff (Λ y) (by simpa using hΛ_mem y hy) y hy).mpr rfl)
  have hκ_eq : deriv (deriv Λ) 0 = κ := hddΛ_eq
  rcases lt_or_gt_of_ne (hκ_eq ▸ hddΛ_ne : κ ≠ 0) with hκ_neg | hκ_pos
  · have hdd_eq' : deriv (deriv (fun y ↦ -Λ y)) 0 = |κ| := by
      have hneg : deriv (deriv (fun y ↦ -Λ y)) 0 = -deriv (deriv Λ) 0 := by
        rw [show deriv (fun y ↦ -Λ y) = fun y ↦ -deriv Λ y from funext fun _ ↦ deriv.fun_neg,
          deriv.fun_neg]
      rw [hneg, hκ_eq, abs_of_neg hκ_neg]
    obtain ⟨δ₀, hδ₀, z₁, z₂, hz₁_c, hz₂_c, hz₁_0, hz₂_0, hz_Ioo, hz_Λ, hz_ne, hz₁_lim, hz₂_lim⟩ :=
      exists_two_pos_sqrt_inverses hε₂ hΛ_cd.neg (by simp [hΛ0])
        (by simp [deriv.fun_neg, hdΛ0]) (hdd_eq' ▸ abs_pos.mpr hκ_neg.ne)
    rw [hdd_eq'] at hz₁_lim hz₂_lim
    let δ := min δ₀ η₂
    have hδ : 0 < δ := lt_min hδ₀ hη₂
    let D₂ : Set ℝ := Ioc (-δ) 0
    have hneg_mem : ∀ lam ∈ D₂, -lam ∈ Ico 0 δ₀ := fun lam hlam ↦
      ⟨neg_nonneg.mpr hlam.2, by linarith [hlam.1, min_le_left δ₀ η₂]⟩
    have hneg_ne : ∀ lam ∈ D₂ \ {0}, -lam ∈ Ico 0 δ₀ \ {0} := fun lam ⟨hl, hne⟩ ↦
      ⟨hneg_mem lam hl, neg_ne_zero.mpr hne⟩
    have hlam_η₂ : ∀ lam ∈ D₂, lam ∈ Ioo (-η₂) η₂ := fun lam hlam ↦
      ⟨by linarith [hlam.1, min_le_right δ₀ η₂], by linarith [hlam.2, hδ]⟩
    have htend_neg : Tendsto (fun lam : ℝ ↦ -lam) (𝓝[D₂ \ {0}] 0) (𝓝[Ico 0 δ₀ \ {0}] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (show Tendsto (fun lam : ℝ ↦ -lam) (𝓝[D₂ \ {0}] 0) (𝓝 0) by
          simpa using ((continuous_neg (G := ℝ)).continuousAt (x := (0 : ℝ))).tendsto.mono_left
            nhdsWithin_le_nhds)
        (eventually_nhdsWithin_of_forall hneg_ne)
    refine ⟨δ, D₂, fun lam ↦ z₁ (-lam), fun lam ↦ z₂ (-lam), hδ, .inr ⟨hκ_neg, rfl⟩,
      hz₁_c.comp continuous_neg.continuousOn hneg_mem,
      hz₂_c.comp continuous_neg.continuousOn hneg_mem,
      by simp [hz₁_0], by simp [hz₂_0],
      fun lam hlam ↦ ⟨hsub_Ω ⟨hlam_η₂ lam hlam, (hz_Ioo (-lam) (hneg_mem lam hlam)).1⟩,
        hsub_Ω ⟨hlam_η₂ lam hlam, (hz_Ioo (-lam) (hneg_mem lam hlam)).2⟩⟩,
      fun lam hlam ↦
        ⟨by simpa [show Λ (z₁ (-lam)) = lam by linarith [(hz_Λ (-lam) (hneg_mem lam hlam)).1]]
            using hΛ_f0 (z₁ (-lam)) (hz_Ioo (-lam) (hneg_mem lam hlam)).1,
         by simpa [show Λ (z₂ (-lam)) = lam by linarith [(hz_Λ (-lam) (hneg_mem lam hlam)).2]]
            using hΛ_f0 (z₂ (-lam)) (hz_Ioo (-lam) (hneg_mem lam hlam)).2⟩,
      fun lam hl ↦ hz_ne (-lam) (hneg_ne lam hl),
      ((hz₁_lim.comp htend_neg).congr fun _ ↦ by simp),
      ((hz₂_lim.comp htend_neg).congr fun _ ↦ by simp)⟩
  · obtain ⟨δ₀, hδ₀, y₁, y₂, hy₁_c, hy₂_c, hy₁_0, hy₂_0, hy_Ioo, hy_Λ, hy_ne, hy₁_lim, hy₂_lim⟩ :=
      exists_two_pos_sqrt_inverses hε₂ hΛ_cd hΛ0 hdΛ0 (hκ_eq ▸ hκ_pos)
    rw [hκ_eq, ← abs_of_pos hκ_pos] at hy₁_lim hy₂_lim
    let δ := min δ₀ η₂
    have hδ : 0 < δ := lt_min hδ₀ hη₂
    let D₂ : Set ℝ := Ico 0 δ
    have hsub_δ₀ : D₂ ⊆ Ico 0 δ₀ := Ico_subset_Ico_right (min_le_left δ₀ η₂)
    have hlam_η₂ : ∀ lam ∈ D₂, lam ∈ Ioo (-η₂) η₂ := fun lam hlam ↦
      ⟨by linarith [hlam.1, hδ], lt_of_lt_of_le hlam.2 (min_le_right δ₀ η₂)⟩
    refine ⟨δ, D₂, y₁, y₂, hδ, .inl ⟨hκ_pos, rfl⟩, hy₁_c.mono hsub_δ₀, hy₂_c.mono hsub_δ₀,
      hy₁_0, hy₂_0,
      fun lam hlam ↦ ⟨hsub_Ω ⟨hlam_η₂ lam hlam, (hy_Ioo lam (hsub_δ₀ hlam)).1⟩,
        hsub_Ω ⟨hlam_η₂ lam hlam, (hy_Ioo lam (hsub_δ₀ hlam)).2⟩⟩,
      fun lam hlam ↦ ?_,
      fun lam hlam ↦ hy_ne lam ⟨hsub_δ₀ hlam.1, hlam.2⟩,
      hy₁_lim.mono_left (nhdsWithin_mono 0 fun lam hl ↦ ⟨hsub_δ₀ hl.1, hl.2⟩),
      hy₂_lim.mono_left (nhdsWithin_mono 0 fun lam hl ↦ ⟨hsub_δ₀ hl.1, hl.2⟩)⟩
    refine ⟨?_, ?_⟩
    · simpa [(hy_Λ lam (hsub_δ₀ hlam)).1] using hΛ_f0 (y₁ lam) (hy_Ioo lam (hsub_δ₀ hlam)).1
    · simpa [(hy_Λ lam (hsub_δ₀ hlam)).2] using hΛ_f0 (y₂ lam) (hy_Ioo lam (hsub_δ₀ hlam)).2

private lemma tendsto_complementW_div_sqrt_zero {m₂ : ℕ}
    {W : ℝ × ℝ → Fin m₂ → ℝ} {η₀ ε₀ δ L : ℝ} {D₂ : Set ℝ} {y : ℝ → ℝ}
    (hη₀ : 0 < η₀) (hε₀ : 0 < ε₀) (hδ : 0 < δ)
    (hW_cd : ContDiffOn ℝ 2 W (Ioo (-η₀) η₀ ×ˢ Ioo (-ε₀) ε₀))
    (hW0 : W (0, 0) = 0) (hWy0 : fderiv ℝ W (0, 0) (0, 1) = 0)
    (hD₂_dom : D₂ = Ico 0 δ ∨ D₂ = Ioc (-δ) 0)
    (hy_cont : ContinuousOn y D₂) (hy0 : y 0 = 0) (hy_ne : ∀ lam ∈ D₂ \ {0}, y lam ≠ 0)
    (hy_lim : Tendsto (fun lam ↦ |y lam| / Real.sqrt |lam|) (𝓝[D₂ \ {0}] 0) (𝓝 L))
    (d : Fin m₂) :
    Tendsto (fun lam ↦ |W (lam, y lam) d| / Real.sqrt |lam|) (𝓝[D₂ \ {0}] 0) (𝓝 0) := by
  have h0D₂ : (0 : ℝ) ∈ D₂ := by rcases hD₂_dom with rfl | rfl <;> simp [hδ]
  have hRect_open : IsOpen (Ioo (-η₀) η₀ ×ˢ Ioo (-ε₀) ε₀) := isOpen_Ioo.prod isOpen_Ioo
  have h0Rect : ((0 : ℝ), (0 : ℝ)) ∈ Ioo (-η₀) η₀ ×ˢ Ioo (-ε₀) ε₀ :=
    ⟨⟨neg_lt_zero.mpr hη₀, hη₀⟩, ⟨neg_lt_zero.mpr hε₀, hε₀⟩⟩
  have hW_c1 : ContDiffOn ℝ 1 W (Ioo (-η₀) η₀ ×ˢ Ioo (-ε₀) ε₀) := hW_cd.of_le (by norm_num)
  have hW_fd_cont : ContinuousAt (fun p ↦ ‖fderiv ℝ W p‖) (0, 0) :=
    ((hW_c1.continuousOn_fderiv_of_isOpen hRect_open le_rfl).continuousAt
      (hRect_open.mem_nhds h0Rect)).norm
  let M : ℝ := ‖fderiv ℝ W (0, 0)‖ + 1
  have hM_nn : 0 ≤ M := by positivity
  obtain ⟨r, hr, hr_ball⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem (hRect_open.mem_nhds h0Rect)
      (show ∀ᶠ p in 𝓝 ((0 : ℝ), (0 : ℝ)), ‖fderiv ℝ W p‖ < M from
        hW_fd_cont.eventually (gt_mem_nhds (lt_add_one ‖fderiv ℝ W (0, 0)‖))))
  have hball_diff : ∀ p ∈ Metric.ball ((0 : ℝ), (0 : ℝ)) r, DifferentiableAt ℝ W p :=
    fun p hp ↦ (hW_c1.contDiffAt (hRect_open.mem_nhds (hr_ball hp).1)).differentiableAt
      one_ne_zero
  have hy_tend : Tendsto y (𝓝[D₂ \ {0}] 0) (𝓝 0) :=
    ((hy_cont.continuousWithinAt h0D₂).tendsto.mono_left
      (nhdsWithin_mono 0 Set.sdiff_subset)).trans_eq (congrArg 𝓝 hy0)
  have h1_ev : ∀ᶠ lam in 𝓝[D₂ \ {0}] (0 : ℝ),
      |W (lam, y lam) d - W (0, y lam) d| / Real.sqrt |lam| ≤ M * Real.sqrt |lam| := by
    have hlam_tend : Tendsto (fun lam : ℝ ↦ lam) (𝓝[D₂ \ {0}] 0) (𝓝 0) :=
      continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    filter_upwards [hlam_tend.eventually (Metric.ball_mem_nhds 0 hr),
      hy_tend.eventually (Metric.ball_mem_nhds 0 hr), self_mem_nhdsWithin] with
        lam hlam_b hy_b ⟨_, hne⟩
    have hp1 : (lam, y lam) ∈ Metric.ball ((0 : ℝ), (0 : ℝ)) r := by
      rw [Metric.mem_ball, Prod.dist_eq]
      exact max_lt (by simpa using hlam_b) (by simpa using hy_b)
    have hp2 : ((0 : ℝ), y lam) ∈ Metric.ball ((0 : ℝ), (0 : ℝ)) r := by
      rw [Metric.mem_ball, Prod.dist_eq, dist_self]
      exact max_lt hr (by simpa using hy_b)
    have hmvt := (convex_ball ((0 : ℝ), (0 : ℝ)) r).norm_image_sub_le_of_norm_fderiv_le
      hball_diff (fun p hp ↦ (hr_ball hp).2.le) hp2 hp1
    have hnorm_diff : ‖(lam, y lam) - ((0 : ℝ), y lam)‖ = |lam| := by
      rw [Prod.mk_sub_mk, sub_zero, sub_self, Prod.norm_def, norm_zero, Real.norm_eq_abs,
        max_eq_left (abs_nonneg lam)]
    have hcoord : |W (lam, y lam) d - W (0, y lam) d| ≤ M * |lam| :=
      (norm_le_pi_norm (W (lam, y lam) - W (0, y lam)) d).trans (hmvt.trans_eq (by rw [hnorm_diff]))
    have hsqrt_pos : 0 < Real.sqrt |lam| := Real.sqrt_pos.mpr (abs_pos.mpr hne)
    calc |W (lam, y lam) d - W (0, y lam) d| / Real.sqrt |lam|
        ≤ (M * |lam|) / Real.sqrt |lam| := div_le_div_of_nonneg_right hcoord hsqrt_pos.le
      _ = M * Real.sqrt |lam| := by
          rw [mul_div_assoc]
          refine congrArg (M * ·) ?_
          rw [div_eq_iff hsqrt_pos.ne', Real.mul_self_sqrt (abs_nonneg lam)]
  have h1_lim : Tendsto (fun lam ↦ |W (lam, y lam) d - W (0, y lam) d| / Real.sqrt |lam|)
      (𝓝[D₂ \ {0}] 0) (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using ((Real.continuous_sqrt.continuousAt.comp
        (continuous_abs.continuousAt (x := (0 : ℝ)))).tendsto.mono_left
          nhdsWithin_le_nhds).const_mul M)
      (Eventually.of_forall fun _ ↦ div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)) h1_ev
  have h2_lim : Tendsto (fun lam ↦ |W (0, y lam) d| / Real.sqrt |lam|) (𝓝[D₂ \ {0}] 0) (𝓝 0) := by
    have hW_diff0 := (hW_c1.contDiffAt (hRect_open.mem_nhds h0Rect)).differentiableAt one_ne_zero
    have hWd_hd : HasDerivAt (fun t : ℝ ↦ W (0, t) d) 0 0 := by
      have hc := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m₂ ↦ ℝ)
        d).hasFDerivAt.comp_hasDerivAt 0 (hasFDerivAt_timeSlice hW_diff0).hasDerivAt
      simpa [Function.comp_def, spatialFDeriv_apply, hWy0] using hc
    have hslope : Tendsto (fun t : ℝ ↦ |W (0, t) d| / |t|) (𝓝[≠] 0) (𝓝 0) := by
      simpa [slope, hW0, div_eq_mul_inv, mul_comm] using
        (hasDerivAt_iff_tendsto_slope.mp hWd_hd).abs
    have hy_ne_tend : Tendsto y (𝓝[D₂ \ {0}] 0) (𝓝[≠] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hy_tend
        (eventually_nhdsWithin_of_forall hy_ne)
    refine ((hslope.comp hy_ne_tend).mul hy_lim).congr' ?_ |>.trans (by rw [zero_mul])
    filter_upwards [self_mem_nhdsWithin] with lam hlam
    dsimp only [Function.comp_apply]
    rw [div_mul_div_cancel₀ (abs_ne_zero.mpr (hy_ne lam hlam))]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using h1_lim.add h2_lim)
    (Eventually.of_forall fun _ ↦ div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))
    (Eventually.of_forall fun lam ↦ ?_)
  calc |W (lam, y lam) d| / Real.sqrt |lam|
      = |(W (lam, y lam) d - W (0, y lam) d) + W (0, y lam) d| / Real.sqrt |lam| := by ring_nf
    _ ≤ (|W (lam, y lam) d - W (0, y lam) d| + |W (0, y lam) d|) / Real.sqrt |lam| :=
        div_le_div_of_nonneg_right (abs_add_le _ _) (Real.sqrt_nonneg _)
    _ = |W (lam, y lam) d - W (0, y lam) d| / Real.sqrt |lam| +
        |W (0, y lam) d| / Real.sqrt |lam| := add_div _ _ _

/-- Full branch-extension theorem in the degenerate-Hessian pitchfork regime (`H ∈ Im` and
`ψ_{yyy}(0, 0) ≠ 0`): any `C³` equilibrium branch `(b₁, b_c)` of `F^{N₁}` on any branch domain `D₁`
with `ψ(λ, 0) = 0` near `0` and `ψ_{yλ}(0, 0) ≠ 0` spawns a `C¹` central extension `(b₁, b_c, b₂₀)`
on `D₁ ∩ (-δ, δ)` (a bifurcation branch whenever `(b₁, b_c)` is a bifurcation branch) and, whenever
`D₁ ∩ D₂` is a branch domain (where `D₂ = [0, δ)` or `(-δ, 0]` according to the sign of
`-ψ_{yyy} / (3 ψ_{yλ})`), two distinct `√|λ|`-rate bifurcation branches `(b₁, b_c, b₂₁)` and
`(b₁, b_c, b₂₂)` on `D₁ ∩ D₂`. -/
theorem remark_L1971_pitchfork_extension {m₁ m₂ : ℕ}
    (W₁ : Matrix (Fin (m₁ + 1)) (Fin (m₁ + 1)) ℝ)
    {W₂ : Matrix (Fin (m₂ + 1)) (Fin (m₂ + 1)) ℝ} (hff : IsFFCN W₂)
    {g : ℝ × ℝ → ℝ} {h : ℝ × ℝ × ℝ → ℝ} (hdiff : IsDiffusive h)
    (hg : ContDiffAt ℝ 3 g (0, 0)) (hh : ContDiffAt ℝ 3 h (0, 0, 0))
    (hg_triv : ∀ᶠ lam in 𝓝 (0 : ℝ), g (0, lam) = 0)
    {D₁ : Set ℝ} {b₁ : ℝ → Fin m₁ → ℝ} {b_c : ℝ → ℝ}
    (hb₁ : IsEquilibriumBranch (admissibleSystem W₁ g h) D₁
      (fun lam ↦ Fin.snoc (α := fun _ ↦ ℝ) (b₁ lam) (b_c lam)))
    (hbc_cd : ContDiffAt ℝ 3 b_c 0)
    {μ : ℝ} {v vstar : Fin m₂ → ℝ}
    (hcond : fderiv ℝ g (0, 0) (1, 0) + μ * fderiv ℝ h (0, 0, 0) (1, 0, 0) = 0)
    (hh1 : fderiv ℝ h (0, 0, 0) (1, 0, 0) ≠ 0)
    (hmult : (dropFirstSubmatrix W₂.outLaplacian).charpoly.rootMultiplicity μ = 1)
    (hv0 : v ≠ 0) (hv : dropFirstSubmatrix W₂.outLaplacian *ᵥ v = μ • v)
    (hvstar0 : vstar ≠ 0) (hvstar : (dropFirstSubmatrix W₂.outLaplacian)ᵀ *ᵥ vstar = μ • vstar)
    (hH_in : hessianQuadH W₂ g h v ∈ LinearMap.range (tailJacobianMatrix W₂ g h).toLin')
    (hpsi_ylam : deriv (fun lam ↦ deriv (fun y ↦
      tailReducedPsi 3 W₂ g h b_c μ v vstar (by decide) hg hh hdiff hbc_cd
        (bc_zero_of_isEquilibriumBranch hb₁) hcond hh1 hmult hv0 hv hvstar0 hvstar
        (lam, y)) 0) 0 ≠ 0)
    (hpsi_yyy : iteratedDeriv 3 (fun y ↦
      tailReducedPsi 3 W₂ g h b_c μ v vstar (by decide) hg hh hdiff hbc_cd
        (bc_zero_of_isEquilibriumBranch hb₁) hcond hh1 hmult hv0 hv hvstar0 hvstar
        (0, y)) 0 ≠ 0)
    (hpsi_triv : ∀ᶠ lam in 𝓝 (0 : ℝ),
      tailReducedPsi 3 W₂ g h b_c μ v vstar (by decide) hg hh hdiff hbc_cd
        (bc_zero_of_isEquilibriumBranch hb₁) hcond hh1 hmult hv0 hv hvstar0 hvstar
        (lam, 0) = 0) :
    let ψ := tailReducedPsi 3 W₂ g h b_c μ v vstar (by decide) hg hh hdiff hbc_cd
      (bc_zero_of_isEquilibriumBranch hb₁) hcond hh1 hmult hv0 hv hvstar0 hvstar
    let κ := -iteratedDeriv 3 (fun y ↦ ψ (0, y)) 0 /
      (3 * deriv (fun lam ↦ deriv (fun y ↦ ψ (lam, y)) 0) 0)
    ∃ (δ : ℝ) (D₂ : Set ℝ) (b₂₀ b₂₁ b₂₂ : ℝ → Fin m₂ → ℝ),
      0 < δ ∧ ((0 < κ ∧ D₂ = Ico 0 δ) ∨ (κ < 0 ∧ D₂ = Ioc (-δ) 0)) ∧
      ContDiffOn ℝ 1 b₂₀ (Ioo (-δ) δ) ∧
      (∀ lam ∈ Ioo (-δ) δ, b₂₀ lam =
        tailComplementW 3 W₂ g h b_c μ v vstar (by decide) hg hh hdiff hbc_cd
          (bc_zero_of_isEquilibriumBranch hb₁) hcond hh1 hmult hv0 hv hvstar0 hvstar
          (lam, 0)) ∧
      IsEquilibriumBranch (admissibleSystem (coalesceMatrix W₁ W₂) g h) (D₁ ∩ Ioo (-δ) δ)
        (fun lam ↦ joinVec (b₁ lam) (b_c lam) (b₂₀ lam)) ∧
      (IsBifurcationBranch (admissibleSystem W₁ g h) D₁
          (fun lam ↦ Fin.snoc (α := fun _ ↦ ℝ) (b₁ lam) (b_c lam)) →
        IsBifurcationBranch (admissibleSystem (coalesceMatrix W₁ W₂) g h) (D₁ ∩ Ioo (-δ) δ)
          (fun lam ↦ joinVec (b₁ lam) (b_c lam) (b₂₀ lam))) ∧
      (IsBranchDomain (D₁ ∩ D₂) →
        IsBifurcationBranch (admissibleSystem (coalesceMatrix W₁ W₂) g h) (D₁ ∩ D₂)
          (fun lam ↦ joinVec (b₁ lam) (b_c lam) (b₂₁ lam)) ∧
        IsBifurcationBranch (admissibleSystem (coalesceMatrix W₁ W₂) g h) (D₁ ∩ D₂)
          (fun lam ↦ joinVec (b₁ lam) (b_c lam) (b₂₂ lam))) ∧
      (∀ lam ∈ D₂ \ {0}, b₂₁ lam ≠ b₂₂ lam ∧ b₂₁ lam ≠ b₂₀ lam ∧ b₂₂ lam ≠ b₂₀ lam) ∧
      ∀ d : Fin m₂, v d ≠ 0 →
        ∃ c > (0 : ℝ),
          Tendsto (fun lam ↦ |b₂₁ lam d| / Real.sqrt |lam|) (𝓝[D₂ \ {0}] 0) (𝓝 c) ∧
          Tendsto (fun lam ↦ |b₂₂ lam d| / Real.sqrt |lam|) (𝓝[D₂ \ {0}] 0) (𝓝 c) := by
  intro ψ κ
  have hbc0 : b_c 0 = 0 := bc_zero_of_isEquilibriumBranch hb₁
  let W := tailComplementW 3 W₂ g h b_c μ v vstar (by decide) hg hh hdiff hbc_cd hbc0
    hcond hh1 hmult hv0 hv hvstar0 hvstar
  obtain ⟨η₀, hη₀, ε₀, hε₀, hW_cd, hpsi_cd, _, hred_iff⟩ :=
    exists_rect_tailLyapunovSchmidt 3 W₂ g h b_c μ v vstar (by decide) hg hh hdiff hbc_cd hbc0
      hcond hh1 hmult hv0 hv hvstar0 hvstar hg_triv.self_of_nhds
  obtain ⟨r₁, hr₁, hr₁_ball⟩ := Metric.mem_nhds_iff.mp hpsi_triv
  let η₁ := min η₀ r₁
  have hη₁ : 0 < η₁ := lt_min hη₀ hr₁
  have hsub_rect : Ioo (-η₁) η₁ ×ˢ Ioo (-ε₀) ε₀ ⊆ Ioo (-η₀) η₀ ×ˢ Ioo (-ε₀) ε₀ := fun p hp ↦
    ⟨⟨by linarith [hp.1.1, min_le_left η₀ r₁], by linarith [hp.1.2, min_le_left η₀ r₁]⟩, hp.2⟩
  have hψ0 : ∀ lam ∈ Ioo (-η₁) η₁, ψ (lam, 0) = 0 := fun lam hlam ↦
    hr₁_ball (by
      simpa [Real.ball_eq_Ioo] using
        ⟨by linarith [hlam.1, min_le_right η₀ r₁], by linarith [hlam.2, min_le_right η₀ r₁]⟩)
  have hψyy0 : deriv (deriv (fun y ↦ ψ (0, y))) 0 = 0 := by
    by_contra hne
    exact ((deriv_deriv_tailReducedPsi_y_zero_ne_zero_iff 3 W₂ g h b_c μ v vstar (by decide)
      hg hh hdiff hbc_cd hbc0 hcond hh1 hmult hv0 hv hvstar0 hvstar).mp hne) hH_in
  obtain ⟨δ₀, D₂₀, y₁, y₂, hδ₀, hD₂₀_form, hy₁_c, hy₂_c, hy₁_0, hy₂_0, hy_mem, hy_psi, hy_ne,
      hy₁_lim, hy₂_lim⟩ :=
    exists_pitchfork_scalar_branches hη₁ hε₀ (by simpa using hpsi_cd.mono hsub_rect) hψ0
      (deriv_tailReducedPsi_y_zero 3 W₂ g h b_c μ v vstar (by decide) hg hh hdiff hbc_cd hbc0
        hcond hh1 hmult hv0 hv hvstar0 hvstar)
      hpsi_ylam hψyy0 hpsi_yyy
  let δ := min δ₀ η₁
  have hδ : 0 < δ := lt_min hδ₀ hη₁
  have hδη₁ : δ ≤ η₁ := min_le_right _ _
  have hδδ₀ : δ ≤ δ₀ := min_le_left _ _
  have hIoo_sub_η₁ : Ioo (-δ) δ ⊆ Ioo (-η₁) η₁ := fun lam hlam ↦
    ⟨by linarith [hlam.1, hδη₁], by linarith [hlam.2, hδη₁]⟩
  let D₂ : Set ℝ := D₂₀ ∩ Ioo (-δ) δ
  have hD₂_sub_D₂₀ : D₂ ⊆ D₂₀ := Set.inter_subset_left
  have hD₂_form : (0 < κ ∧ D₂ = Ico 0 δ) ∨ (κ < 0 ∧ D₂ = Ioc (-δ) 0) := by
    rcases hD₂₀_form with ⟨hκ, hD⟩ | ⟨hκ, hD⟩
    · refine .inl ⟨hκ, ?_⟩
      ext lam; simp only [D₂, hD, mem_inter_iff, mem_Ico, mem_Ioo]
      exact ⟨fun ⟨a, b⟩ ↦ ⟨a.1, b.2⟩,
        fun ⟨a, b⟩ ↦ ⟨⟨a, lt_of_lt_of_le b hδδ₀⟩, ⟨by linarith, b⟩⟩⟩
    · refine .inr ⟨hκ, ?_⟩
      ext lam; simp only [D₂, hD, mem_inter_iff, mem_Ioc, mem_Ioo]
      exact ⟨fun ⟨a, b⟩ ↦ ⟨b.1, a.2⟩,
        fun ⟨a, b⟩ ↦ ⟨⟨lt_of_le_of_lt (neg_le_neg hδδ₀) a, b⟩, ⟨a, by linarith⟩⟩⟩
  let b₂₀ : ℝ → Fin m₂ → ℝ := fun lam ↦ W (lam, 0)
  let b₂₁ : ℝ → Fin m₂ → ℝ := fun lam ↦ y₁ lam • v + W (lam, y₁ lam)
  let b₂₂ : ℝ → Fin m₂ → ℝ := fun lam ↦ y₂ lam • v + W (lam, y₂ lam)
  have hW0 : W (0, 0) = 0 := tailComplementW_zero 3 W₂ g h b_c μ v vstar (by decide) hg hh hdiff
    hbc_cd hbc0 hcond hh1 hmult hv0 hv hvstar0 hvstar
  have hb₂₀_cd : ContDiffOn ℝ 1 b₂₀ (Ioo (-δ) δ) :=
    (hW_cd.of_le (by norm_num)).comp (contDiffOn_id.prodMk contDiffOn_const)
      fun lam hlam ↦ hsub_rect ⟨hIoo_sub_η₁ hlam, ⟨neg_lt_zero.mpr hε₀, hε₀⟩⟩
  have hb₂₀_tail : ∀ lam ∈ Ioo (-δ) δ, tailSystem W₂ g h (b_c lam, b₂₀ lam, lam) = 0 :=
    fun lam hlam ↦ by
      simpa [b₂₀, reducedTailPhi_apply] using
        (hred_iff (lam, 0) (hsub_rect ⟨hIoo_sub_η₁ hlam, ⟨neg_lt_zero.mpr hε₀, hε₀⟩⟩)).mpr
          (hψ0 lam (hIoo_sub_η₁ hlam))
  have hb_branch {y : ℝ → ℝ} (hy_c : ContinuousOn y D₂) (hy0 : y 0 = 0)
      (hy_m : ∀ lam ∈ D₂, (lam, y lam) ∈ Ioo (-η₁) η₁ ×ˢ Ioo (-ε₀) ε₀)
      (hy_p : ∀ lam ∈ D₂, ψ (lam, y lam) = 0) (hy_nz : ∀ lam ∈ D₂, lam ≠ 0 → y lam ≠ 0)
      (hdom : IsBranchDomain (D₁ ∩ D₂)) :
      IsBifurcationBranch (admissibleSystem (coalesceMatrix W₁ W₂) g h) (D₁ ∩ D₂)
        (fun lam ↦ joinVec (b₁ lam) (b_c lam) (y lam • v + W (lam, y lam))) := by
    have hcont : ContinuousOn (fun lam ↦ y lam • v + W (lam, y lam)) D₂ :=
      (hy_c.smul continuousOn_const).add
        (hW_cd.continuousOn.comp (continuousOn_id.prodMk hy_c) fun lam hl ↦ hsub_rect (hy_m lam hl))
    have htail : ∀ lam ∈ D₂, tailSystem W₂ g h (b_c lam, y lam • v + W (lam, y lam), lam) = 0 :=
      fun lam hl ↦ by
        simpa [reducedTailPhi_apply] using (hred_iff (lam, y lam) (hsub_rect (hy_m lam hl))).mpr
          (hy_p lam hl)
    have hne : ∀ lam ∈ D₂, lam ≠ 0 → y lam • v + W (lam, y lam) ≠ 0 := fun lam hl hne h0 ↦ by
      have hd : v ⬝ᵥ W (lam, y lam) = 0 := dotProduct_tailComplementW 3 W₂ g h b_c μ v vstar
        (by decide) hg hh hdiff hbc_cd hbc0 hcond hh1 hmult hv0 hv hvstar0 hvstar (lam, y lam)
      have hdot := congrArg (v ⬝ᵥ ·) h0
      rw [dotProduct_add, dotProduct_smul, smul_eq_mul, hd, add_zero, dotProduct_zero,
        mul_eq_zero] at hdot
      exact hy_nz lam hl hne (hdot.resolve_right (dotProduct_self_ne_zero_of_ne_zero hv0))
    exact isBifurcationBranch_joinVec_of_right hff hdiff hb₁ Set.inter_subset_left hdom
      (by simp [hy0, hW0]) (hcont.mono Set.inter_subset_right) (fun lam hl ↦ htail lam hl.2)
      (fun lam hl hne0 ↦ hne lam hl.2 hne0)
  have hdot_y (y : ℝ → ℝ) (lam : ℝ) : v ⬝ᵥ (y lam • v + W (lam, y lam)) = y lam * (v ⬝ᵥ v) := by
    have hd : v ⬝ᵥ W (lam, y lam) = 0 := dotProduct_tailComplementW 3 W₂ g h b_c μ v vstar
      (by decide) hg hh hdiff hbc_cd hbc0 hcond hh1 hmult hv0 hv hvstar0 hvstar (lam, y lam)
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul, hd, add_zero]
  have hvv : v ⬝ᵥ v ≠ 0 := dotProduct_self_ne_zero_of_ne_zero hv0
  refine ⟨δ, D₂, b₂₀, b₂₁, b₂₂, hδ, hD₂_form, hb₂₀_cd, fun _ _ ↦ rfl,
    isEquilibriumBranch_joinVec hff hdiff hb₁ Set.inter_subset_left (hb₁.1.inter_Ioo hδ) hW0
      (hb₂₀_cd.continuousOn.mono Set.inter_subset_right) (fun lam hlam ↦ hb₂₀_tail lam hlam.2),
    fun hb₁_bif ↦ isBifurcationBranch_joinVec_of_left hff hdiff hb₁_bif hδ hW0
      (hb₂₀_cd.continuousOn.mono Set.inter_subset_right) (fun lam hlam ↦ hb₂₀_tail lam hlam.2),
    fun hdom ↦ ⟨hb_branch (hy₁_c.mono hD₂_sub_D₂₀) hy₁_0
      (fun l hl ↦ (hy_mem l (hD₂_sub_D₂₀ hl)).1) (fun l hl ↦ (hy_psi l (hD₂_sub_D₂₀ hl)).1)
      (fun l hl hne ↦ (hy_ne l ⟨hD₂_sub_D₂₀ hl, hne⟩).2.1) hdom,
      hb_branch (hy₂_c.mono hD₂_sub_D₂₀) hy₂_0 (fun l hl ↦ (hy_mem l (hD₂_sub_D₂₀ hl)).2)
        (fun l hl ↦ (hy_psi l (hD₂_sub_D₂₀ hl)).2)
        (fun l hl hne ↦ (hy_ne l ⟨hD₂_sub_D₂₀ hl, hne⟩).2.2) hdom⟩,
    fun lam ⟨hlam, hne⟩ ↦ ?_, fun d hvd ↦ ?_⟩
  · obtain ⟨h12, h10, h20⟩ := hy_ne lam ⟨hD₂_sub_D₂₀ hlam, hne⟩
    have hd0 : v ⬝ᵥ b₂₀ lam = 0 := dotProduct_tailComplementW 3 W₂ g h b_c μ v vstar (by decide)
      hg hh hdiff hbc_cd hbc0 hcond hh1 hmult hv0 hv hvstar0 hvstar (lam, 0)
    refine ⟨fun heq ↦ ?_, fun heq ↦ ?_, fun heq ↦ ?_⟩
    · have hdot := congrArg (v ⬝ᵥ ·) heq
      dsimp only [b₂₁, b₂₂] at hdot
      rw [hdot_y y₁ lam, hdot_y y₂ lam] at hdot
      exact h12 (mul_right_cancel₀ hvv hdot)
    · have hdot := congrArg (v ⬝ᵥ ·) heq
      dsimp only [b₂₁] at hdot
      rw [hdot_y y₁ lam, hd0, mul_eq_zero] at hdot
      exact h10 (hdot.resolve_right hvv)
    · have hdot := congrArg (v ⬝ᵥ ·) heq
      dsimp only [b₂₂] at hdot
      rw [hdot_y y₂ lam, hd0, mul_eq_zero] at hdot
      exact h20 (hdot.resolve_right hvv)
  · have hD₂_pure : D₂ = Ico 0 δ ∨ D₂ = Ioc (-δ) 0 := by
      rcases hD₂_form with ⟨_, h⟩ | ⟨_, h⟩ <;> [exact .inl h; exact .inr h]
    have hD₂_nhds : 𝓝[D₂ \ {0}] (0 : ℝ) ≤ 𝓝[D₂₀ \ {0}] (0 : ℝ) :=
      nhdsWithin_mono 0 fun lam ⟨h1, h2⟩ ↦ ⟨hD₂_sub_D₂₀ h1, h2⟩
    have hWy0 : fderiv ℝ W (0, 0) (0, 1) = 0 :=
      fderiv_tailComplementW_apply_inr 3 W₂ g h b_c μ v vstar (by decide) hg hh hdiff hbc_cd
        hbc0 hcond hh1 hmult hv0 hv hvstar0 hvstar
    have hκ_ne : κ ≠ 0 := by rcases hD₂_form with ⟨hκ, _⟩ | ⟨hκ, _⟩ <;> linarith
    let c : ℝ := |v d| * Real.sqrt (2 / |κ|)
    have hc_pos : 0 < c :=
      mul_pos (abs_pos.mpr hvd) (Real.sqrt_pos.mpr (div_pos two_pos (abs_pos.mpr hκ_ne)))
    have h_rate (y : ℝ → ℝ) (hy_c : ContinuousOn y D₂) (hy0 : y 0 = 0)
        (hy_nz : ∀ lam ∈ D₂ \ {0}, y lam ≠ 0)
        (hy_lim' : Tendsto (fun lam ↦ |y lam| / Real.sqrt |lam|) (𝓝[D₂ \ {0}] 0)
          (𝓝 (Real.sqrt (2 / |κ|)))) :
        Tendsto (fun lam ↦ |(y lam • v + W (lam, y lam)) d| / Real.sqrt |lam|)
          (𝓝[D₂ \ {0}] 0) (𝓝 c) := by
      have hW_lim' := tendsto_complementW_div_sqrt_zero hη₀ hε₀ hδ
        (hW_cd.of_le (by norm_num)) hW0 hWy0 hD₂_pure hy_c hy0 hy_nz hy_lim' d
      have hmain : Tendsto (fun lam ↦ |v d| * (|y lam| / Real.sqrt |lam|))
          (𝓝[D₂ \ {0}] 0) (𝓝 c) := hy_lim'.const_mul |v d|
      have hdiff_lim : Tendsto (fun lam ↦ |(y lam • v + W (lam, y lam)) d| / Real.sqrt |lam| -
          |v d| * (|y lam| / Real.sqrt |lam|)) (𝓝[D₂ \ {0}] 0) (𝓝 0) := by
        refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
        have h_abs : Tendsto (fun lam ↦ |(|(y lam • v + W (lam, y lam)) d| / Real.sqrt |lam| -
            |v d| * (|y lam| / Real.sqrt |lam|))|) (𝓝[D₂ \ {0}] 0) (𝓝 0) :=
          tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hW_lim'
            (Eventually.of_forall fun _ ↦ abs_nonneg _) (Eventually.of_forall fun lam ↦ by
              have htri : |(|y lam * v d + W (lam, y lam) d| - |y lam * v d|)| ≤
                  |W (lam, y lam) d| := by
                simpa only [add_sub_cancel_left] using
                  abs_abs_sub_abs_le_abs_sub (y lam * v d + W (lam, y lam) d) (y lam * v d)
              have hdiv_abs : |(|(y lam • v + W (lam, y lam)) d| / Real.sqrt |lam| -
                    |v d| * (|y lam| / Real.sqrt |lam|))| =
                  abs ((|y lam * v d + W (lam, y lam) d| - |y lam * v d|) / Real.sqrt |lam|) := by
                congr 1; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, abs_mul]; ring
              rw [hdiv_abs, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
              exact div_le_div_of_nonneg_right htri (Real.sqrt_nonneg _))
        simpa [Real.norm_eq_abs] using h_abs
      simpa using hdiff_lim.add hmain
    exact ⟨c, hc_pos,
      h_rate y₁ (hy₁_c.mono hD₂_sub_D₂₀) hy₁_0
        (fun l hl ↦ (hy_ne l ⟨hD₂_sub_D₂₀ hl.1, hl.2⟩).2.1) (hy₁_lim.mono_left hD₂_nhds),
      h_rate y₂ (hy₂_c.mono hD₂_sub_D₂₀) hy₂_0
        (fun l hl ↦ (hy_ne l ⟨hD₂_sub_D₂₀ hl.1, hl.2⟩).2.2) (hy₂_lim.mono_left hD₂_nhds)⟩

end RemarkL1971

end Papers.arxiv_2311_13506
