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
public import Papers.arxiv_2311_13506.BifurcationShared
public import Papers.arxiv_2311_13506.Defs
public import Papers.arxiv_2311_13506.ExamplesFold
public import Papers.arxiv_2311_13506.ExamplesShared
public import Papers.arxiv_2311_13506.ExamplesSpectrum
public import Papers.arxiv_2311_13506.LyapunovSchmidtTail
public import Papers.arxiv_2311_13506.Spectrum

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
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Calculus.SecondDerivative

/-!
# Section 3.2 Concrete Shared-Eigenvalue Example: Figure 6

Formalization of the Figure 6 shared-eigenvalue coalescence bifurcation example
(`\label{Fig:ex_gener_5}`, `main.tex:1889–1951`) in Section 3.2 of Aguiar and Soares
(`arXiv:2311.13506v1`), proved under standard Lean axioms.

## Main declarations

- `fig6W1`, `fig6W2`, `isConnectedNetwork_fig6W1`, `isConnectedNetwork_fig6W2`,
  `isConnectedNetwork_coalesceMatrix_fig6`, `isFFCN_fig6W2`: network adjacency matrices (`2 × 2`
  and `3 × 3`) for Figure 6 and their FFCN/connectivity properties.
- `fig6W1_outLaplacian`, `fig6W2_outLaplacian`, `dropFirstSubmatrix_fig6W2_outLaplacian`,
  `firstCol_fig6W2_outLaplacian`, `charpoly_fig6W2_tail`, `hessianQuadH_fig6W2`: exact Laplacian
  and quadratic-Hessian formulas matching `main.tex:1896–1907`.
- `exists_fig6_coalescence_branches`: constructs the transcritical bifurcation branch `(b_w, b_u)`
  of `fig6W1` under `g_x + 3 h₁ = 0` and extends it via the synchronized tail `![s(λ), s(λ)]`,
  the cancellation identity `ψ_{yλ} + y₀'(0) ψ_{yy} = (9/5)(g_{xλ} + 3 h_{1λ}) ≠ 0`, and
  `prop_extbif2_of_morse_condition` to two distinct `C¹` linear-rate bifurcation branches of
  `admissibleSystem (coalesceMatrix fig6W1 fig6W2) g h`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2311.13506v1`, Section 3.2):
- Figure 6 example and diagrams (`\label{Fig:ex_gener_5}`, L1889–1951): `fig6W1`, `fig6W2`,
  `hessianQuadH_fig6W2`, `exists_fig6_coalescence_branches`.

## Formalization Notes

None in Figure 6 (`L1889–1951`); note that `main.tex:1902–1906` writes `H` on `(1 / √3) • ![2, 1]`
while both `(1 / √3) • ![2, 1]` and unit `(1 / √5) • ![2, 1]` lie outside
`Im(\underline{\overline{J}}_F^{N₂})` iff `g_{xx} + 3 h_{11} ≠ 0`.
-/

public section

namespace Papers.arxiv_2311_13506

open Matrix Finset Filter Set Polynomial
open scoped Topology ContDiff

/-! ### 1. Figure 6 Network Matrices, Spectra, and Quadratic Hessian (`L1889–1951`) -/

section Fig6Example

/-- Two-cell bidirectional motif `N₁` of Figure 6 (`0 → 1` of weight `1`, `1 → 0` of weight `2`). -/
@[expose] def fig6W1 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 2], ![1, 0]]
lemma fig6W1_def : fig6W1 = Matrix.of ![![0, 2], ![1, 0]] := rfl
@[simp] theorem fig6W1_apply (i j : Fin 2) :
    fig6W1 i j = (![![0, 2], ![1, 0]] : Fin 2 → Fin 2 → ℝ) i j := rfl

/-- Three-cell feedforward motif `N₂` of Figure 6 (`0 → 1` (`-2`), `0 → 2` (`-2`), `1 → 2` (`-5`),
`2 → 1` (`10`)). -/
@[expose] def fig6W2 : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![0, 0, 0], ![-2, 0, 10], ![-2, -5, 0]]
lemma fig6W2_def : fig6W2 = Matrix.of ![![0, 0, 0], ![-2, 0, 10], ![-2, -5, 0]] := rfl
@[simp] theorem fig6W2_apply (i j : Fin 3) :
    fig6W2 i j = (![![0, 0, 0], ![-2, 0, 10], ![-2, -5, 0]] : Fin 3 → Fin 3 → ℝ) i j := rfl

theorem isConnectedNetwork_fig6W1 : IsConnectedNetwork fig6W1 := by
  refine ⟨fun u v ↦ ?_⟩
  have h01 : (couplingGraph fig6W1).Adj 0 1 := by
    rw [couplingGraph_adj]; exact ⟨by decide, .inr (by simp)⟩
  fin_cases u <;> fin_cases v <;>
    first | exact .refl _ | exact h01.reachable | exact h01.symm.reachable

theorem isConnectedNetwork_fig6W2 : IsConnectedNetwork fig6W2 := by
  have h01 : (couplingGraph fig6W2).Adj 0 1 :=
    (couplingGraph_adj fig6W2 0 1).mpr ⟨by decide, .inr (by simp)⟩
  have h02 : (couplingGraph fig6W2).Adj 0 2 :=
    (couplingGraph_adj fig6W2 0 2).mpr ⟨by decide, .inr (by simp)⟩
  have hc (x : Fin 3) : (couplingGraph fig6W2).Reachable 0 x := by
    fin_cases x <;> [exact .refl _; exact h01.reachable; exact h02.reachable]
  exact ⟨fun u v ↦ (hc u).symm.trans (hc v)⟩

theorem isConnectedNetwork_coalesceMatrix_fig6 :
    IsConnectedNetwork (coalesceMatrix fig6W1 fig6W2) :=
  isConnectedNetwork_coalesceMatrix isConnectedNetwork_fig6W1 isConnectedNetwork_fig6W2

theorem isFFCN_fig6W2 : IsFFCN fig6W2 := fun j ↦ by fin_cases j <;> rfl

theorem fig6W1_outLaplacian :
    fig6W1.outLaplacian = Matrix.of ![![2, -2], ![-1, 1]] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.outLaplacian_apply, Matrix.outWeight_def, Fin.sum_univ_two]

theorem fig6W2_outLaplacian :
    fig6W2.outLaplacian = Matrix.of ![![0, 0, 0], ![2, 8, -10], ![2, 5, -7]] := by
  ext i j; rw [outLaplacian_eq_valencyMatrix_sub]
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.outWeight_def, Fin.sum_univ_three] <;> norm_num

theorem dropFirstSubmatrix_fig6W2_outLaplacian :
    dropFirstSubmatrix fig6W2.outLaplacian = Matrix.of ![![8, -10], ![5, -7]] := by
  rw [fig6W2_outLaplacian]; ext i j; fin_cases i <;> fin_cases j <;> rfl

theorem firstCol_fig6W2_outLaplacian : firstCol fig6W2.outLaplacian = ![2, 2] := by
  rw [fig6W2_outLaplacian]; ext i; fin_cases i <;> rfl

theorem charpoly_fig6W2_tail :
    (dropFirstSubmatrix fig6W2.outLaplacian).charpoly = (X - C 3) * (X + C 2) := by
  rw [dropFirstSubmatrix_fig6W2_outLaplacian, Matrix.charpoly, Matrix.det_fin_two]
  simp only [Matrix.charmatrix_apply_eq,
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (0 : Fin 2) ≠ 1),
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (1 : Fin 2) ≠ 0),
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, map_neg, map_ofNat]
  ring

theorem rootMultiplicity_fig6W2_three :
    (dropFirstSubmatrix fig6W2.outLaplacian).charpoly.rootMultiplicity 3 = 1 := by
  rw [charpoly_fig6W2_tail, Polynomial.rootMultiplicity_mul (mul_ne_zero
    (Polynomial.X_sub_C_ne_zero 3) (by
      intro h0; have := congrArg (Polynomial.eval 0) h0; norm_num at this)),
    Polynomial.rootMultiplicity_X_sub_C,
    Polynomial.rootMultiplicity_eq_zero (by norm_num [Polynomial.IsRoot])]
  simp

/-- Exact quadratic Hessian `hessianQuadH fig6W2 g h z`, its evaluation on `(1 / √3) • ![2, 1]`
(`main.tex:1902–1907`), and its pairing `![1, -1] ⬝ᵥ H = (g_{xx} + 3 h_{11})(z₀² - z₁²) -
10 h_{12}(z₀ - z₁)(z₀ - 2 z₁)`. -/
theorem hessianQuadH_fig6W2 {g : ℝ × ℝ → ℝ} {h : ℝ × ℝ × ℝ → ℝ}
    (hdiff : IsDiffusive h) (hg : ContDiffAt ℝ 2 g (0, 0)) (hh : ContDiffAt ℝ 2 h (0, 0, 0)) :
    let gxx := iteratedDeriv 2 (fun x ↦ g (x, 0)) 0
    let h11 := iteratedDeriv 2 (fun u ↦ h (u, 0, 0)) 0
    let h12 := fderiv ℝ (fderiv ℝ h) (0, 0, 0) (1, 0, 0) (0, 1, 0)
    (∀ z : Fin 2 → ℝ,
      hessianQuadH fig6W2 g h z =
        ![gxx * z 0 ^ 2 + 8 * h11 * z 0 ^ 2 - 10 * h11 * z 1 ^ 2 + 20 * h12 * z 0 * z 1 -
            20 * h12 * z 1 ^ 2,
          gxx * z 1 ^ 2 + 5 * h11 * z 0 ^ 2 - 7 * h11 * z 1 ^ 2 + 10 * h12 * z 0 ^ 2 -
            10 * h12 * z 0 * z 1]) ∧
    (hessianQuadH fig6W2 g h ![2, 1] =
      ![2 * (2 * gxx + 10 * h12 + 11 * h11), gxx + 20 * h12 + 13 * h11]) ∧
    (hessianQuadH fig6W2 g h ((1 / Real.sqrt 3) • ![2, 1]) =
      ![(2 / 3 : ℝ) * (2 * gxx + 10 * h12 + 11 * h11),
        (1 / 3 : ℝ) * (gxx + 20 * h12 + 13 * h11)]) ∧
    (∀ z : Fin 2 → ℝ,
      ![1, -1] ⬝ᵥ hessianQuadH fig6W2 g h z =
        (gxx + 3 * h11) * (z 0 ^ 2 - z 1 ^ 2) - 10 * h12 * (z 0 - z 1) * (z 0 - 2 * z 1)) := by
  intro gxx h11 h12
  have hh_s := isDiffusive_sndDeriv_sum_eq_zero hdiff hh
  have hg_f := (iteratedDeriv_two_g_eq_fderiv hg).symm
  have hh11_f := (iteratedDeriv_two_h_eq_fderiv hh).symm
  have hh22 : fderiv ℝ (fderiv ℝ h) (0, 0, 0) (0, 1, 0) (0, 1, 0) = -h11 - 2 * h12 := by
    linarith [hh_s, hh11_f]
  have hsimple (z : Fin 2 → ℝ) :
      hessianQuadH fig6W2 g h z =
        ![gxx * z 0 ^ 2 + 8 * h11 * z 0 ^ 2 - 10 * h11 * z 1 ^ 2 + 20 * h12 * z 0 * z 1 -
            20 * h12 * z 1 ^ 2,
          gxx * z 1 ^ 2 + 5 * h11 * z 0 ^ 2 - 7 * h11 * z 1 ^ 2 + 10 * h12 * z 0 ^ 2 -
            10 * h12 * z 0 * z 1] := by
    ext j; rw [hessianQuadH_apply_eq fig6W2 hdiff hg hh z j, hg_f, hh11_f, hh22,
      dropFirstSubmatrix_fig6W2_outLaplacian]
    fin_cases j <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.succ_zero_eq_one,
        Fin.succ_one_eq_two] <;>
      ring
  have heq_21 : hessianQuadH fig6W2 g h ![2, 1] =
      ![2 * (2 * gxx + 10 * h12 + 11 * h11), gxx + 20 * h12 + 13 * h11] := by
    rw [hsimple]; ext j; fin_cases j <;> simp <;> ring
  have heq_scaled : hessianQuadH fig6W2 g h ((1 / Real.sqrt 3) • ![2, 1]) =
      ![(2 / 3 : ℝ) * (2 * gxx + 10 * h12 + 11 * h11),
        (1 / 3 : ℝ) * (gxx + 20 * h12 + 13 * h11)] := by
    rw [hessianQuadH_smul fig6W2 hg hh, heq_21]
    ext j; fin_cases j <;> simp
    ring
  refine ⟨hsimple, heq_21, heq_scaled, fun z ↦ ?_⟩
  rw [hsimple]; simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one]; ring

/-- Figure 6 (`\label{Fig:ex_gener_5}`, `L1889–1951`): under `g_x + 3 h₁ = 0`, `h₁ ≠ 0`,
`g_{xx} + 3 h_{11} ≠ 0`, and `g_{xλ} + 3 h_{1λ} ≠ 0`, the transcritical bifurcation branch
`(b_w(λ), b_u(λ))` of `fig6W1` extends via `prop_extbif2_of_morse_condition` to two distinct `C¹`
bifurcation branches of `admissibleSystem (coalesceMatrix fig6W1 fig6W2) g h` on `(-δ, δ)` with
nonzero derivatives and linear growth rate `O(|λ|)`. -/
theorem exists_fig6_coalescence_branches {g : ℝ × ℝ → ℝ} {h : ℝ × ℝ × ℝ → ℝ}
    (hdiff : IsDiffusive h) (hg : ContDiffAt ℝ 4 g (0, 0)) (hh : ContDiffAt ℝ 4 h (0, 0, 0))
    (hg0 : ∀ᶠ p in 𝓝 (0 : ℝ), g (0, p) = 0)
    (hcond : deriv (fun x ↦ g (x, 0)) 0 + 3 * deriv (fun u ↦ h (u, 0, 0)) 0 = 0)
    (hh1 : deriv (fun u ↦ h (u, 0, 0)) 0 ≠ 0)
    (hxx : iteratedDeriv 2 (fun x ↦ g (x, 0)) 0 +
      3 * iteratedDeriv 2 (fun u ↦ h (u, 0, 0)) 0 ≠ 0)
    (hxlam : deriv (fun p ↦ deriv (fun x ↦ g (x, p)) 0) 0 +
      3 * deriv (fun p ↦ deriv (fun u ↦ h (u, 0, p)) 0) 0 ≠ 0) :
    ∃ (δ : ℝ) (b_w b_u : ℝ → ℝ) (b₂₁ b₂₂ : ℝ → Fin 2 → ℝ),
      0 < δ ∧
      ContDiffOn ℝ 3 b_w (Set.Ioo (-δ) δ) ∧ ContDiffOn ℝ 3 b_u (Set.Ioo (-δ) δ) ∧
      ContDiffOn ℝ 1 b₂₁ (Set.Ioo (-δ) δ) ∧ ContDiffOn ℝ 1 b₂₂ (Set.Ioo (-δ) δ) ∧
      b_w 0 = 0 ∧ b_u 0 = 0 ∧ b₂₁ 0 = 0 ∧ b₂₂ 0 = 0 ∧
      deriv b_w 0 ≠ 0 ∧ deriv b_u 0 ≠ 0 ∧ deriv b₂₁ 0 ≠ 0 ∧ deriv b₂₂ 0 ≠ 0 ∧
      IsBifurcationBranch (admissibleSystem fig6W1 g h) (Set.Ioo (-δ) δ)
        (fun lam ↦ ![b_w lam, b_u lam]) ∧
      IsBifurcationBranch (admissibleSystem (coalesceMatrix fig6W1 fig6W2) g h)
        (Set.Ioo (-δ) δ) (fun lam ↦ joinVec ![b_w lam] (b_u lam) (b₂₁ lam)) ∧
      IsBifurcationBranch (admissibleSystem (coalesceMatrix fig6W1 fig6W2) g h)
        (Set.Ioo (-δ) δ) (fun lam ↦ joinVec ![b_w lam] (b_u lam) (b₂₂ lam)) ∧
      (∀ lam ∈ Set.Ioo (-δ) δ, lam ≠ 0 → b₂₁ lam ≠ b₂₂ lam) ∧
      (∃ c₁ > (0 : ℝ), Tendsto (fun lam ↦ ‖joinVec ![b_w lam] (b_u lam) (b₂₁ lam)‖ / |lam|)
        (𝓝[Set.Ioo (-δ) δ \ {0}] 0) (𝓝 c₁)) ∧
      (∃ c₂ > (0 : ℝ), Tendsto (fun lam ↦ ‖joinVec ![b_w lam] (b_u lam) (b₂₂ lam)‖ / |lam|)
        (𝓝[Set.Ioo (-δ) δ \ {0}] 0) (𝓝 c₂)) := by
  obtain ⟨δ₁, b_u, b_w, hδ₁, hbu_cd, hbw_cd, hbu0, hbw0, hbu_der, hbw_der, hbu_ne, hbw_ne,
      hb_pt_ne, _, hb_eq⟩ :=
    exists_twoCell_core_branches (k := 3) (by decide) hdiff hg hh hg0 hcond hh1 hxx hxlam
  have hg3 : ContDiffAt ℝ 3 g (0, 0) := hg.of_le (by norm_num)
  have hh3 : ContDiffAt ℝ 3 h (0, 0, 0) := hh.of_le (by norm_num)
  have hg_d := hg3.differentiableAt (by norm_num)
  have hh_d := hh3.differentiableAt (by norm_num)
  have hcond_f : fderiv ℝ g (0, 0) (1, 0) + 3 * fderiv ℝ h (0, 0, 0) (1, 0, 0) = 0 := by
    rw [← deriv_g_eq_fderiv hg_d, ← deriv_h_eq_fderiv hh_d]; exact hcond
  have hh1_f : fderiv ℝ h (0, 0, 0) (1, 0, 0) ≠ 0 := by
    rw [← deriv_h_eq_fderiv hh_d]; exact hh1
  have hbu_at : ContDiffAt ℝ 3 b_u 0 :=
    hbu_cd.contDiffAt (isOpen_Ioo.mem_nhds ⟨neg_lt_zero.mpr hδ₁, hδ₁⟩)
  have hIoo₁ : Set.Ioo (-δ₁) δ₁ ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (neg_lt_zero.mpr hδ₁) hδ₁
  have hb₁_bif : IsBifurcationBranch (admissibleSystem fig6W1 g h) (Set.Ioo (-δ₁) δ₁)
      (fun lam ↦ Fin.snoc (α := fun _ ↦ ℝ) ![b_w lam] (b_u lam)) := by
    refine ⟨⟨.Ioo hδ₁, ?_, continuousOn_pi.mpr fun i ↦ ?_, fun lam hlam ↦ ?_⟩, ?_⟩
    · ext i; fin_cases i <;> simp [hbw0, hbu0]
    · fin_cases i
      · exact hbw_cd.continuousOn
      · exact hbu_cd.continuousOn
    · ext i; fin_cases i <;>
        simp [admissibleSystem_apply, Fin.sum_univ_two, hdiff _ lam, (hb_eq lam hlam).1,
          (hb_eq lam hlam).2]
    · exact frequently_ne_zero_nhdsWithin_of_isBranchDomain (.Ioo hδ₁) fun lam hlam hne h0 ↦
        (hb_pt_ne lam hlam hne).1 (by simpa using congrFun h0 1)
  let v : Fin 2 → ℝ := ![2, 1]
  let vstar : Fin 2 → ℝ := ![1, -1]
  have hv0 : v ≠ 0 := fun h0 ↦ by simpa [v] using congrFun h0 0
  have hvstar0 : vstar ≠ 0 := fun h0 ↦ by simpa [vstar] using congrFun h0 0
  have hv : dropFirstSubmatrix fig6W2.outLaplacian *ᵥ v = (3 : ℝ) • v := by
    rw [dropFirstSubmatrix_fig6W2_outLaplacian]
    ext i; fin_cases i <;> simp [v, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
  have hvstar : (dropFirstSubmatrix fig6W2.outLaplacian)ᵀ *ᵥ vstar = (3 : ℝ) • vstar := by
    rw [dropFirstSubmatrix_fig6W2_outLaplacian]
    ext i; fin_cases i <;> simp [vstar, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
  have him : (deriv b_u 0) • firstCol fig6W2.outLaplacian ∈
      LinearMap.range (tailJacobianMatrix fig6W2 g h).toLin' := by
    refine ⟨((2 * deriv b_u 0) / (5 * fderiv ℝ h (0, 0, 0) (1, 0, 0))) • ![1, 0], ?_⟩
    rw [Matrix.toLin'_apply, tailJacobianMatrix_eq_smul fig6W2 hcond_f,
      dropFirstSubmatrix_fig6W2_outLaplacian, firstCol_fig6W2_outLaplacian]
    ext i; fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
      field_simp [hh1_f]
    ring
  have hH_data := hessianQuadH_fig6W2 hdiff (hg3.of_le (by norm_num)) (hh3.of_le (by norm_num))
  have hH_not : hessianQuadH fig6W2 g h v ∉
      LinearMap.range (tailJacobianMatrix fig6W2 g h).toLin' := by
    rw [range_tailJacobianMatrix_eq_ker_dotLeftCLM fig6W2 hcond_f hh1_f
      rootMultiplicity_fig6W2_three hvstar0 hvstar]
    simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, dotLeftCLM_apply]
    have hdot := hH_data.2.2.2 v
    simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one] at hdot
    rw [hdot]; norm_num; exact hxx
  have hsync_ne : fderiv ℝ g (0, 0) (1, 0) + (-2 : ℝ) * fderiv ℝ h (0, 0, 0) (1, 0, 0) ≠ 0 := by
    have hgx_neg : fderiv ℝ g (0, 0) (1, 0) = -3 * fderiv ℝ h (0, 0, 0) (1, 0, 0) := by linarith
    rw [hgx_neg]; intro h0; exact hh1_f (by linarith)
  obtain ⟨s, hs_cd, hs0, hs_der, hs_ev, _⟩ :=
    exists_sync_scalar_tail (k := 3) (by decide) (-2) hdiff hg3 hh3 hg0 hbu_at hbu0 hsync_ne
  have hs_der' : deriv s 0 = (2 / 5 : ℝ) * deriv b_u 0 := by
    have hgx_neg : fderiv ℝ g (0, 0) (1, 0) = -3 * fderiv ℝ h (0, 0, 0) (1, 0, 0) := by linarith
    rw [hs_der, hgx_neg]; field_simp [hh1_f]; ring
  let x₂ : ℝ → Fin 2 → ℝ := fun lam ↦ ![s lam, s lam]
  have hx₂_c : ContinuousAt x₂ 0 :=
    continuousAt_pi.mpr fun j ↦ by fin_cases j <;> exact hs_cd.continuousAt
  have hx₂0 : x₂ 0 = 0 := by ext j; fin_cases j <;> simp [x₂, hs0]
  have hx₂_sol : ∀ᶠ lam in 𝓝 (0 : ℝ), tailSystem fig6W2 g h (b_u lam, x₂ lam, lam) = 0 := by
    filter_upwards [hs_ev] with lam hsl
    ext j; fin_cases j <;> simp [tailSystem_apply, Fin.sum_univ_two, x₂, hdiff (s lam) lam] <;>
      linarith [hsl]
  have hred := tailReducedPsi_eq_zero_of_tailSystem (k := 3) (by decide) fig6W2 g h b_u 3 v vstar
    hg3 hh3 hdiff hbu_at hbu0 hg0.self_of_nhds hcond_f hh1_f rootMultiplicity_fig6W2_three
    hv0 hv hvstar0 hvstar hx₂_c hx₂0 hx₂_sol
  let y₀ : ℝ → ℝ := fun lam ↦ (v ⬝ᵥ v)⁻¹ * (v ⬝ᵥ x₂ lam)
  let W := tailComplementW 3 fig6W2 g h b_u 3 v vstar (by decide) hg3 hh3 hdiff hbu_at hbu0
    hcond_f hh1_f rootMultiplicity_fig6W2_three hv0 hv hvstar0 hvstar
  let ψ := tailReducedPsi 3 fig6W2 g h b_u 3 v vstar (by decide) hg3 hh3 hdiff hbu_at hbu0
    hcond_f hh1_f rootMultiplicity_fig6W2_three hv0 hv hvstar0 hvstar
  have hy₀_eq : y₀ = fun lam ↦ (3 / 5 : ℝ) * s lam := funext fun lam ↦ by
    simp [y₀, v, x₂, dotProduct, Fin.sum_univ_two]; ring
  have hy₀_cd : ContDiffAt ℝ 2 y₀ 0 := by
    rw [hy₀_eq]; exact contDiffAt_const.mul (hs_cd.of_le (by norm_num))
  have hy₀0 : y₀ 0 = 0 := by simp [hy₀_eq, hs0]
  have hy₀_der : deriv y₀ 0 = (6 / 25 : ℝ) * deriv b_u 0 := by
    rw [hy₀_eq, deriv_const_mul _ (hs_cd.differentiableAt (by norm_num)), hs_der']; ring
  have hW_eq_ev : (fun lam ↦ W (lam, y₀ lam)) =ᶠ[𝓝 (0 : ℝ)] fun lam ↦ x₂ lam - y₀ lam • v :=
    hred.mono fun _ h ↦ h.1
  have hpsi_y0 : (fun lam ↦ ψ (lam, y₀ lam)) =ᶠ[𝓝 (0 : ℝ)] 0 := hred.mono fun _ h ↦ h.2
  have hpsi_2 : ContDiffAt ℝ 2 ψ (0, 0) :=
    (contDiffAt_tailReducedPsi 3 fig6W2 g h b_u 3 v vstar (by decide) hg3 hh3 hdiff hbu_at hbu0
      hcond_f hh1_f rootMultiplicity_fig6W2_three hv0 hv hvstar0 hvstar).of_le (by norm_num)
  have hW_3 : ContDiffAt ℝ 3 W (0, 0) :=
    contDiffAt_tailComplementW 3 fig6W2 g h b_u 3 v vstar (by decide) hg3 hh3 hdiff hbu_at hbu0
      hcond_f hh1_f rootMultiplicity_fig6W2_three hv0 hv hvstar0 hvstar
  have hcomp_2 := iteratedDeriv_two_comp_prod hpsi_2 (contDiffAt_id (E := ℝ)) hy₀_cd rfl hy₀0
  have hpsi_lam0 : fderiv ℝ ψ (0, 0) (1, 0) = 0 := by
    have hd := (TauCeti.hasDerivAt_parameterCurve_uncurry (u := fun lam y ↦ ψ (lam, y))
      (hpsi_2.differentiableAt (by norm_num))).deriv
    change deriv (fun lam ↦ ψ (lam, 0)) 0 = fderiv ℝ ψ (0, 0) (1, 0) at hd
    rw [← hd]
    exact deriv_tailReducedPsi_lam_zero_eq_zero 3 fig6W2 g h b_u 3 v vstar (by decide)
      hg3 hh3 hdiff hbu_at hbu0 hcond_f hh1_f rootMultiplicity_fig6W2_three hv0 hv hvstar0 hvstar
      hg0 him
  have hpsi_y0' : fderiv ℝ ψ (0, 0) (0, 1) = 0 := by
    have hd := (TauCeti.hasDerivAt_timeSlice_uncurry (u := fun lam y ↦ ψ (lam, y))
      (hpsi_2.differentiableAt (by norm_num))).deriv
    change deriv (fun y ↦ ψ (0, y)) 0 = fderiv ℝ ψ (0, 0) (0, 1) at hd
    rw [← hd]
    exact deriv_tailReducedPsi_y_zero 3 fig6W2 g h b_u 3 v vstar (by decide)
      hg3 hh3 hdiff hbu_at hbu0 hcond_f hh1_f rootMultiplicity_fig6W2_three hv0 hv hvstar0 hvstar
  have h11 : fderiv ℝ (fderiv ℝ ψ) (0, 0) (1, 0) (1, 0) =
      deriv (deriv (fun lam ↦ ψ (lam, 0))) 0 := by
    have hγ : deriv (fun lam : ℝ ↦ (lam, (0 : ℝ))) = fun _ ↦ (1, (0 : ℝ)) := funext fun lam ↦
      ((hasDerivAt_id lam).prodMk (hasDerivAt_const lam (0 : ℝ))).deriv
    have hd1 : deriv (fun lam : ℝ ↦ (lam, (0 : ℝ))) 0 = (1, (0 : ℝ)) := congrFun hγ 0
    have hd2 : iteratedDeriv 2 (fun lam : ℝ ↦ (lam, (0 : ℝ))) 0 = 0 := by
      rw [iteratedDeriv_succ, iteratedDeriv_one, hγ, deriv_const]
    have hc2 := TauCeti.iteratedDeriv_two_comp (by simpa using hpsi_2)
      (contDiffAt_id.prodMk contDiffAt_const : ContDiffAt ℝ 2 (fun lam : ℝ ↦ (lam, (0 : ℝ))) 0)
    simp only [id_eq] at hc2
    rw [hd1, hd2, map_zero, add_zero, iteratedDeriv_succ, iteratedDeriv_one] at hc2
    exact hc2.symm
  have h22 : fderiv ℝ (fderiv ℝ ψ) (0, 0) (0, 1) (0, 1) = deriv (deriv (fun y ↦ ψ (0, y))) 0 := by
    have hs := TauCeti.fderiv_fderiv_slice_right_apply hpsi_2 (1 : ℝ) (1 : ℝ)
    rw [TauCeti.fderiv_fderiv_apply_eq_smul_iteratedDeriv] at hs
    simpa [iteratedDeriv_succ, iteratedDeriv_one] using hs.symm
  have h12 : fderiv ℝ (fderiv ℝ ψ) (0, 0) (1, 0) (0, 1) =
      deriv (fun lam ↦ deriv (fun y ↦ ψ (lam, y)) 0) 0 := by
    rw [deriv_deriv_comm (by simpa using hpsi_2), TauCeti.deriv_deriv_slice_left hpsi_2 (by simp)]
  have hquad_zero :
      deriv (deriv (fun lam ↦ ψ (lam, 0))) 0 +
        2 * deriv y₀ 0 * deriv (fun lam ↦ deriv (fun y ↦ ψ (lam, y)) 0) 0 +
        deriv y₀ 0 ^ 2 * deriv (deriv (fun y ↦ ψ (0, y))) 0 = 0 := by
    have h0 : iteratedDeriv 2 (fun lam : ℝ ↦ ψ (lam, y₀ lam)) 0 = 0 := by
      have hev := (show (fun lam : ℝ ↦ ψ (lam, y₀ lam)) =ᶠ[𝓝 0] 0 from hpsi_y0).iteratedDeriv_eq 2
      rw [hev, show (0 : ℝ → ℝ) = fun _ ↦ (0 : ℝ) from rfl, iteratedDeriv_const]
      simp
    change iteratedDeriv 2 (fun lam : ℝ ↦ ψ (lam, y₀ lam)) 0 = _ at hcomp_2
    rw [h0, h11, h12, h22, hpsi_lam0, hpsi_y0'] at hcomp_2
    simpa using hcomp_2.symm
  have hW_sum : deriv (fun lam ↦ W (lam, 0)) 0 + deriv y₀ 0 • v =
      ((2 / 5 : ℝ) * deriv b_u 0) • ![1, 1] := by
    have hW_comp : HasDerivAt (fun lam ↦ W (lam, y₀ lam))
        (fderiv ℝ W (0, 0) (1, deriv y₀ 0)) 0 := by
      have hfd : HasFDerivAt W (fderiv ℝ W (0, 0)) (0, y₀ 0) := by
        rw [hy₀0]; exact (hW_3.differentiableAt (by norm_num)).hasFDerivAt
      exact hfd.comp_hasDerivAt 0 ((hasDerivAt_id' 0).prodMk
        ((hy₀_cd.differentiableAt (by norm_num)).hasDerivAt))
    have hWy0 : fderiv ℝ W (0, 0) (0, 1) = 0 :=
      fderiv_tailComplementW_apply_inr 3 fig6W2 g h b_u 3 v vstar (by decide) hg3 hh3 hdiff hbu_at
        hbu0 hcond_f hh1_f rootMultiplicity_fig6W2_three hv0 hv hvstar0 hvstar
    have hWlam0 : fderiv ℝ W (0, 0) (1, 0) = deriv (fun lam ↦ W (lam, 0)) 0 :=
      ((hasDerivAt_parameterCurve (hW_3.differentiableAt (by norm_num))).congr_deriv
        (timeFDeriv_apply _ _ _)).deriv.symm
    have hlhs : deriv (fun lam ↦ W (lam, y₀ lam)) 0 = deriv (fun lam ↦ W (lam, 0)) 0 := by
      rw [hW_comp.deriv,
        show ((1 : ℝ), deriv y₀ 0) = (1, 0) + deriv y₀ 0 • ((0 : ℝ), (1 : ℝ)) by ext <;> simp,
        map_add, map_smul, hWy0, smul_zero, add_zero, hWlam0]
    have hx₂_der : HasDerivAt x₂ ![deriv s 0, deriv s 0] 0 := by
      have hd := (hs_cd.differentiableAt (by norm_num)).hasDerivAt
      refine hasDerivAt_pi.mpr fun j ↦ ?_
      fin_cases j <;> simpa [x₂] using hd
    have hrhs : HasDerivAt (fun lam ↦ x₂ lam - y₀ lam • v)
        (![deriv s 0, deriv s 0] - deriv y₀ 0 • v) 0 :=
      hx₂_der.sub ((hy₀_cd.differentiableAt (by norm_num)).hasDerivAt.smul_const v)
    rw [hW_eq_ev.deriv_eq, hrhs.deriv] at hlhs
    rw [← hlhs, sub_add_cancel, hs_der']
    ext j; fin_cases j <;> simp
  let ψyy := deriv (deriv (fun y ↦ ψ (0, y))) 0
  let ψylam := deriv (fun lam ↦ deriv (fun y ↦ ψ (lam, y)) 0) 0
  let ψlamlam := deriv (deriv (fun lam ↦ ψ (lam, 0))) 0
  have hsum_ylam_yy :
      ψylam + deriv y₀ 0 * ψyy =
        (9 / 5 : ℝ) * (deriv (fun p ↦ deriv (fun x ↦ g (x, p)) 0) 0 +
          3 * deriv (fun p ↦ deriv (fun u ↦ h (u, 0, p)) 0) 0) := by
    have h1 := deriv_lam_deriv_y_tailReducedPsi_zero 3 fig6W2 g h b_u 3 v vstar (by decide) hg3 hh3
      hdiff hbu_at hbu0 hcond_f hh1_f rootMultiplicity_fig6W2_three hv0 hv hvstar0 hvstar
    have h2 := deriv_deriv_tailReducedPsi_y_zero 3 fig6W2 g h b_u 3 v vstar (by decide) hg3 hh3
      hdiff hbu_at hbu0 hcond_f hh1_f rootMultiplicity_fig6W2_three hv0 hv hvstar0 hvstar
    change ψylam = _ at h1
    change ψyy = _ at h2
    rw [hessianQuadH_eq_sndFDeriv fig6W2 (hg3.of_le (by norm_num))
      (hh3.of_le (by norm_num)) v] at h2
    have hlin : ψylam + deriv y₀ 0 * ψyy =
        vstar ⬝ᵥ fderiv ℝ (fderiv ℝ (fun x₂ ↦ tailSystem fig6W2 g h (0, x₂, 0))) 0 v
          (deriv (fun lam ↦ W (lam, 0)) 0 + deriv y₀ 0 • v) +
        (fderiv ℝ (fderiv ℝ g) (0, 0) (1, 0) (0, 1) +
          3 * fderiv ℝ (fderiv ℝ h) (0, 0, 0) (1, 0, 0) (0, 0, 1)) * (vstar ⬝ᵥ v) +
        deriv b_u 0 * fderiv ℝ (fderiv ℝ h) (0, 0, 0) (1, 0, 0) (0, 1, 0) *
          ∑ i : Fin 2, vstar i * (fig6W2 i.succ 0 * v i) := by
      rw [h1, h2]
      simp only [map_add, map_smul, dotProduct_add, dotProduct_smul, smul_eq_mul]
      ring
    rw [hlin, hW_sum, map_smul, dotProduct_smul, smul_eq_mul,
      sndFDeriv_tailSystem_eq_half_hessianQuadH fig6W2 (hg3.of_le (by norm_num))
        (hh3.of_le (by norm_num)) v ![1, 1],
      dotProduct_smul, dotProduct_sub, dotProduct_sub, smul_eq_mul]
    have hD1 := hH_data.2.2.2 (v + ![1, 1])
    have hD2 := hH_data.2.2.2 v
    have hD3 := hH_data.2.2.2 ![1, 1]
    simp only [v, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hD1 hD2 hD3
    change vstar ⬝ᵥ hessianQuadH fig6W2 g h (v + ![1, 1]) = _ at hD1
    change vstar ⬝ᵥ hessianQuadH fig6W2 g h v = _ at hD2
    change vstar ⬝ᵥ hessianQuadH fig6W2 g h ![1, 1] = _ at hD3
    rw [hD1, hD2, hD3]
    have hvvstar : vstar ⬝ᵥ v = 1 := by
      simp [v, vstar, dotProduct, Fin.sum_univ_two]; norm_num
    have hsum_w : ∑ i : Fin 2, vstar i * (fig6W2 i.succ 0 * v i) = -2 := by
      simp [v, vstar, Fin.sum_univ_two]; norm_num
    have hgx_lam : fderiv ℝ (fderiv ℝ g) (0, 0) (1, 0) (0, 1) =
        deriv (fun p ↦ deriv (fun x ↦ g (x, p)) 0) 0 :=
      fderiv_g_xlam_eq (hg3.of_le (by norm_num))
    have hh1_lam : fderiv ℝ (fderiv ℝ h) (0, 0, 0) (1, 0, 0) (0, 0, 1) =
        deriv (fun p ↦ deriv (fun u ↦ h (u, 0, p)) 0) 0 :=
      fderiv_h_1lam_eq (hh3.of_le (by norm_num))
    have hbu_mul : deriv b_u 0 *
        (iteratedDeriv 2 (fun x ↦ g (x, 0)) 0 + 3 * iteratedDeriv 2 (fun u ↦ h (u, 0, 0)) 0) =
        2 * (deriv (fun p ↦ deriv (fun x ↦ g (x, p)) 0) 0 +
          3 * deriv (fun p ↦ deriv (fun u ↦ h (u, 0, p)) 0) 0) := by
      rw [hbu_der]; field_simp [hxx]
    rw [hvvstar, hsum_w, hgx_lam, hh1_lam]
    linear_combination (2 / 5 : ℝ) * hbu_mul
  have hmorse : 0 < ψylam ^ 2 - ψyy * ψlamlam := by
    have hfac : ψylam ^ 2 - ψyy * ψlamlam = (ψylam + deriv y₀ 0 * ψyy) ^ 2 := by
      linear_combination -ψyy * hquad_zero
    rw [hfac, hsum_ylam_yy]
    exact sq_pos_of_ne_zero (mul_ne_zero (by norm_num) hxlam)
  obtain ⟨δ₂, hδ₂, b₂₁, b₂₂, hb₂₁_cd, hb₂₂_cd, hB₁_bif, hB₂_bif, hb₂_ne, hb₂_der⟩ :=
    prop_extbif2_of_morse_condition fig6W1 isFFCN_fig6W2 hdiff hg3 hh3 hg0 hb₁_bif hbu_at
      hcond_f hh1_f rootMultiplicity_fig6W2_three hv0 hv hvstar0 hvstar him hH_not hmorse
  have hfc_ne : firstCol fig6W2.outLaplacian ≠ 0 := fun h0 ↦ by
    have h := congrFun h0 0; simp at h
  obtain ⟨hb₂₁_der, hb₂₂_der⟩ := hb₂_der hbu_ne hfc_ne
  let δ := min δ₁ δ₂
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  have hsub₁ : Set.Ioo (-δ) δ ⊆ Set.Ioo (-δ₁) δ₁ := fun p hp ↦
    ⟨by linarith [hp.1, min_le_left δ₁ δ₂], by linarith [hp.2, min_le_left δ₁ δ₂]⟩
  have hsub₂ : Set.Ioo (-δ) δ ⊆ Set.Ioo (-δ₂) δ₂ := fun p hp ↦
    ⟨by linarith [hp.1, min_le_right δ₁ δ₂], by linarith [hp.2, min_le_right δ₁ δ₂]⟩
  have hinter : Set.Ioo (-δ₁) δ₁ ∩ Set.Ioo (-δ₂) δ₂ = Set.Ioo (-δ) δ := by
    ext p; simp only [δ, Set.mem_inter_iff, Set.mem_Ioo, lt_min_iff, neg_lt]
    constructor <;> rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ <;>
      exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  rw [hinter] at hB₁_bif hB₂_bif
  have hb₁_bif' : IsBifurcationBranch (admissibleSystem fig6W1 g h) (Set.Ioo (-δ) δ)
      (fun lam ↦ ![b_w lam, b_u lam]) := by
    refine ⟨⟨.Ioo hδ, ?_, continuousOn_pi.mpr fun i ↦ ?_, fun lam hlam ↦ ?_⟩, ?_⟩
    · ext i; fin_cases i <;> simp [hbw0, hbu0]
    · fin_cases i
      · exact (hbw_cd.mono hsub₁).continuousOn
      · exact (hbu_cd.mono hsub₁).continuousOn
    · ext i; fin_cases i <;>
        simp [admissibleSystem_apply, Fin.sum_univ_two, hdiff _ lam, (hb_eq lam (hsub₁ hlam)).1,
          (hb_eq lam (hsub₁ hlam)).2]
    · exact frequently_ne_zero_nhdsWithin_of_isBranchDomain (.Ioo hδ) fun lam hlam hne h0 ↦
        (hb_pt_ne lam (hsub₁ hlam) hne).1 (by simpa using congrFun h0 1)
  have hb₂₁_0 : b₂₁ 0 = 0 := by
    ext j; have h0 := congrFun hB₁_bif.1.2.1 (Fin.natAdd 2 j)
    dsimp only at h0; rwa [joinVec_natAdd, Pi.zero_apply] at h0
  have hb₂₂_0 : b₂₂ 0 = 0 := by
    ext j; have h0 := congrFun hB₂_bif.1.2.1 (Fin.natAdd 2 j)
    dsimp only at h0; rwa [joinVec_natAdd, Pi.zero_apply] at h0
  have hIoo_mem : Set.Ioo (-δ) δ ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (neg_lt_zero.mpr hδ) hδ
  have hB₁_cd : ContDiffOn ℝ 1 (fun lam ↦ joinVec ![b_w lam] (b_u lam) (b₂₁ lam))
      (Set.Ioo (-δ) δ) := by
    refine contDiffOn_pi.mpr fun k ↦ ?_
    obtain ⟨i | j, rfl⟩ := (finSumFinEquiv (m := 1 + 1) (n := 2)).surjective k
    · simp only [finSumFinEquiv_apply_left, joinVec_castAdd]
      fin_cases i
      · simpa using (hbw_cd.mono hsub₁).of_le (by norm_num)
      · simpa using (hbu_cd.mono hsub₁).of_le (by norm_num)
    · simp only [finSumFinEquiv_apply_right, joinVec_natAdd]
      exact (contDiffOn_pi.mp (hb₂₁_cd.mono hsub₂)) j
  have hB₂_cd : ContDiffOn ℝ 1 (fun lam ↦ joinVec ![b_w lam] (b_u lam) (b₂₂ lam))
      (Set.Ioo (-δ) δ) := by
    refine contDiffOn_pi.mpr fun k ↦ ?_
    obtain ⟨i | j, rfl⟩ := (finSumFinEquiv (m := 1 + 1) (n := 2)).surjective k
    · simp only [finSumFinEquiv_apply_left, joinVec_castAdd]
      fin_cases i
      · simpa using (hbw_cd.mono hsub₁).of_le (by norm_num)
      · simpa using (hbu_cd.mono hsub₁).of_le (by norm_num)
    · simp only [finSumFinEquiv_apply_right, joinVec_natAdd]
      exact (contDiffOn_pi.mp (hb₂₂_cd.mono hsub₂)) j
  have hB₁_diff : DifferentiableAt ℝ (fun lam ↦ joinVec ![b_w lam] (b_u lam) (b₂₁ lam)) 0 :=
    (hB₁_cd.contDiffAt hIoo_mem).differentiableAt one_ne_zero
  have hB₂_diff : DifferentiableAt ℝ (fun lam ↦ joinVec ![b_w lam] (b_u lam) (b₂₂ lam)) 0 :=
    (hB₂_cd.contDiffAt hIoo_mem).differentiableAt one_ne_zero
  have hB₁_der : deriv (fun lam ↦ joinVec ![b_w lam] (b_u lam) (b₂₁ lam)) 0 ≠ 0 := by
    intro h0
    have h1 := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ)
      (Fin.castAdd 2 (Fin.last 1))).hasFDerivAt.comp_hasDerivAt 0 hB₁_diff.hasDerivAt).deriv
    change deriv b_u 0 = deriv (fun lam ↦ joinVec ![b_w lam] (b_u lam) (b₂₁ lam)) 0 _ at h1
    exact hbu_ne (by rw [h1, h0, Pi.zero_apply])
  have hB₂_der : deriv (fun lam ↦ joinVec ![b_w lam] (b_u lam) (b₂₂ lam)) 0 ≠ 0 := by
    intro h0
    have h1 := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ)
      (Fin.castAdd 2 (Fin.last 1))).hasFDerivAt.comp_hasDerivAt 0 hB₂_diff.hasDerivAt).deriv
    change deriv b_u 0 = deriv (fun lam ↦ joinVec ![b_w lam] (b_u lam) (b₂₂ lam)) 0 _ at h1
    exact hbu_ne (by rw [h1, h0, Pi.zero_apply])
  refine ⟨δ, b_w, b_u, b₂₁, b₂₂, hδ, hbw_cd.mono hsub₁, hbu_cd.mono hsub₁,
    hb₂₁_cd.mono hsub₂, hb₂₂_cd.mono hsub₂, hbw0, hbu0, hb₂₁_0, hb₂₂_0,
    hbw_ne, hbu_ne, hb₂₁_der, hb₂₂_der, hb₁_bif', hB₁_bif, hB₂_bif,
    fun lam hlam hne ↦ hb₂_ne lam (hsub₂ hlam) hne,
    ⟨_, linear_norm_rate_of_deriv_ne_zero (D := Set.Ioo (-δ) δ) hB₁_diff hB₁_bif.1.2.1 hB₁_der⟩,
    ⟨_, linear_norm_rate_of_deriv_ne_zero (D := Set.Ioo (-δ) δ) hB₂_diff hB₂_bif.1.2.1 hB₂_der⟩⟩

end Fig6Example

end Papers.arxiv_2311_13506
