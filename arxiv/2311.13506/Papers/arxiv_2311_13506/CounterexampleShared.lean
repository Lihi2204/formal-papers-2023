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

public import Papers.arxiv_2311_13506.LyapunovSchmidtTail

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Papers.arxiv_2311_13506.BifurcationFold
import TauCeti.Analysis.Calculus.Deriv.Second
import TauCeti.Analysis.Calculus.SecondDerivative

/-!
# Connected Nonnegative-Weight Counterexamples to Unguarded `prop:extbif2` and `prop:extbifbra`

Formalization of two explicit connected nonnegative-weight feedforward coalescence network
counterexamples proved under standard Lean axioms:

1. `(counterexW1, counterexW2, counterexG, counterexH, counterexB1, counterexBc)`: satisfies every
   stated hypothesis of Proposition `\label{prop:extbif2}` (`main.tex:1864–1885`), yet admits no
   equilibrium-branch extension because `ψ_{yλ}² - ψ_{yy} ψ_{λλ} < 0`.
2. `(foldCeW1, foldCeW2, foldCeG, foldCeH, foldCeB1, foldCeBc)`: satisfies every stated hypothesis
   of Proposition `\label{prop:extbifbra}` (`main.tex:1651–1658`) on the one-sided branch domain
   `D₁ = [0, 1)`, yet admits no equilibrium-branch extension on any branch domain `D ⊆ [0, 1)`
   because the fold half-line is `(-δ, 0]`.

## Main declarations

- `counterexW1`, `counterexW2`, `counterexG`, `counterexH`, `counterexB1`, `counterexBc`: explicit
  `3 × 3` and `4 × 4` coupling matrices, polynomial internal/coupling maps, and `N₁` branch.
- `prop_extbif2_counterexample_no_extension`: proof that every stated condition of `prop:extbif2`
  holds at `μ = 4` (with `ψ_{yλ}² - ψ_{yy} ψ_{λλ} < 0`) while no equilibrium branch extension
  exists on any branch domain `D ⊆ (-1, 1)`.
- `foldCeW1`, `foldCeW2`, `foldCeG`, `foldCeH`, `foldCeB1`, `foldCeBc`: explicit `3 × 3` and
  `2 × 2` coupling matrices, polynomial maps, and one-sided `N₁` branch on `[0, 1)`.
- `prop_extbifbra_counterexample_one_sided`: proof that every stated condition of `prop:extbifbra`
  holds on `D₁ = [0, 1)` at `μ = 20`, while no equilibrium branch extension exists on any branch
  domain `D ⊆ [0, 1)`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2311.13506v1`, Section 3.2, L1651–1658, and
`\label{prop:extbif2}`, L1864–1885).

## Formalization Notes

1. In `arXiv:2311.13506v1`, Proposition `\label{prop:extbifbra}` (L1651–1658) asserts fold-branch
   extensions on `D₁ ∩ D₂` for any branch domain `D₁` without requiring half-line compatibility
   between `D₁` and the fold half-line `D₂`. `prop_extbifbra_counterexample_one_sided` exhibits a
   one-sided `N₁` branch on `[0, 1)` whose fold direction is `(-δ, 0]`, admitting no extension.
2. In `arXiv:2311.13506v1`, the proof of Proposition `\label{prop:extbif2}` (L1841–1845) infers
   `ψ_{λ^k} = 0` for all `k ≥ 1` solely from
   `b_c'(0) L_{N₂}^c ∈ Im(\underline{\overline{J}}_F^{N₂})`.
   Because `φ_{λλ}(0, 0)` also depends on `(b_c'(0))² h_{yy}`, `b_c''(0) h_y L_{N₂}^c`, and
   quadratic `W_λ` terms, `ψ_{λλ}(0, 0)` need not vanish; when `ψ_{yλ}² - ψ_{yy} ψ_{λλ} < 0`,
   the zero locus of `ψ` near `(0, 0)` is an isolated point.
   `prop_extbif2_counterexample_no_extension` establishes this failure on connected
   nonnegative-weight networks with polynomial dynamics.
-/

public section

namespace Papers.arxiv_2311_13506

open Filter Matrix Polynomial Set Topology
open scoped ContDiff

/-! ### 1. Connected Nonnegative-Weight Counterexample to Unguarded `prop:extbif2` -/

section CounterexamplePropExtBif2

/-- Coupling matrix `W₁` (`3 × 3`) of the counterexample network `N₁`:
`W₁ 1 0 = 4`, `W₁ 2 1 = 1`, all other entries `0`. -/
def counterexW1 : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then 4 else if i = 2 ∧ j = 1 then 1 else 0

lemma counterexW1_def :
    counterexW1 = Matrix.of fun i j ↦
      if i = 1 ∧ j = 0 then 4 else if i = 2 ∧ j = 1 then 1 else 0 := by rfl

@[simp, grind =] theorem counterexW1_apply (i j : Fin 3) :
    counterexW1 i j = if i = 1 ∧ j = 0 then 4 else if i = 2 ∧ j = 1 then 1 else 0 := by rfl

/-- Coupling matrix `W₂` (`4 × 4`) of the counterexample FFCN component `N₂`:
`W₂ 1 3 = 4`, `W₂ 2 0 = 2`, `W₂ 3 0 = 4`, `W₂ 3 2 = 4`, all other entries `0`. -/
def counterexW2 : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    if i = 1 ∧ j = 3 then 4 else if i = 2 ∧ j = 0 then 2 else
      if i = 3 ∧ j = 0 then 4 else if i = 3 ∧ j = 2 then 4 else 0

lemma counterexW2_def :
    counterexW2 = Matrix.of fun i j ↦
      if i = 1 ∧ j = 3 then 4 else if i = 2 ∧ j = 0 then 2 else
        if i = 3 ∧ j = 0 then 4 else if i = 3 ∧ j = 2 then 4 else 0 := by rfl

@[simp, grind =] theorem counterexW2_apply (i j : Fin 4) :
    counterexW2 i j = if i = 1 ∧ j = 3 then 4 else if i = 2 ∧ j = 0 then 2 else
      if i = 3 ∧ j = 0 then 4 else if i = 3 ∧ j = 2 then 4 else 0 := by rfl

/-- Polynomial internal cell dynamics `g(x, λ) = (-4 + λ) x + x²` of the counterexample. -/
def counterexG (p : ℝ × ℝ) : ℝ := (-4 + p.2) * p.1 + p.1 ^ 2

lemma counterexG_def :
    counterexG = fun p : ℝ × ℝ ↦ (-4 + p.2) * p.1 + p.1 ^ 2 := by rfl

@[simp, grind =] theorem counterexG_apply (x lam : ℝ) :
    counterexG (x, lam) = (-4 + lam) * x + x ^ 2 := by rfl

/-- Linear diffusive coupling `h(x, y, λ) = x - y` of the counterexample. -/
def counterexH (p : ℝ × ℝ × ℝ) : ℝ := p.1 - p.2.1

lemma counterexH_def : counterexH = fun p : ℝ × ℝ × ℝ ↦ p.1 - p.2.1 := by rfl

@[simp, grind =] theorem counterexH_apply (x y lam : ℝ) :
    counterexH (x, y, lam) = x - y := by rfl

/-- Non-coalescence coordinates `b₁(λ) = ![0, -λ]` of the `N₁` bifurcation branch. -/
def counterexB1 (lam : ℝ) : Fin 2 → ℝ := ![0, -lam]

lemma counterexB1_def : counterexB1 = fun lam ↦ ![0, -lam] := by rfl

@[simp, grind =] theorem counterexB1_apply (lam : ℝ) :
    counterexB1 lam = ![0, -lam] := by rfl

/-- Coalescence coordinate `b_c(λ) = ((3 - λ) - √((3 - λ)² - 4λ)) / 2` of the `N₁` branch. -/
noncomputable def counterexBc (lam : ℝ) : ℝ :=
  ((3 - lam) - Real.sqrt ((3 - lam) ^ 2 - 4 * lam)) / 2

lemma counterexBc_def :
    counterexBc = fun lam ↦ ((3 - lam) - Real.sqrt ((3 - lam) ^ 2 - 4 * lam)) / 2 := by rfl

@[simp, grind =] theorem counterexBc_apply (lam : ℝ) :
    counterexBc lam = ((3 - lam) - Real.sqrt ((3 - lam) ^ 2 - 4 * lam)) / 2 := by rfl

private lemma counterexW1_nonneg (i j : Fin 3) : 0 ≤ counterexW1 i j := by
  fin_cases i <;> fin_cases j <;> simp

private lemma counterexW2_nonneg (i j : Fin 4) : 0 ≤ counterexW2 i j := by
  fin_cases i <;> fin_cases j <;> simp

private lemma isConnectedNetwork_counterexW1 : IsConnectedNetwork counterexW1 := by
  refine ⟨fun u v ↦ ?_⟩
  have h01 : (couplingGraph counterexW1).Adj 0 1 := by
    rw [couplingGraph_adj]; exact ⟨by decide, .inr (by simp)⟩
  have h12 : (couplingGraph counterexW1).Adj 1 2 := by
    rw [couplingGraph_adj]; exact ⟨by decide, .inr (by simp)⟩
  have hreach1 : ∀ w : Fin 3, (couplingGraph counterexW1).Reachable 1 w := fun w ↦ by
    fin_cases w <;> [exact h01.symm.reachable; exact .refl _; exact h12.reachable]
  exact (hreach1 u).symm.trans (hreach1 v)

private lemma isConnectedNetwork_counterexW2 : IsConnectedNetwork counterexW2 := by
  refine ⟨fun u v ↦ ?_⟩
  have h02 : (couplingGraph counterexW2).Adj 0 2 := by
    rw [couplingGraph_adj]; exact ⟨by decide, .inr (by simp)⟩
  have h03 : (couplingGraph counterexW2).Adj 0 3 := by
    rw [couplingGraph_adj]; exact ⟨by decide, .inr (by simp)⟩
  have h31 : (couplingGraph counterexW2).Adj 3 1 := by
    rw [couplingGraph_adj]; exact ⟨by decide, .inr (by simp)⟩
  have hreach0 : ∀ w : Fin 4, (couplingGraph counterexW2).Reachable 0 w := fun w ↦ by
    fin_cases w <;> [exact .refl _; exact h03.reachable.trans h31.reachable;
      exact h02.reachable; exact h03.reachable]
  exact (hreach0 u).symm.trans (hreach0 v)

private lemma isFFCN_counterexW2 : IsFFCN counterexW2 := fun j ↦ by fin_cases j <;> simp

private lemma counterexW1_outLaplacian_charpoly :
    counterexW1.outLaplacian.charpoly = X * (X - C 4) * (X - C 1) := by
  rw [Matrix.charpoly, Matrix.det_fin_three]
  simp only [Matrix.charmatrix_apply, Matrix.diagonal_apply, Matrix.outLaplacian_apply,
    Matrix.outWeight_def, Fin.sum_univ_three, counterexW1_apply]
  norm_num

private lemma counterexW2_tail_charpoly :
    (dropFirstSubmatrix counterexW2.outLaplacian).charpoly =
      (X - C 4) * (X - C 2) * (X - C 8) := by
  rw [Matrix.charpoly, Matrix.det_fin_three]
  simp only [Matrix.charmatrix_apply, Matrix.diagonal_apply, dropFirstSubmatrix_apply,
    Matrix.outLaplacian_apply, Matrix.outWeight_def, Fin.sum_univ_four, counterexW2_apply]
  norm_num

private lemma fderiv_counterexG : fderiv ℝ counterexG (0, 0) (1, 0) = -4 := by
  have hg : DifferentiableAt ℝ counterexG (0, 0) :=
    ((by rw [counterexG_def]; fun_prop : ContDiff ℝ ⊤ counterexG).contDiffAt).differentiableAt
      (by simp)
  have hc := hg.hasFDerivAt.comp_hasDerivAt (f := fun x : ℝ ↦ (x, (0 : ℝ))) 0
    ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) (0 : ℝ)))
  have hd : HasDerivAt (fun x : ℝ ↦ counterexG (x, 0)) (-4) 0 :=
    (((hasDerivAt_id (0 : ℝ)).const_mul (-4 + (0 : ℝ))).add (hasDerivAt_pow 2 0)).congr_deriv
      (by norm_num)
  exact hc.unique hd

private lemma fderiv_counterexH : fderiv ℝ counterexH (0, 0, 0) (1, 0, 0) = 1 := by
  have hh : DifferentiableAt ℝ counterexH (0, 0, 0) :=
    ((by rw [counterexH_def]; fun_prop : ContDiff ℝ ⊤ counterexH).contDiffAt).differentiableAt
      (by simp)
  have hc := hh.hasFDerivAt.comp_hasDerivAt (f := fun x : ℝ ↦ (x, (0 : ℝ), (0 : ℝ))) 0
    ((hasDerivAt_id (0 : ℝ)).prodMk
      ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) (0 : ℝ))))
  have hd : HasDerivAt (fun x : ℝ ↦ counterexH (x, 0, 0)) 1 0 :=
    (hasDerivAt_id (0 : ℝ)).congr_of_eventuallyEq (Eventually.of_forall fun x ↦ by simp)
  exact hc.unique hd

private lemma counterexBc_disc_pos {lam : ℝ} (hlam : lam ∈ Ioo (-1) 1) :
    0 < (3 - lam) ^ 2 - 4 * lam := by
  nlinarith [mul_pos (sub_pos.mpr hlam.2) (by linarith [hlam.2] : 0 < 9 - lam)]

private lemma counterexBc_quad {lam : ℝ} (hlam : lam ∈ Ioo (-1) 1) :
    (-3 + lam) * counterexBc lam + (counterexBc lam) ^ 2 + lam = 0 := by
  have hs := Real.sq_sqrt (counterexBc_disc_pos hlam).le
  rw [counterexBc_apply]
  linear_combination (1 / 4 : ℝ) * hs

private lemma counterexBc_contDiffAt : ContDiffAt ℝ 3 counterexBc 0 := by
  have hsqrt : ContDiffAt ℝ 3 (fun lam : ℝ ↦ Real.sqrt ((3 - lam) ^ 2 - 4 * lam)) 0 :=
    (Real.contDiffAt_sqrt (by norm_num : (3 - (0 : ℝ)) ^ 2 - 4 * 0 ≠ 0)).comp 0
      (by fun_prop : ContDiff ℝ 3 (fun lam : ℝ ↦ (3 - lam) ^ 2 - 4 * lam)).contDiffAt
  exact (((contDiffAt_const.sub contDiffAt_id).sub hsqrt).div_const 2)

private lemma hasDerivAt_counterexBc : HasDerivAt counterexBc (1 / 3 : ℝ) 0 := by
  have hnum : HasDerivAt (fun lam : ℝ ↦ 3 - lam) (-1 : ℝ) 0 :=
    (((hasDerivAt_const (0 : ℝ) (3 : ℝ)).sub (hasDerivAt_id (0 : ℝ))).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by norm_num)
  have h1 : HasDerivAt (fun lam : ℝ ↦ (3 - lam) ^ 2) (-6 : ℝ) 0 :=
    (hnum.pow 2).congr_deriv (by norm_num)
  have hpoly : HasDerivAt (fun lam : ℝ ↦ (3 - lam) ^ 2 - 4 * lam) (-10) 0 := by
    have h4 : HasDerivAt (fun lam : ℝ ↦ 4 * lam) 4 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul 4
    exact (h1.sub h4).congr_deriv (by norm_num)
  have hsqrt : HasDerivAt (fun lam : ℝ ↦ Real.sqrt ((3 - lam) ^ 2 - 4 * lam)) (-5 / 3) 0 := by
    refine (hpoly.sqrt (by norm_num)).congr_deriv ?_
    rw [show (3 - (0 : ℝ)) ^ 2 - 4 * 0 = 3 * 3 by norm_num, Real.sqrt_mul_self (by norm_num)]
    norm_num
  exact ((hnum.sub hsqrt).div_const 2).congr_deriv (by norm_num)

private lemma isBifurcationBranch_counterex :
    IsBifurcationBranch (admissibleSystem counterexW1 counterexG counterexH) (Ioo (-1) 1)
      (fun lam ↦ Fin.snoc (α := fun _ ↦ ℝ) (counterexB1 lam) (counterexBc lam)) := by
  have hbc0 : counterexBc 0 = 0 := by
    rw [counterexBc_apply, sub_zero, mul_zero, sub_zero, show (3 : ℝ) ^ 2 = 3 * 3 by norm_num,
      Real.sqrt_mul_self (by norm_num)]; norm_num
  have hcont_bc : ContinuousOn counterexBc (Ioo (-1) 1) :=
    (by rw [counterexBc_def]; fun_prop : Continuous counterexBc).continuousOn
  refine ⟨⟨IsBranchDomain.Ioo one_pos, ?_, ?_, fun lam hlam ↦ ?_⟩, ?_⟩
  · ext i; fin_cases i <;> simp [counterexB1_apply]
  · refine continuousOn_pi.mpr fun i ↦ ?_
    fin_cases i
    · simpa [counterexB1_apply] using continuousOn_const
    · simpa [counterexB1_apply] using continuous_neg.continuousOn
    · exact hcont_bc
  · ext i; fin_cases i
    · simp [admissibleSystem_apply, counterexB1_apply]
    · simp [admissibleSystem_apply, counterexB1_apply]; ring
    · have hquad := counterexBc_quad hlam
      rw [counterexBc_apply] at hquad
      simp only [admissibleSystem_apply, Fin.sum_univ_three, counterexB1_apply,
        counterexG_apply, counterexW1_apply, counterexH_apply]
      norm_num; linarith
  · refine (frequently_ne_zero_nhdsWithin_of_isBranchDomain (IsBranchDomain.Ioo one_pos)
      (f := fun lam ↦ Fin.snoc (α := fun _ ↦ ℝ) (counterexB1 lam) (counterexBc lam))
      fun lam _ hne h0 ↦ hne ?_).mono fun _ h ↦ h
    simpa [counterexB1_apply] using congrFun h0 1

/-- **Counterexample to unguarded `prop:extbif2` (Section 5)**:
the connected nonnegative-weight FFCN `(counterexW1, counterexW2)` with polynomial diffusive
dynamics `(counterexG, counterexH)` and bifurcation branch `(counterexB1, counterexBc)` on
`(-1, 1)` satisfies every stated hypothesis of Proposition 3.18 at `μ = 4`:
simple shared eigenvalue `μ = 4`, `(b_c)'(0) = 1/3 ≠ 0`, `(b_c)'(0) L_{N₂}^c ∈ Im`, and
`H(v) ∉ Im` for every nonzero `4`-eigenvector `v` of `\underline{\overline{L}}_{N₂}` — yet
admits **no** equilibrium branch extension `b₂` on any branch domain `D ⊆ (-1, 1)` whatsoever
(because `ψ_{yλ}² - ψ_{yy} ψ_{λλ} < 0`). -/
theorem prop_extbif2_counterexample_no_extension :
    IsConnectedNetwork counterexW1 ∧
    IsConnectedNetwork counterexW2 ∧
    IsFFCN counterexW2 ∧
    (∀ i j, 0 ≤ counterexW1 i j) ∧
    (∀ i j, 0 ≤ counterexW2 i j) ∧
    IsDiffusive counterexH ∧
    (∀ lam : ℝ, counterexG (0, lam) = 0) ∧
    ContDiff ℝ ⊤ counterexG ∧
    ContDiff ℝ ⊤ counterexH ∧
    fderiv ℝ counterexG (0, 0) (1, 0) + 4 * fderiv ℝ counterexH (0, 0, 0) (1, 0, 0) = 0 ∧
    fderiv ℝ counterexH (0, 0, 0) (1, 0, 0) = 1 ∧
    fderiv ℝ counterexH (0, 0, 0) (1, 0, 0) ≠ 0 ∧
    counterexW1.outLaplacian.charpoly.rootMultiplicity 4 = 1 ∧
    (dropFirstSubmatrix counterexW2.outLaplacian).charpoly.rootMultiplicity 4 = 1 ∧
    IsBifurcationBranch (admissibleSystem counterexW1 counterexG counterexH) (Ioo (-1) 1)
      (fun lam ↦ Fin.snoc (α := fun _ ↦ ℝ) (counterexB1 lam) (counterexBc lam)) ∧
    ContDiffAt ℝ 3 counterexBc 0 ∧
    deriv counterexBc 0 = 1 / 3 ∧
    deriv counterexBc 0 ≠ 0 ∧
    (deriv counterexBc 0) • firstCol counterexW2.outLaplacian ∈
      LinearMap.range (tailJacobianMatrix counterexW2 counterexG counterexH).toLin' ∧
    (∃ v : Fin 3 → ℝ, v ≠ 0 ∧ dropFirstSubmatrix counterexW2.outLaplacian *ᵥ v = (4 : ℝ) • v ∧
      hessianQuadH counterexW2 counterexG counterexH v ∉
        LinearMap.range (tailJacobianMatrix counterexW2 counterexG counterexH).toLin') ∧
    (∀ v : Fin 3 → ℝ, v ≠ 0 → dropFirstSubmatrix counterexW2.outLaplacian *ᵥ v = (4 : ℝ) • v →
      hessianQuadH counterexW2 counterexG counterexH v ∉
        LinearMap.range (tailJacobianMatrix counterexW2 counterexG counterexH).toLin') ∧
    ¬ ∃ (D : Set ℝ) (b₂ : ℝ → Fin 3 → ℝ), D ⊆ Ioo (-1) 1 ∧
      IsEquilibriumBranch (admissibleSystem (coalesceMatrix counterexW1 counterexW2)
        counterexG counterexH) D
          (fun lam ↦ joinVec (counterexB1 lam) (counterexBc lam) (b₂ lam)) := by
  have hg_cd : ContDiff ℝ ⊤ counterexG := by rw [counterexG_def]; fun_prop
  have hh_cd : ContDiff ℝ ⊤ counterexH := by rw [counterexH_def]; fun_prop
  have hg2 : ContDiffAt ℝ 2 counterexG (0, 0) := hg_cd.contDiffAt.of_le (by simp)
  have hh2 : ContDiffAt ℝ 2 counterexH (0, 0, 0) := hh_cd.contDiffAt.of_le (by simp)
  have hcond : fderiv ℝ counterexG (0, 0) (1, 0) +
      4 * fderiv ℝ counterexH (0, 0, 0) (1, 0, 0) = 0 := by
    rw [fderiv_counterexG, fderiv_counterexH]; norm_num
  have hmult1 : counterexW1.outLaplacian.charpoly.rootMultiplicity 4 = 1 := by
    rw [counterexW1_outLaplacian_charpoly, mul_assoc, Polynomial.rootMultiplicity_mul
      (mul_ne_zero Polynomial.X_ne_zero (mul_ne_zero (Polynomial.X_sub_C_ne_zero 4)
        (Polynomial.X_sub_C_ne_zero 1))),
      Polynomial.rootMultiplicity_eq_zero (by simp), zero_add,
      Polynomial.rootMultiplicity_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero 4)
        (Polynomial.X_sub_C_ne_zero 1)),
      Polynomial.rootMultiplicity_X_sub_C,
      Polynomial.rootMultiplicity_eq_zero (by norm_num [Polynomial.IsRoot])]; norm_num
  have hmult2 : (dropFirstSubmatrix counterexW2.outLaplacian).charpoly.rootMultiplicity 4 = 1 := by
    rw [counterexW2_tail_charpoly, mul_assoc, Polynomial.rootMultiplicity_mul
      (mul_ne_zero (Polynomial.X_sub_C_ne_zero 4) (mul_ne_zero (Polynomial.X_sub_C_ne_zero 2)
        (Polynomial.X_sub_C_ne_zero 8))),
      Polynomial.rootMultiplicity_X_sub_C,
      Polynomial.rootMultiplicity_eq_zero (by norm_num [Polynomial.IsRoot])]; norm_num
  have hJ_eq : ∀ w : Fin 3 → ℝ,
      (tailJacobianMatrix counterexW2 counterexG counterexH).toLin' w =
        ![-4 * w 2, -2 * w 1, -4 * w 1 + 4 * w 2] := fun w ↦ by
    rw [tailJacobianMatrix_eq_smul counterexW2 hcond, fderiv_counterexH, one_smul]
    ext i; fin_cases i <;>
      simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
        Fin.sum_univ_four, Matrix.outLaplacian_apply, Matrix.outWeight_def] <;> ring
  have h_annih : ∀ z ∈
      LinearMap.range (tailJacobianMatrix counterexW2 counterexG counterexH).toLin',
      (![1, -2, 1] : Fin 3 → ℝ) ⬝ᵥ z = 0 := by
    rintro _ ⟨w, rfl⟩; rw [hJ_eq w]; simp [dotProduct, Fin.sum_univ_three]; ring
  have him : (deriv counterexBc 0) • firstCol counterexW2.outLaplacian ∈
      LinearMap.range (tailJacobianMatrix counterexW2 counterexG counterexH).toLin' := by
    refine ⟨![0, 1 / 3, 0], ?_⟩
    rw [hJ_eq, hasDerivAt_counterexBc.deriv]
    ext i; fin_cases i <;> simp [firstCol_apply, Matrix.outLaplacian_apply] <;> norm_num
  have hg_xx : fderiv ℝ (fderiv ℝ counterexG) (0, 0) (1, 0) (1, 0) = 2 := by
    have hc2 := TauCeti.iteratedDeriv_two_comp (by simpa using hg2)
      (contDiffAt_id.prodMk contDiffAt_const : ContDiffAt ℝ 2 (fun t : ℝ ↦ (t, (0 : ℝ))) 0)
    have hγ : deriv (fun t : ℝ ↦ (t, (0 : ℝ))) = fun _ ↦ (1, (0 : ℝ)) := funext fun t ↦
      ((hasDerivAt_id t).prodMk (hasDerivAt_const t (0 : ℝ))).deriv
    have hd1 : deriv (fun t : ℝ ↦ (t, (0 : ℝ))) 0 = (1, (0 : ℝ)) := congrFun hγ 0
    have hd2 : iteratedDeriv 2 (fun t : ℝ ↦ (t, (0 : ℝ))) 0 = 0 := by
      rw [iteratedDeriv_succ, iteratedDeriv_one, hγ, deriv_const]
    have hquad : iteratedDeriv 2 (counterexG ∘ fun t : ℝ ↦ (t, (0 : ℝ))) 0 = 2 := by
      have hfn : (counterexG ∘ fun t : ℝ ↦ (t, (0 : ℝ))) = fun t ↦ 0 + (-4) * t + 1 * t ^ 2 :=
        funext fun t ↦ by simp [counterexG_apply]
      rw [hfn, iteratedDeriv_succ, iteratedDeriv_one, TauCeti.deriv_deriv_quadratic]; ring
    simp only [id_eq] at hc2
    rw [hquad, hd1, hd2, map_zero, add_zero] at hc2
    exact hc2.symm
  have hh_snd0 : fderiv ℝ (fderiv ℝ counterexH) (0, 0, 0) = 0 := by
    let L : ℝ × ℝ × ℝ →L[ℝ] ℝ :=
      ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) -
        (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
    have hfd : fderiv ℝ counterexH = fun _ ↦ L := funext fun p ↦
      (L.hasFDerivAt.congr_of_eventuallyEq
        (Eventually.of_forall fun q ↦ by simp [L, counterexH])).fderiv
    rw [hfd]; exact fderiv_const_apply L
  have hH_all : ∀ v : Fin 3 → ℝ, v ≠ 0 →
      dropFirstSubmatrix counterexW2.outLaplacian *ᵥ v = (4 : ℝ) • v →
      hessianQuadH counterexW2 counterexG counterexH v ∉
        LinearMap.range (tailJacobianMatrix counterexW2 counterexG counterexH).toLin' := by
    intro v hv0 hv
    have hv1 : v 1 = 0 := by
      have h1 := congrFun hv 1
      simp only [Matrix.mulVec, dotProduct, dropFirstSubmatrix_apply, Matrix.outLaplacian_apply,
        Matrix.outWeight_def, Fin.sum_univ_three, Fin.sum_univ_four, counterexW2_apply,
        Pi.smul_apply, smul_eq_mul] at h1
      norm_num at h1; linarith
    have hv2 : v 2 = 0 := by
      have h0 := congrFun hv 0
      simp only [Matrix.mulVec, dotProduct, dropFirstSubmatrix_apply, Matrix.outLaplacian_apply,
        Matrix.outWeight_def, Fin.sum_univ_three, Fin.sum_univ_four, counterexW2_apply,
        Pi.smul_apply, smul_eq_mul] at h0
      norm_num at h0; linarith
    have hv0_ne : v 0 ≠ 0 := fun h00 ↦ hv0 (funext fun i ↦ by fin_cases i <;> assumption)
    have hH_val : hessianQuadH counterexW2 counterexG counterexH v = ![2 * (v 0) ^ 2, 0, 0] := by
      ext j
      rw [hessianQuadH_apply_eq counterexW2 (fun _ _ ↦ sub_self _) hg2 hh2 v j, hg_xx, hh_snd0]
      fin_cases j <;> simp [hv1, hv2]
    intro hmem
    have hdot := h_annih _ hmem
    rw [hH_val] at hdot
    have hdot' : v 0 = 0 := by simpa [dotProduct, Fin.sum_univ_three] using hdot
    exact hv0_ne hdot'
  have hv_wit : (![1, 0, 0] : Fin 3 → ℝ) ≠ 0 ∧
      dropFirstSubmatrix counterexW2.outLaplacian *ᵥ ![1, 0, 0] = (4 : ℝ) • ![1, 0, 0] := by
    refine ⟨fun h ↦ by simpa using congrFun h 0, ?_⟩
    ext i; fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.sum_univ_four,
        Matrix.outLaplacian_apply, Matrix.outWeight_def]
  refine ⟨isConnectedNetwork_counterexW1, isConnectedNetwork_counterexW2, isFFCN_counterexW2,
    counterexW1_nonneg, counterexW2_nonneg, fun _ _ ↦ sub_self _, fun _ ↦ by simp,
    hg_cd, hh_cd, hcond, fderiv_counterexH, by rw [fderiv_counterexH]; exact one_ne_zero,
    hmult1, hmult2, isBifurcationBranch_counterex, counterexBc_contDiffAt,
    hasDerivAt_counterexBc.deriv, by rw [hasDerivAt_counterexBc.deriv]; norm_num,
    him, ⟨![1, 0, 0], hv_wit.1, hv_wit.2, hH_all ![1, 0, 0] hv_wit.1 hv_wit.2⟩, hH_all, ?_⟩
  rintro ⟨D, b₂, _, hD_dom, hb_0, hb_cont, hb_zero⟩
  have hb₂_0 : b₂ 0 = 0 := by
    ext j
    have h := congrFun hb_0 (Fin.natAdd 3 j)
    dsimp only at h
    rwa [joinVec_natAdd, Pi.zero_apply] at h
  have hb₂_cont : ContinuousOn b₂ D := continuousOn_pi.mpr fun j ↦
    ((continuous_apply (Fin.natAdd 3 j)).comp_continuousOn hb_cont).congr
      fun lam _ ↦ (joinVec_natAdd (counterexB1 lam) (counterexBc lam) (b₂ lam) j).symm
  have htail : ∀ lam ∈ D,
      tailSystem counterexW2 counterexG counterexH (counterexBc lam, b₂ lam, lam) = 0 :=
    fun lam hlam ↦ ((admissibleSystem_coalesce_eq_zero_iff_of_isFFCN counterexW1
      isFFCN_counterexW2 counterexG (fun _ _ ↦ sub_self _) _ _ _ _).mp
        (hb_zero lam hlam)).2
  have hsys : ∀ lam ∈ D,
      lam * b₂ lam 0 + (b₂ lam 0) ^ 2 - 4 * b₂ lam 2 = 0 ∧
      (-2 + lam) * b₂ lam 1 + (b₂ lam 1) ^ 2 - 2 * counterexBc lam = 0 ∧
      (4 + lam) * b₂ lam 2 + (b₂ lam 2) ^ 2 - 4 * counterexBc lam - 4 * b₂ lam 1 = 0 := by
    intro lam hlam
    have ht := htail lam hlam
    refine ⟨?_, ?_, ?_⟩
    · have h0 := congrFun ht 0
      simp only [tailSystem_apply, Fin.sum_univ_three, counterexG_apply, counterexH_apply,
        counterexW2_apply, Pi.zero_apply] at h0; norm_num at h0; linarith
    · have h1 := congrFun ht 1
      simp only [tailSystem_apply, Fin.sum_univ_three, counterexG_apply, counterexH_apply,
        counterexW2_apply, Pi.zero_apply] at h1; norm_num at h1; rw [counterexBc_apply]; linarith
    · have h2 := congrFun ht 2
      simp only [tailSystem_apply, Fin.sum_univ_three, counterexG_apply, counterexH_apply,
        counterexW2_apply, Pi.zero_apply] at h2; norm_num at h2; rw [counterexBc_apply]; linarith
  have hfreq_ne : ∃ᶠ lam in 𝓝[D] (0 : ℝ), lam ≠ 0 :=
    frequently_ne_zero_nhdsWithin_of_isBranchDomain hD_dom fun _ _ h ↦ h
  have hneBot : (𝓝[D \ {0}] (0 : ℝ)).NeBot := by
    rw [Filter.neBot_iff]
    intro hbot
    apply hfreq_ne
    have hdisj : Disjoint (𝓝[D] (0 : ℝ)) (𝓟 ({(0 : ℝ)}ᶜ)) :=
      disjoint_iff.mpr (by simpa [nhdsWithin_inter', Set.sdiff_eq] using hbot)
    have h0 : ({(0 : ℝ)}ᶜ)ᶜ ∈ 𝓝[D] (0 : ℝ) := Filter.disjoint_principal_right.mp hdisj
    rw [compl_compl] at h0
    exact Filter.eventually_iff.mpr (Filter.mem_of_superset h0 (by simp))
  have hbc_lim : Tendsto (fun lam ↦ counterexBc lam / lam) (𝓝[D \ {0}] 0) (𝓝 (1 / 3 : ℝ)) := by
    have h0 : counterexBc 0 = 0 := by
      rw [counterexBc_apply, sub_zero, mul_zero, sub_zero, show (3 : ℝ) ^ 2 = 3 * 3 by norm_num,
        Real.sqrt_mul_self (by norm_num)]; norm_num
    simpa [h0, div_eq_inv_mul] using
      hasDerivAt_counterexBc.tendsto_slope_zero.mono_left
        (nhdsWithin_mono 0 fun _ (hl : _ ∈ D \ {0}) ↦ hl.2)
  have hx_tend (j : Fin 3) : Tendsto (fun lam ↦ b₂ lam j) (𝓝[D \ {0}] 0) (𝓝 0) := by
    have ht : Tendsto (fun lam ↦ b₂ lam j) (𝓝[D \ {(0 : ℝ)}] 0) (𝓝 (b₂ 0 j)) :=
      (((continuous_apply j).comp_continuousOn hb₂_cont).continuousWithinAt
        hD_dom.zero_mem).tendsto.mono_left (nhdsWithin_mono 0 Set.sdiff_subset)
    simpa [congrFun hb₂_0 j] using ht
  have hlam_tend : Tendsto (fun lam : ℝ ↦ lam) (𝓝[D \ {0}] 0) (𝓝 0) :=
    continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hden2_lim : Tendsto (fun lam ↦ -2 + lam + b₂ lam 1) (𝓝[D \ {0}] 0) (𝓝 (-2 : ℝ)) := by
    simpa using ((tendsto_const_nhds.add hlam_tend).add (hx_tend 1))
  have hx2_lim : Tendsto (fun lam ↦ b₂ lam 1 / lam) (𝓝[D \ {0}] 0) (𝓝 (-1 / 3 : ℝ)) := by
    have hlim : Tendsto (fun lam ↦ (2 * (counterexBc lam / lam)) / (-2 + lam + b₂ lam 1))
        (𝓝[D \ {0}] 0) (𝓝 (-1 / 3 : ℝ)) :=
      ((hbc_lim.const_mul 2).div hden2_lim (by norm_num : (-2 : ℝ) ≠ 0)).trans_eq
        (congrArg 𝓝 (by norm_num))
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin, hden2_lim.eventually_ne (by norm_num : (-2 : ℝ) ≠ 0)]
      with lam ⟨hlamD, hne⟩ hden
    have hne0 : lam ≠ 0 := hne
    have heq2 := (hsys lam hlamD).2.1
    field_simp [hne0, hden]; linarith
  have hden3_lim : Tendsto (fun lam ↦ 4 + lam + b₂ lam 2) (𝓝[D \ {0}] 0) (𝓝 (4 : ℝ)) := by
    simpa using ((tendsto_const_nhds.add hlam_tend).add (hx_tend 2))
  have hx3_lim : Tendsto (fun lam ↦ b₂ lam 2 / lam) (𝓝[D \ {0}] 0) (𝓝 (0 : ℝ)) := by
    have hlim : Tendsto (fun lam ↦ (4 * (counterexBc lam / lam + b₂ lam 1 / lam)) /
        (4 + lam + b₂ lam 2)) (𝓝[D \ {0}] 0) (𝓝 0) :=
      (((hbc_lim.add hx2_lim).const_mul 4).div hden3_lim (by norm_num : (4 : ℝ) ≠ 0)).trans_eq
        (congrArg 𝓝 (by norm_num))
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin, hden3_lim.eventually_ne (by norm_num : (4 : ℝ) ≠ 0)]
      with lam ⟨hlamD, hne⟩ hden
    have hne0 : lam ≠ 0 := hne
    have heq3 := (hsys lam hlamD).2.2
    field_simp [hne0, hden]; linarith
  have h_ineq : ∀ᶠ lam in 𝓝[D \ {0}] (0 : ℝ),
      -(1 / 4 : ℝ) - 2 * ((b₂ lam 1 / lam) ^ 2 + b₂ lam 1 / lam) +
        ((b₂ lam 2 / lam) ^ 2 + b₂ lam 2 / lam) ≤ 0 := by
    filter_upwards [self_mem_nhdsWithin] with lam ⟨hlamD, hne⟩
    have hne0 : lam ≠ 0 := hne
    obtain ⟨hf1, hf2, hf3⟩ := hsys lam hlamD
    have hcomb : (b₂ lam 0 + lam / 2) ^ 2 - lam ^ 2 / 4 -
        2 * ((b₂ lam 1) ^ 2 + lam * b₂ lam 1) + ((b₂ lam 2) ^ 2 + lam * b₂ lam 2) = 0 := by
      linear_combination hf1 - 2 * hf2 + hf3
    have hineq : -lam ^ 2 / 4 - 2 * ((b₂ lam 1) ^ 2 + lam * b₂ lam 1) +
        ((b₂ lam 2) ^ 2 + lam * b₂ lam 2) ≤ 0 := by nlinarith [sq_nonneg (b₂ lam 0 + lam / 2)]
    have hdiv := div_nonpos_of_nonpos_of_nonneg hineq (sq_pos_of_ne_zero hne0).le
    refine le_trans (le_of_eq ?_) hdiv; field_simp [hne0]
  have h_rhs_lim : Tendsto (fun lam ↦ -(1 / 4 : ℝ) - 2 * ((b₂ lam 1 / lam) ^ 2 + b₂ lam 1 / lam) +
      ((b₂ lam 2 / lam) ^ 2 + b₂ lam 2 / lam)) (𝓝[D \ {0}] 0) (𝓝 (7 / 36 : ℝ)) :=
    ((tendsto_const_nhds.sub (((hx2_lim.pow 2).add hx2_lim).const_mul 2)).add
      ((hx3_lim.pow 2).add hx3_lim)).trans_eq (congrArg 𝓝 (by norm_num))
  have hle0 : (7 / 36 : ℝ) ≤ 0 := le_of_tendsto h_rhs_lim h_ineq
  norm_num at hle0

end CounterexamplePropExtBif2

/-! ### 2. Connected Nonnegative-Weight Counterexample to Unguarded `prop:extbifbra` -/

section CounterexamplePropExtBifBra

/-- Coupling matrix `W₁` (`3 × 3`) of the one-sided fold counterexample network `N₁`:
symmetric `10`-weighted edge between cells `0` and `1`, and merging cell `2` receiving weight `5`
from each of cells `0` and `1`. -/
def foldCeW1 : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![0, 10, 0], ![10, 0, 0], ![5, 5, 0]]

lemma foldCeW1_def : foldCeW1 = Matrix.of ![![0, 10, 0], ![10, 0, 0], ![5, 5, 0]] := by rfl

@[simp, grind =] theorem foldCeW1_apply (i j : Fin 3) :
    foldCeW1 i j = ![![0, 10, 0], ![10, 0, 0], ![5, 5, 0]] i j := by rfl

/-- Coupling matrix `W₂` (`2 × 2`) of the one-sided fold counterexample FFCN component `N₂`:
a single directed edge of weight `20` from cell `0` into cell `1`. -/
def foldCeW2 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![0, 0], ![20, 0]]

lemma foldCeW2_def : foldCeW2 = Matrix.of ![![0, 0], ![20, 0]] := by rfl

@[simp, grind =] theorem foldCeW2_apply (i j : Fin 2) :
    foldCeW2 i j = ![![0, 0], ![20, 0]] i j := by rfl

/-- Polynomial internal cell dynamics `g(x, λ) = (-20 + 10 λ) x + 10 x³`. -/
def foldCeG (p : ℝ × ℝ) : ℝ := (-20 + 10 * p.2) * p.1 + 10 * p.1 ^ 3

lemma foldCeG_def : foldCeG = fun p : ℝ × ℝ ↦ (-20 + 10 * p.2) * p.1 + 10 * p.1 ^ 3 := by rfl

@[simp, grind =] theorem foldCeG_apply (x lam : ℝ) :
    foldCeG (x, lam) = (-20 + 10 * lam) * x + 10 * x ^ 3 := by rfl

/-- Polynomial diffusive coupling `h(x, y, λ) = (x - y) + (x² - y²) - (x³ - y³)`. -/
def foldCeH (p : ℝ × ℝ × ℝ) : ℝ :=
  (p.1 - p.2.1) + (p.1 ^ 2 - p.2.1 ^ 2) - (p.1 ^ 3 - p.2.1 ^ 3)

lemma foldCeH_def :
    foldCeH = fun p : ℝ × ℝ × ℝ ↦
      (p.1 - p.2.1) + (p.1 ^ 2 - p.2.1 ^ 2) - (p.1 ^ 3 - p.2.1 ^ 3) := by rfl

@[simp, grind =] theorem foldCeH_apply (x y lam : ℝ) :
    foldCeH (x, y, lam) = (x - y) + (x ^ 2 - y ^ 2) - (x ^ 3 - y ^ 3) := by rfl

/-- Non-coalescence coordinates `b₁(λ) = ![√λ, -√λ]` of the one-sided `N₁` branch on `[0, 1)`. -/
noncomputable def foldCeB1 (lam : ℝ) : Fin 2 → ℝ := ![Real.sqrt lam, -Real.sqrt lam]

lemma foldCeB1_def : foldCeB1 = fun lam ↦ ![Real.sqrt lam, -Real.sqrt lam] := by rfl

@[simp, grind =] theorem foldCeB1_apply (lam : ℝ) :
    foldCeB1 lam = ![Real.sqrt lam, -Real.sqrt lam] := by rfl

/-- Coalescence coordinate `b_c(λ) = -λ` of the one-sided `N₁` branch. -/
def foldCeBc (lam : ℝ) : ℝ := -lam

lemma foldCeBc_def : foldCeBc = fun lam ↦ -lam := by rfl

@[simp, grind =] theorem foldCeBc_apply (lam : ℝ) : foldCeBc lam = -lam := by rfl

private lemma foldCeG_contDiff : ContDiff ℝ (⊤ : ℕ∞) foldCeG :=
  ((contDiff_const.add (contDiff_const.mul contDiff_snd)).mul contDiff_fst).add
    (contDiff_const.mul (contDiff_fst.pow 3))

private lemma foldCeH_contDiff : ContDiff ℝ (⊤ : ℕ∞) foldCeH :=
  ((contDiff_fst.sub (contDiff_fst.comp contDiff_snd)).add
    ((contDiff_fst.pow 2).sub ((contDiff_fst.comp contDiff_snd).pow 2))).sub
    ((contDiff_fst.pow 3).sub ((contDiff_fst.comp contDiff_snd).pow 3))

private lemma fderiv_foldCeG_fst : fderiv ℝ foldCeG (0, 0) (1, 0) = -20 := by
  have hd : HasDerivAt (foldCeG ∘ fun x : ℝ ↦ (x, (0 : ℝ))) (-20) 0 := by
    have h1 : HasDerivAt (fun x : ℝ ↦ (-20 + 10 * (0 : ℝ)) * x + 10 * x ^ 3)
        ((-20 + 10 * 0) * 1 + 10 * (3 * (0 : ℝ) ^ 2)) 0 :=
      ((hasDerivAt_id 0).const_mul _).add ((hasDerivAt_pow 3 (0 : ℝ)).const_mul 10)
    simpa [Function.comp_def, foldCeG_apply] using h1
  have hcomp := (foldCeG_contDiff.differentiable (by simp) (0, 0)).hasFDerivAt.comp_hasDerivAt 0
    (f := fun x : ℝ ↦ (x, (0 : ℝ)))
    ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) (0 : ℝ)))
  exact hcomp.unique hd

private lemma fderiv_foldCeH_fst : fderiv ℝ foldCeH (0, 0, 0) (1, 0, 0) = 1 := by
  have hd : HasDerivAt (foldCeH ∘ fun x : ℝ ↦ (x, (0 : ℝ), (0 : ℝ))) 1 0 := by
    have h1 : HasDerivAt (fun x : ℝ ↦ (x - 0) + (x ^ 2 - 0 ^ 2) - (x ^ 3 - 0 ^ 3))
        ((1 - 0) + (2 * (0 : ℝ) ^ 1 - 0) - (3 * (0 : ℝ) ^ 2 - 0)) 0 :=
      (((hasDerivAt_id (0 : ℝ)).sub (hasDerivAt_const (0 : ℝ) (0 : ℝ))).add
        ((hasDerivAt_pow 2 (0 : ℝ)).sub (hasDerivAt_const (0 : ℝ) ((0 : ℝ) ^ 2)))).sub
        ((hasDerivAt_pow 3 (0 : ℝ)).sub (hasDerivAt_const (0 : ℝ) ((0 : ℝ) ^ 3)))
    simpa [Function.comp_def, foldCeH_apply] using h1
  have hcomp := (foldCeH_contDiff.differentiable (by simp) (0, 0, 0)).hasFDerivAt.comp_hasDerivAt 0
    (f := fun x : ℝ ↦ (x, (0 : ℝ), (0 : ℝ)))
    ((hasDerivAt_id (0 : ℝ)).prodMk
      ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) (0 : ℝ))))
  exact hcomp.unique hd

private lemma foldCe_tailJac_zero :
    dropFirstSubmatrix
      (fderiv ℝ foldCeG (0, 0) (1, 0) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
        fderiv ℝ foldCeH (0, 0, 0) (1, 0, 0) • foldCeW2.outLaplacian) = 0 := by
  rw [fderiv_foldCeG_fst, fderiv_foldCeH_fst]
  ext i j; fin_cases i; fin_cases j
  simp [dropFirstSubmatrix_apply, Matrix.outLaplacian_apply, Matrix.outWeight_def, Fin.sum_univ_two]

private lemma hessianQuadH_foldCeW2 (v : Fin 1 → ℝ) :
    hessianQuadH foldCeW2 foldCeG foldCeH v = ![40 * (v 0) ^ 2] := by
  have hdiff : IsDiffusive foldCeH := fun x lam ↦ by simp [foldCeH_apply]
  have hg2 : ContDiffAt ℝ 2 foldCeG (0, 0) := (foldCeG_contDiff.of_le (by simp)).contDiffAt
  have hh2 : ContDiffAt ℝ 2 foldCeH (0, 0, 0) := (foldCeH_contDiff.of_le (by simp)).contDiffAt
  have hgxx : fderiv ℝ (fderiv ℝ foldCeG) (0, 0) (1, 0) (1, 0) = 0 := by
    have hc2 := TauCeti.iteratedDeriv_two_comp (by simpa using hg2)
      (contDiffAt_id.prodMk contDiffAt_const : ContDiffAt ℝ 2 (fun t : ℝ ↦ (t, (0 : ℝ))) 0)
    have hγ : deriv (fun t : ℝ ↦ (t, (0 : ℝ))) = fun _ ↦ (1, (0 : ℝ)) := funext fun t ↦
      ((hasDerivAt_id t).prodMk (hasDerivAt_const t (0 : ℝ))).deriv
    have hd1 : deriv (fun t : ℝ ↦ (t, (0 : ℝ))) 0 = (1, (0 : ℝ)) := congrFun hγ 0
    have hd2 : iteratedDeriv 2 (fun t : ℝ ↦ (t, (0 : ℝ))) 0 = 0 := by
      rw [iteratedDeriv_succ, iteratedDeriv_one, hγ, deriv_const]
    have hval : iteratedDeriv 2 (foldCeG ∘ fun t : ℝ ↦ (t, (0 : ℝ))) 0 = 0 := by
      have hfn : (foldCeG ∘ fun t : ℝ ↦ (t, (0 : ℝ))) = fun t ↦ -20 * t + 10 * t ^ 3 :=
        funext fun t ↦ by simp [foldCeG_apply]
      have hd : deriv (fun t : ℝ ↦ -20 * t + 10 * t ^ 3) = fun t ↦ -20 + 30 * t ^ 2 :=
        funext fun t ↦ (((hasDerivAt_id t).const_mul (-20 : ℝ)).add
          ((hasDerivAt_pow 3 t).const_mul 10)).deriv.trans (by ring)
      rw [hfn, iteratedDeriv_succ, iteratedDeriv_one, hd]
      simp
    simp only [id_eq] at hc2
    rw [hval, hd1, hd2, map_zero, add_zero] at hc2
    exact hc2.symm
  have hh11 : fderiv ℝ (fderiv ℝ foldCeH) (0, 0, 0) (1, 0, 0) (1, 0, 0) = 2 := by
    have hc2 := TauCeti.iteratedDeriv_two_comp (by simpa using hh2)
      (contDiffAt_id.prodMk (contDiffAt_const.prodMk contDiffAt_const) :
        ContDiffAt ℝ 2 (fun t : ℝ ↦ (t, (0 : ℝ), (0 : ℝ))) 0)
    have hγ : deriv (fun t : ℝ ↦ (t, (0 : ℝ), (0 : ℝ))) = fun _ ↦ (1, (0 : ℝ), (0 : ℝ)) :=
      funext fun t ↦ ((hasDerivAt_id t).prodMk
        ((hasDerivAt_const t (0 : ℝ)).prodMk (hasDerivAt_const t (0 : ℝ)))).deriv
    have hd1 : deriv (fun t : ℝ ↦ (t, (0 : ℝ), (0 : ℝ))) 0 = (1, (0 : ℝ), (0 : ℝ)) :=
      congrFun hγ 0
    have hd2 : iteratedDeriv 2 (fun t : ℝ ↦ (t, (0 : ℝ), (0 : ℝ))) 0 = 0 := by
      rw [iteratedDeriv_succ, iteratedDeriv_one, hγ, deriv_const]
    have hval : iteratedDeriv 2 (foldCeH ∘ fun t : ℝ ↦ (t, (0 : ℝ), (0 : ℝ))) 0 = 2 := by
      have hfn : (foldCeH ∘ fun t : ℝ ↦ (t, (0 : ℝ), (0 : ℝ))) = fun t ↦ t + t ^ 2 - t ^ 3 :=
        funext fun t ↦ by simp [foldCeH_apply]
      have hd : deriv (fun t : ℝ ↦ t + t ^ 2 - t ^ 3) = fun t ↦ 1 + 2 * t - 3 * t ^ 2 :=
        funext fun t ↦ (((hasDerivAt_id t).add (hasDerivAt_pow 2 t)).sub
          (hasDerivAt_pow 3 t)).deriv.trans (by ring)
      rw [hfn, iteratedDeriv_succ, iteratedDeriv_one, hd]
      have h2 := (((hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_add
        ((hasDerivAt_id (0 : ℝ)).const_mul 2)).fun_sub
          ((hasDerivAt_pow 2 (0 : ℝ)).const_mul 3)).deriv
      simpa using h2
    simp only [id_eq] at hc2
    rw [hval, hd1, hd2, map_zero, add_zero] at hc2
    exact hc2.symm
  ext j; fin_cases j
  change hessianQuadH foldCeW2 foldCeG foldCeH v 0 = 40 * (v 0) ^ 2
  rw [hessianQuadH_apply_eq foldCeW2 hdiff hg2 hh2 v 0, hgxx, hh11]
  simp [Matrix.mulVec, dotProduct, dropFirstSubmatrix_apply, Matrix.outLaplacian_apply,
    Matrix.outWeight_def, Fin.sum_univ_two]
  ring

/-- Connected nonnegative-weight counterexample to unguarded Proposition `\label{prop:extbifbra}`
(`main.tex:1651–1658`): `foldCeW1`, `foldCeW2`, `foldCeG`, `foldCeH`, and the one-sided branch
`(foldCeB1, foldCeBc)` on `D₁ = [0, 1)` satisfy every stated hypothesis of Proposition
`\label{prop:extbifbra}` (with `b_c` smooth at `0`, `dim ker = 1`, `b_c'(0) L_{N₂}^c ∉ Im`, and
`H(v) ∉ Im` for all `v ≠ 0`), yet the fold half-line is `(-δ, 0]` (`z_λ''(0) = -2 < 0`), so no
equilibrium branch extension exists on any branch domain `D ⊆ [0, 1)`. -/
theorem prop_extbifbra_counterexample_one_sided :
    IsConnectedNetwork foldCeW1 ∧ IsConnectedNetwork foldCeW2 ∧ IsFFCN foldCeW2 ∧
    (∀ i j, 0 ≤ foldCeW1 i j) ∧ (∀ i j, 0 ≤ foldCeW2 i j) ∧
    IsDiffusive foldCeH ∧ (∀ lam : ℝ, foldCeG (0, lam) = 0) ∧
    ContDiff ℝ (⊤ : ℕ∞) foldCeG ∧ ContDiff ℝ (⊤ : ℕ∞) foldCeH ∧
    fderiv ℝ foldCeG (0, 0) (1, 0) + 20 * fderiv ℝ foldCeH (0, 0, 0) (1, 0, 0) = 0 ∧
    fderiv ℝ foldCeH (0, 0, 0) (1, 0, 0) ≠ 0 ∧
    IsBifurcationBranch (admissibleSystem foldCeW1 foldCeG foldCeH) (Set.Ico 0 1)
      (fun lam ↦ Fin.snoc (α := fun _ ↦ ℝ) (foldCeB1 lam) (foldCeBc lam)) ∧
    ContDiffAt ℝ 2 foldCeBc 0 ∧
    Module.finrank ℝ (LinearMap.ker (dropFirstSubmatrix
      (fderiv ℝ foldCeG (0, 0) (1, 0) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
        fderiv ℝ foldCeH (0, 0, 0) (1, 0, 0) • foldCeW2.outLaplacian)).toLin') = 1 ∧
    deriv foldCeBc 0 • firstCol foldCeW2.outLaplacian ∉ LinearMap.range (dropFirstSubmatrix
      (fderiv ℝ foldCeG (0, 0) (1, 0) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
        fderiv ℝ foldCeH (0, 0, 0) (1, 0, 0) • foldCeW2.outLaplacian)).toLin' ∧
    (∀ v : Fin 1 → ℝ, v ≠ 0 →
      hessianQuadH foldCeW2 foldCeG foldCeH v ∉ LinearMap.range (dropFirstSubmatrix
        (fderiv ℝ foldCeG (0, 0) (1, 0) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
          fderiv ℝ foldCeH (0, 0, 0) (1, 0, 0) • foldCeW2.outLaplacian)).toLin') ∧
    ¬ ∃ (D : Set ℝ) (b₂ : ℝ → Fin 1 → ℝ), D ⊆ Set.Ico 0 1 ∧
      IsEquilibriumBranch (admissibleSystem (coalesceMatrix foldCeW1 foldCeW2) foldCeG foldCeH) D
        (fun lam ↦ joinVec (foldCeB1 lam) (foldCeBc lam) (b₂ lam)) := by
  have hdiff : IsDiffusive foldCeH := fun x lam ↦ by simp [foldCeH_apply]
  have hff : IsFFCN foldCeW2 := fun j ↦ by fin_cases j; simp
  have hconn1 : IsConnectedNetwork foldCeW1 := by
    refine ⟨fun u v ↦ ?_⟩
    have h01 : (couplingGraph foldCeW1).Adj 0 1 := by
      rw [couplingGraph_adj]; exact ⟨by decide, .inl (by simp)⟩
    have h02 : (couplingGraph foldCeW1).Adj 0 2 := by
      rw [couplingGraph_adj]; exact ⟨by decide, .inr (by simp)⟩
    have hreach0 : ∀ w : Fin 3, (couplingGraph foldCeW1).Reachable 0 w := fun w ↦ by
      fin_cases w <;> [exact .refl _; exact h01.reachable; exact h02.reachable]
    exact (hreach0 u).symm.trans (hreach0 v)
  have hconn2 : IsConnectedNetwork foldCeW2 := by
    refine ⟨fun u v ↦ ?_⟩
    have h01 : (couplingGraph foldCeW2).Adj 0 1 := by
      rw [couplingGraph_adj]; exact ⟨by decide, .inr (by simp)⟩
    have hreach0 : ∀ w : Fin 2, (couplingGraph foldCeW2).Reachable 0 w := fun w ↦ by
      fin_cases w <;> [exact .refl _; exact h01.reachable]
    exact (hreach0 u).symm.trans (hreach0 v)
  have hb₁_bif : IsBifurcationBranch (admissibleSystem foldCeW1 foldCeG foldCeH) (Set.Ico 0 1)
      (fun lam ↦ Fin.snoc (α := fun _ ↦ ℝ) (foldCeB1 lam) (foldCeBc lam)) := by
    refine ⟨⟨.Ico one_pos, ?_, ?_, ?_⟩, ?_⟩
    · ext i; fin_cases i <;> simp [Fin.snoc]
    · refine continuousOn_pi.mpr fun i ↦ ?_
      fin_cases i
      · exact (Real.continuous_sqrt.continuousOn).congr fun _ _ ↦ rfl
      · exact (Real.continuous_sqrt.neg.continuousOn).congr fun _ _ ↦ rfl
      · exact (continuous_neg.continuousOn).congr fun _ _ ↦ rfl
    · intro lam hlam
      have hsq : Real.sqrt lam ^ 2 = lam := Real.sq_sqrt hlam.1
      have hcube : Real.sqrt lam ^ 3 = lam * Real.sqrt lam := by
        rw [pow_succ, hsq, mul_comm]
      ext i; fin_cases i
      · simp only [admissibleSystem_apply, Fin.sum_univ_three, foldCeW1_apply, Fin.snoc,
          foldCeB1_apply, foldCeBc_apply, foldCeG_apply, foldCeH_apply, Pi.zero_apply]
        norm_num
        nlinarith [hsq, hcube]
      · simp only [admissibleSystem_apply, Fin.sum_univ_three, foldCeW1_apply, Fin.snoc,
          foldCeB1_apply, foldCeBc_apply, foldCeG_apply, foldCeH_apply, Pi.zero_apply]
        norm_num
        nlinarith [hsq, hcube]
      · simp only [admissibleSystem_apply, Fin.sum_univ_three, foldCeW1_apply, Fin.snoc,
          foldCeB1_apply, foldCeBc_apply, foldCeG_apply, foldCeH_apply, Pi.zero_apply]
        norm_num
        nlinarith [hsq, hcube]
    · refine (frequently_ne_zero_nhdsWithin_of_isBranchDomain (.Ico one_pos)
        (f := fun lam ↦ Fin.snoc (α := fun _ ↦ ℝ) (foldCeB1 lam) (foldCeBc lam))
        fun lam _ hne h0 ↦ hne ?_).mono fun _ h ↦ h
      simpa [Fin.snoc] using congrFun h0 (Fin.last 2)
  have hbc_der : deriv foldCeBc 0 = -1 := by simp [foldCeBc_def]
  refine ⟨hconn1, hconn2, hff,
    fun i j ↦ by fin_cases i <;> fin_cases j <;> simp,
    fun i j ↦ by fin_cases i <;> fin_cases j <;> simp,
    hdiff, fun lam ↦ by simp [foldCeG_apply], foldCeG_contDiff, foldCeH_contDiff,
    by rw [fderiv_foldCeG_fst, fderiv_foldCeH_fst]; norm_num,
    by rw [fderiv_foldCeH_fst]; norm_num,
    hb₁_bif, (contDiff_neg.of_le le_top).contDiffAt, ?_, ?_, ?_, ?_⟩
  · rw [foldCe_tailJac_zero, map_zero, LinearMap.ker_zero, finrank_top, Module.finrank_fin_fun]
  · rw [foldCe_tailJac_zero, hbc_der]
    intro ⟨u, hu⟩
    have h0 := congrFun hu 0
    simp [firstCol_apply, Matrix.outLaplacian_apply] at h0
  · intro v hv ⟨u, hu⟩
    rw [foldCe_tailJac_zero, hessianQuadH_foldCeW2 v] at hu
    have h0 := congrFun hu 0
    simp only [map_zero, LinearMap.zero_apply, Pi.zero_apply, Matrix.cons_val_zero] at h0
    have hv0 : v 0 = 0 := by nlinarith
    exact hv (by ext j; fin_cases j; exact hv0)
  · rintro ⟨D, b₂, hD_sub, hbr⟩
    obtain ⟨ε, hε, hD_form⟩ := hbr.1
    have hD_ico : D = Set.Ico 0 ε := by
      rcases hD_form with rfl | rfl | rfl
      · exfalso
        have hmem := hD_sub (show -(ε / 2) ∈ Set.Ioo (-ε) ε from ⟨by linarith, by linarith⟩)
        linarith [hmem.1]
      · rfl
      · exfalso
        have hmem := hD_sub (show -(ε / 2) ∈ Set.Ioc (-ε) 0 from ⟨by linarith, by linarith⟩)
        linarith [hmem.1]
    have hb₂_0 : b₂ 0 0 = 0 := by
      have h := congrFun hbr.2.1 (Fin.natAdd 3 (0 : Fin 1))
      dsimp only at h
      rw [joinVec_natAdd, Pi.zero_apply] at h
      exact h
    have hb₂_cont : ContinuousWithinAt (fun lam ↦ b₂ lam 0) D 0 := by
      have h := ((continuous_apply (Fin.natAdd 3 (0 : Fin 1))).comp_continuousOn hbr.2.2.1 0
        (by rw [hD_ico]; exact ⟨le_rfl, hε⟩))
      exact h.congr (fun lam _ ↦ (joinVec_natAdd (foldCeB1 lam) (foldCeBc lam) (b₂ lam) 0).symm)
        (joinVec_natAdd (foldCeB1 0) (foldCeBc 0) (b₂ 0) 0).symm
    have hev_small : ∀ᶠ lam in 𝓝[D] (0 : ℝ), |b₂ lam 0| < 1 / 2 := by
      have ht := hb₂_cont.tendsto
      rw [hb₂_0] at ht
      have hnhds : ∀ᶠ y : ℝ in 𝓝 (0 : ℝ), |y| < 1 / 2 :=
        Metric.eventually_nhds_iff.mpr
          ⟨1 / 2, by norm_num, fun y hy ↦ by rw [← sub_zero y, ← Real.dist_eq]; exact hy⟩
      exact ht.eventually hnhds
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev_small
    obtain ⟨δ₁, hδ₁, hδ₁_small⟩ := hev_small
    let lam : ℝ := min (min ε δ₁) (1 / 4) / 2
    have hlam_pos : 0 < lam := half_pos (lt_min (lt_min hε hδ₁) (by norm_num))
    have hlam_ε : lam < ε :=
      (half_lt_self (lt_min (lt_min hε hδ₁) (by norm_num))).trans_le
        ((min_le_left _ _).trans (min_le_left _ _))
    have hlam_δ₁ : lam < δ₁ :=
      (half_lt_self (lt_min (lt_min hε hδ₁) (by norm_num))).trans_le
        ((min_le_left _ _).trans (min_le_right _ _))
    have hlam_q : lam < 1 / 4 :=
      (half_lt_self (lt_min (lt_min hε hδ₁) (by norm_num))).trans_le (min_le_right _ _)
    have hlam_D : lam ∈ D := by rw [hD_ico]; exact ⟨hlam_pos.le, hlam_ε⟩
    have hy_small : |b₂ lam 0| < 1 / 2 :=
      hδ₁_small (by rw [Real.dist_eq, sub_zero, abs_of_pos hlam_pos]; exact hlam_δ₁) hlam_D
    have htail : tailSystem foldCeW2 foldCeG foldCeH (foldCeBc lam, b₂ lam, lam) = 0 :=
      ((admissibleSystem_coalesce_eq_zero_iff_of_isFFCN foldCeW1 hff foldCeG hdiff
        (foldCeB1 lam) (foldCeBc lam) (b₂ lam) lam).mp (hbr.2.2.2 lam hlam_D)).2
    have htail0 := congrFun htail 0
    simp only [tailSystem_apply, Fin.sum_univ_one, foldCeW2_apply, foldCeBc_apply, foldCeG_apply,
      foldCeH_apply, Pi.zero_apply] at htail0
    norm_num at htail0
    set y : ℝ := b₂ lam 0
    have hy_lo : -(1 / 2 : ℝ) < y := (abs_lt.mp hy_small).1
    have hy_hi : y < 1 / 2 := (abs_lt.mp hy_small).2
    have hpoly : 20 * lam * (1 - lam - lam ^ 2) + 10 * lam * y + 10 * y ^ 2 * (2 - y) = 0 := by
      linarith
    have ht1 : 10 * lam < 20 * lam * (1 - lam - lam ^ 2) := by nlinarith
    have ht2 : -(5 * lam) < 10 * lam * y := by nlinarith
    have ht3 : 0 ≤ 10 * y ^ 2 * (2 - y) := by nlinarith [sq_nonneg y]
    linarith

end CounterexamplePropExtBifBra

end Papers.arxiv_2311_13506
