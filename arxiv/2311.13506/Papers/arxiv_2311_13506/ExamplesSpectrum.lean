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
public import Papers.arxiv_2311_13506.Defs
public import Papers.arxiv_2311_13506.Spectrum

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Coalescence Network Motifs and Spectral Examples

Concrete two-cell and three-cell weighted coupled cell network motifs, their coalescences,
input-additive admissible ODE systems, origin Jacobians, and out-Laplacian eigenspace and
generalized eigenspace decompositions, proved under standard Lean axioms.

## Main declarations

- `fig1W1`, `fig1W2`, `fig1AllOnesW1`, `fig1AllOnesW2`: parametric two-cell motifs, their `3 × 3`
  coalescence, admissible ODE coordinate equations, all-ones origin Jacobians, characteristic
  polynomials, and non-inherited eigenvalue witness (`fig1AllOnes_eigenvalue_not_inherited`).
- `net6W1`, `net6W2`: three-cell triangle and feedforward motifs coalescing to network 6, with
  characteristic polynomials, eigenspaces, range membership, and semisimplicity of `3`.
- `fig3W1`, `fig3W2`: three-cell motifs sharing a simple eigenvalue `1` that loses semisimplicity
  upon coalescence, with explicit `maxGenEigenspace` at `1`.
- `fig4W1`, `fig4W2`: three-cell motifs where `1` stays semisimple while `2` increases Jordan
  degeneracy upon coalescence, with explicit `maxGenEigenspace` at `2`.
- `fig5W1`, `fig5W2`: identical three-cell motifs with multiple zero eigenvalue where range
  membership fails at `2` yet `2` stays semisimple because `2`-eigenvectors vanish at cell `2`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2311.13506v1`, Sections 2 and 3.1):
- `\label{Fig:coal_2-cell}` and Section 2 examples (L374–444, L508–537, L584–611): `fig1W1`,
  `fig1W2`, `coalesceMatrix_fig1`, `admissibleSystem_coalesceMatrix_fig1`, `fig1AllOnesW1`,
  `charpoly_jacobianMatrix_coalesceMatrix_fig1AllOnes`, `fig1AllOnes_eigenvalue_not_inherited`.
- `\label{Fig:coal_3-cell_net6}`, `\label{exam:net6}` (L903–1007): `net6W1`, `net6W2`,
  `eigenspace_coalesceMatrix_net6_three`, `isSemisimpleEigenvalue_coalesceMatrix_net6_three`.
- `\label{Fig:ex_gener_4}`, `\label{exam:ex_gener_4}` (L1015–1119): `fig3W1`, `fig3W2`,
  `not_isSemisimpleEigenvalue_coalesceMatrix_fig3_one`,
  `maxGenEigenspace_coalesceMatrix_fig3_one`.
- `\label{Fig:ex_gener_1}`, `\label{exam:ex_gener_1}` (L1126–1238): `fig4W1`, `fig4W2`,
  `maxGenEigenspace_fig4W2_two`, `maxGenEigenspace_coalesceMatrix_fig4_two`.
- `\label{Fig:ex_ma(0)>1}`, `\label{exam:ex_ma(0)>1}` (L1246–1345): `fig5W1`, `fig5W2`,
  `eigenspace_coalesceMatrix_fig5_zero`, `isSemisimpleEigenvalue_coalesceMatrix_fig5_two`.
-/

public section

namespace Papers.arxiv_2311_13506

open Matrix Polynomial

section Helpers

private lemma isConnectedNetwork_fin2 {W : Matrix (Fin 2) (Fin 2) ℝ}
    (h01 : W 0 1 ≠ 0 ∨ W 1 0 ≠ 0) : IsConnectedNetwork W := by
  have hadj : (couplingGraph W).Adj 0 1 := (couplingGraph_adj W 0 1).mpr ⟨by decide, h01⟩
  refine ⟨fun u v ↦ ?_⟩; fin_cases u <;> fin_cases v <;>
    [exact .refl _; exact hadj.reachable; exact hadj.symm.reachable; exact .refl _]
private lemma isConnectedNetwork_fin3_of_hub0 {W : Matrix (Fin 3) (Fin 3) ℝ}
    (h10 : W 1 0 ≠ 0) (h20 : W 2 0 ≠ 0) : IsConnectedNetwork W := by
  have h01 : (couplingGraph W).Adj 0 1 := (couplingGraph_adj W 0 1).mpr ⟨by decide, .inr h10⟩
  have h02 : (couplingGraph W).Adj 0 2 := (couplingGraph_adj W 0 2).mpr ⟨by decide, .inr h20⟩
  have hc (x : Fin 3) : (couplingGraph W).Reachable 0 x := by
    fin_cases x <;> [exact .refl _; exact h01.reachable; exact h02.reachable]
  exact ⟨fun u v ↦ (hc u).symm.trans (hc v)⟩
private lemma isConnectedNetwork_fin3_of_hub1 {W : Matrix (Fin 3) (Fin 3) ℝ}
    (h10 : W 1 0 ≠ 0) (h12 : W 1 2 ≠ 0) : IsConnectedNetwork W := by
  have h10' : (couplingGraph W).Adj 1 0 := (couplingGraph_adj W 1 0).mpr ⟨by decide, .inl h10⟩
  have h12' : (couplingGraph W).Adj 1 2 := (couplingGraph_adj W 1 2).mpr ⟨by decide, .inl h12⟩
  have hc (x : Fin 3) : (couplingGraph W).Reachable 1 x := by
    fin_cases x <;> [exact h10'.reachable; exact .refl _; exact h12'.reachable]
  exact ⟨fun u v ↦ (hc u).symm.trans (hc v)⟩

private lemma coalesceMatrix_fin3_eq {W₁ W₂ : Matrix (Fin 3) (Fin 3) ℝ}
    {M : Matrix (Fin 5) (Fin 5) ℝ}
    (h : ∀ r s : Fin 3 ⊕ Fin 2,
        coalesceMatrix W₁ W₂ (finSumFinEquiv r) (finSumFinEquiv s) =
          M (finSumFinEquiv r) (finSumFinEquiv s) := by
      have h30 : Fin.natAdd (2 + 1) (0 : Fin 2) = 3 := rfl
      have h31 : Fin.natAdd (2 + 1) (1 : Fin 2) = 4 := rfl
      rintro (i | i) (j | j) <;>
        simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
          coalesceMatrix_castAdd_castAdd, coalesceMatrix_castAdd_natAdd,
          coalesceMatrix_natAdd_castAdd, coalesceMatrix_natAdd_natAdd] <;>
        fin_cases i <;> fin_cases j <;> norm_num [Matrix.of_apply, h30, h31]) :
    coalesceMatrix W₁ W₂ = M := by
  ext r s; obtain ⟨r', rfl⟩ := finSumFinEquiv.surjective r
  obtain ⟨s', rfl⟩ := finSumFinEquiv.surjective s; exact h r' s'

private lemma outLaplacian_fin3_eq {W L : Matrix (Fin 3) (Fin 3) ℝ}
    (h : ∀ i j : Fin 3, (if i = j then W i 0 + W i 1 + W i 2 else 0) - W i j = L i j := by
      intro i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.of_apply]) :
    W.outLaplacian = L := by
  ext i j; rw [← h i j, outLaplacian_eq_valencyMatrix_sub]
  simp [Matrix.outWeight_def, Fin.sum_univ_three]

private lemma coalesceMatrix_fin3_outLaplacian_eq {W₁ W₂ : Matrix (Fin 3) (Fin 3) ℝ}
    (hff : IsFFCN W₂) {L₁ L₂ : Matrix (Fin 3) (Fin 3) ℝ} {L : Matrix (Fin 5) (Fin 5) ℝ}
    (hL₁ : W₁.outLaplacian = L₁) (hL₂ : W₂.outLaplacian = L₂)
    (hent : Matrix.fromBlocks L₁ 0
        (Matrix.of fun i j ↦ if j = Fin.last 2 then L₂ i.succ 0 else 0)
        (dropFirstSubmatrix L₂) =
      L.reindex finSumFinEquiv.symm finSumFinEquiv.symm := by
      ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> rfl) :
    (coalesceMatrix W₁ W₂).outLaplacian = L := by
  have hb := coalesceMatrix_outLaplacian_eq_fromBlocks W₁ hff; rw [hL₁, hL₂, hent] at hb
  exact (Matrix.reindexLinearEquiv ℝ ℝ finSumFinEquiv.symm finSumFinEquiv.symm).injective hb

private lemma charpoly_fin2 (M : Matrix (Fin 2) (Fin 2) ℝ) :
    M.charpoly = (X - C (M 0 0)) * (X - C (M 1 1)) - (-C (M 0 1)) * (-C (M 1 0)) := by
  rw [Matrix.charpoly, Matrix.det_fin_two]
  simp only [Matrix.charmatrix_apply_eq,
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (0 : Fin 2) ≠ 1),
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (1 : Fin 2) ≠ 0)]

private lemma charpoly_fin3 (M : Matrix (Fin 3) (Fin 3) ℝ) :
    M.charpoly =
      (X - C (M 0 0)) * ((X - C (M 1 1)) * (X - C (M 2 2)) - (-C (M 1 2)) * (-C (M 2 1))) -
      (-C (M 0 1)) * ((-C (M 1 0)) * (X - C (M 2 2)) - (-C (M 1 2)) * (-C (M 2 0))) +
      (-C (M 0 2)) * ((-C (M 1 0)) * (-C (M 2 1)) - (X - C (M 1 1)) * (-C (M 2 0))) := by
  rw [Matrix.charpoly, Matrix.det_fin_three]
  simp only [Matrix.charmatrix_apply_eq,
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (0 : Fin 3) ≠ 1),
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (0 : Fin 3) ≠ 2),
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (1 : Fin 3) ≠ 0),
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (1 : Fin 3) ≠ 2),
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (2 : Fin 3) ≠ 0),
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (2 : Fin 3) ≠ 1)]; ring

private lemma mulVec_fin2_apply (A : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ) (i : Fin 2) :
    (A *ᵥ v) i = A i 0 * v 0 + A i 1 * v 1 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
private lemma mulVec_fin3_apply (A : Matrix (Fin 3) (Fin 3) ℝ) (v : Fin 3 → ℝ) (i : Fin 3) :
    (A *ᵥ v) i = A i 0 * v 0 + A i 1 * v 1 + A i 2 * v 2 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
private lemma mulVec_fin5_apply (A : Matrix (Fin 5) (Fin 5) ℝ) (v : Fin 5 → ℝ) (i : Fin 5) :
    (A *ᵥ v) i = A i 0 * v 0 + A i 1 * v 1 + A i 2 * v 2 + A i 3 * v 3 + A i 4 * v 4 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five]

private lemma mulVec_eq_smul_fin3 {A : Matrix (Fin 3) (Fin 3) ℝ} {v : Fin 3 → ℝ} {μ : ℝ}
    (h : ∀ i : Fin 3, A i 0 * v 0 + A i 1 * v 1 + A i 2 * v 2 = μ * v i := by
      intro i; fin_cases i <;> norm_num [Matrix.of_apply]) : A *ᵥ v = μ • v := by
  ext i; rw [mulVec_fin3_apply, Pi.smul_apply, smul_eq_mul]; exact h i
private lemma mulVec_eq_smul_fin5 {A : Matrix (Fin 5) (Fin 5) ℝ} {v : Fin 5 → ℝ} {μ : ℝ}
    (h : ∀ i : Fin 5, A i 0 * v 0 + A i 1 * v 1 + A i 2 * v 2 + A i 3 * v 3 + A i 4 * v 4 =
        μ * v i := by intro i; fin_cases i <;> norm_num [Matrix.of_apply]) : A *ᵥ v = μ • v := by
  ext i; rw [mulVec_fin5_apply, Pi.smul_apply, smul_eq_mul]; exact h i
private lemma mulVec_sub_smul_eq_fin3 {A : Matrix (Fin 3) (Fin 3) ℝ} {v w : Fin 3 → ℝ} {μ : ℝ}
    (h : ∀ i : Fin 3, A i 0 * v 0 + A i 1 * v 1 + A i 2 * v 2 - μ * v i = w i := by
      intro i; fin_cases i <;> norm_num [Matrix.of_apply]) : A *ᵥ v - μ • v = w := by
  ext i; rw [Pi.sub_apply, mulVec_fin3_apply, Pi.smul_apply, smul_eq_mul]; exact h i
private lemma mulVec_sub_smul_eq_fin5 {A : Matrix (Fin 5) (Fin 5) ℝ} {v w : Fin 5 → ℝ} {μ : ℝ}
    (h : ∀ i : Fin 5, A i 0 * v 0 + A i 1 * v 1 + A i 2 * v 2 + A i 3 * v 3 + A i 4 * v 4 -
        μ * v i = w i := by intro i; fin_cases i <;> norm_num [Matrix.of_apply]) :
    A *ᵥ v - μ • v = w := by
  ext i; rw [Pi.sub_apply, mulVec_fin5_apply, Pi.smul_apply, smul_eq_mul]; exact h i

private lemma rootMultiplicity_eq_of_mul_pow {μ : ℝ} {k : ℕ} {p q : ℝ[X]}
    (hp : p = q * (X - C μ) ^ k) (hq : q.eval μ ≠ 0 := by norm_num) :
    p.rootMultiplicity μ = k := by
  have hq0 : q ≠ 0 := fun h ↦ hq (by simp [h])
  rw [hp, Polynomial.rootMultiplicity_mul_X_sub_C_pow hq0,
    Polynomial.rootMultiplicity_eq_zero hq, zero_add]

private lemma maxGenEigenspace_eq_span_range {n k : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {μ : ℝ}
    {b : Fin k → Fin n → ℝ} (hli : LinearIndependent ℝ b)
    (hgen : ∀ i : Fin k, ∃ m : ℕ, b i ∈ LinearMap.ker ((A.toLin' - μ • 1) ^ m))
    (hmult : A.charpoly.rootMultiplicity μ = k) :
    Module.End.maxGenEigenspace A.toLin' μ = Submodule.span ℝ (Set.range b) := by
  have hle : Submodule.span ℝ (Set.range b) ≤ Module.End.maxGenEigenspace A.toLin' μ := by
    rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩
    exact (Module.End.mem_maxGenEigenspace A.toLin' μ (b i)).mpr (hgen i)
  refine (Submodule.eq_of_le_of_finrank_eq hle ?_).symm
  rw [finrank_span_eq_card hli, Fintype.card_fin, LinearMap.finrank_maxGenEigenspace_eq,
    Matrix.charpoly_toLin', hmult]

private lemma eigenspace_eq_span_range_of_rootMultiplicity {n k : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {μ : ℝ} {b : Fin k → Fin n → ℝ}
    (hli : LinearIndependent ℝ b) (heig : ∀ i : Fin k, A *ᵥ b i = μ • b i)
    (hmult : A.charpoly.rootMultiplicity μ = k) :
    Module.End.eigenspace A.toLin' μ = Submodule.span ℝ (Set.range b) ∧
      IsSemisimpleEigenvalue A μ := by
  have hle₁ : Submodule.span ℝ (Set.range b) ≤ Module.End.eigenspace A.toLin' μ := by
    rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; exact Module.End.mem_eigenspace_iff.mpr (heig i)
  have hmax : Module.End.maxGenEigenspace A.toLin' μ = Submodule.span ℝ (Set.range b) :=
    maxGenEigenspace_eq_span_range hli
      (fun i ↦ ⟨1, by simp [LinearMap.mem_ker, LinearMap.sub_apply, heig i]⟩) hmult
  have heq : Module.End.eigenspace A.toLin' μ = Submodule.span ℝ (Set.range b) :=
    le_antisymm (hmax ▸ Module.End.eigenspace_le_maxGenEigenspace) hle₁
  exact ⟨heq, by rw [isSemisimpleEigenvalue_iff, hmax, heq]⟩

private lemma set_range_fin1 {α : Type*} (v : α) : Set.range ![v] = {v} := by ext; simp
private lemma set_range_fin2 {α : Type*} (v₁ v₂ : α) : Set.range ![v₁, v₂] = {v₁, v₂} := by
  ext; simp [or_comm]
private lemma set_range_fin3 {α : Type*} (v₁ v₂ v₃ : α) :
    Set.range ![v₁, v₂, v₃] = {v₁, v₂, v₃} := by
  ext x; refine ⟨by rintro ⟨i, rfl⟩; fin_cases i <;> simp, ?_⟩
  rintro (rfl | rfl | rfl) <;> [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩; exact ⟨2, rfl⟩]

private lemma linearIndependent_fin1 {n : ℕ} (v : Fin n → ℝ) (i : Fin n)
    (hv : v i ≠ 0 := by norm_num) : LinearIndependent ℝ ![v] := by
  rw [Fintype.linearIndependent_iff]; intro c hc j; have hi := congrFun hc i
  simp only [Fin.sum_univ_one, Matrix.cons_val_zero, Pi.smul_apply, smul_eq_mul,
    Pi.zero_apply, mul_eq_zero] at hi; fin_cases j; exact hi.resolve_right hv

private lemma linearIndependent_fin2_of_det {n : ℕ} {v₁ v₂ : Fin n → ℝ} (i₁ i₂ : Fin n)
    (hdet : v₁ i₁ * v₂ i₂ - v₁ i₂ * v₂ i₁ ≠ 0 := by norm_num) :
    LinearIndependent ℝ ![v₁, v₂] := by
  rw [Fintype.linearIndependent_iff]; intro c hc j
  have evalAt (i : Fin n) : c 0 * v₁ i + c 1 * v₂ i = 0 := by
    have := congrFun hc i; simp only [Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
    exact this
  have hc0 : c 0 * (v₁ i₁ * v₂ i₂ - v₁ i₂ * v₂ i₁) = 0 := by
    linear_combination v₂ i₂ * evalAt i₁ - v₂ i₁ * evalAt i₂
  have hc1 : c 1 * (v₁ i₁ * v₂ i₂ - v₁ i₂ * v₂ i₁) = 0 := by
    linear_combination -v₁ i₂ * evalAt i₁ + v₁ i₁ * evalAt i₂
  fin_cases j <;>
    [exact (mul_eq_zero.mp hc0).resolve_right hdet; exact (mul_eq_zero.mp hc1).resolve_right hdet]

private lemma linearIndependent_fin3_of_tri {n : ℕ} {v₁ v₂ v₃ : Fin n → ℝ} (i₁ i₂ i₃ : Fin n)
    (h11 : v₁ i₁ ≠ 0 := by norm_num) (h21 : v₂ i₁ = 0 := by norm_num)
    (h31 : v₃ i₁ = 0 := by norm_num) (h22 : v₂ i₂ ≠ 0 := by norm_num)
    (h32 : v₃ i₂ = 0 := by norm_num) (h33 : v₃ i₃ ≠ 0 := by norm_num) :
    LinearIndependent ℝ ![v₁, v₂, v₃] := by
  rw [Fintype.linearIndependent_iff]; intro c hc j
  have evalAt (i : Fin n) : c 0 * v₁ i + c 1 * v₂ i + c 2 * v₃ i = 0 := by
    have := congrFun hc i
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Pi.zero_apply] at this; exact this
  have hc0 : c 0 = 0 := (mul_eq_zero.mp (by
    linear_combination evalAt i₁ - c 1 * h21 - c 2 * h31 : c 0 * v₁ i₁ = 0)).resolve_right h11
  have hc1 : c 1 = 0 := (mul_eq_zero.mp (by
    linear_combination evalAt i₂ - v₁ i₂ * hc0 - c 2 * h32 : c 1 * v₂ i₂ = 0)).resolve_right h22
  have hc2 : c 2 = 0 := (mul_eq_zero.mp (by
    linear_combination evalAt i₃ - v₁ i₃ * hc0 - v₂ i₃ * hc1 : c 2 * v₃ i₃ = 0)).resolve_right h33
  fin_cases j <;> assumption

private lemma eigenspace_fin3_singleton {A L : Matrix (Fin 3) (Fin 3) ℝ} {μ : ℝ} {p q : ℝ[X]}
    (hL : A = L) (hcp : A.charpoly = p) (v : Fin 3 → ℝ) (i : Fin 3)
    (hfac : p = q * (X - C μ) ^ 1 := by simp only [pow_one, map_zero, map_one, map_ofNat] <;> ring)
    (heig : L *ᵥ v = μ • v := by exact mulVec_eq_smul_fin3)
    (hq : q.eval μ ≠ 0 := by norm_num) (hv : v i ≠ 0 := by norm_num) :
    Module.End.eigenspace A.toLin' μ = Submodule.span ℝ {v} ∧ IsSemisimpleEigenvalue A μ := by
  rw [← set_range_fin1]
  exact eigenspace_eq_span_range_of_rootMultiplicity (linearIndependent_fin1 v i hv)
    (fun j ↦ by fin_cases j; exact hL ▸ heig)
    (rootMultiplicity_eq_of_mul_pow (hcp.trans hfac) hq)

private lemma eigenspace_fin5_singleton {A L : Matrix (Fin 5) (Fin 5) ℝ} {μ : ℝ} {p q : ℝ[X]}
    (hL : A = L) (hcp : A.charpoly = p) (v : Fin 5 → ℝ) (i : Fin 5)
    (hfac : p = q * (X - C μ) ^ 1 := by simp only [pow_one, map_zero, map_one, map_ofNat] <;> ring)
    (heig : L *ᵥ v = μ • v := by exact mulVec_eq_smul_fin5)
    (hq : q.eval μ ≠ 0 := by norm_num) (hv : v i ≠ 0 := by norm_num) :
    Module.End.eigenspace A.toLin' μ = Submodule.span ℝ {v} ∧ IsSemisimpleEigenvalue A μ := by
  rw [← set_range_fin1]
  exact eigenspace_eq_span_range_of_rootMultiplicity (linearIndependent_fin1 v i hv)
    (fun j ↦ by fin_cases j; exact hL ▸ heig)
    (rootMultiplicity_eq_of_mul_pow (hcp.trans hfac) hq)

private lemma mem_ker_sub_smul_one {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {μ : ℝ}
    {v : Fin n → ℝ} (h1 : A *ᵥ v - μ • v = 0) : v ∈ LinearMap.ker ((A.toLin' - μ • 1) ^ 1) := by
  rw [LinearMap.mem_ker, pow_one]; exact h1
private lemma mem_ker_sub_smul_sq {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {μ : ℝ}
    {v w : Fin n → ℝ} (h1 : A *ᵥ v - μ • v = w) (h2 : A *ᵥ w - μ • w = 0) :
    v ∈ LinearMap.ker ((A.toLin' - μ • 1) ^ 2) := by
  rw [LinearMap.mem_ker, sq]; change (A.toLin' - μ • 1) (A *ᵥ v - μ • v) = 0; rw [h1]; exact h2
private lemma mem_ker_sub_smul_cube {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {μ : ℝ}
    {u v w : Fin n → ℝ} (h1 : A *ᵥ u - μ • u = v) (h2 : A *ᵥ v - μ • v = w)
    (h3 : A *ᵥ w - μ • w = 0) : u ∈ LinearMap.ker ((A.toLin' - μ • 1) ^ 3) := by
  rw [LinearMap.mem_ker, show (3 : ℕ) = 1 + 2 from rfl, pow_add, pow_one, sq]
  change (A.toLin' - μ • 1) ((A.toLin' - μ • 1) (A *ᵥ u - μ • u)) = 0
  rw [h1]; change (A.toLin' - μ • 1) (A *ᵥ v - μ • v) = 0; rw [h2]; exact h3

end Helpers

/-! ### Two-cell parametric motifs and all-ones origin Jacobians -/

section Fig1

/-- First general parametric two-cell weighted network motif `W_{N₁}` on cells `1` and `2`. -/
def fig1W1 (w₁₁ w₁₂ w₂₁ w₂₂ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![w₁₁, w₁₂], ![w₂₁, w₂₂]]
theorem fig1W1_def (w₁₁ w₁₂ w₂₁ w₂₂ : ℝ) :
    fig1W1 w₁₁ w₁₂ w₂₁ w₂₂ = Matrix.of ![![w₁₁, w₁₂], ![w₂₁, w₂₂]] := by rfl
@[simp] theorem fig1W1_apply (w₁₁ w₁₂ w₂₁ w₂₂ : ℝ) (i j : Fin 2) :
    fig1W1 w₁₁ w₁₂ w₂₁ w₂₂ i j = (![![w₁₁, w₁₂], ![w₂₁, w₂₂]] : Fin 2 → Fin 2 → ℝ) i j := by rfl

/-- Second general parametric two-cell weighted network motif `W_{N₂}` on cells `3` and `4`. -/
def fig1W2 (w₃₃ w₃₄ w₄₃ w₄₄ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![w₃₃, w₃₄], ![w₄₃, w₄₄]]
theorem fig1W2_def (w₃₃ w₃₄ w₄₃ w₄₄ : ℝ) :
    fig1W2 w₃₃ w₃₄ w₄₃ w₄₄ = Matrix.of ![![w₃₃, w₃₄], ![w₄₃, w₄₄]] := by rfl
@[simp] theorem fig1W2_apply (w₃₃ w₃₄ w₄₃ w₄₄ : ℝ) (i j : Fin 2) :
    fig1W2 w₃₃ w₃₄ w₄₃ w₄₄ i j = (![![w₃₃, w₃₄], ![w₄₃, w₄₄]] : Fin 2 → Fin 2 → ℝ) i j := by rfl

/-- Coalescing `fig1W1` and `fig1W2` gives the `3 × 3` adjacency matrix with loop `w₂₂ + w₃₃`. -/
theorem coalesceMatrix_fig1 (w₁₁ w₁₂ w₂₁ w₂₂ w₃₃ w₃₄ w₄₃ w₄₄ : ℝ) :
    coalesceMatrix (fig1W1 w₁₁ w₁₂ w₂₁ w₂₂) (fig1W2 w₃₃ w₃₄ w₄₃ w₄₄) =
      Matrix.of ![![w₁₁, w₁₂, 0], ![w₂₁, w₂₂ + w₃₃, w₃₄], ![0, w₄₃, w₄₄]] := by
  have h20 : Fin.natAdd (1 + 1) (0 : Fin 1) = 2 := rfl
  ext r s
  obtain ⟨i | i, rfl⟩ := finSumFinEquiv.surjective r <;>
    obtain ⟨j | j, rfl⟩ := finSumFinEquiv.surjective s
  · simp only [finSumFinEquiv_apply_left, coalesceMatrix_castAdd_castAdd]
    fin_cases i <;> fin_cases j <;> simp
  · simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, coalesceMatrix_castAdd_natAdd]
    fin_cases j; fin_cases i <;> simp [h20]
  · simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, coalesceMatrix_natAdd_castAdd]
    fin_cases i; fin_cases j <;> simp [h20]
  · simp only [finSumFinEquiv_apply_right, coalesceMatrix_natAdd_natAdd]
    fin_cases i; fin_cases j; simp [h20]

/-- Explicit input-additive ODE equations for `admissibleSystem` on `fig1W1`. -/
theorem admissibleSystem_fig1W1 (w₁₁ w₁₂ w₂₁ w₂₂ : ℝ)
    (g : ℝ × ℝ → ℝ) (h : ℝ × ℝ × ℝ → ℝ) (x : Fin 2 → ℝ) (lam : ℝ) :
    admissibleSystem (fig1W1 w₁₁ w₁₂ w₂₁ w₂₂) g h (x, lam) =
      ![g (x 0, lam) + w₁₁ * h (x 0, x 0, lam) + w₁₂ * h (x 0, x 1, lam),
        g (x 1, lam) + w₂₁ * h (x 1, x 0, lam) + w₂₂ * h (x 1, x 1, lam)] := by
  ext i; fin_cases i <;> simp [admissibleSystem_apply, Fin.sum_univ_two, add_assoc]

/-- Explicit input-additive ODE equations for `admissibleSystem` on `fig1W2`. -/
theorem admissibleSystem_fig1W2 (w₃₃ w₃₄ w₄₃ w₄₄ : ℝ)
    (g : ℝ × ℝ → ℝ) (h : ℝ × ℝ × ℝ → ℝ) (x : Fin 2 → ℝ) (lam : ℝ) :
    admissibleSystem (fig1W2 w₃₃ w₃₄ w₄₃ w₄₄) g h (x, lam) =
      ![g (x 0, lam) + w₃₃ * h (x 0, x 0, lam) + w₃₄ * h (x 0, x 1, lam),
        g (x 1, lam) + w₄₃ * h (x 1, x 0, lam) + w₄₄ * h (x 1, x 1, lam)] := by
  ext i; fin_cases i <;> simp [admissibleSystem_apply, Fin.sum_univ_two, add_assoc]

/-- Explicit input-additive ODE equations for `admissibleSystem` on `coalesceMatrix` of
`fig1W1` and `fig1W2`. -/
theorem admissibleSystem_coalesceMatrix_fig1 (w₁₁ w₁₂ w₂₁ w₂₂ w₃₃ w₃₄ w₄₃ w₄₄ : ℝ)
    (g : ℝ × ℝ → ℝ) (h : ℝ × ℝ × ℝ → ℝ) (x : Fin 3 → ℝ) (lam : ℝ) :
    admissibleSystem (coalesceMatrix (fig1W1 w₁₁ w₁₂ w₂₁ w₂₂) (fig1W2 w₃₃ w₃₄ w₄₃ w₄₄))
        g h (x, lam) =
      ![g (x 0, lam) + w₁₁ * h (x 0, x 0, lam) + w₁₂ * h (x 0, x 1, lam),
        g (x 1, lam) + w₂₁ * h (x 1, x 0, lam) + (w₂₂ + w₃₃) * h (x 1, x 1, lam) +
          w₃₄ * h (x 1, x 2, lam),
        g (x 2, lam) + w₄₃ * h (x 2, x 1, lam) + w₄₄ * h (x 2, x 2, lam)] := by
  rw [coalesceMatrix_fig1]; ext i
  fin_cases i <;> simp [admissibleSystem_apply, Fin.sum_univ_three] <;> ring

/-- All-ones specialization `fig1W1 1 1 1 1` of the first two-cell motif. -/
def fig1AllOnesW1 : Matrix (Fin 2) (Fin 2) ℝ := fig1W1 1 1 1 1
theorem fig1AllOnesW1_def : fig1AllOnesW1 = fig1W1 1 1 1 1 := by rfl
@[simp] theorem fig1AllOnesW1_apply (i j : Fin 2) : fig1AllOnesW1 i j = 1 := by
  fin_cases i <;> fin_cases j <;> rfl

/-- All-ones specialization `fig1W2 1 1 1 1` of the second two-cell motif. -/
def fig1AllOnesW2 : Matrix (Fin 2) (Fin 2) ℝ := fig1W2 1 1 1 1
theorem fig1AllOnesW2_def : fig1AllOnesW2 = fig1W2 1 1 1 1 := by rfl
@[simp] theorem fig1AllOnesW2_apply (i j : Fin 2) : fig1AllOnesW2 i j = 1 := by
  fin_cases i <;> fin_cases j <;> rfl

theorem fig1AllOnesW2_eq_fig1AllOnesW1 : fig1AllOnesW2 = fig1AllOnesW1 := by rfl
theorem isConnectedNetwork_fig1AllOnesW1 : IsConnectedNetwork fig1AllOnesW1 :=
  isConnectedNetwork_fin2 (.inl (by simp))
theorem isConnectedNetwork_fig1AllOnesW2 : IsConnectedNetwork fig1AllOnesW2 :=
  isConnectedNetwork_fin2 (.inl (by simp))
theorem isConnectedNetwork_coalesceMatrix_fig1AllOnes :
    IsConnectedNetwork (coalesceMatrix fig1AllOnesW1 fig1AllOnesW2) :=
  isConnectedNetwork_coalesceMatrix isConnectedNetwork_fig1AllOnesW1
    isConnectedNetwork_fig1AllOnesW2

/-- Origin Jacobian matrix of `fig1AllOnesW1`. -/
theorem jacobianMatrix_fig1AllOnesW1 (g₀ h₁ h₂ : ℝ) :
    g₀ • (1 : Matrix (Fin 2) (Fin 2) ℝ) + h₁ • valencyMatrix fig1AllOnesW1 +
        h₂ • fig1AllOnesW1 =
      Matrix.of ![![g₀ + 2 * h₁ + h₂, h₂], ![h₂, g₀ + 2 * h₁ + h₂]] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.outWeight_def] <;> ring

/-- Origin Jacobian matrix of `fig1AllOnesW2`, matching `fig1AllOnesW1`. -/
theorem jacobianMatrix_fig1AllOnesW2 (g₀ h₁ h₂ : ℝ) :
    g₀ • (1 : Matrix (Fin 2) (Fin 2) ℝ) + h₁ • valencyMatrix fig1AllOnesW2 +
        h₂ • fig1AllOnesW2 =
      Matrix.of ![![g₀ + 2 * h₁ + h₂, h₂], ![h₂, g₀ + 2 * h₁ + h₂]] := by
  rw [fig1AllOnesW2_eq_fig1AllOnesW1]; exact jacobianMatrix_fig1AllOnesW1 g₀ h₁ h₂

/-- Origin Jacobian matrix of `coalesceMatrix fig1AllOnesW1 fig1AllOnesW2`. -/
theorem jacobianMatrix_coalesceMatrix_fig1AllOnes (g₀ h₁ h₂ : ℝ) :
    g₀ • (1 : Matrix (Fin 3) (Fin 3) ℝ) +
        h₁ • valencyMatrix (coalesceMatrix fig1AllOnesW1 fig1AllOnesW2) +
        h₂ • coalesceMatrix fig1AllOnesW1 fig1AllOnesW2 =
      Matrix.of ![![g₀ + 2 * h₁ + h₂, h₂, 0], ![h₂, g₀ + 4 * h₁ + 2 * h₂, h₂],
        ![0, h₂, g₀ + 2 * h₁ + h₂]] := by
  rw [fig1AllOnesW1_def, fig1AllOnesW2_def, coalesceMatrix_fig1]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.outWeight_def, Fin.sum_univ_three] <;> ring

/-- Characteristic polynomial of the origin Jacobian matrix of `fig1AllOnesW1`. -/
theorem charpoly_jacobianMatrix_fig1AllOnesW1 (g₀ h₁ h₂ : ℝ) :
    (g₀ • (1 : Matrix (Fin 2) (Fin 2) ℝ) + h₁ • valencyMatrix fig1AllOnesW1 +
        h₂ • fig1AllOnesW1).charpoly =
      (X - C (g₀ + 2 * h₁)) * (X - C (g₀ + 2 * h₁ + 2 * h₂)) := by
  rw [jacobianMatrix_fig1AllOnesW1, charpoly_fin2]
  dsimp; simp only [map_add, map_mul, map_ofNat]; ring

/-- Characteristic polynomial of the origin Jacobian matrix of
`coalesceMatrix fig1AllOnesW1 fig1AllOnesW2` factored into its three real linear factors. -/
theorem charpoly_jacobianMatrix_coalesceMatrix_fig1AllOnes (g₀ h₁ h₂ : ℝ) :
    (g₀ • (1 : Matrix (Fin 3) (Fin 3) ℝ) +
        h₁ • valencyMatrix (coalesceMatrix fig1AllOnesW1 fig1AllOnesW2) +
        h₂ • coalesceMatrix fig1AllOnesW1 fig1AllOnesW2).charpoly =
      (X - C (g₀ + 2 * h₁ + h₂)) *
        (X - C ((2 * g₀ + 6 * h₁ + 3 * h₂ +
          Real.sqrt (4 * h₁ ^ 2 + 4 * h₁ * h₂ + 9 * h₂ ^ 2)) / 2)) *
        (X - C ((2 * g₀ + 6 * h₁ + 3 * h₂ -
          Real.sqrt (4 * h₁ ^ 2 + 4 * h₁ * h₂ + 9 * h₂ ^ 2)) / 2)) := by
  have hvieta (r₁ r₂ : ℝ) :
      (X - C r₁) * (X - C r₂) = X ^ 2 - C (r₁ + r₂) * X + C (r₁ * r₂) := by
    simp only [map_add, map_mul]; ring
  let b := 2 * g₀ + 6 * h₁ + 3 * h₂
  let d := 4 * h₁ ^ 2 + 4 * h₁ * h₂ + 9 * h₂ ^ 2
  have hd : 0 ≤ d := by
    rw [show d = (2 * h₁ + h₂) ^ 2 + 8 * h₂ ^ 2 by dsimp [d]; ring]; positivity
  have hsum : (b + Real.sqrt d) / 2 + (b - Real.sqrt d) / 2 = b := by ring
  have hprod : (b + Real.sqrt d) / 2 * ((b - Real.sqrt d) / 2) =
      g₀ ^ 2 + 6 * g₀ * h₁ + 3 * g₀ * h₂ + 8 * h₁ ^ 2 + 8 * h₁ * h₂ := by
    have hsq : Real.sqrt d ^ 2 = d := Real.sq_sqrt hd
    dsimp [b, d]; linear_combination -hsq / 4
  have hquad : (X - C ((b + Real.sqrt d) / 2)) * (X - C ((b - Real.sqrt d) / 2)) =
      X ^ 2 - C b * X + C (g₀ ^ 2 + 6 * g₀ * h₁ + 3 * g₀ * h₂ + 8 * h₁ ^ 2 + 8 * h₁ * h₂) := by
    rw [hvieta, hsum, hprod]
  rw [jacobianMatrix_coalesceMatrix_fig1AllOnes, charpoly_fin3, mul_assoc, hquad]
  dsimp [b]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, map_zero, map_add, map_mul, map_pow, map_ofNat]
  ring

/-- Explicit parameter choice (`g₀ = -2`, `h₁ = 1`, `h₂ = 1`) where `0` is an eigenvalue of
`J_{N₁} = J_{N₂}` while neither eigenvalue of `J_{N₁}` is an eigenvalue of `J_{N₁ ∘ N₂}`. -/
theorem fig1AllOnes_eigenvalue_not_inherited :
    let J₁ := (-2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
      (1 : ℝ) • valencyMatrix fig1AllOnesW1 + (1 : ℝ) • fig1AllOnesW1
    let J₂ := (-2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
      (1 : ℝ) • valencyMatrix fig1AllOnesW2 + (1 : ℝ) • fig1AllOnesW2
    let JN := (-2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) +
      (1 : ℝ) • valencyMatrix (coalesceMatrix fig1AllOnesW1 fig1AllOnesW2) +
      (1 : ℝ) • coalesceMatrix fig1AllOnesW1 fig1AllOnesW2
    J₁.charpoly.IsRoot 0 ∧ J₂.charpoly.IsRoot 0 ∧ ¬ JN.charpoly.IsRoot 0 ∧
      ∀ μ : ℝ, J₁.charpoly.IsRoot μ → ¬ JN.charpoly.IsRoot μ := by
  intro J₁ J₂ JN
  have hJ1 : J₁.charpoly = X * (X - 2) := by
    dsimp [J₁]; rw [charpoly_jacobianMatrix_fig1AllOnesW1]; norm_num [map_ofNat]
  have hJ2 : J₂.charpoly = X * (X - 2) := by
    dsimp [J₂]; rw [fig1AllOnesW2_eq_fig1AllOnesW1]; exact hJ1
  have hJN : JN.charpoly = (X - 1) * (X ^ 2 - 5 * X + 2) := by
    dsimp [JN]; rw [jacobianMatrix_coalesceMatrix_fig1AllOnes, charpoly_fin3]
    norm_num [Matrix.of_apply, map_ofNat]; ring
  rw [hJ1, hJ2, hJN]
  refine ⟨by simp, by simp, by norm_num [Polynomial.IsRoot.def], fun μ hμ hμN ↦ ?_⟩
  simp only [Polynomial.IsRoot.def, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_ofNat, mul_eq_zero] at hμ
  rcases hμ with rfl | hμ2
  · norm_num [Polynomial.IsRoot.def] at hμN
  · obtain rfl : μ = 2 := by linarith
    norm_num [Polynomial.IsRoot.def] at hμN

end Fig1

/-! ### Bidirectional triangle and feedforward motif (`net6W1`, `net6W2`) -/

section Net6

/-- Three-cell bidirectional all-to-all triangle motif without self-loops. -/
def net6W1 : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![0, 1, 1], ![1, 0, 1], ![1, 1, 0]]
theorem net6W1_def : net6W1 = Matrix.of ![![0, 1, 1], ![1, 0, 1], ![1, 1, 0]] := by rfl
@[simp] theorem net6W1_apply (i j : Fin 3) :
    net6W1 i j = (![![0, 1, 1], ![1, 0, 1], ![1, 1, 0]] : Fin 3 → Fin 3 → ℝ) i j := by rfl

/-- Three-cell feedforward motif (`0 → 1`, `0 → 2`, `1 ↔ 2` of weight `1`). -/
def net6W2 : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![0, 0, 0], ![1, 0, 1], ![1, 1, 0]]
theorem net6W2_def : net6W2 = Matrix.of ![![0, 0, 0], ![1, 0, 1], ![1, 1, 0]] := by rfl
@[simp] theorem net6W2_apply (i j : Fin 3) :
    net6W2 i j = (![![0, 0, 0], ![1, 0, 1], ![1, 1, 0]] : Fin 3 → Fin 3 → ℝ) i j := by rfl

theorem isConnectedNetwork_net6W1 : IsConnectedNetwork net6W1 :=
  isConnectedNetwork_fin3_of_hub0 (by simp) (by simp)
theorem isConnectedNetwork_net6W2 : IsConnectedNetwork net6W2 :=
  isConnectedNetwork_fin3_of_hub0 (by simp) (by simp)
theorem isConnectedNetwork_coalesceMatrix_net6 :
    IsConnectedNetwork (coalesceMatrix net6W1 net6W2) :=
  isConnectedNetwork_coalesceMatrix isConnectedNetwork_net6W1 isConnectedNetwork_net6W2
theorem isFFCN_net6W2 : IsFFCN net6W2 := by intro j; fin_cases j <;> rfl

/-- Five-cell weighted adjacency matrix of `coalesceMatrix net6W1 net6W2`. -/
theorem coalesceMatrix_net6 :
    coalesceMatrix net6W1 net6W2 =
      Matrix.of ![![0, 1, 1, 0, 0], ![1, 0, 1, 0, 0], ![1, 1, 0, 0, 0],
        ![0, 0, 1, 0, 1], ![0, 0, 1, 1, 0]] := by
  rw [net6W1_def, net6W2_def]; exact coalesceMatrix_fin3_eq

theorem net6W1_outLaplacian :
    net6W1.outLaplacian = Matrix.of ![![2, -1, -1], ![-1, 2, -1], ![-1, -1, 2]] := by
  rw [net6W1_def]; exact outLaplacian_fin3_eq
theorem net6W2_outLaplacian :
    net6W2.outLaplacian = Matrix.of ![![0, 0, 0], ![-1, 2, -1], ![-1, -1, 2]] := by
  rw [net6W2_def]; exact outLaplacian_fin3_eq
theorem dropFirstSubmatrix_net6W2_outLaplacian :
    dropFirstSubmatrix net6W2.outLaplacian = Matrix.of ![![2, -1], ![-1, 2]] := by
  rw [net6W2_outLaplacian]; ext i j; fin_cases i <;> fin_cases j <;> rfl
theorem firstCol_net6W2_outLaplacian : firstCol net6W2.outLaplacian = ![-1, -1] := by
  rw [net6W2_outLaplacian]; ext i; fin_cases i <;> rfl
theorem coalesceMatrix_net6_outLaplacian :
    (coalesceMatrix net6W1 net6W2).outLaplacian =
      Matrix.of ![![2, -1, -1, 0, 0], ![-1, 2, -1, 0, 0], ![-1, -1, 2, 0, 0],
        ![0, 0, -1, 2, -1], ![0, 0, -1, -1, 2]] :=
  coalesceMatrix_fin3_outLaplacian_eq isFFCN_net6W2 net6W1_outLaplacian net6W2_outLaplacian

theorem charpoly_net6W1_outLaplacian : net6W1.outLaplacian.charpoly = X * (X - 3) ^ 2 := by
  rw [net6W1_outLaplacian, charpoly_fin3]; norm_num [Matrix.of_apply, map_ofNat]; ring
theorem charpoly_net6W2_outLaplacian : net6W2.outLaplacian.charpoly = X * (X - 1) * (X - 3) := by
  rw [net6W2_outLaplacian, charpoly_fin3]; norm_num [Matrix.of_apply, map_ofNat]; ring
theorem charpoly_coalesceMatrix_net6_outLaplacian :
    (coalesceMatrix net6W1 net6W2).outLaplacian.charpoly = X * (X - 1) * (X - 3) ^ 3 := by
  apply mul_left_cancel₀ Polynomial.X_ne_zero
  rw [X_mul_charpoly_coalesceMatrix_outLaplacian net6W1 isFFCN_net6W2,
    charpoly_net6W1_outLaplacian, charpoly_net6W2_outLaplacian]; ring

theorem eigenspace_net6W1_zero :
    Module.End.eigenspace net6W1.outLaplacian.toLin' 0 = Submodule.span ℝ {![1, 1, 1]} :=
  (eigenspace_fin3_singleton net6W1_outLaplacian charpoly_net6W1_outLaplacian ![1, 1, 1] 0
    (q := (X - 3) ^ 2)).1
theorem eigenspace_net6W1_three :
    Module.End.eigenspace net6W1.outLaplacian.toLin' 3 =
      Submodule.span ℝ {![1, 0, -1], ![0, 1, -1]} := by
  rw [← set_range_fin2]
  refine (eigenspace_eq_span_range_of_rootMultiplicity (linearIndependent_fin2_of_det 0 1)
    (fun j ↦ ?_) (rootMultiplicity_eq_of_mul_pow (q := X)
      (by rw [charpoly_net6W1_outLaplacian]; simp [map_ofNat]))).1
  rw [net6W1_outLaplacian]; fin_cases j <;> exact mulVec_eq_smul_fin3
theorem eigenspace_net6W2_zero :
    Module.End.eigenspace net6W2.outLaplacian.toLin' 0 = Submodule.span ℝ {![1, 1, 1]} :=
  (eigenspace_fin3_singleton net6W2_outLaplacian charpoly_net6W2_outLaplacian ![1, 1, 1] 0
    (q := (X - 1) * (X - 3))).1
theorem eigenspace_net6W2_one :
    Module.End.eigenspace net6W2.outLaplacian.toLin' 1 = Submodule.span ℝ {![0, 1, 1]} :=
  (eigenspace_fin3_singleton net6W2_outLaplacian charpoly_net6W2_outLaplacian ![0, 1, 1] 1
    (q := X * (X - 3))).1
theorem eigenspace_net6W2_three :
    Module.End.eigenspace net6W2.outLaplacian.toLin' 3 = Submodule.span ℝ {![0, 1, -1]} :=
  (eigenspace_fin3_singleton net6W2_outLaplacian charpoly_net6W2_outLaplacian ![0, 1, -1] 1
    (q := X * (X - 1))).1
theorem eigenspace_coalesceMatrix_net6_zero :
    Module.End.eigenspace (coalesceMatrix net6W1 net6W2).outLaplacian.toLin' 0 =
      Submodule.span ℝ {![1, 1, 1, 1, 1]} :=
  (eigenspace_fin5_singleton coalesceMatrix_net6_outLaplacian
    charpoly_coalesceMatrix_net6_outLaplacian ![1, 1, 1, 1, 1] 0 (q := (X - 1) * (X - 3) ^ 3)).1
theorem eigenspace_coalesceMatrix_net6_one :
    Module.End.eigenspace (coalesceMatrix net6W1 net6W2).outLaplacian.toLin' 1 =
      Submodule.span ℝ {![0, 0, 0, 1, 1]} :=
  (eigenspace_fin5_singleton coalesceMatrix_net6_outLaplacian
    charpoly_coalesceMatrix_net6_outLaplacian ![0, 0, 0, 1, 1] 3 (q := X * (X - 3) ^ 3)).1

/-- Range membership `firstCol net6W2.outLaplacian ∈ range (dropFirstSubmatrix - 3 • 1)`. -/
theorem firstCol_net6W2_mem_range_three :
    firstCol net6W2.outLaplacian ∈
      LinearMap.range (dropFirstSubmatrix net6W2.outLaplacian - (3 : ℝ) • 1).toLin' := by
  refine ⟨![1, 0], ?_⟩
  rw [Matrix.toLin'_apply, dropFirstSubmatrix_net6W2_outLaplacian, firstCol_net6W2_outLaplacian]
  ext i; rw [mulVec_fin2_apply]; fin_cases i <;> norm_num [Matrix.sub_apply, Matrix.one_apply]

private lemma eigenspace_and_semisimple_net6_three :
    Module.End.eigenspace (coalesceMatrix net6W1 net6W2).outLaplacian.toLin' 3 =
      Submodule.span ℝ {![1, 0, -1, 0, 1], ![0, 1, -1, 0, 1], ![0, 0, 0, 1, -1]} ∧
      IsSemisimpleEigenvalue (coalesceMatrix net6W1 net6W2).outLaplacian 3 := by
  rw [← set_range_fin3]
  refine eigenspace_eq_span_range_of_rootMultiplicity (linearIndependent_fin3_of_tri 0 1 3)
    (fun j ↦ ?_) (rootMultiplicity_eq_of_mul_pow (q := X * (X - 1))
      (by rw [charpoly_coalesceMatrix_net6_outLaplacian]; simp [map_ofNat]))
  rw [coalesceMatrix_net6_outLaplacian]; fin_cases j <;> exact mulVec_eq_smul_fin5

/-- The eigenvalue `3` is semisimple for `(coalesceMatrix net6W1 net6W2).outLaplacian`. -/
theorem isSemisimpleEigenvalue_coalesceMatrix_net6_three :
    IsSemisimpleEigenvalue (coalesceMatrix net6W1 net6W2).outLaplacian 3 :=
  eigenspace_and_semisimple_net6_three.2
/-- Eigenspace `E_3(L_N)` for `coalesceMatrix net6W1 net6W2`. -/
theorem eigenspace_coalesceMatrix_net6_three :
    Module.End.eigenspace (coalesceMatrix net6W1 net6W2).outLaplacian.toLin' 3 =
      Submodule.span ℝ {![1, 0, -1, 0, 1], ![0, 1, -1, 0, 1], ![0, 0, 0, 1, -1]} :=
  eigenspace_and_semisimple_net6_three.1

end Net6

/-! ### Shared simple eigenvalue losing semisimplicity (`fig3W1`, `fig3W2`) -/

section Fig3

/-- First three-cell motif (`0 → 1`, `0 → 2`, `1 ↔ 2` of weight `1`). -/
def fig3W1 : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![0, 0, 0], ![1, 0, 1], ![1, 1, 0]]
theorem fig3W1_def : fig3W1 = Matrix.of ![![0, 0, 0], ![1, 0, 1], ![1, 1, 0]] := by rfl
@[simp] theorem fig3W1_apply (i j : Fin 3) :
    fig3W1 i j = (![![0, 0, 0], ![1, 0, 1], ![1, 1, 0]] : Fin 3 → Fin 3 → ℝ) i j := by rfl

/-- Second three-cell motif (`0 → 1` (1), `0 → 2` (1), `1 → 2` (1), `2 → 1` (2)). -/
def fig3W2 : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![0, 0, 0], ![1, 0, 2], ![1, 1, 0]]
theorem fig3W2_def : fig3W2 = Matrix.of ![![0, 0, 0], ![1, 0, 2], ![1, 1, 0]] := by rfl
@[simp] theorem fig3W2_apply (i j : Fin 3) :
    fig3W2 i j = (![![0, 0, 0], ![1, 0, 2], ![1, 1, 0]] : Fin 3 → Fin 3 → ℝ) i j := by rfl

theorem isConnectedNetwork_fig3W1 : IsConnectedNetwork fig3W1 :=
  isConnectedNetwork_fin3_of_hub0 (by simp) (by simp)
theorem isConnectedNetwork_fig3W2 : IsConnectedNetwork fig3W2 :=
  isConnectedNetwork_fin3_of_hub0 (by simp) (by simp)
theorem isConnectedNetwork_coalesceMatrix_fig3 :
    IsConnectedNetwork (coalesceMatrix fig3W1 fig3W2) :=
  isConnectedNetwork_coalesceMatrix isConnectedNetwork_fig3W1 isConnectedNetwork_fig3W2
theorem isFFCN_fig3W2 : IsFFCN fig3W2 := by intro j; fin_cases j <;> rfl

/-- Five-cell weighted adjacency matrix of `coalesceMatrix fig3W1 fig3W2`. -/
theorem coalesceMatrix_fig3 :
    coalesceMatrix fig3W1 fig3W2 =
      Matrix.of ![![0, 0, 0, 0, 0], ![1, 0, 1, 0, 0], ![1, 1, 0, 0, 0],
        ![0, 0, 1, 0, 2], ![0, 0, 1, 1, 0]] := by
  rw [fig3W1_def, fig3W2_def]; exact coalesceMatrix_fin3_eq

theorem fig3W1_outLaplacian :
    fig3W1.outLaplacian = Matrix.of ![![0, 0, 0], ![-1, 2, -1], ![-1, -1, 2]] := by
  rw [fig3W1_def]; exact outLaplacian_fin3_eq
theorem fig3W2_outLaplacian :
    fig3W2.outLaplacian = Matrix.of ![![0, 0, 0], ![-1, 3, -2], ![-1, -1, 2]] := by
  rw [fig3W2_def]; exact outLaplacian_fin3_eq
theorem dropFirstSubmatrix_fig3W2_outLaplacian :
    dropFirstSubmatrix fig3W2.outLaplacian = Matrix.of ![![3, -2], ![-1, 2]] := by
  rw [fig3W2_outLaplacian]; ext i j; fin_cases i <;> fin_cases j <;> rfl
theorem firstCol_fig3W2_outLaplacian : firstCol fig3W2.outLaplacian = ![-1, -1] := by
  rw [fig3W2_outLaplacian]; ext i; fin_cases i <;> rfl
theorem coalesceMatrix_fig3_outLaplacian :
    (coalesceMatrix fig3W1 fig3W2).outLaplacian =
      Matrix.of ![![0, 0, 0, 0, 0], ![-1, 2, -1, 0, 0], ![-1, -1, 2, 0, 0],
        ![0, 0, -1, 3, -2], ![0, 0, -1, -1, 2]] :=
  coalesceMatrix_fin3_outLaplacian_eq isFFCN_fig3W2 fig3W1_outLaplacian fig3W2_outLaplacian

theorem charpoly_fig3W1_outLaplacian : fig3W1.outLaplacian.charpoly = X * (X - 1) * (X - 3) := by
  rw [fig3W1_def, ← net6W2_def]; exact charpoly_net6W2_outLaplacian
theorem charpoly_fig3W2_outLaplacian : fig3W2.outLaplacian.charpoly = X * (X - 1) * (X - 4) := by
  rw [fig3W2_outLaplacian, charpoly_fin3]; norm_num [Matrix.of_apply, map_ofNat]; ring
theorem charpoly_coalesceMatrix_fig3_outLaplacian :
    (coalesceMatrix fig3W1 fig3W2).outLaplacian.charpoly =
      X * (X - 1) ^ 2 * (X - 3) * (X - 4) := by
  apply mul_left_cancel₀ Polynomial.X_ne_zero
  rw [X_mul_charpoly_coalesceMatrix_outLaplacian fig3W1 isFFCN_fig3W2,
    charpoly_fig3W1_outLaplacian, charpoly_fig3W2_outLaplacian]; ring

theorem eigenspace_fig3W1_zero :
    Module.End.eigenspace fig3W1.outLaplacian.toLin' 0 = Submodule.span ℝ {![1, 1, 1]} := by
  rw [fig3W1_def, ← net6W2_def]; exact eigenspace_net6W2_zero
theorem eigenspace_fig3W1_one :
    Module.End.eigenspace fig3W1.outLaplacian.toLin' 1 = Submodule.span ℝ {![0, 1, 1]} := by
  rw [fig3W1_def, ← net6W2_def]; exact eigenspace_net6W2_one
theorem eigenspace_fig3W1_three :
    Module.End.eigenspace fig3W1.outLaplacian.toLin' 3 = Submodule.span ℝ {![0, 1, -1]} := by
  rw [fig3W1_def, ← net6W2_def]; exact eigenspace_net6W2_three
theorem eigenspace_fig3W2_zero :
    Module.End.eigenspace fig3W2.outLaplacian.toLin' 0 = Submodule.span ℝ {![1, 1, 1]} :=
  (eigenspace_fin3_singleton fig3W2_outLaplacian charpoly_fig3W2_outLaplacian ![1, 1, 1] 0
    (q := (X - 1) * (X - 4))).1
theorem eigenspace_fig3W2_one :
    Module.End.eigenspace fig3W2.outLaplacian.toLin' 1 = Submodule.span ℝ {![0, 1, 1]} :=
  (eigenspace_fin3_singleton fig3W2_outLaplacian charpoly_fig3W2_outLaplacian ![0, 1, 1] 1
    (q := X * (X - 4))).1
theorem eigenspace_fig3W2_four :
    Module.End.eigenspace fig3W2.outLaplacian.toLin' 4 = Submodule.span ℝ {![0, -2, 1]} :=
  (eigenspace_fin3_singleton fig3W2_outLaplacian charpoly_fig3W2_outLaplacian ![0, -2, 1] 2
    (q := X * (X - 1))).1
theorem eigenspace_coalesceMatrix_fig3_zero :
    Module.End.eigenspace (coalesceMatrix fig3W1 fig3W2).outLaplacian.toLin' 0 =
      Submodule.span ℝ {![1, 1, 1, 1, 1]} :=
  (eigenspace_fin5_singleton coalesceMatrix_fig3_outLaplacian
    charpoly_coalesceMatrix_fig3_outLaplacian ![1, 1, 1, 1, 1] 0
    (q := (X - 1) ^ 2 * (X - 3) * (X - 4))).1
theorem eigenspace_coalesceMatrix_fig3_three :
    Module.End.eigenspace (coalesceMatrix fig3W1 fig3W2).outLaplacian.toLin' 3 =
      Submodule.span ℝ {![0, 1, -1, 1 / 2, 1 / 2]} :=
  (eigenspace_fin5_singleton coalesceMatrix_fig3_outLaplacian
    charpoly_coalesceMatrix_fig3_outLaplacian ![0, 1, -1, 1 / 2, 1 / 2] 1
    (q := X * (X - 1) ^ 2 * (X - 4))).1
theorem eigenspace_coalesceMatrix_fig3_four :
    Module.End.eigenspace (coalesceMatrix fig3W1 fig3W2).outLaplacian.toLin' 4 =
      Submodule.span ℝ {![0, 0, 0, -2, 1]} :=
  (eigenspace_fin5_singleton coalesceMatrix_fig3_outLaplacian
    charpoly_coalesceMatrix_fig3_outLaplacian ![0, 0, 0, -2, 1] 4
    (q := X * (X - 1) ^ 2 * (X - 3))).1

/-- Range failure `firstCol fig3W2.outLaplacian ∉ range (dropFirstSubmatrix - 1)` at `μ = 1`. -/
theorem firstCol_fig3W2_notMem_range_one :
    firstCol fig3W2.outLaplacian ∉
      LinearMap.range (dropFirstSubmatrix fig3W2.outLaplacian - 1).toLin' := by
  rintro ⟨u, hu⟩
  rw [Matrix.toLin'_apply, dropFirstSubmatrix_fig3W2_outLaplacian,
    firstCol_fig3W2_outLaplacian] at hu
  have h0 := (mulVec_fin2_apply _ u 0).symm.trans (congrFun hu 0)
  have h1 := (mulVec_fin2_apply _ u 1).symm.trans (congrFun hu 1)
  norm_num [Matrix.sub_apply, Matrix.one_apply] at h0 h1; linarith

/-- The shared eigenvalue `1` is not semisimple for
`(coalesceMatrix fig3W1 fig3W2).outLaplacian`. -/
theorem not_isSemisimpleEigenvalue_coalesceMatrix_fig3_one :
    ¬ IsSemisimpleEigenvalue (coalesceMatrix fig3W1 fig3W2).outLaplacian 1 := by
  have hnot : firstCol fig3W2.outLaplacian ∉
      LinearMap.range (dropFirstSubmatrix fig3W2.outLaplacian - (1 : ℝ) • 1).toLin' := by
    rw [one_smul]; exact firstCol_fig3W2_notMem_range_one
  refine (exists_generalized_eigenvector_not_semisimple_of_notMem_range fig3W1 isFFCN_fig3W2 1
    hnot (v₁ := ![0, 1]) (c := 1) one_ne_zero ?_).2
  rw [fig3W1_outLaplacian]; exact mulVec_eq_smul_fin3

/-- Ordinary eigenspace `E_1(L_N) = span{![0, 0, 0, 1, 1]}` for `coalesceMatrix fig3W1 fig3W2`. -/
theorem eigenspace_coalesceMatrix_fig3_one :
    Module.End.eigenspace (coalesceMatrix fig3W1 fig3W2).outLaplacian.toLin' 1 =
      Submodule.span ℝ {![0, 0, 0, 1, 1]} := by
  refine le_antisymm (fun v hv ↦ ?_) ?_
  · rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply, one_smul,
      coalesceMatrix_fig3_outLaplacian] at hv
    have e (i : Fin 5) := (mulVec_fin5_apply _ v i).symm.trans (congrFun hv i)
    have e0 := e 0; have e1 := e 1; have e3 := e 3; have e4 := e 4
    norm_num [Matrix.of_apply] at e0 e1 e3 e4
    rw [show v = v 3 • ![0, 0, 0, 1, 1] by ext i; fin_cases i <;> norm_num <;> linarith]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  · rw [Submodule.span_singleton_le_iff_mem, Module.End.mem_eigenspace_iff, Matrix.toLin'_apply,
      coalesceMatrix_fig3_outLaplacian]; exact mulVec_eq_smul_fin5

/-- Maximal generalized eigenspace `G_1(L_N)` for `coalesceMatrix fig3W1 fig3W2`. -/
theorem maxGenEigenspace_coalesceMatrix_fig3_one :
    Module.End.maxGenEigenspace (coalesceMatrix fig3W1 fig3W2).outLaplacian.toLin' 1 =
      Submodule.span ℝ {![0, 0, 0, 1, 1], ![0, 1, 1, -1, -1]} := by
  rw [← set_range_fin2]
  refine maxGenEigenspace_eq_span_range (linearIndependent_fin2_of_det 1 3) ?_
    (rootMultiplicity_eq_of_mul_pow (q := X * (X - 3) * (X - 4))
      (by rw [charpoly_coalesceMatrix_fig3_outLaplacian]; simp; ring))
  intro j; fin_cases j
  · exact ⟨1, mem_ker_sub_smul_one
      (by rw [coalesceMatrix_fig3_outLaplacian]; exact mulVec_sub_smul_eq_fin5)⟩
  · exact ⟨2, mem_ker_sub_smul_sq (w := ![0, 0, 0, -1, -1])
      (by rw [coalesceMatrix_fig3_outLaplacian]; exact mulVec_sub_smul_eq_fin5)
      (by rw [coalesceMatrix_fig3_outLaplacian]; exact mulVec_sub_smul_eq_fin5)⟩

end Fig3

/-! ### Increasing Jordan degeneracy at a shared eigenvalue (`fig4W1`, `fig4W2`) -/

section Fig4

/-- First three-cell motif (`0 → 1` (1), `1 → 1` (1), `0 → 2` (1), `1 → 2` (1)). -/
def fig4W1 : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![0, 0, 0], ![1, 1, 0], ![1, 1, 0]]
theorem fig4W1_def : fig4W1 = Matrix.of ![![0, 0, 0], ![1, 1, 0], ![1, 1, 0]] := by rfl
@[simp] theorem fig4W1_apply (i j : Fin 3) :
    fig4W1 i j = (![![0, 0, 0], ![1, 1, 0], ![1, 1, 0]] : Fin 3 → Fin 3 → ℝ) i j := by rfl

/-- Second three-cell motif (`0 → 0` (2), `0 → 1` (2), `0 → 2` (1), `1 → 2` (1)). -/
def fig4W2 : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![2, 0, 0], ![2, 0, 0], ![1, 1, 0]]
theorem fig4W2_def : fig4W2 = Matrix.of ![![2, 0, 0], ![2, 0, 0], ![1, 1, 0]] := by rfl
@[simp] theorem fig4W2_apply (i j : Fin 3) :
    fig4W2 i j = (![![2, 0, 0], ![2, 0, 0], ![1, 1, 0]] : Fin 3 → Fin 3 → ℝ) i j := by rfl

theorem isConnectedNetwork_fig4W1 : IsConnectedNetwork fig4W1 :=
  isConnectedNetwork_fin3_of_hub0 (by simp) (by simp)
theorem isConnectedNetwork_fig4W2 : IsConnectedNetwork fig4W2 :=
  isConnectedNetwork_fin3_of_hub0 (by simp) (by simp)
theorem isConnectedNetwork_coalesceMatrix_fig4 :
    IsConnectedNetwork (coalesceMatrix fig4W1 fig4W2) :=
  isConnectedNetwork_coalesceMatrix isConnectedNetwork_fig4W1 isConnectedNetwork_fig4W2
theorem isFFCN_fig4W2 : IsFFCN fig4W2 := by intro j; fin_cases j <;> rfl

/-- Five-cell weighted adjacency matrix of `coalesceMatrix fig4W1 fig4W2` with loop weight `2`. -/
theorem coalesceMatrix_fig4 :
    coalesceMatrix fig4W1 fig4W2 =
      Matrix.of ![![0, 0, 0, 0, 0], ![1, 1, 0, 0, 0], ![1, 1, 2, 0, 0],
        ![0, 0, 2, 0, 0], ![0, 0, 1, 1, 0]] := by
  rw [fig4W1_def, fig4W2_def]; exact coalesceMatrix_fin3_eq

theorem fig4W1_outLaplacian :
    fig4W1.outLaplacian = Matrix.of ![![0, 0, 0], ![-1, 1, 0], ![-1, -1, 2]] := by
  rw [fig4W1_def]; exact outLaplacian_fin3_eq
theorem fig4W2_outLaplacian :
    fig4W2.outLaplacian = Matrix.of ![![0, 0, 0], ![-2, 2, 0], ![-1, -1, 2]] := by
  rw [fig4W2_def]; exact outLaplacian_fin3_eq
theorem dropFirstSubmatrix_fig4W2_outLaplacian :
    dropFirstSubmatrix fig4W2.outLaplacian = Matrix.of ![![2, 0], ![-1, 2]] := by
  rw [fig4W2_outLaplacian]; ext i j; fin_cases i <;> fin_cases j <;> rfl
theorem firstCol_fig4W2_outLaplacian : firstCol fig4W2.outLaplacian = ![-2, -1] := by
  rw [fig4W2_outLaplacian]; ext i; fin_cases i <;> rfl
theorem coalesceMatrix_fig4_outLaplacian :
    (coalesceMatrix fig4W1 fig4W2).outLaplacian =
      Matrix.of ![![0, 0, 0, 0, 0], ![-1, 1, 0, 0, 0], ![-1, -1, 2, 0, 0],
        ![0, 0, -2, 2, 0], ![0, 0, -1, -1, 2]] :=
  coalesceMatrix_fin3_outLaplacian_eq isFFCN_fig4W2 fig4W1_outLaplacian fig4W2_outLaplacian

theorem charpoly_fig4W1_outLaplacian : fig4W1.outLaplacian.charpoly = X * (X - 1) * (X - 2) := by
  rw [fig4W1_outLaplacian, charpoly_fin3]; norm_num [Matrix.of_apply, map_ofNat]; ring
theorem charpoly_fig4W2_outLaplacian : fig4W2.outLaplacian.charpoly = X * (X - 2) ^ 2 := by
  rw [fig4W2_outLaplacian, charpoly_fin3]; norm_num [Matrix.of_apply, map_ofNat]; ring
theorem charpoly_coalesceMatrix_fig4_outLaplacian :
    (coalesceMatrix fig4W1 fig4W2).outLaplacian.charpoly = X * (X - 1) * (X - 2) ^ 3 := by
  apply mul_left_cancel₀ Polynomial.X_ne_zero
  rw [X_mul_charpoly_coalesceMatrix_outLaplacian fig4W1 isFFCN_fig4W2,
    charpoly_fig4W1_outLaplacian, charpoly_fig4W2_outLaplacian]; ring

theorem eigenspace_fig4W1_zero :
    Module.End.eigenspace fig4W1.outLaplacian.toLin' 0 = Submodule.span ℝ {![1, 1, 1]} :=
  (eigenspace_fin3_singleton fig4W1_outLaplacian charpoly_fig4W1_outLaplacian ![1, 1, 1] 0
    (q := (X - 1) * (X - 2))).1
theorem eigenspace_fig4W1_one :
    Module.End.eigenspace fig4W1.outLaplacian.toLin' 1 = Submodule.span ℝ {![0, 1, 1]} :=
  (eigenspace_fin3_singleton fig4W1_outLaplacian charpoly_fig4W1_outLaplacian ![0, 1, 1] 1
    (q := X * (X - 2))).1
theorem eigenspace_fig4W1_two :
    Module.End.eigenspace fig4W1.outLaplacian.toLin' 2 = Submodule.span ℝ {![0, 0, 1]} :=
  (eigenspace_fin3_singleton fig4W1_outLaplacian charpoly_fig4W1_outLaplacian ![0, 0, 1] 2
    (q := X * (X - 1))).1
theorem eigenspace_fig4W2_zero :
    Module.End.eigenspace fig4W2.outLaplacian.toLin' 0 = Submodule.span ℝ {![1, 1, 1]} :=
  (eigenspace_fin3_singleton fig4W2_outLaplacian charpoly_fig4W2_outLaplacian ![1, 1, 1] 0
    (q := (X - 2) ^ 2)).1

/-- Ordinary eigenspace `E_2(L_{N₂}) = span{![0, 0, 1]}` for `fig4W2`. -/
theorem eigenspace_fig4W2_two :
    Module.End.eigenspace fig4W2.outLaplacian.toLin' 2 = Submodule.span ℝ {![0, 0, 1]} := by
  refine le_antisymm (fun v hv ↦ ?_) ?_
  · rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply, fig4W2_outLaplacian] at hv
    have e0 := (mulVec_fin3_apply _ v 0).symm.trans (congrFun hv 0)
    have e2 := (mulVec_fin3_apply _ v 2).symm.trans (congrFun hv 2)
    norm_num [Matrix.of_apply] at e0 e2
    rw [show v = v 2 • ![0, 0, 1] by ext i; fin_cases i <;> norm_num <;> linarith]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  · rw [Submodule.span_singleton_le_iff_mem, Module.End.mem_eigenspace_iff, Matrix.toLin'_apply,
      fig4W2_outLaplacian]; exact mulVec_eq_smul_fin3

/-- Maximal generalized eigenspace `G_2(L_{N₂}) = span{![0, 0, 1], ![0, -1, 1]}` for `fig4W2`. -/
theorem maxGenEigenspace_fig4W2_two :
    Module.End.maxGenEigenspace fig4W2.outLaplacian.toLin' 2 =
      Submodule.span ℝ {![0, 0, 1], ![0, -1, 1]} := by
  rw [← set_range_fin2]
  refine maxGenEigenspace_eq_span_range (linearIndependent_fin2_of_det 1 2) ?_
    (rootMultiplicity_eq_of_mul_pow (q := X)
      (by rw [charpoly_fig4W2_outLaplacian]; simp [map_ofNat]))
  intro j; fin_cases j
  · exact ⟨1, mem_ker_sub_smul_one
      (by rw [fig4W2_outLaplacian]; exact mulVec_sub_smul_eq_fin3)⟩
  · exact ⟨2, mem_ker_sub_smul_sq (w := ![0, 0, 1])
      (by rw [fig4W2_outLaplacian]; exact mulVec_sub_smul_eq_fin3)
      (by rw [fig4W2_outLaplacian]; exact mulVec_sub_smul_eq_fin3)⟩

/-- The eigenvalue `2` is not semisimple for `fig4W2.outLaplacian`. -/
theorem not_isSemisimpleEigenvalue_fig4W2_two :
    ¬ IsSemisimpleEigenvalue fig4W2.outLaplacian 2 := by
  rw [isSemisimpleEigenvalue_iff, maxGenEigenspace_fig4W2_two, eigenspace_fig4W2_two]; intro h
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
    (h ▸ Submodule.subset_span (by simp) : (![0, -1, 1] : Fin 3 → ℝ) ∈ _)
  have h1 := congrFun hc 1; norm_num at h1

theorem eigenspace_coalesceMatrix_fig4_zero :
    Module.End.eigenspace (coalesceMatrix fig4W1 fig4W2).outLaplacian.toLin' 0 =
      Submodule.span ℝ {![1, 1, 1, 1, 1]} :=
  (eigenspace_fin5_singleton coalesceMatrix_fig4_outLaplacian
    charpoly_coalesceMatrix_fig4_outLaplacian ![1, 1, 1, 1, 1] 0 (q := (X - 1) * (X - 2) ^ 3)).1

/-- Range membership `firstCol fig4W2.outLaplacian ∈ range (dropFirstSubmatrix - 1)` at `μ = 1`. -/
theorem firstCol_fig4W2_mem_range_one :
    firstCol fig4W2.outLaplacian ∈
      LinearMap.range (dropFirstSubmatrix fig4W2.outLaplacian - (1 : ℝ) • 1).toLin' := by
  refine ⟨![-2, -3], ?_⟩
  rw [Matrix.toLin'_apply, dropFirstSubmatrix_fig4W2_outLaplacian, firstCol_fig4W2_outLaplacian]
  ext i; rw [mulVec_fin2_apply]; fin_cases i <;> norm_num [Matrix.sub_apply, Matrix.one_apply]

private lemma eigenspace_and_semisimple_fig4_one :
    Module.End.eigenspace (coalesceMatrix fig4W1 fig4W2).outLaplacian.toLin' 1 =
      Submodule.span ℝ {![0, 1, 1, 2, 3]} ∧
      IsSemisimpleEigenvalue (coalesceMatrix fig4W1 fig4W2).outLaplacian 1 :=
  eigenspace_fin5_singleton coalesceMatrix_fig4_outLaplacian
    charpoly_coalesceMatrix_fig4_outLaplacian ![0, 1, 1, 2, 3] 1 (q := X * (X - 2) ^ 3)
theorem isSemisimpleEigenvalue_coalesceMatrix_fig4_one :
    IsSemisimpleEigenvalue (coalesceMatrix fig4W1 fig4W2).outLaplacian 1 :=
  eigenspace_and_semisimple_fig4_one.2
theorem eigenspace_coalesceMatrix_fig4_one :
    Module.End.eigenspace (coalesceMatrix fig4W1 fig4W2).outLaplacian.toLin' 1 =
      Submodule.span ℝ {![0, 1, 1, 2, 3]} :=
  eigenspace_and_semisimple_fig4_one.1

/-- Range failure `firstCol fig4W2.outLaplacian ∉ range (dropFirstSubmatrix - 2 • 1)` at `μ = 2`. -/
theorem firstCol_fig4W2_notMem_range_two :
    firstCol fig4W2.outLaplacian ∉
      LinearMap.range (dropFirstSubmatrix fig4W2.outLaplacian - (2 : ℝ) • 1).toLin' := by
  rintro ⟨u, hu⟩
  rw [Matrix.toLin'_apply, dropFirstSubmatrix_fig4W2_outLaplacian,
    firstCol_fig4W2_outLaplacian] at hu
  have h0 := (mulVec_fin2_apply _ u 0).symm.trans (congrFun hu 0)
  norm_num [Matrix.sub_apply, Matrix.one_apply] at h0

/-- The eigenvalue `2` is not semisimple for `(coalesceMatrix fig4W1 fig4W2).outLaplacian`. -/
theorem not_isSemisimpleEigenvalue_coalesceMatrix_fig4_two :
    ¬ IsSemisimpleEigenvalue (coalesceMatrix fig4W1 fig4W2).outLaplacian 2 := by
  refine (exists_generalized_eigenvector_not_semisimple_of_notMem_range fig4W1 isFFCN_fig4W2 2
    firstCol_fig4W2_notMem_range_two (v₁ := ![0, 0]) (c := 1) one_ne_zero ?_).2
  rw [fig4W1_outLaplacian]; exact mulVec_eq_smul_fin3

/-- Ordinary eigenspace `E_2(L_N) = span{![0, 0, 0, 0, 1]}` for `coalesceMatrix fig4W1 fig4W2`. -/
theorem eigenspace_coalesceMatrix_fig4_two :
    Module.End.eigenspace (coalesceMatrix fig4W1 fig4W2).outLaplacian.toLin' 2 =
      Submodule.span ℝ {![0, 0, 0, 0, 1]} := by
  refine le_antisymm (fun v hv ↦ ?_) ?_
  · rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply,
      coalesceMatrix_fig4_outLaplacian] at hv
    have e (i : Fin 5) := (mulVec_fin5_apply _ v i).symm.trans (congrFun hv i)
    have e0 := e 0; have e1 := e 1; have e3 := e 3; have e4 := e 4
    norm_num [Matrix.of_apply] at e0 e1 e3 e4
    rw [show v = v 4 • ![0, 0, 0, 0, 1] by ext i; fin_cases i <;> norm_num <;> linarith]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  · rw [Submodule.span_singleton_le_iff_mem, Module.End.mem_eigenspace_iff, Matrix.toLin'_apply,
      coalesceMatrix_fig4_outLaplacian]; exact mulVec_eq_smul_fin5

/-- Maximal generalized eigenspace `G_2(L_N)` for `coalesceMatrix fig4W1 fig4W2`. -/
theorem maxGenEigenspace_coalesceMatrix_fig4_two :
    Module.End.maxGenEigenspace (coalesceMatrix fig4W1 fig4W2).outLaplacian.toLin' 2 =
      Submodule.span ℝ {![0, 0, 0, 0, 1], ![0, 0, 0, -1, 1], ![0, 0, 1, -3, 0]} := by
  rw [show ({![0, 0, 0, 0, 1], ![0, 0, 0, -1, 1], ![0, 0, 1, -3, 0]} : Set (Fin 5 → ℝ)) =
      {![0, 0, 1, -3, 0], ![0, 0, 0, -1, 1], ![0, 0, 0, 0, 1]} by
    ext x; simp [or_comm, or_left_comm], ← set_range_fin3]
  refine maxGenEigenspace_eq_span_range (linearIndependent_fin3_of_tri 2 3 4) ?_
    (rootMultiplicity_eq_of_mul_pow (q := X * (X - 1))
      (by rw [charpoly_coalesceMatrix_fig4_outLaplacian]; simp [map_ofNat]))
  intro j; fin_cases j
  · exact ⟨3, mem_ker_sub_smul_cube (v := ![0, 0, 0, -2, 2]) (w := ![0, 0, 0, 0, 2])
      (by rw [coalesceMatrix_fig4_outLaplacian]; exact mulVec_sub_smul_eq_fin5)
      (by rw [coalesceMatrix_fig4_outLaplacian]; exact mulVec_sub_smul_eq_fin5)
      (by rw [coalesceMatrix_fig4_outLaplacian]; exact mulVec_sub_smul_eq_fin5)⟩
  · exact ⟨2, mem_ker_sub_smul_sq (w := ![0, 0, 0, 0, 1])
      (by rw [coalesceMatrix_fig4_outLaplacian]; exact mulVec_sub_smul_eq_fin5)
      (by rw [coalesceMatrix_fig4_outLaplacian]; exact mulVec_sub_smul_eq_fin5)⟩
  · exact ⟨1, mem_ker_sub_smul_one
      (by rw [coalesceMatrix_fig4_outLaplacian]; exact mulVec_sub_smul_eq_fin5)⟩

end Fig4

/-! ### Multiple zero eigenvalue and semisimplicity without range membership (`fig5W1`, `fig5W2`) -/

section Fig5

/-- Three-cell motif with two self-loops of weight `2` (`0 → 0` (2), `0 → 1` (1), `2 → 2` (2),
`2 → 1` (1)). -/
def fig5W1 : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![2, 0, 0], ![1, 0, 1], ![0, 0, 2]]
theorem fig5W1_def : fig5W1 = Matrix.of ![![2, 0, 0], ![1, 0, 1], ![0, 0, 2]] := by rfl
@[simp] theorem fig5W1_apply (i j : Fin 3) :
    fig5W1 i j = (![![2, 0, 0], ![1, 0, 1], ![0, 0, 2]] : Fin 3 → Fin 3 → ℝ) i j := by rfl

/-- Second identical three-cell motif (`fig5W2 = fig5W1`). -/
def fig5W2 : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![2, 0, 0], ![1, 0, 1], ![0, 0, 2]]
theorem fig5W2_def : fig5W2 = Matrix.of ![![2, 0, 0], ![1, 0, 1], ![0, 0, 2]] := by rfl
@[simp] theorem fig5W2_apply (i j : Fin 3) :
    fig5W2 i j = (![![2, 0, 0], ![1, 0, 1], ![0, 0, 2]] : Fin 3 → Fin 3 → ℝ) i j := by rfl

theorem fig5W2_eq_fig5W1 : fig5W2 = fig5W1 := by rfl
theorem isConnectedNetwork_fig5W1 : IsConnectedNetwork fig5W1 :=
  isConnectedNetwork_fin3_of_hub1 (by simp) (by simp)
theorem isConnectedNetwork_fig5W2 : IsConnectedNetwork fig5W2 :=
  isConnectedNetwork_fin3_of_hub1 (by simp) (by simp)
theorem isConnectedNetwork_coalesceMatrix_fig5 :
    IsConnectedNetwork (coalesceMatrix fig5W1 fig5W2) :=
  isConnectedNetwork_coalesceMatrix isConnectedNetwork_fig5W1 isConnectedNetwork_fig5W2
theorem isFFCN_fig5W2 : IsFFCN fig5W2 := by intro j; fin_cases j <;> rfl

/-- Five-cell weighted adjacency matrix of `coalesceMatrix fig5W1 fig5W2` with loop weight `4`. -/
theorem coalesceMatrix_fig5 :
    coalesceMatrix fig5W1 fig5W2 =
      Matrix.of ![![2, 0, 0, 0, 0], ![1, 0, 1, 0, 0], ![0, 0, 4, 0, 0],
        ![0, 0, 1, 0, 1], ![0, 0, 0, 0, 2]] := by
  rw [fig5W1_def, fig5W2_def]; exact coalesceMatrix_fin3_eq

theorem fig5W1_outLaplacian :
    fig5W1.outLaplacian = Matrix.of ![![0, 0, 0], ![-1, 2, -1], ![0, 0, 0]] := by
  rw [fig5W1_def]; exact outLaplacian_fin3_eq
theorem fig5W2_outLaplacian :
    fig5W2.outLaplacian = Matrix.of ![![0, 0, 0], ![-1, 2, -1], ![0, 0, 0]] := by
  rw [fig5W2_eq_fig5W1]; exact fig5W1_outLaplacian
theorem dropFirstSubmatrix_fig5W2_outLaplacian :
    dropFirstSubmatrix fig5W2.outLaplacian = Matrix.of ![![2, -1], ![0, 0]] := by
  rw [fig5W2_outLaplacian]; ext i j; fin_cases i <;> fin_cases j <;> rfl
theorem dropFirstSubmatrix_fig5W2_sub_two :
    dropFirstSubmatrix fig5W2.outLaplacian - (2 : ℝ) • 1 = Matrix.of ![![0, -1], ![0, -2]] := by
  rw [dropFirstSubmatrix_fig5W2_outLaplacian]
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.sub_apply, Matrix.one_apply]
theorem firstCol_fig5W2_outLaplacian : firstCol fig5W2.outLaplacian = ![-1, 0] := by
  rw [fig5W2_outLaplacian]; ext i; fin_cases i <;> rfl
theorem coalesceMatrix_fig5_outLaplacian :
    (coalesceMatrix fig5W1 fig5W2).outLaplacian =
      Matrix.of ![![0, 0, 0, 0, 0], ![-1, 2, -1, 0, 0], ![0, 0, 0, 0, 0],
        ![0, 0, -1, 2, -1], ![0, 0, 0, 0, 0]] :=
  coalesceMatrix_fin3_outLaplacian_eq isFFCN_fig5W2 fig5W1_outLaplacian fig5W2_outLaplacian

theorem charpoly_fig5W1_outLaplacian : fig5W1.outLaplacian.charpoly = X ^ 2 * (X - 2) := by
  rw [fig5W1_outLaplacian, charpoly_fin3]; norm_num [Matrix.of_apply, map_ofNat]; ring
theorem charpoly_fig5W2_outLaplacian : fig5W2.outLaplacian.charpoly = X ^ 2 * (X - 2) := by
  rw [fig5W2_eq_fig5W1]; exact charpoly_fig5W1_outLaplacian
theorem charpoly_coalesceMatrix_fig5_outLaplacian :
    (coalesceMatrix fig5W1 fig5W2).outLaplacian.charpoly = X ^ 3 * (X - 2) ^ 2 := by
  apply mul_left_cancel₀ Polynomial.X_ne_zero
  rw [X_mul_charpoly_coalesceMatrix_outLaplacian fig5W1 isFFCN_fig5W2,
    charpoly_fig5W1_outLaplacian, charpoly_fig5W2_outLaplacian]; ring

theorem eigenspace_fig5W1_zero :
    Module.End.eigenspace fig5W1.outLaplacian.toLin' 0 =
      Submodule.span ℝ {![1, 1, 1], ![0, 1, 2]} := by
  rw [← set_range_fin2]
  refine (eigenspace_eq_span_range_of_rootMultiplicity (linearIndependent_fin2_of_det 0 1)
    (fun j ↦ ?_) (rootMultiplicity_eq_of_mul_pow (q := X - 2)
      (by rw [charpoly_fig5W1_outLaplacian]; simp; ring))).1
  rw [fig5W1_outLaplacian]; fin_cases j <;> exact mulVec_eq_smul_fin3
theorem eigenspace_fig5W2_zero :
    Module.End.eigenspace fig5W2.outLaplacian.toLin' 0 =
      Submodule.span ℝ {![1, 1, 1], ![0, 1, 2]} := by
  rw [fig5W2_eq_fig5W1]; exact eigenspace_fig5W1_zero
theorem eigenspace_fig5W1_two :
    Module.End.eigenspace fig5W1.outLaplacian.toLin' 2 = Submodule.span ℝ {![0, 1, 0]} :=
  (eigenspace_fin3_singleton fig5W1_outLaplacian charpoly_fig5W1_outLaplacian ![0, 1, 0] 1
    (q := X ^ 2)).1
theorem eigenspace_fig5W2_two :
    Module.End.eigenspace fig5W2.outLaplacian.toLin' 2 = Submodule.span ℝ {![0, 1, 0]} := by
  rw [fig5W2_eq_fig5W1]; exact eigenspace_fig5W1_two
/-- Every `2`-eigenvector of `fig5W1.outLaplacian` vanishes at the coalescence cell `2`. -/
theorem eigenspace_fig5W1_two_apply_last {v : Fin 3 → ℝ}
    (hv : v ∈ Module.End.eigenspace fig5W1.outLaplacian.toLin' 2) : v 2 = 0 := by
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp (eigenspace_fig5W1_two ▸ hv); simp

/-- Eigenspace `E_0(L_N)` for `coalesceMatrix fig5W1 fig5W2`. -/
theorem eigenspace_coalesceMatrix_fig5_zero :
    Module.End.eigenspace (coalesceMatrix fig5W1 fig5W2).outLaplacian.toLin' 0 =
      Submodule.span ℝ {![1, 1, 1, 1, 1], ![0, 1, 2, 0, -2], ![0, 0, 0, 1, 2]} := by
  rw [← set_range_fin3]
  refine (eigenspace_eq_span_range_of_rootMultiplicity (linearIndependent_fin3_of_tri 0 1 3)
    (fun j ↦ ?_) (rootMultiplicity_eq_of_mul_pow (q := (X - 2) ^ 2)
      (by rw [charpoly_coalesceMatrix_fig5_outLaplacian]; simp; ring))).1
  rw [coalesceMatrix_fig5_outLaplacian]; fin_cases j <;> exact mulVec_eq_smul_fin5

/-- Range failure `firstCol fig5W2.outLaplacian ∉ range (dropFirstSubmatrix - 2 • 1)` at `μ = 2`. -/
theorem firstCol_fig5W2_notMem_range_two :
    firstCol fig5W2.outLaplacian ∉
      LinearMap.range (dropFirstSubmatrix fig5W2.outLaplacian - (2 : ℝ) • 1).toLin' := by
  rintro ⟨u, hu⟩
  rw [Matrix.toLin'_apply, dropFirstSubmatrix_fig5W2_sub_two, firstCol_fig5W2_outLaplacian] at hu
  have h0 := (mulVec_fin2_apply _ u 0).symm.trans (congrFun hu 0)
  have h1 := (mulVec_fin2_apply _ u 1).symm.trans (congrFun hu 1)
  norm_num [Matrix.of_apply] at h0 h1; linarith

private lemma eigenspace_and_semisimple_fig5_two :
    Module.End.eigenspace (coalesceMatrix fig5W1 fig5W2).outLaplacian.toLin' 2 =
      Submodule.span ℝ {![0, 1, 0, 0, 0], ![0, 0, 0, 1, 0]} ∧
      IsSemisimpleEigenvalue (coalesceMatrix fig5W1 fig5W2).outLaplacian 2 := by
  rw [← set_range_fin2]
  refine eigenspace_eq_span_range_of_rootMultiplicity (linearIndependent_fin2_of_det 1 3)
    (fun j ↦ ?_) (rootMultiplicity_eq_of_mul_pow (q := X ^ 3)
      (by rw [charpoly_coalesceMatrix_fig5_outLaplacian]; simp [map_ofNat]))
  rw [coalesceMatrix_fig5_outLaplacian]; fin_cases j <;> exact mulVec_eq_smul_fin5

/-- Eigenspace `E_2(L_N)` for `coalesceMatrix fig5W1 fig5W2`. -/
theorem eigenspace_coalesceMatrix_fig5_two :
    Module.End.eigenspace (coalesceMatrix fig5W1 fig5W2).outLaplacian.toLin' 2 =
      Submodule.span ℝ {![0, 1, 0, 0, 0], ![0, 0, 0, 1, 0]} :=
  eigenspace_and_semisimple_fig5_two.1
/-- Despite `firstCol fig5W2.outLaplacian ∉ range (dropFirstSubmatrix - 2 • 1)`, the eigenvalue
`2` remains semisimple for `(coalesceMatrix fig5W1 fig5W2).outLaplacian`. -/
theorem isSemisimpleEigenvalue_coalesceMatrix_fig5_two :
    IsSemisimpleEigenvalue (coalesceMatrix fig5W1 fig5W2).outLaplacian 2 :=
  eigenspace_and_semisimple_fig5_two.2

end Fig5

end Papers.arxiv_2311_13506
