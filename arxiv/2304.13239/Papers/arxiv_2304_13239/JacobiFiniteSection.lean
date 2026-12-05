module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mitchell Rimerman, Nate Strawn, "Numerical
   Approximation of Andrews Plots with Optimal Spatial-Spectral Smoothing", arXiv:2304.13239,
   https://arxiv.org/abs/2304.13239. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_13239.EvenOddOperators
public import PaperLib.Analysis.Spectral.JacobiOperator.FiniteSection
public import PaperLib.Analysis.Spectral.JacobiOperator.TridiagonalInterlacing

import PaperLib.Analysis.Matrix.Interlacing

/-!
# Finite-Section Jacobi Matrices and Spectral Convergence (`Lemma 3` and `Lemma 4`)

This module formalizes the finite-section spectral convergence results in Section 3 of Rimerman
and Strawn, *Numerical Approximation of Andrews Plots with Optimal Spatial-Spectral Smoothing*
(`arXiv:2304.13239`, `numericalAndrews.tex`), using standard Lean axioms:

1. **Finite-section even/odd matrices (`finiteEvenMat`, `finiteOddMat`)**: the `N × N` leading
   principal submatrices `B_α^E(N)` and `B_α^O(N)`, their ascending eigenvalues and orthonormal
   eigenvectors, strict eigenvalue simplicity, and exact spectral disjointness between
   `finiteEvenMat α (N + 1)` and `finiteOddMat α N`.
2. **`Lemma 3` (`lemDiscSpec`)**: discrete simple disjoint spectra for `opEven α` and `opOdd α`
   together with monotone downward convergence `λ_k(B_α^E(N)) ↓ λ_k(B_α^E)` and
   `λ_k(B_α^O(N)) ↓ λ_k(B_α^O)`.
3. **`Lemma 4` (`lemEigVec`)**: sign-aligned `ℓ²(ℕ; ℂ)` and operator-graph-norm convergence of
   zero-padded finite-section unit eigenvectors of `B_α^E(N)` and `B_α^O(N)` to unit real
   eigenvectors of `opEven α` and `opOdd α`.
-/

public section

noncomputable section

namespace Papers.arxiv_2304_13239

open Complex Filter MeasureTheory Topology
open scoped ENNReal InnerProductSpace LinearPMap Matrix Real

section JacobiFiniteSection

private lemma pmap_congr_fun {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {T S : H →ₗ.[ℂ] H} (h : T = S) {x : H} (hx : x ∈ T.domain) (hx' : x ∈ S.domain) :
    T ⟨x, hx⟩ = S ⟨x, hx'⟩ := by
  subst h; rfl

/-- The `N × N` leading principal submatrix `B_α^E(N)` of `opEven α`. -/
def finiteEvenMat (α : ℝ) (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  JacobiOperator.finiteJacobiMatrix jacobiAEven (jacobiBEven α) N

/-- Definitional expansion of `finiteEvenMat`. -/
theorem finiteEvenMat_def (α : ℝ) (N : ℕ) :
    finiteEvenMat α N = JacobiOperator.finiteJacobiMatrix jacobiAEven (jacobiBEven α) N := by
  unfold finiteEvenMat; rfl

/-- The `N × N` leading principal submatrix `B_α^O(N)` of `opOdd α`. -/
def finiteOddMat (α : ℝ) (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  JacobiOperator.finiteJacobiMatrix jacobiAOdd (jacobiBOdd α) N

/-- Definitional expansion of `finiteOddMat`. -/
theorem finiteOddMat_def (α : ℝ) (N : ℕ) :
    finiteOddMat α N = JacobiOperator.finiteJacobiMatrix jacobiAOdd (jacobiBOdd α) N := by
  unfold finiteOddMat; rfl

/-- The `k`-th ascending eigenvalue of `B_α^E(N)` (0-indexed; padded by `0` when `N ≤ k`). -/
def finiteEvenEigenvalue (α : ℝ) (N k : ℕ) : ℝ :=
  JacobiOperator.finiteJacobiEigenvalue jacobiAEven (jacobiBEven α) N k

/-- Definitional expansion of `finiteEvenEigenvalue`. -/
theorem finiteEvenEigenvalue_def (α : ℝ) (N k : ℕ) :
    finiteEvenEigenvalue α N k =
      JacobiOperator.finiteJacobiEigenvalue jacobiAEven (jacobiBEven α) N k := by
  unfold finiteEvenEigenvalue; rfl

/-- The `k`-th ascending eigenvalue of `B_α^O(N)` (0-indexed; padded by `0` when `N ≤ k`). -/
def finiteOddEigenvalue (α : ℝ) (N k : ℕ) : ℝ :=
  JacobiOperator.finiteJacobiEigenvalue jacobiAOdd (jacobiBOdd α) N k

/-- Definitional expansion of `finiteOddEigenvalue`. -/
theorem finiteOddEigenvalue_def (α : ℝ) (N k : ℕ) :
    finiteOddEigenvalue α N k =
      JacobiOperator.finiteJacobiEigenvalue jacobiAOdd (jacobiBOdd α) N k := by
  unfold finiteOddEigenvalue; rfl

/-- Normalized orthonormal eigenbasis of `B_α^E(N)` in ascending eigenvalue order. -/
def finiteEvenEigenvector (α : ℝ) (N : ℕ) : Fin N → EuclideanSpace ℝ (Fin N) :=
  JacobiOperator.finiteJacobiEigenvector jacobiAEven (jacobiBEven α) N

/-- Definitional expansion of `finiteEvenEigenvector`. -/
theorem finiteEvenEigenvector_def (α : ℝ) (N : ℕ) :
    finiteEvenEigenvector α N =
      JacobiOperator.finiteJacobiEigenvector jacobiAEven (jacobiBEven α) N := by
  unfold finiteEvenEigenvector; rfl

/-- Normalized orthonormal eigenbasis of `B_α^O(N)` in ascending eigenvalue order. -/
def finiteOddEigenvector (α : ℝ) (N : ℕ) : Fin N → EuclideanSpace ℝ (Fin N) :=
  JacobiOperator.finiteJacobiEigenvector jacobiAOdd (jacobiBOdd α) N

/-- Definitional expansion of `finiteOddEigenvector`. -/
theorem finiteOddEigenvector_def (α : ℝ) (N : ℕ) :
    finiteOddEigenvector α N =
      JacobiOperator.finiteJacobiEigenvector jacobiAOdd (jacobiBOdd α) N := by
  unfold finiteOddEigenvector; rfl

theorem isHermitian_finiteEvenMat (α : ℝ) (N : ℕ) : (finiteEvenMat α N).IsHermitian := by
  rw [finiteEvenMat_def]; exact JacobiOperator.isHermitian_finiteJacobiMatrix _ _ _

theorem isHermitian_finiteOddMat (α : ℝ) (N : ℕ) : (finiteOddMat α N).IsHermitian := by
  rw [finiteOddMat_def]; exact JacobiOperator.isHermitian_finiteJacobiMatrix _ _ _

theorem finiteEvenEigenvalue_of_lt {α : ℝ} {N k : ℕ} (hk : k < N) :
    finiteEvenEigenvalue α N k =
      (isHermitian_finiteEvenMat α N).eigenvaluesInc ⟨k, by simpa using hk⟩ := by
  rw [finiteEvenEigenvalue_def, JacobiOperator.finiteJacobiEigenvalue_of_lt hk]; rfl

theorem finiteOddEigenvalue_of_lt {α : ℝ} {N k : ℕ} (hk : k < N) :
    finiteOddEigenvalue α N k =
      (isHermitian_finiteOddMat α N).eigenvaluesInc ⟨k, by simpa using hk⟩ := by
  rw [finiteOddEigenvalue_def, JacobiOperator.finiteJacobiEigenvalue_of_lt hk]; rfl

theorem orthonormal_finiteEvenEigenvector (α : ℝ) (N : ℕ) :
    Orthonormal ℝ (finiteEvenEigenvector α N) := by
  rw [finiteEvenEigenvector_def]; exact JacobiOperator.orthonormal_finiteJacobiEigenvector _ _ _

theorem orthonormal_finiteOddEigenvector (α : ℝ) (N : ℕ) :
    Orthonormal ℝ (finiteOddEigenvector α N) := by
  rw [finiteOddEigenvector_def]; exact JacobiOperator.orthonormal_finiteJacobiEigenvector _ _ _

theorem finiteEvenMat_mulVec_eigenvector (α : ℝ) (N : ℕ) (k : Fin N) :
    finiteEvenMat α N *ᵥ (finiteEvenEigenvector α N k).ofLp =
      finiteEvenEigenvalue α N k.1 • (finiteEvenEigenvector α N k).ofLp := by
  rw [finiteEvenMat_def, finiteEvenEigenvector_def, finiteEvenEigenvalue_def]
  exact JacobiOperator.finiteJacobiMatrix_mulVec_eigenvector _ _ N k

theorem finiteOddMat_mulVec_eigenvector (α : ℝ) (N : ℕ) (k : Fin N) :
    finiteOddMat α N *ᵥ (finiteOddEigenvector α N k).ofLp =
      finiteOddEigenvalue α N k.1 • (finiteOddEigenvector α N k).ofLp := by
  rw [finiteOddMat_def, finiteOddEigenvector_def, finiteOddEigenvalue_def]
  exact JacobiOperator.finiteJacobiMatrix_mulVec_eigenvector _ _ N k

theorem strictMono_finiteEvenEigenvalue (α : ℝ) (N : ℕ) :
    StrictMono (fun k : Fin N ↦ finiteEvenEigenvalue α N k.1) := fun j k hjk ↦ by
  simp only [finiteEvenEigenvalue_def]
  exact JacobiOperator.finiteJacobiEigenvalue_strictMono_idx
    (fun i _ ↦ jacobiAEven_ne_zero i) hjk k.2

theorem strictMono_finiteOddEigenvalue (α : ℝ) (N : ℕ) :
    StrictMono (fun k : Fin N ↦ finiteOddEigenvalue α N k.1) := fun j k hjk ↦ by
  simp only [finiteOddEigenvalue_def]
  exact JacobiOperator.finiteJacobiEigenvalue_strictMono_idx
    (fun i _ ↦ jacobiAOdd_ne_zero i) hjk k.2

/-- Exact finite-section spectral disjointness: for every `N : ℕ`, `finiteEvenMat α (N + 1)`
and `finiteOddMat α N` share no eigenvalues. -/
theorem finiteEvenMat_ne_finiteOddMat_eigenvalue {α : ℝ} {N : ℕ} {μ ν : ℝ}
    {u : Fin (N + 1) → ℝ} {v : Fin N → ℝ} (hu_ne : u ≠ 0) (hv_ne : v ≠ 0)
    (hu : finiteEvenMat α (N + 1) *ᵥ u = μ • u) (hv : finiteOddMat α N *ᵥ v = ν • v) :
    μ ≠ ν := by
  intro heq; subst heq
  cases N with
  | zero => exact hv_ne (Subsingleton.elim v 0)
  | succ M =>
    let N := M + 1
    let us : Fin N → ℝ := fun j ↦ u j.succ
    have hus_action : ∀ j : Fin N,
        (finiteOddMat α N *ᵥ us) j =
          μ * us j - if j.1 = 0 then jacobiAEven 0 * u 0 else 0 := fun j ↦ by
      have hjlt : j.1 < M + 1 := j.2
      have hjs : (j.succ : ℕ) = j.1 + 1 := Fin.val_succ j
      have hrow := congrFun hu j.succ
      rw [finiteEvenMat_def, JacobiOperator.finiteJacobiMatrix_mulVec, Pi.smul_apply,
        smul_eq_mul] at hrow
      rw [finiteOddMat_def, JacobiOperator.finiteJacobiMatrix_mulVec]
      have h0s : 0 < (j.succ : ℕ) := by omega
      rw [dite_eq_left h0s] at hrow
      have hdiag : jacobiBOdd α j.1 = jacobiBEven α (j.succ : ℕ) := by
        rw [jacobiBOdd_apply, jacobiBEven_apply, hjs]
      have hright :
          (if h₁ : j.1 + 1 < N then
              jacobiAOdd j.1 * us ⟨j.1 + 1, h₁⟩ else 0) =
            (if h₁ : (j.succ : ℕ) + 1 < M + 1 + 1 then
              jacobiAEven (j.succ : ℕ) * u ⟨(j.succ : ℕ) + 1, h₁⟩ else 0) := by
        by_cases h1 : j.1 + 1 < N
        · have h1s : (j.succ : ℕ) + 1 < M + 1 + 1 := by simp only [hjs, N]; omega
          rw [dite_eq_left h1, dite_eq_left h1s]
          have hidx : (⟨j.1 + 1, h1⟩ : Fin N).succ = ⟨(j.succ : ℕ) + 1, h1s⟩ :=
            Fin.ext (by simp)
          have ha_eq : jacobiAOdd j.1 = jacobiAEven (j.succ : ℕ) := by
            rw [hjs, jacobiAEven_succ, jacobiAOdd_apply]
          dsimp only [us]
          rw [hidx, ha_eq]
        · have h1s : ¬ (j.succ : ℕ) + 1 < M + 1 + 1 := by simp only [hjs, N] at *; omega
          rw [dite_eq_right h1, dite_eq_right h1s]
      by_cases hj0 : j.1 = 0
      · have h0g : ¬ 0 < j.1 := by omega
        rw [dite_eq_right h0g, zero_add, ite_eq_left hj0]
        have hi0 : (⟨(j.succ : ℕ) - 1, Nat.lt_trans (Nat.sub_lt h0s Nat.one_pos) j.succ.2⟩ :
            Fin (M + 1 + 1)) = 0 := Fin.ext (by simp [hj0])
        have ha0 : jacobiAEven ((j.succ : ℕ) - 1) = jacobiAEven 0 := by
          rw [show (j.succ : ℕ) - 1 = 0 by omega]
        dsimp only [us] at hright ⊢
        rw [hdiag, hright]
        rw [hi0, ha0] at hrow
        linarith
      · have hj_pos : 0 < j.1 := Nat.pos_of_ne_zero hj0
        rw [dite_eq_left hj_pos, ite_eq_right hj0, sub_zero]
        obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero hj0
        have hprev : (⟨j.1 - 1, Nat.lt_trans (Nat.sub_lt hj_pos Nat.one_pos) j.2⟩ : Fin N).succ =
            ⟨(j.succ : ℕ) - 1, Nat.lt_trans (Nat.sub_lt h0s Nat.one_pos) j.succ.2⟩ :=
          Fin.ext (by simp; omega)
        have ha_prev : jacobiAOdd (j.1 - 1) = jacobiAEven ((j.succ : ℕ) - 1) := by
          have hsub : (j.succ : ℕ) - 1 = r + 1 := by omega
          rw [hsub, jacobiAEven_succ, jacobiAOdd_apply]
        dsimp only [us] at hright ⊢
        rw [hprev, ha_prev, hdiag, hright]
        exact hrow
    have hQT : (finiteOddMat α N)ᵀ = finiteOddMat α N := by
      simpa using (isHermitian_finiteOddMat α N).eq
    have hsym : v ⬝ᵥ (finiteOddMat α N *ᵥ us) = (finiteOddMat α N *ᵥ v) ⬝ᵥ us := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, hQT]
    have hlhs : v ⬝ᵥ (finiteOddMat α N *ᵥ us) = μ * (v ⬝ᵥ us) - jacobiAEven 0 * u 0 * v 0 := by
      simp only [dotProduct, hus_action, mul_sub, Finset.sum_sub_distrib]
      congr 1
      · rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      · rw [Finset.sum_eq_single (0 : Fin N)]
        · simp [mul_comm]
        · intro j _ hj0
          have hjv : j.1 ≠ 0 := fun h ↦ hj0 (Fin.ext h)
          simp [hjv]
        · intro h0; exact absurd (Finset.mem_univ (0 : Fin N)) h0
    have hrhs : (finiteOddMat α N *ᵥ v) ⬝ᵥ us = μ * (v ⬝ᵥ us) := by
      rw [hv, smul_dotProduct, smul_eq_mul]
    have hprod0 : jacobiAEven 0 * u 0 * v 0 = 0 := by linarith
    rcases mul_eq_zero.mp hprod0 with h1 | hv0
    · have hu0 : u 0 = 0 := (mul_eq_zero.mp h1).resolve_left (jacobiAEven_ne_zero 0)
      rw [finiteEvenMat_def] at hu
      exact hu_ne (JacobiOperator.eq_zero_of_finiteJacobiMatrix_mulVec_eq_smul_of_zero
        (fun i _ ↦ jacobiAEven_ne_zero i) hu (Nat.zero_lt_succ _) hu0)
    · rw [finiteOddMat_def] at hv
      exact hv_ne (JacobiOperator.eq_zero_of_finiteJacobiMatrix_mulVec_eq_smul_of_zero
        (fun i _ ↦ jacobiAOdd_ne_zero i) hv (Nat.zero_lt_succ _) hv0)

theorem ne_finiteEvenEigenvalue_finiteOddEigenvalue (α : ℝ) (N : ℕ)
    (j : Fin (N + 1)) (k : Fin N) :
    finiteEvenEigenvalue α (N + 1) j.1 ≠ finiteOddEigenvalue α N k.1 := by
  have hu_ne : (finiteEvenEigenvector α (N + 1) j).ofLp ≠ 0 := by
    intro h0
    have hn := (orthonormal_finiteEvenEigenvector α (N + 1)).1 j
    have hz : finiteEvenEigenvector α (N + 1) j = 0 :=
      WithLp.ofLp_injective 2 (by simpa using h0)
    rw [hz, norm_zero] at hn
    exact zero_ne_one hn
  have hv_ne : (finiteOddEigenvector α N k).ofLp ≠ 0 := by
    intro h0
    have hn := (orthonormal_finiteOddEigenvector α N).1 k
    have hz : finiteOddEigenvector α N k = 0 := WithLp.ofLp_injective 2 (by simpa using h0)
    rw [hz, norm_zero] at hn
    exact zero_ne_one hn
  exact finiteEvenMat_ne_finiteOddMat_eigenvalue hu_ne hv_ne
    (finiteEvenMat_mulVec_eigenvector α (N + 1) j)
    (finiteOddMat_mulVec_eigenvector α N k)

/-- Eigenspace simplicity (multiplicity `1`) for `opEven α`. -/
theorem opEven_eigenvector_collinear {α : ℝ} {z : ℂ} (u v : (opEven α).domain)
    (hu_ne : (u : lp (fun _ : ℕ ↦ ℂ) 2) ≠ 0)
    (hu : opEven α u = z • (u : lp (fun _ : ℕ ↦ ℂ) 2))
    (hv : opEven α v = z • (v : lp (fun _ : ℕ ↦ ℂ) 2)) :
    ∃ c : ℂ, (v : lp (fun _ : ℕ ↦ ℂ) 2) = c • (u : lp (fun _ : ℕ ↦ ℂ) 2) := by
  have hu_dom : (u : lp (fun _ : ℕ ↦ ℂ) 2) ∈
      (JacobiOperator.maximalHalfLineJacobi jacobiAEven (jacobiBEven α)).domain := by
    simpa only [opEven_def] using u.2
  have hv_dom : (v : lp (fun _ : ℕ ↦ ℂ) 2) ∈
      (JacobiOperator.maximalHalfLineJacobi jacobiAEven (jacobiBEven α)).domain := by
    simpa only [opEven_def] using v.2
  have hu' : JacobiOperator.maximalHalfLineJacobi jacobiAEven (jacobiBEven α)
      ⟨(u : lp (fun _ : ℕ ↦ ℂ) 2), hu_dom⟩ = z • (u : lp (fun _ : ℕ ↦ ℂ) 2) := by
    rw [← pmap_congr_fun (opEven_def α) u.2 hu_dom]; exact hu
  have hv' : JacobiOperator.maximalHalfLineJacobi jacobiAEven (jacobiBEven α)
      ⟨(v : lp (fun _ : ℕ ↦ ℂ) 2), hv_dom⟩ = z • (v : lp (fun _ : ℕ ↦ ℂ) 2) := by
    rw [← pmap_congr_fun (opEven_def α) v.2 hv_dom]; exact hv
  exact JacobiOperator.maximalHalfLineJacobi_eigenvector_collinear
    (jacobiBEven α) jacobiAEven_ne_zero ⟨_, hu_dom⟩ ⟨_, hv_dom⟩ hu_ne hu' hv'

/-- Eigenspace simplicity (multiplicity `1`) for `opOdd α`. -/
theorem opOdd_eigenvector_collinear {α : ℝ} {z : ℂ} (u v : (opOdd α).domain)
    (hu_ne : (u : lp (fun _ : ℕ ↦ ℂ) 2) ≠ 0)
    (hu : opOdd α u = z • (u : lp (fun _ : ℕ ↦ ℂ) 2))
    (hv : opOdd α v = z • (v : lp (fun _ : ℕ ↦ ℂ) 2)) :
    ∃ c : ℂ, (v : lp (fun _ : ℕ ↦ ℂ) 2) = c • (u : lp (fun _ : ℕ ↦ ℂ) 2) := by
  have hu_dom : (u : lp (fun _ : ℕ ↦ ℂ) 2) ∈
      (JacobiOperator.maximalHalfLineJacobi jacobiAOdd (jacobiBOdd α)).domain := by
    simpa only [opOdd_def] using u.2
  have hv_dom : (v : lp (fun _ : ℕ ↦ ℂ) 2) ∈
      (JacobiOperator.maximalHalfLineJacobi jacobiAOdd (jacobiBOdd α)).domain := by
    simpa only [opOdd_def] using v.2
  have hu' : JacobiOperator.maximalHalfLineJacobi jacobiAOdd (jacobiBOdd α)
      ⟨(u : lp (fun _ : ℕ ↦ ℂ) 2), hu_dom⟩ = z • (u : lp (fun _ : ℕ ↦ ℂ) 2) := by
    rw [← pmap_congr_fun (opOdd_def α) u.2 hu_dom]; exact hu
  have hv' : JacobiOperator.maximalHalfLineJacobi jacobiAOdd (jacobiBOdd α)
      ⟨(v : lp (fun _ : ℕ ↦ ℂ) 2), hv_dom⟩ = z • (v : lp (fun _ : ℕ ↦ ℂ) 2) := by
    rw [← pmap_congr_fun (opOdd_def α) v.2 hv_dom]; exact hv
  exact JacobiOperator.maximalHalfLineJacobi_eigenvector_collinear
    (jacobiBOdd α) jacobiAOdd_ne_zero ⟨_, hu_dom⟩ ⟨_, hv_dom⟩ hu_ne hu' hv'

theorem finiteEvenEigenvalue_down_tendsto {α : ℝ} (hα : 0 < α) (k : ℕ) :
    AntitoneOn (fun N ↦ finiteEvenEigenvalue α N k) {N : ℕ | k + 1 ≤ N} ∧
      Tendsto (fun N ↦ finiteEvenEigenvalue α N k) atTop
        (𝓝 ((opEven α).sortedEigenvalue k)) ∧
      ∀ N, k < N → (opEven α).sortedEigenvalue k ≤ finiteEvenEigenvalue α N k := by
  simpa only [opEven_def, finiteEvenEigenvalue_def] using
    JacobiOperator.finiteJacobiEigenvalue_down_tendsto
      jacobiAEven_ne_zero (C := Real.sqrt 2) abs_jacobiAEven_le (tendsto_jacobiBEven hα) k

theorem finiteOddEigenvalue_down_tendsto {α : ℝ} (hα : 0 < α) (k : ℕ) :
    AntitoneOn (fun N ↦ finiteOddEigenvalue α N k) {N : ℕ | k + 1 ≤ N} ∧
      Tendsto (fun N ↦ finiteOddEigenvalue α N k) atTop
        (𝓝 ((opOdd α).sortedEigenvalue k)) ∧
      ∀ N, k < N → (opOdd α).sortedEigenvalue k ≤ finiteOddEigenvalue α N k := by
  simpa only [opOdd_def, finiteOddEigenvalue_def] using
    JacobiOperator.finiteJacobiEigenvalue_down_tendsto
      jacobiAOdd_ne_zero (C := 1) abs_jacobiAOdd_le (tendsto_jacobiBOdd hα) k

/-- **Lemma 3 (`lemDiscSpec`)**: for every `α > 0`, `opEven α` and `opOdd α` have purely discrete
simple disjoint spectra, and for each 0-based index `k : ℕ`, their finite-section eigenvalues
decrease monotonically to `(opEven α).sortedEigenvalue k` and `(opOdd α).sortedEigenvalue k`. -/
theorem lemDiscSpec {α : ℝ} (hα : 0 < α) :
    (opEven α).HasCompactResolvent ∧
      (opOdd α).HasCompactResolvent ∧
      StrictMono (opEven α).sortedEigenvalue ∧
      StrictMono (opOdd α).sortedEigenvalue ∧
      (∀ {z : ℂ} (u v : (opEven α).domain), (u : lp (fun _ : ℕ ↦ ℂ) 2) ≠ 0 →
        opEven α u = z • (u : lp (fun _ : ℕ ↦ ℂ) 2) →
        opEven α v = z • (v : lp (fun _ : ℕ ↦ ℂ) 2) →
        ∃ c : ℂ, (v : lp (fun _ : ℕ ↦ ℂ) 2) = c • (u : lp (fun _ : ℕ ↦ ℂ) 2)) ∧
      (∀ {z : ℂ} (u v : (opOdd α).domain), (u : lp (fun _ : ℕ ↦ ℂ) 2) ≠ 0 →
        opOdd α u = z • (u : lp (fun _ : ℕ ↦ ℂ) 2) →
        opOdd α v = z • (v : lp (fun _ : ℕ ↦ ℂ) 2) →
        ∃ c : ℂ, (v : lp (fun _ : ℕ ↦ ℂ) 2) = c • (u : lp (fun _ : ℕ ↦ ℂ) 2)) ∧
      (∀ j k : ℕ, (opEven α).sortedEigenvalue j ≠ (opOdd α).sortedEigenvalue k) ∧
      (∀ k : ℕ,
        AntitoneOn (fun N ↦ finiteEvenEigenvalue α N k) {N : ℕ | k + 1 ≤ N} ∧
          Tendsto (fun N ↦ finiteEvenEigenvalue α N k) atTop
            (𝓝 ((opEven α).sortedEigenvalue k))) ∧
      (∀ k : ℕ,
        AntitoneOn (fun N ↦ finiteOddEigenvalue α N k) {N : ℕ | k + 1 ≤ N} ∧
          Tendsto (fun N ↦ finiteOddEigenvalue α N k) atTop
            (𝓝 ((opOdd α).sortedEigenvalue k))) :=
  ⟨hasCompactResolvent_opEven hα, hasCompactResolvent_opOdd hα,
    strictMono_sortedEigenvalue_opEven hα, strictMono_sortedEigenvalue_opOdd hα,
    fun u v ↦ opEven_eigenvector_collinear u v, fun u v ↦ opOdd_eigenvector_collinear u v,
    ne_sortedEigenvalue_opEven_opOdd hα,
    fun k ↦ ⟨(finiteEvenEigenvalue_down_tendsto hα k).1,
      (finiteEvenEigenvalue_down_tendsto hα k).2.1⟩,
    fun k ↦ ⟨(finiteOddEigenvalue_down_tendsto hα k).1,
      (finiteOddEigenvalue_down_tendsto hα k).2.1⟩⟩

private lemma jacobiBEven_quad_bound {α : ℝ} (n : ℕ) :
    α * (n : ℝ) ^ 2 + 2 ≤ jacobiBEven α n := by
  rw [jacobiBEven_apply]

private lemma jacobiBOdd_quad_bound {α : ℝ} (hα : 0 < α) (n : ℕ) :
    α * (n : ℝ) ^ 2 + 2 ≤ jacobiBOdd α n := by
  rw [jacobiBOdd_apply]
  have hsq : (n : ℝ) ^ 2 ≤ ((n + 1 : ℕ) : ℝ) ^ 2 := by
    push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) n]
  linarith [mul_le_mul_of_nonneg_left hsq hα.le]

/-- Operator-action (graph-norm) convergence for sign-aligned zero-padded finite-section
eigenvectors of any confining half-line Jacobi operator `J = maximalHalfLineJacobi a b`. -/
theorem tendsto_maximalHalfLineJacobi_padFinVecToLp_eigenvector {a b : ℕ → ℝ}
    (ha : ∀ n, a n ≠ 0) {C : ℝ} (hC : ∀ n, |a n| ≤ C) (hb : Tendsto b atTop atTop)
    {k : ℕ} {vSeq : ∀ N : ℕ, Fin N → ℝ} {ξ : ℕ → ℝ} {v : lp (fun _ : ℕ ↦ ℂ) 2}
    (hξ : ∀ N, ξ N = 1 ∨ ξ N = -1)
    (hv_norm : ∀ N : ℕ, k < N → ‖WithLp.toLp 2 (vSeq N)‖ = 1)
    (hv_eig : ∀ N : ℕ, k < N →
      JacobiOperator.finiteJacobiMatrix a b N *ᵥ vSeq N =
        JacobiOperator.finiteJacobiEigenvalue a b N k • vSeq N)
    (htend : Tendsto (fun N ↦ (ξ N : ℂ) • JacobiOperator.padFinVecToLp (vSeq N)) atTop (𝓝 v)) :
    Tendsto
      (fun N ↦ JacobiOperator.maximalHalfLineJacobi a b
        ⟨(ξ N : ℂ) • JacobiOperator.padFinVecToLp (vSeq N),
          Submodule.smul_mem _ _
            (JacobiOperator.padFinVecToLp_mem_maximalHalfLineJacobi_domain a b (vSeq N))⟩)
      atTop (𝓝 (((JacobiOperator.maximalHalfLineJacobi a b).sortedEigenvalue k : ℂ) • v)) := by
  let J := JacobiOperator.maximalHalfLineJacobi a b
  let lam := J.sortedEigenvalue k
  let seq : ℕ → lp (fun _ : ℕ ↦ ℂ) 2 :=
    fun N ↦ (ξ N : ℂ) • JacobiOperator.padFinVecToLp (vSeq N)
  have hC0 : 0 ≤ C := (abs_nonneg (a 0)).trans (hC 0)
  have hlam_ev : ∀ᶠ N : ℕ in atTop,
      JacobiOperator.finiteJacobiEigenvalue a b N k < lam + 1 := by
    have hdist := Metric.tendsto_atTop.mp
      (JacobiOperator.tendsto_finiteJacobiEigenvalue ha hC hb k) 1 zero_lt_one
    rw [Filter.eventually_atTop]
    obtain ⟨N₀, hN₀⟩ := hdist
    refine ⟨N₀, fun N hN ↦ ?_⟩
    have hd := hN₀ N hN
    rw [Real.dist_eq, abs_lt] at hd
    linarith
  have hb1_ev : Tendsto (fun N : ℕ ↦ b (N - 1) - (lam + 1)) atTop atTop :=
    (hb.comp (tendsto_sub_atTop_nat 1)).atTop_add tendsto_const_nhds
  have hb2_ev : Tendsto (fun N : ℕ ↦ b (N - 2) - (lam + 1)) atTop atTop :=
    (hb.comp (tendsto_sub_atTop_nat 2)).atTop_add tendsto_const_nhds
  have hprod_atTop :
      Tendsto (fun N : ℕ ↦ (b (N - 1) - (lam + 1)) * (b (N - 2) - (lam + 1))) atTop atTop :=
    hb1_ev.atTop_mul_atTop₀ hb2_ev
  have htail_zero :
      Tendsto (fun N : ℕ ↦
        C * (2 * C ^ 2 / ((b (N - 1) - (lam + 1)) * (b (N - 2) - (lam + 1))))) atTop (𝓝 0) := by
    simpa [mul_zero] using
      tendsto_const_nhds.mul (tendsto_const_nhds.div_atTop hprod_atTop)
  have hterm1 :
      Tendsto (fun N : ℕ ↦ (JacobiOperator.finiteJacobiEigenvalue a b N k : ℂ) • seq N)
        atTop (𝓝 ((lam : ℂ) • v)) :=
    ((Complex.continuous_ofReal.tendsto lam).comp
      (JacobiOperator.tendsto_finiteJacobiEigenvalue ha hC hb k)).smul htend
  let rem : ℕ → lp (fun _ : ℕ ↦ ℂ) 2 := fun N ↦
    if hN : 1 ≤ N then
      ((ξ N * (a (N - 1) * vSeq N ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩) : ℝ) : ℂ) •
        lp.single (E := fun _ : ℕ ↦ ℂ) 2 N (1 : ℂ)
    else 0
  have hrem_zero : Tendsto rem atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ htail_zero
    filter_upwards [eventually_gt_atTop (max k 2), hlam_ev,
      hb1_ev.eventually_gt_atTop 0, hb2_ev.eventually_gt_atTop 0]
      with N hNk2 hlamN hb1 hb2
    have hkN : k < N := lt_of_le_of_lt (le_max_left k 2) hNk2
    have hN2 : 2 ≤ N := by omega
    have hN1 : 1 ≤ N := by omega
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hN2
    have hlast_le :
        |vSeq N ⟨N - 1, Nat.sub_lt hN1 Nat.one_pos⟩| ≤
          2 * C ^ 2 / ((b (N - 1) - (lam + 1)) * (b (N - 2) - (lam + 1))) := by
      have hpos1 : 0 < b (N - 1) - JacobiOperator.finiteJacobiEigenvalue a b N k := by linarith
      have hpos0 : 0 < b (N - 2) - JacobiOperator.finiteJacobiEigenvalue a b N k := by linarith
      have hraw :
          |vSeq N ⟨N - 1, Nat.sub_lt hN1 Nat.one_pos⟩| ≤
            2 * C ^ 2 /
              ((b (N - 1) - JacobiOperator.finiteJacobiEigenvalue a b N k) *
                (b (N - 2) - JacobiOperator.finiteJacobiEigenvalue a b N k)) := by
        subst hm
        have heq_last :
            (⟨m + 2 - 1, Nat.sub_lt hN1 Nat.one_pos⟩ : Fin (m + 2)) = Fin.last (m + 1) := by
          ext; simp
        rw [heq_last]
        exact JacobiOperator.abs_last_eigenvector_le hC (hv_eig (m + 2) hkN)
          (hv_norm (m + 2) hkN).le hpos1 hpos0
      have hden_le :
          (b (N - 1) - (lam + 1)) * (b (N - 2) - (lam + 1)) ≤
            (b (N - 1) - JacobiOperator.finiteJacobiEigenvalue a b N k) *
              (b (N - 2) - JacobiOperator.finiteJacobiEigenvalue a b N k) :=
        mul_le_mul (by linarith) (by linarith) hb2.le hpos1.le
      exact hraw.trans (div_le_div_of_nonneg_left (by positivity) (mul_pos hb1 hb2) hden_le)
    have hξ_abs : |ξ N| = 1 := by rcases hξ N with h1 | h1 <;> simp [h1]
    have hnorm_single : ‖lp.single (E := fun _ : ℕ ↦ ℂ) 2 N (1 : ℂ)‖ = 1 := by
      simp [lp.norm_single]
    dsimp only [rem]
    rw [dite_eq_left hN1, norm_smul, hnorm_single, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_mul, abs_mul, hξ_abs, one_mul]
    exact mul_le_mul (hC (N - 1)) hlast_le (abs_nonneg _) hC0
  have heq_ev : ∀ᶠ N : ℕ in atTop,
      J ⟨seq N, Submodule.smul_mem _ _
        (JacobiOperator.padFinVecToLp_mem_maximalHalfLineJacobi_domain a b (vSeq N))⟩ =
        (JacobiOperator.finiteJacobiEigenvalue a b N k : ℂ) • seq N + rem N := by
    filter_upwards [eventually_gt_atTop (max k 1)] with N hNmax
    have hkN : k < N := lt_of_le_of_lt (le_max_left k 1) hNmax
    have hN1 : 1 ≤ N := by omega
    have hdom_raw := JacobiOperator.padFinVecToLp_mem_maximalHalfLineJacobi_domain a b (vSeq N)
    have hsub : (⟨seq N, Submodule.smul_mem _ _ hdom_raw⟩ : J.domain) =
        (ξ N : ℂ) • ⟨JacobiOperator.padFinVecToLp (vSeq N), hdom_raw⟩ := by
      ext n; rfl
    rw [hsub, LinearPMap.map_smul,
      JacobiOperator.maximalHalfLineJacobi_padFinVecToLp_eigenvector a b hN1
        (hv_eig N hkN) hdom_raw,
      smul_add, smul_smul, smul_smul,
      mul_comm (ξ N : ℂ) (JacobiOperator.finiteJacobiEigenvalue a b N k : ℂ)]
    dsimp only [seq, rem]
    rw [dite_eq_left hN1, Complex.ofReal_mul, Complex.ofReal_mul, smul_smul]
  dsimp only [J, lam, seq] at hterm1 heq_ev
  simpa only [add_zero] using (hterm1.add hrem_zero).congr' (heq_ev.mono fun _ h ↦ h.symm)

/-- Aligning the finite-section convergence limit directly to any specified real unit
eigenvector `v` of `maximalHalfLineJacobi a b` at eigenvalue `sortedEigenvalue k`. -/
theorem exists_sign_aligned_tendsto_to_real_eigenvector {a b : ℕ → ℝ} (ha : ∀ n, a n ≠ 0)
    {C : ℝ} (hC : ∀ n, |a n| ≤ C) {c₀ c₁ : ℝ} (hc₀ : 0 < c₀)
    (hb_quad : ∀ n : ℕ, c₀ * (n : ℝ) ^ 2 + c₁ ≤ b n) (k : ℕ)
    (vSeq : ∀ N : ℕ, Fin N → ℝ)
    (hv_norm : ∀ N : ℕ, k < N → ‖WithLp.toLp 2 (vSeq N)‖ = 1)
    (hv_eig : ∀ N : ℕ, k < N →
      JacobiOperator.finiteJacobiMatrix a b N *ᵥ vSeq N =
        JacobiOperator.finiteJacobiEigenvalue a b N k • vSeq N)
    (v : lp (fun _ : ℕ ↦ ℂ) 2) (hv_dom : v ∈ (JacobiOperator.maximalHalfLineJacobi a b).domain)
    (hv_norm1 : ‖v‖ = 1) (hv_real : ∀ n : ℕ, (v n).im = 0)
    (hv_eq : JacobiOperator.maximalHalfLineJacobi a b ⟨v, hv_dom⟩ =
      ((JacobiOperator.maximalHalfLineJacobi a b).sortedEigenvalue k : ℂ) • v) :
    ∃ ξ : ℕ → ℝ,
      (∀ N, ξ N = 1 ∨ ξ N = -1) ∧
        Tendsto (fun N ↦ (ξ N : ℂ) • JacobiOperator.padFinVecToLp (vSeq N)) atTop (𝓝 v) ∧
        Tendsto
          (fun N ↦ JacobiOperator.maximalHalfLineJacobi a b
            ⟨(ξ N : ℂ) • JacobiOperator.padFinVecToLp (vSeq N),
              Submodule.smul_mem _ _
                (JacobiOperator.padFinVecToLp_mem_maximalHalfLineJacobi_domain a b (vSeq N))⟩)
          atTop
          (𝓝 (((JacobiOperator.maximalHalfLineJacobi a b).sortedEigenvalue k : ℂ) • v)) := by
  have hb : Tendsto b atTop atTop := by
    have hq : Tendsto (fun n : ℕ ↦ c₀ * (n : ℝ) ^ 2 + c₁) atTop atTop :=
      ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
        tendsto_natCast_atTop_atTop |>.const_mul_atTop hc₀).atTop_add tendsto_const_nhds
    exact tendsto_atTop_mono hb_quad hq
  obtain ⟨ξ₀, w, hw_dom, hξ₀, hw_norm, hw_tend, hw_eq⟩ :=
    JacobiOperator.exists_sign_aligned_tendsto_finiteJacobiEigenvector ha hC hc₀ hb_quad k
      vSeq hv_norm hv_eig
  have hv_ne : v ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hv_norm1; exact zero_ne_one hv_norm1
  obtain ⟨c, hc⟩ := JacobiOperator.maximalHalfLineJacobi_eigenvector_collinear b ha
    ⟨v, hv_dom⟩ ⟨w, hw_dom⟩ hv_ne hv_eq hw_eq
  dsimp only at hc
  have hv0_ne : v 0 ≠ 0 :=
    JacobiOperator.maximalHalfLineJacobi_eigenvector_apply_zero_ne_zero b ha ⟨v, hv_dom⟩
      hv_ne hv_eq
  have hw_real : ∀ n : ℕ, (w n).im = 0 := fun n ↦ by
    have hcoord : Tendsto (fun N ↦ ((ξ₀ N : ℂ) • JacobiOperator.padFinVecToLp (vSeq N)) n)
        atTop (𝓝 (w n)) :=
      tendsto_iff_norm_sub_tendsto_zero.mpr <|
        squeeze_zero (fun _ ↦ norm_nonneg _)
          (fun N ↦ by
            simpa [lp.coeFn_sub] using lp.norm_apply_le_norm (by norm_num)
              ((ξ₀ N : ℂ) • JacobiOperator.padFinVecToLp (vSeq N) - w) n)
          (tendsto_iff_norm_sub_tendsto_zero.mp hw_tend)
    have him0 : ∀ N : ℕ,
        (((ξ₀ N : ℂ) • JacobiOperator.padFinVecToLp (vSeq N)) n).im = 0 := fun N ↦ by
      rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero]
      by_cases hn : n < N
      · rw [JacobiOperator.padFinVecToLp_apply_lt _ hn, Complex.ofReal_im, mul_zero]
      · rw [JacobiOperator.padFinVecToLp_apply_ge _ (Nat.le_of_not_lt hn), Complex.zero_im,
          mul_zero]
    have him_t := (Complex.continuous_im.tendsto (w n)).comp hcoord
    exact tendsto_nhds_unique him_t (tendsto_const_nhds.congr fun N ↦ (him0 N).symm)
  have hc_im : c.im = 0 := by
    have h0 := congrArg (fun g : lp (fun _ : ℕ ↦ ℂ) 2 ↦ (g 0).im) hc
    rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, Complex.mul_im, hw_real 0, hv_real 0,
      mul_zero, zero_add] at h0
    have hv0_re_ne : (v 0).re ≠ 0 := fun hre ↦
      hv0_ne (Complex.ext hre (hv_real 0))
    exact (mul_eq_zero.mp h0.symm).resolve_right hv0_re_ne
  have hc_norm : ‖c‖ = 1 := by
    have hn := congrArg norm hc
    rw [hw_norm, norm_smul, hv_norm1, mul_one] at hn
    exact hn.symm
  have hc_pm : c = 1 ∨ c = -1 := by
    have hc_real : c = (c.re : ℂ) := Complex.ext rfl hc_im
    rw [hc_real, Complex.norm_real, Real.norm_eq_abs, abs_eq zero_le_one] at hc_norm
    rcases hc_norm with h1 | h1 <;> [exact Or.inl (by rw [hc_real, h1, Complex.ofReal_one]);
      exact Or.inr (by rw [hc_real, h1, Complex.ofReal_neg, Complex.ofReal_one])]
  let s : ℝ := if c = 1 then 1 else -1
  have hs_pm : s = 1 ∨ s = -1 := by
    dsimp only [s]; split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
  have hs_eq : (s : ℂ) • w = v := by
    rcases hc_pm with rfl | rfl
    · simp [s, hc]
    · have hne : (-1 : ℂ) ≠ 1 := by norm_num
      simp [s, hne, hc]
  refine ⟨fun N ↦ s * ξ₀ N, fun N ↦ ?_, ?_, ?_⟩
  · rcases hs_pm with h1 | h1 <;> rcases hξ₀ N with h2 | h2 <;> simp [h1, h2]
  · have ht : Tendsto (fun N ↦ (s : ℂ) • ((ξ₀ N : ℂ) • JacobiOperator.padFinVecToLp (vSeq N)))
        atTop (𝓝 ((s : ℂ) • w)) := tendsto_const_nhds.smul hw_tend
    simpa only [hs_eq, Complex.ofReal_mul, mul_smul] using ht
  · refine tendsto_maximalHalfLineJacobi_padFinVecToLp_eigenvector ha hC hb (fun N ↦ ?_)
      hv_norm hv_eig ?_
    · rcases hs_pm with h1 | h1 <;> rcases hξ₀ N with h2 | h2 <;> simp [h1, h2]
    · have ht : Tendsto (fun N ↦ (s : ℂ) • ((ξ₀ N : ℂ) • JacobiOperator.padFinVecToLp (vSeq N)))
          atTop (𝓝 ((s : ℂ) • w)) := tendsto_const_nhds.smul hw_tend
      simpa only [hs_eq, Complex.ofReal_mul, mul_smul] using ht

theorem padFinVecToLp_mem_opEven_domain (α : ℝ) {N : ℕ} (v : Fin N → ℝ) :
    JacobiOperator.padFinVecToLp v ∈ (opEven α).domain := by
  rw [opEven_def]
  exact JacobiOperator.padFinVecToLp_mem_maximalHalfLineJacobi_domain _ _ v

theorem padFinVecToLp_mem_opOdd_domain (α : ℝ) {N : ℕ} (v : Fin N → ℝ) :
    JacobiOperator.padFinVecToLp v ∈ (opOdd α).domain := by
  rw [opOdd_def]
  exact JacobiOperator.padFinVecToLp_mem_maximalHalfLineJacobi_domain _ _ v

/-- **Lemma 4 (`lemEigVec`, even sector)**: sign-aligned `ℓ²(ℕ; ℂ)` and graph-norm convergence
of finite-section unit eigenvectors of `B_α^E(N)` to a real unit eigenvector of `opEven α`. -/
theorem lemEigVec_even {α : ℝ} (hα : 0 < α) (k : ℕ) (vSeq : ∀ N : ℕ, Fin N → ℝ)
    (hv_norm : ∀ N : ℕ, k < N → ‖WithLp.toLp 2 (vSeq N)‖ = 1)
    (hv_eig : ∀ N : ℕ, k < N →
      finiteEvenMat α N *ᵥ vSeq N = finiteEvenEigenvalue α N k • vSeq N) :
    ∃ (ξ : ℕ → ℝ) (v : lp (fun _ : ℕ ↦ ℂ) 2) (hv_dom : v ∈ (opEven α).domain),
      (∀ N, ξ N = 1 ∨ ξ N = -1) ∧
        ‖v‖ = 1 ∧
        (∀ n : ℕ, (v n).im = 0) ∧
        Tendsto (fun N ↦ (ξ N : ℂ) • JacobiOperator.padFinVecToLp (vSeq N)) atTop (𝓝 v) ∧
        opEven α ⟨v, hv_dom⟩ = ((opEven α).sortedEigenvalue k : ℂ) • v ∧
        Tendsto
          (fun N ↦ opEven α
            ⟨(ξ N : ℂ) • JacobiOperator.padFinVecToLp (vSeq N),
              Submodule.smul_mem _ _ (padFinVecToLp_mem_opEven_domain α (vSeq N))⟩)
          atTop (𝓝 (((opEven α).sortedEigenvalue k : ℂ) • v)) := by
  have hb := tendsto_jacobiBEven hα
  have hv_eig' : ∀ N : ℕ, k < N →
      JacobiOperator.finiteJacobiMatrix jacobiAEven (jacobiBEven α) N *ᵥ vSeq N =
        JacobiOperator.finiteJacobiEigenvalue jacobiAEven (jacobiBEven α) N k • vSeq N :=
    fun N hN ↦ by simpa only [finiteEvenMat_def, finiteEvenEigenvalue_def] using hv_eig N hN
  obtain ⟨ξ, v, hv_dom, hξ, hv_n1, hv_tend, hv_eq⟩ :=
    JacobiOperator.exists_sign_aligned_tendsto_finiteJacobiEigenvector
      jacobiAEven_ne_zero abs_jacobiAEven_le hα jacobiBEven_quad_bound k
      vSeq hv_norm hv_eig'
  have hv_real : ∀ n : ℕ, (v n).im = 0 := fun n ↦ by
    have hcoord : Tendsto (fun N ↦ ((ξ N : ℂ) • JacobiOperator.padFinVecToLp (vSeq N)) n)
        atTop (𝓝 (v n)) :=
      tendsto_iff_norm_sub_tendsto_zero.mpr <|
        squeeze_zero (fun _ ↦ norm_nonneg _)
          (fun N ↦ by
            simpa [lp.coeFn_sub] using lp.norm_apply_le_norm (by norm_num)
              ((ξ N : ℂ) • JacobiOperator.padFinVecToLp (vSeq N) - v) n)
          (tendsto_iff_norm_sub_tendsto_zero.mp hv_tend)
    have him0 : ∀ N : ℕ,
        (((ξ N : ℂ) • JacobiOperator.padFinVecToLp (vSeq N)) n).im = 0 := fun N ↦ by
      rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero]
      by_cases hn : n < N
      · rw [JacobiOperator.padFinVecToLp_apply_lt _ hn, Complex.ofReal_im, mul_zero]
      · rw [JacobiOperator.padFinVecToLp_apply_ge _ (Nat.le_of_not_lt hn), Complex.zero_im,
          mul_zero]
    exact tendsto_nhds_unique ((Complex.continuous_im.tendsto (v n)).comp hcoord)
      (tendsto_const_nhds.congr fun N ↦ (him0 N).symm)
  have hgraph := tendsto_maximalHalfLineJacobi_padFinVecToLp_eigenvector
    jacobiAEven_ne_zero abs_jacobiAEven_le hb hξ hv_norm hv_eig' hv_tend
  have hv_dom' : v ∈ (opEven α).domain := by rwa [opEven_def]
  have hv_eq' : opEven α ⟨v, hv_dom'⟩ = ((opEven α).sortedEigenvalue k : ℂ) • v := by
    rw [pmap_congr_fun (opEven_def α) hv_dom' hv_dom]
    simpa only [opEven_def] using hv_eq
  have hgraph' :
      Tendsto
        (fun N ↦ opEven α
          ⟨(ξ N : ℂ) • JacobiOperator.padFinVecToLp (vSeq N),
            Submodule.smul_mem _ _ (padFinVecToLp_mem_opEven_domain α (vSeq N))⟩)
        atTop (𝓝 (((opEven α).sortedEigenvalue k : ℂ) • v)) := by
    have heq_f : ∀ N : ℕ,
        (opEven α
          ⟨(ξ N : ℂ) • JacobiOperator.padFinVecToLp (vSeq N),
            Submodule.smul_mem _ _ (padFinVecToLp_mem_opEven_domain α (vSeq N))⟩ :
          lp (fun _ : ℕ ↦ ℂ) 2) =
        JacobiOperator.maximalHalfLineJacobi jacobiAEven (jacobiBEven α)
          ⟨(ξ N : ℂ) • JacobiOperator.padFinVecToLp (vSeq N),
            Submodule.smul_mem _ _
              (JacobiOperator.padFinVecToLp_mem_maximalHalfLineJacobi_domain _ _ (vSeq N))⟩ :=
      fun N ↦ pmap_congr_fun (opEven_def α) _ _
    simpa only [opEven_def] using hgraph.congr fun N ↦ (heq_f N).symm
  exact ⟨ξ, v, hv_dom', hξ, hv_n1, hv_real, hv_tend, hv_eq', hgraph'⟩

/-- **Lemma 4 (`lemEigVec`, odd sector)**: sign-aligned `ℓ²(ℕ; ℂ)` and graph-norm convergence of
finite-section unit eigenvectors of `B_α^O(N)` to a real unit eigenvector of `opOdd α`. -/
theorem lemEigVec_odd {α : ℝ} (hα : 0 < α) (k : ℕ) (vSeq : ∀ N : ℕ, Fin N → ℝ)
    (hv_norm : ∀ N : ℕ, k < N → ‖WithLp.toLp 2 (vSeq N)‖ = 1)
    (hv_eig : ∀ N : ℕ, k < N →
      finiteOddMat α N *ᵥ vSeq N = finiteOddEigenvalue α N k • vSeq N) :
    ∃ (ξ : ℕ → ℝ) (v : lp (fun _ : ℕ ↦ ℂ) 2) (hv_dom : v ∈ (opOdd α).domain),
      (∀ N, ξ N = 1 ∨ ξ N = -1) ∧
        ‖v‖ = 1 ∧
        (∀ n : ℕ, (v n).im = 0) ∧
        Tendsto (fun N ↦ (ξ N : ℂ) • JacobiOperator.padFinVecToLp (vSeq N)) atTop (𝓝 v) ∧
        opOdd α ⟨v, hv_dom⟩ = ((opOdd α).sortedEigenvalue k : ℂ) • v ∧
        Tendsto
          (fun N ↦ opOdd α
            ⟨(ξ N : ℂ) • JacobiOperator.padFinVecToLp (vSeq N),
              Submodule.smul_mem _ _ (padFinVecToLp_mem_opOdd_domain α (vSeq N))⟩)
          atTop (𝓝 (((opOdd α).sortedEigenvalue k : ℂ) • v)) := by
  have hb := tendsto_jacobiBOdd hα
  have hv_eig' : ∀ N : ℕ, k < N →
      JacobiOperator.finiteJacobiMatrix jacobiAOdd (jacobiBOdd α) N *ᵥ vSeq N =
        JacobiOperator.finiteJacobiEigenvalue jacobiAOdd (jacobiBOdd α) N k • vSeq N :=
    fun N hN ↦ by simpa only [finiteOddMat_def, finiteOddEigenvalue_def] using hv_eig N hN
  obtain ⟨ξ, v, hv_dom, hξ, hv_n1, hv_tend, hv_eq⟩ :=
    JacobiOperator.exists_sign_aligned_tendsto_finiteJacobiEigenvector
      jacobiAOdd_ne_zero abs_jacobiAOdd_le hα (jacobiBOdd_quad_bound hα) k
      vSeq hv_norm hv_eig'
  have hv_real : ∀ n : ℕ, (v n).im = 0 := fun n ↦ by
    have hcoord : Tendsto (fun N ↦ ((ξ N : ℂ) • JacobiOperator.padFinVecToLp (vSeq N)) n)
        atTop (𝓝 (v n)) :=
      tendsto_iff_norm_sub_tendsto_zero.mpr <|
        squeeze_zero (fun _ ↦ norm_nonneg _)
          (fun N ↦ by
            simpa [lp.coeFn_sub] using lp.norm_apply_le_norm (by norm_num)
              ((ξ N : ℂ) • JacobiOperator.padFinVecToLp (vSeq N) - v) n)
          (tendsto_iff_norm_sub_tendsto_zero.mp hv_tend)
    have him0 : ∀ N : ℕ,
        (((ξ N : ℂ) • JacobiOperator.padFinVecToLp (vSeq N)) n).im = 0 := fun N ↦ by
      rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero]
      by_cases hn : n < N
      · rw [JacobiOperator.padFinVecToLp_apply_lt _ hn, Complex.ofReal_im, mul_zero]
      · rw [JacobiOperator.padFinVecToLp_apply_ge _ (Nat.le_of_not_lt hn), Complex.zero_im,
          mul_zero]
    exact tendsto_nhds_unique ((Complex.continuous_im.tendsto (v n)).comp hcoord)
      (tendsto_const_nhds.congr fun N ↦ (him0 N).symm)
  have hgraph := tendsto_maximalHalfLineJacobi_padFinVecToLp_eigenvector
    jacobiAOdd_ne_zero abs_jacobiAOdd_le hb hξ hv_norm hv_eig' hv_tend
  have hv_dom' : v ∈ (opOdd α).domain := by rwa [opOdd_def]
  have hv_eq' : opOdd α ⟨v, hv_dom'⟩ = ((opOdd α).sortedEigenvalue k : ℂ) • v := by
    rw [pmap_congr_fun (opOdd_def α) hv_dom' hv_dom]
    simpa only [opOdd_def] using hv_eq
  have hgraph' :
      Tendsto
        (fun N ↦ opOdd α
          ⟨(ξ N : ℂ) • JacobiOperator.padFinVecToLp (vSeq N),
            Submodule.smul_mem _ _ (padFinVecToLp_mem_opOdd_domain α (vSeq N))⟩)
        atTop (𝓝 (((opOdd α).sortedEigenvalue k : ℂ) • v)) := by
    have heq_f : ∀ N : ℕ,
        (opOdd α
          ⟨(ξ N : ℂ) • JacobiOperator.padFinVecToLp (vSeq N),
            Submodule.smul_mem _ _ (padFinVecToLp_mem_opOdd_domain α (vSeq N))⟩ :
          lp (fun _ : ℕ ↦ ℂ) 2) =
        JacobiOperator.maximalHalfLineJacobi jacobiAOdd (jacobiBOdd α)
          ⟨(ξ N : ℂ) • JacobiOperator.padFinVecToLp (vSeq N),
            Submodule.smul_mem _ _
              (JacobiOperator.padFinVecToLp_mem_maximalHalfLineJacobi_domain _ _ (vSeq N))⟩ :=
      fun N ↦ pmap_congr_fun (opOdd_def α) _ _
    simpa only [opOdd_def] using hgraph.congr fun N ↦ (heq_f N).symm
  exact ⟨ξ, v, hv_dom', hξ, hv_n1, hv_real, hv_tend, hv_eq', hgraph'⟩

/-- **Lemma 4 (`lemEigVec`, combined statement)** for both `opOdd α` and `opEven α`. -/
theorem lemEigVec {α : ℝ} (hα : 0 < α) (k : ℕ) :
    (∀ (vSeq : ∀ N : ℕ, Fin N → ℝ),
      (∀ N : ℕ, k < N → ‖WithLp.toLp 2 (vSeq N)‖ = 1) →
      (∀ N : ℕ, k < N → finiteOddMat α N *ᵥ vSeq N = finiteOddEigenvalue α N k • vSeq N) →
      ∃ (ξ : ℕ → ℝ) (v : lp (fun _ : ℕ ↦ ℂ) 2) (hv_dom : v ∈ (opOdd α).domain),
        (∀ N, ξ N = 1 ∨ ξ N = -1) ∧ ‖v‖ = 1 ∧ (∀ n : ℕ, (v n).im = 0) ∧
          Tendsto (fun N ↦ (ξ N : ℂ) • JacobiOperator.padFinVecToLp (vSeq N)) atTop (𝓝 v) ∧
          opOdd α ⟨v, hv_dom⟩ = ((opOdd α).sortedEigenvalue k : ℂ) • v) ∧
    (∀ (wSeq : ∀ N : ℕ, Fin N → ℝ),
      (∀ N : ℕ, k < N → ‖WithLp.toLp 2 (wSeq N)‖ = 1) →
      (∀ N : ℕ, k < N → finiteEvenMat α N *ᵥ wSeq N = finiteEvenEigenvalue α N k • wSeq N) →
      ∃ (ξ : ℕ → ℝ) (w : lp (fun _ : ℕ ↦ ℂ) 2) (hw_dom : w ∈ (opEven α).domain),
        (∀ N, ξ N = 1 ∨ ξ N = -1) ∧ ‖w‖ = 1 ∧ (∀ n : ℕ, (w n).im = 0) ∧
          Tendsto (fun N ↦ (ξ N : ℂ) • JacobiOperator.padFinVecToLp (wSeq N)) atTop (𝓝 w) ∧
          opEven α ⟨w, hw_dom⟩ = ((opEven α).sortedEigenvalue k : ℂ) • w) :=
  ⟨fun vSeq h1 h2 ↦
      let ⟨ξ, v, hv_dom, hξ, hn, hr, ht, heq, _⟩ := lemEigVec_odd hα k vSeq h1 h2
      ⟨ξ, v, hv_dom, hξ, hn, hr, ht, heq⟩,
   fun wSeq h1 h2 ↦
      let ⟨ξ, w, hw_dom, hξ, hn, hr, ht, heq, _⟩ := lemEigVec_even hα k wSeq h1 h2
      ⟨ξ, w, hw_dom, hξ, hn, hr, ht, heq⟩⟩

end JacobiFiniteSection

end Papers.arxiv_2304_13239
