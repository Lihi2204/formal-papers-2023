module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qingwen Wang, Ying Jiang, Shiguang Feng,
   Lvzhou Li, "Universal approach to deterministic spatial search via alternating quantum
   walks", arXiv:2307.16133v4, https://arxiv.org/abs/2307.16133. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_16133.DeterministicSearch

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Deterministic Spatial Search on Complete Bipartite Graphs (Theorem 3)

Formalizes Theorem 3 (`main.tex:384-441`) from Wang, Jiang, Feng, and Li (`arXiv:2307.16133v4`)
unconditionally for **all** `N₁ ≥ 1, N₂ ≥ 1` on `completeBipartiteGraph (Fin N₁) (Fin N₂)` using
the adjacency matrix `A` as Hamiltonian, together with the spectral identities (`main.tex:391-429`)
and a proof that the paper's fixed-time unnumbered equation (`t = π / √(N₁ N₂)`, `main.tex:434`)
fails at `N₁ = 2` (repaired unconditionally via a 1-oracle-call sequence `W(π/2) S(π) W(π/4)`).

## Main definitions

* `Papers.arxiv_2307_16133.bipartiteLeftState` / `bipartiteRightState`: uniform superposition
  states `|s₁⟩`, `|s₂⟩` on the two parts `V₁ = Fin N₁` and `V₂ = Fin N₂`.
* `Papers.arxiv_2307_16133.bipartiteEtaPlus` / `bipartiteEtaMinus`: normalized adjacency
  eigenvectors `|η_+⟩`, `|η_-⟩` with eigenvalues `± √(N₁ N₂)` (`main.tex:398-401`).

## Main results

* `Papers.arxiv_2307_16133.bipartite_adj_action_left_right`: `A |s₁⟩ = √(N₁ N₂) |s₂⟩`,
  `A |s₂⟩ = √(N₁ N₂) |s₁⟩`, and `A |η_±⟩ = ± √(N₁ N₂) |η_±⟩` (`main.tex:391-401`).
* `Papers.arxiv_2307_16133.bipartite_walkOp_pi_div_sqrt_eq_phaseOp`: `main.tex:428`,
  `exp(-i A π / √(N₁ N₂))` acts as `I - 2 |s₁⟩⟨s₁|` on `span{|s₁⟩, |m⟩}`.
* `Papers.arxiv_2307_16133.eq31_fixed_time_counterexample_two`: fixed-time schedule
  (`main.tex:434`) fails at `N₁ = 2` for every `N₂ ≥ 1` and every `p, γ, θ`.
* `Papers.arxiv_2307_16133.bipartite_search_two_left`: unconditional deterministic solution at
  `N₁ = 2` (`W(π/2) S(π) W(π/4) |s₁⟩ = -|m⟩`, `p = 2`, 1 nontrivial oracle call).
* `Papers.arxiv_2307_16133.theorem3_completeBipartite`: **Theorem 3** unconditionally for all
  `N₁ ≥ 1, N₂ ≥ 1`, with marked-vertex-independent schedules on `V₁` and `V₂` whose total query
  count satisfies `p₁ + p₂ ≤ C * √(N₁ + N₂)` and exact measurement probability `1`.
-/

public section

open scoped BigOperators ComplexConjugate Matrix InnerProductSpace
open Cslib.Quantum

namespace Papers.arxiv_2307_16133

/-! ### 1. Bipartite Part States and Adjacency Spectral Action (Eqs. (25)–(30)) -/

section BipartiteSpectrum

/-- Decidable adjacency instance for `completeBipartiteGraph (Fin N₁) (Fin N₂)`. -/
local instance instDecidableRelCompleteBipartite (N₁ N₂ : ℕ) :
    DecidableRel (completeBipartiteGraph (Fin N₁) (Fin N₂)).Adj := fun u v ↦ by
  simp only [completeBipartiteGraph_adj]
  infer_instance

/-- Uniform superposition `|s₁⟩` over the left part `V₁ = Fin N₁` of `K(N₁, N₂)`
(`main.tex:421`). -/
noncomputable def bipartiteLeftState (N₁ N₂ : ℕ) : EuclideanSpace ℂ (Fin N₁ ⊕ Fin N₂) :=
  WithLp.toLp 2 fun v ↦ match v with
    | Sum.inl _ => ((Real.sqrt (N₁ : ℝ))⁻¹ : ℂ)
    | Sum.inr _ => 0

/-- Uniform superposition `|s₂⟩` over the right part `V₂ = Fin N₂` of `K(N₁, N₂)`. -/
noncomputable def bipartiteRightState (N₁ N₂ : ℕ) : EuclideanSpace ℂ (Fin N₁ ⊕ Fin N₂) :=
  WithLp.toLp 2 fun v ↦ match v with
    | Sum.inl _ => 0
    | Sum.inr _ => ((Real.sqrt (N₂ : ℝ))⁻¹ : ℂ)

/-- Eigenvector `|η_+⟩ = (|s₁⟩ + |s₂⟩) / √2` with eigenvalue `+√(N₁ N₂)`
(`main.tex:399`). -/
noncomputable def bipartiteEtaPlus (N₁ N₂ : ℕ) : EuclideanSpace ℂ (Fin N₁ ⊕ Fin N₂) :=
  ((Real.sqrt 2)⁻¹ : ℂ) • (bipartiteLeftState N₁ N₂ + bipartiteRightState N₁ N₂)

/-- Eigenvector `|η_-⟩ = (|s₁⟩ - |s₂⟩) / √2` with eigenvalue `-√(N₁ N₂)`
(`main.tex:399`). -/
noncomputable def bipartiteEtaMinus (N₁ N₂ : ℕ) : EuclideanSpace ℂ (Fin N₁ ⊕ Fin N₂) :=
  ((Real.sqrt 2)⁻¹ : ℂ) • (bipartiteLeftState N₁ N₂ - bipartiteRightState N₁ N₂)

@[simp]
theorem bipartiteLeftState_inl (N₁ N₂ : ℕ) (i : Fin N₁) :
    (bipartiteLeftState N₁ N₂).ofLp (Sum.inl i) = ((Real.sqrt (N₁ : ℝ))⁻¹ : ℂ) := by rfl

@[simp]
theorem bipartiteLeftState_inr (N₁ N₂ : ℕ) (j : Fin N₂) :
    (bipartiteLeftState N₁ N₂).ofLp (Sum.inr j) = 0 := by rfl

@[simp]
theorem bipartiteRightState_inl (N₁ N₂ : ℕ) (i : Fin N₁) :
    (bipartiteRightState N₁ N₂).ofLp (Sum.inl i) = 0 := by rfl

@[simp]
theorem bipartiteRightState_inr (N₁ N₂ : ℕ) (j : Fin N₂) :
    (bipartiteRightState N₁ N₂).ofLp (Sum.inr j) = ((Real.sqrt (N₂ : ℝ))⁻¹ : ℂ) := by rfl

theorem norm_bipartiteLeftState {N₁ N₂ : ℕ} (hN₁ : 0 < N₁) :
    ‖bipartiteLeftState N₁ N₂‖ = 1 := by
  have hpos : (0 : ℝ) < (N₁ : ℝ) := Nat.cast_pos.mpr hN₁
  have hsq : ‖bipartiteLeftState N₁ N₂‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]
    have hnorm : ‖((Real.sqrt (N₁ : ℝ))⁻¹ : ℂ)‖ ^ 2 = (N₁ : ℝ)⁻¹ := by
      rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
        inv_pow, Real.sq_sqrt hpos.le]
    simp only [bipartiteLeftState_inl, bipartiteLeftState_inr, hnorm, norm_zero, zero_pow,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, Finset.sum_const_zero, add_zero,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_inv_cancel₀ hpos.ne'
  nlinarith [norm_nonneg (bipartiteLeftState N₁ N₂)]

theorem norm_bipartiteRightState {N₁ N₂ : ℕ} (hN₂ : 0 < N₂) :
    ‖bipartiteRightState N₁ N₂‖ = 1 := by
  have hpos : (0 : ℝ) < (N₂ : ℝ) := Nat.cast_pos.mpr hN₂
  have hsq : ‖bipartiteRightState N₁ N₂‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]
    have hnorm : ‖((Real.sqrt (N₂ : ℝ))⁻¹ : ℂ)‖ ^ 2 = (N₂ : ℝ)⁻¹ := by
      rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
        inv_pow, Real.sq_sqrt hpos.le]
    simp only [bipartiteRightState_inl, bipartiteRightState_inr, hnorm, norm_zero, zero_pow,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, Finset.sum_const_zero, zero_add,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_inv_cancel₀ hpos.ne'
  nlinarith [norm_nonneg (bipartiteRightState N₁ N₂)]

theorem inner_bipartiteLeft_right (N₁ N₂ : ℕ) :
    ⟪bipartiteLeftState N₁ N₂, bipartiteRightState N₁ N₂⟫_ℂ = 0 := by
  rw [PiLp.inner_apply, Fintype.sum_sum_type]
  simp [bipartiteLeftState_inl, bipartiteLeftState_inr, bipartiteRightState_inl,
    bipartiteRightState_inr]

theorem inner_ket_inl_bipartiteLeftState (N₁ N₂ : ℕ) (i : Fin N₁) :
    ⟪ket (Sum.inl i : Fin N₁ ⊕ Fin N₂), bipartiteLeftState N₁ N₂⟫_ℂ =
      ((Real.sqrt (N₁ : ℝ))⁻¹ : ℂ) := by
  rw [PiLp.inner_apply]
  simp [ket_apply, bipartiteLeftState_inl]

theorem inner_ket_inr_bipartiteRightState (N₁ N₂ : ℕ) (j : Fin N₂) :
    ⟪ket (Sum.inr j : Fin N₁ ⊕ Fin N₂), bipartiteRightState N₁ N₂⟫_ℂ =
      ((Real.sqrt (N₂ : ℝ))⁻¹ : ℂ) := by
  rw [PiLp.inner_apply]
  simp [ket_apply, bipartiteRightState_inr]

/-- The complex adjacency matrix of `completeBipartiteGraph (Fin N₁) (Fin N₂)` is Hermitian. -/
theorem isHermitian_completeBipartite_adjMatrix (N₁ N₂ : ℕ) :
    ((completeBipartiteGraph (Fin N₁) (Fin N₂)).adjMatrix ℂ).IsHermitian := by
  ext u v
  simp [Matrix.conjTranspose_apply, SimpleGraph.adjMatrix_apply, SimpleGraph.adj_comm]

/-- **Unnumbered Eqs. (`main.tex:391-401`)**: Action of the adjacency matrix `A` of `K(N₁, N₂)` on
`|s₁⟩`, `|s₂⟩`, `|η_+⟩`, and `|η_-⟩`. -/
theorem bipartite_adj_action_left_right {N₁ N₂ : ℕ} (hN₁ : 0 < N₁) (hN₂ : 0 < N₂) :
    let A := (completeBipartiteGraph (Fin N₁) (Fin N₂)).adjMatrix ℂ
    let ω : ℝ := Real.sqrt ((N₁ : ℝ) * (N₂ : ℝ))
    Matrix.toEuclideanLin A (bipartiteLeftState N₁ N₂) = (ω : ℂ) • bipartiteRightState N₁ N₂ ∧
    Matrix.toEuclideanLin A (bipartiteRightState N₁ N₂) = (ω : ℂ) • bipartiteLeftState N₁ N₂ ∧
    Matrix.toEuclideanLin A (bipartiteEtaPlus N₁ N₂) = (ω : ℂ) • bipartiteEtaPlus N₁ N₂ ∧
    Matrix.toEuclideanLin A (bipartiteEtaMinus N₁ N₂) = (-(ω : ℂ)) • bipartiteEtaMinus N₁ N₂ := by
  intro A ω
  have h1_pos : (0 : ℝ) < (N₁ : ℝ) := Nat.cast_pos.mpr hN₁
  have h2_pos : (0 : ℝ) < (N₂ : ℝ) := Nat.cast_pos.mpr hN₂
  have hω : ω = Real.sqrt (N₁ : ℝ) * Real.sqrt (N₂ : ℝ) := Real.sqrt_mul h1_pos.le _
  have hAs₁ : Matrix.toEuclideanLin A (bipartiteLeftState N₁ N₂) =
      (ω : ℂ) • bipartiteRightState N₁ N₂ := by
    ext v
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
    rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
    cases v with
    | inl i =>
      simp [A, SimpleGraph.adjMatrix_apply, completeBipartiteGraph_adj, bipartiteLeftState_inr,
        bipartiteRightState_inl]
    | inr j =>
      simp only [A, SimpleGraph.adjMatrix_apply, completeBipartiteGraph_adj, Sum.isLeft_inl,
        Sum.isLeft_inr, Sum.isRight_inl, Sum.isRight_inr, Bool.false_eq_true, false_and,
        and_false, false_or, and_self, ↓reduceIte, one_mul, bipartiteLeftState_inl,
        bipartiteLeftState_inr, mul_zero, Finset.sum_const_zero, add_zero, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, WithLp.ofLp_smul, Pi.smul_apply,
        smul_eq_mul, bipartiteRightState_inr, hω, Complex.ofReal_mul]
      have hsq1 : (Real.sqrt (N₁ : ℝ) : ℂ) ^ 2 = (N₁ : ℂ) := by
        rw [sq, ← Complex.ofReal_mul, Real.mul_self_sqrt h1_pos.le]; norm_cast
      have h1ne : (Real.sqrt (N₁ : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr h1_pos).ne'
      have h2ne : (Real.sqrt (N₂ : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr h2_pos).ne'
      field_simp
      rw [← hsq1]
  have hAs₂ : Matrix.toEuclideanLin A (bipartiteRightState N₁ N₂) =
      (ω : ℂ) • bipartiteLeftState N₁ N₂ := by
    ext v
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
    rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
    cases v with
    | inl i =>
      simp only [A, SimpleGraph.adjMatrix_apply, completeBipartiteGraph_adj, Sum.isLeft_inl,
        Sum.isLeft_inr, Sum.isRight_inl, Sum.isRight_inr, Bool.false_eq_true, false_and,
        and_false, or_false, and_self, ↓reduceIte, one_mul, bipartiteRightState_inl,
        bipartiteRightState_inr, mul_zero, Finset.sum_const_zero, zero_add, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, WithLp.ofLp_smul, Pi.smul_apply,
        smul_eq_mul, bipartiteLeftState_inl, hω, Complex.ofReal_mul]
      have hsq2 : (Real.sqrt (N₂ : ℝ) : ℂ) ^ 2 = (N₂ : ℂ) := by
        rw [sq, ← Complex.ofReal_mul, Real.mul_self_sqrt h2_pos.le]; norm_cast
      have h1ne : (Real.sqrt (N₁ : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr h1_pos).ne'
      have h2ne : (Real.sqrt (N₂ : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr h2_pos).ne'
      field_simp
      rw [← hsq2]
    | inr j =>
      simp [A, SimpleGraph.adjMatrix_apply, completeBipartiteGraph_adj, bipartiteRightState_inl,
        bipartiteLeftState_inr]
  refine ⟨hAs₁, hAs₂, ?_, ?_⟩
  · simp only [bipartiteEtaPlus, map_smul, map_add, hAs₁, hAs₂, ← smul_add, add_comm]
    rw [smul_comm]
  · simp only [bipartiteEtaMinus, map_smul, map_sub, hAs₁, hAs₂]
    ext v
    simp only [WithLp.ofLp_smul, WithLp.ofLp_sub, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    ring

/-- Every vector orthogonal to both `|s₁⟩` and `|s₂⟩` lies in `ker(A)` (eigenvalue `0`). -/
theorem bipartite_adj_eq_zero_of_ortho {N₁ N₂ : ℕ} (hN₁ : 0 < N₁) (hN₂ : 0 < N₂)
    {v : EuclideanSpace ℂ (Fin N₁ ⊕ Fin N₂)}
    (h1 : ⟪bipartiteLeftState N₁ N₂, v⟫_ℂ = 0)
    (h2 : ⟪bipartiteRightState N₁ N₂, v⟫_ℂ = 0) :
    Matrix.toEuclideanLin ((completeBipartiteGraph (Fin N₁) (Fin N₂)).adjMatrix ℂ) v = 0 := by
  have h1ne : ((Real.sqrt (N₁ : ℝ))⁻¹ : ℂ) ≠ 0 := by
    have hpos : (0 : ℝ) < Real.sqrt (N₁ : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN₁)
    exact inv_ne_zero (Complex.ofReal_ne_zero.mpr hpos.ne')
  have h2ne : ((Real.sqrt (N₂ : ℝ))⁻¹ : ℂ) ≠ 0 := by
    have hpos : (0 : ℝ) < Real.sqrt (N₂ : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN₂)
    exact inv_ne_zero (Complex.ofReal_ne_zero.mpr hpos.ne')
  have hsumL : ∑ i : Fin N₁, v.ofLp (Sum.inl i) = 0 := by
    rw [PiLp.inner_apply, Fintype.sum_sum_type] at h1
    simp only [bipartiteLeftState_inl, bipartiteLeftState_inr, RCLike.inner_apply, map_zero,
      mul_zero, Finset.sum_const_zero, add_zero, map_inv₀, Complex.conj_ofReal,
      ← Finset.sum_mul] at h1
    exact (mul_eq_zero.mp h1).resolve_right h1ne
  have hsumR : ∑ j : Fin N₂, v.ofLp (Sum.inr j) = 0 := by
    rw [PiLp.inner_apply, Fintype.sum_sum_type] at h2
    simp only [bipartiteRightState_inl, bipartiteRightState_inr, RCLike.inner_apply, map_zero,
      mul_zero, Finset.sum_const_zero, zero_add, map_inv₀, Complex.conj_ofReal,
      ← Finset.sum_mul] at h2
    exact (mul_eq_zero.mp h2).resolve_right h2ne
  ext u
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  cases u with
  | inl i =>
    simpa [SimpleGraph.adjMatrix_apply, completeBipartiteGraph_adj] using hsumR
  | inr j =>
    simpa [SimpleGraph.adjMatrix_apply, completeBipartiteGraph_adj] using hsumL

/-- Exact action of `walkOp A t` on `|s₁⟩`, `|s₂⟩`, and any vector orthogonal to both. -/
theorem bipartite_walkOp_action {N₁ N₂ : ℕ} (hN₁ : 0 < N₁) (hN₂ : 0 < N₂) (t : ℝ) :
    let A := (completeBipartiteGraph (Fin N₁) (Fin N₂)).adjMatrix ℂ
    let φ : ℝ := t * Real.sqrt ((N₁ : ℝ) * (N₂ : ℝ))
    Matrix.toEuclideanLin (walkOp A t) (bipartiteLeftState N₁ N₂) =
      (Real.cos φ : ℂ) • bipartiteLeftState N₁ N₂ +
        ((-Complex.I) * (Real.sin φ : ℂ)) • bipartiteRightState N₁ N₂ ∧
    Matrix.toEuclideanLin (walkOp A t) (bipartiteRightState N₁ N₂) =
      ((-Complex.I) * (Real.sin φ : ℂ)) • bipartiteLeftState N₁ N₂ +
        (Real.cos φ : ℂ) • bipartiteRightState N₁ N₂ ∧
    ∀ v : EuclideanSpace ℂ (Fin N₁ ⊕ Fin N₂),
      ⟪bipartiteLeftState N₁ N₂, v⟫_ℂ = 0 → ⟪bipartiteRightState N₁ N₂, v⟫_ℂ = 0 →
      Matrix.toEuclideanLin (walkOp A t) v = v := by
  intro A φ
  obtain ⟨_, _, hplus, hminus⟩ := bipartite_adj_action_left_right hN₁ hN₂
  set ω : ℝ := Real.sqrt ((N₁ : ℝ) * (N₂ : ℝ))
  have hsL : bipartiteLeftState N₁ N₂ =
      ((Real.sqrt 2)⁻¹ : ℂ) • (bipartiteEtaPlus N₁ N₂ + bipartiteEtaMinus N₁ N₂) := by
    simp only [bipartiteEtaPlus, bipartiteEtaMinus, ← smul_add, smul_smul]
    have hsq2 : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by
      rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
    rw [hsq2]
    ext u
    simp only [WithLp.ofLp_smul, WithLp.ofLp_add, WithLp.ofLp_sub, Pi.smul_apply, Pi.add_apply,
      Pi.sub_apply, smul_eq_mul]
    ring
  have hsR : bipartiteRightState N₁ N₂ =
      ((Real.sqrt 2)⁻¹ : ℂ) • (bipartiteEtaPlus N₁ N₂ - bipartiteEtaMinus N₁ N₂) := by
    simp only [bipartiteEtaPlus, bipartiteEtaMinus, ← smul_sub, smul_smul]
    have hsq2 : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by
      rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
    rw [hsq2]
    ext u
    simp only [WithLp.ofLp_smul, WithLp.ofLp_add, WithLp.ofLp_sub, Pi.smul_apply, Pi.add_apply,
      Pi.sub_apply, smul_eq_mul]
    ring
  have hWp := toEuclideanLin_walkOp_of_eigenvector hplus t
  have hWm := toEuclideanLin_walkOp_of_eigenvector hminus t
  have hexp_neg : Complex.exp (-Complex.I * (t : ℂ) * (ω : ℂ)) =
      (Real.cos φ : ℂ) - Complex.I * (Real.sin φ : ℂ) := by
    rw [show -Complex.I * (t : ℂ) * (ω : ℂ) = ((-(φ : ℝ) : ℝ) : ℂ) * Complex.I by
      simp only [φ, ω]; push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
    ring
  have hexp_pos : Complex.exp (-Complex.I * (t : ℂ) * -(ω : ℂ)) =
      (Real.cos φ : ℂ) + Complex.I * (Real.sin φ : ℂ) := by
    rw [show -Complex.I * (t : ℂ) * -(ω : ℂ) = (φ : ℂ) * Complex.I by
      simp only [φ, ω]; push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin]
    ring
  rw [hexp_neg] at hWp
  rw [hexp_pos] at hWm
  have hsq2 : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  refine ⟨?_, ?_, fun v hv1 hv2 ↦ ?_⟩
  · conv_lhs => rw [hsL]
    rw [map_smul, map_add, hWp, hWm]
    ext u
    simp only [bipartiteEtaPlus, bipartiteEtaMinus, WithLp.ofLp_smul, WithLp.ofLp_add,
      WithLp.ofLp_sub, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
    linear_combination
      (2 * (Real.cos φ : ℂ) * (bipartiteLeftState N₁ N₂).ofLp u -
        2 * Complex.I * (Real.sin φ : ℂ) * (bipartiteRightState N₁ N₂).ofLp u) * hsq2
  · conv_lhs => rw [hsR]
    rw [map_smul, map_sub, hWp, hWm]
    ext u
    simp only [bipartiteEtaPlus, bipartiteEtaMinus, WithLp.ofLp_smul, WithLp.ofLp_add,
      WithLp.ofLp_sub, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
    linear_combination
      (2 * (Real.cos φ : ℂ) * (bipartiteRightState N₁ N₂).ofLp u -
        2 * Complex.I * (Real.sin φ : ℂ) * (bipartiteLeftState N₁ N₂).ofLp u) * hsq2
  · have hv0 : Matrix.toEuclideanLin A v = (0 : ℂ) • v := by
      rw [zero_smul]
      exact bipartite_adj_eq_zero_of_ortho hN₁ hN₂ hv1 hv2
    rw [toEuclideanLin_walkOp_of_eigenvector hv0 t, mul_zero, Complex.exp_zero, one_smul]

/-- **Unnumbered Eq. (`main.tex:428`)**: At `t = π / √(N₁ N₂)`, `walkOp A t` agrees with
`phaseOp |s₁⟩ π = I - 2 |s₁⟩⟨s₁|` on every vector in `span{|s₁⟩, |m⟩}` (for `m ∈ V₁`). -/
theorem bipartite_walkOp_pi_div_sqrt_eq_phaseOp {N₁ N₂ : ℕ} (hN₁ : 0 < N₁) (hN₂ : 0 < N₂)
    (i : Fin N₁) (a b : ℂ) :
    let A := (completeBipartiteGraph (Fin N₁) (Fin N₂)).adjMatrix ℂ
    let t : ℝ := Real.pi / Real.sqrt ((N₁ : ℝ) * (N₂ : ℝ))
    let s₁ := bipartiteLeftState N₁ N₂
    Matrix.toEuclideanLin (walkOp A t) (a • s₁ + b • ket (Sum.inl i : Fin N₁ ⊕ Fin N₂)) =
      Matrix.toEuclideanLin (phaseOp s₁ Real.pi)
        (a • s₁ + b • ket (Sum.inl i : Fin N₁ ⊕ Fin N₂)) := by
  intro A t s₁
  have hω_pos : 0 < Real.sqrt ((N₁ : ℝ) * (N₂ : ℝ)) :=
    Real.sqrt_pos.mpr (mul_pos (Nat.cast_pos.mpr hN₁) (Nat.cast_pos.mpr hN₂))
  have hφ : t * Real.sqrt ((N₁ : ℝ) * (N₂ : ℝ)) = Real.pi := div_mul_cancel₀ _ hω_pos.ne'
  obtain ⟨hWsL, _, hWort⟩ := bipartite_walkOp_action hN₁ hN₂ t
  rw [hφ, Real.cos_pi, Real.sin_pi] at hWsL
  have hWsL' : Matrix.toEuclideanLin (walkOp A t) s₁ = -s₁ := by
    simpa using hWsL
  set m : EuclideanSpace ℂ (Fin N₁ ⊕ Fin N₂) := ket (Sum.inl i)
  set c : ℂ := ⟪s₁, m⟫_ℂ
  set v : EuclideanSpace ℂ (Fin N₁ ⊕ Fin N₂) := m - c • s₁
  have hs₁_norm : ‖s₁‖ = 1 := norm_bipartiteLeftState hN₁
  have hs₁₁ : ⟪s₁, s₁⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hs₁_norm]; norm_num
  have hv1 : ⟪s₁, v⟫_ℂ = 0 := by
    simp only [v, c, inner_sub_right, inner_smul_right, hs₁₁, mul_one, sub_self]
  have hv2 : ⟪bipartiteRightState N₁ N₂, v⟫_ℂ = 0 := by
    have hm_r : ⟪bipartiteRightState N₁ N₂, m⟫_ℂ = 0 := by
      simp [m, PiLp.inner_apply, ket_apply, bipartiteRightState_inl]
    have hs_r : ⟪bipartiteRightState N₁ N₂, s₁⟫_ℂ = 0 := by
      rw [← inner_conj_symm, inner_bipartiteLeft_right]; simp
    simp only [v, inner_sub_right, inner_smul_right, hm_r, hs_r, mul_zero, sub_zero]
  have hm_eq : m = c • s₁ + v := by simp [v]
  have hWm : Matrix.toEuclideanLin (walkOp A t) m = (-c) • s₁ + v := by
    conv_lhs => rw [hm_eq]
    rw [map_add, map_smul, hWsL', hWort v hv1 hv2, smul_neg, neg_smul]
  have hPm : Matrix.toEuclideanLin (phaseOp s₁ Real.pi) m = (-c) • s₁ + v := by
    conv_lhs => rw [hm_eq]
    rw [map_add, map_smul, toEuclideanLin_phaseOp_self hs₁_norm,
      toEuclideanLin_phaseOp_of_inner_eq_zero hv1, smul_smul]
    have hexp : Complex.exp (-Complex.I * (Real.pi : ℂ)) = -1 := by
      rw [show -Complex.I * (Real.pi : ℂ) = -((Real.pi : ℂ) * Complex.I) by ring,
        Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
    rw [hexp, mul_neg_one]
  have hPs₁ : Matrix.toEuclideanLin (phaseOp s₁ Real.pi) s₁ = -s₁ := by
    rw [toEuclideanLin_phaseOp_self hs₁_norm]
    have hexp : Complex.exp (-Complex.I * (Real.pi : ℂ)) = -1 := by
      rw [show -Complex.I * (Real.pi : ℂ) = -((Real.pi : ℂ) * Complex.I) by ring,
        Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
    rw [hexp, neg_one_smul]
  rw [map_add, map_smul, map_smul, map_add, map_smul, map_smul, hWsL', hWm, hPs₁, hPm]

/-- Lifting `groverPhaseProd s₁ m θ` to `altSearchProd A m θ (const t)` at `t = π / √(N₁ N₂)`. -/
private lemma altSearchProd_eq_groverPhaseProd_bipartite {N₁ N₂ : ℕ} (hN₁ : 0 < N₁) (hN₂ : 0 < N₂)
    (i : Fin N₁) {p : ℕ} (θ : Fin p → ℝ) :
    let A := (completeBipartiteGraph (Fin N₁) (Fin N₂)).adjMatrix ℂ
    let t : ℝ := Real.pi / Real.sqrt ((N₁ : ℝ) * (N₂ : ℝ))
    let s₁ := bipartiteLeftState N₁ N₂
    Matrix.toEuclideanLin (altSearchProd A (Sum.inl i) θ (fun _ ↦ t)) s₁ =
      Matrix.toEuclideanLin (groverPhaseProd s₁ (ket (Sum.inl i)) θ) s₁ := by
  intro A t s₁
  have hspan : ∀ (q : ℕ) (θs : Fin q → ℝ) (a b : ℂ),
      ∃ a' b' : ℂ,
        Matrix.toEuclideanLin (groverPhaseProd s₁ (ket (Sum.inl i)) θs)
            (a • s₁ + b • ket (Sum.inl i)) = a' • s₁ + b' • ket (Sum.inl i) ∧
        Matrix.toEuclideanLin (altSearchProd A (Sum.inl i) θs (fun _ ↦ t))
            (a • s₁ + b • ket (Sum.inl i)) =
          Matrix.toEuclideanLin (groverPhaseProd s₁ (ket (Sum.inl i)) θs)
            (a • s₁ + b • ket (Sum.inl i)) := by
    intro q
    induction q with
    | zero =>
      intro θs a b
      exact ⟨a, b, by rw [groverPhaseProd_zero, toEuclideanLin_one_apply],
        by rw [altSearchProd_zero, groverPhaseProd_zero]⟩
    | succ q ih =>
      intro θs a b
      obtain ⟨a₁, b₁, hsp₁, heq₁⟩ := ih (fun k ↦ θs k.succ) a b
      set m : EuclideanSpace ℂ (Fin N₁ ⊕ Fin N₂) := ket (Sum.inl i)
      have hP_span : ∃ c d : ℂ,
          Matrix.toEuclideanLin (phaseOp m (θs 0)) (a₁ • s₁ + b₁ • m) = c • s₁ + d • m := by
        rw [toEuclideanLin_phaseOp]
        refine ⟨a₁, b₁ - (1 - Complex.exp (-Complex.I * (θs 0 : ℂ))) * ⟪m, a₁ • s₁ + b₁ • m⟫_ℂ, ?_⟩
        ext u
        simp only [WithLp.ofLp_sub, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.sub_apply, Pi.add_apply,
          Pi.smul_apply, smul_eq_mul]
        ring
      obtain ⟨c, d, hcd⟩ := hP_span
      have hW_span : ∃ c' d' : ℂ,
          Matrix.toEuclideanLin (phaseOp s₁ Real.pi) (c • s₁ + d • m) = c' • s₁ + d' • m := by
        rw [toEuclideanLin_phaseOp]
        refine ⟨c - (1 - Complex.exp (-Complex.I * (Real.pi : ℂ))) * ⟪s₁, c • s₁ + d • m⟫_ℂ, d, ?_⟩
        ext u
        simp only [WithLp.ofLp_sub, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.sub_apply, Pi.add_apply,
          Pi.smul_apply, smul_eq_mul]
        ring
      obtain ⟨c', d', hc'd'⟩ := hW_span
      refine ⟨c', d', ?_, ?_⟩
      · rw [groverPhaseProd_succ, toEuclideanLin_mul_apply, hsp₁, toEuclideanLin_mul_apply, hcd,
          hc'd']
      · rw [altSearchProd_succ, groverPhaseProd_succ, toEuclideanLin_mul_apply,
          toEuclideanLin_mul_apply, toEuclideanLin_mul_apply, toEuclideanLin_mul_apply,
          heq₁, hsp₁, hcd]
        exact bipartite_walkOp_pi_div_sqrt_eq_phaseOp hN₁ hN₂ i c d
  obtain ⟨_, _, _, heq⟩ := hspan p θ 1 0
  simpa using heq

/-- **Fixed-time unnumbered Eq. (`main.tex:434`) counterexample at `N₁ = 2`**: for every `N₂ ≥ 1`
and every `i : Fin 2`, the fixed-time schedule `t_k = π / √(2 N₂)` (`main.tex:434`) cannot prepare
`|Sum.inl i⟩` from `|s₁⟩` for any `(p, γ, θ)`. -/
theorem eq31_fixed_time_counterexample_two {N₂ : ℕ} (hN₂ : 0 < N₂) (i : Fin 2) :
    let A := (completeBipartiteGraph (Fin 2) (Fin N₂)).adjMatrix ℂ
    let t : ℝ := Real.pi / Real.sqrt ((2 : ℝ) * (N₂ : ℝ))
    ∀ (p : ℕ) (γ : ℝ) (θ : Fin p → ℝ),
      ket (Sum.inl i : Fin 2 ⊕ Fin N₂) ≠
        Complex.exp (-Complex.I * (γ : ℂ)) •
          Matrix.toEuclideanLin (altSearchProd A (Sum.inl i) θ (fun _ ↦ t))
            (bipartiteLeftState 2 N₂) := by
  intro A t p γ θ heq
  have ht : t = Real.pi / Real.sqrt (((2 : ℕ) : ℝ) * (N₂ : ℝ)) := by simp [t]
  rw [ht, altSearchProd_eq_groverPhaseProd_bipartite (by omega) hN₂ i θ] at heq
  have hinner : ‖⟪ket (Sum.inl i : Fin 2 ⊕ Fin N₂), bipartiteLeftState 2 N₂⟫_ℂ‖ =
      (Real.sqrt 2)⁻¹ := by
    rw [inner_ket_inl_bipartiteLeftState]
    norm_num
  exact lemma1_impossible_of_inner_eq_inv_sqrt_two (norm_bipartiteLeftState (by omega))
    (norm_ket _) hinner p γ θ heq

/-- **Unconditional 1-oracle-call repair at `N₁ = 2`**: for every `N₂ ≥ 1` and every `i : Fin 2`,
`W(π / (2 √(2 N₂))) S(π) W(π / (4 √(2 N₂))) |s₁⟩ = -|Sum.inl i⟩`, with schedule independent of
`i`. -/
theorem bipartite_search_two_left {N₂ : ℕ} (hN₂ : 0 < N₂) :
    let A := (completeBipartiteGraph (Fin 2) (Fin N₂)).adjMatrix ℂ
    let ω : ℝ := Real.sqrt ((2 : ℝ) * (N₂ : ℝ))
    let θ : Fin 2 → ℝ := ![Real.pi, 0]
    let t : Fin 2 → ℝ := ![Real.pi / (2 * ω), Real.pi / (4 * ω)]
    ∀ i : Fin 2,
      ket (Sum.inl i : Fin 2 ⊕ Fin N₂) =
        Complex.exp (-Complex.I * (Real.pi : ℂ)) •
          Matrix.toEuclideanLin (altSearchProd A (Sum.inl i) θ t) (bipartiteLeftState 2 N₂) := by
  intro A ω θ t i
  have hω_pos : 0 < ω := Real.sqrt_pos.mpr (mul_pos (by norm_num) (Nat.cast_pos.mpr hN₂))
  have hφ1 : (Real.pi / (4 * ω)) * ω = Real.pi / 4 := by field_simp
  have hφ2 : (Real.pi / (2 * ω)) * ω = Real.pi / 2 := by field_simp
  obtain ⟨hW1L, _, _⟩ := bipartite_walkOp_action (N₁ := 2) (N₂ := N₂) (by omega) hN₂
    (Real.pi / (4 * ω))
  obtain ⟨_, hW2R, hW2ort⟩ := bipartite_walkOp_action (N₁ := 2) (N₂ := N₂) (by omega) hN₂
    (Real.pi / (2 * ω))
  change Matrix.toEuclideanLin (walkOp A (Real.pi / (4 * ω))) (bipartiteLeftState 2 N₂) = _ at hW1L
  simp only [Nat.cast_ofNat] at hW1L hW2R
  rw [hφ1, Real.cos_pi_div_four, Real.sin_pi_div_four] at hW1L
  change Matrix.toEuclideanLin (walkOp A (Real.pi / (2 * ω))) (bipartiteRightState 2 N₂) = _ at hW2R
  rw [hφ2, Real.cos_pi_div_two, Real.sin_pi_div_two] at hW2R
  have hcos4 : (Real.sqrt 2 / 2 : ℝ) = (Real.sqrt 2)⁻¹ := by
    have h2 : Real.sqrt 2 ≠ 0 := by positivity
    field_simp; rw [Real.sq_sqrt (by norm_num)]
  rw [hcos4] at hW1L
  set m : EuclideanSpace ℂ (Fin 2 ⊕ Fin N₂) := ket (Sum.inl i)
  set s₁ := bipartiteLeftState 2 N₂
  set s₂ := bipartiteRightState 2 N₂
  set r : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
  have hr2 : r * r = (2 : ℂ)⁻¹ := by
    simp only [r, ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hW1L' : Matrix.toEuclideanLin (walkOp A (Real.pi / (4 * ω))) s₁ =
      r • s₁ + ((-Complex.I) * r) • s₂ := by
    simpa [r] using hW1L
  have hW2R' : Matrix.toEuclideanLin (walkOp A (Real.pi / (2 * ω))) s₂ = (-Complex.I) • s₁ := by
    simpa using hW2R
  have hinner_ms₁ : ⟪m, s₁⟫_ℂ = r := by
    simpa [m, s₁, r] using inner_ket_inl_bipartiteLeftState 2 N₂ i
  have hinner_ms₂ : ⟪m, s₂⟫_ℂ = 0 := by
    simp [m, s₂, PiLp.inner_apply, ket_apply, bipartiteRightState_inl]
  have hSπ_act : Matrix.toEuclideanLin (phaseOp m Real.pi)
      (Matrix.toEuclideanLin (walkOp A (Real.pi / (4 * ω))) s₁) =
      (r • s₁ - m) + ((-Complex.I) * r) • s₂ := by
    rw [hW1L', toEuclideanLin_phaseOp]
    have hexp : Complex.exp (-Complex.I * (Real.pi : ℂ)) = -1 := by
      rw [show -Complex.I * (Real.pi : ℂ) = -((Real.pi : ℂ) * Complex.I) by ring,
        Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
    rw [hexp, inner_add_right, inner_smul_right, inner_smul_right, hinner_ms₁, hinner_ms₂,
      mul_zero, add_zero, hr2]
    have h1 : (1 - (-1 : ℂ)) * (2 : ℂ)⁻¹ = 1 := by norm_num
    rw [h1, one_smul]
    ext u
    simp only [WithLp.ofLp_sub, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.sub_apply, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    ring
  have hv_ort1 : ⟪s₁, r • s₁ - m⟫_ℂ = 0 := by
    have hs₁₁ : ⟪s₁, s₁⟫_ℂ = 1 := by
      rw [inner_self_eq_norm_sq_to_K, norm_bipartiteLeftState (by omega)]; norm_num
    have hs₁m : ⟪s₁, m⟫_ℂ = r := by
      rw [← inner_conj_symm, hinner_ms₁]
      simp only [r, map_inv₀, Complex.conj_ofReal]
    simp only [inner_sub_right, inner_smul_right, hs₁₁, hs₁m, mul_one, sub_self]
  have hv_ort2 : ⟪s₂, r • s₁ - m⟫_ℂ = 0 := by
    have hs₂₁ : ⟪s₂, s₁⟫_ℂ = 0 := by rw [← inner_conj_symm, inner_bipartiteLeft_right]; simp
    have hs₂m : ⟪s₂, m⟫_ℂ = 0 := by rw [← inner_conj_symm, hinner_ms₂]; simp
    simp only [inner_sub_right, inner_smul_right, hs₂₁, hs₂m, mul_zero, sub_self]
  have hprod : altSearchProd A (Sum.inl i) θ t =
      walkOp A (Real.pi / (2 * ω)) * phaseOp m Real.pi * walkOp A (Real.pi / (4 * ω)) := by
    rw [altSearchProd_succ, altSearchProd_one]
    simp [θ, t, m, phaseOp_zero, Matrix.mul_assoc]
  rw [hprod, toEuclideanLin_mul_apply, toEuclideanLin_mul_apply, hSπ_act, map_add, map_smul,
    hW2ort _ hv_ort1 hv_ort2, hW2R', smul_smul]
  have hexp_pi : Complex.exp (-Complex.I * (Real.pi : ℂ)) = -1 := by
    rw [show -Complex.I * (Real.pi : ℂ) = -((Real.pi : ℂ) * Complex.I) by ring,
      Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
  rw [hexp_pi]
  ext u
  simp only [WithLp.ofLp_smul, WithLp.ofLp_add, WithLp.ofLp_sub, Pi.smul_apply, Pi.add_apply,
    Pi.sub_apply, smul_eq_mul]
  linear_combination (r * s₁.ofLp u) * Complex.I_sq

end BipartiteSpectrum

/-! ### 2. Unconditional Deterministic Search on `K(N₁, N₂)` (Theorem 3) -/

section Theorem3

/-- Local re-export of decidable adjacency for `completeBipartiteGraph (Fin N₁) (Fin N₂)`. -/
local instance instDecidableRelCompleteBipartite' (N₁ N₂ : ℕ) :
    DecidableRel (completeBipartiteGraph (Fin N₁) (Fin N₂)).Adj :=
  instDecidableRelCompleteBipartite N₁ N₂

/-- Permutation of `K(N₁, N₂)` swapping two left vertices `i₁, i₂ : Fin N₁`. -/
private def swapLeftEquiv (N₁ N₂ : ℕ) (i₁ i₂ : Fin N₁) :
    (Fin N₁ ⊕ Fin N₂) ≃ (Fin N₁ ⊕ Fin N₂) :=
  Equiv.sumCongr (Equiv.swap i₁ i₂) (Equiv.refl (Fin N₂))

/-- Helper: `permVec` is linear and preserves inner products. -/
private lemma permVec_add {V W : Type*} (e : V ≃ W) (x y : EuclideanSpace ℂ V) :
    permVec e (x + y) = permVec e x + permVec e y := by
  ext w; simp [permVec_apply]

private lemma permVec_sub {V W : Type*} (e : V ≃ W) (x y : EuclideanSpace ℂ V) :
    permVec e (x - y) = permVec e x - permVec e y := by
  ext w; simp [permVec_apply]

private lemma permVec_smul {V W : Type*} (e : V ≃ W) (c : ℂ) (x : EuclideanSpace ℂ V) :
    permVec e (c • x) = c • permVec e x := by
  ext w; simp [permVec_apply]

private lemma inner_permVec {V W : Type*} [Fintype V] [Fintype W] (e : V ≃ W)
    (x y : EuclideanSpace ℂ V) :
    ⟪permVec e x, permVec e y⟫_ℂ = ⟪x, y⟫_ℂ := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  simp only [permVec_apply]
  exact e.symm.sum_comp fun v ↦ inner ℂ (x.ofLp v) (y.ofLp v)

/-- Helper: equivariance of `walkOp` on `K(M₁, M₂) → K(N₁, N₂)` under any bijection preserving
`M₁ * M₂ = N₁ * N₂` and mapping `{|s₁⟩, |s₂⟩}` to `{|s₁'⟩, |s₂'⟩}` (in either order). -/
private lemma bipartite_walkOp_permVec {M₁ M₂ N₁ N₂ : ℕ} (hM₁ : 0 < M₁) (hM₂ : 0 < M₂)
    (hN₁ : 0 < N₁) (hN₂ : 0 < N₂) (hprod : M₁ * M₂ = N₁ * N₂)
    (e : (Fin M₁ ⊕ Fin M₂) ≃ (Fin N₁ ⊕ Fin N₂))
    (hs : (permVec e (bipartiteLeftState M₁ M₂) = bipartiteLeftState N₁ N₂ ∧
           permVec e (bipartiteRightState M₁ M₂) = bipartiteRightState N₁ N₂) ∨
          (permVec e (bipartiteLeftState M₁ M₂) = bipartiteRightState N₁ N₂ ∧
           permVec e (bipartiteRightState M₁ M₂) = bipartiteLeftState N₁ N₂))
    (t : ℝ) (v : EuclideanSpace ℂ (Fin M₁ ⊕ Fin M₂)) :
    Matrix.toEuclideanLin (walkOp ((completeBipartiteGraph (Fin N₁) (Fin N₂)).adjMatrix ℂ) t)
        (permVec e v) =
      permVec e (Matrix.toEuclideanLin
        (walkOp ((completeBipartiteGraph (Fin M₁) (Fin M₂)).adjMatrix ℂ) t) v) := by
  set s₁M := bipartiteLeftState M₁ M₂
  set s₂M := bipartiteRightState M₁ M₂
  set s₁N := bipartiteLeftState N₁ N₂
  set s₂N := bipartiteRightState N₁ N₂
  set c₁ : ℂ := ⟪s₁M, v⟫_ℂ
  set c₂ : ℂ := ⟪s₂M, v⟫_ℂ
  set v_ort : EuclideanSpace ℂ (Fin M₁ ⊕ Fin M₂) := v - c₁ • s₁M - c₂ • s₂M
  have hv_eq : v = c₁ • s₁M + c₂ • s₂M + v_ort := by simp only [v_ort]; abel
  have hs₁M_norm : ⟪s₁M, s₁M⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, norm_bipartiteLeftState hM₁]; norm_num
  have hs₂M_norm : ⟪s₂M, s₂M⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, norm_bipartiteRightState hM₂]; norm_num
  have hs₁₂M : ⟪s₁M, s₂M⟫_ℂ = 0 := inner_bipartiteLeft_right M₁ M₂
  have hs₂₁M : ⟪s₂M, s₁M⟫_ℂ = 0 := by rw [← inner_conj_symm, hs₁₂M]; simp
  have hv_ort1 : ⟪s₁M, v_ort⟫_ℂ = 0 := by
    simp only [v_ort, inner_sub_right, inner_smul_right, hs₁M_norm, hs₁₂M, mul_one, mul_zero,
      c₁, sub_self]
  have hv_ort2 : ⟪s₂M, v_ort⟫_ℂ = 0 := by
    simp only [v_ort, inner_sub_right, inner_smul_right, hs₂₁M, hs₂M_norm, mul_zero, mul_one,
      sub_zero, c₂, sub_self]
  have hω : Real.sqrt ((M₁ : ℝ) * (M₂ : ℝ)) = Real.sqrt ((N₁ : ℝ) * (N₂ : ℝ)) := by
    congr 1; exact_mod_cast hprod
  obtain ⟨hWM1, hWM2, hWMort⟩ := bipartite_walkOp_action hM₁ hM₂ t
  obtain ⟨hWN1, hWN2, hWNort⟩ := bipartite_walkOp_action hN₁ hN₂ t
  change Matrix.toEuclideanLin _ s₁M = _ at hWM1
  change Matrix.toEuclideanLin _ s₂M = _ at hWM2
  change Matrix.toEuclideanLin _ s₁N = _ at hWN1
  change Matrix.toEuclideanLin _ s₂N = _ at hWN2
  rw [hω] at hWM1 hWM2
  have hpe_ort1 : ⟪s₁N, permVec e v_ort⟫_ℂ = 0 ∧ ⟪s₂N, permVec e v_ort⟫_ℂ = 0 := by
    rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [← h1, ← h2, inner_permVec, inner_permVec]; exact ⟨hv_ort1, hv_ort2⟩
    · rw [← h2, ← h1, inner_permVec, inner_permVec]; exact ⟨hv_ort2, hv_ort1⟩
  rw [hv_eq, permVec_add, permVec_add, permVec_smul, permVec_smul, map_add, map_add, map_smul,
    map_smul, map_add, map_add, map_smul, map_smul, hWM1, hWM2, hWMort _ hv_ort1 hv_ort2,
    hWNort _ hpe_ort1.1 hpe_ort1.2, permVec_add, permVec_add, permVec_smul, permVec_smul]
  rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2, hWN1, hWN2, permVec_add, permVec_add, permVec_smul, permVec_smul, permVec_smul,
      permVec_smul, h1, h2]
  · rw [h1, h2, hWN1, hWN2, permVec_add, permVec_add, permVec_smul, permVec_smul, permVec_smul,
      permVec_smul, h1, h2]
    ext u
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring

/-- Equivariance of `altSearchProd` on complete bipartite graphs under part-preserving or
part-swapping bijections. -/
private lemma bipartite_altSearchProd_permVec {M₁ M₂ N₁ N₂ : ℕ} (hM₁ : 0 < M₁) (hM₂ : 0 < M₂)
    (hN₁ : 0 < N₁) (hN₂ : 0 < N₂) (hprod : M₁ * M₂ = N₁ * N₂)
    (e : (Fin M₁ ⊕ Fin M₂) ≃ (Fin N₁ ⊕ Fin N₂))
    (hs : (permVec e (bipartiteLeftState M₁ M₂) = bipartiteLeftState N₁ N₂ ∧
           permVec e (bipartiteRightState M₁ M₂) = bipartiteRightState N₁ N₂) ∨
          (permVec e (bipartiteLeftState M₁ M₂) = bipartiteRightState N₁ N₂ ∧
           permVec e (bipartiteRightState M₁ M₂) = bipartiteLeftState N₁ N₂))
    (m : Fin M₁ ⊕ Fin M₂) {p : ℕ} (θ t : Fin p → ℝ)
    (v : EuclideanSpace ℂ (Fin M₁ ⊕ Fin M₂)) :
    Matrix.toEuclideanLin
        (altSearchProd ((completeBipartiteGraph (Fin N₁) (Fin N₂)).adjMatrix ℂ) (e m) θ t)
        (permVec e v) =
      permVec e (Matrix.toEuclideanLin
        (altSearchProd ((completeBipartiteGraph (Fin M₁) (Fin M₂)).adjMatrix ℂ) m θ t) v) := by
  induction p with
  | zero =>
    rw [altSearchProd_zero, altSearchProd_zero, toEuclideanLin_one_apply, toEuclideanLin_one_apply]
  | succ p ih =>
    rw [altSearchProd_succ, altSearchProd_succ, toEuclideanLin_mul_apply, toEuclideanLin_mul_apply,
      ih, toEuclideanLin_mul_apply, toEuclideanLin_mul_apply,
      toEuclideanLin_phaseOp_ket_permVec e m (θ 0),
      bipartite_walkOp_permVec hM₁ hM₂ hN₁ hN₂ hprod e hs (t 0)]

/-- Helper: fixed `N₁ = 3` constant `p₃` from `lemma1_of_ne_inv_sqrt_two` on `ℂ²`, independent of
`N₂` and `i : Fin 3`. -/
private lemma exists_const_three_grover :
    ∃ (p₃ : ℕ) (γ₃ : ℝ) (β₃ : Fin p₃ → ℝ),
      ∀ {N₂ : ℕ} (_ : 0 < N₂) (i : Fin 3),
        ket (Sum.inl i : Fin 3 ⊕ Fin N₂) =
          Complex.exp (-Complex.I * (γ₃ : ℂ)) •
            Matrix.toEuclideanLin
              (groverPhaseProd (bipartiteLeftState 3 N₂) (ket (Sum.inl i)) β₃)
              (bipartiteLeftState 3 N₂) := by
  let s₀ : EuclideanSpace ℂ (Fin 3 ⊕ Fin 1) := bipartiteLeftState 3 1
  let m₀ : EuclideanSpace ℂ (Fin 3 ⊕ Fin 1) := ket (Sum.inl 0)
  have hs₀ : ‖s₀‖ = 1 := norm_bipartiteLeftState (by omega)
  have hm₀ : ‖m₀‖ = 1 := norm_ket _
  have hinner₀ : ‖⟪m₀, s₀⟫_ℂ‖ = (Real.sqrt 3)⁻¹ := by
    rw [inner_ket_inl_bipartiteLeftState]; norm_num
  have hpos₀ : 0 < ‖⟪m₀, s₀⟫_ℂ‖ := hinner₀ ▸ by positivity
  have hne₀ : ‖⟪m₀, s₀⟫_ℂ‖ ≠ (Real.sqrt 2)⁻¹ := by
    rw [hinner₀]
    intro heq
    have hsq : Real.sqrt 3 = Real.sqrt 2 := inv_injective heq
    have h32 : (3 : ℝ) = 2 := by
      have := congrArg (fun r : ℝ ↦ r ^ 2) hsq
      rwa [Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)] at this
    norm_num at h32
  obtain ⟨p₃, γ₃, β₃, _, heq₀⟩ := lemma1_of_ne_inv_sqrt_two hs₀ hm₀ hpos₀ hne₀
  refine ⟨p₃, γ₃, β₃, fun {N₂} _ i ↦ ?_⟩
  -- Embed `Fin 3` into `Fin 3 ⊕ Fin N₂` cleanly by matching the `Fin 3` coordinates via `Sum.inl`.
  let emb : EuclideanSpace ℂ (Fin 3 ⊕ Fin 1) →ₗ[ℂ] EuclideanSpace ℂ (Fin 3 ⊕ Fin N₂) :=
    { toFun := fun v ↦ WithLp.toLp 2 fun u ↦ match u with
        | Sum.inl k => v.ofLp (Sum.inl (Equiv.swap (0 : Fin 3) i k))
        | Sum.inr _ => 0
      map_add' := fun x y ↦ by ext u; cases u <;> simp
      map_smul' := fun c x ↦ by ext u; cases u <;> simp }
  have hemb_s : emb s₀ = bipartiteLeftState 3 N₂ := by
    ext u; cases u <;> simp [emb, s₀, bipartiteLeftState_inl, bipartiteLeftState_inr]
  have hemb_m : emb m₀ = ket (Sum.inl i : Fin 3 ⊕ Fin N₂) := by
    ext u; cases u with
    | inl k =>
      simp only [emb, m₀, LinearMap.coe_mk, AddHom.coe_mk, ket_apply, Sum.inl.injEq]
      by_cases hk : k = i
      · subst hk; simp
      · have hne : Equiv.swap (0 : Fin 3) i k ≠ 0 := by
          intro h
          have hk' := congrArg (Equiv.swap (0 : Fin 3) i) h
          rw [Equiv.swap_apply_self, Equiv.swap_apply_left] at hk'
          exact hk hk'
        simp [hk, hne]
    | inr j => simp [emb, ket_apply]
  have hemb_inner : ∀ (u v : EuclideanSpace ℂ (Fin 3 ⊕ Fin 1)),
      (∀ j : Fin 1, u.ofLp (Sum.inr j) = 0) →
      ⟪emb u, emb v⟫_ℂ = ⟪u, v⟫_ℂ := by
    intro u v hu
    rw [PiLp.inner_apply, PiLp.inner_apply, Fintype.sum_sum_type, Fintype.sum_sum_type]
    have h0 : ∑ j : Fin 1, inner ℂ (u.ofLp (Sum.inr j)) (v.ofLp (Sum.inr j)) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ by rw [hu j, inner_zero_left]
    simp only [emb, LinearMap.coe_mk, AddHom.coe_mk, inner_zero_left, Finset.sum_const_zero,
      add_zero, h0]
    exact Equiv.sum_comp (Equiv.swap (0 : Fin 3) i)
      (fun k ↦ inner ℂ (u.ofLp (Sum.inl k)) (v.ofLp (Sum.inl k)))
  have hemb_phase : ∀ (u v : EuclideanSpace ℂ (Fin 3 ⊕ Fin 1)) (α : ℝ),
      (∀ j : Fin 1, u.ofLp (Sum.inr j) = 0) →
      Matrix.toEuclideanLin (phaseOp (emb u) α) (emb v) =
        emb (Matrix.toEuclideanLin (phaseOp u α) v) := by
    intro u v α hu
    rw [toEuclideanLin_phaseOp, toEuclideanLin_phaseOp, map_sub, map_smul, hemb_inner u v hu]
  have hemb_prod : ∀ (q : ℕ) (β : Fin q → ℝ) (v : EuclideanSpace ℂ (Fin 3 ⊕ Fin 1)),
      Matrix.toEuclideanLin (groverPhaseProd (bipartiteLeftState 3 N₂) (ket (Sum.inl i)) β)
          (emb v) =
        emb (Matrix.toEuclideanLin (groverPhaseProd s₀ m₀ β) v) := by
    intro q
    induction q with
    | zero =>
      intro β v
      rw [groverPhaseProd_zero, groverPhaseProd_zero, toEuclideanLin_one_apply,
        toEuclideanLin_one_apply]
    | succ q ih =>
      intro β v
      rw [groverPhaseProd_succ, groverPhaseProd_succ, toEuclideanLin_mul_apply,
        toEuclideanLin_mul_apply, ih, toEuclideanLin_mul_apply, toEuclideanLin_mul_apply,
        ← hemb_s, ← hemb_m]
      rw [hemb_phase m₀ _ (β 0) (fun _ ↦ by simp [m₀, ket_apply])]
      exact hemb_phase s₀ _ Real.pi (fun _ ↦ by simp [s₀, bipartiteLeftState_inr])
  have hres := congrArg emb heq₀
  rw [hemb_m, map_smul, ← hemb_prod p₃ β₃ s₀, hemb_s] at hres
  exact hres

/-- Deterministic search on the left part `V₁` of `K(N₁, N₂)` with universal constant `C_L` and
parameters independent of the marked vertex `i : Fin N₁`. -/
theorem completeBipartite_search_left :
    ∃ C : ℝ, 0 < C ∧ ∀ {N₁ N₂ : ℕ} (_ : 0 < N₁) (_ : 0 < N₂),
      ∃ (p : ℕ) (γ : ℝ) (θ t : Fin p → ℝ),
        (p : ℝ) ≤ C * Real.sqrt (N₁ : ℝ) ∧
        ∀ i : Fin N₁,
          ket (Sum.inl i : Fin N₁ ⊕ Fin N₂) =
            Complex.exp (-Complex.I * (γ : ℂ)) •
              Matrix.toEuclideanLin
                (altSearchProd ((completeBipartiteGraph (Fin N₁) (Fin N₂)).adjMatrix ℂ)
                  (Sum.inl i) θ t)
                (bipartiteLeftState N₁ N₂) := by
  obtain ⟨p₃, γ₃, β₃, h3⟩ := exists_const_three_grover
  refine ⟨max 2 ((p₃ : ℝ) / Real.sqrt 3),
    lt_of_lt_of_le (by norm_num) (le_max_left _ _), fun {N₁ N₂} hN₁ hN₂ ↦ ?_⟩
  by_cases h1 : N₁ = 1
  · subst h1
    refine ⟨0, 0, Fin.elim0, Fin.elim0, ?_, fun i ↦ ?_⟩
    · rw [Nat.cast_zero]
      exact mul_nonneg (le_trans (by norm_num : (0 : ℝ) ≤ 2) (le_max_left _ _))
        (Real.sqrt_nonneg _)
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    rw [altSearchProd_zero, toEuclideanLin_one_apply]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_smul]
    ext u
    cases u with
    | inl k =>
      have hk : k = 0 := Subsingleton.elim k 0
      subst hk
      simp [ket_apply, bipartiteLeftState_inl]
    | inr j => simp [ket_apply, bipartiteLeftState_inr]
  · by_cases h2 : N₁ = 2
    · subst h2
      let ω : ℝ := Real.sqrt ((2 : ℝ) * (N₂ : ℝ))
      refine ⟨2, Real.pi, ![Real.pi, 0], ![Real.pi / (2 * ω), Real.pi / (4 * ω)], ?_,
        bipartite_search_two_left hN₂⟩
      have hsq2 : (1 : ℝ) ≤ Real.sqrt 2 := by
        rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
      have hmax : (2 : ℝ) ≤ max 2 ((p₃ : ℝ) / Real.sqrt 3) := le_max_left _ _
      push_cast
      nlinarith
    · by_cases h3_eq : N₁ = 3
      · subst h3_eq
        let t₃ : ℝ := Real.pi / Real.sqrt ((3 : ℝ) * (N₂ : ℝ))
        refine ⟨p₃, γ₃, β₃, fun _ ↦ t₃, ?_, fun i ↦ ?_⟩
        · have hmax : (p₃ : ℝ) / Real.sqrt 3 ≤ max 2 ((p₃ : ℝ) / Real.sqrt 3) := le_max_right _ _
          have hpos3 : (0 : ℝ) < Real.sqrt 3 := by positivity
          calc (p₃ : ℝ) = ((p₃ : ℝ) / Real.sqrt 3) * Real.sqrt 3 :=
                (div_mul_cancel₀ _ hpos3.ne').symm
            _ ≤ max 2 ((p₃ : ℝ) / Real.sqrt 3) * Real.sqrt (3 : ℕ) := by
                push_cast; exact mul_le_mul_of_nonneg_right hmax hpos3.le
        · have ht₃ : t₃ = Real.pi / Real.sqrt (((3 : ℕ) : ℝ) * (N₂ : ℝ)) := by simp [t₃]
          rw [ht₃, altSearchProd_eq_groverPhaseProd_bipartite (by omega) hN₂ i β₃]
          exact h3 hN₂ i
      · have hge4 : 4 ≤ N₁ := by omega
        let i₀ : Fin N₁ := ⟨0, hN₁⟩
        let s₁ := bipartiteLeftState N₁ N₂
        have hs₁ : ‖s₁‖ = 1 := norm_bipartiteLeftState hN₁
        have hm₀ : ‖ket (Sum.inl i₀ : Fin N₁ ⊕ Fin N₂)‖ = 1 := norm_ket _
        have hinner : ‖⟪ket (Sum.inl i₀ : Fin N₁ ⊕ Fin N₂), s₁⟫_ℂ‖ = (Real.sqrt (N₁ : ℝ))⁻¹ := by
          rw [inner_ket_inl_bipartiteLeftState, norm_inv, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN₁))]
        have hpos : 0 < ‖⟪ket (Sum.inl i₀ : Fin N₁ ⊕ Fin N₂), s₁⟫_ℂ‖ := hinner ▸ by positivity
        have hle_half : ‖⟪ket (Sum.inl i₀ : Fin N₁ ⊕ Fin N₂), s₁⟫_ℂ‖ ≤ 1 / 2 := by
          rw [hinner, one_div]
          have hsq4 : (2 : ℝ) ≤ Real.sqrt (N₁ : ℝ) := by
            rw [Real.le_sqrt (by norm_num) (Nat.cast_nonneg _)]
            have : (4 : ℝ) ≤ (N₁ : ℝ) := by exact_mod_cast hge4
            linarith
          exact inv_anti₀ (by norm_num) hsq4
        obtain ⟨p, γ, β, _, hp_inv, _, _, heq₀⟩ := lemma1_of_le_half hs₁ hm₀ hpos hle_half
        rw [hinner, one_div, inv_inv] at hp_inv
        let t_val : ℝ := Real.pi / Real.sqrt ((N₁ : ℝ) * (N₂ : ℝ))
        have heq_search₀ : ket (Sum.inl i₀ : Fin N₁ ⊕ Fin N₂) =
            Complex.exp (-Complex.I * (γ : ℂ)) •
              Matrix.toEuclideanLin
                (altSearchProd ((completeBipartiteGraph (Fin N₁) (Fin N₂)).adjMatrix ℂ)
                  (Sum.inl i₀) β (fun _ ↦ t_val)) s₁ := by
          rw [altSearchProd_eq_groverPhaseProd_bipartite hN₁ hN₂ i₀ β]
          exact heq₀
        refine ⟨p, γ, β, fun _ ↦ t_val, ?_, fun i ↦ ?_⟩
        · have hmax : (1 : ℝ) ≤ max 2 ((p₃ : ℝ) / Real.sqrt 3) :=
            le_trans (by norm_num) (le_max_left _ _)
          have hsq_nonneg : 0 ≤ Real.sqrt (N₁ : ℝ) := Real.sqrt_nonneg _
          nlinarith
        · let e := swapLeftEquiv N₁ N₂ i₀ i
          have he_m : e (Sum.inl i₀) = Sum.inl i := by
            simp [e, swapLeftEquiv]
          have hs_inl : ∀ k : Fin N₁, e.symm (Sum.inl k) = Sum.inl ((Equiv.swap i₀ i).symm k) :=
            fun _ ↦ rfl
          have hs_inr : ∀ j : Fin N₂, e.symm (Sum.inr j) = Sum.inr j := fun _ ↦ rfl
          have he_s₁ : permVec e s₁ = s₁ := by
            ext u; cases u with
            | inl k => simp only [permVec_apply, hs_inl, s₁, bipartiteLeftState_inl]
            | inr j => simp only [permVec_apply, hs_inr, s₁, bipartiteLeftState_inr]
          have he_s₂ : permVec e (bipartiteRightState N₁ N₂) = bipartiteRightState N₁ N₂ := by
            ext u; cases u with
            | inl k => simp only [permVec_apply, hs_inl, bipartiteRightState_inl]
            | inr j => simp only [permVec_apply, hs_inr, bipartiteRightState_inr]
          have hperm := congrArg (permVec e) heq_search₀
          rw [permVec_ket, permVec_smul,
            ← bipartite_altSearchProd_permVec hN₁ hN₂ hN₁ hN₂ rfl e (Or.inl ⟨he_s₁, he_s₂⟩),
            he_m, he_s₁] at hperm
          exact hperm

/-- **Theorem 3 (`main.tex:384-441`) — Unconditional for all `N₁ ≥ 1, N₂ ≥ 1`**:
There exists a universal constant `C > 0` such that for every complete bipartite graph
`K(N₁, N₂)` (`N₁, N₂ ≥ 1`), there exist marked-vertex-independent schedules `(p₁, γ₁, θ₁, t₁)` (from
`|s₁⟩`) and `(p₂, γ₂, θ₂, t₂)` (from `|s₂⟩`) with total oracle-query count
`p₁ + p₂ ≤ C * √(N₁ + N₂)` that deterministically find any marked vertex `m : Fin N₁ ⊕ Fin N₂`
with measurement probability `1` (in stage 1 when `m ∈ V₁`, and in stage 2 when `m ∈ V₂`). -/
theorem theorem3_completeBipartite :
    ∃ C : ℝ, 0 < C ∧ ∀ {N₁ N₂ : ℕ} (_ : 0 < N₁) (_ : 0 < N₂),
      ∃ (p₁ p₂ : ℕ) (γ₁ γ₂ : ℝ) (θ₁ t₁ : Fin p₁ → ℝ) (θ₂ t₂ : Fin p₂ → ℝ),
        ((p₁ + p₂ : ℕ) : ℝ) ≤ C * Real.sqrt ((N₁ + N₂ : ℕ) : ℝ) ∧
        (∀ i : Fin N₁,
          let ψ₁ := Matrix.toEuclideanLin
            (altSearchProd ((completeBipartiteGraph (Fin N₁) (Fin N₂)).adjMatrix ℂ)
              (Sum.inl i) θ₁ t₁) (bipartiteLeftState N₁ N₂)
          ket (Sum.inl i : Fin N₁ ⊕ Fin N₂) = Complex.exp (-Complex.I * (γ₁ : ℂ)) • ψ₁ ∧
          measureProb ψ₁ {Sum.inl i} = 1) ∧
        (∀ j : Fin N₂,
          let ψ₂ := Matrix.toEuclideanLin
            (altSearchProd ((completeBipartiteGraph (Fin N₁) (Fin N₂)).adjMatrix ℂ)
              (Sum.inr j) θ₂ t₂) (bipartiteRightState N₁ N₂)
          ket (Sum.inr j : Fin N₁ ⊕ Fin N₂) = Complex.exp (-Complex.I * (γ₂ : ℂ)) • ψ₂ ∧
          measureProb ψ₂ {Sum.inr j} = 1) := by
  obtain ⟨C₀, hC₀_pos, hLeft⟩ := completeBipartite_search_left
  refine ⟨C₀ * Real.sqrt 2, by positivity, fun {N₁ N₂} hN₁ hN₂ ↦ ?_⟩
  obtain ⟨p₁, γ₁, θ₁, t₁, hp₁, hL⟩ := hLeft hN₁ hN₂
  obtain ⟨p₂, γ₂, θ₂, t₂, hp₂, hR_swapped⟩ := hLeft hN₂ hN₁
  let e : (Fin N₂ ⊕ Fin N₁) ≃ (Fin N₁ ⊕ Fin N₂) := Equiv.sumComm (Fin N₂) (Fin N₁)
  have he_s₁ : permVec e (bipartiteLeftState N₂ N₁) = bipartiteRightState N₁ N₂ := by
    ext u; cases u with
    | inl i => simp [e, permVec_apply, bipartiteLeftState_inr, bipartiteRightState_inl]
    | inr j => simp [e, permVec_apply, bipartiteLeftState_inl, bipartiteRightState_inr]
  have he_s₂ : permVec e (bipartiteRightState N₂ N₁) = bipartiteLeftState N₁ N₂ := by
    ext u; cases u with
    | inl i => simp [e, permVec_apply, bipartiteRightState_inr, bipartiteLeftState_inl]
    | inr j => simp [e, permVec_apply, bipartiteRightState_inl, bipartiteLeftState_inr]
  have hsqrt_sum : Real.sqrt (N₁ : ℝ) + Real.sqrt (N₂ : ℝ) ≤
      Real.sqrt 2 * Real.sqrt ((N₁ + N₂ : ℕ) : ℝ) := by
    have hnonneg : 0 ≤ Real.sqrt (N₁ : ℝ) + Real.sqrt (N₂ : ℝ) := by positivity
    have hsq : (Real.sqrt (N₁ : ℝ) + Real.sqrt (N₂ : ℝ)) ^ 2 ≤
        (Real.sqrt 2 * Real.sqrt ((N₁ + N₂ : ℕ) : ℝ)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (Nat.cast_nonneg _)]
      have h1 : Real.sqrt (N₁ : ℝ) ^ 2 = (N₁ : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
      have h2 : Real.sqrt (N₂ : ℝ) ^ 2 = (N₂ : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
      rw [Nat.cast_add]
      nlinarith [sq_nonneg (Real.sqrt (N₁ : ℝ) - Real.sqrt (N₂ : ℝ))]
    nlinarith [mul_nonneg (Real.sqrt_nonneg 2) (Real.sqrt_nonneg ((N₁ + N₂ : ℕ) : ℝ))]
  refine ⟨p₁, p₂, γ₁, γ₂, θ₁, t₁, θ₂, t₂, ?_, fun i ↦ ?_, fun j ↦ ?_⟩
  · rw [Nat.cast_add]
    calc (p₁ : ℝ) + (p₂ : ℝ) ≤ C₀ * (Real.sqrt (N₁ : ℝ) + Real.sqrt (N₂ : ℝ)) := by linarith
      _ ≤ C₀ * (Real.sqrt 2 * Real.sqrt ((N₁ + N₂ : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hsqrt_sum hC₀_pos.le
      _ = C₀ * Real.sqrt 2 * Real.sqrt ((N₁ + N₂ : ℕ) : ℝ) := by ring
  · exact ⟨hL i, measureProb_singleton_eq_one_of_phase (hL i)⟩
  · have hperm := congrArg (permVec e) (hR_swapped j)
    have he_m : e (Sum.inl j) = Sum.inr j := rfl
    rw [permVec_ket, permVec_smul,
      ← bipartite_altSearchProd_permVec hN₂ hN₁ hN₁ hN₂ (Nat.mul_comm N₂ N₁) e
        (Or.inr ⟨he_s₁, he_s₂⟩),
      he_m, he_s₁] at hperm
    exact ⟨hperm, measureProb_singleton_eq_one_of_phase hperm⟩

end Theorem3

end Papers.arxiv_2307_16133
