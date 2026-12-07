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

public import Papers.arxiv_2307_16133.KroneckerReduction

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Isomorphism Transport and Vertex-Transitive Eigenbasis Frame Reduction

Shared infrastructure supporting universal deterministic search on Rook graphs (`K_m □ K_n`) and
Complete-Square graphs (`K_n □ Q_2`):

* `exp_neg_I_real`: real-angle Euler formula for `exp (-i r)`.
* `altSearchProd_lapMatrix_permVec` / `altSearchProd_of_iso` / `vt_search_of_single_vertex` /
  `vt_search_of_e0_prep`: graph-isomorphism and vertex-transitivity transport for `altSearchProd`.
* `vt_eigenbasis_frame` / `evalFrameStep` / `evalFrameProd` / `vt_altWalkProd_frame`: reduction of
  alternating quantum walk dynamics on any connected vertex-transitive graph with `k` distinct
  integer Laplacian eigenvalues to explicit `k`-dimensional complex coefficient recurrences.
-/

public section

open scoped BigOperators ComplexConjugate Matrix InnerProductSpace
open Cslib.Quantum SimpleGraph

namespace Papers.arxiv_2307_16133

section EigenbasisFrame

/-- Euler formula for `Complex.exp (-Complex.I * r)` at real angles `r : ℝ`. -/
theorem exp_neg_I_real (r : ℝ) :
    Complex.exp (-Complex.I * (r : ℂ)) = (Real.cos r : ℂ) - Complex.I * (Real.sin r : ℂ) := by
  rw [show -Complex.I * (r : ℂ) = ((-r : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
  push_cast; ring

/-- Equivariance of `altSearchProd` under graph isomorphisms. -/
theorem altSearchProd_lapMatrix_permVec {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) (m : V) {p : ℕ}
    (θ t : Fin p → ℝ) (v : EuclideanSpace ℂ V) :
    Matrix.toEuclideanLin (altSearchProd (H.lapMatrix ℂ) (e m) θ t) (permVec e.toEquiv v) =
      permVec e.toEquiv (Matrix.toEuclideanLin (altSearchProd (G.lapMatrix ℂ) m θ t) v) := by
  induction p generalizing v with
  | zero => simp [altSearchProd_zero]
  | succ p ih =>
    rw [altSearchProd_succ, toEuclideanLin_mul_apply, toEuclideanLin_mul_apply,
      altSearchProd_succ, toEuclideanLin_mul_apply, toEuclideanLin_mul_apply]
    rw [ih, show e m = e.toEquiv m from rfl,
      toEuclideanLin_phaseOp_ket_permVec e.toEquiv m (θ 0),
      toEuclideanLin_walkOp_lapMatrix_permVec]

/-- **Isomorphism transport for `altSearchProd`**: if `e : G ≃g H` and `(p, γ, θ, t)` solves
deterministic search on `G`, the exact same `(p, γ, θ, t)` solves deterministic search on `H`. -/
theorem altSearchProd_of_iso {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) {p : ℕ} {γ : ℝ} {θ t : Fin p → ℝ}
    (hG : ∀ u : V,
      let ψ := Matrix.toEuclideanLin (altSearchProd (G.lapMatrix ℂ) u θ t) (uniformState V)
      ket u = Complex.exp (-Complex.I * (γ : ℂ)) • ψ ∧ measureProb ψ {u} = 1)
    (v : W) :
    let ψ := Matrix.toEuclideanLin (altSearchProd (H.lapMatrix ℂ) v θ t) (uniformState W)
    ket v = Complex.exp (-Complex.I * (γ : ℂ)) • ψ ∧ measureProb ψ {v} = 1 := by
  have h1 := (hG (e.symm v)).1
  have hperm := congrArg (permVec e.toEquiv) h1
  have hsmul : permVec e.toEquiv (Complex.exp (-Complex.I * (γ : ℂ)) •
      Matrix.toEuclideanLin (altSearchProd (G.lapMatrix ℂ) (e.symm v) θ t) (uniformState V)) =
      Complex.exp (-Complex.I * (γ : ℂ)) • permVec e.toEquiv
        (Matrix.toEuclideanLin (altSearchProd (G.lapMatrix ℂ) (e.symm v) θ t)
          (uniformState V)) := by
    ext x; simp [permVec_apply]
  have hev : e (e.symm v) = v := e.apply_symm_apply v
  have hev' : e.toEquiv (e.symm v) = v := e.toEquiv.apply_symm_apply v
  rw [permVec_ket, hsmul, ← altSearchProd_lapMatrix_permVec e, permVec_uniformState,
    hev', hev] at hperm
  exact ⟨hperm, measureProb_singleton_eq_one_of_phase hperm⟩

/-- Canonical orthonormal eigenspace frame `{e_j}` on any connected vertex-transitive graph `G`
whose integer Laplacian eigenvalues are covered by distinct integers `vals : Fin k → ℤ`
(`vals 0 = 0`). -/
theorem vt_eigenbasis_frame {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) (hvt : G.IsVertexTransitive)
    {lam : V → ℤ} (hlam : ∀ i, (G.isHermitian_lapMatrix ℝ).eigenvalues i = (lam i : ℝ))
    {k : ℕ} [NeZero k] (vals : Fin k → ℤ) (hinj : Function.Injective vals)
    (hvals0 : vals 0 = 0) (hcov : ∀ i : V, ∃ j : Fin k, lam i = vals j)
    (hpos_mult : ∀ j : Fin k, 0 < (Finset.univ.filter fun i : V ↦ lam i = vals j).card)
    (m : V) :
    ∃ (e : Fin k → EuclideanSpace ℂ V) (sgn : ℝ),
      (sgn = 1 ∨ sgn = -1) ∧
      (∀ j₁ j₂, ⟪e j₁, e j₂⟫_ℂ = if j₁ = j₂ then 1 else 0) ∧
      (∀ j t, Matrix.toEuclideanLin (walkOp (G.lapMatrix ℂ) t) (e j) =
        Complex.exp (-Complex.I * (t : ℂ) * (vals j : ℂ)) • e j) ∧
      (uniformState V = (sgn : ℂ) • e 0) ∧
      (ket m = ∑ j : Fin k,
        (Real.sqrt (((Finset.univ.filter fun i : V ↦ lam i = vals j).card : ℝ) /
          (Fintype.card V : ℝ)) : ℂ) • e j) := by
  have : Nonempty V := hconn.nonempty
  let hL := G.isHermitian_lapMatrix ℝ
  let η : V → EuclideanSpace ℂ V := fun i ↦ realToComplexVec (hL.eigenvectorBasis i)
  let α : V → ℝ := fun i ↦ (hL.eigenvectorBasis i).ofLp m
  obtain ⟨hη_norm, hη_orth, heig, _, _⟩ := lemma2_ii_real_eigenbasis G
  have heig_lam : ∀ i, Matrix.toEuclideanLin (G.lapMatrix ℂ) (η i) = (lam i : ℂ) • η i := by
    intro i; dsimp only [η]; rw [heig i, hlam i]; push_cast; rfl
  let S : Fin k → Finset V := fun j ↦ Finset.univ.filter fun i : V ↦ lam i = vals j
  let e : Fin k → EuclideanSpace ℂ V := fun j ↦ subsetState η α (S j)
  have hN_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hw_eq : ∀ j : Fin k,
      subsetWeight α (S j) = ((S j).card : ℝ) / (Fintype.card V : ℝ) := fun j ↦
    IsVertexTransitive.subsetWeight_eq_card_div hvt hlam m fun a b hab ↦ by simp [S, hab]
  have hw_pos : ∀ j : Fin k, 0 < subsetWeight α (S j) := fun j ↦ by
    rw [hw_eq j]; exact div_pos (Nat.cast_pos.mpr (hpos_mult j)) hN_pos
  have hsum1 : subsetWeight α Finset.univ = 1 := by
    have h := vertexTransitive_subsetWeight_lambdaIdx hvt hlam m 0
    rw [lambdaIdx_zero, Finset.card_univ, div_self hN_pos.ne'] at h
    exact h
  have horth : ∀ j₁ j₂, ⟪e j₁, e j₂⟫_ℂ = if j₁ = j₂ then 1 else 0 := by
    intro j₁ j₂
    by_cases h : j₁ = j₂
    · subst h; simp only [↓reduceIte]
      rw [inner_self_eq_norm_sq_to_K, norm_subsetState hη_norm hη_orth (hw_pos j₁)]
      norm_num
    · simp only [h, ↓reduceIte]
      refine inner_subsetState_of_disjoint hη_norm hη_orth ?_
      refine Finset.disjoint_filter.mpr fun i _ h1 h2 ↦ h (hinj (h1.symm.trans h2))
  have hwalk : ∀ j t, Matrix.toEuclideanLin (walkOp (G.lapMatrix ℂ) t) (e j) =
      Complex.exp (-Complex.I * (t : ℂ) * (vals j : ℂ)) • e j := by
    intro j t
    simp only [e, subsetState_eq, map_smul, map_sum]
    rw [smul_comm (Complex.exp _) ((Real.sqrt (subsetWeight α (S j)) : ℂ)⁻¹)]
    congr 1
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [toEuclideanLin_walkOp_of_eigenvector (heig_lam i),
      (Finset.mem_filter.mp hi).2, smul_comm]
  obtain ⟨sgn, hsgn, hsgn_eq⟩ := connected_wVec_spectralDepth_eq_uniformState hconn hlam m
  have he0_eq : e 0 = (sgn : ℂ) • uniformState V := by
    have hS0 : S 0 = lambdaIdx lam (spectralDepth lam) := by
      rw [lambdaIdx_spectralDepth_eq_filter_zero lam]
      ext i; simp [S, hvals0]
    rw [← hsgn_eq, wVec_eq_subsetState lam η hsum1, ← hS0]
  have hunif : uniformState V = (sgn : ℂ) • e 0 := by
    rw [he0_eq, smul_smul, ← Complex.ofReal_mul]
    have hsgn2 : sgn * sgn = 1 := by rcases hsgn with rfl | rfl <;> norm_num
    rw [hsgn2, Complex.ofReal_one, one_smul]
  have hket : ket m = ∑ j : Fin k,
      (Real.sqrt (((S j).card : ℝ) / (Fintype.card V : ℝ)) : ℂ) • e j := by
    rw [ket_eq_sum_real_eigenbasis G m]
    have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin k)) S := fun j₁ _ j₂ _ hne ↦
      Finset.disjoint_filter.mpr fun i _ h1 h2 ↦ hne (hinj (h1.symm.trans h2))
    have huniv : (Finset.univ : Finset (Fin k)).biUnion S = Finset.univ := by
      ext i
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true, S, Finset.mem_filter]
      exact hcov i
    conv_lhs => rw [← huniv, Finset.sum_biUnion hdisj]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← hw_eq j]
    simp only [e, subsetState_eq, smul_smul]
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul,
      mul_inv_cancel₀ (Real.sqrt_pos.mpr (hw_pos j)).ne', Complex.ofReal_one, one_smul]
  exact ⟨e, sgn, hsgn, horth, hwalk, hunif, hket⟩

/-- Single alternating step coefficient update on an orthonormal Laplacian eigenspace frame. -/
@[expose] noncomputable def evalFrameStep {k : ℕ} (vals : Fin k → ℤ) (w : Fin k → ℝ) (θ t : ℝ)
    (z : Fin k → ℂ) : Fin k → ℂ :=
  let z' : Fin k → ℂ := fun j ↦ z j * Complex.exp (-Complex.I * (t : ℂ) * (vals j : ℂ))
  let dot : ℂ := ∑ l : Fin k, (w l : ℂ) * z' l
  let c : ℂ := 1 - Complex.exp (-Complex.I * (θ : ℂ))
  fun j ↦ z' j - c * dot * (w j : ℂ)

theorem evalFrameStep_apply {k : ℕ} (vals : Fin k → ℤ) (w : Fin k → ℝ) (θ t : ℝ)
    (z : Fin k → ℂ) (j : Fin k) :
    evalFrameStep vals w θ t z j =
      z j * Complex.exp (-Complex.I * (t : ℂ) * (vals j : ℂ)) -
        (1 - Complex.exp (-Complex.I * (θ : ℂ))) *
          (∑ l : Fin k, (w l : ℂ) *
            (z l * Complex.exp (-Complex.I * (t : ℂ) * (vals l : ℂ)))) *
          (w j : ℂ) := rfl

/-- Iterated alternating walk coefficient update matching `altWalkProd`. -/
@[expose] noncomputable def evalFrameProd {k : ℕ} (vals : Fin k → ℤ) (w : Fin k → ℝ) :
    {p : ℕ} → (Fin p → ℝ) → (Fin p → ℝ) → (Fin k → ℂ) → (Fin k → ℂ)
  | 0, _, _, z => z
  | _ + 1, θ, t, z =>
      evalFrameStep vals w (θ 0) (t 0)
        (evalFrameProd vals w (fun j ↦ θ j.succ) (fun j ↦ t j.succ) z)

theorem evalFrameProd_zero {k : ℕ} (vals : Fin k → ℤ) (w : Fin k → ℝ)
    (θ t : Fin 0 → ℝ) (z : Fin k → ℂ) :
    evalFrameProd vals w θ t z = z := rfl

theorem evalFrameProd_succ {k p : ℕ} (vals : Fin k → ℤ) (w : Fin k → ℝ)
    (θ t : Fin (p + 1) → ℝ) (z : Fin k → ℂ) :
    evalFrameProd vals w θ t z =
      evalFrameStep vals w (θ 0) (t 0)
        (evalFrameProd vals w (fun j ↦ θ j.succ) (fun j ↦ t j.succ) z) := rfl

theorem vt_step_frame {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    {H : Matrix V V ℂ} {m : V} {e : Fin k → EuclideanSpace ℂ V}
    {vals : Fin k → ℤ} {w : Fin k → ℝ}
    (horth : ∀ j₁ j₂, ⟪e j₁, e j₂⟫_ℂ = if j₁ = j₂ then 1 else 0)
    (heig : ∀ j t, Matrix.toEuclideanLin (walkOp H t) (e j) =
      Complex.exp (-Complex.I * (t : ℂ) * (vals j : ℂ)) • e j)
    (hket : ket m = ∑ j : Fin k, (w j : ℂ) • e j)
    (θ t : ℝ) (z : Fin k → ℂ) :
    Matrix.toEuclideanLin (phaseOp (ket m) θ * walkOp H t) (∑ j : Fin k, z j • e j) =
      ∑ j : Fin k, evalFrameStep vals w θ t z j • e j := by
  rw [toEuclideanLin_mul_apply, map_sum]
  have hwalk : (∑ j : Fin k, Matrix.toEuclideanLin (walkOp H t) (z j • e j)) =
      ∑ j : Fin k, (z j * Complex.exp (-Complex.I * (t : ℂ) * (vals j : ℂ))) • e j := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, heig j t, smul_smul]
  rw [hwalk]
  set z' : Fin k → ℂ := fun j ↦ z j * Complex.exp (-Complex.I * (t : ℂ) * (vals j : ℂ))
  rw [toEuclideanLin_phaseOp]
  have hinner : ⟪ket m, ∑ l : Fin k, z' l • e l⟫_ℂ = ∑ l : Fin k, (w l : ℂ) * z' l := by
    rw [hket, sum_inner]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [inner_smul_left, inner_sum]
    simp only [Complex.conj_ofReal, inner_smul_right, horth, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [hinner, hket, Finset.smul_sum]
  simp only [smul_smul, evalFrameStep, sub_smul]
  rw [Finset.sum_sub_distrib]

theorem vt_altWalkProd_frame {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    {H : Matrix V V ℂ} {m : V} {e : Fin k → EuclideanSpace ℂ V}
    {vals : Fin k → ℤ} {w : Fin k → ℝ}
    (horth : ∀ j₁ j₂, ⟪e j₁, e j₂⟫_ℂ = if j₁ = j₂ then 1 else 0)
    (heig : ∀ j t, Matrix.toEuclideanLin (walkOp H t) (e j) =
      Complex.exp (-Complex.I * (t : ℂ) * (vals j : ℂ)) • e j)
    (hket : ket m = ∑ j : Fin k, (w j : ℂ) • e j)
    {p : ℕ} (θ t : Fin p → ℝ) (z : Fin k → ℂ) :
    Matrix.toEuclideanLin (altWalkProd H m θ t) (∑ j : Fin k, z j • e j) =
      ∑ j : Fin k, evalFrameProd vals w θ t z j • e j := by
  induction p with
  | zero => simp [altWalkProd_zero, evalFrameProd]
  | succ p ih =>
    rw [altWalkProd_succ, toEuclideanLin_mul_apply, ih, evalFrameProd]
    exact vt_step_frame horth heig hket (θ 0) (t 0) _

/-- On any vertex-transitive graph `G`, a single-vertex `altWalkProd` preparation of `uniformState`
broadcasts to a marked-vertex-independent `altSearchProd` solution for all `m : V`. -/
theorem vt_search_of_single_vertex {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hvt : G.IsVertexTransitive) (m₀ : V)
    {p : ℕ} {γ : ℝ} {θ t : Fin p → ℝ}
    (hm₀ : uniformState V = Complex.exp (-Complex.I * (γ : ℂ)) •
      Matrix.toEuclideanLin (altWalkProd (G.lapMatrix ℂ) m₀ θ t) (ket m₀)) :
    ∃ (γ' : ℝ) (θ' t' : Fin p → ℝ), ∀ m : V,
      let ψ := Matrix.toEuclideanLin (altSearchProd (G.lapMatrix ℂ) m θ' t') (uniformState V)
      ket m = Complex.exp (-Complex.I * (γ' : ℂ)) • ψ ∧ measureProb ψ {m} = 1 := by
  have hrev := altSearchProd_of_altWalkProd (G.isHermitian_lapMatrix ℂ) hm₀
  refine ⟨-γ, fun k ↦ -θ k.rev, fun k ↦ -t k.rev, fun m ↦ ?_⟩
  obtain ⟨φ, hφ⟩ := hvt m₀ m
  have hperm := congrArg (permVec φ.toEquiv) hrev
  have hsmul : permVec φ.toEquiv (Complex.exp (-Complex.I * ((-γ : ℝ) : ℂ)) •
      Matrix.toEuclideanLin (altSearchProd (G.lapMatrix ℂ) m₀ (fun k ↦ -θ k.rev)
        (fun k ↦ -t k.rev)) (uniformState V)) =
      Complex.exp (-Complex.I * ((-γ : ℝ) : ℂ)) • permVec φ.toEquiv
        (Matrix.toEuclideanLin (altSearchProd (G.lapMatrix ℂ) m₀ (fun k ↦ -θ k.rev)
          (fun k ↦ -t k.rev)) (uniformState V)) := by
    ext x; simp [permVec_apply]
  rw [permVec_ket, hsmul, ← altSearchProd_lapMatrix_permVec φ, permVec_uniformState,
    show φ.toEquiv m₀ = m from hφ, show φ m₀ = m from hφ] at hperm
  exact ⟨hperm, measureProb_singleton_eq_one_of_phase hperm⟩

/-- Absorb `uniformState V = (sgn : ℂ) • e₀` (`sgn = ±1`) and broadcast single-vertex `e₀`
preparation across any vertex-transitive graph. -/
theorem vt_search_of_e0_prep {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hvt : G.IsVertexTransitive) (m₀ : V)
    {e₀ : EuclideanSpace ℂ V} {sgn : ℝ} (hsgn : sgn = 1 ∨ sgn = -1)
    (hunif : uniformState V = (sgn : ℂ) • e₀)
    {p : ℕ} {γ : ℝ} {θ t : Fin p → ℝ}
    (he₀ : e₀ = Complex.exp (-Complex.I * (γ : ℂ)) •
      Matrix.toEuclideanLin (altWalkProd (G.lapMatrix ℂ) m₀ θ t) (ket m₀)) :
    ∃ (γ' : ℝ) (θ' t' : Fin p → ℝ), ∀ m : V,
      let ψ := Matrix.toEuclideanLin (altSearchProd (G.lapMatrix ℂ) m θ' t') (uniformState V)
      ket m = Complex.exp (-Complex.I * (γ' : ℂ)) • ψ ∧ measureProb ψ {m} = 1 := by
  let γ₁ : ℝ := if sgn = 1 then γ else γ - Real.pi
  have hm₀ : uniformState V = Complex.exp (-Complex.I * (γ₁ : ℂ)) •
      Matrix.toEuclideanLin (altWalkProd (G.lapMatrix ℂ) m₀ θ t) (ket m₀) := by
    rw [hunif, he₀, smul_smul]
    congr 1
    rcases hsgn with rfl | rfl
    · simp [γ₁]
    · simp only [γ₁, show (-1 : ℝ) ≠ 1 by norm_num, ↓reduceIte, Complex.ofReal_sub,
        Complex.ofReal_neg, Complex.ofReal_one]
      have harg : -Complex.I * ((γ : ℂ) - (Real.pi : ℂ)) =
          (Real.pi : ℂ) * Complex.I + -Complex.I * (γ : ℂ) := by ring
      rw [harg, Complex.exp_add, Complex.exp_pi_mul_I]
  exact vt_search_of_single_vertex hvt m₀ hm₀

end EigenbasisFrame

end Papers.arxiv_2307_16133
