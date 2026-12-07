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

public import Mathlib.Combinatorics.SimpleGraph.Prod
public import Papers.arxiv_2307_16133.SearchFramework

import Mathlib.Analysis.Complex.Arg
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Variable-Time Flattening and Kronecker Subspace Reduction

Infrastructure supporting deterministic spatial search across all Rook graphs (`K_m □ K_n`) and
all Complete-Square graphs (`K_n □ Q_2`):

* Variable-time flattening (`flatten_step_var`) turning any multi-step dual alternating schedule
  `∏ (phaseOp w₀ (θ'' k) * walkOp H (t'' k))` on an already prepared state `w₀` into a
  single `altWalkProd`.
* Kronecker product decomposition (`kronVecC`, `toEuclideanLin_walkOp_boxProd_kronVecC`,
  `toEuclideanLin_altWalkProd_boxProd_first_fixed`) reducing Stage 1 of search on `K_m □ H` at
  walk times `2π k / m` to single-factor dynamics on `H`, and Stage 2
  (`boxProd_completeGraph_stage2`) from `|a⟩ ⊗ |s_H⟩` to `|s_{Km □ H}⟩`.
-/

public section

open scoped BigOperators ComplexConjugate Matrix InnerProductSpace
open Cslib.Quantum SimpleGraph

namespace Papers.arxiv_2307_16133

/-! ### 1. Variable-Time Dual Flattening and Phase Helpers -/

section FlatteningAndHelpers

private lemma altWalkProd_congr_len {V : Type*} [Fintype V] [DecidableEq V]
    (H : Matrix V V ℂ) (m : V) {p q : ℕ} (h : p = q)
    {θ₁ t₁ : Fin p → ℝ} {θ₂ t₂ : Fin q → ℝ}
    (hθ : ∀ k : Fin p, θ₁ k = θ₂ (k.cast h))
    (ht : ∀ k : Fin p, t₁ k = t₂ (k.cast h)) :
    altWalkProd H m θ₁ t₁ = altWalkProd H m θ₂ t₂ := by
  subst h; congr 1 <;> funext k <;> [exact hθ k; exact ht k]

/-- Variable-time generalization of `exists_flattenIterated`: flattens
`(∏_{k=0}^{p''-1} A * phaseOp (ket m) (θ'' k) * Aᴴ * walkOp H (t'' k)) * A` into a single
`altWalkProd` of exact length `p'' * (2 * p + 1) + p`. -/
theorem exists_flattenIterated_var {p p'' : ℕ}
    (θ t : Fin p → ℝ) (θ'' t'' : Fin p'' → ℝ) :
    ∃ θ' t' : Fin (p'' * (2 * p + 1) + p) → ℝ,
      ∀ {V : Type*} [Fintype V] [DecidableEq V] {H : Matrix V V ℂ} (_ : H.IsHermitian) (m : V),
        altWalkProd H m θ' t' =
          (finProd fun k : Fin p'' ↦
            altWalkProd H m θ t * phaseOp (ket m) (θ'' k) *
              (altWalkProd H m θ t)ᴴ * walkOp H (t'' k)) *
          altWalkProd H m θ t := by
  induction p'' with
  | zero =>
    refine ⟨fun k ↦ θ (k.cast (by omega)), fun k ↦ t (k.cast (by omega)), ?_⟩
    intro V _ _ H _ m
    rw [finProd_zero, Matrix.one_mul]
    exact altWalkProd_congr_len H m (by omega) (fun _ ↦ rfl) (fun _ ↦ rfl)
  | succ p'' ih =>
    obtain ⟨θ_tail, t_tail, htail⟩ := ih (fun k ↦ θ'' k.succ) (fun k ↦ t'' k.succ)
    let blk := flattenBlock θ t (θ'' 0) (t'' 0)
    have hlen : (2 * p + 1) + (p'' * (2 * p + 1) + p) = (p'' + 1) * (2 * p + 1) + p := by ring
    refine ⟨fun k ↦ Fin.append blk.1 θ_tail (k.cast hlen.symm),
      fun k ↦ Fin.append blk.2 t_tail (k.cast hlen.symm), ?_⟩
    intro V _ _ H hH m
    have hcomp : altWalkProd H m (fun k ↦ Fin.append blk.1 θ_tail (k.cast hlen.symm))
        (fun k ↦ Fin.append blk.2 t_tail (k.cast hlen.symm)) =
        altWalkProd H m (Fin.append blk.1 θ_tail) (Fin.append blk.2 t_tail) :=
      altWalkProd_congr_len H m hlen.symm (fun _ ↦ rfl) (fun _ ↦ rfl)
    rw [hcomp, altWalkProd_append, altWalkProd_flattenBlock hH m, htail hH m, finProd_succ]
    simp only [Matrix.mul_assoc]

/-- **Variable-time flattening step**: given `A = altWalkProd H m θ t` preparing
`w₀ = e^{-iγ} A |m⟩`, and any dual alternating product
`w₁ = e^{-iγ''} (∏_{k} phaseOp w₀ (θ'' k) * walkOp H (t'' k)) w₀`,
produces a single `altWalkProd` of length `p'' * (2 * p + 1) + p` preparing `w₁` from `|m⟩`. -/
theorem flatten_step_var {V : Type*} [Fintype V] [DecidableEq V]
    {H : Matrix V V ℂ} (hH : H.IsHermitian) {m : V} {w₀ w₁ : EuclideanSpace ℂ V}
    {p p'' : ℕ} {γ γ'' : ℝ} {θ t : Fin p → ℝ} {θ'' t'' : Fin p'' → ℝ}
    (hA : w₀ = Complex.exp (-Complex.I * (γ : ℂ)) •
      Matrix.toEuclideanLin (altWalkProd H m θ t) (ket m))
    (hstep : w₁ = Complex.exp (-Complex.I * (γ'' : ℂ)) •
      Matrix.toEuclideanLin
        (finProd fun k : Fin p'' ↦ phaseOp w₀ (θ'' k) * walkOp H (t'' k)) w₀) :
    ∃ (θ' t' : Fin (p'' * (2 * p + 1) + p) → ℝ),
      w₁ = Complex.exp (-Complex.I * ((γ'' + γ : ℝ) : ℂ)) •
        Matrix.toEuclideanLin (altWalkProd H m θ' t') (ket m) := by
  obtain ⟨θ', t', hflat⟩ := exists_flattenIterated_var θ t θ'' t''
  refine ⟨θ', t', ?_⟩
  have hunit := altWalkProd_unitary hH m θ t
  have hconj : ∀ α : ℝ,
      altWalkProd H m θ t * phaseOp (ket m) α * (altWalkProd H m θ t)ᴴ = phaseOp w₀ α := by
    intro α
    rw [conj_phaseOp_eq_phaseOp hunit.1 hunit.2, hA, phaseOp_smul_unit]
    rw [show -Complex.I * (γ : ℂ) = ((-γ : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I (-γ)
  have hprod_eq :
      (finProd fun k : Fin p'' ↦
        altWalkProd H m θ t * phaseOp (ket m) (θ'' k) *
          (altWalkProd H m θ t)ᴴ * walkOp H (t'' k)) =
      (finProd fun k : Fin p'' ↦ phaseOp w₀ (θ'' k) * walkOp H (t'' k)) := by
    congr 1; funext k; rw [hconj (θ'' k)]
  rw [hflat hH m, hprod_eq, toEuclideanLin_mul_apply]
  have hA' : Matrix.toEuclideanLin (altWalkProd H m θ t) (ket m) =
      Complex.exp (Complex.I * (γ : ℂ)) • w₀ := by
    rw [hA, smul_smul, ← Complex.exp_add,
      show Complex.I * (γ : ℂ) + -Complex.I * (γ : ℂ) = 0 by ring, Complex.exp_zero, one_smul]
  rw [hA', map_smul, smul_smul, ← Complex.exp_add]
  have harg : -Complex.I * ((γ'' + γ : ℝ) : ℂ) + Complex.I * (γ : ℂ) =
      -Complex.I * (γ'' : ℂ) := by push_cast; ring
  rw [harg]
  exact hstep

/-- Every `z : ℂ` equals `(‖z‖ : ℂ) * Complex.exp (Complex.I * Complex.arg z)`. -/
lemma eq_norm_mul_exp_I_arg (z : ℂ) :
    z = (‖z‖ : ℂ) * Complex.exp (Complex.I * (Complex.arg z : ℂ)) := by
  by_cases hz : z = 0
  · simp [hz]
  · simp [mul_comm Complex.I, Complex.norm_mul_exp_arg_mul_I z]

/-- Given two nonzero complex numbers `z₁, z₂` of equal norm, there exists `φ : ℝ` such that
`z₂ = Complex.exp (Complex.I * (φ : ℂ)) * z₁`. -/
lemma exists_phase_between_of_norm_eq {z₁ z₂ : ℂ} (_ : z₁ ≠ 0)
    (hnorm : ‖z₁‖ = ‖z₂‖) :
    ∃ φ : ℝ, z₂ = Complex.exp (Complex.I * (φ : ℂ)) * z₁ := by
  refine ⟨Complex.arg z₂ - Complex.arg z₁, ?_⟩
  have h1 := eq_norm_mul_exp_I_arg z₁
  have h2 := eq_norm_mul_exp_I_arg z₂
  calc z₂ = (‖z₂‖ : ℂ) * Complex.exp (Complex.I * (Complex.arg z₂ : ℂ)) := h2
    _ = Complex.exp (Complex.I * ((Complex.arg z₂ - Complex.arg z₁ : ℝ) : ℂ)) *
          ((‖z₁‖ : ℂ) * Complex.exp (Complex.I * (Complex.arg z₁ : ℂ))) := by
        rw [hnorm]
        have he : Complex.exp (Complex.I * ((Complex.arg z₂ - Complex.arg z₁ : ℝ) : ℂ)) *
            Complex.exp (Complex.I * (Complex.arg z₁ : ℂ)) =
            Complex.exp (Complex.I * (Complex.arg z₂ : ℂ)) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
        rw [mul_left_comm, he]
    _ = Complex.exp (Complex.I * ((Complex.arg z₂ - Complex.arg z₁ : ℝ) : ℂ)) * z₁ := by
        rw [← h1]

end FlatteningAndHelpers

/-! ### 2. Kronecker Product and Cartesian-Product Subspace Reduction -/

section KroneckerReduction

private lemma toEuclideanLin_ofLp {V : Type*} [Fintype V] [DecidableEq V]
    (M : Matrix V V ℂ) (v : EuclideanSpace ℂ V) (i : V) :
    (Matrix.toEuclideanLin M v).ofLp i = (M *ᵥ v.ofLp) i := by
  simp [Matrix.toLpLin_apply]

/-- Complex Kronecker product of two Euclidean vectors. -/
noncomputable def kronVecC {V W : Type*}
    (x : EuclideanSpace ℂ V) (y : EuclideanSpace ℂ W) : EuclideanSpace ℂ (V × W) :=
  WithLp.toLp 2 fun p ↦ x.ofLp p.1 * y.ofLp p.2

@[simp]
theorem kronVecC_apply {V W : Type*}
    (x : EuclideanSpace ℂ V) (y : EuclideanSpace ℂ W) (p : V × W) :
    (kronVecC x y).ofLp p = x.ofLp p.1 * y.ofLp p.2 := by
  rw [kronVecC]

theorem kronVecC_add_left {V W : Type*}
    (x₁ x₂ : EuclideanSpace ℂ V) (y : EuclideanSpace ℂ W) :
    kronVecC (x₁ + x₂) y = kronVecC x₁ y + kronVecC x₂ y := by
  ext p; simp [add_mul]

theorem kronVecC_add_right {V W : Type*}
    (x : EuclideanSpace ℂ V) (y₁ y₂ : EuclideanSpace ℂ W) :
    kronVecC x (y₁ + y₂) = kronVecC x y₁ + kronVecC x y₂ := by
  ext p; simp [mul_add]

theorem kronVecC_smul_left {V W : Type*}
    (c : ℂ) (x : EuclideanSpace ℂ V) (y : EuclideanSpace ℂ W) :
    kronVecC (c • x) y = c • kronVecC x y := by
  ext p; simp [mul_assoc]

theorem kronVecC_smul_right {V W : Type*}
    (c : ℂ) (x : EuclideanSpace ℂ V) (y : EuclideanSpace ℂ W) :
    kronVecC x (c • y) = c • kronVecC x y := by
  ext p; simp [mul_left_comm]

theorem inner_kronVecC {V W : Type*} [Fintype V] [Fintype W]
    (x₁ x₂ : EuclideanSpace ℂ V) (y₁ y₂ : EuclideanSpace ℂ W) :
    ⟪kronVecC x₁ y₁, kronVecC x₂ y₂⟫_ℂ =
      ⟪x₁, x₂⟫_ℂ * ⟪y₁, y₂⟫_ℂ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, kronVecC_apply, starRingEnd_apply, star_mul',
    Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ ↦ by ring

theorem norm_kronVecC {V W : Type*} [Fintype V] [Fintype W]
    (x : EuclideanSpace ℂ V) (y : EuclideanSpace ℂ W) :
    ‖kronVecC x y‖ = ‖x‖ * ‖y‖ := by
  have hsq : ‖kronVecC x y‖ ^ 2 = (‖x‖ * ‖y‖) ^ 2 := by
    have h := inner_kronVecC x x y y
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K,
      inner_self_eq_norm_sq_to_K] at h
    have hr : (‖kronVecC x y‖ ^ 2 : ℝ) = ‖x‖ ^ 2 * ‖y‖ ^ 2 := by
      apply Complex.ofReal_injective
      push_cast
      exact h
    nlinarith
  nlinarith [norm_nonneg (kronVecC x y), mul_nonneg (norm_nonneg x) (norm_nonneg y)]

theorem kronVecC_ket {V W : Type*} [DecidableEq V] [DecidableEq W] (a : V) (b : W) :
    kronVecC (ket a) (ket b) = ket (a, b) := by
  ext ⟨u, v⟩
  by_cases ha : u = a <;> by_cases hb : v = b <;>
    simp [ket_apply, Prod.mk.injEq, ha, hb]

theorem kronVecC_uniformState {V W : Type*} [Fintype V] [Fintype W] :
    kronVecC (uniformState V) (uniformState W) = uniformState (V × W) := by
  ext ⟨u, v⟩
  simp only [kronVecC_apply, uniformState_apply, Fintype.card_prod, Nat.cast_mul]
  rw [Real.sqrt_mul (Nat.cast_nonneg _), Complex.ofReal_mul, mul_inv]

theorem toEuclideanLin_phaseOp_kronVecC {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W]
    {x : EuclideanSpace ℂ V} (hx : ‖x‖ = 1) (y z : EuclideanSpace ℂ W) (θ : ℝ) :
    Matrix.toEuclideanLin (phaseOp (kronVecC x y) θ) (kronVecC x z) =
      kronVecC x (Matrix.toEuclideanLin (phaseOp y θ) z) := by
  ext ⟨u, v⟩
  simp [toEuclideanLin_phaseOp, inner_kronVecC, hx, kronVecC_apply]
  ring

private lemma degree_boxProd {V W : Type*}
    (G : SimpleGraph V) (H : SimpleGraph W)
    (u : V) (v : W)
    [Fintype (G.neighborSet u)] [Fintype (H.neighborSet v)]
    [Fintype ((G □ H).neighborSet (u, v))] :
    (G □ H).degree (u, v) = G.degree u + H.degree v := by
  classical
  rw [← SimpleGraph.card_neighborSet_eq_degree,
    ← SimpleGraph.card_neighborSet_eq_degree,
    ← SimpleGraph.card_neighborSet_eq_degree]
  have h1 : ((G □ H).neighborSet (u, v)).toFinset =
      (G.neighborSet u).toFinset ×ˢ ({v} : Finset W) ∪
      ({u} : Finset V) ×ˢ (H.neighborSet v).toFinset := by
    ext ⟨a, b⟩
    simp only [Set.mem_toFinset, SimpleGraph.mem_neighborSet, SimpleGraph.boxProd_adj,
      Finset.mem_union, Finset.mem_product, Finset.mem_singleton]
    tauto
  have hdisj : Disjoint ((G.neighborSet u).toFinset ×ˢ ({v} : Finset W))
      (({u} : Finset V) ×ˢ (H.neighborSet v).toFinset) := by
    rw [Finset.disjoint_left]
    rintro ⟨a, b⟩ hA hB
    rw [Finset.mem_product, Set.mem_toFinset, SimpleGraph.mem_neighborSet] at hA
    rw [Finset.mem_product, Finset.mem_singleton] at hB
    exact G.loopless.irrefl u (hB.1 ▸ hA.1)
  rw [← Set.toFinset_card, ← Set.toFinset_card, ← Set.toFinset_card, h1,
    Finset.card_union_of_disjoint hdisj, Finset.card_product, Finset.card_product]
  simp only [Finset.card_singleton, mul_one, one_mul]

theorem toEuclideanLin_lapMatrix_boxProd_kronVecC {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel (G □ H).Adj]
    (x : EuclideanSpace ℂ V) (y : EuclideanSpace ℂ W) :
    Matrix.toEuclideanLin ((G □ H).lapMatrix ℂ) (kronVecC x y) =
      kronVecC (Matrix.toEuclideanLin (G.lapMatrix ℂ) x) y +
        kronVecC x (Matrix.toEuclideanLin (H.lapMatrix ℂ) y) := by
  ext ⟨u, v⟩
  simp only [toEuclideanLin_ofLp, Matrix.mulVec, dotProduct, WithLp.ofLp_add,
    Pi.add_apply, kronVecC_apply, Fintype.sum_prod_type]
  have hsum : (∑ u' : V, ∑ v' : W, ((G □ H).lapMatrix ℂ (u, v) (u', v') *
        (x.ofLp u' * y.ofLp v'))) =
      (∑ u' : V, (G.lapMatrix ℂ u u' * x.ofLp u')) * y.ofLp v +
        x.ofLp u * ∑ v' : W, (H.lapMatrix ℂ v v' * y.ofLp v') := by
    have hsplit : ∀ u' : V, (∑ v' : W, (G □ H).lapMatrix ℂ (u, v) (u', v') *
          (x.ofLp u' * y.ofLp v')) =
        (if u' = u then ((G.degree u : ℂ) + (H.degree v : ℂ)) * (x.ofLp u * y.ofLp v) -
            x.ofLp u * ∑ v' ∈ Finset.univ.filter (H.Adj v), y.ofLp v'
         else if G.Adj u u' then -(x.ofLp u' * y.ofLp v)
         else 0) := by
      intro u'
      by_cases hu : u' = u
      · subst hu
        rw [← Finset.add_sum_erase Finset.univ
          (fun v' ↦ (G □ H).lapMatrix ℂ (u', v) (u', v') * (x.ofLp u' * y.ofLp v'))
          (Finset.mem_univ v)]
        have hdiag : (G □ H).lapMatrix ℂ (u', v) (u', v) =
            (G.degree u' : ℂ) + (H.degree v : ℂ) := by
          have hno : ¬ (G □ H).Adj (u', v) (u', v) := (G □ H).loopless.irrefl _
          simp only [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, Matrix.sub_apply,
            Matrix.diagonal_apply, SimpleGraph.adjMatrix_apply, hno, ↓reduceIte, sub_zero]
          rw [← Nat.cast_add]
          convert congrArg (Nat.cast : ℕ → ℂ) (degree_boxProd G H u' v)
        rw [hdiag]; simp only [↓reduceIte]
        have hoff : ∑ v' ∈ Finset.univ.erase v,
            (G □ H).lapMatrix ℂ (u', v) (u', v') * (x.ofLp u' * y.ofLp v') =
            -(x.ofLp u' * ∑ v' ∈ Finset.univ.filter (H.Adj v), y.ofLp v') := by
          rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.erase v)
            (fun v' ↦ H.Adj v v')]
          have hz : ∑ v' ∈ (Finset.univ.erase v).filter (fun v' ↦ ¬ H.Adj v v'),
              (G □ H).lapMatrix ℂ (u', v) (u', v') * (x.ofLp u' * y.ofLp v') = 0 := by
            refine Finset.sum_eq_zero fun v' hv' ↦ ?_
            have hne : v ≠ v' := (Finset.mem_erase.mp (Finset.mem_filter.mp hv').1).1.symm
            have hn : ¬ H.Adj v v' := (Finset.mem_filter.mp hv').2
            simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix,
              SimpleGraph.adjMatrix_apply, SimpleGraph.boxProd_adj, hne, hn]
          rw [hz, add_zero]
          have hfil : (Finset.univ.erase v).filter (fun v' ↦ H.Adj v v') =
              Finset.univ.filter (H.Adj v) := by
            ext v'; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
              true_and]
            exact ⟨fun h ↦ h.2, fun h ↦ ⟨(H.ne_of_adj h).symm, h⟩⟩
          rw [hfil, Finset.mul_sum, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun v' hv' ↦ ?_
          have hadj : H.Adj v v' := (Finset.mem_filter.mp hv').2
          have hne : v ≠ v' := H.ne_of_adj hadj
          simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix,
            SimpleGraph.adjMatrix_apply, SimpleGraph.boxProd_adj, hne, hadj]
        rw [hoff, sub_eq_add_neg]
      · simp only [hu, ↓reduceIte]
        rw [Finset.sum_eq_single v]
        · by_cases hadj : G.Adj u u'
          · simp [hadj, SimpleGraph.lapMatrix, SimpleGraph.degMatrix,
              SimpleGraph.adjMatrix_apply, SimpleGraph.boxProd_adj, Ne.symm hu]
          · simp [hadj, SimpleGraph.lapMatrix, SimpleGraph.degMatrix,
              SimpleGraph.adjMatrix_apply, SimpleGraph.boxProd_adj, Ne.symm hu]
        · intro v' _ hv'
          simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix,
            SimpleGraph.adjMatrix_apply, SimpleGraph.boxProd_adj, Ne.symm hu, hv'.symm]
        · intro hv; exact absurd (Finset.mem_univ v) hv
    simp_rw [hsplit]
    have hGsum : ∑ u' : V, (if u' = u then ((G.degree u : ℂ) + (H.degree v : ℂ)) *
          (x.ofLp u * y.ofLp v) - x.ofLp u * ∑ v' ∈ Finset.univ.filter (H.Adj v), y.ofLp v'
        else if G.Adj u u' then -(x.ofLp u' * y.ofLp v) else 0) =
        ((G.degree u : ℂ) * x.ofLp u - ∑ u' ∈ Finset.univ.filter (G.Adj u), x.ofLp u') *
          y.ofLp v + x.ofLp u * ((H.degree v : ℂ) * y.ofLp v -
            ∑ v' ∈ Finset.univ.filter (H.Adj v), y.ofLp v') := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u)]
      simp only [↓reduceIte]
      have hrest : ∑ u' ∈ Finset.univ.erase u,
          (if u' = u then ((G.degree u : ℂ) + (H.degree v : ℂ)) * (x.ofLp u * y.ofLp v) -
            x.ofLp u * ∑ v' ∈ Finset.univ.filter (H.Adj v), y.ofLp v'
          else if G.Adj u u' then -(x.ofLp u' * y.ofLp v) else 0) =
          ∑ u' ∈ Finset.univ.erase u,
            if G.Adj u u' then -(x.ofLp u' * y.ofLp v) else 0 :=
        Finset.sum_congr rfl fun u' hu' ↦ ite_eq_right_iff.mpr fun h' ↦
          absurd h' (Finset.mem_erase.mp hu').1
      rw [hrest,
        ← Finset.sum_filter_add_sum_filter_not (Finset.univ.erase u) (fun u' ↦ G.Adj u u')]
      have hz : ∑ u' ∈ (Finset.univ.erase u).filter (fun u' ↦ ¬ G.Adj u u'),
          (if G.Adj u u' then -(x.ofLp u' * y.ofLp v) else 0) = 0 :=
        Finset.sum_eq_zero fun u' hu' ↦ by simp [(Finset.mem_filter.mp hu').2]
      have hfil : (Finset.univ.erase u).filter (fun u' ↦ G.Adj u u') =
          Finset.univ.filter (G.Adj u) := by
        ext u'; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨(G.ne_of_adj h).symm, h⟩⟩
      rw [hz, add_zero, hfil]
      have hsub : ∑ u' ∈ Finset.univ.filter (G.Adj u),
          (if G.Adj u u' then -(x.ofLp u' * y.ofLp v) else 0) =
          -(∑ u' ∈ Finset.univ.filter (G.Adj u), x.ofLp u') * y.ofLp v := by
        rw [← Finset.sum_neg_distrib, Finset.sum_mul]
        refine Finset.sum_congr rfl fun u' hu' ↦ by
          rw [ite_eq_left_iff.mpr (fun h' ↦ absurd (Finset.mem_filter.mp hu').2 h'), neg_mul]
      rw [hsub]; ring
    have hL1 : ∑ u' : V, G.lapMatrix ℂ u u' * x.ofLp u' =
        (G.degree u : ℂ) * x.ofLp u - ∑ u' ∈ Finset.univ.filter (G.Adj u), x.ofLp u' := by
      rw [← Finset.add_sum_erase Finset.univ (fun u' ↦ G.lapMatrix ℂ u u' * x.ofLp u')
          (Finset.mem_univ u),
        ← Finset.sum_filter_add_sum_filter_not (Finset.univ.erase u) (fun u' ↦ G.Adj u u')]
      have hz : ∑ u' ∈ (Finset.univ.erase u).filter (fun u' ↦ ¬ G.Adj u u'),
          G.lapMatrix ℂ u u' * x.ofLp u' = 0 :=
        Finset.sum_eq_zero fun u' hu' ↦ by
          have hne : u ≠ u' := (Finset.mem_erase.mp (Finset.mem_filter.mp hu').1).1.symm
          simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix,
            SimpleGraph.adjMatrix_apply, hne, (Finset.mem_filter.mp hu').2]
      have hfil : (Finset.univ.erase u).filter (fun u' ↦ G.Adj u u') =
          Finset.univ.filter (G.Adj u) := by
        ext u'; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨(G.ne_of_adj h).symm, h⟩⟩
      rw [hz, add_zero, hfil]
      have hdiag : G.lapMatrix ℂ u u = (G.degree u : ℂ) := by
        simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix_apply]
      have hoff : ∑ u' ∈ Finset.univ.filter (G.Adj u), G.lapMatrix ℂ u u' * x.ofLp u' =
          -∑ u' ∈ Finset.univ.filter (G.Adj u), x.ofLp u' := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun u' hu' ↦ by
          have hadj : G.Adj u u' := (Finset.mem_filter.mp hu').2
          simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix,
            SimpleGraph.adjMatrix_apply, G.ne_of_adj hadj, hadj]
      rw [hdiag, hoff, sub_eq_add_neg]
    have hL2 : ∑ v' : W, H.lapMatrix ℂ v v' * y.ofLp v' =
        (H.degree v : ℂ) * y.ofLp v - ∑ v' ∈ Finset.univ.filter (H.Adj v), y.ofLp v' := by
      rw [← Finset.add_sum_erase Finset.univ (fun v' ↦ H.lapMatrix ℂ v v' * y.ofLp v')
          (Finset.mem_univ v),
        ← Finset.sum_filter_add_sum_filter_not (Finset.univ.erase v) (fun v' ↦ H.Adj v v')]
      have hz : ∑ v' ∈ (Finset.univ.erase v).filter (fun v' ↦ ¬ H.Adj v v'),
          H.lapMatrix ℂ v v' * y.ofLp v' = 0 :=
        Finset.sum_eq_zero fun v' hv' ↦ by
          have hne : v ≠ v' := (Finset.mem_erase.mp (Finset.mem_filter.mp hv').1).1.symm
          simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix,
            SimpleGraph.adjMatrix_apply, hne, (Finset.mem_filter.mp hv').2]
      have hfil : (Finset.univ.erase v).filter (fun v' ↦ H.Adj v v') =
          Finset.univ.filter (H.Adj v) := by
        ext v'; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨(H.ne_of_adj h).symm, h⟩⟩
      rw [hz, add_zero, hfil]
      have hdiag : H.lapMatrix ℂ v v = (H.degree v : ℂ) := by
        simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix_apply]
      have hoff : ∑ v' ∈ Finset.univ.filter (H.Adj v), H.lapMatrix ℂ v v' * y.ofLp v' =
          -∑ v' ∈ Finset.univ.filter (H.Adj v), y.ofLp v' := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun v' hv' ↦ by
          have hadj : H.Adj v v' := (Finset.mem_filter.mp hv').2
          simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix,
            SimpleGraph.adjMatrix_apply, H.ne_of_adj hadj, hadj]
      rw [hdiag, hoff, sub_eq_add_neg]
    rw [hGsum, hL1, hL2]
  rw [hsum]

/-- Helper: every vector in `EuclideanSpace ℂ V` expands in the complexified real Laplacian
eigenbasis of `G`. -/
private lemma eq_sum_realEigenbasis {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : EuclideanSpace ℂ V) :
    let hG := G.isHermitian_lapMatrix ℝ
    let η : V → EuclideanSpace ℂ V := fun i ↦ realToComplexVec (hG.eigenvectorBasis i)
    v = ∑ i : V, ⟪η i, v⟫_ℂ • η i := by
  intro hG η
  let vre : EuclideanSpace ℝ V := WithLp.toLp 2 (fun w ↦ (v.ofLp w).re)
  let vim : EuclideanSpace ℝ V := WithLp.toLp 2 (fun w ↦ (v.ofLp w).im)
  have hv_split : v = realToComplexVec vre + Complex.I • realToComplexVec vim := by
    ext w
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      realToComplexVec_apply, vre, vim]
    rw [mul_comm Complex.I, Complex.re_add_im]
  have hlift : ∀ y : EuclideanSpace ℝ V,
      realToComplexVec y = ∑ i : V, ⟪η i, realToComplexVec y⟫_ℂ • η i := by
    intro y
    have hy := hG.eigenvectorBasis.sum_repr' y
    ext w
    have hyw := congrArg (fun z : EuclideanSpace ℝ V ↦ z.ofLp w) hy.symm
    simp only [realToComplexVec_apply, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul] at hyw ⊢
    rw [hyw, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [η, inner_realToComplexVec, realToComplexVec_apply, Complex.ofReal_mul]
  conv_lhs => rw [hv_split, hlift vre, hlift vim, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hv_split, inner_add_right, inner_smul_right, add_smul, smul_smul]

/-- **Tensor-factorization of `walkOp` on Cartesian products `G □ H`**:
`exp(-i t L_{G□H}) (|x⟩ ⊗ |y⟩) = (exp(-i t L_G) |x⟩) ⊗ (exp(-i t L_H) |y⟩)`. -/
theorem toEuclideanLin_walkOp_boxProd_kronVecC {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel (G □ H).Adj]
    (x : EuclideanSpace ℂ V) (y : EuclideanSpace ℂ W) (t : ℝ) :
    Matrix.toEuclideanLin (walkOp ((G □ H).lapMatrix ℂ) t) (kronVecC x y) =
      kronVecC (Matrix.toEuclideanLin (walkOp (G.lapMatrix ℂ) t) x)
        (Matrix.toEuclideanLin (walkOp (H.lapMatrix ℂ) t) y) := by
  let hG := G.isHermitian_lapMatrix ℝ
  let hH := H.isHermitian_lapMatrix ℝ
  let ηG : V → EuclideanSpace ℂ V := fun i ↦ realToComplexVec (hG.eigenvectorBasis i)
  let ηH : W → EuclideanSpace ℂ W := fun j ↦ realToComplexVec (hH.eigenvectorBasis j)
  obtain ⟨_, _, heigG, _, _⟩ := lemma2_ii_real_eigenbasis G
  obtain ⟨_, _, heigH, _, _⟩ := lemma2_ii_real_eigenbasis H
  have heig_prod : ∀ i j, Matrix.toEuclideanLin (walkOp ((G □ H).lapMatrix ℂ) t)
      (kronVecC (ηG i) (ηH j)) =
      kronVecC (Matrix.toEuclideanLin (walkOp (G.lapMatrix ℂ) t) (ηG i))
        (Matrix.toEuclideanLin (walkOp (H.lapMatrix ℂ) t) (ηH j)) := by
    intro i j
    have heigL : Matrix.toEuclideanLin ((G □ H).lapMatrix ℂ) (kronVecC (ηG i) (ηH j)) =
        ((hG.eigenvalues i : ℂ) + (hH.eigenvalues j : ℂ)) • kronVecC (ηG i) (ηH j) := by
      rw [toEuclideanLin_lapMatrix_boxProd_kronVecC, heigG i, heigH j, kronVecC_smul_left,
        kronVecC_smul_right, ← add_smul]
    rw [toEuclideanLin_walkOp_of_eigenvector heigL, toEuclideanLin_walkOp_of_eigenvector (heigG i),
      toEuclideanLin_walkOp_of_eigenvector (heigH j), kronVecC_smul_left, kronVecC_smul_right,
      smul_smul, ← Complex.exp_add]
    congr 2; ring
  have hkron_sum_left :
      ∀ (S : Finset V) (f : V → EuclideanSpace ℂ V) (w : EuclideanSpace ℂ W),
      kronVecC (∑ i ∈ S, f i) w = ∑ i ∈ S, kronVecC (f i) w := by
    intro S f w
    induction S using Finset.induction_on with
    | empty => ext p; simp
    | insert a S ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, kronVecC_add_left, ih]
  have hkron_sum_right :
      ∀ (S : Finset W) (u : EuclideanSpace ℂ V) (g : W → EuclideanSpace ℂ W),
      kronVecC u (∑ j ∈ S, g j) = ∑ j ∈ S, kronVecC u (g j) := by
    intro S u g
    induction S using Finset.induction_on with
    | empty => ext p; simp
    | insert b S hb ih =>
      rw [Finset.sum_insert hb, Finset.sum_insert hb, kronVecC_add_right, ih]
  have hx_exp : x = ∑ i : V, ⟪ηG i, x⟫_ℂ • ηG i := eq_sum_realEigenbasis G x
  have hy_exp : y = ∑ j : W, ⟪ηH j, y⟫_ℂ • ηH j := eq_sum_realEigenbasis H y
  have hkron_exp : kronVecC x y =
      ∑ i : V, ∑ j : W,
        ⟪ηG i, x⟫_ℂ • ⟪ηH j, y⟫_ℂ • kronVecC (ηG i) (ηH j) := by
    conv_lhs => rw [hx_exp, hy_exp, hkron_sum_left]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [kronVecC_smul_left, hkron_sum_right, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [kronVecC_smul_right]
  have hlhs : Matrix.toEuclideanLin (walkOp ((G □ H).lapMatrix ℂ) t) (kronVecC x y) =
      ∑ i : V, ∑ j : W, ⟪ηG i, x⟫_ℂ • ⟪ηH j, y⟫_ℂ •
        Matrix.toEuclideanLin (walkOp ((G □ H).lapMatrix ℂ) t) (kronVecC (ηG i) (ηH j)) := by
    rw [hkron_exp, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, map_smul]
  have hrhs : kronVecC (Matrix.toEuclideanLin (walkOp (G.lapMatrix ℂ) t) x)
      (Matrix.toEuclideanLin (walkOp (H.lapMatrix ℂ) t) y) =
      ∑ i : V, ∑ j : W, ⟪ηG i, x⟫_ℂ • ⟪ηH j, y⟫_ℂ •
        (kronVecC (Matrix.toEuclideanLin (walkOp (G.lapMatrix ℂ) t) (ηG i))
          (Matrix.toEuclideanLin (walkOp (H.lapMatrix ℂ) t) (ηH j))) := by
    conv_lhs => rw [hx_exp, hy_exp, map_sum, map_sum, hkron_sum_left]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, kronVecC_smul_left, hkron_sum_right, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, kronVecC_smul_right]
  rw [hlhs, hrhs]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [heig_prod]

/-- When every walk time `t k` fixes `ket a` under `G`, alternating search `altWalkProd` on
`G □ H` started at `|(a, b)⟩` stays inside `{ |a⟩ ⊗ |ψ⟩ }` and evolves identically to
`altWalkProd` on `H` started at `|b⟩`. -/
theorem toEuclideanLin_altWalkProd_boxProd_first_fixed {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel (G □ H).Adj]
    (a : V) (b : W) {p : ℕ} (θ t : Fin p → ℝ)
    (hfix : ∀ k : Fin p, Matrix.toEuclideanLin (walkOp (G.lapMatrix ℂ) (t k)) (ket a) = ket a) :
    Matrix.toEuclideanLin (altWalkProd ((G □ H).lapMatrix ℂ) (a, b) θ t) (ket (a, b)) =
      kronVecC (ket a) (Matrix.toEuclideanLin (altWalkProd (H.lapMatrix ℂ) b θ t) (ket b)) := by
  induction p with
  | zero => simp [kronVecC_ket]
  | succ p ih =>
    rw [altWalkProd_succ, altWalkProd_succ, toEuclideanLin_mul_apply, toEuclideanLin_mul_apply,
      ih (fun k ↦ θ k.succ) (fun k ↦ t k.succ) (fun k ↦ hfix k.succ),
      toEuclideanLin_mul_apply, toEuclideanLin_mul_apply,
      toEuclideanLin_walkOp_boxProd_kronVecC, hfix 0, ← kronVecC_ket,
      toEuclideanLin_phaseOp_kronVecC (norm_ket a)]

/-- Action of `walkOp ((⊤ : SimpleGraph (Fin m)).lapMatrix ℂ) t` on any vector orthogonal to
`uniformState (Fin m)` or on `uniformState (Fin m)` itself. -/
private lemma completeGraph_lapMatrix_orth {m : ℕ} (hm : 0 < m)
    {w : EuclideanSpace ℂ (Fin m)} (hw : ⟪uniformState (Fin m), w⟫_ℂ = 0) :
    Matrix.toEuclideanLin ((⊤ : SimpleGraph (Fin m)).lapMatrix ℂ) w = (m : ℂ) • w := by
  have hsum0 : ∑ j : Fin m, w.ofLp j = 0 := by
    have hinv : ((Real.sqrt (m : ℝ) : ℂ)⁻¹) ≠ 0 := by
      exact inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hm)).ne')
    have h1 : ⟪uniformState (Fin m), w⟫_ℂ =
        ((Real.sqrt (m : ℝ) : ℂ)⁻¹) * ∑ j : Fin m, w.ofLp j := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, uniformState_apply, Fintype.card_fin]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [starRingEnd_apply, star_inv₀, Complex.star_def, Complex.conj_ofReal, mul_comm]
    rw [hw] at h1
    exact (mul_eq_zero.mp h1.symm).resolve_left hinv
  ext i
  simp only [toEuclideanLin_ofLp, Matrix.mulVec, dotProduct, WithLp.ofLp_smul, Pi.smul_apply,
    smul_eq_mul]
  rw [← Finset.add_sum_erase Finset.univ
    (fun j ↦ (⊤ : SimpleGraph (Fin m)).lapMatrix ℂ i j * w.ofLp j) (Finset.mem_univ i)]
  have hdiag : (⊤ : SimpleGraph (Fin m)).lapMatrix ℂ i i = (m : ℂ) - 1 := by
    have hdeg : (⊤ : SimpleGraph (Fin m)).degree i = m - 1 := by simp
    simp only [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, Matrix.sub_apply,
      Matrix.diagonal_apply, ↓reduceIte, SimpleGraph.adjMatrix_apply,
      SimpleGraph.top_adj, ne_eq, not_true_eq_false, sub_zero, hdeg]
    rw [Nat.cast_sub hm, Nat.cast_one]
  have hoff : ∑ j ∈ Finset.univ.erase i,
      (⊤ : SimpleGraph (Fin m)).lapMatrix ℂ i j * w.ofLp j =
      -∑ j ∈ Finset.univ.erase i, w.ofLp j := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hne : i ≠ j := (Finset.mem_erase.mp hj).1.symm
    simp only [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, Matrix.sub_apply,
      Matrix.diagonal_apply, hne, ↓reduceIte, SimpleGraph.adjMatrix_apply,
      SimpleGraph.top_adj, ne_eq, not_false_eq_true, zero_sub, neg_mul, one_mul]
  have herase : ∑ j ∈ Finset.univ.erase i, w.ofLp j = -w.ofLp i := by
    have h := Finset.add_sum_erase Finset.univ (fun j ↦ w.ofLp j) (Finset.mem_univ i)
    rw [hsum0] at h
    exact eq_neg_of_add_eq_zero_right h
  rw [hdiag, hoff, herase]
  ring

/-- `uniformState (Fin m)` is a `0`-eigenvector of `(⊤ : SimpleGraph (Fin m)).lapMatrix ℂ`. -/
private lemma completeGraph_lapMatrix_uniformState {m : ℕ} (hm : 0 < m) :
    Matrix.toEuclideanLin ((⊤ : SimpleGraph (Fin m)).lapMatrix ℂ) (uniformState (Fin m)) =
      (0 : ℂ) • uniformState (Fin m) := by
  ext i
  simp only [toEuclideanLin_ofLp, Matrix.mulVec, dotProduct, uniformState_apply,
    Fintype.card_fin, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, zero_mul]
  rw [← Finset.add_sum_erase Finset.univ
    (fun j ↦ (⊤ : SimpleGraph (Fin m)).lapMatrix ℂ i j * (Real.sqrt (m : ℝ) : ℂ)⁻¹)
    (Finset.mem_univ i)]
  have hdiag : (⊤ : SimpleGraph (Fin m)).lapMatrix ℂ i i = (m : ℂ) - 1 := by
    have hdeg : (⊤ : SimpleGraph (Fin m)).degree i = m - 1 := by simp
    simp only [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, Matrix.sub_apply,
      Matrix.diagonal_apply, ↓reduceIte, SimpleGraph.adjMatrix_apply,
      SimpleGraph.top_adj, ne_eq, not_true_eq_false, sub_zero, hdeg]
    rw [Nat.cast_sub hm, Nat.cast_one]
  have hoff : ∑ j ∈ Finset.univ.erase i,
      (⊤ : SimpleGraph (Fin m)).lapMatrix ℂ i j * (Real.sqrt (m : ℝ) : ℂ)⁻¹ =
      -((m : ℂ) - 1) * (Real.sqrt (m : ℝ) : ℂ)⁻¹ := by
    have hcard : (Finset.univ.erase i : Finset (Fin m)).card = m - 1 := by
      simp [Finset.card_erase_of_mem]
    calc ∑ j ∈ Finset.univ.erase i, (⊤ : SimpleGraph (Fin m)).lapMatrix ℂ i j *
            (Real.sqrt (m : ℝ) : ℂ)⁻¹
        = ∑ _j ∈ Finset.univ.erase i, -((Real.sqrt (m : ℝ) : ℂ)⁻¹) := by
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            have hne : i ≠ j := (Finset.mem_erase.mp hj).1.symm
            simp only [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, Matrix.sub_apply,
              Matrix.diagonal_apply, hne, ↓reduceIte, SimpleGraph.adjMatrix_apply,
              SimpleGraph.top_adj, ne_eq, not_false_eq_true, zero_sub, neg_mul, one_mul]
      _ = ((m - 1 : ℕ) : ℂ) * (-((Real.sqrt (m : ℝ) : ℂ)⁻¹)) := by
            rw [Finset.sum_const, nsmul_eq_mul, hcard]
      _ = -((m : ℂ) - 1) * (Real.sqrt (m : ℝ) : ℂ)⁻¹ := by
            rw [Nat.cast_sub hm, Nat.cast_one]; ring
  rw [hdiag, hoff]
  ring

/-- `uniformState V` is a `0`-eigenvector of `H.lapMatrix ℂ` for any finite graph `H`. -/
theorem toEuclideanLin_lapMatrix_uniformState {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] :
    Matrix.toEuclideanLin (H.lapMatrix ℂ) (uniformState V) = (0 : ℂ) • uniformState V := by
  have h1 := H.lapMatrix_mulVec_one_eq_zero ℝ
  ext u
  have hu := congrFun h1 u
  simp only [toEuclideanLin_ofLp, Matrix.mulVec, dotProduct, uniformState_apply,
    WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, zero_mul] at hu ⊢
  rw [← lapMatrix_real_map_ofReal H]
  simp only [Matrix.map_apply, mul_comm _ (((Real.sqrt (Fintype.card V : ℝ) : ℝ) : ℂ)⁻¹),
    ← Finset.mul_sum, ← Complex.ofReal_sum]
  have hsum : ∑ j : V, (H.lapMatrix ℝ u j : ℝ) = 0 := by
    simpa [Matrix.mulVec, dotProduct] using hu
  rw [hsum, Complex.ofReal_zero, mul_zero]

/-- On `K_m`, any walk time `t` satisfying `exp(-i m t) = 1` gives
`walkOp (K_m.lapMatrix ℂ) t = 1` acting on every vector (in particular `ket a`). -/
theorem completeGraph_walkOp_eq_self_of_exp_eq_one {m : ℕ} (hm : 0 < m) (t : ℝ)
    (hexp : Complex.exp (-Complex.I * (t : ℂ) * (m : ℂ)) = 1)
    (v : EuclideanSpace ℂ (Fin m)) :
    Matrix.toEuclideanLin (walkOp ((⊤ : SimpleGraph (Fin m)).lapMatrix ℂ) t) v = v := by
  let s := uniformState (Fin m)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hne : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hs_norm : ‖s‖ = 1 := @norm_uniformState (Fin m) _ hne
  have hs1 : ⟪s, s⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hs_norm]; norm_num
  set c : ℂ := ⟪s, v⟫_ℂ
  set w : EuclideanSpace ℂ (Fin m) := v - c • s
  have hw_orth : ⟪s, w⟫_ℂ = 0 := by
    simp only [w, c, inner_sub_right, inner_smul_right, hs1, mul_one, sub_self]
  have hv : v = c • s + w := by simp [w]
  have hLs := completeGraph_lapMatrix_uniformState hm
  have hLw := completeGraph_lapMatrix_orth hm hw_orth
  have hWs := toEuclideanLin_walkOp_of_eigenvector hLs t
  have hWw := toEuclideanLin_walkOp_of_eigenvector hLw t
  rw [mul_zero, Complex.exp_zero, one_smul] at hWs
  rw [hexp, one_smul] at hWw
  conv_lhs => rw [hv, map_add, map_smul, hWs, hWw]
  exact hv.symm

/-- **Stage 2 reduction on `K_m □ H` (`m ≥ 4`)**: given an `altWalkProd` of length `p₁`
preparing `|a⟩ ⊗ |s_H⟩` from `|(a, b)⟩`, applies `lemma1_dual_of_le_half` at time `π / m`
(`p₂` steps, `2p₂ + 1 ≤ (5/2) √m`) and flattens into a single `altWalkProd` of length
`p₂ * (2p₁ + 1) + p₁` preparing `|s_{K_m □ H}⟩`. -/
theorem boxProd_completeGraph_stage2 {m : ℕ} {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W)
    [DecidableRel ((⊤ : SimpleGraph (Fin m)) □ H).Adj]
    [Nonempty W] (hm : 4 ≤ m) (a : Fin m) (b : W)
    {p₁ : ℕ} {γ₁ : ℝ} {θ₁ t₁ : Fin p₁ → ℝ}
    (hstage1 : kronVecC (ket a) (uniformState W) =
      Complex.exp (-Complex.I * (γ₁ : ℂ)) •
        Matrix.toEuclideanLin
          (altWalkProd (((⊤ : SimpleGraph (Fin m)) □ H).lapMatrix ℂ) (a, b) θ₁ t₁)
          (ket (a, b))) :
    ∃ (p₂ : ℕ) (γ' : ℝ) (θ' t' : Fin (p₂ * (2 * p₁ + 1) + p₁) → ℝ),
      1 ≤ p₂ ∧
      ((2 * p₂ + 1 : ℕ) : ℝ) ≤ (5 / 2 : ℝ) * Real.sqrt (m : ℝ) ∧
      uniformState (Fin m × W) = Complex.exp (-Complex.I * (γ' : ℂ)) •
        Matrix.toEuclideanLin
          (altWalkProd (((⊤ : SimpleGraph (Fin m)) □ H).lapMatrix ℂ) (a, b) θ' t')
          (ket (a, b)) := by
  classical
  have hm_pos : 0 < m := by omega
  have hm_real_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  have hne_m : Nonempty (Fin m) := ⟨a⟩
  let G := (⊤ : SimpleGraph (Fin m)) □ H
  let sK := uniformState (Fin m)
  let sH := uniformState W
  let w₀ := kronVecC (ket a) sH
  let w₁ := uniformState (Fin m × W)
  have hw₁_kron : w₁ = kronVecC sK sH := kronVecC_uniformState.symm
  have hsK_norm : ‖sK‖ = 1 := @norm_uniformState (Fin m) _ hne_m
  have hsH_norm : ‖sH‖ = 1 := norm_uniformState
  have hw₀_norm : ‖w₀‖ = 1 := by rw [norm_kronVecC, norm_ket, hsH_norm, mul_one]
  have hw₁_norm : ‖w₁‖ = 1 := by rw [hw₁_kron, norm_kronVecC, hsK_norm, hsH_norm, mul_one]
  have hsK_inner : ⟪sK, ket a⟫_ℂ = ((Real.sqrt (m : ℝ) : ℂ)⁻¹) := by
    simpa [sK, Fintype.card_fin] using inner_uniformState_ket a
  have hinner_val : ⟪w₁, w₀⟫_ℂ = ((Real.sqrt (m : ℝ) : ℂ)⁻¹) := by
    have hsH1 : ⟪sH, sH⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hsH_norm]; norm_num
    rw [hw₁_kron, inner_kronVecC, hsK_inner, hsH1, mul_one]
  have hinner_norm : ‖⟪w₀, w₁⟫_ℂ‖ = (Real.sqrt (m : ℝ))⁻¹ := by
    rw [← inner_conj_symm, RCLike.norm_conj, hinner_val, norm_inv, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (Real.sqrt_pos.mpr hm_real_pos)]
  have hpos : 0 < ‖⟪w₀, w₁⟫_ℂ‖ := by rw [hinner_norm]; positivity
  have hle : ‖⟪w₀, w₁⟫_ℂ‖ ≤ 1 / 2 := by
    rw [hinner_norm, one_div, inv_le_inv₀ (Real.sqrt_pos.mpr hm_real_pos) (by norm_num)]
    have hm4 : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    rw [show (2 : ℝ) = Real.sqrt 4 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hm4
  let R := walkOp (G.lapMatrix ℂ) (Real.pi / (m : ℝ))
  have hLw₁ : Matrix.toEuclideanLin (G.lapMatrix ℂ) w₁ = (0 : ℂ) • w₁ := by
    have hz1 : kronVecC (0 : EuclideanSpace ℂ (Fin m)) sH = 0 := by ext p; simp
    have hz2 : kronVecC sK (0 : EuclideanSpace ℂ W) = 0 := by ext p; simp
    rw [hw₁_kron, toEuclideanLin_lapMatrix_boxProd_kronVecC,
      completeGraph_lapMatrix_uniformState hm_pos, toEuclideanLin_lapMatrix_uniformState H,
      zero_smul, zero_smul, hz1, hz2, add_zero, zero_smul]
  have hRw₁ : Matrix.toEuclideanLin R w₁ = w₁ := by
    rw [toEuclideanLin_walkOp_of_eigenvector hLw₁, mul_zero, Complex.exp_zero, one_smul]
  have hsK1 : ⟪sK, sK⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hsK_norm]; norm_num
  set u_orth : EuclideanSpace ℂ (Fin m) := ket a - ⟪sK, ket a⟫_ℂ • sK
  have hu_orth : ⟪sK, u_orth⟫_ℂ = 0 := by
    simp only [u_orth, inner_sub_right, inner_smul_right, hsK1, mul_one, sub_self]
  set z_orth : EuclideanSpace ℂ (Fin m × W) := kronVecC u_orth sH
  have hLz_orth : Matrix.toEuclideanLin (G.lapMatrix ℂ) z_orth = (m : ℂ) • z_orth := by
    rw [toEuclideanLin_lapMatrix_boxProd_kronVecC, completeGraph_lapMatrix_orth hm_pos hu_orth,
      toEuclideanLin_lapMatrix_uniformState H, zero_smul, kronVecC_smul_left]
    have hz0 : kronVecC u_orth (0 : EuclideanSpace ℂ W) = 0 := by ext p; simp
    rw [hz0, add_zero]
  have hRz_orth : Matrix.toEuclideanLin R z_orth = (-1 : ℂ) • z_orth := by
    rw [toEuclideanLin_walkOp_of_eigenvector hLz_orth]
    congr 1
    have harg : -Complex.I * ((Real.pi / (m : ℝ) : ℝ) : ℂ) * (m : ℂ) =
        -((Real.pi : ℂ) * Complex.I) := by
      have hm_c : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
      push_cast; field_simp
    rw [harg, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
  have hw₀_split : w₀ = ⟪w₁, w₀⟫_ℂ • w₁ + z_orth := by
    have ha_eq : ket a = ⟪sK, ket a⟫_ℂ • sK + u_orth := by simp [u_orth]
    conv_lhs => rw [show w₀ = kronVecC (ket a) sH from rfl, ha_eq, kronVecC_add_left,
      kronVecC_smul_left, ← hw₁_kron, hsK_inner, ← hinner_val]
  have hRw₀ : Matrix.toEuclideanLin R w₀ = (2 * ⟪w₁, w₀⟫_ℂ) • w₁ - w₀ := by
    conv_lhs => rw [hw₀_split, map_add, map_smul, hRw₁, hRz_orth]
    have hz_eq : z_orth = w₀ - ⟪w₁, w₀⟫_ℂ • w₁ := eq_sub_of_add_eq' hw₀_split.symm
    rw [hz_eq]
    ext p
    simp only [WithLp.ofLp_add, WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.add_apply, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul]
    ring
  obtain ⟨p₂, γ₂, θ₂, hp2, _, h2p, _, hdual⟩ :=
    lemma1_dual_of_le_half hw₀_norm hw₁_norm hpos hle hRw₁ hRw₀
  have hG_herm : (G.lapMatrix ℂ).IsHermitian := by
    rw [← lapMatrix_real_map_ofReal G]
    ext u v; simp [Matrix.conjTranspose_apply, (G.isSymm_lapMatrix ℝ).apply u v]
  obtain ⟨θ', t', hflat⟩ := flatten_step_var hG_herm hstage1
    (θ'' := θ₂) (t'' := fun _ ↦ Real.pi / (m : ℝ)) hdual
  have hbd : ((2 * p₂ + 1 : ℕ) : ℝ) ≤ (5 / 2 : ℝ) * Real.sqrt (m : ℝ) := by
    rw [hinner_norm] at h2p
    have hsimp : 5 / (2 * (Real.sqrt (m : ℝ))⁻¹) = (5 / 2 : ℝ) * Real.sqrt (m : ℝ) := by
      have hsq : Real.sqrt (m : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hm_real_pos).ne'
      field_simp
    rwa [hsimp] at h2p
  exact ⟨p₂, γ₂ + γ₁, θ', t', hp2, hbd, hflat⟩

end KroneckerReduction

end Papers.arxiv_2307_16133
