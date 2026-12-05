module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quang Minh Nguyen, Iain Weissburg, Haewon
   Jeong, "Coded Computing for Fault-Tolerant Parallel QR Decomposition", arXiv:2311.11943 (v1),
   https://arxiv.org/abs/2311.11943. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Logic.Equiv.Prod
public import Mathlib.Topology.Defs.Filter
public import Papers.arxiv_2311_11943.MPICostModel
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Overhead Analysis of Coded Parallel QR Decomposition

Formalizes the distributed post-orthogonalization block pipeline, Kronecker block-product
identity, out-of-node encoding/post-processing/computation/recovery cost formulas, explicit
non-asymptotic and asymptotic (`Filter.atTop`) overhead bounds, concrete PBMGS step-sum
instantiations, and joint scaling non-vacuity for Quang Minh Nguyen, Iain Weissburg, and Haewon
Jeong, *Coded Computing for Fault-Tolerant Parallel QR Decomposition* (`arXiv:2311.11943v1`),
proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2311_11943.rowBlockSplitEquiv`, `postOrthoInit`, `postOrthoBroadcastStep`,
  `postOrthoAfterBroadcast`, `postOrthoTailReduce`, `postOrthoPipeline`,
  `postOrthoPipeline_eq_fromBlocks_mul`, `postOrthoPipeline_eq_kronecker_fromBlocks_mul`:
  equivalence of the distributed broadcast-and-reduce post-orthogonalization loop with block and
  Kronecker matrix multiplication by
  $\mathrm{fromBlocks}(H \otimes I_{b_r}, \widetilde{V} \otimes I_{b_r},
  \widetilde{V}^{\mathsf{T}} \otimes I_{b_r}, -I_{p_r - f} \otimes I_{b_r})$.
* `Papers.arxiv_2311_11943.outOfNodeEncPipelineCost`, `outOfNodeEncCost`, `lem_overhead0_enc`,
  `outOfNodePostCost`, `lem_overhead0_comp`, `outOfNodeSysRecovCost`, `outOfNodeCksumRecovCost`,
  `outOfNodeRecovCost`, `lem_recovery_overhead_eq`, `lem_recovery_overhead_le`: out-of-node
  encoding, post-processing, computation, and recovery overhead formulas.
* `Papers.arxiv_2311_11943.outOfNodeCodingCost`, `outOfNodeEncAlphaCost`,
  `outOfNodePostAlphaCost`, `outOfNodeCodingAlphaCost`, `enc_cost1_le`, `post_cost2_le`,
  `thm_overhead_coding_tight_le`, `thm_overhead_coding_le`, `thm_overhead_recov_le`,
  `thm_overhead_recov_twelve_le`, `thm_overhead_alpha_enc_post_le`, `thm_overhead_alpha_le`,
  `thm_overhead_coding_isBigO`, `thm_overhead_recov_isBigO`, `thm_overhead_alpha_isBigO`:
  non-asymptotic and asymptotic (`Filter.atTop`) overhead bounds relative to $T_{\mathrm{QR}}$ and
  $T^{\alpha}_{\mathrm{QR}}$.
* `Papers.arxiv_2311_11943.pbmgsCodingOverhead`, `thm_overhead_pbmgsRect_coding_le`,
  `thm_overhead_pbmgsRect_coding_isBigO`, `thm_overhead_pbmgsRect_recov_isBigO`,
  `thm_overhead_pbmgsRect_alpha_isBigO`, `exists_scaling_overhead_regime`: concrete end-to-end
  overhead bounds directly on `pbmgsRectStepSum` and explicit growing-grid scaling regime with
  vanishing relative overhead.

## Source correspondence

* Section 6.2 (`\label{overhead_analysis}`, `\eqref{eq:T_coding}`, Theorem `\ref{thm:overhead}`,
  `\eqref{eq:alpha_cost}`): `outOfNodeCodingCost`, `pbmgsCodingOverhead`,
  `thm_overhead_coding_le`, `thm_overhead_recov_le`, `thm_overhead_alpha_le`,
  `thm_overhead_coding_isBigO`, `thm_overhead_recov_isBigO`, `thm_overhead_alpha_isBigO`,
  `thm_overhead_pbmgsRect_coding_le`, `thm_overhead_pbmgsRect_coding_isBigO`,
  `thm_overhead_pbmgsRect_recov_isBigO`, `thm_overhead_pbmgsRect_alpha_isBigO`,
  `exists_scaling_overhead_regime`.
* Appendix D.5 (`\label{overhead_theorem_main1}`, `\eqref{G0_formula1}`, `app_in_node.tex:278-298`,
  Lemma `\ref{overhead0}`, `\eqref{comp_cost1}`, Lemma `\ref{recovery_overhead}`,
  `\eqref{enc_cost1}`, `\eqref{post_cost2}`): `postOrthoPipeline_eq_fromBlocks_mul`,
  `postOrthoPipeline_eq_kronecker_fromBlocks_mul`, `lem_overhead0_enc`, `lem_overhead0_comp`,
  `lem_recovery_overhead_eq`, `lem_recovery_overhead_le`, `enc_cost1_le`, `post_cost2_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2311_11943

open scoped BigOperators Matrix Asymptotics Kronecker

/-! ### Distributed Post-Orthogonalization Pipeline and Overhead Lemmas -/

/-- Canonical index equivalence splitting $p_r$ block-rows into the first $f$ rows and the
remaining $p_r - f$ rows when $f \le p_r$. -/
def rowBlockSplitEquiv {f p_r : ℕ} (hf : f ≤ p_r) : Fin f ⊕ Fin (p_r - f) ≃ Fin p_r :=
  finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hf))

@[simp]
theorem rowBlockSplitEquiv_inl {f p_r : ℕ} (hf : f ≤ p_r) (i : Fin f) :
    (rowBlockSplitEquiv hf (Sum.inl i)).1 = i.1 := by simp [rowBlockSplitEquiv]

@[simp]
theorem rowBlockSplitEquiv_inr {f p_r : ℕ} (hf : f ≤ p_r) (t : Fin (p_r - f)) :
    (rowBlockSplitEquiv hf (Sum.inr t)).1 = f + t.1 := by simp [rowBlockSplitEquiv]

/-- Local initialization of post-orthogonalization accumulators $W_i$: $h_{i,i} Z_i$ for $i < f$
and $-Z_i$ for $i \ge f$. -/
def postOrthoInit {f p_r b_r w_c : ℕ}
    (H : Matrix (Fin f) (Fin f) ℝ) (Z : Fin p_r → Matrix (Fin b_r) (Fin w_c) ℝ) :
    Fin p_r → Matrix (Fin b_r) (Fin w_c) ℝ :=
  fun i ↦ if h : i.1 < f then H ⟨i.1, h⟩ ⟨i.1, h⟩ • Z i else -Z i

/-- Update applied at row processor $i$ upon receiving the $l$-th broadcast block $Z_l$
($l < f$). -/
def postOrthoBroadcastStep {f p_r b_r w_c : ℕ}
    (H : Matrix (Fin f) (Fin f) ℝ) (Vtilde : Matrix (Fin f) (Fin (p_r - f)) ℝ)
    (Z : Fin p_r → Matrix (Fin b_r) (Fin w_c) ℝ) (hf : f ≤ p_r)
    (W : Fin p_r → Matrix (Fin b_r) (Fin w_c) ℝ) (l : Fin f) :
    Fin p_r → Matrix (Fin b_r) (Fin w_c) ℝ :=
  fun i ↦
    let zl := Z ⟨l.1, Nat.lt_of_lt_of_le l.2 hf⟩
    if h : i.1 < f then
      if i.1 = l.1 then W i else W i + H ⟨i.1, h⟩ l • zl
    else
      W i + Vtilde l ⟨i.1 - f, by omega⟩ • zl

/-- Accumulator state across all $p_r$ row processors after the $f$ broadcasts of $Z_0, \dots,
Z_{f-1}$. -/
def postOrthoAfterBroadcast {f p_r b_r w_c : ℕ}
    (H : Matrix (Fin f) (Fin f) ℝ) (Vtilde : Matrix (Fin f) (Fin (p_r - f)) ℝ)
    (Z : Fin p_r → Matrix (Fin b_r) (Fin w_c) ℝ) (hf : f ≤ p_r) :
    Fin p_r → Matrix (Fin b_r) (Fin w_c) ℝ :=
  Fin.foldl f (postOrthoBroadcastStep H Vtilde Z hf) (postOrthoInit H Z)

/-- Final linear-combination reduce step adding $\sum_{t=0}^{p_r - f - 1} \widetilde{V}_{i,t}
Z_{f+t}$ onto the first $f$ row processors. -/
def postOrthoTailReduce {f p_r b_r w_c : ℕ}
    (Vtilde : Matrix (Fin f) (Fin (p_r - f)) ℝ) (Z : Fin p_r → Matrix (Fin b_r) (Fin w_c) ℝ)
    (hf : f ≤ p_r) (W : Fin p_r → Matrix (Fin b_r) (Fin w_c) ℝ) :
    Fin p_r → Matrix (Fin b_r) (Fin w_c) ℝ :=
  fun i ↦
    if h : i.1 < f then
      W i + ∑ t : Fin (p_r - f), Vtilde ⟨i.1, h⟩ t • Z ⟨f + t.1, by omega⟩
    else W i

/-- Complete distributed post-orthogonalization pipeline combining local initialization, $f$
broadcasts, and $f$ tail linear-combination reductions. -/
def postOrthoPipeline {f p_r b_r w_c : ℕ}
    (H : Matrix (Fin f) (Fin f) ℝ) (Vtilde : Matrix (Fin f) (Fin (p_r - f)) ℝ)
    (Z : Fin p_r → Matrix (Fin b_r) (Fin w_c) ℝ) (hf : f ≤ p_r) :
    Fin p_r → Matrix (Fin b_r) (Fin w_c) ℝ :=
  postOrthoTailReduce Vtilde Z hf (postOrthoAfterBroadcast H Vtilde Z hf)

private lemma foldl_pi_apply {m : ℕ} {ι M : Type*}
    (G : ι → M → Fin m → M) (W₀ : ι → M) (i : ι) :
    Fin.foldl m (fun W l j ↦ G j (W j) l) W₀ i = Fin.foldl m (G i) (W₀ i) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.foldl_succ_last, Fin.foldl_succ_last, ih (fun j acc l ↦ G j acc l.castSucc)]

private lemma foldl_add_fn {m : ℕ} {M : Type*} [AddCommMonoid M] (init : M) (g : Fin m → M) :
    Fin.foldl m (fun acc l ↦ acc + g l) init = init + ∑ l : Fin m, g l := by
  induction m with
  | zero => simp
  | succ m ih => rw [Fin.foldl_succ_last, ih, Fin.sum_univ_castSucc, add_assoc]

private lemma postOrthoAfterBroadcast_eval {f p_r b_r w_c : ℕ}
    (H : Matrix (Fin f) (Fin f) ℝ) (Vtilde : Matrix (Fin f) (Fin (p_r - f)) ℝ)
    (Z : Fin p_r → Matrix (Fin b_r) (Fin w_c) ℝ) (hf : f ≤ p_r) (i : Fin p_r) :
    postOrthoAfterBroadcast H Vtilde Z hf i =
      if h : i.1 < f then
        ∑ l : Fin f, H ⟨i.1, h⟩ l • Z ⟨l.1, Nat.lt_of_lt_of_le l.2 hf⟩
      else
        (∑ l : Fin f, Vtilde l ⟨i.1 - f, by omega⟩ •
          Z ⟨l.1, Nat.lt_of_lt_of_le l.2 hf⟩) - Z i := by
  unfold postOrthoAfterBroadcast postOrthoBroadcastStep
  rw [foldl_pi_apply
    (fun (j : Fin p_r) (acc : Matrix (Fin b_r) (Fin w_c) ℝ) (l : Fin f) ↦
      if h : j.1 < f then
        if j.1 = l.1 then acc else acc + H ⟨j.1, h⟩ l • Z ⟨l.1, Nat.lt_of_lt_of_le l.2 hf⟩
      else acc + Vtilde l ⟨j.1 - f, by omega⟩ • Z ⟨l.1, Nat.lt_of_lt_of_le l.2 hf⟩)
    (postOrthoInit H Z) i]
  split_ifs with hi
  · unfold postOrthoInit
    rw [dite_eq_left_of_eq_true (eq_true hi)]
    let i₀ : Fin f := ⟨i.1, hi⟩
    let g : Fin f → Matrix (Fin b_r) (Fin w_c) ℝ :=
      fun l ↦ H i₀ l • Z ⟨l.1, Nat.lt_of_lt_of_le l.2 hf⟩
    have hstep :
        (fun (acc : Matrix (Fin b_r) (Fin w_c) ℝ) (l : Fin f) ↦
          if i.1 = l.1 then acc else acc + g l) =
        fun acc l ↦ acc + (if l = i₀ then 0 else g l) := by
      ext acc l r c
      by_cases hli : l = i₀
      · subst hli; simp [i₀]
      · have hval : i.1 ≠ l.1 := fun heq ↦ hli (Fin.ext heq.symm)
        simp [hli, hval]
    have hi_self : H i₀ i₀ • Z i = g i₀ := rfl
    rw [hstep, foldl_add_fn, hi_self]
    have hg0 : g i₀ = ∑ l : Fin f, (if l = i₀ then g l else 0) := by simp
    rw [hg0, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    split_ifs <;> simp [g, i₀]
  · unfold postOrthoInit
    rw [dite_eq_right_of_eq_false (eq_false hi), foldl_add_fn]
    abel

/-- The distributed broadcast-and-reduce post-orthogonalization pipeline computes the exact block
product of $\mathrm{fromBlocks}(H, \widetilde{V}, \widetilde{V}^{\mathsf{T}}, -1)$ with the row
blocks $Z_0, \dots, Z_{p_r - 1}$. -/
theorem postOrthoPipeline_eq_fromBlocks_mul {f p_r b_r w_c : ℕ}
    (H : Matrix (Fin f) (Fin f) ℝ) (Vtilde : Matrix (Fin f) (Fin (p_r - f)) ℝ)
    (Z : Fin p_r → Matrix (Fin b_r) (Fin w_c) ℝ)
    (hf : f ≤ p_r) (s : Fin f ⊕ Fin (p_r - f)) :
    postOrthoPipeline H Vtilde Z hf (rowBlockSplitEquiv hf s) =
      ∑ s' : Fin f ⊕ Fin (p_r - f),
        Matrix.fromBlocks H Vtilde Vtildeᵀ (-1) s s' • Z (rowBlockSplitEquiv hf s') := by
  unfold postOrthoPipeline postOrthoTailReduce
  rw [Fintype.sum_sum_type]
  cases s with
  | inl i₀ =>
    set idx := rowBlockSplitEquiv hf (Sum.inl i₀)
    have hi : idx.1 < f := by simp [idx]
    rw [dite_eq_left_of_eq_true (eq_true hi), postOrthoAfterBroadcast_eval,
      dite_eq_left_of_eq_true (eq_true hi)]
    have hi_eq : (⟨idx.1, hi⟩ : Fin f) = i₀ := Fin.ext (by simp [idx])
    rw [hi_eq]
    congr 1
  | inr t₀ =>
    set idx := rowBlockSplitEquiv hf (Sum.inr t₀)
    have hni : ¬ idx.1 < f := by simp [idx]
    rw [dite_eq_right_of_eq_false (eq_false hni), postOrthoAfterBroadcast_eval,
      dite_eq_right_of_eq_false (eq_false hni)]
    have ht_eq : (⟨idx.1 - f, by omega⟩ : Fin (p_r - f)) = t₀ := Fin.ext (by simp [idx])
    rw [ht_eq]
    have hright :
        (∑ x : Fin (p_r - f),
          Matrix.fromBlocks H Vtilde Vtildeᵀ (-1) (Sum.inr t₀) (Sum.inr x) •
            Z (rowBlockSplitEquiv hf (Sum.inr x))) = -Z idx := by
      have hcongr :
          (∑ x : Fin (p_r - f),
            Matrix.fromBlocks H Vtilde Vtildeᵀ (-1) (Sum.inr t₀) (Sum.inr x) •
              Z (rowBlockSplitEquiv hf (Sum.inr x))) =
          ∑ x : Fin (p_r - f),
            (if t₀ = x then -Z (rowBlockSplitEquiv hf (Sum.inr x)) else 0) := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        by_cases htx : t₀ = x
        · subst htx; simp [Matrix.fromBlocks]
        · simp [Matrix.fromBlocks, htx]
      rw [hcongr, Finset.sum_ite_eq]; simp [idx]
    rw [hright, sub_eq_add_neg]
    congr 1

/-- Kronecker block-matrix product bridge for `postOrthoPipeline`: for a block-row-partitioned
matrix `Z_mat` with processor blocks `Z i`, the distributed broadcast-and-reduce pipeline computes
the exact product with $\mathrm{fromBlocks}(H \otimes I_{b_r}, \widetilde{V} \otimes I_{b_r},
\widetilde{V}^{\mathsf{T}} \otimes I_{b_r}, -I_{p_r - f} \otimes I_{b_r})$. -/
theorem postOrthoPipeline_eq_kronecker_fromBlocks_mul {f p_r b_r w_c : ℕ}
    (H : Matrix (Fin f) (Fin f) ℝ) (Vtilde : Matrix (Fin f) (Fin (p_r - f)) ℝ)
    (Z_mat : Matrix ((Fin f ⊕ Fin (p_r - f)) × Fin b_r) (Fin w_c) ℝ)
    (hf : f ≤ p_r) (s : Fin f ⊕ Fin (p_r - f)) (u : Fin b_r) (v : Fin w_c) :
    let Z : Fin p_r → Matrix (Fin b_r) (Fin w_c) ℝ :=
      fun i ↦ Matrix.of fun u' v' ↦ Z_mat ((rowBlockSplitEquiv hf).symm i, u') v'
    let e := (Equiv.sumProdDistrib (Fin f) (Fin (p_r - f)) (Fin b_r)).symm
    postOrthoPipeline H Vtilde Z hf (rowBlockSplitEquiv hf s) u v =
      ((Matrix.fromBlocks
        (H ⊗ₖ (1 : Matrix (Fin b_r) (Fin b_r) ℝ))
        (Vtilde ⊗ₖ (1 : Matrix (Fin b_r) (Fin b_r) ℝ))
        (Vtildeᵀ ⊗ₖ (1 : Matrix (Fin b_r) (Fin b_r) ℝ))
        ((-1 : Matrix (Fin (p_r - f)) (Fin (p_r - f)) ℝ) ⊗ₖ
          (1 : Matrix (Fin b_r) (Fin b_r) ℝ))).reindex e e * Z_mat) (s, u) v := by
  intro Z e
  set M := (Matrix.fromBlocks
    (H ⊗ₖ (1 : Matrix (Fin b_r) (Fin b_r) ℝ))
    (Vtilde ⊗ₖ (1 : Matrix (Fin b_r) (Fin b_r) ℝ))
    (Vtildeᵀ ⊗ₖ (1 : Matrix (Fin b_r) (Fin b_r) ℝ))
    ((-1 : Matrix (Fin (p_r - f)) (Fin (p_r - f)) ℝ) ⊗ₖ
      (1 : Matrix (Fin b_r) (Fin b_r) ℝ))).reindex e e
  rw [postOrthoPipeline_eq_fromBlocks_mul H Vtilde Z hf s, Matrix.sum_apply, Matrix.mul_apply,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s' _ ↦ ?_
  rw [Finset.sum_eq_single u]
  · have hZ : Z (rowBlockSplitEquiv hf s') u v = Z_mat (s', u) v := by simp [Z]
    have hblk : M (s, u) (s', u) = Matrix.fromBlocks H Vtilde Vtildeᵀ (-1) s s' := by
      rcases s with i | t <;> rcases s' with i' | t' <;>
        simp [M, e, Matrix.reindex_apply, Matrix.kroneckerMap_apply]
    rw [Matrix.smul_apply, smul_eq_mul, hZ, hblk]
  · intro u' _ hu'
    have hzero : M (s, u) (s', u') = 0 := by
      rcases s with i | t <;> rcases s' with i' | t' <;>
        simp [M, e, Matrix.reindex_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Ne.symm hu']
    rw [hzero, zero_mul]
  · simp

/-- Unexpanded out-of-node encoding pipeline cost combining generation of $\widetilde{V}$,
formation of $\widetilde{G}_1$, and $f$ distributed linear-combination reductions. -/
noncomputable def outOfNodeEncPipelineCost (α β γ : ℝ) (n p_r p_c f : ℕ) : ℝ :=
  γ * (f : ℝ) * ((p_r : ℝ) - (f : ℝ)) + γ * (f : ℝ) ^ 2 * ((p_r : ℝ) - (f : ℝ)) +
    (f : ℝ) * mpiLinCombCost α β γ p_r ((n : ℝ) ^ 2 / ((p_r * p_c : ℕ) : ℝ))

@[simp, grind =]
theorem outOfNodeEncPipelineCost_apply (α β γ : ℝ) (n p_r p_c f : ℕ) :
    outOfNodeEncPipelineCost α β γ n p_r p_c f =
      γ * (f : ℝ) * ((p_r : ℝ) - (f : ℝ)) + γ * (f : ℝ) ^ 2 * ((p_r : ℝ) - (f : ℝ)) +
        (f : ℝ) * mpiLinCombCost α β γ p_r ((n : ℝ) ^ 2 / ((p_r * p_c : ℕ) : ℝ)) := by rfl

/-- Closed-form out-of-node encoding overhead $T_{\mathrm{enc}}$. -/
noncomputable def outOfNodeEncCost (α β γ : ℝ) (n p_r p_c f : ℕ) : ℝ :=
  (f : ℝ) * mpiReduceCost α β γ (p_r + 1) ((n : ℝ) ^ 2 / ((p_r * p_c : ℕ) : ℝ)) +
    γ * ((f : ℝ) * (n : ℝ) ^ 2 / ((p_r * p_c : ℕ) : ℝ)) +
    γ * (f : ℝ) * ((f : ℝ) + 1) * ((p_r : ℝ) - (f : ℝ))

@[simp, grind =]
theorem outOfNodeEncCost_apply (α β γ : ℝ) (n p_r p_c f : ℕ) :
    outOfNodeEncCost α β γ n p_r p_c f =
      (f : ℝ) * mpiReduceCost α β γ (p_r + 1) ((n : ℝ) ^ 2 / ((p_r * p_c : ℕ) : ℝ)) +
        γ * ((f : ℝ) * (n : ℝ) ^ 2 / ((p_r * p_c : ℕ) : ℝ)) +
        γ * (f : ℝ) * ((f : ℝ) + 1) * ((p_r : ℝ) - (f : ℝ)) := by rfl

/-- Algebraic equivalence of `outOfNodeEncPipelineCost` and `outOfNodeEncCost`. -/
theorem lem_overhead0_enc (α β γ : ℝ) (n p_r p_c f : ℕ) :
    outOfNodeEncPipelineCost α β γ n p_r p_c f = outOfNodeEncCost α β γ n p_r p_c f := by
  rw [outOfNodeEncPipelineCost_apply, outOfNodeEncCost_apply, mpiLinCombCost_apply]; ring

/-- Out-of-node post-orthogonalization overhead $T_{\mathrm{post}}$. -/
noncomputable def outOfNodePostCost (α β γ : ℝ) (n p_r p_c f : ℕ) : ℝ :=
  (f : ℝ) * mpiBroadcastCost α β p_r (((n : ℝ) * ((n : ℝ) + (p_c : ℝ))) /
      ((p_r * p_c : ℕ) : ℝ)) +
    (f : ℝ) * mpiReduceCost α β γ (p_r - f + 1) (((n : ℝ) * ((n : ℝ) + (p_c : ℝ))) /
      ((p_r * p_c : ℕ) : ℝ)) +
    γ * (2 * (f : ℝ) - 1) * (((n : ℝ) * ((n : ℝ) + (p_c : ℝ))) / ((p_r * p_c : ℕ) : ℝ))

@[simp, grind =]
theorem outOfNodePostCost_apply (α β γ : ℝ) (n p_r p_c f : ℕ) :
    outOfNodePostCost α β γ n p_r p_c f =
      (f : ℝ) * mpiBroadcastCost α β p_r (((n : ℝ) * ((n : ℝ) + (p_c : ℝ))) /
          ((p_r * p_c : ℕ) : ℝ)) +
        (f : ℝ) * mpiReduceCost α β γ (p_r - f + 1) (((n : ℝ) * ((n : ℝ) + (p_c : ℝ))) /
          ((p_r * p_c : ℕ) : ℝ)) +
        γ * (2 * (f : ℝ) - 1) * (((n : ℝ) * ((n : ℝ) + (p_c : ℝ))) /
          ((p_r * p_c : ℕ) : ℝ)) := by rfl

/-- When $p_r \mid n$ ($n, p_r > 0$), augmenting $n$ rows by $c = f(n / p_r)$ checksum rows yields
$T_{\mathrm{comp}} \le \frac{f}{p_r} T_{\mathrm{QR}}$. -/
theorem lem_overhead0_comp {tComp tQR : ℝ} {n p_r f : ℕ}
    (hp_r : 0 < p_r) (hn : 0 < n) (hdvd : p_r ∣ n)
    (htComp : tComp ≤ (((f * (n / p_r) : ℕ) : ℝ) / (n : ℝ)) * tQR) :
    tComp ≤ ((f : ℝ) / (p_r : ℝ)) * tQR := by
  obtain ⟨q, rfl⟩ := hdvd
  have hq : 0 < q := by
    rcases Nat.eq_zero_or_pos q with rfl | hq
    · simp at hn
    · exact hq
  rw [Nat.mul_div_cancel_left q hp_r] at htComp
  have hp_r_ne : (p_r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp_r.ne'
  have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have hratio : (((f * q : ℕ) : ℝ) / ((p_r * q : ℕ) : ℝ)) = (f : ℝ) / (p_r : ℝ) := by
    push_cast; field_simp [hp_r_ne, hq_ne]
  rwa [hratio] at htComp

/-- Overhead of recovering $f_1$ failed systematic data blocks on a processor column. -/
noncomputable def outOfNodeSysRecovCost (α β γ : ℝ) (n p_r p_c f₁ : ℕ) : ℝ :=
  (f₁ : ℝ) * mpiLinCombCost α β γ p_r ((n : ℝ) ^ 2 / ((p_r * p_c : ℕ) : ℝ)) +
    γ * ((2 / 3) * (f₁ : ℝ) ^ 3 + (f₁ : ℝ) ^ 2)

@[simp, grind =]
theorem outOfNodeSysRecovCost_apply (α β γ : ℝ) (n p_r p_c f₁ : ℕ) :
    outOfNodeSysRecovCost α β γ n p_r p_c f₁ =
      (f₁ : ℝ) * mpiLinCombCost α β γ p_r ((n : ℝ) ^ 2 / ((p_r * p_c : ℕ) : ℝ)) +
        γ * ((2 / 3) * (f₁ : ℝ) ^ 3 + (f₁ : ℝ) ^ 2) := by rfl

/-- Overhead of recomputing $f_2$ failed checksum blocks via linear-combination reductions. -/
noncomputable def outOfNodeCksumRecovCost (α β γ : ℝ) (n p_r p_c f₂ : ℕ) : ℝ :=
  (f₂ : ℝ) * mpiLinCombCost α β γ p_r ((n : ℝ) ^ 2 / ((p_r * p_c : ℕ) : ℝ))

@[simp, grind =]
theorem outOfNodeCksumRecovCost_apply (α β γ : ℝ) (n p_r p_c f₂ : ℕ) :
    outOfNodeCksumRecovCost α β γ n p_r p_c f₂ =
      (f₂ : ℝ) * mpiLinCombCost α β γ p_r ((n : ℝ) ^ 2 / ((p_r * p_c : ℕ) : ℝ)) := by rfl

/-- Closed-form worst-case out-of-node recovery overhead $T_{\mathrm{recov}}$ for $f$ failures
including $f_1$ systematic failures. -/
noncomputable def outOfNodeRecovCost (α β γ : ℝ) (n p_r p_c f f₁ : ℕ) : ℝ :=
  (f : ℝ) * mpiReduceCost α β γ (p_r + 1) ((n : ℝ) ^ 2 / ((p_r * p_c : ℕ) : ℝ)) +
    γ * ((f₁ : ℝ) ^ 2 + (2 / 3) * (f₁ : ℝ) ^ 3 +
      (f : ℝ) * (n : ℝ) ^ 2 / ((p_r * p_c : ℕ) : ℝ))

@[simp, grind =]
theorem outOfNodeRecovCost_apply (α β γ : ℝ) (n p_r p_c f f₁ : ℕ) :
    outOfNodeRecovCost α β γ n p_r p_c f f₁ =
      (f : ℝ) * mpiReduceCost α β γ (p_r + 1) ((n : ℝ) ^ 2 / ((p_r * p_c : ℕ) : ℝ)) +
        γ * ((f₁ : ℝ) ^ 2 + (2 / 3) * (f₁ : ℝ) ^ 3 +
          (f : ℝ) * (n : ℝ) ^ 2 / ((p_r * p_c : ℕ) : ℝ)) := by rfl

/-- When $f_1 + f_2 = f$, systematic plus checksum recovery cost equals `outOfNodeRecovCost`. -/
theorem lem_recovery_overhead_eq {α β γ : ℝ} {n p_r p_c f f₁ f₂ : ℕ} (hf : f₁ + f₂ = f) :
    outOfNodeSysRecovCost α β γ n p_r p_c f₁ + outOfNodeCksumRecovCost α β γ n p_r p_c f₂ =
      outOfNodeRecovCost α β γ n p_r p_c f f₁ := by
  subst hf
  rw [outOfNodeSysRecovCost_apply, outOfNodeCksumRecovCost_apply, outOfNodeRecovCost_apply,
    mpiLinCombCost_apply]
  push_cast; ring

/-- When $f_1 + f_2 \le f$ and $\alpha, \beta, \gamma \ge 0$, recovery cost is bounded above by
`outOfNodeRecovCost`. -/
theorem lem_recovery_overhead_le {α β γ : ℝ} {n p_r p_c f f₁ f₂ : ℕ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hf : f₁ + f₂ ≤ f) :
    outOfNodeSysRecovCost α β γ n p_r p_c f₁ + outOfNodeCksumRecovCost α β γ n p_r p_c f₂ ≤
      outOfNodeRecovCost α β γ n p_r p_c f f₁ := by
  rw [lem_recovery_overhead_eq (f := f₁ + f₂) rfl, outOfNodeRecovCost_apply,
    outOfNodeRecovCost_apply]
  set w := (n : ℝ) ^ 2 / ((p_r * p_c : ℕ) : ℝ)
  have hlc := mpiLinCombCost_nonneg (p := p_r) hα hβ hγ (show 0 ≤ w by positivity)
  rw [mpiLinCombCost_apply] at hlc
  have hdiff : 0 ≤ (f : ℝ) - ((f₁ + f₂ : ℕ) : ℝ) := by
    have : ((f₁ + f₂ : ℕ) : ℝ) ≤ (f : ℝ) := Nat.cast_le.mpr hf
    linarith
  have hmul := mul_nonneg hdiff hlc
  have hid :
      ((f : ℝ) * mpiReduceCost α β γ (p_r + 1) w +
        γ * ((f₁ : ℝ) ^ 2 + (2 / 3) * (f₁ : ℝ) ^ 3 + (f : ℝ) * w)) -
      ((((f₁ + f₂ : ℕ) : ℝ) * mpiReduceCost α β γ (p_r + 1) w +
        γ * ((f₁ : ℝ) ^ 2 + (2 / 3) * (f₁ : ℝ) ^ 3 + ((f₁ + f₂ : ℕ) : ℝ) * w))) =
      ((f : ℝ) - ((f₁ + f₂ : ℕ) : ℝ)) * (mpiReduceCost α β γ (p_r + 1) w + γ * w) := by ring
  have hw_assoc (k : ℝ) : k * (n : ℝ) ^ 2 / ((p_r * p_c : ℕ) : ℝ) = k * w :=
    mul_div_assoc k ((n : ℝ) ^ 2) _
  rw [hw_assoc (f : ℝ), hw_assoc ((f₁ + f₂ : ℕ) : ℝ)]
  linarith

/-! ### Explicit and Asymptotic Overhead Bounds for Coded QR Decomposition -/

/-- Total coding overhead $T_{\mathrm{coding}} = T_{\mathrm{enc}} + T_{\mathrm{post}} +
T_{\mathrm{comp}}$. -/
noncomputable def outOfNodeCodingCost (α β γ : ℝ) (n p_r p_c f : ℕ) (tComp : ℝ) : ℝ :=
  outOfNodeEncCost α β γ n p_r p_c f + outOfNodePostCost α β γ n p_r p_c f + tComp

@[simp, grind =]
theorem outOfNodeCodingCost_apply (α β γ : ℝ) (n p_r p_c f : ℕ) (tComp : ℝ) :
    outOfNodeCodingCost α β γ n p_r p_c f tComp =
      outOfNodeEncCost α β γ n p_r p_c f + outOfNodePostCost α β γ n p_r p_c f + tComp := by rfl

/-- Latency ($\beta = \gamma = 0$) component $T^{\alpha}_{\mathrm{enc}}$ of encoding. -/
noncomputable def outOfNodeEncAlphaCost (α : ℝ) (n p_r p_c f : ℕ) : ℝ :=
  outOfNodeEncCost α 0 0 n p_r p_c f

@[simp, grind =]
theorem outOfNodeEncAlphaCost_apply (α : ℝ) (n p_r p_c f : ℕ) :
    outOfNodeEncAlphaCost α n p_r p_c f = outOfNodeEncCost α 0 0 n p_r p_c f := by rfl

/-- Latency ($\beta = \gamma = 0$) component $T^{\alpha}_{\mathrm{post}}$ of
post-orthogonalization. -/
noncomputable def outOfNodePostAlphaCost (α : ℝ) (n p_r p_c f : ℕ) : ℝ :=
  outOfNodePostCost α 0 0 n p_r p_c f

@[simp, grind =]
theorem outOfNodePostAlphaCost_apply (α : ℝ) (n p_r p_c f : ℕ) :
    outOfNodePostAlphaCost α n p_r p_c f = outOfNodePostCost α 0 0 n p_r p_c f := by rfl

/-- Total latency ($\beta = \gamma = 0$) coding overhead $T^{\alpha}_{\mathrm{coding}}$. -/
noncomputable def outOfNodeCodingAlphaCost (α : ℝ) (n p_r p_c f : ℕ) (tCompAlpha : ℝ) : ℝ :=
  outOfNodeEncAlphaCost α n p_r p_c f + outOfNodePostAlphaCost α n p_r p_c f + tCompAlpha

@[simp, grind =]
theorem outOfNodeCodingAlphaCost_apply (α : ℝ) (n p_r p_c f : ℕ) (tCompAlpha : ℝ) :
    outOfNodeCodingAlphaCost α n p_r p_c f tCompAlpha =
      outOfNodeEncAlphaCost α n p_r p_c f + outOfNodePostAlphaCost α n p_r p_c f +
        tCompAlpha := by rfl

/-- Nonnegativity of `outOfNodeEncCost` when $f \le p_r$ and $\alpha, \beta, \gamma \ge 0$. -/
theorem outOfNodeEncCost_nonneg {α β γ : ℝ} {n p_r p_c f : ℕ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hf_le : f ≤ p_r) :
    0 ≤ outOfNodeEncCost α β γ n p_r p_c f := by
  rw [outOfNodeEncCost_apply]
  have h1 : 0 ≤ (f : ℝ) * mpiReduceCost α β γ (p_r + 1) ((n : ℝ) ^ 2 / ((p_r * p_c : ℕ) : ℝ)) :=
    mul_nonneg (Nat.cast_nonneg _) (mpiReduceCost_nonneg hα hβ hγ (by omega) (by positivity))
  have h2 : 0 ≤ γ * ((f : ℝ) * (n : ℝ) ^ 2 / ((p_r * p_c : ℕ) : ℝ)) := by positivity
  have h3 : 0 ≤ γ * (f : ℝ) * ((f : ℝ) + 1) * ((p_r : ℝ) - (f : ℝ)) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr (Nat.cast_le.mpr hf_le))
  linarith

/-- Nonnegativity of `outOfNodePostCost` when $1 \le f$ and $\alpha, \beta, \gamma \ge 0$. -/
theorem outOfNodePostCost_nonneg {α β γ : ℝ} {n p_r p_c f : ℕ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hf : 1 ≤ f) :
    0 ≤ outOfNodePostCost α β γ n p_r p_c f := by
  rw [outOfNodePostCost_apply]
  set w := ((n : ℝ) * ((n : ℝ) + (p_c : ℝ))) / ((p_r * p_c : ℕ) : ℝ)
  have h1 : 0 ≤ (f : ℝ) * mpiBroadcastCost α β p_r w :=
    mul_nonneg (Nat.cast_nonneg _) (mpiBroadcastCost_nonneg α β p_r w)
  have h2 : 0 ≤ (f : ℝ) * mpiReduceCost α β γ (p_r - f + 1) w :=
    mul_nonneg (Nat.cast_nonneg _) (mpiReduceCost_nonneg hα hβ hγ (by omega) (by positivity))
  have hf1 : 0 ≤ 2 * (f : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (f : ℝ) := Nat.one_le_cast.mpr hf
    linarith
  have h3 : 0 ≤ γ * (2 * (f : ℝ) - 1) * w := mul_nonneg (mul_nonneg hγ hf1) (by positivity)
  linarith

/-- Nonnegativity of `outOfNodeRecovCost` for $\alpha, \beta, \gamma \ge 0$. -/
theorem outOfNodeRecovCost_nonneg {α β γ : ℝ} {n p_r p_c f f₁ : ℕ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) :
    0 ≤ outOfNodeRecovCost α β γ n p_r p_c f f₁ := by
  rw [outOfNodeRecovCost_apply]
  have h1 : 0 ≤ (f : ℝ) * mpiReduceCost α β γ (p_r + 1) ((n : ℝ) ^ 2 / ((p_r * p_c : ℕ) : ℝ)) :=
    mul_nonneg (Nat.cast_nonneg _) (mpiReduceCost_nonneg hα hβ hγ (by omega) (by positivity))
  have h2 : 0 ≤ γ * ((f₁ : ℝ) ^ 2 + (2 / 3) * (f₁ : ℝ) ^ 3 +
      (f : ℝ) * (n : ℝ) ^ 2 / ((p_r * p_c : ℕ) : ℝ)) := by positivity
  linarith

private lemma log_succ_le_two_log {p_r : ℕ} (hp_r : 2 ≤ p_r) :
    Real.log (((p_r + 1 : ℕ) : ℝ)) ≤ 2 * Real.log (p_r : ℝ) := by
  have hp2 : (2 : ℝ) ≤ (p_r : ℝ) := Nat.ofNat_le_cast.mpr hp_r
  calc Real.log (((p_r + 1 : ℕ) : ℝ))
      ≤ Real.log ((p_r : ℝ) ^ 2) := Real.log_le_log (by positivity) (by push_cast; nlinarith)
    _ = 2 * Real.log (p_r : ℝ) := by rw [Real.log_pow]; norm_num

private lemma one_le_two_log {p_r : ℕ} (hp_r : 2 ≤ p_r) : 1 ≤ 2 * Real.log (p_r : ℝ) := by
  have hhalf := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹)
  rw [Real.log_inv] at hhalf
  linarith [Real.log_le_log (by norm_num) (Nat.ofNat_le_cast.mpr hp_r)]

/-- Explicit encoding overhead bound $T_{\mathrm{enc}} \le \frac{5 f}{p_c} T_{\mathrm{QR}}$ under
$1 \le f \le \frac{1}{2}\min(p_r, p_c)$ and $p_r p_c \le n$. -/
theorem enc_cost1_le {α β γ tQR : ℝ} {n p_r p_c f : ℕ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    (hf : 1 ≤ f) (hfp_r : 2 * f ≤ p_r) (hfp_c : 2 * f ≤ p_c) (hP : p_r * p_c ≤ n)
    (htQR : qrLowerBound α β γ n p_r p_c ≤ tQR) :
    outOfNodeEncCost α β γ n p_r p_c f ≤ (5 * (f : ℝ) / (p_c : ℝ)) * tQR := by
  have hp_r2 : 2 ≤ p_r := by omega
  have hp_c_le_n : p_c ≤ n := by nlinarith
  have hp_c_pos : (0 : ℝ) < (p_c : ℝ) := Nat.cast_pos.mpr (by omega)
  suffices h : outOfNodeEncCost α β γ n p_r p_c f ≤
      (5 * (f : ℝ) / (p_c : ℝ)) * qrLowerBound α β γ n p_r p_c by
    exact le_trans h (mul_le_mul_of_nonneg_left htQR (by positivity))
  rw [outOfNodeEncCost_apply, qrLowerBound_apply]
  set P := ((p_r * p_c : ℕ) : ℝ)
  have hP_pos : 0 < P := Nat.cast_pos.mpr (by nlinarith)
  have hred_f := mul_le_mul_of_nonneg_left (mpiReduceCost_le (α := α) hβ hγ
    (by omega : 1 ≤ p_r + 1) (show 0 ≤ (n : ℝ) ^ 2 / P by positivity)) (Nat.cast_nonneg f)
  have hlog_le := log_succ_le_two_log hp_r2
  have hlog_nn : 0 ≤ Real.log (p_r : ℝ) := Real.log_nonneg (by norm_cast; omega)
  have hpc_n : (p_c : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hp_c_le_n
  have halpha : (f : ℝ) * (2 * α * Real.log (((p_r + 1 : ℕ) : ℝ))) ≤
      (5 * (f : ℝ) / (p_c : ℝ)) * (2 * α * (n : ℝ) * Real.log (p_r : ℝ)) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hp_c_pos]
    calc (f : ℝ) * (2 * α * Real.log (((p_r + 1 : ℕ) : ℝ))) * (p_c : ℝ)
        ≤ (f : ℝ) * (2 * α * (2 * Real.log (p_r : ℝ))) * (p_c : ℝ) := by gcongr
      _ = (α * (f : ℝ) * Real.log (p_r : ℝ)) * (4 * (p_c : ℝ)) := by ring
      _ ≤ (α * (f : ℝ) * Real.log (p_r : ℝ)) * (10 * (n : ℝ)) := by gcongr; linarith
      _ = 5 * (f : ℝ) * (2 * α * (n : ℝ) * Real.log (p_r : ℝ)) := by ring
  have hbeta : (f : ℝ) * (2 * β * ((n : ℝ) ^ 2 / P)) ≤
      (5 * (f : ℝ) / (p_c : ℝ)) * (β * (1 / 2) * ((p_c : ℝ) * (n : ℝ) * ((n : ℝ) + 1) / P)) := by
    have hrhs : (5 * (f : ℝ) / (p_c : ℝ)) *
        (β * (1 / 2) * ((p_c : ℝ) * (n : ℝ) * ((n : ℝ) + 1) / P)) =
        β * ((5 / 2) * (f : ℝ) * (n : ℝ) * ((n : ℝ) + 1) / P) := by
      field_simp [hp_c_pos.ne', hP_pos.ne']
    have hlhs : (f : ℝ) * (2 * β * ((n : ℝ) ^ 2 / P)) = β * (2 * (f : ℝ) * (n : ℝ) ^ 2 / P) := by
      ring
    rw [hlhs, hrhs]
    refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ hP_pos.le) hβ
    nlinarith [show (n : ℝ) ^ 2 ≤ (n : ℝ) * ((n : ℝ) + 1) by nlinarith,
      show 0 ≤ (f : ℝ) * ((n : ℝ) * ((n : ℝ) + 1)) by positivity]
  have hgamma : (f : ℝ) * (γ * ((n : ℝ) ^ 2 / P)) + γ * ((f : ℝ) * (n : ℝ) ^ 2 / P) +
        γ * (f : ℝ) * ((f : ℝ) + 1) * ((p_r : ℝ) - (f : ℝ)) ≤
      (5 * (f : ℝ) / (p_c : ℝ)) * (γ * ((n : ℝ) ^ 2 * ((n : ℝ) + 1) / P)) := by
    have hcomb_nat : (f + 1) * (p_r - f) * p_c * (p_r * p_c) ≤ n ^ 2 * (n + 1) := by
      have hprod1 : (f + 1) * (p_r - f) * p_c ≤ (p_r * p_c) ^ 2 :=
        calc (f + 1) * (p_r - f) * p_c
            ≤ p_r * p_r * (p_c * p_c) :=
              Nat.mul_le_mul (Nat.mul_le_mul (by omega) (Nat.sub_le _ _)) (Nat.le_mul_self _)
          _ = (p_r * p_c) ^ 2 := by ring
      exact Nat.mul_le_mul (le_trans hprod1 (Nat.pow_le_pow_left hP 2)) (by omega)
    have hcomb_real :
        ((f : ℝ) + 1) * ((p_r : ℝ) - (f : ℝ)) * (p_c : ℝ) * P ≤ (n : ℝ) ^ 2 * ((n : ℝ) + 1) := by
      have hcast : ((((f + 1) * (p_r - f) * p_c * (p_r * p_c) : ℕ) : ℝ)) ≤
          (((n ^ 2 * (n + 1) : ℕ) : ℝ)) := Nat.cast_le.mpr hcomb_nat
      dsimp [P]; push_cast [Nat.cast_sub (by omega : f ≤ p_r)] at hcast ⊢; linarith
    have htot_div :
        2 * (f : ℝ) * ((n : ℝ) ^ 2 / P) + (f : ℝ) * ((f : ℝ) + 1) * ((p_r : ℝ) - (f : ℝ)) ≤
        (5 * (f : ℝ) / (p_c : ℝ)) * ((n : ℝ) ^ 2 * ((n : ℝ) + 1) / P) := by
      rw [div_mul_div_comm, le_div_iff₀ (mul_pos hp_c_pos hP_pos)]
      have hlhs_eq : (2 * (f : ℝ) * ((n : ℝ) ^ 2 / P) +
            (f : ℝ) * ((f : ℝ) + 1) * ((p_r : ℝ) - (f : ℝ))) * ((p_c : ℝ) * P) =
          2 * (f : ℝ) * (n : ℝ) ^ 2 * (p_c : ℝ) +
            (f : ℝ) * (((f : ℝ) + 1) * ((p_r : ℝ) - (f : ℝ)) * (p_c : ℝ) * P) := by
        field_simp [hP_pos.ne']
      rw [hlhs_eq]
      have hp1 : 2 * (f : ℝ) * (n : ℝ) ^ 2 * (p_c : ℝ) ≤
          2 * (f : ℝ) * (n : ℝ) ^ 2 * ((n : ℝ) + 1) := by gcongr; linarith
      have hp2 := mul_le_mul_of_nonneg_left hcomb_real (Nat.cast_nonneg f)
      linarith [show 0 ≤ (f : ℝ) * ((n : ℝ) ^ 2 * ((n : ℝ) + 1)) by positivity]
    have hmul_g := mul_le_mul_of_nonneg_left htot_div hγ
    have hrw1 : (f : ℝ) * (γ * ((n : ℝ) ^ 2 / P)) + γ * ((f : ℝ) * (n : ℝ) ^ 2 / P) +
        γ * (f : ℝ) * ((f : ℝ) + 1) * ((p_r : ℝ) - (f : ℝ)) =
      γ * (2 * (f : ℝ) * ((n : ℝ) ^ 2 / P) +
        (f : ℝ) * ((f : ℝ) + 1) * ((p_r : ℝ) - (f : ℝ))) := by ring
    have hrw2 : (5 * (f : ℝ) / (p_c : ℝ)) * (γ * ((n : ℝ) ^ 2 * ((n : ℝ) + 1) / P)) =
      γ * ((5 * (f : ℝ) / (p_c : ℝ)) * ((n : ℝ) ^ 2 * ((n : ℝ) + 1) / P)) := by ring
    linarith
  linarith

/-- Explicit post-orthogonalization overhead bound $T_{\mathrm{post}} \le \frac{16 f}{p_c}
T_{\mathrm{QR}}$ under $1 \le f \le \frac{1}{2}\min(p_r, p_c)$ and $p_r p_c \le n$. -/
theorem post_cost2_le {α β γ tQR : ℝ} {n p_r p_c f : ℕ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    (hf : 1 ≤ f) (hfp_r : 2 * f ≤ p_r) (hfp_c : 2 * f ≤ p_c) (hP : p_r * p_c ≤ n)
    (htQR : qrLowerBound α β γ n p_r p_c ≤ tQR) :
    outOfNodePostCost α β γ n p_r p_c f ≤ (16 * (f : ℝ) / (p_c : ℝ)) * tQR := by
  have hp_r2 : 2 ≤ p_r := by omega
  have hp_c_le_n : p_c ≤ n := by nlinarith
  have hp_c_pos : (0 : ℝ) < (p_c : ℝ) := Nat.cast_pos.mpr (by omega)
  suffices h : outOfNodePostCost α β γ n p_r p_c f ≤
      (16 * (f : ℝ) / (p_c : ℝ)) * qrLowerBound α β γ n p_r p_c by
    exact le_trans h (mul_le_mul_of_nonneg_left htQR (by positivity))
  rw [outOfNodePostCost_apply, qrLowerBound_apply]
  set P := ((p_r * p_c : ℕ) : ℝ)
  have hP_pos : 0 < P := Nat.cast_pos.mpr (by nlinarith)
  set w := ((n : ℝ) * ((n : ℝ) + (p_c : ℝ))) / P
  have hw_nn : 0 ≤ w := by positivity
  have hpc_n : (p_c : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hp_c_le_n
  have hw_le : w ≤ 2 * ((n : ℝ) ^ 2 / P) := by
    dsimp [w]; rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right (by nlinarith) hP_pos.le
  have hbcast := mpiBroadcastCost_le hα hβ hp_r2 hw_nn
  have hred1 := mpiReduceCost_le (α := α) hβ hγ (by omega : 1 ≤ p_r - f + 1) hw_nn
  have hlog_sub : Real.log (((p_r - f + 1 : ℕ) : ℝ)) ≤ Real.log (p_r : ℝ) :=
    Real.log_le_log (Nat.cast_pos.mpr (by omega)) (Nat.cast_le.mpr (by omega))
  have hred2 : mpiReduceCost α β γ (p_r - f + 1) w ≤
      2 * α * Real.log (p_r : ℝ) + 2 * β * w + γ * w := by
    have : 2 * α * Real.log (((p_r - f + 1 : ℕ) : ℝ)) ≤ 2 * α * Real.log (p_r : ℝ) := by gcongr
    linarith
  have hpost1 :
      (f : ℝ) * mpiBroadcastCost α β p_r w + (f : ℝ) * mpiReduceCost α β γ (p_r - f + 1) w +
        γ * (2 * (f : ℝ) - 1) * w ≤
      4 * α * (f : ℝ) * Real.log (p_r : ℝ) + 8 * β * (f : ℝ) * ((n : ℝ) ^ 2 / P) +
        6 * γ * (f : ℝ) * ((n : ℝ) ^ 2 / P) := by
    have hb_f : (f : ℝ) * mpiBroadcastCost α β p_r w ≤
        (f : ℝ) * (2 * α * Real.log (p_r : ℝ) + 2 * β * w) := by gcongr
    have hr_f : (f : ℝ) * mpiReduceCost α β γ (p_r - f + 1) w ≤
        (f : ℝ) * (2 * α * Real.log (p_r : ℝ) + 2 * β * w + γ * w) := by gcongr
    have hbw : 4 * β * (f : ℝ) * w ≤ 4 * β * (f : ℝ) * (2 * ((n : ℝ) ^ 2 / P)) := by gcongr
    have hgw : 3 * γ * (f : ℝ) * w ≤ 3 * γ * (f : ℝ) * (2 * ((n : ℝ) ^ 2 / P)) := by gcongr
    linarith [mul_nonneg hγ hw_nn]
  have hlog_nn : 0 ≤ Real.log (p_r : ℝ) := Real.log_nonneg (by norm_cast; omega)
  have halpha : 4 * α * (f : ℝ) * Real.log (p_r : ℝ) ≤
      (16 * (f : ℝ) / (p_c : ℝ)) * (2 * α * (n : ℝ) * Real.log (p_r : ℝ)) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hp_c_pos]
    calc 4 * α * (f : ℝ) * Real.log (p_r : ℝ) * (p_c : ℝ)
        = (α * (f : ℝ) * Real.log (p_r : ℝ)) * (4 * (p_c : ℝ)) := by ring
      _ ≤ (α * (f : ℝ) * Real.log (p_r : ℝ)) * (32 * (n : ℝ)) := by gcongr; linarith
      _ = 16 * (f : ℝ) * (2 * α * (n : ℝ) * Real.log (p_r : ℝ)) := by ring
  have hbeta : 8 * β * (f : ℝ) * ((n : ℝ) ^ 2 / P) ≤
      (16 * (f : ℝ) / (p_c : ℝ)) * (β * (1 / 2) * ((p_c : ℝ) * (n : ℝ) * ((n : ℝ) + 1) / P)) := by
    have hrhs : (16 * (f : ℝ) / (p_c : ℝ)) *
        (β * (1 / 2) * ((p_c : ℝ) * (n : ℝ) * ((n : ℝ) + 1) / P)) =
        8 * β * (f : ℝ) * ((n : ℝ) * ((n : ℝ) + 1) / P) := by
      field_simp [hp_c_pos.ne', hP_pos.ne']; ring
    rw [hrhs]
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (by nlinarith) hP_pos.le) (by positivity)
  have hgamma : 6 * γ * (f : ℝ) * ((n : ℝ) ^ 2 / P) ≤
      (16 * (f : ℝ) / (p_c : ℝ)) * (γ * ((n : ℝ) ^ 2 * ((n : ℝ) + 1) / P)) := by
    have hlhs : 6 * γ * (f : ℝ) * ((n : ℝ) ^ 2 / P) =
        (γ * (f : ℝ) * (n : ℝ) ^ 2) * (6 * (p_c : ℝ)) / ((p_c : ℝ) * P) := by
      field_simp [hp_c_pos.ne', hP_pos.ne']
    have hrhs : (16 * (f : ℝ) / (p_c : ℝ)) * (γ * ((n : ℝ) ^ 2 * ((n : ℝ) + 1) / P)) =
        (γ * (f : ℝ) * (n : ℝ) ^ 2) * (16 * ((n : ℝ) + 1)) / ((p_c : ℝ) * P) := by
      field_simp [hp_c_pos.ne', hP_pos.ne']
    rw [hlhs, hrhs]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) (mul_pos hp_c_pos hP_pos).le
  linarith

/-- Sharp explicit coding overhead bound $T_{\mathrm{coding}} \le
\left(\frac{21 f}{p_c} + \frac{f}{p_r}\right) T_{\mathrm{QR}}$. -/
theorem thm_overhead_coding_tight_le {α β γ tComp tQR : ℝ} {n p_r p_c f : ℕ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    (hf : 1 ≤ f) (hfp_r : 2 * f ≤ p_r) (hfp_c : 2 * f ≤ p_c) (hP : p_r * p_c ≤ n)
    (htComp : tComp ≤ ((f : ℝ) / (p_r : ℝ)) * tQR)
    (htQR : qrLowerBound α β γ n p_r p_c ≤ tQR) :
    outOfNodeCodingCost α β γ n p_r p_c f tComp ≤
      (21 * (f : ℝ) / (p_c : ℝ) + (f : ℝ) / (p_r : ℝ)) * tQR := by
  rw [outOfNodeCodingCost_apply]
  have henc := enc_cost1_le hα hβ hγ hf hfp_r hfp_c hP htQR
  have hpost := post_cost2_le hα hβ hγ hf hfp_r hfp_c hP htQR
  linarith [show (5 * (f : ℝ) / (p_c : ℝ)) * tQR + (16 * (f : ℝ) / (p_c : ℝ)) * tQR +
      ((f : ℝ) / (p_r : ℝ)) * tQR =
      (21 * (f : ℝ) / (p_c : ℝ) + (f : ℝ) / (p_r : ℝ)) * tQR by ring]

/-- Symmetrical explicit coding overhead bound $T_{\mathrm{coding}} \le
22 \left(\frac{f}{p_r} + \frac{f}{p_c}\right) T_{\mathrm{QR}}$. -/
theorem thm_overhead_coding_le {α β γ tComp tQR : ℝ} {n p_r p_c f : ℕ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    (hf : 1 ≤ f) (hfp_r : 2 * f ≤ p_r) (hfp_c : 2 * f ≤ p_c) (hP : p_r * p_c ≤ n)
    (htComp : tComp ≤ ((f : ℝ) / (p_r : ℝ)) * tQR)
    (htQR : qrLowerBound α β γ n p_r p_c ≤ tQR) :
    outOfNodeCodingCost α β γ n p_r p_c f tComp ≤
      22 * ((f : ℝ) / (p_r : ℝ) + (f : ℝ) / (p_c : ℝ)) * tQR := by
  have htight := thm_overhead_coding_tight_le hα hβ hγ hf hfp_r hfp_c hP htComp htQR
  have htQR_nn : 0 ≤ tQR := le_trans (qrLowerBound_nonneg hα hβ hγ (by omega)) htQR
  refine le_trans htight (mul_le_mul_of_nonneg_right ?_ htQR_nn)
  rw [mul_div_assoc]
  linarith [show 0 ≤ (f : ℝ) / (p_c : ℝ) by positivity, show 0 ≤ (f : ℝ) / (p_r : ℝ) by positivity]

/-- Explicit recovery overhead bound $T_{\mathrm{recov}} \le \frac{4 f}{p_c} T_{\mathrm{QR}}$ for
$f_1 \le f$, $1 \le f \le \frac{1}{2}\min(p_r, p_c)$, and $p_r p_c \le n$. -/
theorem thm_overhead_recov_le {α β γ tQR : ℝ} {n p_r p_c f f₁ : ℕ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    (hf : 1 ≤ f) (hfp_r : 2 * f ≤ p_r) (hfp_c : 2 * f ≤ p_c) (hP : p_r * p_c ≤ n)
    (hf₁ : f₁ ≤ f) (htQR : qrLowerBound α β γ n p_r p_c ≤ tQR) :
    outOfNodeRecovCost α β γ n p_r p_c f f₁ ≤ (4 * (f : ℝ) / (p_c : ℝ)) * tQR := by
  have hp_r2 : 2 ≤ p_r := by omega
  have hp_c_le_n : p_c ≤ n := by nlinarith
  have hp_c_pos : (0 : ℝ) < (p_c : ℝ) := Nat.cast_pos.mpr (by omega)
  suffices h : outOfNodeRecovCost α β γ n p_r p_c f f₁ ≤
      (4 * (f : ℝ) / (p_c : ℝ)) * qrLowerBound α β γ n p_r p_c by
    exact le_trans h (mul_le_mul_of_nonneg_left htQR (by positivity))
  rw [outOfNodeRecovCost_apply, qrLowerBound_apply]
  set P := ((p_r * p_c : ℕ) : ℝ)
  have hP_pos : 0 < P := Nat.cast_pos.mpr (by nlinarith)
  have hred_f := mul_le_mul_of_nonneg_left (mpiReduceCost_le (α := α) hβ hγ
    (by omega : 1 ≤ p_r + 1) (show 0 ≤ (n : ℝ) ^ 2 / P by positivity)) (Nat.cast_nonneg f)
  have hlog_le := log_succ_le_two_log hp_r2
  have hlog_nn : 0 ≤ Real.log (p_r : ℝ) := Real.log_nonneg (by norm_cast; omega)
  have hpc_n : (p_c : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hp_c_le_n
  have halpha : (f : ℝ) * (2 * α * Real.log (((p_r + 1 : ℕ) : ℝ))) ≤
      (4 * (f : ℝ) / (p_c : ℝ)) * (2 * α * (n : ℝ) * Real.log (p_r : ℝ)) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hp_c_pos]
    calc (f : ℝ) * (2 * α * Real.log (((p_r + 1 : ℕ) : ℝ))) * (p_c : ℝ)
        ≤ (f : ℝ) * (2 * α * (2 * Real.log (p_r : ℝ))) * (p_c : ℝ) := by gcongr
      _ = (α * (f : ℝ) * Real.log (p_r : ℝ)) * (4 * (p_c : ℝ)) := by ring
      _ ≤ (α * (f : ℝ) * Real.log (p_r : ℝ)) * (8 * (n : ℝ)) := by gcongr; linarith
      _ = 4 * (f : ℝ) * (2 * α * (n : ℝ) * Real.log (p_r : ℝ)) := by ring
  have hbeta : (f : ℝ) * (2 * β * ((n : ℝ) ^ 2 / P)) ≤
      (4 * (f : ℝ) / (p_c : ℝ)) * (β * (1 / 2) * ((p_c : ℝ) * (n : ℝ) * ((n : ℝ) + 1) / P)) := by
    have hrhs : (4 * (f : ℝ) / (p_c : ℝ)) *
        (β * (1 / 2) * ((p_c : ℝ) * (n : ℝ) * ((n : ℝ) + 1) / P)) =
        (f : ℝ) * (2 * β * ((n : ℝ) * ((n : ℝ) + 1) / P)) := by
      field_simp [hp_c_pos.ne', hP_pos.ne']; ring
    rw [hrhs]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (by nlinarith) hP_pos.le) (by positivity)) (Nat.cast_nonneg f)
  have hf3_nat : f ^ 3 * (p_r * p_c) ≤ f * n ^ 2 := by
    have hf2_P : f ^ 2 ≤ p_r * p_c := by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
    calc f ^ 3 * (p_r * p_c) = f * (f ^ 2 * (p_r * p_c)) := by ring
      _ ≤ f * ((p_r * p_c) * (p_r * p_c)) :=
          Nat.mul_le_mul_left f (Nat.mul_le_mul_right _ hf2_P)
      _ ≤ f * n ^ 2 := Nat.mul_le_mul_left f (by rw [← sq]; exact Nat.pow_le_pow_left hP 2)
  have hf3_le : (f : ℝ) ^ 3 ≤ (f : ℝ) * (n : ℝ) ^ 2 / P := by
    rw [le_div_iff₀ hP_pos]; dsimp [P]; exact_mod_cast hf3_nat
  have hf1_3_le : (f₁ : ℝ) ^ 3 ≤ (f : ℝ) ^ 3 := by gcongr
  have hf1_2_le : (f₁ : ℝ) ^ 2 ≤ (f : ℝ) ^ 3 := by
    nlinarith [show (f₁ : ℝ) ^ 2 ≤ (f : ℝ) ^ 2 by gcongr, (Nat.one_le_cast.mpr hf : (1 : ℝ) ≤ f)]
  have hgamma : (f : ℝ) * (γ * ((n : ℝ) ^ 2 / P)) +
        γ * ((f₁ : ℝ) ^ 2 + (2 / 3) * (f₁ : ℝ) ^ 3 + (f : ℝ) * (n : ℝ) ^ 2 / P) ≤
      (4 * (f : ℝ) / (p_c : ℝ)) * (γ * ((n : ℝ) ^ 2 * ((n : ℝ) + 1) / P)) := by
    set u := (f : ℝ) * (n : ℝ) ^ 2 / P
    have hu_nn : 0 ≤ u := by positivity
    have hu_eq : (f : ℝ) * ((n : ℝ) ^ 2 / P) = u := (mul_div_assoc (f : ℝ) ((n : ℝ) ^ 2) _).symm
    have hsum : u + ((f₁ : ℝ) ^ 2 + (2 / 3) * (f₁ : ℝ) ^ 3 + u) ≤ 4 * u := by linarith
    have hu_le : 4 * u ≤ (4 * (f : ℝ) / (p_c : ℝ)) * ((n : ℝ) ^ 2 * ((n : ℝ) + 1) / P) := by
      have hlhs : 4 * u = (4 * (f : ℝ) * (n : ℝ) ^ 2) * (p_c : ℝ) / ((p_c : ℝ) * P) := by
        dsimp [u]; field_simp [hp_c_pos.ne', hP_pos.ne']
      have hrhs : (4 * (f : ℝ) / (p_c : ℝ)) * ((n : ℝ) ^ 2 * ((n : ℝ) + 1) / P) =
          (4 * (f : ℝ) * (n : ℝ) ^ 2) * ((n : ℝ) + 1) / ((p_c : ℝ) * P) := by
        field_simp [hp_c_pos.ne', hP_pos.ne']
      rw [hlhs, hrhs]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) (mul_pos hp_c_pos hP_pos).le
    have hmul_g := mul_le_mul_of_nonneg_left (le_trans hsum hu_le) hγ
    have hrw1 : (f : ℝ) * (γ * ((n : ℝ) ^ 2 / P)) = γ * u := by
      rw [← mul_assoc, mul_comm (f : ℝ) γ, mul_assoc, hu_eq]
    have hrw2 : (4 * (f : ℝ) / (p_c : ℝ)) * (γ * ((n : ℝ) ^ 2 * ((n : ℝ) + 1) / P)) =
      γ * ((4 * (f : ℝ) / (p_c : ℝ)) * ((n : ℝ) ^ 2 * ((n : ℝ) + 1) / P)) := by ring
    rw [hrw1, hrw2]; linarith
  linarith

/-- Corollary matching the $\frac{12 f}{p_c} T_{\mathrm{QR}}$ recovery bound. -/
theorem thm_overhead_recov_twelve_le {α β γ tQR : ℝ} {n p_r p_c f f₁ : ℕ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    (hf : 1 ≤ f) (hfp_r : 2 * f ≤ p_r) (hfp_c : 2 * f ≤ p_c) (hP : p_r * p_c ≤ n)
    (hf₁ : f₁ ≤ f) (htQR : qrLowerBound α β γ n p_r p_c ≤ tQR) :
    outOfNodeRecovCost α β γ n p_r p_c f f₁ ≤ (12 * (f : ℝ) / (p_c : ℝ)) * tQR := by
  have h4 := thm_overhead_recov_le hα hβ hγ hf hfp_r hfp_c hP hf₁ htQR
  have htQR_nn : 0 ≤ tQR := le_trans (qrLowerBound_nonneg hα hβ hγ (by omega)) htQR
  refine le_trans h4 (mul_le_mul_of_nonneg_right ?_ htQR_nn)
  rw [mul_div_assoc, mul_div_assoc]; linarith [show 0 ≤ (f : ℝ) / (p_c : ℝ) by positivity]

/-- Explicit latency bound $T^{\alpha}_{\mathrm{enc}} + T^{\alpha}_{\mathrm{post}} \le
\frac{4 f}{n} T^{\alpha}_{\mathrm{QR}}$ when
$T^{\alpha}_{\mathrm{QR}} \ge 2 \alpha n \log p_r$. -/
theorem thm_overhead_alpha_enc_post_le {α tQRAlpha : ℝ} {n p_r p_c f : ℕ}
    (hα : 0 ≤ α) (hf : 1 ≤ f) (hfp_r : 2 * f ≤ p_r) (hn : 1 ≤ n)
    (htQRAlpha : 2 * α * (n : ℝ) * Real.log (p_r : ℝ) ≤ tQRAlpha) :
    outOfNodeEncAlphaCost α n p_r p_c f + outOfNodePostAlphaCost α n p_r p_c f ≤
      (4 * (f : ℝ) / (n : ℝ)) * tQRAlpha := by
  have hp_r2 : 2 ≤ p_r := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  suffices h : outOfNodeEncAlphaCost α n p_r p_c f + outOfNodePostAlphaCost α n p_r p_c f ≤
      (4 * (f : ℝ) / (n : ℝ)) * (2 * α * (n : ℝ) * Real.log (p_r : ℝ)) by
    exact le_trans h (mul_le_mul_of_nonneg_left htQRAlpha (by positivity))
  have hrhs : (4 * (f : ℝ) / (n : ℝ)) * (2 * α * (n : ℝ) * Real.log (p_r : ℝ)) =
      8 * α * (f : ℝ) * Real.log (p_r : ℝ) := by field_simp [hn_pos.ne']; ring
  rw [hrhs, outOfNodeEncAlphaCost_apply, outOfNodePostAlphaCost_apply,
    outOfNodeEncCost_apply, outOfNodePostCost_apply]
  set wpost := ((n : ℝ) * ((n : ℝ) + (p_c : ℝ))) / ((p_r * p_c : ℕ) : ℝ)
  have henc : (f : ℝ) * mpiReduceCost α 0 0 (p_r + 1) ((n : ℝ) ^ 2 / ((p_r * p_c : ℕ) : ℝ)) ≤
      4 * α * (f : ℝ) * Real.log (p_r : ℝ) := by
    rw [mpiReduceCost_apply]; simp only [mul_zero, zero_mul, add_zero]
    have hlog := log_succ_le_two_log hp_r2
    calc (f : ℝ) * (2 * α * Real.log (((p_r + 1 : ℕ) : ℝ)))
        ≤ (f : ℝ) * (2 * α * (2 * Real.log (p_r : ℝ))) := by gcongr
      _ = 4 * α * (f : ℝ) * Real.log (p_r : ℝ) := by ring
  have hbcast := mpiBroadcastCost_alpha_le (w := wpost) hα hp_r2
  have hlog_sub : Real.log (((p_r - f + 1 : ℕ) : ℝ)) ≤ Real.log (p_r : ℝ) :=
    Real.log_le_log (Nat.cast_pos.mpr (by omega)) (Nat.cast_le.mpr (by omega))
  have hpost : (f : ℝ) * mpiBroadcastCost α 0 p_r wpost +
      (f : ℝ) * mpiReduceCost α 0 0 (p_r - f + 1) wpost ≤ 3 * α * (f : ℝ) * Real.log (p_r : ℝ) := by
    rw [mpiReduceCost_apply]; simp only [mul_zero, zero_mul, add_zero]
    have h1 : (f : ℝ) * mpiBroadcastCost α 0 p_r wpost ≤ (f : ℝ) * (α * Real.log (p_r : ℝ)) := by
      gcongr
    have h2 : (f : ℝ) * (2 * α * Real.log (((p_r - f + 1 : ℕ) : ℝ))) ≤
        (f : ℝ) * (2 * α * Real.log (p_r : ℝ)) := by gcongr
    linarith
  have := Real.log_nonneg (show (1 : ℝ) ≤ (p_r : ℝ) by norm_cast; omega)
  linarith [show 0 ≤ α * (f : ℝ) * Real.log (p_r : ℝ) by positivity]

/-- Explicit total latency coding bound $T^{\alpha}_{\mathrm{coding}} \le
\frac{(4 + c_0) f}{n} T^{\alpha}_{\mathrm{QR}}$ when $T^{\alpha}_{\mathrm{comp}} \le c_0 \alpha$
and $T^{\alpha}_{\mathrm{QR}} \ge 2 \alpha n \log p_r$. -/
theorem thm_overhead_alpha_le {α c₀ tCompAlpha tQRAlpha : ℝ} {n p_r p_c f : ℕ}
    (hα : 0 ≤ α) (hc₀ : 0 ≤ c₀) (hf : 1 ≤ f) (hfp_r : 2 * f ≤ p_r) (hn : 1 ≤ n)
    (htCompAlpha : tCompAlpha ≤ c₀ * α)
    (htQRAlpha : 2 * α * (n : ℝ) * Real.log (p_r : ℝ) ≤ tQRAlpha) :
    outOfNodeCodingAlphaCost α n p_r p_c f tCompAlpha ≤
      ((4 + c₀) * (f : ℝ) / (n : ℝ)) * tQRAlpha := by
  rw [outOfNodeCodingAlphaCost_apply]
  have hep := thm_overhead_alpha_enc_post_le (p_c := p_c) hα hf hfp_r hn htQRAlpha
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2flog : 1 ≤ 2 * (f : ℝ) * Real.log (p_r : ℝ) := by
    nlinarith [one_le_two_log (show 2 ≤ p_r by omega), (Nat.one_le_cast.mpr hf : (1 : ℝ) ≤ f)]
  have hcomp_bound : c₀ * α ≤ (c₀ * (f : ℝ) / (n : ℝ)) * tQRAlpha :=
    calc c₀ * α = (c₀ * α) * 1 := (mul_one _).symm
      _ ≤ (c₀ * α) * (2 * (f : ℝ) * Real.log (p_r : ℝ)) := by gcongr
      _ = (c₀ * (f : ℝ) / (n : ℝ)) * (2 * α * (n : ℝ) * Real.log (p_r : ℝ)) := by
          field_simp [hn_pos.ne']
      _ ≤ (c₀ * (f : ℝ) / (n : ℝ)) * tQRAlpha := by gcongr
  linarith [show ((4 + c₀) * (f : ℝ) / (n : ℝ)) * tQRAlpha =
      (4 * (f : ℝ) / (n : ℝ)) * tQRAlpha + (c₀ * (f : ℝ) / (n : ℝ)) * tQRAlpha by ring]

/-- Asymptotic coding overhead bound
$T_{\mathrm{coding}} = O\!\left(\left(\frac{f}{p_r} + \frac{f}{p_c}\right) T_{\mathrm{QR}}\right)$
along `Filter.atTop`. -/
theorem thm_overhead_coding_isBigO {α β γ : ℝ}
    {n p_r p_c f : ℕ → ℕ} {tComp tQR : ℕ → ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    (hgrid : ∀ᶠ k in Filter.atTop,
      1 ≤ f k ∧ 2 * f k ≤ p_r k ∧ 2 * f k ≤ p_c k ∧ p_r k * p_c k ≤ n k ∧
        0 ≤ tComp k ∧ tComp k ≤ ((f k : ℝ) / (p_r k : ℝ)) * tQR k ∧
        qrLowerBound α β γ (n k) (p_r k) (p_c k) ≤ tQR k) :
    (fun k ↦ outOfNodeCodingCost α β γ (n k) (p_r k) (p_c k) (f k) (tComp k)) =O[Filter.atTop]
      (fun k ↦ ((f k : ℝ) / (p_r k : ℝ) + (f k : ℝ) / (p_c k : ℝ)) * tQR k) := by
  refine Asymptotics.IsBigO.of_bound 22 ?_
  filter_upwards [hgrid] with k ⟨hf, hfp_r, hfp_c, hP, htComp0, htComp, htQR⟩
  have henc0 := outOfNodeEncCost_nonneg (n := n k) (p_c := p_c k) hα hβ hγ (by omega : f k ≤ p_r k)
  have hpost0 := outOfNodePostCost_nonneg (n := n k) (p_r := p_r k) (p_c := p_c k) hα hβ hγ hf
  have hcod0 : 0 ≤ outOfNodeCodingCost α β γ (n k) (p_r k) (p_c k) (f k) (tComp k) := by
    rw [outOfNodeCodingCost_apply]; linarith
  have htQR0 : 0 ≤ tQR k := le_trans (qrLowerBound_nonneg hα hβ hγ (by omega)) htQR
  rw [Real.norm_of_nonneg hcod0, Real.norm_of_nonneg (by positivity), ← mul_assoc]
  exact thm_overhead_coding_le hα hβ hγ hf hfp_r hfp_c hP htComp htQR

/-- Asymptotic recovery overhead bound $T_{\mathrm{recov}} =
O\!\left(\frac{f}{p_c} T_{\mathrm{QR}}\right)$ along `Filter.atTop`. -/
theorem thm_overhead_recov_isBigO {α β γ : ℝ}
    {n p_r p_c f f₁ : ℕ → ℕ} {tQR : ℕ → ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    (hgrid : ∀ᶠ k in Filter.atTop,
      1 ≤ f k ∧ 2 * f k ≤ p_r k ∧ 2 * f k ≤ p_c k ∧ p_r k * p_c k ≤ n k ∧
        f₁ k ≤ f k ∧ qrLowerBound α β γ (n k) (p_r k) (p_c k) ≤ tQR k) :
    (fun k ↦ outOfNodeRecovCost α β γ (n k) (p_r k) (p_c k) (f k) (f₁ k)) =O[Filter.atTop]
      (fun k ↦ ((f k : ℝ) / (p_c k : ℝ)) * tQR k) := by
  refine Asymptotics.IsBigO.of_bound 4 ?_
  filter_upwards [hgrid] with k ⟨hf, hfp_r, hfp_c, hP, hf₁, htQR⟩
  have hrec0 := outOfNodeRecovCost_nonneg (n := n k) (p_r := p_r k) (p_c := p_c k)
    (f := f k) (f₁ := f₁ k) hα hβ hγ
  have htQR0 : 0 ≤ tQR k := le_trans (qrLowerBound_nonneg hα hβ hγ (by omega)) htQR
  rw [Real.norm_of_nonneg hrec0, Real.norm_of_nonneg (by positivity), ← mul_assoc, ← mul_div_assoc]
  exact thm_overhead_recov_le hα hβ hγ hf hfp_r hfp_c hP hf₁ htQR

/-- Asymptotic latency coding overhead bound $T^{\alpha}_{\mathrm{coding}} =
O\!\left(\frac{f}{n} T^{\alpha}_{\mathrm{QR}}\right)$ along `Filter.atTop` when $\alpha > 0$ and
$T^{\alpha}_{\mathrm{comp}} = O(1)$. -/
theorem thm_overhead_alpha_isBigO {α : ℝ}
    {n p_r p_c f : ℕ → ℕ} {tCompAlpha tQRAlpha : ℕ → ℝ}
    (hα : 0 < α)
    (htComp : tCompAlpha =O[Filter.atTop] (fun _ : ℕ ↦ (1 : ℝ)))
    (hgrid : ∀ᶠ k in Filter.atTop,
      1 ≤ f k ∧ 2 * f k ≤ p_r k ∧ 1 ≤ n k ∧
        0 ≤ tCompAlpha k ∧ 2 * α * (n k : ℝ) * Real.log (p_r k : ℝ) ≤ tQRAlpha k) :
    (fun k ↦ outOfNodeCodingAlphaCost α (n k) (p_r k) (p_c k) (f k) (tCompAlpha k))
      =O[Filter.atTop] (fun k ↦ ((f k : ℝ) / (n k : ℝ)) * tQRAlpha k) := by
  obtain ⟨C, hC_pos, hC_ev⟩ := htComp.exists_pos
  rw [Asymptotics.isBigOWith_iff] at hC_ev
  refine Asymptotics.IsBigO.of_bound (4 + C / α) ?_
  filter_upwards [hgrid, hC_ev] with k ⟨hf, hfp_r, hn, htComp0, htQRAlpha⟩ hCk
  have hc₀ : 0 ≤ C / α := div_nonneg hC_pos.le hα.le
  have htComp_le : tCompAlpha k ≤ (C / α) * α := by
    rw [Real.norm_of_nonneg htComp0, norm_one, mul_one] at hCk; rwa [div_mul_cancel₀ C hα.ne']
  have henc0 := outOfNodeEncCost_nonneg (n := n k) (p_c := p_c k) hα.le le_rfl le_rfl
    (by omega : f k ≤ p_r k)
  have hpost0 := outOfNodePostCost_nonneg (n := n k) (p_r := p_r k) (p_c := p_c k)
    hα.le le_rfl le_rfl hf
  have hcod0 : 0 ≤ outOfNodeCodingAlphaCost α (n k) (p_r k) (p_c k) (f k) (tCompAlpha k) := by
    rw [outOfNodeCodingAlphaCost_apply, outOfNodeEncAlphaCost_apply, outOfNodePostAlphaCost_apply]
    linarith
  have hlog_nn : 0 ≤ Real.log (p_r k : ℝ) := Real.log_nonneg (by norm_cast; omega)
  have htQR0 : 0 ≤ tQRAlpha k :=
    le_trans (by positivity : 0 ≤ 2 * α * (n k : ℝ) * Real.log (p_r k : ℝ)) htQRAlpha
  rw [Real.norm_of_nonneg hcod0, Real.norm_of_nonneg (by positivity), ← mul_assoc, ← mul_div_assoc]
  exact thm_overhead_alpha_le (p_c := p_c k) hα.le hc₀ hf hfp_r hn htComp_le htQRAlpha

/-! ### Concrete End-to-End PBMGS Overhead Bounds and Scaling Non-Vacuity -/

/-- Concrete total coding overhead $T_{\mathrm{coding}}$ for rectangular PBMGS when augmenting an
$n \times n$ matrix by $f (n / p_r)$ checksum rows. -/
noncomputable def pbmgsCodingOverhead (α β γ : ℝ) (n b p_r p_c f : ℕ) : ℝ :=
  outOfNodeCodingCost α β γ n p_r p_c f
    (pbmgsRectStepSum α β γ (n + f * (n / p_r)) n b p_r p_c -
      pbmgsRectStepSum α β γ n n b p_r p_c)

@[simp, grind =]
theorem pbmgsCodingOverhead_apply (α β γ : ℝ) (n b p_r p_c f : ℕ) :
    pbmgsCodingOverhead α β γ n b p_r p_c f =
      outOfNodeCodingCost α β γ n p_r p_c f
        (pbmgsRectStepSum α β γ (n + f * (n / p_r)) n b p_r p_c -
          pbmgsRectStepSum α β γ n n b p_r p_c) := by rfl

/-- Nonnegativity of `pbmgsCodingOverhead` when $1 \le f \le p_r$ and $\alpha, \beta, \gamma \ge
0$. -/
theorem pbmgsCodingOverhead_nonneg {α β γ : ℝ} {n b p_r p_c f : ℕ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hf : 1 ≤ f) (hf_le : f ≤ p_r) :
    0 ≤ pbmgsCodingOverhead α β γ n b p_r p_c f := by
  rw [pbmgsCodingOverhead_apply, outOfNodeCodingCost_apply]
  have henc := outOfNodeEncCost_nonneg (n := n) (p_c := p_c) hα hβ hγ hf_le
  have hpost := outOfNodePostCost_nonneg (n := n) (p_r := p_r) (p_c := p_c) hα hβ hγ hf
  linarith [sub_nonneg.mpr (pbmgsRectStepSum_le_of_le_rows (α := α) (m₁ := n)
    (m₂ := n + f * (n / p_r)) (n := n) (b := b) (p_r := p_r) (p_c := p_c)
    (Nat.le_add_right _ _) hβ hγ)]

/-- Concrete explicit coding overhead bound $T_{\mathrm{coding}} \le
22 \left(\frac{f}{p_r} + \frac{f}{p_c}\right) T_{\mathrm{QR}}$ directly in terms of
`pbmgsRectStepSum`, with zero uninterpreted cost functions. -/
theorem thm_overhead_pbmgsRect_coding_le {α β γ : ℝ} {n b p_r p_c f : ℕ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    (hb : 1 ≤ b) (hf : 1 ≤ f) (hfp_r : 2 * f ≤ p_r) (hfp_c : 2 * f ≤ p_c)
    (hP : p_r * p_c ≤ n) (hdvd : p_r ∣ n) (hnb : n = b * p_c) :
    pbmgsCodingOverhead α β γ n b p_r p_c f ≤
      22 * ((f : ℝ) / (p_r : ℝ) + (f : ℝ) / (p_c : ℝ)) *
        pbmgsRectStepSum α β γ n n b p_r p_c := by
  rw [pbmgsCodingOverhead_apply]
  have hn1 : 1 ≤ n := le_trans (by nlinarith : 1 ≤ p_r * p_c) hP
  have htQR := qrLowerBound_le_pbmgsRectStepSum hn1 hb (by omega : 1 ≤ p_r) (by omega : 2 ≤ p_c)
    hnb hα hβ hγ
  have htComp := lem_overhead0_comp (f := f) (by omega : 0 < p_r) (by omega : 0 < n) hdvd
    (obs_overhead2_pbmgsRect (c := f * (n / p_r)) (n := n) (b := b) (by omega : 0 < n)
      (by omega : 1 ≤ p_r) (by omega : 2 ≤ p_c) hα hβ hγ)
  exact thm_overhead_coding_le hα hβ hγ hf hfp_r hfp_c hP htComp htQR

/-- Concrete asymptotic coding overhead bound along `Filter.atTop` directly on
`pbmgsRectStepSum`. -/
theorem thm_overhead_pbmgsRect_coding_isBigO {α β γ : ℝ}
    {n b p_r p_c f : ℕ → ℕ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    (hgrid : ∀ᶠ k in Filter.atTop,
      1 ≤ b k ∧ 1 ≤ f k ∧ 2 * f k ≤ p_r k ∧ 2 * f k ≤ p_c k ∧
        p_r k * p_c k ≤ n k ∧ p_r k ∣ n k ∧ n k = b k * p_c k) :
    (fun k ↦ pbmgsCodingOverhead α β γ (n k) (b k) (p_r k) (p_c k) (f k)) =O[Filter.atTop]
      (fun k ↦ ((f k : ℝ) / (p_r k : ℝ) + (f k : ℝ) / (p_c k : ℝ)) *
        pbmgsRectStepSum α β γ (n k) (n k) (b k) (p_r k) (p_c k)) := by
  refine Asymptotics.IsBigO.of_bound 22 ?_
  filter_upwards [hgrid] with k ⟨hb, hf, hfp_r, hfp_c, hP, hdvd, hnb⟩
  have hcod0 := pbmgsCodingOverhead_nonneg (n := n k) (b := b k) (p_r := p_r k) (p_c := p_c k)
    hα hβ hγ hf (by omega)
  have hn1 : 1 ≤ n k := le_trans (by nlinarith : 1 ≤ p_r k * p_c k) hP
  have htQR0 : 0 ≤ pbmgsRectStepSum α β γ (n k) (n k) (b k) (p_r k) (p_c k) :=
    le_trans (qrLowerBound_nonneg hα hβ hγ (by omega : 1 ≤ p_r k))
      (qrLowerBound_le_pbmgsRectStepSum hn1 hb (by omega : 1 ≤ p_r k) (by omega : 2 ≤ p_c k)
        hnb hα hβ hγ)
  rw [Real.norm_of_nonneg hcod0, Real.norm_of_nonneg (by positivity), ← mul_assoc]
  exact thm_overhead_pbmgsRect_coding_le hα hβ hγ hb hf hfp_r hfp_c hP hdvd hnb

/-- Concrete asymptotic recovery overhead bound along `Filter.atTop` directly on
`pbmgsRectStepSum`. -/
theorem thm_overhead_pbmgsRect_recov_isBigO {α β γ : ℝ}
    {n b p_r p_c f f₁ : ℕ → ℕ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    (hgrid : ∀ᶠ k in Filter.atTop,
      1 ≤ b k ∧ 1 ≤ f k ∧ 2 * f k ≤ p_r k ∧ 2 * f k ≤ p_c k ∧
        p_r k * p_c k ≤ n k ∧ f₁ k ≤ f k ∧ n k = b k * p_c k) :
    (fun k ↦ outOfNodeRecovCost α β γ (n k) (p_r k) (p_c k) (f k) (f₁ k)) =O[Filter.atTop]
      (fun k ↦ ((f k : ℝ) / (p_c k : ℝ)) *
        pbmgsRectStepSum α β γ (n k) (n k) (b k) (p_r k) (p_c k)) := by
  refine thm_overhead_recov_isBigO hα hβ hγ ?_
  filter_upwards [hgrid] with k ⟨hb, hf, hfp_r, hfp_c, hP, hf₁, hnb⟩
  have hn1 : 1 ≤ n k := le_trans (by nlinarith : 1 ≤ p_r k * p_c k) hP
  exact ⟨hf, hfp_r, hfp_c, hP, hf₁,
    qrLowerBound_le_pbmgsRectStepSum hn1 hb (by omega : 1 ≤ p_r k) (by omega : 2 ≤ p_c k)
      hnb hα hβ hγ⟩

/-- Concrete asymptotic latency coding overhead bound along `Filter.atTop` directly on
`pbmgsRectStepSum` at $\beta = \gamma = 0$. -/
theorem thm_overhead_pbmgsRect_alpha_isBigO {α : ℝ}
    {n b p_r p_c f : ℕ → ℕ}
    (hα : 0 ≤ α)
    (hgrid : ∀ᶠ k in Filter.atTop,
      1 ≤ b k ∧ 1 ≤ f k ∧ 2 * f k ≤ p_r k ∧ 2 ≤ p_c k ∧ n k = b k * p_c k) :
    (fun k ↦ pbmgsCodingOverhead α 0 0 (n k) (b k) (p_r k) (p_c k) (f k)) =O[Filter.atTop]
      (fun k ↦ ((f k : ℝ) / (n k : ℝ)) *
        pbmgsRectStepSum α 0 0 (n k) (n k) (b k) (p_r k) (p_c k)) := by
  rcases eq_or_lt_of_le hα with rfl | hα_pos
  · exact Asymptotics.IsBigO.of_bound 0 (Filter.Eventually.of_forall fun _ ↦ by simp)
  · have heq : (fun k ↦ pbmgsCodingOverhead α 0 0 (n k) (b k) (p_r k) (p_c k) (f k)) =
        fun k ↦ outOfNodeCodingAlphaCost α (n k) (p_r k) (p_c k) (f k)
          (pbmgsRectStepSum α 0 0 (n k + f k * (n k / p_r k)) (n k) (b k) (p_r k) (p_c k) -
            pbmgsRectStepSum α 0 0 (n k) (n k) (b k) (p_r k) (p_c k)) := by
      ext k; rw [pbmgsCodingOverhead_apply, outOfNodeCodingCost_apply,
        outOfNodeCodingAlphaCost_apply, outOfNodeEncAlphaCost_apply, outOfNodePostAlphaCost_apply]
    rw [heq]
    refine thm_overhead_alpha_isBigO hα_pos
      (rem_no_latency1_pbmgsRect_isBigO α n (fun k ↦ f k * (n k / p_r k)) n b p_r p_c) ?_
    filter_upwards [hgrid] with k ⟨hb, hf, hfp_r, hp_c2, hnb⟩
    have hn1 : 1 ≤ n k := by rw [hnb]; nlinarith
    have ht0 : 0 ≤ pbmgsRectStepSum α 0 0 (n k + f k * (n k / p_r k))
        (n k) (b k) (p_r k) (p_c k) -
        pbmgsRectStepSum α 0 0 (n k) (n k) (b k) (p_r k) (p_c k) := by
      rw [rem_no_latency1_pbmgsRect]
    have htQR := qrLowerBound_le_pbmgsRectStepSum hn1 hb (by omega : 1 ≤ p_r k) hp_c2 hnb
      hα le_rfl le_rfl
    rw [qrLowerBound_apply] at htQR; exact ⟨hf, hfp_r, hn1, ht0, by linarith⟩

/-- Explicit growing processor-grid scaling regime: for any $\alpha, \beta, \gamma > 0$, the
sequences $p_r(k) = p_c(k) = b(k) = 4(k + 1)$, $n(k) = 16(k + 1)^2$, $f(k) = f_1(k) = 1$ jointly
satisfy all hypotheses of the concrete PBMGS coding, recovery, and latency asymptotic theorems for
every $k \in \mathbb{N}$, have strictly positive baseline QR step sum, satisfy all three asymptotic
bounds, and achieve vanishing relative overhead $\frac{f(k)}{p_r(k)} + \frac{f(k)}{p_c(k)} \to 0$
along `Filter.atTop`. -/
theorem exists_scaling_overhead_regime {α β γ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) :
    ∃ (n b p_r p_c f f₁ : ℕ → ℕ),
      (∀ k, p_r k = 4 * (k + 1) ∧ p_c k = 4 * (k + 1) ∧ b k = 4 * (k + 1) ∧
        n k = 16 * (k + 1) ^ 2 ∧ f k = 1 ∧ f₁ k = 1) ∧
      (∀ k, 1 ≤ b k ∧ 1 ≤ f k ∧ 2 * f k ≤ p_r k ∧ 2 * f k ≤ p_c k ∧ 2 ≤ p_c k ∧
        p_r k * p_c k ≤ n k ∧ p_r k ∣ n k ∧ f₁ k ≤ f k ∧ n k = b k * p_c k) ∧
      (∀ k, 0 < pbmgsRectStepSum α β γ (n k) (n k) (b k) (p_r k) (p_c k)) ∧
      ((fun k ↦ pbmgsCodingOverhead α β γ (n k) (b k) (p_r k) (p_c k) (f k)) =O[Filter.atTop]
        (fun k ↦ ((f k : ℝ) / (p_r k : ℝ) + (f k : ℝ) / (p_c k : ℝ)) *
          pbmgsRectStepSum α β γ (n k) (n k) (b k) (p_r k) (p_c k))) ∧
      ((fun k ↦ outOfNodeRecovCost α β γ (n k) (p_r k) (p_c k) (f k) (f₁ k)) =O[Filter.atTop]
        (fun k ↦ ((f k : ℝ) / (p_c k : ℝ)) *
          pbmgsRectStepSum α β γ (n k) (n k) (b k) (p_r k) (p_c k))) ∧
      ((fun k ↦ pbmgsCodingOverhead α 0 0 (n k) (b k) (p_r k) (p_c k) (f k)) =O[Filter.atTop]
        (fun k ↦ ((f k : ℝ) / (n k : ℝ)) *
          pbmgsRectStepSum α 0 0 (n k) (n k) (b k) (p_r k) (p_c k))) ∧
      Filter.Tendsto (fun k ↦ (f k : ℝ) / (p_r k : ℝ) + (f k : ℝ) / (p_c k : ℝ))
        Filter.atTop (nhds 0) := by
  let p_r : ℕ → ℕ := fun k ↦ 4 * (k + 1)
  let p_c : ℕ → ℕ := fun k ↦ 4 * (k + 1)
  let b : ℕ → ℕ := fun k ↦ 4 * (k + 1)
  let n : ℕ → ℕ := fun k ↦ 16 * (k + 1) ^ 2
  let f : ℕ → ℕ := fun _ ↦ 1
  let f₁ : ℕ → ℕ := fun _ ↦ 1
  have hhyps : ∀ k, 1 ≤ b k ∧ 1 ≤ f k ∧ 2 * f k ≤ p_r k ∧ 2 * f k ≤ p_c k ∧ 2 ≤ p_c k ∧
      p_r k * p_c k ≤ n k ∧ p_r k ∣ n k ∧ f₁ k ≤ f k ∧ n k = b k * p_c k := fun k ↦
    ⟨by dsimp [b]; omega, le_rfl, by dsimp [f, p_r]; omega, by dsimp [f, p_c]; omega,
      by dsimp [p_c]; omega, by dsimp [p_r, p_c, n]; nlinarith,
      ⟨4 * (k + 1), by dsimp [p_r, n]; ring⟩, le_rfl, by dsimp [n, b, p_c]; ring⟩
  have hpos : ∀ k, 0 < pbmgsRectStepSum α β γ (n k) (n k) (b k) (p_r k) (p_c k) := fun k ↦ by
    obtain ⟨hb, _, hfp_r, _, hp_c2, hP, _, _, hnb⟩ := hhyps k
    have hp_r2 : 2 ≤ p_r k := by dsimp [p_r]; omega
    have hn1 : 1 ≤ n k := le_trans (by nlinarith : 1 ≤ p_r k * p_c k) hP
    have hqr_le := qrLowerBound_le_pbmgsRectStepSum hn1 hb (by omega : 1 ≤ p_r k) hp_c2 hnb
      hα.le hβ.le hγ.le
    have hlog_pos : 0 < Real.log (p_r k : ℝ) :=
      Real.log_pos (by have : (2 : ℝ) ≤ (p_r k : ℝ) := Nat.ofNat_le_cast.mpr hp_r2; linarith)
    have hn_pos : (0 : ℝ) < (n k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hpc_pos : (0 : ℝ) < (p_c k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hP_pos : (0 : ℝ) < ((p_r k * p_c k : ℕ) : ℝ) := Nat.cast_pos.mpr (by nlinarith)
    have hqr_pos : 0 < qrLowerBound α β γ (n k) (p_r k) (p_c k) := by
      rw [qrLowerBound_apply]; positivity
    exact lt_of_lt_of_le hqr_pos hqr_le
  have hcod_O := thm_overhead_pbmgsRect_coding_isBigO (n := n) (b := b) (p_r := p_r) (p_c := p_c)
    (f := f) hα.le hβ.le hγ.le (Filter.Eventually.of_forall fun k ↦ by
      obtain ⟨hb, hf, hfp_r, hfp_c, _, hP, hdvd, _, hnb⟩ := hhyps k
      exact ⟨hb, hf, hfp_r, hfp_c, hP, hdvd, hnb⟩)
  have hrec_O := thm_overhead_pbmgsRect_recov_isBigO (n := n) (b := b) (p_r := p_r) (p_c := p_c)
    (f := f) (f₁ := f₁) hα.le hβ.le hγ.le (Filter.Eventually.of_forall fun k ↦ by
      obtain ⟨hb, hf, hfp_r, hfp_c, _, hP, _, hf₁, hnb⟩ := hhyps k
      exact ⟨hb, hf, hfp_r, hfp_c, hP, hf₁, hnb⟩)
  have halpha_O := thm_overhead_pbmgsRect_alpha_isBigO (n := n) (b := b) (p_r := p_r) (p_c := p_c)
    (f := f) hα.le (Filter.Eventually.of_forall fun k ↦ by
      obtain ⟨hb, hf, hfp_r, _, hp_c2, _, _, _, hnb⟩ := hhyps k
      exact ⟨hb, hf, hfp_r, hp_c2, hnb⟩)
  have htend : Filter.Tendsto (fun k ↦ (f k : ℝ) / (p_r k : ℝ) + (f k : ℝ) / (p_c k : ℝ))
      Filter.atTop (nhds 0) := by
    have hfun : (fun k ↦ (f k : ℝ) / (p_r k : ℝ) + (f k : ℝ) / (p_c k : ℝ)) =
        fun k : ℕ ↦ (1 / 2 : ℝ) * (1 / ((k : ℝ) + 1)) := by
      ext k; dsimp [f, p_r, p_c]; push_cast
      have hk : (k : ℝ) + 1 ≠ 0 := by positivity
      field_simp; ring
    rw [hfun]
    have hlim := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (1 / 2 : ℝ)
    rwa [mul_zero] at hlim
  exact ⟨n, b, p_r, p_c, f, f₁, fun _ ↦ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩,
    hhyps, hpos, hcod_O, hrec_O, halpha_O, htend⟩

end Papers.arxiv_2311_11943
