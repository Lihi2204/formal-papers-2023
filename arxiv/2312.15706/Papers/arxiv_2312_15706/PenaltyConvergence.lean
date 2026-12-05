module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Kanzow, Felix Weiß, "An Exact
   Penalty Approach for General $ \ell_0 $-Sparse Optimization Problems", arXiv:2312.15706,
   https://arxiv.org/abs/2312.15706. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_15706.PenaltyAlgorithm

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Local Exactness, Second-Order Exactness, and Convergence of the Penalty Algorithm

Formalization of the remaining results in Section 6 (`\label{Sec:Algorithm}`, Sections 6.3--6.4)
of Christian Kanzow and Felix Weiß, *An Exact Penalty Approach for General $\ell_0$-Sparse
Optimization Problems* (`arXiv:2312.15706`, `main_penalty.tex`):

1. **Local exactness under SP-MFCQ**:
   `SparseProgram.eventually_spCpNLP_isKKTPoint_of_penalizedNLP_of_hasSPMFCQ`.
2. **Second-order exactness from `Pen(α)` to `(SPO)` (L2506)**:
   `SparseProgram.hasSPSOSC_of_penalizedNLP_nlpHasSOSCAt`.
3. **Asymptotic feasibility and AS-stationarity convergence (Section 6.4)**:
   - `SparseProgram.IsPenaltyAlgSequence.isFeasible_of_tendsto_subseq`.
   - `\label{Thm:Feasibility}`: `SparseProgram.exists_subseq_tendsto_compl_zero_of_penaltyAlg` and
     `SparseProgram.exists_subseq_mem_spoCpFeasible_of_penaltyAlg`.
   - `\label{thm:AS-stat-conv}`: `SparseProgram.isASStationary_of_penaltyAlg_of_tendsto_mul`,
     `SparseProgram.tendsto_mul_alpha_zero_of_penaltyAlg_of_tendsto_eps_mul_alpha`, and
     `SparseProgram.tendsto_mul_alpha_zero_of_penaltyAlg_of_tendsto_eps_mul_alpha'`.
   - Erratum 3 witness (`\label{thm:AS-stat-conv}`(b)):
     `SparseProgram.exists_penaltyAlg_asStat_conv_full_seq_false`.

## Formalization Notes

- `\label{thm:AS-stat-conv}`(b) (L2615): states `y_i^{k+1} α_k → 0` for the full sequence when
  `ε_k α_k → 0` and `x^{k+1} →_K x*`; the proof establishes `y_i^{k+1} α_k →_K 0` along the
  convergent subsequence `K`, whereas the full sequence need not converge to `0` when another
  subsequence approaches a distinct point with `x_i = 0`
  (`exists_penaltyAlg_asStat_conv_full_seq_false`).
-/

@[expose] public section

open Filter Set
open scoped Topology BigOperators Gradient InnerProductSpace ContDiff

namespace Papers.arxiv_2312_15706

section PenalizedConvHelpers

variable {n : ℕ}

private lemma fderiv_comp_fst_apply'' {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (φ : E → ℝ) (x : E) (y : F) (dx : E) (dy : F) :
    fderiv ℝ (fun z : E × F ↦ φ z.1) (x, y) (dx, dy) = fderiv ℝ φ x dx := by
  by_cases hφ : DifferentiableAt ℝ φ x
  · exact DFunLike.congr_fun
      ((hφ.hasFDerivAt.comp (x, y) (ContinuousLinearMap.fst ℝ E F).hasFDerivAt).fderiv) (dx, dy)
  · have hnd : ¬ DifferentiableAt ℝ (fun z : E × F ↦ φ z.1) (x, y) := fun h ↦ hφ <| by
      have hc := h.comp (x := x) ((differentiableAt_id (𝕜 := ℝ) (E := E)).prodMk
        (differentiableAt_const (𝕜 := ℝ) y))
      exact hc
    rw [fderiv_zero_of_not_differentiableAt hnd, fderiv_zero_of_not_differentiableAt hφ]; simp

private lemma fderiv_comp_snd_apply'' {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (ψ : F → ℝ) (x : E) (y : F) (dx : E) (dy : F) :
    fderiv ℝ (fun z : E × F ↦ ψ z.2) (x, y) (dx, dy) = fderiv ℝ ψ y dy := by
  by_cases hψ : DifferentiableAt ℝ ψ y
  · exact DFunLike.congr_fun
      ((hψ.hasFDerivAt.comp (x, y) (ContinuousLinearMap.snd ℝ E F).hasFDerivAt).fderiv) (dx, dy)
  · have hnd : ¬ DifferentiableAt ℝ (fun z : E × F ↦ ψ z.2) (x, y) := fun h ↦ hψ <| by
      have hc := h.comp y ((differentiableAt_const (𝕜 := ℝ) x).prodMk
        (differentiableAt_id (𝕜 := ℝ) (E := F)))
      exact hc
    rw [fderiv_zero_of_not_differentiableAt hnd, fderiv_zero_of_not_differentiableAt hψ]; simp

private lemma fderiv_apply_eq_inner_grad' (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (x d : EuclideanSpace ℝ (Fin n)) : fderiv ℝ φ x d = ⟪∇ φ x, d⟫_ℝ := by
  rw [← toDual_gradient, InnerProductSpace.toDual_apply_apply]

private lemma fderiv_neg_fun'' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : E → ℝ) (x : E) : fderiv ℝ (fun z ↦ -φ z) x = -fderiv ℝ φ x := by
  by_cases hφ : DifferentiableAt ℝ φ x
  · exact hφ.hasFDerivAt.neg.fderiv
  · have hneg : ¬ DifferentiableAt ℝ (fun z ↦ -φ z) x := fun h ↦ hφ (by simpa using h.neg)
    rw [fderiv_zero_of_not_differentiableAt hneg, fderiv_zero_of_not_differentiableAt hφ, neg_zero]

private lemma fderiv_coord_proj'' (k : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fun z : EuclideanSpace ℝ (Fin n) ↦ z k) x = EuclideanSpace.proj (𝕜 := ℝ) k :=
  ((EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt (x := x)).fderiv

private lemma sum_single_coord_apply' (ν : Fin n → ℝ) (k : Fin n) :
    (∑ j : Fin n, ν j • EuclideanSpace.single j (1 : ℝ)) k = ν k := by
  simp [Pi.single_apply]

private lemma continuousAt_grad_of_contDiffAt {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hφ : ContDiffAt ℝ 1 φ x) :
    ContinuousAt (∇ φ) x := by
  have heq : ∇ φ = fun z ↦ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm
      (fderiv ℝ φ z) := funext fun z ↦ by
    apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).injective
    simp [toDual_gradient]
  rw [heq]
  exact ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.continuousAt).comp
    (hφ.continuousAt_fderiv one_ne_zero)

end PenalizedConvHelpers

namespace SparseProgram

/-! ### 1. Local Exactness of `Pen(α)` under SP-MFCQ -/

section LocalExactness

variable {n m p : ℕ}

private lemma bounded_multipliers_of_hasSPMFCQ_seq {P : SparseProgram n m p}
    {xStar : EuclideanSpace ℝ (Fin n)} (hmfcq : P.HasSPMFCQ xStar)
    (hIneqGrad : ∀ i, ContinuousAt (∇ (P.ineqCon i)) xStar)
    (hEqGrad : ∀ j, ContinuousAt (∇ (P.eqCon j)) xStar)
    {xSeq : ℕ → EuclideanSpace ℝ (Fin n)} (hx_tend : Tendsto xSeq atTop (𝓝 xStar))
    (lamSeq : ℕ → Fin m → ℝ) (μSeq : ℕ → Fin p → ℝ) (γSeq : ℕ → Fin n → ℝ)
    (hlam_nn : ∀ k i, 0 ≤ lamSeq k i)
    (hlam_inact : ∀ᶠ k in atTop, ∀ i, i ∉ P.activeIneq xStar → lamSeq k i = 0)
    (hγ_nz : ∀ᶠ k in atTop, ∀ i, xStar i ≠ 0 → γSeq k i = 0)
    (hstat : ∀ᶠ k in atTop,
      ∇ P.obj (xSeq k) +
        (∑ i : Fin m, lamSeq k i • ∇ (P.ineqCon i) (xSeq k)) +
        (∑ j : Fin p, μSeq k j • ∇ (P.eqCon j) (xSeq k)) +
        (∑ i : Fin n, γSeq k i • EuclideanSpace.single i (1 : ℝ)) = 0)
    (hobjGrad : ContinuousAt (∇ P.obj) xStar) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ k in atTop, ‖lamSeq k‖ ≤ B ∧ ‖μSeq k‖ ≤ B := by
  classical
  let Q := (Fin m → ℝ) × (Fin p → ℝ) × (Fin n → ℝ)
  let q : ℕ → Q := fun k ↦ (lamSeq k, μSeq k, γSeq k)
  by_contra hunb
  have hfreq : ∀ B : ℝ, ∀ N : ℕ, ∃ k ≥ N, B ≤ ‖q k‖ := fun B N ↦ by
    by_contra hno; push Not at hno
    let B₀ := max (max B 0) (Finset.sup' (Finset.range (N + 1))
      ⟨0, Finset.mem_range.2 (Nat.succ_pos N)⟩ fun k ↦ ‖q k‖)
    apply hunb
    refine ⟨B₀, le_trans (le_max_right _ _) (le_max_left _ _), Eventually.of_forall fun k ↦ ?_⟩
    have hq_le : ‖q k‖ ≤ B₀ := by
      by_cases hkN : k < N
      · exact (Finset.le_sup' (fun r ↦ ‖q r‖)
          (Finset.mem_range.2 (Nat.lt_succ_of_lt hkN))).trans (le_max_right _ _)
      · exact ((hno k (not_lt.1 hkN)).le.trans (le_max_left _ _)).trans (le_max_left _ _)
    exact ⟨(norm_fst_le (q k)).trans hq_le,
      ((norm_fst_le (q k).2).trans (norm_snd_le (q k))).trans hq_le⟩
  let pick : ℕ → ℕ := Nat.rec (Classical.choose (hfreq 1 0))
    fun r prev ↦ Classical.choose (hfreq ((r : ℝ) + 2) (prev + 1))
  have hpick_mono : StrictMono pick := strictMono_nat_of_lt_succ fun r ↦
    Nat.lt_of_succ_le (Classical.choose_spec (hfreq ((r : ℝ) + 2) (pick r + 1))).1
  have hpick_ge : ∀ r : ℕ, (r : ℝ) + 1 ≤ ‖q (pick r)‖ := fun r ↦ by
    cases r with
    | zero => simpa [pick] using (Classical.choose_spec (hfreq 1 0)).2
    | succ r =>
      have hs := (Classical.choose_spec (hfreq ((r : ℝ) + 2) (pick r + 1))).2
      change (r : ℝ) + 2 ≤ _ at hs; push_cast; linarith
  have hnorm_pos : ∀ r, 0 < ‖q (pick r)‖ := fun r ↦ by linarith [hpick_ge r]
  let u : ℕ → Q := fun r ↦ (‖q (pick r)‖)⁻¹ • q (pick r)
  have hu_sphere : ∀ r, u r ∈ Metric.sphere (0 : Q) 1 := fun r ↦ by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (hnorm_pos r).ne']
  obtain ⟨u₀, hu₀_mem, φ, hφ_mono, hu_tend⟩ :=
    (isCompact_sphere (0 : Q) 1).tendsto_subseq hu_sphere
  let idx : ℕ → ℕ := fun r ↦ pick (φ r)
  have hidx_tend : Tendsto idx atTop atTop := (hpick_mono.comp hφ_mono).tendsto_atTop
  have hinv_tend : Tendsto (fun r ↦ (‖q (idx r)‖)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_mono (fun r ↦ hpick_ge (φ r))
      ((tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop).atTop_add
        (tendsto_const_nhds (x := (1 : ℝ)))))
  have hx_sub : Tendsto (fun r ↦ xSeq (idx r)) atTop (𝓝 xStar) := hx_tend.comp hidx_tend
  have hstat_sub : ∀ᶠ r in atTop,
      ∇ P.obj (xSeq (idx r)) +
        (∑ i : Fin m, lamSeq (idx r) i • ∇ (P.ineqCon i) (xSeq (idx r))) +
        (∑ j : Fin p, μSeq (idx r) j • ∇ (P.eqCon j) (xSeq (idx r))) +
        (∑ i : Fin n, γSeq (idx r) i • EuclideanSpace.single i (1 : ℝ)) = 0 :=
    hidx_tend.eventually hstat
  have hu1 : ∀ r i, (u (φ r)).1 i = (‖q (idx r)‖)⁻¹ * lamSeq (idx r) i := fun _ _ ↦ rfl
  have hu2 : ∀ r j, (u (φ r)).2.1 j = (‖q (idx r)‖)⁻¹ * μSeq (idx r) j := fun _ _ ↦ rfl
  have hu3 : ∀ r i, (u (φ r)).2.2 i = (‖q (idx r)‖)⁻¹ * γSeq (idx r) i := fun _ _ ↦ rfl
  have hscaled_zero : Tendsto (fun r ↦
      (‖q (idx r)‖)⁻¹ • ∇ P.obj (xSeq (idx r)) +
      (∑ i : Fin m, (u (φ r)).1 i • ∇ (P.ineqCon i) (xSeq (idx r))) +
      (∑ j : Fin p, (u (φ r)).2.1 j • ∇ (P.eqCon j) (xSeq (idx r))) +
      (∑ i : Fin n, (u (φ r)).2.2 i • EuclideanSpace.single i (1 : ℝ))) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' (hstat_sub.mono fun r hr ↦ ?_)
    have hsmul := congr_arg (fun v : EuclideanSpace ℝ (Fin n) ↦ (‖q (idx r)‖)⁻¹ • v) hr
    rw [smul_zero] at hsmul
    simp_rw [hu1, hu2, hu3, mul_smul, ← Finset.smul_sum, ← smul_add]
    exact hsmul.symm
  have hT1 : Tendsto (fun r ↦ (‖q (idx r)‖)⁻¹ • ∇ P.obj (xSeq (idx r))) atTop (𝓝 0) := by
    simpa using hinv_tend.smul (hobjGrad.tendsto.comp hx_sub)
  have hT2 : Tendsto (fun r ↦ ∑ i : Fin m, (u (φ r)).1 i • ∇ (P.ineqCon i) (xSeq (idx r)))
      atTop (𝓝 (∑ i : Fin m, u₀.1 i • ∇ (P.ineqCon i) xStar)) :=
    tendsto_finsetSum _ fun i _ ↦ (((continuous_apply i).comp continuous_fst).tendsto u₀ |>.comp
      hu_tend).smul ((hIneqGrad i).tendsto.comp hx_sub)
  have hT3 : Tendsto (fun r ↦ ∑ j : Fin p, (u (φ r)).2.1 j • ∇ (P.eqCon j) (xSeq (idx r)))
      atTop (𝓝 (∑ j : Fin p, u₀.2.1 j • ∇ (P.eqCon j) xStar)) :=
    tendsto_finsetSum _ fun j _ ↦ (((continuous_apply j).comp (continuous_fst.comp
      continuous_snd)).tendsto u₀ |>.comp hu_tend).smul ((hEqGrad j).tendsto.comp hx_sub)
  have hT4 : Tendsto
      (fun r ↦ ∑ i : Fin n, (u (φ r)).2.2 i • EuclideanSpace.single i (1 : ℝ))
      atTop (𝓝 (∑ i : Fin n, u₀.2.2 i • EuclideanSpace.single i (1 : ℝ))) :=
    tendsto_finsetSum _ fun i _ ↦ (((continuous_apply i).comp (continuous_snd.comp
      continuous_snd)).tendsto u₀ |>.comp hu_tend).smul tendsto_const_nhds
  have hsum_zero := tendsto_nhds_unique (((hT1.add hT2).add hT3).add hT4) hscaled_zero
  rw [zero_add] at hsum_zero
  have hu₀_inact : ∀ i : Fin m, i ∉ P.activeIneq xStar → u₀.1 i = 0 := fun i hi ↦ by
    have ht : Tendsto (fun r ↦ (u (φ r)).1 i) atTop (𝓝 (u₀.1 i)) :=
      ((continuous_apply i).comp continuous_fst).tendsto u₀ |>.comp hu_tend
    have hz : Tendsto (fun r ↦ (u (φ r)).1 i) atTop (𝓝 0) :=
      tendsto_const_nhds.congr' ((hidx_tend.eventually hlam_inact).mono fun r hr ↦ by
        simp [hu1, hr i hi])
    exact tendsto_nhds_unique ht hz
  have hu₀_nz : ∀ i : Fin n, xStar i ≠ 0 → u₀.2.2 i = 0 := fun i hi ↦ by
    have ht : Tendsto (fun r ↦ (u (φ r)).2.2 i) atTop (𝓝 (u₀.2.2 i)) :=
      ((continuous_apply i).comp (continuous_snd.comp continuous_snd)).tendsto u₀ |>.comp hu_tend
    have hz : Tendsto (fun r ↦ (u (φ r)).2.2 i) atTop (𝓝 0) :=
      tendsto_const_nhds.congr' ((hidx_tend.eventually hγ_nz).mono fun r hr ↦ by
        simp [hu3, hr i hi])
    exact tendsto_nhds_unique ht hz
  let A := {i : Fin m // i ∈ P.activeIneq xStar}
  let K := {k : Fin n // xStar k = 0}
  have hsum_act : (∑ i : Fin m, u₀.1 i • ∇ (P.ineqCon i) xStar) =
      ∑ i : A, u₀.1 i.1 • ∇ (P.ineqCon i.1) xStar := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun i : Fin m ↦ i ∈ P.activeIneq xStar)]
    have h0 : ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ ¬ i ∈ P.activeIneq xStar),
        u₀.1 i • ∇ (P.ineqCon i) xStar = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by rw [hu₀_inact i (Finset.mem_filter.1 hi).2, zero_smul]
    rw [h0, add_zero,
      Finset.sum_subtype (Finset.univ.filter (fun i : Fin m ↦ i ∈ P.activeIneq xStar))
        (p := fun i : Fin m ↦ i ∈ P.activeIneq xStar) (fun _ ↦ by simp)]
  have hsum_zero_idx : (∑ i : Fin n, u₀.2.2 i • EuclideanSpace.single i (1 : ℝ)) =
      ∑ k : K, u₀.2.2 k.1 • EuclideanSpace.single k.1 (1 : ℝ) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n ↦ xStar i = 0)]
    have h0 : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬ xStar i = 0),
        u₀.2.2 i • EuclideanSpace.single i (1 : ℝ) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by rw [hu₀_nz i (Finset.mem_filter.1 hi).2, zero_smul]
    rw [h0, add_zero, Finset.sum_subtype (Finset.univ.filter (fun i : Fin n ↦ xStar i = 0))
      (p := fun i : Fin n ↦ xStar i = 0) (fun _ ↦ by simp)]
  have hdep : Optimization.IsPosLinearDependent
      (Sum.elim (fun j : Fin p ↦ ∇ (P.eqCon j) xStar)
        (fun k : K ↦ EuclideanSpace.single k.1 (1 : ℝ)))
      (fun i : A ↦ ∇ (P.ineqCon i.1) xStar) := by
    refine (Optimization.isPosLinearDependent_iff _ _).2
      ⟨Sum.elim u₀.2.1 (fun k : K ↦ u₀.2.2 k.1), fun i : A ↦ u₀.1 i.1, fun i ↦ ge_of_tendsto
        (((continuous_apply i.1).comp continuous_fst).tendsto u₀ |>.comp hu_tend)
        (Eventually.of_forall fun r ↦ mul_nonneg (inv_nonneg.2 (hnorm_pos (φ r)).le)
          (hlam_nn (idx r) i.1)), ?_, ?_⟩
    · by_contra hboth; push Not at hboth
      have hu_eq : u₀ = 0 := by
        ext1
        · ext i
          by_cases hi : i ∈ P.activeIneq xStar
          · exact congr_fun hboth.2 ⟨i, hi⟩
          · exact hu₀_inact i hi
        · ext1
          · exact funext fun j ↦ congr_fun hboth.1 (Sum.inl j)
          · ext i
            by_cases hi : xStar i = 0
            · exact congr_fun hboth.1 (Sum.inr ⟨i, hi⟩)
            · exact hu₀_nz i hi
      rw [Metric.mem_sphere, dist_zero_right, hu_eq, norm_zero] at hu₀_mem
      norm_num at hu₀_mem
    · rw [Fintype.sum_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr]
      rw [← hsum_act, ← hsum_zero_idx, ← hsum_zero]; abel
  exact ((P.hasSPMFCQ_iff xStar).1 hmfcq) hdep

/-- **Local exactness of `Pen(α)` under SP-MFCQ**: if `(xStar, yStar)`
is a KKT point of `(SPOcp)` (`spCpNLP`) such that `P.HasSPMFCQ xStar` holds, with $C^1$ data
around `xStar` and $C^1$ penalty components, then there exist `αStar > 0` and a neighborhood `U`
of `(xStar, yStar)` such that for every `α ≥ αStar`, every KKT point of `P.penalizedNLP pen α`
in `U` is a KKT point of both `spCpNLP` and `spCpScalarNLP`. -/
theorem eventually_spCpNLP_isKKTPoint_of_penalizedNLP_of_hasSPMFCQ (P : SparseProgram n m p)
    {ρ : ℝ} {pen : Fin n → ℝ → ℝ} {s : Fin n → ℝ}
    (hpen : IsSparsePenaltyFamily ρ pen s) (hpen1 : ∀ k, ContDiff ℝ 1 (pen k))
    {xStar yStar : EuclideanSpace ℝ (Fin n)}
    {μCp : Fin p ⊕ Fin n → ℝ} {lamCp : Fin m ⊕ Fin n ⊕ Fin n → ℝ}
    (hf : ContDiffAt ℝ 1 P.obj xStar)
    (hIneq : ∀ i, ContDiffAt ℝ 1 (P.ineqCon i) xStar)
    (hEq : ∀ j, ContDiffAt ℝ 1 (P.eqCon j) xStar)
    (hkkt : (P.spCpNLP pen).IsKKTPoint (xStar, yStar) μCp lamCp)
    (hmfcq : P.HasSPMFCQ xStar) :
    ∃ αStar > 0, ∃ U ∈ 𝓝 (xStar, yStar), ∀ α ≥ αStar, ∀ z ∈ U,
      (∃ μP lamP, (P.penalizedNLP pen α).IsKKTPoint z μP lamP) →
        (∃ μC lamC, (P.spCpNLP pen).IsKKTPoint z μC lamC) ∧
        (∃ μS lamS, (P.spCpScalarNLP pen).IsKKTPoint z μS lamS) := by
  classical
  have hdiff_pen : ∀ k, Differentiable ℝ (pen k) := fun k ↦ (hpen1 k).differentiable (by decide)
  have hgrad_pen_cont : ∀ k, Continuous (deriv (pen k)) := fun k ↦
    (hpen1 k).continuous_deriv le_rfl
  have hf1 := hf.differentiableAt (by norm_num)
  have hxStar_feas : P.IsFeasible xStar := ((P.isFeasible_spCpNLP_iff pen _).1 hkkt.1).1
  have hy_eq : yStar = canonicalY s xStar :=
    P.snd_eq_canonicalY_of_spCpNLP_isKKTPoint hpen hdiff_pen hf1 hkkt
  subst hy_eq
  by_contra hnot; push Not at hnot
  have hseq : ∀ k : ℕ, ∃ (α : ℝ) (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
      (μP : Fin p → ℝ) (lamP : Fin m ⊕ Fin n ⊕ Fin n → ℝ),
      ((k : ℝ) + 1 ≤ α) ∧ dist z (xStar, canonicalY s xStar) < 1 / ((k : ℝ) + 1) ∧
      (P.penalizedNLP pen α).IsKKTPoint z μP lamP ∧
      ¬ ((∃ μC lamC, (P.spCpNLP pen).IsKKTPoint z μC lamC) ∧
        (∃ μS lamS, (P.spCpScalarNLP pen).IsKKTPoint z μS lamS)) := fun k ↦ by
    obtain ⟨α, hα, z, hz_ball, ⟨μP, lamP, hkkt_z⟩, hnot_cp⟩ :=
      hnot ((k : ℝ) + 1) (by positivity) (Metric.ball (xStar, canonicalY s xStar)
        (1 / ((k : ℝ) + 1))) (Metric.ball_mem_nhds _ (by positivity))
    exact ⟨α, z, μP, lamP, hα, Metric.mem_ball.1 hz_ball, hkkt_z,
      fun ⟨h1, μS, lamS, h2⟩ ↦ hnot_cp h1 μS lamS h2⟩
  choose αSeq zSeq μPSeq lamPSeq hαSeq hdist hpenKKT hnotCp using hseq
  let xSeq : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦ (zSeq k).1
  let ySeq : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦ (zSeq k).2
  have hz_tend : Tendsto zSeq atTop (𝓝 (xStar, canonicalY s xStar)) :=
    tendsto_iff_dist_tendsto_zero.2 <| squeeze_zero (fun _ ↦ dist_nonneg)
      (fun k ↦ (hdist k).le) tendsto_one_div_add_atTop_nhds_zero_nat
  have hx_tend : Tendsto xSeq atTop (𝓝 xStar) := continuous_fst.continuousAt.tendsto.comp hz_tend
  have hy_tend : Tendsto ySeq atTop (𝓝 (canonicalY s xStar)) :=
    continuous_snd.continuousAt.tendsto.comp hz_tend
  have hα_tend : Tendsto αSeq atTop atTop :=
    tendsto_atTop_mono hαSeq (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  let lamSeq : ℕ → Fin m → ℝ := fun k i ↦ lamPSeq k (Sum.inl i)
  let μSeq : ℕ → Fin p → ℝ := fun k j ↦ -μPSeq k j
  let νxSeq : ℕ → Fin n → ℝ := fun k i ↦ lamPSeq k (Sum.inr (Sum.inl i))
  let νySeq : ℕ → Fin n → ℝ := fun k i ↦ lamPSeq k (Sum.inr (Sum.inr i))
  have hf_ev : ∀ᶠ k in atTop, DifferentiableAt ℝ P.obj (xSeq k) :=
    hx_tend.eventually ((hf.eventually (by norm_num)).mono fun _ h ↦ h.differentiableAt one_ne_zero)
  have hKKT_ev : ∀ᶠ k in atTop,
      P.IsFeasible (xSeq k) ∧ (∀ i, 0 ≤ ySeq k i) ∧
      (∀ i, 0 ≤ lamSeq k i) ∧ (∀ i, 0 ≤ νxSeq k i) ∧ (∀ i, 0 ≤ νySeq k i) ∧
      (∀ i, lamSeq k i * P.ineqCon i (xSeq k) = 0) ∧
      (∀ i, νxSeq k i * xSeq k i = 0) ∧ (∀ i, νySeq k i * ySeq k i = 0) ∧
      (∇ P.obj (xSeq k) + (∑ i, lamSeq k i • ∇ (P.ineqCon i) (xSeq k)) +
        (∑ j, μSeq k j • ∇ (P.eqCon j) (xSeq k)) + αSeq k • ySeq k -
        (∑ i, νxSeq k i • EuclideanSpace.single i (1 : ℝ)) = 0) ∧
      (∇ (penaltyFun pen) (ySeq k) + αSeq k • xSeq k -
        (∑ i, νySeq k i • EuclideanSpace.single i (1 : ℝ)) = 0) := by
    filter_upwards [hf_ev] with k hfk
    have hk := hpenKKT k
    rw [show μPSeq k = -μSeq k from funext fun j ↦ by simp [μSeq],
      show lamPSeq k = Sum.elim (lamSeq k) (Sum.elim (νxSeq k) (νySeq k)) by
        ext (i | (r | r)) <;> rfl] at hk
    exact (P.isKKTPoint_penalizedNLP_iff (αSeq k) (μSeq k) (lamSeq k) (νxSeq k) (νySeq k)
      hfk (fun r ↦ (hdiff_pen r) _)).1 hk
  have hinact_zero : ∀ᶠ k in atTop, ∀ i : Fin m, i ∉ P.activeIneq xStar → lamSeq k i = 0 := by
    have hlt_ev : ∀ᶠ k in atTop, ∀ i : Fin m, i ∉ P.activeIneq xStar → P.ineqCon i (xSeq k) < 0 :=
      Filter.eventually_all.2 fun i ↦ by
        by_cases hi : i ∈ P.activeIneq xStar
        · exact Eventually.of_forall fun _ h ↦ absurd hi h
        · have hneg : P.ineqCon i xStar < 0 := lt_of_le_of_ne (hxStar_feas.ineqCon_nonpos i) hi
          exact (((hIneq i).continuousAt.tendsto.comp hx_tend).eventually
            (Iio_mem_nhds hneg)).mono fun _ h _ ↦ h
    filter_upwards [hKKT_ev, hlt_ev] with k hkkt_k hlt_k i hi
    exact (mul_eq_zero.1 (hkkt_k.2.2.2.2.2.1 i)).resolve_right (hlt_k i hi).ne
  have hy_zero_ev : ∀ᶠ k in atTop, ∀ i : Fin n, xStar i ≠ 0 → ySeq k i = 0 :=
    Filter.eventually_all.2 fun i ↦ by
      by_cases hxi : xStar i = 0
      · exact Eventually.of_forall fun _ h ↦ absurd hxi h
      · have hxi_pos : 0 < xStar i := lt_of_le_of_ne (hxStar_feas.coord_nonneg i) (Ne.symm hxi)
        have hx_coord : Tendsto (fun k ↦ xSeq k i) atTop (𝓝 (xStar i)) :=
          ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.tendsto xStar).comp hx_tend
        have hy_coord : Tendsto (fun k ↦ ySeq k i) atTop (𝓝 0) := by
          have hc := ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.tendsto
            (canonicalY s xStar)).comp hy_tend
          simpa [Function.comp_def, canonicalY_apply_of_ne_zero s hxi] using hc
        have hd_tend : Tendsto (fun k ↦ deriv (pen i) (ySeq k i)) atTop (𝓝 (deriv (pen i) 0)) :=
          ((hgrad_pen_cont i).tendsto 0).comp hy_coord
        have ha_tend : Tendsto (fun k ↦ αSeq k * xSeq k i) atTop atTop :=
          hα_tend.atTop_mul_pos hxi_pos hx_coord
        have hd_ge : ∀ᶠ k in atTop, deriv (pen i) 0 - 1 ≤ deriv (pen i) (ySeq k i) :=
          (hd_tend.eventually (Ioi_mem_nhds (sub_one_lt (deriv (pen i) 0)))).mono fun _ h ↦ h.le
        have ha_ge : ∀ᶠ k in atTop, 2 - deriv (pen i) 0 ≤ αSeq k * xSeq k i :=
          ha_tend.eventually_ge_atTop _
        filter_upwards [hKKT_ev, hd_ge, ha_ge] with k hkkt_k hd ha _
        by_contra hy_ne
        have hν0 : νySeq k i = 0 := (mul_eq_zero.1 (hkkt_k.2.2.2.2.2.2.2.1 i)).resolve_right hy_ne
        have heval := congr_arg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i) hkkt_k.2.2.2.2.2.2.2.2.2
        simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply,
          gradient_penaltyFun_apply pen (ySeq k) (fun r ↦ (hdiff_pen r) _) i,
          sum_single_coord_apply', hν0, sub_zero] at heval
        linarith
  have hνx_zero_ev : ∀ᶠ k in atTop, ∀ i : Fin n, xStar i ≠ 0 → νxSeq k i = 0 :=
    Filter.eventually_all.2 fun i ↦ by
      by_cases hxi : xStar i = 0
      · exact Eventually.of_forall fun _ h ↦ absurd hxi h
      · have hx_ne_ev : ∀ᶠ k in atTop, xSeq k i ≠ 0 :=
          (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.tendsto xStar).comp hx_tend).eventually
            (isOpen_ne.mem_nhds hxi)
        filter_upwards [hKKT_ev, hx_ne_ev] with k hkkt_k hx_ne _
        exact (mul_eq_zero.1 (hkkt_k.2.2.2.2.2.2.1 i)).resolve_right hx_ne
  let γSeq : ℕ → Fin n → ℝ := fun k i ↦ if xStar i = 0 then αSeq k * ySeq k i - νxSeq k i else 0
  have hγ_nz : ∀ᶠ k in atTop, ∀ i, xStar i ≠ 0 → γSeq k i = 0 :=
    Eventually.of_forall fun _ i hi ↦ ite_eq_right hi
  have hlam_nn_all : ∀ k i, 0 ≤ lamSeq k i := fun k i ↦ by
    have hk := hpenKKT k; exact hk.2.1 (Sum.inl i)
  have hstat_ev : ∀ᶠ k in atTop,
      ∇ P.obj (xSeq k) + (∑ i, lamSeq k i • ∇ (P.ineqCon i) (xSeq k)) +
        (∑ j, μSeq k j • ∇ (P.eqCon j) (xSeq k)) +
        (∑ i, γSeq k i • EuclideanSpace.single i (1 : ℝ)) = 0 := by
    filter_upwards [hKKT_ev, hy_zero_ev, hνx_zero_ev] with k hkkt_k hy0 hνx0
    ext i
    have heval := congr_arg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i) hkkt_k.2.2.2.2.2.2.2.2.1
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply,
      sum_single_coord_apply'] at heval ⊢
    by_cases hxi : xStar i = 0
    · simp only [γSeq, ite_eq_left hxi]; linarith
    · simp only [γSeq, ite_eq_right hxi, add_zero]; rw [hy0 i hxi, hνx0 i hxi] at heval; linarith
  obtain ⟨B, hB_nn, hB_ev⟩ := bounded_multipliers_of_hasSPMFCQ_seq hmfcq
    (fun i ↦ continuousAt_grad_of_contDiffAt (hIneq i))
    (fun j ↦ continuousAt_grad_of_contDiffAt (hEq j)) hx_tend lamSeq μSeq γSeq
    hlam_nn_all hinact_zero hγ_nz hstat_ev (continuousAt_grad_of_contDiffAt hf)
  have hx_zero_ev : ∀ᶠ k in atTop, ∀ i : Fin n, xStar i = 0 → xSeq k i = 0 :=
    Filter.eventually_all.2 fun i ↦ by
      by_cases hxi : xStar i = 0
      · have hy_pos : 0 < canonicalY s xStar i := by
          rw [canonicalY_apply_of_eq_zero s hxi]; exact (hpen i).s_pos
        have hy_coord : Tendsto (fun k ↦ ySeq k i) atTop (𝓝 (canonicalY s xStar i)) :=
          ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.tendsto (canonicalY s xStar)).comp hy_tend
        have hf_bnd : ∀ᶠ k in atTop, ‖∇ P.obj (xSeq k)‖ ≤ ‖∇ P.obj xStar‖ + 1 :=
          ((continuousAt_grad_of_contDiffAt hf).norm.tendsto.comp hx_tend).eventually
            (Iio_mem_nhds (lt_add_one _)) |>.mono fun _ h ↦ h.le
        have hg_bnd : ∀ᶠ k in atTop, ∀ r : Fin m,
            ‖∇ (P.ineqCon r) (xSeq k)‖ ≤ ‖∇ (P.ineqCon r) xStar‖ + 1 :=
          Filter.eventually_all.2 fun r ↦
            (((continuousAt_grad_of_contDiffAt (hIneq r)).norm.tendsto.comp hx_tend).eventually
              (Iio_mem_nhds (lt_add_one _))).mono fun _ h ↦ h.le
        have hh_bnd : ∀ᶠ k in atTop, ∀ j : Fin p,
            ‖∇ (P.eqCon j) (xSeq k)‖ ≤ ‖∇ (P.eqCon j) xStar‖ + 1 :=
          Filter.eventually_all.2 fun j ↦
            (((continuousAt_grad_of_contDiffAt (hEq j)).norm.tendsto.comp hx_tend).eventually
              (Iio_mem_nhds (lt_add_one _))).mono fun _ h ↦ h.le
        let C : ℝ := (‖∇ P.obj xStar‖ + 1) +
          (∑ r : Fin m, B * (‖∇ (P.ineqCon r) xStar‖ + 1)) +
          (∑ j : Fin p, B * (‖∇ (P.eqCon j) xStar‖ + 1))
        have hαy_tend : Tendsto (fun k ↦ αSeq k * ySeq k i) atTop atTop :=
          hα_tend.atTop_mul_pos hy_pos hy_coord
        have hαy_big : ∀ᶠ k in atTop, C + 1 ≤ αSeq k * ySeq k i :=
          hαy_tend.eventually_ge_atTop (C + 1)
        filter_upwards [hKKT_ev, hB_ev, hf_bnd, hg_bnd, hh_bnd, hαy_big] with
          k hkkt_k ⟨hlamB, hμB⟩ hfb hgb hhb hαy _
        by_contra hx_ne
        have hν0 : νxSeq k i = 0 := (mul_eq_zero.1 (hkkt_k.2.2.2.2.2.2.1 i)).resolve_right hx_ne
        let R := ∇ P.obj (xSeq k) + (∑ r, lamSeq k r • ∇ (P.ineqCon r) (xSeq k)) +
          (∑ j, μSeq k j • ∇ (P.eqCon j) (xSeq k))
        have hR_le : ‖R‖ ≤ C := by
          have h1 : ‖R‖ ≤ ‖∇ P.obj (xSeq k)‖ +
              ‖∑ r, lamSeq k r • ∇ (P.ineqCon r) (xSeq k)‖ +
              ‖∑ j, μSeq k j • ∇ (P.eqCon j) (xSeq k)‖ :=
            (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
          have h2 : ‖∑ r, lamSeq k r • ∇ (P.ineqCon r) (xSeq k)‖ ≤
              ∑ r, B * (‖∇ (P.ineqCon r) xStar‖ + 1) :=
            (norm_sum_le _ _).trans <| Finset.sum_le_sum fun r _ ↦ by
              rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hkkt_k.2.2.1 r)]
              exact mul_le_mul ((le_abs_self _).trans ((norm_le_pi_norm (lamSeq k) r).trans hlamB))
                (hgb r) (norm_nonneg _) hB_nn
          have h3 : ‖∑ j, μSeq k j • ∇ (P.eqCon j) (xSeq k)‖ ≤
              ∑ j, B * (‖∇ (P.eqCon j) xStar‖ + 1) :=
            (norm_sum_le _ _).trans <| Finset.sum_le_sum fun j _ ↦ by
              rw [norm_smul]
              exact mul_le_mul ((norm_le_pi_norm (μSeq k) j).trans hμB) (hhb j)
                (norm_nonneg _) hB_nn
          linarith
        have hRi : -C ≤ R i := by
          have hle : |R i| ≤ ‖R‖ := by
            simpa [Real.norm_eq_abs] using PiLp.norm_apply_le R i
          linarith [(abs_le.1 hle).1]
        have heval := congr_arg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i) hkkt_k.2.2.2.2.2.2.2.2.1
        simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply,
          sum_single_coord_apply', hν0, sub_zero] at heval
        change R i + αSeq k * ySeq k i = 0 at heval
        linarith
      · exact Eventually.of_forall fun _ h ↦ absurd h hxi
  obtain ⟨k, hkkt_k, hfk, hx0, hy0⟩ :=
    (hKKT_ev.and (hf_ev.and (hx_zero_ev.and hy_zero_ev))).exists
  have hcompl : ∀ i : Fin n, xSeq k i * ySeq k i = 0 := fun i ↦ by
    by_cases hxi : xStar i = 0
    · rw [hx0 i hxi, zero_mul]
    · rw [hy0 i hxi, mul_zero]
  rcases hkkt_k with
    ⟨hx_feas, hy_nn, hlam_nn, hνx_nn, hνy_nn, hcomp_g, hcomp_x, hcomp_y, hstat_x, hstat_y⟩
  have hstat_coord_x : ∀ i : Fin n,
      (∇ P.obj (xSeq k) + (∑ r, lamSeq k r • ∇ (P.ineqCon r) (xSeq k)) +
        (∑ j, μSeq k j • ∇ (P.eqCon j) (xSeq k))) i +
      αSeq k * ySeq k i - νxSeq k i = 0 := fun i ↦ by
    have hv := congr_arg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i) hstat_x
    simpa [sum_single_coord_apply'] using hv
  have hstat_coord_y : ∀ i : Fin n,
      deriv (pen i) (ySeq k i) + αSeq k * xSeq k i - νySeq k i = 0 := fun i ↦ by
    have hv := congr_arg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i) hstat_y
    simpa [sum_single_coord_apply',
      gradient_penaltyFun_apply pen (ySeq k) (fun r ↦ (hdiff_pen r) _)] using hv
  have hcp_kkt : (P.spCpNLP pen).IsKKTPoint (zSeq k)
      (Sum.elim (-μSeq k) (fun _ ↦ -αSeq k))
      (Sum.elim (lamSeq k) (Sum.elim (νxSeq k) (νySeq k))) := by
    refine ⟨(P.isFeasible_spCpNLP_iff pen (zSeq k)).2
        ⟨hx_feas, hx_feas.coord_nonneg, hy_nn, hcompl⟩, ?_, ?_, ?_⟩
    · rintro (i | (r | r))
      · exact hlam_nn i
      · exact hνx_nn r
      · exact hνy_nn r
    · rintro (i | (r | r))
      · simpa using hcomp_g i
      · simpa using hcomp_x r
      · simpa using hcomp_y r
    · apply ContinuousLinearMap.ext; rintro ⟨dx, dy⟩
      rw [P.fderiv_spCpNLP_stationarity_apply pen (xSeq k) (ySeq k) (μSeq k)
          (fun _ ↦ -αSeq k) (lamSeq k) (νxSeq k) (νySeq k) dx dy,
        P.fderiv_spRefNLP_stationarity_apply (μSeq k) (fun _ ↦ -αSeq k) (lamSeq k) (νxSeq k)
          hfk (fun r ↦ (hdiff_pen r) _) dx dy]
      have heq : (∑ i : Fin n, (∇ P.obj (xSeq k) + (∑ r, lamSeq k r • ∇ (P.ineqCon r) (xSeq k)) +
            (∑ j, μSeq k j • ∇ (P.eqCon j) (xSeq k))) i * dx i) +
          (∑ i : Fin n, deriv (pen i) (ySeq k i) * dy i) -
          (∑ i : Fin n, (-αSeq k) * (ySeq k i * dx i + xSeq k i * dy i)) -
          (∑ i : Fin n, νxSeq k i * dx i) - (∑ i : Fin n, νySeq k i * dy i) =
          ∑ i : Fin n,
            (((∇ P.obj (xSeq k) + (∑ r, lamSeq k r • ∇ (P.ineqCon r) (xSeq k)) +
              (∑ j, μSeq k j • ∇ (P.eqCon j) (xSeq k))) i + αSeq k * ySeq k i - νxSeq k i) * dx i +
              (deriv (pen i) (ySeq k i) + αSeq k * xSeq k i - νySeq k i) * dy i) := by
        simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [heq]
      exact Finset.sum_eq_zero fun i _ ↦ by rw [hstat_coord_x i, hstat_coord_y i]; ring
  have hyk_eq : ySeq k = canonicalY s (xSeq k) :=
    P.snd_eq_canonicalY_of_spCpNLP_isKKTPoint hpen hdiff_pen hfk hcp_kkt
  have hz_eq : zSeq k = (xSeq k, canonicalY s (xSeq k)) := Prod.ext rfl hyk_eq
  have hsc_kkt : ∃ μS lamS, (P.spCpScalarNLP pen).IsKKTPoint (zSeq k) μS lamS := by
    have hcp_ex : ∃ μCp lamCp,
        (P.spCpNLP pen).IsKKTPoint (xSeq k, canonicalY s (xSeq k)) μCp lamCp :=
      ⟨_, _, hz_eq ▸ hcp_kkt⟩
    rw [hz_eq]
    exact ((P.sp_kkt_equivalence_tfae hpen hdiff_pen hfk).out 3 4).mp hcp_ex
  exact hnotCp k ⟨⟨_, _, hcp_kkt⟩, hsc_kkt⟩

end LocalExactness

/-! ### 2. Second-Order Exactness from `Pen(α)` to `(SPO)` (L2506) -/

section SecondOrderExactness

variable {n m p : ℕ}

/-- **Second-order exactness from `Pen(α)` to `(SPO)` (L2506--2509)**: if `(xStar, yStar)` is a
KKT point of `P.penalizedNLP pen α` that is feasible for `(SPOcp)` (`spoCpFeasible`), with $C^2$
data at `xStar` and $C^2$ penalty components, and standard SOSC holds for `P.penalizedNLP pen α` at
`(xStar, yStar)`, then `xStar` is S-stationary (`IsSPSStationaryWith`) and `P.HasSPSOSC xStar lam μ`
holds. -/
theorem hasSPSOSC_of_penalizedNLP_nlpHasSOSCAt (P : SparseProgram n m p)
    {pen : Fin n → ℝ → ℝ} (α : ℝ) {xStar yStar : EuclideanSpace ℝ (Fin n)}
    {μ : Fin p → ℝ} {lam : Fin m → ℝ} {νx νy : Fin n → ℝ}
    (hf : ContDiffAt ℝ 2 P.obj xStar) (hIneq : ∀ i, ContDiffAt ℝ 2 (P.ineqCon i) xStar)
    (hEq : ∀ j, ContDiffAt ℝ 2 (P.eqCon j) xStar) (hpen2 : ∀ k, ContDiff ℝ 2 (pen k))
    (hkkt : (P.penalizedNLP pen α).IsKKTPoint (xStar, yStar) (-μ) (Sum.elim lam (Sum.elim νx νy)))
    (hcp : (xStar, yStar) ∈ spoCpFeasible P.feasibleSet)
    (hsosc : nlpHasSOSCAt (P.penalizedNLP pen α) (xStar, yStar) (-μ)
      (Sum.elim lam (Sum.elim νx νy))) :
    P.IsSPSStationaryWith xStar lam μ ∧ P.HasSPSOSC xStar lam μ := by
  have hf1 : DifferentiableAt ℝ P.obj xStar := hf.differentiableAt (by norm_num)
  have hpen1 : ∀ k, DifferentiableAt ℝ (pen k) (yStar k) :=
    fun k ↦ (hpen2 k).differentiable (by decide) _
  rcases (P.isKKTPoint_penalizedNLP_iff α μ lam νx νy hf1 hpen1).1 hkkt with
    ⟨hfeas, _, hlam_nn, _, _, hcomp_g, hcomp_x, _, hstat_x, _⟩
  refine ⟨⟨hfeas, fun k hxk ↦ ?_, hlam_nn, hcomp_g⟩, fun dx hdx hdx_ne ↦ ?_⟩
  · have hy0 : yStar k = 0 := (mul_eq_zero.1 (hcp.2.2.2 k)).resolve_left hxk
    have hν0 : νx k = 0 := (mul_eq_zero.1 (hcomp_x k)).resolve_right hxk
    have heval := congr_arg (fun v : EuclideanSpace ℝ (Fin n) ↦ v k) hstat_x
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply,
      sum_single_coord_apply', hy0, hν0, mul_zero, add_zero, sub_zero] at heval
    exact heval
  · have hmem : (dx, 0) ∈ nlpCriticalCone (P.penalizedNLP pen α) (xStar, yStar)
        (Sum.elim lam (Sum.elim νx νy)) := by
      refine ⟨fun j ↦ ?_, fun v hv hpos ↦ ?_, fun v hv hz ↦ ?_⟩
      · have hc : (P.penalizedNLP pen α).eqCon j = fun z ↦ P.eqCon j z.1 := rfl
        rw [hc, fderiv_comp_fst_apply'' (P.eqCon j), fderiv_apply_eq_inner_grad']
        exact hdx.1 j
      · rcases v with i | (k | k)
        · have hc : (P.penalizedNLP pen α).ineqCon (Sum.inl i) = fun z ↦ -P.ineqCon i z.1 := rfl
          rw [hc, fderiv_comp_fst_apply'' (fun z ↦ -P.ineqCon i z), fderiv_neg_fun'',
            neg_apply, fderiv_apply_eq_inner_grad']
          have hi : i ∈ P.activeIneq xStar := by simpa using hv
          have hl : 0 < lam i := by simpa using hpos
          rw [hdx.2.1 i hi hl, neg_zero]
        · have hc : (P.penalizedNLP pen α).ineqCon (Sum.inr (Sum.inl k)) = fun z ↦ z.1 k := rfl
          rw [hc, fderiv_comp_fst_apply'' (fun z : EuclideanSpace ℝ (Fin n) ↦ z k),
            fderiv_coord_proj'']
          exact hdx.2.2.2 k (by simpa using hv)
        · have hc : (P.penalizedNLP pen α).ineqCon (Sum.inr (Sum.inr k)) = fun z ↦ z.2 k := rfl
          rw [hc, fderiv_comp_snd_apply'' (fun z : EuclideanSpace ℝ (Fin n) ↦ z k),
            fderiv_coord_proj'']
          rfl
      · rcases v with i | (k | k)
        · have hc : (P.penalizedNLP pen α).ineqCon (Sum.inl i) = fun z ↦ -P.ineqCon i z.1 := rfl
          rw [hc, fderiv_comp_fst_apply'' (fun z ↦ -P.ineqCon i z), fderiv_neg_fun'',
            neg_apply, fderiv_apply_eq_inner_grad', neg_nonneg]
          exact hdx.2.2.1 i (by simpa using hv) (by simpa using hz)
        · have hc : (P.penalizedNLP pen α).ineqCon (Sum.inr (Sum.inl k)) = fun z ↦ z.1 k := rfl
          rw [hc, fderiv_comp_fst_apply'' (fun z : EuclideanSpace ℝ (Fin n) ↦ z k),
            fderiv_coord_proj'']
          exact le_of_eq (hdx.2.2.2 k (by simpa using hv)).symm
        · have hc : (P.penalizedNLP pen α).ineqCon (Sum.inr (Sum.inr k)) = fun z ↦ z.2 k := rfl
          rw [hc, fderiv_comp_snd_apply'' (fun z : EuclideanSpace ℝ (Fin n) ↦ z k),
            fderiv_coord_proj'']
          rfl
    have hne : (dx, (0 : EuclideanSpace ℝ (Fin n))) ≠ 0 :=
      fun h0 ↦ hdx_ne (congr_arg Prod.fst h0)
    have hpos := hsosc (dx, 0) hmem hne
    rwa [P.penalizedNLP_lagrangianSecondDeriv_dx_zero α lam μ νx νy hf hIneq hEq hpen2 dx] at hpos

end SecondOrderExactness

/-! ### 3. Feasibility and AS-Stationarity Convergence (Section 6.4) -/

section AlgorithmConvergence

variable {n m p : ℕ}

/-- Every accumulation point `xStar` of an `IsPenaltyAlgSequence` is feasible for `P` when the
constraint functions are continuous at `xStar`. -/
theorem IsPenaltyAlgSequence.isFeasible_of_tendsto_subseq {P : SparseProgram n m p}
    {pen : Fin n → ℝ → ℝ} {α₀ β : ℝ} {αSeq εSeq : ℕ → ℝ}
    {xSeq ySeq : ℕ → EuclideanSpace ℝ (Fin n)} {lamSeq : ℕ → Fin m → ℝ}
    {μSeq : ℕ → Fin p → ℝ} {νxSeq νySeq : ℕ → Fin n → ℝ}
    (hseq : IsPenaltyAlgSequence P pen α₀ β αSeq εSeq xSeq ySeq lamSeq μSeq νxSeq νySeq)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {xStar : EuclideanSpace ℝ (Fin n)}
    (hx_tend : Tendsto (fun k ↦ xSeq (φ k)) atTop (𝓝 xStar))
    (hIneq : ∀ i, ContinuousAt (P.ineqCon i) xStar)
    (hEq : ∀ j, ContinuousAt (P.eqCon j) xStar) :
    P.IsFeasible xStar := by
  have hε_tend : Tendsto (fun k ↦ εSeq (φ k)) atTop (𝓝 0) :=
    hseq.2.2.2.2.1.comp hφ.tendsto_atTop
  refine ⟨fun i ↦ ?_, fun j ↦ ?_, fun i ↦ ?_⟩
  · have hsub : Tendsto (fun k ↦ P.ineqCon i (xSeq (φ k)) - εSeq (φ k)) atTop
        (𝓝 (P.ineqCon i xStar - 0)) := ((hIneq i).tendsto.comp hx_tend).sub hε_tend
    have hle : ∀ k, P.ineqCon i (xSeq (φ k)) - εSeq (φ k) ≤ 0 := fun k ↦ by
      have hk := hseq.2.2.2.2.2 (φ k)
      have hmin := (abs_le.1 (hk.2.2.2.2.2.2.2.1 i)).1
      have hle_left : min (-P.ineqCon i (xSeq (φ k))) (lamSeq (φ k) i) ≤
          -P.ineqCon i (xSeq (φ k)) := min_le_left _ _
      linarith
    simpa using le_of_tendsto hsub (Eventually.of_forall hle)
  · have hlim : Tendsto (fun k ↦ |P.eqCon j (xSeq (φ k))|) atTop (𝓝 |P.eqCon j xStar|) :=
      ((hEq j).tendsto.comp hx_tend).abs
    have h0 : Tendsto (fun k ↦ |P.eqCon j (xSeq (φ k))|) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ ↦ abs_nonneg _) (fun k ↦ ?_) hε_tend
      have hk := hseq.2.2.2.2.2 (φ k)
      have hcomp := PiLp.norm_apply_le (WithLp.toLp 2 (fun r : Fin p ↦ P.eqCon r (xSeq (φ k)))) j
      simpa [Real.norm_eq_abs] using hcomp.trans hk.2.2.2.2.2.2.2.2.1
    exact abs_eq_zero.1 (tendsto_nhds_unique hlim h0)
  · exact ge_of_tendsto
      (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.tendsto xStar).comp hx_tend)
      (Eventually.of_forall fun k ↦ (hseq.2.2.2.2.2 (φ k)).1 i)

/-- **Feasibility and complementarity convergence**: if
`{(xSeq, ySeq)}` is generated by `Algorithm~\ref{PenaltyAlg}` (`δ = 0`) and `xSeq (φ k) → xStar`
along a subsequence `φ`, then along a further subsequence `ψ` of `φ`, `ySeq (φ (ψ k)) → yStar`
with `0 ≤ yStar` and `xStar i * yStar i = 0` for every coordinate `i`. -/
theorem exists_subseq_tendsto_compl_zero_of_penaltyAlg {P : SparseProgram n m p} {ρ : ℝ}
    {pen : Fin n → ℝ → ℝ} {s : Fin n → ℝ} (hpen : IsSparsePenaltyFamily ρ pen s)
    (hdiff : ∀ i, Differentiable ℝ (pen i)) {α₀ β : ℝ} {αSeq εSeq : ℕ → ℝ}
    {xSeq ySeq : ℕ → EuclideanSpace ℝ (Fin n)} {lamSeq : ℕ → Fin m → ℝ}
    {μSeq : ℕ → Fin p → ℝ} {νxSeq νySeq : ℕ → Fin n → ℝ}
    (hseq : IsPenaltyAlgSequence P pen α₀ β αSeq εSeq xSeq ySeq lamSeq μSeq νxSeq νySeq)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {xStar : EuclideanSpace ℝ (Fin n)}
    (hx_tend : Tendsto (fun k ↦ xSeq (φ k)) atTop (𝓝 xStar)) :
    ∃ (ψ : ℕ → ℕ) (yStar : EuclideanSpace ℝ (Fin n)),
      StrictMono ψ ∧
      Tendsto (fun k ↦ ySeq (φ (ψ k))) atTop (𝓝 yStar) ∧
      (∀ i, 0 ≤ yStar i) ∧
      (∀ i : Fin n, xStar i * yStar i = 0) := by
  have hα_pos := hseq.tendsto_alpha.1
  have hα_top := hseq.tendsto_alpha.2.comp hφ.tendsto_atTop
  have hε_tend : Tendsto (fun k ↦ εSeq (φ k)) atTop (𝓝 0) :=
    hseq.2.2.2.2.1.comp hφ.tendsto_atTop
  have hcoord_bnd : ∀ i : Fin n, ∀ᶠ k in atTop, ySeq (φ k) i < 2 * s i := fun i ↦ by
    let c : ℝ := deriv (pen i) (2 * s i)
    have hc_pos : 0 < c := (hpen i).deriv_pos_of_gt (hdiff i) (by linarith [(hpen i).s_pos])
    have hδ_pos : 0 < min (s i) (c / 4) := lt_min (hpen i).s_pos (by linarith)
    filter_upwards [hε_tend.eventually (Iio_mem_nhds hδ_pos)] with k hε_lt
    by_contra hge; rw [not_lt] at hge
    have hk := hseq.2.2.2.2.2 (φ k)
    have hderiv_ge : c ≤ deriv (pen i) (ySeq (φ k) i) :=
      (hpen i).monotone_deriv (hdiff i) hge
    have heval := PiLp.norm_apply_le
      (∇ (penaltyFun pen) (ySeq (φ k)) -
        (∑ j, νySeq (φ k) j • EuclideanSpace.single j (1 : ℝ)) +
        αSeq (φ k) • xSeq (φ k)) i
    have hres := (abs_le.1 (by
      simpa [Real.norm_eq_abs, gradient_penaltyFun_apply pen (ySeq (φ k))
        (fun r ↦ (hdiff r) _), sum_single_coord_apply'] using heval.trans hk.2.2.2.2.2.2.1)).2
    have hαx_nn : 0 ≤ αSeq (φ k) * xSeq (φ k) i :=
      mul_nonneg (hα_pos (φ k)).le (hk.1 i)
    have hε_lt_s : εSeq (φ k) < s i := lt_of_lt_of_le hε_lt (min_le_left _ _)
    have hε_lt_c4 : εSeq (φ k) < c / 4 := lt_of_lt_of_le hε_lt (min_le_right _ _)
    have hν_gt : εSeq (φ k) < νySeq (φ k) i := by linarith
    have hy_gt : εSeq (φ k) < ySeq (φ k) i := by linarith [(hpen i).s_pos]
    have hmin_gt : εSeq (φ k) < min (ySeq (φ k) i) (νySeq (φ k) i) := lt_min hy_gt hν_gt
    linarith [hk.2.2.2.2.2.2.2.2.2.2 i]
  have hnorm_ev : ∀ᶠ k in atTop, ‖ySeq (φ k)‖ ≤ ∑ i : Fin n, 2 * s i := by
    have hall := Filter.eventually_all.2 hcoord_bnd
    filter_upwards [hall] with k hk
    have hy_nn := (hseq.2.2.2.2.2 (φ k)).2.1
    have hdecomp : ySeq (φ k) = ∑ i : Fin n, ySeq (φ k) i • EuclideanSpace.single i (1 : ℝ) := by
      ext j; simp [Pi.single_apply]
    have hsingle : ∀ i : Fin n, ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := fun i ↦ by
      rw [PiLp.norm_eq_of_L2]; simp
    calc ‖ySeq (φ k)‖ ≤ ∑ i : Fin n, ‖ySeq (φ k) i • EuclideanSpace.single i (1 : ℝ)‖ := by
          conv_lhs => rw [hdecomp]
          exact norm_sum_le _ _
      _ = ∑ i : Fin n, ySeq (φ k) i := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [norm_smul, hsingle i, mul_one, Real.norm_eq_abs, abs_of_nonneg (hy_nn i)]
      _ ≤ ∑ i : Fin n, 2 * s i := Finset.sum_le_sum fun i _ ↦ (hk i).le
  obtain ⟨N, hN⟩ := eventually_atTop.1 hnorm_ev
  let R : ℝ := max (∑ i : Fin n, 2 * s i)
    (Finset.sup' (Finset.range (N + 1)) ⟨0, Finset.mem_range.2 (Nat.succ_pos N)⟩
      fun k ↦ ‖ySeq (φ k)‖)
  have hy_ball : ∀ k : ℕ, ySeq (φ k) ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R :=
    fun k ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]
      by_cases hkN : k < N
      · exact (Finset.le_sup' (fun r ↦ ‖ySeq (φ r)‖)
          (Finset.mem_range.2 (Nat.lt_succ_of_lt hkN))).trans (le_max_right _ _)
      · exact (hN k (not_lt.1 hkN)).trans (le_max_left _ _)
  obtain ⟨yStar, _, ψ, hψ_mono, hy_tend⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) R).tendsto_subseq hy_ball
  refine ⟨ψ, yStar, hψ_mono, hy_tend, fun i ↦ ?_, fun i ↦ ?_⟩
  · exact ge_of_tendsto
      (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.tendsto yStar).comp hy_tend)
      (Eventually.of_forall fun k ↦ (hseq.2.2.2.2.2 (φ (ψ k))).2.1 i)
  · by_cases hxi : xStar i = 0
    · rw [hxi, zero_mul]
    · have hxi_nn : 0 ≤ xStar i := ge_of_tendsto
        (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.tendsto xStar).comp hx_tend)
        (Eventually.of_forall fun k ↦ (hseq.2.2.2.2.2 (φ k)).1 i)
      have hxi_pos : 0 < xStar i := lt_of_le_of_ne hxi_nn (Ne.symm hxi)
      have hx_sub := ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.tendsto xStar).comp
        (hx_tend.comp hψ_mono.tendsto_atTop)
      have hα_sub := hα_top.comp hψ_mono.tendsto_atTop
      have hε_sub := hε_tend.comp hψ_mono.tendsto_atTop
      have hαx_top : Tendsto (fun k ↦ αSeq (φ (ψ k)) * xSeq (φ (ψ k)) i) atTop atTop :=
        hα_sub.atTop_mul_pos hxi_pos hx_sub
      have hν_top : Tendsto (fun k ↦ νySeq (φ (ψ k)) i) atTop atTop :=
        tendsto_atTop.2 fun M ↦ by
          have hε1 : ∀ᶠ k in atTop, εSeq (φ (ψ k)) ≤ 1 :=
            (hε_sub.eventually (Iio_mem_nhds zero_lt_one)).mono fun _ h ↦ h.le
          have hbig : ∀ᶠ k in atTop, M + 1 - deriv (pen i) 0 ≤
              αSeq (φ (ψ k)) * xSeq (φ (ψ k)) i :=
            hαx_top.eventually_ge_atTop _
          filter_upwards [hε1, hbig] with k hεk hbk
          have hk := hseq.2.2.2.2.2 (φ (ψ k))
          have hderiv_ge : deriv (pen i) 0 ≤ deriv (pen i) (ySeq (φ (ψ k)) i) :=
            (hpen i).monotone_deriv (hdiff i) (hk.2.1 i)
          have heval := PiLp.norm_apply_le
            (∇ (penaltyFun pen) (ySeq (φ (ψ k))) -
              (∑ j, νySeq (φ (ψ k)) j • EuclideanSpace.single j (1 : ℝ)) +
              αSeq (φ (ψ k)) • xSeq (φ (ψ k))) i
          have hres := (abs_le.1 (by
            simpa [Real.norm_eq_abs, gradient_penaltyFun_apply pen (ySeq (φ (ψ k)))
              (fun r ↦ (hdiff r) _), sum_single_coord_apply'] using
              heval.trans hk.2.2.2.2.2.2.1)).2
          linarith
      have hy_sub_zero : Tendsto (fun k ↦ ySeq (φ (ψ k)) i) atTop (𝓝 0) := by
        refine squeeze_zero' (Eventually.of_forall fun k ↦ (hseq.2.2.2.2.2 (φ (ψ k))).2.1 i)
          ?_ hε_sub
        have hε_lt_1 : ∀ᶠ k in atTop, εSeq (φ (ψ k)) < 1 := hε_sub.eventually (Iio_mem_nhds one_pos)
        have hν_ge_1 : ∀ᶠ k in atTop, 1 ≤ νySeq (φ (ψ k)) i := hν_top.eventually_ge_atTop 1
        filter_upwards [hε_lt_1, hν_ge_1] with k hε1 hν1
        have hmin := (hseq.2.2.2.2.2 (φ (ψ k))).2.2.2.2.2.2.2.2.2.2 i
        rcases min_choice (ySeq (φ (ψ k)) i) (νySeq (φ (ψ k)) i) with h | h
        · rw [h] at hmin; exact hmin
        · exfalso; rw [h] at hmin; have hε1' : εSeq (φ (ψ k)) < 1 := hε1; linarith
      have hy_sub_yStar := ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.tendsto yStar).comp hy_tend
      have hy0 : yStar i = 0 := tendsto_nhds_unique hy_sub_yStar hy_sub_zero
      rw [hy0, mul_zero]

/-- Corollary of `\label{Thm:Feasibility}`: under continuity of `P.ineqCon` and `P.eqCon` at
`xStar`, `(xStar, yStar) ∈ spoCpFeasible P.feasibleSet`. -/
theorem exists_subseq_mem_spoCpFeasible_of_penaltyAlg {P : SparseProgram n m p} {ρ : ℝ}
    {pen : Fin n → ℝ → ℝ} {s : Fin n → ℝ} (hpen : IsSparsePenaltyFamily ρ pen s)
    (hdiff : ∀ i, Differentiable ℝ (pen i)) {α₀ β : ℝ} {αSeq εSeq : ℕ → ℝ}
    {xSeq ySeq : ℕ → EuclideanSpace ℝ (Fin n)} {lamSeq : ℕ → Fin m → ℝ}
    {μSeq : ℕ → Fin p → ℝ} {νxSeq νySeq : ℕ → Fin n → ℝ}
    (hseq : IsPenaltyAlgSequence P pen α₀ β αSeq εSeq xSeq ySeq lamSeq μSeq νxSeq νySeq)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {xStar : EuclideanSpace ℝ (Fin n)}
    (hx_tend : Tendsto (fun k ↦ xSeq (φ k)) atTop (𝓝 xStar))
    (hIneq : ∀ i, ContinuousAt (P.ineqCon i) xStar)
    (hEq : ∀ j, ContinuousAt (P.eqCon j) xStar) :
    ∃ (ψ : ℕ → ℕ) (yStar : EuclideanSpace ℝ (Fin n)),
      StrictMono ψ ∧
      Tendsto (fun k ↦ ySeq (φ (ψ k))) atTop (𝓝 yStar) ∧
      (xStar, yStar) ∈ spoCpFeasible P.feasibleSet := by
  obtain ⟨ψ, yStar, hψ, hy_tend, hy_nn, hcompl⟩ :=
    exists_subseq_tendsto_compl_zero_of_penaltyAlg hpen hdiff hseq hφ hx_tend
  have hx_feas := hseq.isFeasible_of_tendsto_subseq hφ hx_tend hIneq hEq
  exact ⟨ψ, yStar, hψ, hy_tend, hx_feas, hx_feas.coord_nonneg, hy_nn, hcompl⟩

/-- **AS-stationarity convergence (`\label{thm:AS-stat-conv}`(a))**: if `xSeq (φ k) → xStar` and
`ySeq (φ k) i * αSeq (φ k) → 0` for every `i ∉ zeroIndices xStar`, then `xStar` is an
AS-stationary point of `P`. -/
theorem isASStationary_of_penaltyAlg_of_tendsto_mul {P : SparseProgram n m p}
    {pen : Fin n → ℝ → ℝ} {α₀ β : ℝ} {αSeq εSeq : ℕ → ℝ}
    {xSeq ySeq : ℕ → EuclideanSpace ℝ (Fin n)} {lamSeq : ℕ → Fin m → ℝ}
    {μSeq : ℕ → Fin p → ℝ} {νxSeq νySeq : ℕ → Fin n → ℝ}
    (hseq : IsPenaltyAlgSequence P pen α₀ β αSeq εSeq xSeq ySeq lamSeq μSeq νxSeq νySeq)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {xStar : EuclideanSpace ℝ (Fin n)}
    (hx_tend : Tendsto (fun k ↦ xSeq (φ k)) atTop (𝓝 xStar))
    (hIneq : ∀ i, ContinuousAt (P.ineqCon i) xStar)
    (hEq : ∀ j, ContinuousAt (P.eqCon j) xStar)
    (hαy : ∀ i : Fin n, i ∉ zeroIndices xStar →
      Tendsto (fun k ↦ ySeq (φ k) i * αSeq (φ k)) atTop (𝓝 0)) :
    P.IsASStationary xStar := by
  have hε_tend : Tendsto (fun k ↦ εSeq (φ k)) atTop (𝓝 0) :=
    hseq.2.2.2.2.1.comp hφ.tendsto_atTop
  refine ⟨hseq.isFeasible_of_tendsto_subseq hφ hx_tend hIneq hEq,
    fun k ↦ xSeq (φ k), fun k ↦ lamSeq (φ k), fun k ↦ μSeq (φ k), hx_tend,
    fun k i ↦ (hseq.2.2.2.2.2 (φ k)).2.2.1 i, fun i hi ↦ ?_, fun i ↦ ?_⟩
  · have hxi_ne : xStar i ≠ 0 := by simpa [mem_zeroIndices_iff] using hi
    have hxi_nn : 0 ≤ xStar i := ge_of_tendsto
      (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.tendsto xStar).comp hx_tend)
      (Eventually.of_forall fun k ↦ (hseq.2.2.2.2.2 (φ k)).1 i)
    have hxi_pos : 0 < xStar i := lt_of_le_of_ne hxi_nn (Ne.symm hxi_ne)
    have hx_pos_ev : ∀ᶠ k in atTop, xStar i / 2 < xSeq (φ k) i :=
      (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.tendsto xStar).comp hx_tend).eventually
        (Ioi_mem_nhds (half_lt_self hxi_pos))
    have hε_lt_ev : ∀ᶠ k in atTop, εSeq (φ k) < xStar i / 2 :=
      hε_tend.eventually (Iio_mem_nhds (half_pos hxi_pos))
    have hνx_tend : Tendsto (fun k ↦ νxSeq (φ k) i) atTop (𝓝 0) := by
      refine squeeze_zero' (Eventually.of_forall fun k ↦ (hseq.2.2.2.2.2 (φ k)).2.2.2.1 i)
        ?_ hε_tend
      filter_upwards [hx_pos_ev, hε_lt_ev] with k hxk hεk
      have hmin := (hseq.2.2.2.2.2 (φ k)).2.2.2.2.2.2.2.2.2.1 i
      rcases min_choice (xSeq (φ k) i) (νxSeq (φ k) i) with h | h
      · exfalso; linarith
      · linarith
    let gradL : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦
      ∇ P.obj (xSeq (φ k)) + (∑ r, lamSeq (φ k) r • ∇ (P.ineqCon r) (xSeq (φ k))) +
        (∑ j, μSeq (φ k) j • ∇ (P.eqCon j) (xSeq (φ k)))
    have hres_tend : Tendsto (fun k ↦
        gradL k i - νxSeq (φ k) i + αSeq (φ k) * ySeq (φ k) i) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hε_tend
      have hk := hseq.2.2.2.2.2 (φ k)
      have heval := PiLp.norm_apply_le (gradL k -
        (∑ r, νxSeq (φ k) r • EuclideanSpace.single r (1 : ℝ)) + αSeq (φ k) • ySeq (φ k)) i
      simpa [gradL, sum_single_coord_apply'] using heval.trans hk.2.2.2.2.2.1
    have hmul_tend : Tendsto (fun k ↦ αSeq (φ k) * ySeq (φ k) i) atTop (𝓝 0) := by
      simpa [mul_comm] using hαy i hi
    have heq : (fun k ↦ (∇ P.obj (xSeq (φ k)) +
          (∑ r, lamSeq (φ k) r • ∇ (P.ineqCon r) (xSeq (φ k))) +
          (∑ j, μSeq (φ k) j • ∇ (P.eqCon j) (xSeq (φ k)))) i) =
        fun k ↦ (gradL k i - νxSeq (φ k) i + αSeq (φ k) * ySeq (φ k) i) +
          νxSeq (φ k) i - αSeq (φ k) * ySeq (φ k) i := funext fun k ↦ by
      dsimp only [gradL]; ring
    rw [heq]
    simpa only [add_zero, sub_zero] using (hres_tend.add hνx_tend).sub hmul_tend
  · rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hε_tend
    simpa [Real.norm_eq_abs] using (hseq.2.2.2.2.2 (φ k)).2.2.2.2.2.2.2.1 i

/-- **Sufficient condition along convergent subsequence (`\label{thm:AS-stat-conv}`(b), repaired)**:
if `εSeq (φ k) * αSeq (φ k) → 0` and `xSeq (φ k) → xStar`, then
`ySeq (φ k) i * αSeq (φ k) → 0` for every `i ∉ zeroIndices xStar`. -/
theorem tendsto_mul_alpha_zero_of_penaltyAlg_of_tendsto_eps_mul_alpha {P : SparseProgram n m p}
    {ρ : ℝ} {pen : Fin n → ℝ → ℝ} {s : Fin n → ℝ} (hpen : IsSparsePenaltyFamily ρ pen s)
    (hdiff : ∀ i, Differentiable ℝ (pen i)) {α₀ β : ℝ} {αSeq εSeq : ℕ → ℝ}
    {xSeq ySeq : ℕ → EuclideanSpace ℝ (Fin n)} {lamSeq : ℕ → Fin m → ℝ}
    {μSeq : ℕ → Fin p → ℝ} {νxSeq νySeq : ℕ → Fin n → ℝ}
    (hseq : IsPenaltyAlgSequence P pen α₀ β αSeq εSeq xSeq ySeq lamSeq μSeq νxSeq νySeq)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {xStar : EuclideanSpace ℝ (Fin n)}
    (hx_tend : Tendsto (fun k ↦ xSeq (φ k)) atTop (𝓝 xStar))
    (hεα : Tendsto (fun k ↦ εSeq (φ k) * αSeq (φ k)) atTop (𝓝 0)) :
    ∀ i : Fin n, i ∉ zeroIndices xStar →
      Tendsto (fun k ↦ ySeq (φ k) i * αSeq (φ k)) atTop (𝓝 0) := by
  intro i hi
  have hα_pos := hseq.tendsto_alpha.1
  have hα_top := hseq.tendsto_alpha.2.comp hφ.tendsto_atTop
  have hε_tend : Tendsto (fun k ↦ εSeq (φ k)) atTop (𝓝 0) :=
    hseq.2.2.2.2.1.comp hφ.tendsto_atTop
  have hxi_ne : xStar i ≠ 0 := by simpa [mem_zeroIndices_iff] using hi
  have hxi_nn : 0 ≤ xStar i := ge_of_tendsto
    (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.tendsto xStar).comp hx_tend)
    (Eventually.of_forall fun k ↦ (hseq.2.2.2.2.2 (φ k)).1 i)
  have hxi_pos : 0 < xStar i := lt_of_le_of_ne hxi_nn (Ne.symm hxi_ne)
  have hx_coord := ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.tendsto xStar).comp hx_tend
  have hαx_top : Tendsto (fun k ↦ αSeq (φ k) * xSeq (φ k) i) atTop atTop :=
    hα_top.atTop_mul_pos hxi_pos hx_coord
  have hν_top : Tendsto (fun k ↦ νySeq (φ k) i) atTop atTop :=
    tendsto_atTop.2 fun M ↦ by
      have hε1 : ∀ᶠ k in atTop, εSeq (φ k) ≤ 1 :=
        (hε_tend.eventually (Iio_mem_nhds zero_lt_one)).mono fun _ h ↦ h.le
      have hbig : ∀ᶠ k in atTop, M + 1 - deriv (pen i) 0 ≤ αSeq (φ k) * xSeq (φ k) i :=
        hαx_top.eventually_ge_atTop _
      filter_upwards [hε1, hbig] with k hεk hbk
      have hk := hseq.2.2.2.2.2 (φ k)
      have hderiv_ge : deriv (pen i) 0 ≤ deriv (pen i) (ySeq (φ k) i) :=
        (hpen i).monotone_deriv (hdiff i) (hk.2.1 i)
      have heval := PiLp.norm_apply_le
        (∇ (penaltyFun pen) (ySeq (φ k)) -
          (∑ j, νySeq (φ k) j • EuclideanSpace.single j (1 : ℝ)) +
          αSeq (φ k) • xSeq (φ k)) i
      have hres := (abs_le.1 (by
        simpa [Real.norm_eq_abs, gradient_penaltyFun_apply pen (ySeq (φ k))
          (fun r ↦ (hdiff r) _), sum_single_coord_apply'] using
          heval.trans hk.2.2.2.2.2.2.1)).2
      linarith
  have hνα_top : Tendsto (fun k ↦ νySeq (φ k) i * αSeq (φ k)) atTop atTop := by
    have hν1 : ∀ᶠ k in atTop, 1 ≤ νySeq (φ k) i := hν_top.eventually_ge_atTop 1
    exact tendsto_atTop_mono' atTop (hν1.mono fun k h ↦ by
      simpa using mul_le_mul_of_nonneg_right h (hα_pos (φ k)).le) hα_top
  refine squeeze_zero'
    (Eventually.of_forall fun k ↦
      mul_nonneg ((hseq.2.2.2.2.2 (φ k)).2.1 i) (hα_pos (φ k)).le) ?_ hεα
  have hεα1 : ∀ᶠ k in atTop, εSeq (φ k) * αSeq (φ k) < 1 :=
    hεα.eventually (Iio_mem_nhds one_pos)
  have hνα1 : ∀ᶠ k in atTop, 1 ≤ νySeq (φ k) i * αSeq (φ k) :=
    hνα_top.eventually_ge_atTop 1
  filter_upwards [hεα1, hνα1] with k h1 h2
  have hα_nn := (hα_pos (φ k)).le
  have hmin := mul_le_mul_of_nonneg_right ((hseq.2.2.2.2.2 (φ k)).2.2.2.2.2.2.2.2.2.2 i) hα_nn
  rcases min_choice (ySeq (φ k) i) (νySeq (φ k) i) with h | h
  · rw [h] at hmin; exact hmin
  · exfalso; rw [h] at hmin; linarith

/-- Full-sequence `εSeq k * αSeq k → 0` corollary of
`tendsto_mul_alpha_zero_of_penaltyAlg_of_tendsto_eps_mul_alpha`. -/
theorem tendsto_mul_alpha_zero_of_penaltyAlg_of_tendsto_eps_mul_alpha' {P : SparseProgram n m p}
    {ρ : ℝ} {pen : Fin n → ℝ → ℝ} {s : Fin n → ℝ} (hpen : IsSparsePenaltyFamily ρ pen s)
    (hdiff : ∀ i, Differentiable ℝ (pen i)) {α₀ β : ℝ} {αSeq εSeq : ℕ → ℝ}
    {xSeq ySeq : ℕ → EuclideanSpace ℝ (Fin n)} {lamSeq : ℕ → Fin m → ℝ}
    {μSeq : ℕ → Fin p → ℝ} {νxSeq νySeq : ℕ → Fin n → ℝ}
    (hseq : IsPenaltyAlgSequence P pen α₀ β αSeq εSeq xSeq ySeq lamSeq μSeq νxSeq νySeq)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {xStar : EuclideanSpace ℝ (Fin n)}
    (hx_tend : Tendsto (fun k ↦ xSeq (φ k)) atTop (𝓝 xStar))
    (hεα : Tendsto (fun k ↦ εSeq k * αSeq k) atTop (𝓝 0)) :
    ∀ i : Fin n, i ∉ zeroIndices xStar →
      Tendsto (fun k ↦ ySeq (φ k) i * αSeq (φ k)) atTop (𝓝 0) :=
  tendsto_mul_alpha_zero_of_penaltyAlg_of_tendsto_eps_mul_alpha hpen hdiff hseq hφ hx_tend
    (hεα.comp hφ.tendsto_atTop)

/-- **Erratum 3 counterexample (`\label{thm:AS-stat-conv}`(b))**: there exists an
`IsPenaltyAlgSequence` for a 1D smooth problem with `εSeq k * αSeq k → 0` on the full sequence
and a convergent odd subsequence `xSeq (2 * k + 1) → xStar` (`0 ∉ zeroIndices xStar`), yet along
the even indices `ySeq (2 * k) 0 * αSeq (2 * k) → +∞`, so the unsubscripted full-sequence claim
`ySeq k 0 * αSeq k → 0` is false. -/
theorem exists_penaltyAlg_asStat_conv_full_seq_false :
    ∃ (P : SparseProgram 1 0 0) (pen : Fin 1 → ℝ → ℝ) (s : Fin 1 → ℝ) (α₀ β : ℝ)
      (αSeq εSeq : ℕ → ℝ) (xSeq ySeq : ℕ → EuclideanSpace ℝ (Fin 1))
      (lamSeq : ℕ → Fin 0 → ℝ) (μSeq : ℕ → Fin 0 → ℝ) (νxSeq νySeq : ℕ → Fin 1 → ℝ)
      (φ : ℕ → ℕ) (xStar : EuclideanSpace ℝ (Fin 1)),
      IsSparsePenaltyFamily (n := 1) 1 pen s ∧
      (∀ k, Differentiable ℝ (pen k)) ∧
      IsPenaltyAlgSequence P pen α₀ β αSeq εSeq xSeq ySeq lamSeq μSeq νxSeq νySeq ∧
      StrictMono φ ∧
      Tendsto (fun k ↦ xSeq (φ k)) atTop (𝓝 xStar) ∧
      (0 : Fin 1) ∉ zeroIndices xStar ∧
      Tendsto (fun k ↦ εSeq k * αSeq k) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ ySeq (2 * k) 0 * αSeq (2 * k)) atTop atTop ∧
      ¬ Tendsto (fun k ↦ ySeq k 0 * αSeq k) atTop (𝓝 0) := by
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  let P : SparseProgram 1 0 0 := ⟨fun _ ↦ 0, Fin.elim0, Fin.elim0⟩
  let pen : Fin 1 → ℝ → ℝ := fun _ ↦ quadPenaltyB 1
  let s : Fin 1 → ℝ := fun _ ↦ Real.sqrt 2
  let α₀ : ℝ := 2
  let β : ℝ := 2
  let αSeq : ℕ → ℝ := fun k ↦ 2 * (2 : ℝ) ^ k
  let εSeq : ℕ → ℝ := fun k ↦ (1 / 4 : ℝ) ^ k
  let xSeq : ℕ → EuclideanSpace ℝ (Fin 1) := fun k ↦ if k % 2 = 1 then e₀ else 0
  let ySeq : ℕ → EuclideanSpace ℝ (Fin 1) := fun k ↦ if k % 2 = 1 then 0 else Real.sqrt 2 • e₀
  let νxSeq : ℕ → Fin 1 → ℝ := fun k _ ↦ if k % 2 = 1 then 0 else αSeq k * Real.sqrt 2
  let νySeq : ℕ → Fin 1 → ℝ := fun k _ ↦ if k % 2 = 1 then αSeq k - Real.sqrt 2 else 0
  let φ : ℕ → ℕ := fun k ↦ 2 * k + 1
  have hpen : IsSparsePenaltyFamily (n := 1) 1 pen s :=
    fun _ ↦ by simpa [pen, s] using isSparsePenaltyComponent_quadPenaltyB zero_lt_one
  have hdiff : ∀ k : Fin 1, Differentiable ℝ (pen k) :=
    fun _ t ↦ (hasDerivAt_quadPenaltyB 1 t).differentiableAt
  have hsqrt_le : Real.sqrt 2 ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hα_ge2 : ∀ k : ℕ, 2 ≤ αSeq k := fun k ↦ by
    have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    dsimp only [αSeq]; linarith
  have hobj_grad : ∀ x : EuclideanSpace ℝ (Fin 1), ∇ P.obj x = 0 := fun x ↦ by
    change ∇ (fun _ : EuclideanSpace ℝ (Fin 1) ↦ (0 : ℝ)) x = 0
    simp
  have he₀_0 : e₀ 0 = 1 := by simp [e₀]
  have hseq : IsPenaltyAlgSequence P pen α₀ β αSeq εSeq xSeq ySeq
      (fun _ ↦ Fin.elim0) (fun _ ↦ Fin.elim0) νxSeq νySeq := by
    refine ⟨by norm_num, by norm_num, fun _ ↦ rfl, fun k ↦ by positivity,
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num), fun k ↦ ?_⟩
    have hε_nn : 0 ≤ εSeq k := by positivity
    by_cases hk : k % 2 = 1
    · refine ⟨fun i ↦ by rw [Subsingleton.elim i 0]; simp [xSeq, hk, he₀_0],
        fun i ↦ by simp [ySeq, hk], fun i ↦ Fin.elim0 i,
        fun i ↦ by simp [νxSeq, hk],
        fun i ↦ by simp only [νySeq, hk, ↓reduceIte]; linarith [hα_ge2 k],
        ?_, ?_, fun i ↦ Fin.elim0 i, ?_, fun i ↦ ?_, fun i ↦ ?_⟩
      · simp [hobj_grad, xSeq, ySeq, νxSeq, hk, hε_nn]
      · have hzero_v : ∇ (penaltyFun pen) (ySeq k) -
            (∑ r : Fin 1, νySeq k r • EuclideanSpace.single r (1 : ℝ)) + αSeq k • xSeq k = 0 := by
          ext i; rw [Subsingleton.elim i 0]
          rw [PiLp.add_apply, PiLp.sub_apply,
            gradient_penaltyFun_apply pen (ySeq k) (fun r ↦ (hdiff r) _) 0]
          simp only [PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply, sum_single_coord_apply',
            ySeq, xSeq, νySeq, hk, ↓reduceIte, pen, deriv_quadPenaltyB, he₀_0, mul_one]
          ring
        rw [hzero_v, norm_zero]; exact hε_nn
      · rw [Subsingleton.elim (WithLp.toLp 2 (fun j : Fin 0 ↦ P.eqCon j (xSeq k))) 0, norm_zero]
        exact hε_nn
      · rw [Subsingleton.elim i 0]; simp [xSeq, νxSeq, hk, hε_nn]
      · rw [Subsingleton.elim i 0]; simp [ySeq, hk, hε_nn]
    · refine ⟨fun i ↦ by simp [xSeq, hk],
        fun i ↦ by rw [Subsingleton.elim i 0]; simp [ySeq, hk, he₀_0],
        fun i ↦ Fin.elim0 i,
        fun i ↦ by
          simp only [νxSeq, hk, ↓reduceIte]
          exact mul_nonneg (by linarith [hα_ge2 k]) (Real.sqrt_nonneg 2),
        fun i ↦ by simp [νySeq, hk], ?_, ?_, fun i ↦ Fin.elim0 i, ?_, fun i ↦ ?_, fun i ↦ ?_⟩
      · have hzero_v : ∇ P.obj (xSeq k) +
            (∑ i : Fin 0, (Fin.elim0 i : ℝ) • ∇ (P.ineqCon i) (xSeq k)) +
            (∑ j : Fin 0, (Fin.elim0 j : ℝ) • ∇ (P.eqCon j) (xSeq k)) -
            (∑ r : Fin 1, νxSeq k r • EuclideanSpace.single r (1 : ℝ)) + αSeq k • ySeq k = 0 := by
          ext i; rw [Subsingleton.elim i 0]
          simp only [hobj_grad, Finset.univ_eq_empty, Finset.sum_empty, add_zero,
            PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply,
            sum_single_coord_apply', ySeq, νxSeq, hk, ↓reduceIte, he₀_0]
          ring
        rw [hzero_v, norm_zero]; exact hε_nn
      · have hzero_v : ∇ (penaltyFun pen) (ySeq k) -
            (∑ r : Fin 1, νySeq k r • EuclideanSpace.single r (1 : ℝ)) + αSeq k • xSeq k = 0 := by
          ext i; rw [Subsingleton.elim i 0]
          rw [PiLp.add_apply, PiLp.sub_apply,
            gradient_penaltyFun_apply pen (ySeq k) (fun r ↦ (hdiff r) _) 0]
          simp only [PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply, sum_single_coord_apply',
            ySeq, xSeq, νySeq, hk, ↓reduceIte, pen, deriv_quadPenaltyB, he₀_0, mul_one]
          ring
        rw [hzero_v, norm_zero]; exact hε_nn
      · rw [Subsingleton.elim (WithLp.toLp 2 (fun j : Fin 0 ↦ P.eqCon j (xSeq k))) 0, norm_zero]
        exact hε_nn
      · rw [Subsingleton.elim i 0]; simp [xSeq, hk, hε_nn]
      · rw [Subsingleton.elim i 0]; simp [ySeq, νySeq, hk, hε_nn]
  have hφ_mono : StrictMono φ := fun a b hab ↦ by dsimp only [φ]; omega
  have hx_sub : Tendsto (fun k ↦ xSeq (φ k)) atTop (𝓝 e₀) :=
    tendsto_const_nhds.congr fun k ↦ by
      have hmod : (2 * k + 1) % 2 = 1 := by omega
      simp [xSeq, φ, hmod]
  have hεα : Tendsto (fun k ↦ εSeq k * αSeq k) atTop (𝓝 0) := by
    have heq : (fun k : ℕ ↦ εSeq k * αSeq k) = fun k : ℕ ↦ 2 * (1 / 2 : ℝ) ^ k := funext fun k ↦ by
      dsimp only [εSeq, αSeq]; rw [← mul_assoc, mul_comm _ 2, mul_assoc, ← mul_pow]; norm_num
    rw [heq]
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
      (by norm_num) (by norm_num)).const_mul 2
  have heven : Tendsto (fun k ↦ ySeq (2 * k) 0 * αSeq (2 * k)) atTop atTop := by
    have heq : (fun k : ℕ ↦ ySeq (2 * k) 0 * αSeq (2 * k)) =
        fun k : ℕ ↦ (2 * Real.sqrt 2) * (4 : ℝ) ^ k := funext fun k ↦ by
      have hmod : (2 * k) % 2 = 0 := Nat.mul_mod_right 2 k
      simp only [ySeq, αSeq, hmod, Nat.zero_ne_one, ↓reduceIte, PiLp.smul_apply,
        smul_eq_mul, he₀_0, mul_one]
      rw [show (2 : ℝ) ^ (2 * k) = ((2 : ℝ) ^ 2) ^ k by rw [pow_mul]]
      norm_num; ring
    rw [heq]
    exact (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 4)).const_mul_atTop
      (mul_pos two_pos (Real.sqrt_pos.2 (by norm_num)))
  refine ⟨P, pen, s, α₀, β, αSeq, εSeq, xSeq, ySeq, fun _ ↦ Fin.elim0, fun _ ↦ Fin.elim0,
    νxSeq, νySeq, φ, e₀, hpen, hdiff, hseq, hφ_mono, hx_sub, ?_, hεα, heven, ?_⟩
  · simp [mem_zeroIndices_iff, he₀_0]
  · intro hfull
    have h2_mono : StrictMono (fun k : ℕ ↦ 2 * k) :=
      fun a b hab ↦ Nat.mul_lt_mul_of_pos_left hab two_pos
    have hsub0 : Tendsto (fun k ↦ ySeq (2 * k) 0 * αSeq (2 * k)) atTop (𝓝 0) :=
      hfull.comp h2_mono.tendsto_atTop
    exact not_tendsto_atTop_of_tendsto_nhds hsub0 heven

end AlgorithmConvergence

end SparseProgram

end Papers.arxiv_2312_15706
