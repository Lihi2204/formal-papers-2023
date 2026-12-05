module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xi Chen, Binghui Peng, "Memory-Query
   Tradeoffs for Randomized Convex Optimization", arXiv:2306.12534v1,
   https://arxiv.org/abs/2306.12534v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_12534.HardInstance

import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Papers.arxiv_2306_12534.Concentration

/-!
# Probabilistic Correlation-Time and Objective-Value Bounds (Section 3)

This module proves the four probabilistic lemmas of Section 3 of Xi Chen and Binghui Peng,
*Memory-Query Tradeoffs for Randomized Convex Optimization* (`arXiv:2306.12534`,
`main.tex:650-916`):

- `corrTime_monotone_high_prob` (Lemma \ref{lem:first-time}, `main.tex:650-747`): monotonicity
  $t_1 \le t_2 \le \dots \le t_N$ holds with high probability over $\mathbf{V}$.
- `hardObj_inf_le_high_prob` (Lemma \ref{lem:obj-value}, `main.tex:807-862`): high-probability
  upper bound on the minimum value $\min_{\mathbf{x} \in \mathbb{B}^d} F(\mathbf{x})$.
- `corrTime_last_le_high_prob` (Lemma \ref{lem:success}, `main.tex:867-893`): any accurate
  algorithm must reach correlation time $t_N < T$ with high probability.
- `exists_index_small_corrTime_gap` (Lemma \ref{lem:gap}, `main.tex:898-915`): existence of an
  index $i$ with correlation-time gap $t_{i+1} - t_i \le 20 T / N$ with probability at least
  $3 / 5$.
-/

public section

noncomputable section

open Metric ProbabilityTheory Real Set
open scoped BigOperators InnerProductSpace Matrix

namespace Papers.arxiv_2306_12534

/-! ### 1. Lemma 3.2 (`lem:first-time`): Ordering of Correlation Times -/

/-- **Lemma \ref{lem:first-time} (`main.tex:650-747`)**: for any fixed sign matrix `A` and
deterministic algorithm `alg`, the probability (over `V`) that `t_1 ≤ t_2 ≤ ... ≤ t_N` fails
is at most `T * N * 2 * exp (-d * (γ / 4)^2 / 2)`. -/
theorem corrTime_monotone_high_prob {d S T N : ℕ} (hd : 2 ≤ d)
    (alg : DetConvexOptAlg d S T) (A : SignMatrix (d / 2) d) {γ L : ℝ}
    (hγ : 0 < γ) (hL : 0 < L) :
    uniformProb (fun V : Fin N → Fin d → Bool =>
      ¬ ∀ i j : Fin N, i ≤ j → corrTime alg A V γ L i ≤ corrTime alg A V γ L j) ≤
      (T : ℝ) * (N : ℝ) * (2 * Real.exp (-((d : ℝ) * (γ / 4) ^ 2 / 2))) := by
  classical
  let badPair : Fin T × Fin N → (Fin N → Fin d → Bool) → Prop := fun p V =>
    ∃ hi : p.2.1 + 1 < N,
      (∀ τ : Fin T, τ.1 < p.1.1 → ¬ IsCorrRound alg A V γ L p.2 τ) ∧
      (∀ τ : Fin T, τ.1 < p.1.1 → ¬ IsCorrRound alg A V γ L ⟨p.2.1 + 1, hi⟩ τ) ∧
      IsCorrRound alg A V γ L ⟨p.2.1 + 1, hi⟩ p.1
  have hcover : ∀ V : Fin N → Fin d → Bool,
      (¬ ∀ i j : Fin N, i ≤ j → corrTime alg A V γ L i ≤ corrTime alg A V γ L j) →
      ∃ p ∈ (Finset.univ : Finset (Fin T × Fin N)), badPair p V := by
    intro V hnot
    have hadj : ∃ i : Fin N, ∃ hi : i.1 + 1 < N,
        corrTime alg A V γ L ⟨i.1 + 1, hi⟩ < corrTime alg A V γ L i := by
      by_contra hall
      push Not at hall
      apply hnot
      intro i j hij
      have hstep : ∀ k : ℕ, ∀ (hi : i.1 + k < N),
          corrTime alg A V γ L i ≤ corrTime alg A V γ L ⟨i.1 + k, hi⟩ := by
        intro k
        induction k with
        | zero => intro _; exact le_rfl
        | succ k ih =>
            intro hk
            have hk' : i.1 + k < N := by omega
            exact (ih hk').trans (hall ⟨i.1 + k, hk'⟩ hk)
      have hdiff : i.1 + (j.1 - i.1) = j.1 := Nat.add_sub_of_le hij
      have hle := hstep (j.1 - i.1) (by omega)
      have hj_eq : (⟨i.1 + (j.1 - i.1), by omega⟩ : Fin N) = j := Fin.ext hdiff
      rwa [hj_eq] at hle
    obtain ⟨i, hi, hlt⟩ := hadj
    set i₁ : Fin N := ⟨i.1 + 1, hi⟩
    have hne_top : corrTime alg A V γ L i₁ ≠ ⊤ := ne_top_of_lt hlt
    obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp hne_top
    obtain ⟨hkT, hcorr_k, hbefore_k⟩ := isCorrRound_of_corrTime_eq alg A V γ L i₁ hk.symm
    refine ⟨(⟨k, hkT⟩, i), Finset.mem_univ _, hi, ?_, hbefore_k, hcorr_k⟩
    intro τ hτ
    have hτ_lt : (τ.1 : WithTop ℕ) < corrTime alg A V γ L i := by
      calc
        (τ.1 : WithTop ℕ) < (k : WithTop ℕ) := WithTop.coe_lt_coe.mpr hτ
        _ = corrTime alg A V γ L i₁ := hk
        _ < corrTime alg A V γ L i := hlt
    exact not_isCorrRound_of_lt_corrTime alg A V γ L i hτ_lt
  have heach : ∀ p : Fin T × Fin N,
      uniformProb (badPair p) ≤ 2 * Real.exp (-((d : ℝ) * (γ / 4) ^ 2 / 2)) := by
    intro ⟨t, i⟩
    by_cases hi : i.1 + 1 < N
    · set i₁ : Fin N := ⟨i.1 + 1, hi⟩
      let e : (Fin N → Fin d → Bool) ≃
          ((Fin d → Bool) × ({j : Fin N // j ≠ i₁} → Fin d → Bool)) :=
        { toFun := fun V => (V i₁, fun j => V j.1)
          invFun := fun q j => if h : j = i₁ then q.1 else q.2 ⟨j, h⟩
          left_inv := fun V => by
            funext j; dsimp only; split_ifs with h
            · subst h; rfl
            · rfl
          right_inv := fun ⟨v, Vrest⟩ =>
            Prod.ext (by simp) (funext fun j => by simp [j.2]) }
      let xStar : ({j : Fin N // j ≠ i₁} → Fin d → Bool) → EuclideanSpace ℝ (Fin d) :=
        fun Vrest =>
          let V₀ := e.symm (fun _ => false, Vrest)
          alg.queryAt (hardObjWithout A V₀ γ L i₁) (hardSubgradWithout A V₀ γ L i₁) t
      have hxStar_ball : ∀ Vrest, ‖xStar Vrest‖ ≤ 1 := fun Vrest =>
        mem_unitBall_iff.mp <| alg.queryAt_mem_ball
          (hardObjWithout A (e.symm (fun _ => false, Vrest)) γ L i₁)
          (hardSubgradWithout A (e.symm (fun _ => false, Vrest)) γ L i₁) t
      have himp : ∀ V : Fin N → Fin d → Bool,
          badPair (t, i) V →
          γ / 4 ≤ |⟪rademacherSphereVec d (e V).1, xStar (e V).2⟫_ℝ| := by
        intro V ⟨hi', hni, hni1, hcorr⟩
        have hV_agree : ∀ j : Fin N, j ≠ i₁ → V j = e.symm (fun _ => false, (e V).2) j := by
          intro j hj; simp [e, hj]
        have hmem_eq : alg.memAt (hardObj A V γ L) (hardSubgrad A V γ L) t.1 (Nat.le_of_lt t.2) =
            alg.memAt (hardObjWithout A (e.symm (fun _ => false, (e V).2)) γ L i₁)
              (hardSubgradWithout A (e.symm (fun _ => false, (e V).2)) γ L i₁)
              t.1 (Nat.le_of_lt t.2) := by
          apply alg.memAt_congr t.1 (Nat.le_of_lt t.2)
          intro τ hτ
          have hball := alg.queryAt_mem_ball (hardObj A V γ L) (hardSubgrad A V γ L) τ
          have hni_τ := (isCorrRound_iff alg A V γ L i τ).not.mp (hni τ hτ)
          have hni1_τ := (isCorrRound_iff alg A V γ L ⟨i.1 + 1, hi'⟩ τ).not.mp (hni1 τ hτ)
          have hclaim := no_subgradient_before_corrTime hd A V hγ hL i hi' hball hni_τ hni1_τ
          have hcongr := hardObjWithout_congr A γ L i₁ hV_agree
            (alg.queryAt (hardObj A V γ L) (hardSubgrad A V γ L) τ)
          exact ⟨hclaim.2.1.trans hcongr.1, hclaim.2.2.trans hcongr.2⟩
        have hx_eq : alg.queryAt (hardObj A V γ L) (hardSubgrad A V γ L) t = xStar (e V).2 := by
          dsimp only [xStar]
          rw [DetConvexOptAlg.queryAt_eq, DetConvexOptAlg.queryAt_eq, hmem_eq]
        have hcorr' : γ / 4 ≤ |⟪rademacherSphereVec d (V i₁),
            alg.queryAt (hardObj A V γ L) (hardSubgrad A V γ L) t⟫_ℝ| :=
          ((isCorrRound_iff alg A V γ L i₁ t).mp hcorr).2
        change γ / 4 ≤ |⟪rademacherSphereVec d (V i₁), xStar (e V).2⟫_ℝ|
        rwa [← hx_eq]
      have hslice : ∀ Vrest : {j : Fin N // j ≠ i₁} → Fin d → Bool,
          (countPred (fun v : Fin d → Bool =>
            γ / 4 ≤ |⟪rademacherSphereVec d v, xStar Vrest⟫_ℝ|) : ℝ) ≤
            (2 * Real.exp (-((d : ℝ) * (γ / 4) ^ 2 / 2))) *
              (Fintype.card (Fin d → Bool) : ℝ) := by
        intro Vrest
        have htail := rademacherSphere_inner_tail_of_norm_le_one (by omega : 0 < d)
          (hxStar_ball Vrest) (t := γ / 4) (by linarith)
        rw [uniformProb_eq_div] at htail
        have hcpos : (0 : ℝ) < Fintype.card (Fin d → Bool) := Nat.cast_pos.mpr Fintype.card_pos
        exact (div_le_iff₀ hcpos).mp htail
      have hprob_le : uniformProb (fun V : Fin N → Fin d → Bool =>
          γ / 4 ≤ |⟪rademacherSphereVec d (e V).1, xStar (e V).2⟫_ℝ|) ≤
          2 * Real.exp (-((d : ℝ) * (γ / 4) ^ 2 / 2)) := by
        rw [uniformProb_eq_div, countPred_eq_card_filter]
        have hcard_sum : (Finset.univ.filter fun V : Fin N → Fin d → Bool =>
            γ / 4 ≤ |⟪rademacherSphereVec d (e V).1, xStar (e V).2⟫_ℝ|).card =
            ∑ Vrest : {j : Fin N // j ≠ i₁} → Fin d → Bool,
              countPred (fun v : Fin d → Bool =>
                γ / 4 ≤ |⟪rademacherSphereVec d v, xStar Vrest⟫_ℝ|) := by
          simp_rw [countPred_eq_card_filter]
          rw [← Finset.card_sigma]
          refine Finset.card_bij (fun V _ => ⟨(e V).2, (e V).1⟩) (fun V hV => ?_)
            (fun a b _ _ h => e.injective (Prod.ext (by simpa using congrArg Sigma.snd h)
              (congrArg Sigma.fst h)))
            (fun p hp => ?_)
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hV
            exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hV⟩⟩
          · simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_filter] at hp
            refine ⟨e.symm (p.2, p.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
            · simpa using hp
            · ext <;> simp
        rw [hcard_sum, Nat.cast_sum, Fintype.card_congr e, Fintype.card_prod, Nat.cast_mul]
        have htot : (0 : ℝ) < (Fintype.card (Fin d → Bool) : ℝ) *
            (Fintype.card ({j : Fin N // j ≠ i₁} → Fin d → Bool) : ℝ) := by positivity
        rw [div_le_iff₀ htot]
        calc
          ∑ Vrest : {j : Fin N // j ≠ i₁} → Fin d → Bool,
              (countPred (fun v : Fin d → Bool =>
                γ / 4 ≤ |⟪rademacherSphereVec d v, xStar Vrest⟫_ℝ|) : ℝ)
              ≤ ∑ _Vrest : {j : Fin N // j ≠ i₁} → Fin d → Bool,
                  (2 * Real.exp (-((d : ℝ) * (γ / 4) ^ 2 / 2))) *
                    (Fintype.card (Fin d → Bool) : ℝ) :=
                Finset.sum_le_sum fun Vrest _ => hslice Vrest
          _ = 2 * Real.exp (-((d : ℝ) * (γ / 4) ^ 2 / 2)) *
                ((Fintype.card (Fin d → Bool) : ℝ) *
                  (Fintype.card ({j : Fin N // j ≠ i₁} → Fin d → Bool) : ℝ)) := by
                rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
      exact (uniformProb_mono himp).trans hprob_le
    · have hfalse : ∀ V : Fin N → Fin d → Bool, badPair (t, i) V ↔ False := by
        intro V
        simp only [badPair, iff_false]
        rintro ⟨hi', _⟩
        exact hi hi'
      rw [uniformProb_congr hfalse, uniformProb_const_false]
      positivity
  calc
    uniformProb (fun V : Fin N → Fin d → Bool =>
        ¬ ∀ i j : Fin N, i ≤ j → corrTime alg A V γ L i ≤ corrTime alg A V γ L j)
        ≤ uniformProb (fun V => ∃ p ∈ (Finset.univ : Finset (Fin T × Fin N)), badPair p V) :=
          uniformProb_mono hcover
    _ ≤ ∑ p ∈ (Finset.univ : Finset (Fin T × Fin N)), uniformProb (badPair p) :=
          uniformProb_exists_le _ _
    _ ≤ ∑ _p ∈ (Finset.univ : Finset (Fin T × Fin N)),
          (2 * Real.exp (-((d : ℝ) * (γ / 4) ^ 2 / 2))) :=
          Finset.sum_le_sum fun p _ => heach p
    _ = (T : ℝ) * (N : ℝ) * (2 * Real.exp (-((d : ℝ) * (γ / 4) ^ 2 / 2))) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
            Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]

/-! ### 2. Lemma 3.4 (`lem:obj-value`): Upper Bound on Optimal Objective Value -/

/-- **Lemma \ref{lem:obj-value} (`main.tex:807-862`)**: for any fixed sign matrix
`A : SignMatrix (d / 2) d`, with high probability over `V : Fin N → Fin d → Bool`, the minimum
value of `hardObj A V γ L` on `unitBall d` is at most
`-(1 / (√d * L)) * (1 / (√N * (log d)^2))`. -/
theorem hardObj_inf_le_high_prob {d N : ℕ} (hd : 2 ≤ d) (hN : 1 ≤ N)
    (A : SignMatrix (d / 2) d) {γ L : ℝ} (hγ : 0 < γ) (hL : 0 < L)
    (hlog : 5 ≤ Real.log d)
    (hparam1 : Real.log d / Real.sqrt d ≤ 1 / 20)
    (hparam2 : Real.sqrt N * (Real.log d) ^ 2 / Real.sqrt d ≤ 1 / 4) :
    uniformProb (fun V : Fin N → Fin d → Bool =>
      ¬ (sInf (hardObj A V γ L '' unitBall d) ≤
        -((Real.sqrt d * L)⁻¹ * (Real.sqrt N * (Real.log d) ^ 2)⁻¹))) ≤
      (N : ℝ) * (2 * Real.exp (-(1 / 3200 : ℝ) *
          min ((Real.log d) ^ 2 / 16) (Real.sqrt d * Real.log d / 4)) +
        2 * (d : ℝ) * Real.exp (-((Real.log d) ^ 2 / 2)) +
        2 * Real.exp (-((Real.log d) ^ 2 / 2))) +
      2 * (d : ℝ) * Real.exp (-((Real.log d) ^ 2 / 2)) := by
  classical
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
  have hsqrt_d : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd_pos
  have hsqrt_N : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN_pos
  have hlog_pos : 0 < Real.log d := by linarith
  let rowSpan : Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
    Submodule.span ℝ (Set.range (rowVec A))
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin d)) := rowSpanᗮ
  have hrow_dim : Module.finrank ℝ rowSpan ≤ d / 2 := by
    have h1 := finrank_span_le_card (R := ℝ) (Set.range (rowVec A))
    have h2 : (Set.range (rowVec A)).toFinset.card ≤ d / 2 := by
      rw [Set.toFinset_range]
      exact Finset.card_image_le.trans (by simp)
    simpa [rowSpan] using h1.trans h2
  set r := Module.finrank ℝ W
  have hr_ge : d - d / 2 ≤ r := by
    have hsum : Module.finrank ℝ rowSpan + r = d := by
      simpa [r, W] using Submodule.finrank_add_finrank_orthogonal rowSpan
    omega
  have hr_pos : 1 ≤ r := by omega
  have hr_le_d : r ≤ d := by
    have := Submodule.finrank_le W
    simpa using this
  have hr_half : (1 / 2 : ℝ) ≤ (r : ℝ) / (d : ℝ) := by
    rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) hd_pos, one_mul]
    have h2r : d ≤ r * 2 := by omega
    exact_mod_cast h2r
  let bW : OrthonormalBasis (Fin r) ℝ W := stdOrthonormalBasis ℝ W
  let U : Matrix (Fin d) (Fin r) ℝ := Matrix.of fun a j => (bW j : EuclideanSpace ℝ (Fin d)) a
  have hU_orth : Uᵀ * U = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, U, Matrix.of_apply, Matrix.one_apply]
    have hdot : ∑ a : Fin d, (bW i : EuclideanSpace ℝ (Fin d)) a *
        (bW j : EuclideanSpace ℝ (Fin d)) a =
        ⟪(bW i : EuclideanSpace ℝ (Fin d)), (bW j : EuclideanSpace ℝ (Fin d))⟫_ℝ := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    rw [hdot]
    have hor := orthonormal_iff_ite.mp bW.orthonormal i j
    simpa [Submodule.coe_inner] using hor
  have hproj_norm_sq : ∀ v : EuclideanSpace ℝ (Fin d),
      ‖W.starProjection v‖ ^ 2 =
        ‖(EuclideanSpace.equiv (Fin r) ℝ).symm (Uᵀ *ᵥ v.ofLp)‖ ^ 2 := by
    intro v
    let w : W := ⟨W.starProjection v, Submodule.starProjection_apply_mem W v⟩
    have hsq1 : ‖W.starProjection v‖ ^ 2 =
        ∑ j : Fin r, ⟪(bW j : EuclideanSpace ℝ (Fin d)), v⟫_ℝ ^ 2 := by
      have hnorm_w : ‖W.starProjection v‖ = ‖bW.repr w‖ := by
        calc
          ‖W.starProjection v‖ = ‖w‖ := rfl
          _ = ‖bW.repr w‖ := (bW.repr.norm_map w).symm
      rw [hnorm_w, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Real.norm_eq_abs, sq_abs, bW.repr_apply_apply w j]
      congr 1
      change ⟪(bW j : EuclideanSpace ℝ (Fin d)), W.starProjection v⟫_ℝ = _
      rw [← Submodule.inner_starProjection_left_eq_right,
        Submodule.starProjection_eq_self_iff.mpr (Submodule.coe_mem (bW j))]
    rw [hsq1, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Real.norm_eq_abs, sq_abs]
    congr 1
    change ⟪(bW j : EuclideanSpace ℝ (Fin d)), v⟫_ℝ = (Uᵀ *ᵥ v.ofLp) j
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, U, Matrix.of_apply,
      PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  let badNorm : (Fin N → Fin d → Bool) → Prop := fun V =>
    Real.sqrt N * Real.log d < ‖∑ j : Fin N, rademacherSphereVec d (V j)‖
  let badProj : Fin N → (Fin N → Fin d → Bool) → Prop := fun i V =>
    ‖W.starProjection (rademacherSphereVec d (V i))‖ ^ 2 < 1 / 2 - Real.log d / Real.sqrt d
  let badRestNorm : Fin N → (Fin N → Fin d → Bool) → Prop := fun i V =>
    Real.sqrt N * Real.log d <
      ‖∑ j ∈ Finset.univ.erase i, rademacherSphereVec d (V j)‖
  let badCross : Fin N → (Fin N → Fin d → Bool) → Prop := fun i V =>
    (Real.log d / Real.sqrt d) *
        ‖W.starProjection (∑ j ∈ Finset.univ.erase i, rademacherSphereVec d (V j))‖ <
      |⟪rademacherSphereVec d (V i),
        W.starProjection (∑ j ∈ Finset.univ.erase i, rademacherSphereVec d (V j))⟫_ℝ|
  have hdet : ∀ V : Fin N → Fin d → Bool,
      (¬ (sInf (hardObj A V γ L '' unitBall d) ≤
        -((Real.sqrt d * L)⁻¹ * (Real.sqrt N * (Real.log d) ^ 2)⁻¹))) →
      badNorm V ∨ (∃ i ∈ (Finset.univ : Finset (Fin N)),
        badProj i V ∨ badRestNorm i V ∨ badCross i V) := by
    intro V hfail
    by_contra hgood
    dsimp only [badNorm, badProj, badRestNorm, badCross] at hgood
    push Not at hgood
    obtain ⟨hnorm_le, hall⟩ := hgood
    let x : EuclideanSpace ℝ (Fin d) :=
      -((Real.sqrt N * Real.log d)⁻¹ •
        W.starProjection (∑ j : Fin N, rademacherSphereVec d (V j)))
    have hx_ball : x ∈ unitBall d := by
      rw [mem_unitBall_iff]
      simp only [x, norm_neg, norm_smul, norm_inv,
        Real.norm_of_nonneg (mul_nonneg hsqrt_N.le hlog_pos.le)]
      have hproj_le : ‖W.starProjection (∑ j : Fin N, rademacherSphereVec d (V j))‖ ≤
          ‖∑ j : Fin N, rademacherSphereVec d (V j)‖ :=
        Submodule.norm_starProjection_apply_le _ _
      rw [inv_mul_eq_div, div_le_one (mul_pos hsqrt_N hlog_pos)]
      exact hproj_le.trans hnorm_le
    have hAx0 : matMulInfNorm A x = 0 := by
      apply le_antisymm _ (matMulInfNorm_nonneg A x)
      rw [matMulInfNorm_le_iff A x le_rfl]
      intro j
      have hmemW : x ∈ W :=
        Submodule.neg_mem W (Submodule.smul_mem W _ (Submodule.coe_mem _))
      have hrow_mem : rowVec A j ∈ rowSpan := Submodule.subset_span ⟨j, rfl⟩
      have h0 : ⟪rowVec A j, x⟫_ℝ = 0 := hmemW (rowVec A j) hrow_mem
      simp [h0]
    have hnem_le : nemMax V γ x ≤ -((Real.sqrt N * (Real.log d) ^ 2)⁻¹) := by
      rw [nemMax_le_iff hN]
      intro i
      obtain ⟨hproj_i, hrest_i, hcross_i⟩ := hall i (Finset.mem_univ i)
      have hsplit : ∑ j : Fin N, rademacherSphereVec d (V j) =
          rademacherSphereVec d (V i) + ∑ j ∈ Finset.univ.erase i, rademacherSphereVec d (V j) :=
        (Finset.add_sum_erase Finset.univ (fun j => rademacherSphereVec d (V j))
          (Finset.mem_univ i)).symm
      have hinner_eq : ⟪rademacherSphereVec d (V i), x⟫_ℝ =
          -((Real.sqrt N * Real.log d)⁻¹ *
            (‖W.starProjection (rademacherSphereVec d (V i))‖ ^ 2 +
              ⟪rademacherSphereVec d (V i),
                W.starProjection (∑ j ∈ Finset.univ.erase i, rademacherSphereVec d (V j))⟫_ℝ)) := by
        simp only [x, inner_neg_right, inner_smul_right, hsplit, map_add, inner_add_right]
        congr 3
        have hidem : W.starProjection (W.starProjection (rademacherSphereVec d (V i))) =
            W.starProjection (rademacherSphereVec d (V i)) :=
          Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem W _)
        calc
          ⟪rademacherSphereVec d (V i), W.starProjection (rademacherSphereVec d (V i))⟫_ℝ
              = ⟪rademacherSphereVec d (V i),
                  W.starProjection (W.starProjection (rademacherSphereVec d (V i)))⟫_ℝ := by
                rw [hidem]
          _ = ⟪W.starProjection (rademacherSphereVec d (V i)),
                W.starProjection (rademacherSphereVec d (V i))⟫_ℝ :=
                (Submodule.inner_starProjection_left_eq_right W _ _).symm
          _ = ‖W.starProjection (rademacherSphereVec d (V i))‖ ^ 2 :=
                real_inner_self_eq_norm_sq _
      have hcross_bound : |⟪rademacherSphereVec d (V i),
          W.starProjection (∑ j ∈ Finset.univ.erase i, rademacherSphereVec d (V j))⟫_ℝ| ≤
          1 / 4 := by
        have hproj_rest :
            ‖W.starProjection (∑ j ∈ Finset.univ.erase i, rademacherSphereVec d (V j))‖ ≤
            Real.sqrt N * Real.log d :=
          (Submodule.norm_starProjection_apply_le _ _).trans hrest_i
        calc
          |⟪rademacherSphereVec d (V i),
              W.starProjection (∑ j ∈ Finset.univ.erase i, rademacherSphereVec d (V j))⟫_ℝ|
              ≤ (Real.log d / Real.sqrt d) *
                  ‖W.starProjection (∑ j ∈ Finset.univ.erase i, rademacherSphereVec d (V j))‖ :=
                hcross_i
          _ ≤ (Real.log d / Real.sqrt d) * (Real.sqrt N * Real.log d) :=
                mul_le_mul_of_nonneg_left hproj_rest (div_nonneg hlog_pos.le hsqrt_d.le)
          _ = Real.sqrt N * (Real.log d) ^ 2 / Real.sqrt d := by ring
          _ ≤ 1 / 4 := hparam2
      have hsum_ge : (1 / 5 : ℝ) ≤ ‖W.starProjection (rademacherSphereVec d (V i))‖ ^ 2 +
          ⟪rademacherSphereVec d (V i),
            W.starProjection (∑ j ∈ Finset.univ.erase i, rademacherSphereVec d (V j))⟫_ℝ := by
        linarith [(abs_le.mp hcross_bound).1, hproj_i, hparam1]
      have hinner_le : ⟪rademacherSphereVec d (V i), x⟫_ℝ ≤
          -((Real.sqrt N * (Real.log d) ^ 2)⁻¹) := by
        rw [hinner_eq]
        have h1 : (Real.sqrt N * (Real.log d) ^ 2)⁻¹ ≤
            (Real.sqrt N * Real.log d)⁻¹ * (1 / 5) := by
          have heq : (Real.sqrt N * (Real.log d) ^ 2)⁻¹ =
              (Real.sqrt N * Real.log d)⁻¹ * (Real.log d)⁻¹ := by
            field_simp [hsqrt_N.ne', hlog_pos.ne']
          rw [heq]
          refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (mul_nonneg hsqrt_N.le hlog_pos.le))
          rw [inv_le_comm₀ hlog_pos (by norm_num : (0 : ℝ) < 1 / 5)]
          norm_num; exact hlog
        have h2 : (Real.sqrt N * Real.log d)⁻¹ * (1 / 5) ≤
            (Real.sqrt N * Real.log d)⁻¹ *
              (‖W.starProjection (rademacherSphereVec d (V i))‖ ^ 2 +
                ⟪rademacherSphereVec d (V i),
                  W.starProjection (∑ j ∈ Finset.univ.erase i, rademacherSphereVec d (V j))⟫_ℝ) :=
          mul_le_mul_of_nonneg_left hsum_ge (inv_nonneg.mpr (mul_nonneg hsqrt_N.le hlog_pos.le))
        linarith
      rw [nemTerm_eq]
      have hi_pos : (0 : ℝ) ≤ ((i.1 + 1 : ℕ) : ℝ) * γ := by positivity
      linarith
    have hFx_le : hardObj A V γ L x ≤
        -((Real.sqrt d * L)⁻¹ * (Real.sqrt N * (Real.log d) ^ 2)⁻¹) := by
      rw [hardObj_eq, projTerm_eq, hAx0, mul_zero, zero_sub]
      have hneg1 : (-1 : ℝ) ≤ -((Real.sqrt N * (Real.log d) ^ 2)⁻¹) := by
        have hge1 : 1 ≤ Real.sqrt N * (Real.log d) ^ 2 := by
          have hN1 : (1 : ℝ) ≤ Real.sqrt N := by
            have : (1 : ℝ) ≤ N := by exact_mod_cast hN
            simpa using Real.sqrt_le_sqrt this
          have hl2 : (1 : ℝ) ≤ (Real.log d) ^ 2 := by nlinarith
          nlinarith
        linarith [inv_le_one_of_one_le₀ hge1]
      have hmax_le : max (-1) (nemMax V γ x) ≤ -((Real.sqrt N * (Real.log d) ^ 2)⁻¹) :=
        max_le hneg1 hnem_le
      have hmul := mul_le_mul_of_nonneg_left hmax_le
        (inv_nonneg.mpr (mul_nonneg hsqrt_d.le hL.le))
      linarith
    have hbdd : BddBelow (hardObj A V γ L '' unitBall d) := by
      refine ⟨-((Real.sqrt d * L)⁻¹), ?_⟩
      rintro _ ⟨y, _, rfl⟩
      rw [hardObj_eq, projTerm_eq]
      have h1 : (-1 : ℝ) ≤ L * matMulInfNorm A y - 1 := by
        linarith [mul_nonneg hL.le (matMulInfNorm_nonneg A y)]
      have h2 : (-1 : ℝ) ≤ max (L * matMulInfNorm A y - 1) (nemMax V γ y) :=
        h1.trans (le_max_left _ _)
      have hmul := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr (mul_nonneg hsqrt_d.le hL.le))
      linarith
    have hinf_le : sInf (hardObj A V γ L '' unitBall d) ≤ hardObj A V γ L x :=
      csInf_le hbdd ⟨x, hx_ball, rfl⟩
    exact hfail (hinf_le.trans hFx_le)
  have hbadNorm : uniformProb badNorm ≤ 2 * (d : ℝ) * Real.exp (-((Real.log d) ^ 2 / 2)) := by
    have h := rademacher_sum_norm_tail (d := d) (m := N) (by omega) hN
      (t := Real.sqrt N * Real.log d) (mul_nonneg hsqrt_N.le hlog_pos.le)
    refine (uniformProb_mono fun V hV => hV.le).trans (h.trans_eq ?_)
    congr 2; rw [mul_pow, Real.sq_sqrt hN_pos.le]; field_simp [hN_pos.ne']
  have hbadProj : ∀ i : Fin N, uniformProb (badProj i) ≤
      2 * Real.exp (-(1 / 3200 : ℝ) *
        min ((Real.log d) ^ 2 / 16) (Real.sqrt d * Real.log d / 4)) := by
    intro i
    let e : (Fin N → Fin d → Bool) ≃ ((Fin d → Bool) × ({j : Fin N // j ≠ i} → Fin d → Bool)) :=
      { toFun := fun V => (V i, fun j => V j.1)
        invFun := fun q j => if h : j = i then q.1 else q.2 ⟨j, h⟩
        left_inv := fun V => by
          funext j; dsimp only; split_ifs with h
          · subst h; rfl
          · rfl
        right_inv := fun ⟨v, Vrest⟩ =>
          Prod.ext (by simp) (funext fun j => by simp [j.2]) }
    have hmarg : uniformProb (badProj i) =
        uniformProb (fun v : Fin d → Bool =>
          ‖W.starProjection (rademacherSphereVec d v)‖ ^ 2 < 1 / 2 - Real.log d / Real.sqrt d) := by
      let q : (Fin d → Bool) → Prop := fun v =>
        ‖W.starProjection (rademacherSphereVec d v)‖ ^ 2 < 1 / 2 - Real.log d / Real.sqrt d
      have hp : ∀ V : Fin N → Fin d → Bool, badProj i V ↔ q (e V).1 := fun _ => Iff.rfl
      rw [uniformProb_congr hp, uniformProb_eq_div, uniformProb_eq_div,
        countPred_eq_card_filter, countPred_eq_card_filter]
      have hcard_bij : (Finset.univ.filter fun V : Fin N → Fin d → Bool => q (e V).1).card =
          (Finset.univ.filter q).card * Fintype.card ({j : Fin N // j ≠ i} → Fin d → Bool) := by
        rw [← Finset.card_univ (α := {j : Fin N // j ≠ i} → Fin d → Bool), ← Finset.card_product]
        refine Finset.card_bij (fun V _ => e V) (fun V hV => ?_)
          (fun _ _ _ _ h => e.injective h) (fun p hp => ?_)
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hV
          exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hV⟩,
            Finset.mem_univ _⟩
        · simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hp
          exact ⟨e.symm p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hp.1⟩,
            e.apply_symm_apply p⟩
      rw [hcard_bij, Fintype.card_congr e, Fintype.card_prod]
      push_cast
      have hne : (Fintype.card ({j : Fin N // j ≠ i} → Fin d → Bool) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      rw [mul_div_mul_right _ _ hne]
    rw [hmarg]
    have hconc := rademacher_projection_concentration (by omega : 0 < d) hr_pos U hU_orth
      (t := Real.log d / Real.sqrt d) (div_nonneg hlog_pos.le hsqrt_d.le)
    have himp : ∀ v : Fin d → Bool,
        ‖W.starProjection (rademacherSphereVec d v)‖ ^ 2 < 1 / 2 - Real.log d / Real.sqrt d →
        Real.log d / Real.sqrt d ≤
          |‖(EuclideanSpace.equiv (Fin r) ℝ).symm (Uᵀ *ᵥ (rademacherSphereVec d v).ofLp)‖ ^ 2 -
            (r : ℝ) / (d : ℝ)| := by
      intro v hv
      rw [← hproj_norm_sq]
      exact le_trans (by linarith) (neg_le_abs _)
    refine ((uniformProb_mono himp).trans hconc).trans ?_
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
    have hmin_le : min ((Real.log d) ^ 2 / 16) (Real.sqrt d * Real.log d / 4) ≤
        min ((d : ℝ) ^ 2 * (Real.log d / Real.sqrt d) ^ 2 / (16 * r))
          ((d : ℝ) * (Real.log d / Real.sqrt d) / 4) := by
      refine le_min ?_ ?_
      · calc
          min ((Real.log d) ^ 2 / 16) (Real.sqrt d * Real.log d / 4)
              ≤ (Real.log d) ^ 2 / 16 := min_le_left _ _
          _ ≤ (d : ℝ) ^ 2 * (Real.log d / Real.sqrt d) ^ 2 / (16 * r) := by
                have hrew : (d : ℝ) ^ 2 * (Real.log d / Real.sqrt d) ^ 2 / (16 * r) =
                    (d : ℝ) * (Real.log d) ^ 2 / (16 * r) := by
                  rw [div_pow, Real.sq_sqrt hd_pos.le]; field_simp [hd_pos.ne']
                rw [hrew]
                have hr_r : (0 : ℝ) < r := by exact_mod_cast hr_pos
                have hrd : (r : ℝ) ≤ d := by exact_mod_cast hr_le_d
                rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 16) (by positivity)]
                nlinarith [sq_nonneg (Real.log d)]
      · calc
          min ((Real.log d) ^ 2 / 16) (Real.sqrt d * Real.log d / 4)
              ≤ Real.sqrt d * Real.log d / 4 := min_le_right _ _
          _ = (Real.sqrt d * Real.sqrt d) * (Real.log d / Real.sqrt d) / 4 := by
                field_simp [hsqrt_d.ne']
          _ = (d : ℝ) * (Real.log d / Real.sqrt d) / 4 := by
                rw [Real.mul_self_sqrt hd_pos.le]
    linarith [mul_le_mul_of_nonneg_left hmin_le (by norm_num : (0 : ℝ) ≤ 1 / 3200)]
  have hbadRest : ∀ i : Fin N, uniformProb (badRestNorm i) ≤
      2 * (d : ℝ) * Real.exp (-((Real.log d) ^ 2 / 2)) := by
    intro i
    by_cases hN1 : N = 1
    · have hfalse : ∀ V : Fin N → Fin d → Bool, badRestNorm i V ↔ False := by
        intro V
        have hempty : Finset.univ.erase i = ∅ := by
          ext j; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.notMem_empty,
            iff_false, not_not]
          exact Fin.ext (by omega)
        simp only [badRestNorm, hempty, Finset.sum_empty, norm_zero, iff_false]
        exact not_lt_of_ge (mul_nonneg hsqrt_N.le hlog_pos.le)
      rw [uniformProb_congr hfalse, uniformProb_const_false]; positivity
    · have hm1 : 1 ≤ N - 1 := by omega
      let eIdx : Fin (N - 1) ≃ {j : Fin N // j ≠ i} :=
        (Fintype.equivFinOfCardEq (by
          rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique])).symm
      let e : (Fin N → Fin d → Bool) ≃ ((Fin (N - 1) → Fin d → Bool) × (Fin d → Bool)) :=
        { toFun := fun V => (fun k => V (eIdx k).1, V i)
          invFun := fun p j => if h : j = i then p.2 else p.1 (eIdx.symm ⟨j, h⟩)
          left_inv := fun V => by
            funext j; dsimp only; split_ifs with h
            · subst h; rfl
            · simp
          right_inv := fun ⟨U, v⟩ =>
            Prod.ext (funext fun k => by simp [(eIdx k).2]) (by simp) }
      have hsum_eq : ∀ V : Fin N → Fin d → Bool,
          ∑ j ∈ Finset.univ.erase i, rademacherSphereVec d (V j) =
            ∑ k : Fin (N - 1), rademacherSphereVec d ((e V).1 k) := by
        intro V
        refine Finset.sum_bij (fun j hj => eIdx.symm ⟨j, (Finset.mem_erase.mp hj).1⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun a ha b hb h => by
            have := eIdx.symm.injective h
            exact congrArg Subtype.val this)
          (fun k _ => ⟨(eIdx k).1, Finset.mem_erase.mpr ⟨(eIdx k).2, Finset.mem_univ _⟩, by simp⟩)
          (fun j hj => by simp [e])
      have hmarg : uniformProb (badRestNorm i) =
          uniformProb (fun U : Fin (N - 1) → Fin d → Bool =>
            Real.sqrt N * Real.log d < ‖∑ k : Fin (N - 1), rademacherSphereVec d (U k)‖) := by
        let q : (Fin (N - 1) → Fin d → Bool) → Prop := fun U =>
          Real.sqrt N * Real.log d < ‖∑ k : Fin (N - 1), rademacherSphereVec d (U k)‖
        have hp : ∀ V, badRestNorm i V ↔ q (e V).1 := fun V => by
          dsimp only [badRestNorm, q]; rw [hsum_eq V]
        rw [uniformProb_congr hp, uniformProb_eq_div, uniformProb_eq_div,
          countPred_eq_card_filter, countPred_eq_card_filter]
        have hcard_bij : (Finset.univ.filter fun V : Fin N → Fin d → Bool => q (e V).1).card =
            (Finset.univ.filter q).card * Fintype.card (Fin d → Bool) := by
          rw [← Finset.card_univ (α := Fin d → Bool), ← Finset.card_product]
          refine Finset.card_bij (fun V _ => e V) (fun V hV => ?_)
            (fun _ _ _ _ h => e.injective h) (fun p hp => ?_)
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hV
            exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hV⟩,
              Finset.mem_univ _⟩
          · simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hp
            exact ⟨e.symm p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hp.1⟩,
              e.apply_symm_apply p⟩
        rw [hcard_bij, Fintype.card_congr e, Fintype.card_prod]
        push_cast
        have hne : (Fintype.card (Fin d → Bool) : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr Fintype.card_ne_zero
        rw [mul_div_mul_right _ _ hne]
      rw [hmarg]
      have htail := rademacher_sum_norm_tail (d := d) (m := N - 1) (by omega) hm1
        (t := Real.sqrt N * Real.log d) (mul_nonneg hsqrt_N.le hlog_pos.le)
      refine (uniformProb_mono fun _ h => h.le).trans (htail.trans ?_)
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      rw [mul_pow, Real.sq_sqrt hN_pos.le]
      have hNm1_pos : (0 : ℝ) < (N - 1 : ℕ) := by exact_mod_cast hm1
      have hNm1_le : ((N - 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.sub_le N 1
      have hdiv : (Real.log d) ^ 2 / 2 ≤
          (N : ℝ) * (Real.log d) ^ 2 / (2 * ((N - 1 : ℕ) : ℝ)) := by
        rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) (by positivity)]
        nlinarith [sq_nonneg (Real.log d)]
      linarith
  have hbadCross : ∀ i : Fin N,
      uniformProb (badCross i) ≤ 2 * Real.exp (-((Real.log d) ^ 2 / 2)) := by
    intro i
    let e : (Fin N → Fin d → Bool) ≃ ((Fin d → Bool) × ({j : Fin N // j ≠ i} → Fin d → Bool)) :=
      { toFun := fun V => (V i, fun j => V j.1)
        invFun := fun q j => if h : j = i then q.1 else q.2 ⟨j, h⟩
        left_inv := fun V => by
          funext j; dsimp only; split_ifs with h
          · subst h; rfl
          · rfl
        right_inv := fun ⟨v, Vrest⟩ =>
          Prod.ext (by simp) (funext fun j => by simp [j.2]) }
    let wOf : ({j : Fin N // j ≠ i} → Fin d → Bool) → EuclideanSpace ℝ (Fin d) := fun Vrest =>
      W.starProjection (∑ j : {j : Fin N // j ≠ i}, rademacherSphereVec d (Vrest j))
    have hw_eq : ∀ V : Fin N → Fin d → Bool,
        W.starProjection (∑ j ∈ Finset.univ.erase i, rademacherSphereVec d (V j)) =
          wOf (e V).2 := by
      intro V
      congr 1
      refine Finset.sum_bij (fun j hj => (⟨j, (Finset.mem_erase.mp hj).1⟩ : {j : Fin N // j ≠ i}))
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun k _ => ⟨k.1, Finset.mem_erase.mpr ⟨k.2, Finset.mem_univ _⟩, rfl⟩)
        (fun _ _ => rfl)
    have hslice : ∀ Vrest : {j : Fin N // j ≠ i} → Fin d → Bool,
        (countPred (fun v : Fin d → Bool =>
          (Real.log d / Real.sqrt d) * ‖wOf Vrest‖ <
            |⟪rademacherSphereVec d v, wOf Vrest⟫_ℝ|) : ℝ) ≤
          (2 * Real.exp (-((Real.log d) ^ 2 / 2))) * (Fintype.card (Fin d → Bool) : ℝ) := by
      intro Vrest
      have htail := rademacherSphere_inner_tail_mul_norm (by omega : 0 < d) (wOf Vrest)
        (t := Real.log d / Real.sqrt d) (div_pos hlog_pos hsqrt_d)
      have hexp_eq : (d : ℝ) * (Real.log d / Real.sqrt d) ^ 2 / 2 = (Real.log d) ^ 2 / 2 := by
        rw [div_pow, Real.sq_sqrt hd_pos.le]; field_simp [hd_pos.ne']
      rw [hexp_eq, uniformProb_eq_div] at htail
      have hcpos : (0 : ℝ) < Fintype.card (Fin d → Bool) := Nat.cast_pos.mpr Fintype.card_pos
      exact (div_le_iff₀ hcpos).mp htail
    have hcongr : uniformProb (badCross i) =
        uniformProb (fun V : Fin N → Fin d → Bool =>
          (Real.log d / Real.sqrt d) * ‖wOf (e V).2‖ <
            |⟪rademacherSphereVec d (e V).1, wOf (e V).2⟫_ℝ|) :=
      uniformProb_congr fun V => by dsimp only [badCross]; rw [hw_eq V]; rfl
    rw [hcongr, uniformProb_eq_div, countPred_eq_card_filter]
    have hcard_sum : (Finset.univ.filter fun V : Fin N → Fin d → Bool =>
        (Real.log d / Real.sqrt d) * ‖wOf (e V).2‖ <
          |⟪rademacherSphereVec d (e V).1, wOf (e V).2⟫_ℝ|).card =
        ∑ Vrest : {j : Fin N // j ≠ i} → Fin d → Bool,
          countPred (fun v : Fin d → Bool =>
            (Real.log d / Real.sqrt d) * ‖wOf Vrest‖ <
              |⟪rademacherSphereVec d v, wOf Vrest⟫_ℝ|) := by
      simp_rw [countPred_eq_card_filter]
      rw [← Finset.card_sigma]
      refine Finset.card_bij (fun V _ => ⟨(e V).2, (e V).1⟩) (fun V hV => ?_)
        (fun a b _ _ h => e.injective (Prod.ext (by simpa using congrArg Sigma.snd h)
          (congrArg Sigma.fst h)))
        (fun p hp => ?_)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hV
        exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hV⟩⟩
      · simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_filter] at hp
        exact ⟨e.symm (p.2, p.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hp⟩,
          by ext <;> simp⟩
    rw [hcard_sum, Nat.cast_sum, Fintype.card_congr e, Fintype.card_prod, Nat.cast_mul]
    have htot : (0 : ℝ) < (Fintype.card (Fin d → Bool) : ℝ) *
        (Fintype.card ({j : Fin N // j ≠ i} → Fin d → Bool) : ℝ) := by positivity
    rw [div_le_iff₀ htot]
    calc
      ∑ Vrest : {j : Fin N // j ≠ i} → Fin d → Bool,
          (countPred (fun v : Fin d → Bool =>
            (Real.log d / Real.sqrt d) * ‖wOf Vrest‖ <
              |⟪rademacherSphereVec d v, wOf Vrest⟫_ℝ|) : ℝ)
          ≤ ∑ _Vrest : {j : Fin N // j ≠ i} → Fin d → Bool,
              (2 * Real.exp (-((Real.log d) ^ 2 / 2))) * (Fintype.card (Fin d → Bool) : ℝ) :=
            Finset.sum_le_sum fun Vrest _ => hslice Vrest
      _ = 2 * Real.exp (-((Real.log d) ^ 2 / 2)) *
            ((Fintype.card (Fin d → Bool) : ℝ) *
              (Fintype.card ({j : Fin N // j ≠ i} → Fin d → Bool) : ℝ)) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have h1 := (uniformProb_mono hdet).trans (uniformProb_or_le badNorm _)
  have h2 := uniformProb_exists_le (Finset.univ : Finset (Fin N))
    (fun i V => badProj i V ∨ badRestNorm i V ∨ badCross i V)
  have h3 : ∑ i : Fin N, uniformProb (fun V => badProj i V ∨ badRestNorm i V ∨ badCross i V) ≤
      (N : ℝ) * (2 * Real.exp (-(1 / 3200 : ℝ) *
          min ((Real.log d) ^ 2 / 16) (Real.sqrt d * Real.log d / 4)) +
        2 * (d : ℝ) * Real.exp (-((Real.log d) ^ 2 / 2)) +
        2 * Real.exp (-((Real.log d) ^ 2 / 2))) := by
    calc
      ∑ i : Fin N, uniformProb (fun V => badProj i V ∨ badRestNorm i V ∨ badCross i V)
          ≤ ∑ _i : Fin N, (2 * Real.exp (-(1 / 3200 : ℝ) *
              min ((Real.log d) ^ 2 / 16) (Real.sqrt d * Real.log d / 4)) +
            2 * (d : ℝ) * Real.exp (-((Real.log d) ^ 2 / 2)) +
            2 * Real.exp (-((Real.log d) ^ 2 / 2))) := by
            refine Finset.sum_le_sum fun i _ => ?_
            have ha := uniformProb_or_le (badProj i) (fun V => badRestNorm i V ∨ badCross i V)
            have hb := uniformProb_or_le (badRestNorm i) (badCross i)
            linarith [hbadProj i, hbadRest i, hbadCross i]
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  linarith

/-! ### 3. Lemma 3.5 (`lem:success`) and Lemma 3.6 (`lem:gap`) -/

/-- **Lemma \ref{lem:success} (`main.tex:867-893`)**: if `alg` queries its final output as its
last query (`alg.queryAt F g ⟨T - 1, _⟩ = alg.outputOn F g`), succeeds with probability at least
`2/3` over `(A, V)` at accuracy `ε`, and the gap
`((√N (log d)^2)⁻¹ - (N + 1/4) γ) / (√d L) > ε` holds, then `corrTime` for the last vector
`N - 1` is finite with probability at least `2/3 - p_obj`. -/
theorem corrTime_last_le_high_prob {d S T N : ℕ} (hd : 2 ≤ d) (hT : 1 ≤ T) (hN : 1 ≤ N)
    (alg : DetConvexOptAlg d S T) {γ L ε p_obj : ℝ} (hγ : 0 < γ) (hL : 0 < L)
    (hlast : ∀ (A : SignMatrix (d / 2) d) (V : Fin N → Fin d → Bool),
      alg.queryAt (hardObj A V γ L) (hardSubgrad A V γ L) ⟨T - 1, by omega⟩ =
        alg.outputOn (hardObj A V γ L) (hardSubgrad A V γ L))
    (hgap : ε < (Real.sqrt d * L)⁻¹ *
      ((Real.sqrt N * (Real.log d) ^ 2)⁻¹ - ((N : ℝ) + 1 / 4) * γ))
    (hsucc : 2 / 3 ≤ uniformProb (fun p : SignMatrix (d / 2) d × (Fin N → Fin d → Bool) =>
      alg.IsEpsOptimal (hardObj p.1 p.2 γ L) (hardSubgrad p.1 p.2 γ L) ε))
    (hobj : uniformProb (fun p : SignMatrix (d / 2) d × (Fin N → Fin d → Bool) =>
      ¬ (sInf (hardObj p.1 p.2 γ L '' unitBall d) ≤
        -((Real.sqrt d * L)⁻¹ * (Real.sqrt N * (Real.log d) ^ 2)⁻¹))) ≤ p_obj) :
    2 / 3 - p_obj ≤ uniformProb (fun p : SignMatrix (d / 2) d × (Fin N → Fin d → Bool) =>
      corrTime alg p.1 p.2 γ L ⟨N - 1, by omega⟩ ≠ ⊤) := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hscale_pos : 0 < (Real.sqrt d * L)⁻¹ := inv_pos.mpr (mul_pos (Real.sqrt_pos.mpr hd_pos) hL)
  have hdet : ∀ p : SignMatrix (d / 2) d × (Fin N → Fin d → Bool),
      alg.IsEpsOptimal (hardObj p.1 p.2 γ L) (hardSubgrad p.1 p.2 γ L) ε →
      (corrTime alg p.1 p.2 γ L ⟨N - 1, by omega⟩ ≠ ⊤) ∨
        ¬ (sInf (hardObj p.1 p.2 γ L '' unitBall d) ≤
          -((Real.sqrt d * L)⁻¹ * (Real.sqrt N * (Real.log d) ^ 2)⁻¹)) := by
    intro ⟨A, V⟩ hopt
    by_contra hboth
    push Not at hboth
    obtain ⟨htop, hinf⟩ := hboth
    have hno := (corrTime_eq_top_iff alg A V γ L ⟨N - 1, by omega⟩).mp htop ⟨T - 1, by omega⟩
    set xT := alg.outputOn (hardObj A V γ L) (hardSubgrad A V γ L)
    have hno' : ¬ (matMulInfNorm A xT ≤ 2 / L ∧
        γ / 4 ≤ |⟪rademacherSphereVec d (V ⟨N - 1, by omega⟩), xT⟫_ℝ|) := by
      have := (isCorrRound_iff alg A V γ L ⟨N - 1, by omega⟩ ⟨T - 1, by omega⟩).not.mp hno
      simpa only [hlast A V] using this
    have hFxT : (Real.sqrt d * L)⁻¹ * (-(((N : ℝ) + 1 / 4) * γ)) < hardObj A V γ L xT := by
      rw [hardObj_eq]
      refine mul_lt_mul_of_pos_left ?_ hscale_pos
      by_cases hproj : matMulInfNorm A xT ≤ 2 / L
      · have hlt : |⟪rademacherSphereVec d (V ⟨N - 1, by omega⟩), xT⟫_ℝ| < γ / 4 :=
          lt_of_not_ge fun h => hno' ⟨hproj, h⟩
        have hnem : -(((N : ℝ) + 1 / 4) * γ) < nemTerm V γ ⟨N - 1, by omega⟩ xT := by
          rw [nemTerm_eq]
          have hN1 : ((N - 1 + 1 : ℕ) : ℝ) = (N : ℝ) := by
            have : N - 1 + 1 = N := Nat.sub_add_cancel hN
            exact_mod_cast this
          rw [hN1]
          linarith [(abs_lt.mp hlt).1]
        exact hnem.trans_le ((nemTerm_le_nemMax V γ xT ⟨N - 1, by omega⟩).trans (le_max_right _ _))
      · push Not at hproj
        have h1 : 1 < projTerm A L xT := by
          rw [projTerm_eq]; linarith [(div_lt_iff₀' hL).mp hproj]
        have hneg : -(((N : ℝ) + 1 / 4) * γ) ≤ 1 := by
          have : 0 ≤ ((N : ℝ) + 1 / 4) * γ := by positivity
          linarith
        exact (hneg.trans_lt h1).trans_le (le_max_left _ _)
    rw [DetConvexOptAlg.isEpsOptimal_iff] at hopt
    linarith
  have h1 := (uniformProb_mono hdet).trans (uniformProb_or_le _ _)
  linarith

/-- **Lemma \ref{lem:gap} (`main.tex:898-915`)**: if the correlation times satisfy
`t_0 ≤ t_1 ≤ ... ≤ t_{N-1} < T` with probability at least `2/3 - p_err` (where
`p_err ≤ 1 / 200` and `6 ≤ N`), then there exists `i : Fin N` with `hi : i.1 + 1 < N` such that
`t_i ≤ t_{i+1} < T` and `t_{i+1} - t_i ≤ 20 * T / N` with probability at least `3 / 5`. -/
theorem exists_index_small_corrTime_gap {d S T N : ℕ} (hN : 6 ≤ N)
    (alg : DetConvexOptAlg d S T) {γ L p_err : ℝ}
    (hperr : p_err ≤ 1 / 200)
    (hgood : 2 / 3 - p_err ≤ uniformProb (fun p : SignMatrix (d / 2) d × (Fin N → Fin d → Bool) =>
      (∀ i j : Fin N, i ≤ j → corrTime alg p.1 p.2 γ L i ≤ corrTime alg p.1 p.2 γ L j) ∧
      corrTime alg p.1 p.2 γ L ⟨N - 1, by omega⟩ ≠ ⊤)) :
    ∃ i : Fin N, ∃ hi : i.1 + 1 < N,
      3 / 5 ≤ uniformProb (fun p : SignMatrix (d / 2) d × (Fin N → Fin d → Bool) =>
        ∃ k₁ k₂ : ℕ, corrTime alg p.1 p.2 γ L i = k₁ ∧
          corrTime alg p.1 p.2 γ L ⟨i.1 + 1, hi⟩ = k₂ ∧
          k₁ ≤ k₂ ∧ k₂ < T ∧ ((k₂ - k₁ : ℕ) : ℝ) ≤ 20 * (T : ℝ) / (N : ℝ)) := by
  classical
  let E : SignMatrix (d / 2) d × (Fin N → Fin d → Bool) → Prop := fun p =>
    (∀ i j : Fin N, i ≤ j → corrTime alg p.1 p.2 γ L i ≤ corrTime alg p.1 p.2 γ L j) ∧
    corrTime alg p.1 p.2 γ L ⟨N - 1, by omega⟩ ≠ ⊤
  let tNat : (SignMatrix (d / 2) d × (Fin N → Fin d → Bool)) → Fin N → ℕ := fun p i =>
    (corrTime alg p.1 p.2 γ L i).untopD 0
  have htNat_on_E : ∀ p, E p → ∀ i : Fin N,
      corrTime alg p.1 p.2 γ L i = (tNat p i : WithTop ℕ) ∧ tNat p i < T := by
    intro p ⟨hmono, hlast⟩ i
    have hle : corrTime alg p.1 p.2 γ L i ≤ corrTime alg p.1 p.2 γ L ⟨N - 1, by omega⟩ :=
      hmono i ⟨N - 1, by omega⟩ (by change i.1 ≤ N - 1; omega)
    have hne : corrTime alg p.1 p.2 γ L i ≠ ⊤ := ne_top_of_le_ne_top hlast hle
    obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp hne
    have ht : tNat p i = k := by
      dsimp only [tNat]
      rw [← hk]
      rfl
    obtain ⟨hkT, _, _⟩ := isCorrRound_of_corrTime_eq alg p.1 p.2 γ L i hk.symm
    exact ⟨by rw [ht]; exact hk.symm, ht ▸ hkT⟩
  by_contra hnone
  push Not at hnone
  let ι := SignMatrix (d / 2) d × (Fin N → Fin d → Bool)
  have hcard_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  let bigGap : Fin (N - 1) → ι → Prop := fun i p =>
    E p ∧ 20 * (T : ℝ) / (N : ℝ) <
      ((tNat p ⟨i.1 + 1, by omega⟩ - tNat p ⟨i.1, by omega⟩ : ℕ) : ℝ)
  have hbig_lb : ∀ i : Fin (N - 1), 2 / 3 - p_err - 3 / 5 < uniformProb (bigGap i) := by
    intro i
    let smallI : ι → Prop := fun p =>
      ∃ k₁ k₂ : ℕ, corrTime alg p.1 p.2 γ L ⟨i.1, by omega⟩ = k₁ ∧
        corrTime alg p.1 p.2 γ L ⟨i.1 + 1, by omega⟩ = k₂ ∧
        k₁ ≤ k₂ ∧ k₂ < T ∧ ((k₂ - k₁ : ℕ) : ℝ) ≤ 20 * (T : ℝ) / (N : ℝ)
    have hlt := hnone ⟨i.1, by omega⟩ (by omega : i.1 + 1 < N)
    have hcov : ∀ p : ι, E p → smallI p ∨ bigGap i p := by
      intro p hEp
      obtain ⟨heq1, _⟩ := htNat_on_E p hEp ⟨i.1, by omega⟩
      obtain ⟨heq2, hlt2⟩ := htNat_on_E p hEp ⟨i.1 + 1, by omega⟩
      have hle12 : tNat p ⟨i.1, by omega⟩ ≤ tNat p ⟨i.1 + 1, by omega⟩ := by
        have hm := hEp.1 ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩ (by change i.1 ≤ i.1 + 1; omega)
        rw [heq1, heq2] at hm
        exact WithTop.coe_le_coe.mp hm
      by_cases hg : ((tNat p ⟨i.1 + 1, by omega⟩ - tNat p ⟨i.1, by omega⟩ : ℕ) : ℝ) ≤
          20 * (T : ℝ) / (N : ℝ)
      · exact Or.inl ⟨tNat p ⟨i.1, by omega⟩, tNat p ⟨i.1 + 1, by omega⟩, heq1, heq2,
          hle12, hlt2, hg⟩
      · exact Or.inr ⟨hEp, lt_of_not_ge hg⟩
    have hun := (uniformProb_mono hcov).trans (uniformProb_or_le smallI (bigGap i))
    linarith
  have hsum_ub : ∑ p ∈ Finset.univ.filter E,
      ∑ i : Fin (N - 1), ((tNat p ⟨i.1 + 1, by omega⟩ - tNat p ⟨i.1, by omega⟩ : ℕ) : ℝ) ≤
      (T : ℝ) * (Fintype.card ι : ℝ) := by
    have htele : ∀ p ∈ Finset.univ.filter E,
        ∑ i : Fin (N - 1), ((tNat p ⟨i.1 + 1, by omega⟩ - tNat p ⟨i.1, by omega⟩ : ℕ) : ℝ) ≤
          (T : ℝ) := by
      intro p hp
      have hEp : E p := (Finset.mem_filter.mp hp).2
      have hle_step : ∀ i : Fin (N - 1), tNat p ⟨i.1, by omega⟩ ≤ tNat p ⟨i.1 + 1, by omega⟩ := by
        intro i
        obtain ⟨heq1, _⟩ := htNat_on_E p hEp ⟨i.1, by omega⟩
        obtain ⟨heq2, _⟩ := htNat_on_E p hEp ⟨i.1 + 1, by omega⟩
        have hm := hEp.1 ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩ (by change i.1 ≤ i.1 + 1; omega)
        rw [heq1, heq2] at hm
        exact WithTop.coe_le_coe.mp hm
      have hsub : ∀ i : Fin (N - 1),
          ((tNat p ⟨i.1 + 1, by omega⟩ - tNat p ⟨i.1, by omega⟩ : ℕ) : ℝ) =
            (tNat p ⟨i.1 + 1, by omega⟩ : ℝ) - (tNat p ⟨i.1, by omega⟩ : ℝ) :=
        fun i => Nat.cast_sub (hle_step i)
      simp_rw [hsub]
      have htelesc : ∀ m : ℕ, ∀ (hm : m < N),
          ∑ i : Fin m, ((tNat p ⟨i.1 + 1, by omega⟩ : ℝ) - (tNat p ⟨i.1, by omega⟩ : ℝ)) =
            (tNat p ⟨m, hm⟩ : ℝ) - (tNat p ⟨0, by omega⟩ : ℝ) := by
        intro m
        induction m with
        | zero => intro _; simp
        | succ m ih =>
            intro hm
            rw [Fin.sum_univ_castSucc]
            simp only [Fin.val_castSucc, Fin.val_last]
            rw [ih (by omega)]
            ring
      rw [htelesc (N - 1) (by omega)]
      have hltT : (tNat p ⟨N - 1, by omega⟩ : ℝ) < (T : ℝ) :=
        Nat.cast_lt.mpr (htNat_on_E p hEp ⟨N - 1, by omega⟩).2
      linarith [Nat.cast_nonneg (α := ℝ) (tNat p ⟨0, by omega⟩)]
    calc
      ∑ p ∈ Finset.univ.filter E,
          ∑ i : Fin (N - 1), ((tNat p ⟨i.1 + 1, by omega⟩ - tNat p ⟨i.1, by omega⟩ : ℕ) : ℝ)
          ≤ ∑ _p ∈ Finset.univ.filter E, (T : ℝ) := Finset.sum_le_sum htele
      _ = ((Finset.univ.filter E).card : ℝ) * (T : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Fintype.card ι : ℝ) * (T : ℝ) := by
            refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg T)
            exact_mod_cast (Finset.card_filter_le Finset.univ E).trans_eq Finset.card_univ
      _ = (T : ℝ) * (Fintype.card ι : ℝ) := mul_comm _ _
  have hsum_lb : (N - 1 : ℕ) * ((2 / 3 - p_err - 3 / 5) * (20 * (T : ℝ) / (N : ℝ)) *
      (Fintype.card ι : ℝ)) <
      ∑ p ∈ Finset.univ.filter E,
        ∑ i : Fin (N - 1), ((tNat p ⟨i.1 + 1, by omega⟩ - tNat p ⟨i.1, by omega⟩ : ℕ) : ℝ) := by
    rw [Finset.sum_comm]
    have hterm_lb : ∀ i : Fin (N - 1),
        (2 / 3 - p_err - 3 / 5) * (20 * (T : ℝ) / (N : ℝ)) * (Fintype.card ι : ℝ) <
          ∑ p ∈ Finset.univ.filter E,
            ((tNat p ⟨i.1 + 1, by omega⟩ - tNat p ⟨i.1, by omega⟩ : ℕ) : ℝ) := by
      intro i
      have hsub : Finset.univ.filter (bigGap i) ⊆ Finset.univ.filter E := by
        intro p hp; exact Finset.mem_filter.mpr ⟨Finset.mem_univ p, (Finset.mem_filter.mp hp).2.1⟩
      have hge1 : ∑ p ∈ Finset.univ.filter (bigGap i), (20 * (T : ℝ) / (N : ℝ)) ≤
          ∑ p ∈ Finset.univ.filter E,
            ((tNat p ⟨i.1 + 1, by omega⟩ - tNat p ⟨i.1, by omega⟩ : ℕ) : ℝ) := by
        calc
          ∑ p ∈ Finset.univ.filter (bigGap i), (20 * (T : ℝ) / (N : ℝ))
              ≤ ∑ p ∈ Finset.univ.filter (bigGap i),
                  ((tNat p ⟨i.1 + 1, by omega⟩ - tNat p ⟨i.1, by omega⟩ : ℕ) : ℝ) :=
                Finset.sum_le_sum fun p hp => (Finset.mem_filter.mp hp).2.2.le
          _ ≤ ∑ p ∈ Finset.univ.filter E,
                  ((tNat p ⟨i.1 + 1, by omega⟩ - tNat p ⟨i.1, by omega⟩ : ℕ) : ℝ) :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.cast_nonneg _
      have hcnt := hbig_lb i
      rw [uniformProb_eq_div, countPred_eq_card_filter, lt_div_iff₀ hcard_pos] at hcnt
      have hT_pos : 0 < (T : ℝ) := by
        by_contra hT0
        have hTz : T = 0 := by
          have : (T : ℝ) ≤ 0 := not_lt.mp hT0
          exact_mod_cast le_antisymm this (Nat.cast_nonneg T)
        have hpos_E : (0 : ℝ) < uniformProb E := by linarith
        rw [uniformProb_eq_div, countPred_eq_card_filter,
          div_pos_iff_of_pos_right hcard_pos] at hpos_E
        obtain ⟨p, hp⟩ := Finset.card_pos.mp (by exact_mod_cast hpos_E)
        have hlt := (htNat_on_E p (Finset.mem_filter.mp hp).2 ⟨0, by omega⟩).2
        omega
      have hgap_pos : 0 < 20 * (T : ℝ) / (N : ℝ) := by positivity
      have hmul := mul_lt_mul_of_pos_right hcnt hgap_pos
      rw [Finset.sum_const, nsmul_eq_mul] at hge1
      linarith
    calc
      (N - 1 : ℕ) * ((2 / 3 - p_err - 3 / 5) * (20 * (T : ℝ) / (N : ℝ)) *
          (Fintype.card ι : ℝ))
          = ∑ _i : Fin (N - 1),
              ((2 / 3 - p_err - 3 / 5) * (20 * (T : ℝ) / (N : ℝ)) * (Fintype.card ι : ℝ)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ < ∑ i : Fin (N - 1), ∑ p ∈ Finset.univ.filter E,
            ((tNat p ⟨i.1 + 1, by omega⟩ - tNat p ⟨i.1, by omega⟩ : ℕ) : ℝ) :=
            Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩)
              fun i _ => hterm_lb i
  have hcontrad : (T : ℝ) * (Fintype.card ι : ℝ) ≤
      (N - 1 : ℕ) * ((2 / 3 - p_err - 3 / 5) * (20 * (T : ℝ) / (N : ℝ)) *
        (Fintype.card ι : ℝ)) := by
    have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    have hN6 : (6 : ℝ) ≤ N := by exact_mod_cast hN
    have hNm1 : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
      have h1N : 1 ≤ N := by omega
      simpa using Nat.cast_sub (R := ℝ) h1N
    have hcoeff : 1 ≤ ((N - 1 : ℕ) : ℝ) * ((2 / 3 - p_err - 3 / 5) * (20 / (N : ℝ))) := by
      rw [hNm1]
      have h1 : (37 / 600 : ℝ) ≤ 2 / 3 - p_err - 3 / 5 := by linarith
      have h2 : (5 / 6 : ℝ) ≤ ((N : ℝ) - 1) / (N : ℝ) := by
        rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 6) hN_pos]; linarith
      have hrew : ((N : ℝ) - 1) * ((2 / 3 - p_err - 3 / 5) * (20 / (N : ℝ))) =
          (((N : ℝ) - 1) / (N : ℝ)) * (20 * (2 / 3 - p_err - 3 / 5)) := by
        field_simp [hN_pos.ne']
      rw [hrew]
      nlinarith
    have hrew : ((N - 1 : ℕ) : ℝ) *
        ((2 / 3 - p_err - 3 / 5) * (20 * (T : ℝ) / (N : ℝ)) * (Fintype.card ι : ℝ)) =
        (((N - 1 : ℕ) : ℝ) * ((2 / 3 - p_err - 3 / 5) * (20 / (N : ℝ)))) *
          ((T : ℝ) * (Fintype.card ι : ℝ)) := by ring
    rw [hrew]
    exact le_mul_of_one_le_left (by positivity) hcoeff
  linarith

end Papers.arxiv_2306_12534
