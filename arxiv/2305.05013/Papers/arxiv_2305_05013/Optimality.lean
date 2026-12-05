/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Nerini, Shanpu Shen, Hongyu Li,
   Bruno Clerckx, "Beyond Diagonal Reconfigurable Intelligent Surfaces Utilizing Graph Theory:
   Modeling, Architecture Design, and Optimization", arXiv:2305.05013 (v2),
   https://arxiv.org/abs/2305.05013v2. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_05013.Model
public import Papers.arxiv_2305_05013.Architectures
public import Papers.arxiv_2305_05013.TreeOptimization
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# MISO Optimality of Connected BD-RIS and Minimum Edge Count

This module formalizes Section III.A and
Appendices A–B of Nerini, Shen, Li, and Clerckx (`arXiv:2305.05013v2`):

* **Appendix A connected-component upper bound**: `connectedComponentUpperBound`
  ($\bar{P}_R^{\mathrm{DisC}}$) and $P_R \le \bar{P}_R^{\mathrm{DisC}} \le \bar{P}_R$
  (`receivedPower_le_connectedComponentUpperBound`, `connectedComponentUpperBound_le_upperBound`).
* **Lemma 1 (`\label{lem:connected}`, Appendix A)**: universal and generic necessity for
  disconnected graphs (`lem_connected_necessary`, `lem_connected_necessary_generic`), spanning-tree
  existence and sufficiency (`exists_spanningTree_of_connected`,
  `lem_connected_sufficient_of_spanningTree`, `achievesMISOUpperBound_of_spanningTree`), and full
  generic equivalence (`lem_connected_sufficient_generic`,
  `lem_connected_iff_genericallyMISOOptimal`).
* **Proposition 1 (`\label{pro:N-1}`, Appendix B)**: lower bounds $N - 1 \le |E(\mathcal{G})|$
  and $2N - 1 \le |V| + |E(\mathcal{G})|$ (`connected_ncard_edgeSet_ge`,
  `misoOptimal_ncard_edgeSet_ge`, `genericallyMISOOptimal_ncard_edgeSet_ge`) and sharp
  characterization of trees (`connected_isTree_iff_ncard_edgeSet_eq`,
  `isTree_of_genericallyMISOOptimal_and_ncard_edgeSet_eq`,
  `tree_isGenericallyMISOOptimal_and_minEdges`).
-/

public section

namespace Papers.arxiv_2305_05013

open Complex Matrix SimpleGraph Filter

section NormHelpers

private lemma continuous_matrix_entry {I J : Type*} (i : I) (j : J) :
    Continuous (fun A : Matrix I J ℂ ↦ A i j) :=
  (continuous_apply j).comp (continuous_apply i)

private lemma continuous_vecNormSq_row {N : ℕ} :
    Continuous (fun h : Matrix (Fin 1) (Fin N) ℂ ↦ vecNormSq (h 0)) := by
  simp_rw [vecNormSq_def]
  induction (Finset.univ : Finset (Fin N)) using Finset.cons_induction with
  | empty => simpa using continuous_const
  | cons a s _ ih =>
    have hadd : Continuous fun h : Matrix (Fin 1) (Fin N) ℂ ↦
        Complex.normSq (h 0 a) + ∑ i ∈ s, Complex.normSq (h 0 i) :=
      (Complex.continuous_normSq.comp (continuous_matrix_entry 0 a)).add ih
    simpa only [Finset.sum_cons] using hadd

private lemma vecNormSq_nonneg {K : Type*} [Fintype K] (v : K → ℂ) : 0 ≤ vecNormSq v := by
  rw [vecNormSq_def]; exact Finset.sum_nonneg fun i _ ↦ Complex.normSq_nonneg (v i)

private lemma vecNormSq_smul {K : Type*} [Fintype K] (c : ℂ) (v : K → ℂ) :
    vecNormSq (c • v) = Complex.normSq c * vecNormSq v := by
  rw [vecNormSq_def, vecNormSq_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [Pi.smul_apply, smul_eq_mul, Complex.normSq_mul]

private lemma vecNormSq_add_eq {K : Type*} [Fintype K] (a b : K → ℂ) :
    vecNormSq (a + b) = vecNormSq a + 2 * (star a ⬝ᵥ b).re + vecNormSq b := by
  rw [vecNormSq_def, vecNormSq_def, vecNormSq_def, dotProduct, Complex.re_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [Complex.normSq_apply, Complex.mul_re]; ring

private lemma norm_apply_le_sqrt_vecNormSq {K : Type*} [Fintype K] (v : K → ℂ) (k : K) :
    ‖v k‖ ≤ Real.sqrt (vecNormSq v) := by
  refine Real.le_sqrt_of_sq_le ?_
  rw [← Complex.normSq_eq_norm_sq, vecNormSq_def]
  exact Finset.single_le_sum (fun i _ ↦ Complex.normSq_nonneg (v i)) (Finset.mem_univ k)

private lemma sqrt_vecNormSq_add_le {K : Type*} [Fintype K] (a b : K → ℂ) :
    Real.sqrt (vecNormSq (a + b)) ≤ Real.sqrt (vecNormSq a) + Real.sqrt (vecNormSq b) := by
  have h : ∀ v : K → ℂ, Real.sqrt (vecNormSq v) = ‖(WithLp.toLp 2 v : EuclideanSpace ℂ K)‖ :=
    fun v ↦ by
      have hsq : ‖(WithLp.toLp 2 v : EuclideanSpace ℂ K)‖ ^ 2 = vecNormSq v := by
        rw [EuclideanSpace.norm_sq_eq, vecNormSq_def]; simp [Complex.normSq_eq_norm_sq]
      rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  rw [h, h, h]; exact norm_add_le (WithLp.toLp 2 a : EuclideanSpace ℂ K) (WithLp.toLp 2 b)

private lemma vecNormSq_mulVec_le_opNorm_sq {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq W] (A : Matrix V W ℂ) (v : W → ℂ) :
    vecNormSq (A *ᵥ v) ≤ ‖A.toEuclideanLin.toContinuousLinearMap‖ ^ 2 * vecNormSq v := by
  let vE : EuclideanSpace ℂ W := WithLp.toLp 2 v
  let T := A.toEuclideanLin.toContinuousLinearMap
  have hlin : WithLp.toLp 2 (A *ᵥ v) = T vE := by ext i; simp [vE, T, Matrix.toEuclideanLin]
  have hv : ‖vE‖ ^ 2 = vecNormSq v := by
    rw [EuclideanSpace.norm_sq_eq, vecNormSq_def]; simp [vE, Complex.normSq_eq_norm_sq]
  have hTv : ‖T vE‖ ^ 2 = vecNormSq (A *ᵥ v) := by
    rw [← hlin, EuclideanSpace.norm_sq_eq, vecNormSq_def]; simp [Complex.normSq_eq_norm_sq]
  have hle := ContinuousLinearMap.le_opNorm T vE
  rw [← hTv, ← hv]; nlinarith [norm_nonneg (T vE), norm_nonneg T, norm_nonneg vE]

private lemma row_normSq_mulVec_le {V W : Type*} [Fintype W] (A : Matrix V W ℂ) (v : W → ℂ)
    (i : V) :
    Complex.normSq ((A *ᵥ v) i) ≤ (∑ j : W, Complex.normSq (A i j)) * vecNormSq v := by
  have hrow : ‖(A *ᵥ v) i‖ ≤ ∑ j : W, ‖A i j‖ * ‖v j‖ := by
    rw [Matrix.mulVec, dotProduct]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ by rw [norm_mul])
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ ‖A i j‖) (fun j ↦ ‖v j‖)
  have hA : ∑ j : W, ‖A i j‖ ^ 2 = ∑ j : W, Complex.normSq (A i j) := by
    simp [Complex.normSq_eq_norm_sq]
  have hv : ∑ j : W, ‖v j‖ ^ 2 = vecNormSq v := by
    rw [vecNormSq_def]; simp [Complex.normSq_eq_norm_sq]
  rw [hA, hv] at hcs
  rw [Complex.normSq_eq_norm_sq]
  nlinarith [norm_nonneg ((A *ᵥ v) i), hrow, hcs]

private lemma vecNormSq_mulVec_le_frobenius {V W : Type*} [Fintype V] [Fintype W]
    (A : Matrix V W ℂ) (v : W → ℂ) :
    vecNormSq (A *ᵥ v) ≤ (∑ i : V, ∑ j : W, Complex.normSq (A i j)) * vecNormSq v := by
  rw [vecNormSq_def, Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ ↦ row_normSq_mulVec_le A v i

end NormHelpers

section DisconnectedUpperBound

/-- Connected-component received-power upper bound
$\bar{P}_R^{\mathrm{DisC}} = P_T \bigl(\sum_c \|\mathbf{h}_{RI,c}\|_2
\|\mathbf{v}_c\|_2\bigr)^2$ (Appendix A). -/
noncomputable def connectedComponentUpperBound {V : Type*} [Fintype V] (PT : ℝ)
    (G : SimpleGraph V) (hRI : Matrix (Fin 1) V ℂ) (v : V → ℂ) : ℝ :=
  have := Classical.decEq G.ConnectedComponent
  PT * (∑ c ∈ Finset.univ.image G.connectedComponentMk,
    Real.sqrt (∑ i ∈ Finset.univ.filter (fun i ↦ G.connectedComponentMk i = c),
      Complex.normSq (hRI 0 i)) *
    Real.sqrt (∑ i ∈ Finset.univ.filter (fun i ↦ G.connectedComponentMk i = c),
      Complex.normSq (v i))) ^ 2

/-- Unfolding lemma for `connectedComponentUpperBound`. -/
theorem connectedComponentUpperBound_def {V : Type*} [Fintype V] (PT : ℝ)
    (G : SimpleGraph V) [DecidableEq G.ConnectedComponent]
    (hRI : Matrix (Fin 1) V ℂ) (v : V → ℂ) :
    connectedComponentUpperBound PT G hRI v =
      PT * (∑ c ∈ Finset.univ.image G.connectedComponentMk,
        Real.sqrt (∑ i ∈ Finset.univ.filter (fun i ↦ G.connectedComponentMk i = c),
          Complex.normSq (hRI 0 i)) *
        Real.sqrt (∑ i ∈ Finset.univ.filter (fun i ↦ G.connectedComponentMk i = c),
          Complex.normSq (v i))) ^ 2 := by
  unfold connectedComponentUpperBound
  congr!

/-- **Appendix A inequality $P_R \le \bar{P}_R^{\mathrm{DisC}}$**: for any real symmetric
$G$-supported susceptance matrix $\mathbf{B}$, the block-diagonal decoupling of
$\boldsymbol{\Theta}(Z_0, \mathbf{B})$ across connected components of $G$ bounds the received
signal power by `connectedComponentUpperBound`. -/
theorem receivedPower_le_connectedComponentUpperBound {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] {PT : ℝ} (hPT : 0 ≤ PT) (Z0 : ℝ) {G : SimpleGraph V}
    {B : Matrix V V ℝ} (hB : B.IsSymm) (hsupp : B.IsGraphSupported G)
    (hRI : Matrix (Fin 1) V ℂ) (HIT : Matrix V W ℂ) (w : W → ℂ) :
    receivedPower PT hRI (cayleyScattering Z0 B) HIT w ≤
      connectedComponentUpperBound PT G hRI (HIT *ᵥ w) := by
  classical
  let Θ : Matrix V V ℂ := cayleyScattering Z0 B
  let v : V → ℂ := HIT *ᵥ w
  let C : Finset G.ConnectedComponent := Finset.univ.image G.connectedComponentMk
  have hΘ_unit : Θ ∈ Matrix.unitaryGroup V ℂ := cayleyScattering_mem_unitaryGroup Z0 hB
  have hslice_norm : ∀ c : G.ConnectedComponent,
      ∑ i ∈ Finset.univ.filter (fun i ↦ G.connectedComponentMk i = c),
        Complex.normSq ((Θ *ᵥ v) i) =
      ∑ i ∈ Finset.univ.filter (fun i ↦ G.connectedComponentMk i = c),
        Complex.normSq (v i) := by
    intro c
    let vc : V → ℂ := fun j ↦ if G.connectedComponentMk j = c then v j else 0
    have hΘvc : ∀ i : V,
        (Θ *ᵥ vc) i = if G.connectedComponentMk i = c then (Θ *ᵥ v) i else 0 := by
      intro i
      by_cases hi : G.connectedComponentMk i = c
      · simp only [hi, ↓reduceIte, Matrix.mulVec, dotProduct]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hj : G.connectedComponentMk j = c
        · simp [vc, hj]
        · have h0 : Θ i j = 0 := cayleyScattering_eq_zero_of_connectedComponentMk_ne Z0 hB hsupp
            (hi ▸ Ne.symm hj)
          simp [vc, hj, h0]
      · simp only [hi, ↓reduceIte, Matrix.mulVec, dotProduct]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        by_cases hj : G.connectedComponentMk j = c
        · have h0 : Θ i j = 0 := cayleyScattering_eq_zero_of_connectedComponentMk_ne Z0 hB hsupp
            (hj ▸ hi)
          simp [h0]
        · simp [vc, hj]
    have hdot_eq : star (Θ *ᵥ vc) ⬝ᵥ (Θ *ᵥ vc) = star vc ⬝ᵥ vc := by
      rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
        ← Matrix.star_eq_conjTranspose, Matrix.mem_unitaryGroup_iff'.mp hΘ_unit, Matrix.vecMul_one]
    have hsum_all : ∑ i : V, Complex.normSq ((Θ *ᵥ vc) i) = ∑ i : V, Complex.normSq (vc i) := by
      simpa [dotProduct, Pi.star_apply, Complex.mul_re, Complex.normSq_apply] using
        congrArg Complex.re hdot_eq
    rw [Finset.sum_filter, Finset.sum_filter]
    have hlhs : (∑ i : V, if G.connectedComponentMk i = c then Complex.normSq ((Θ *ᵥ v) i) else 0) =
        ∑ i : V, Complex.normSq ((Θ *ᵥ vc) i) :=
      Finset.sum_congr rfl fun i _ ↦ by rw [hΘvc i]; split_ifs <;> simp
    have hrhs : (∑ i : V, if G.connectedComponentMk i = c then Complex.normSq (v i) else 0) =
        ∑ i : V, Complex.normSq (vc i) :=
      Finset.sum_congr rfl fun i _ ↦ by dsimp only [vc]; split_ifs <;> simp
    rw [hlhs, hrhs, hsum_all]
  have hch_eq : ((misoChannel hRI Θ HIT) *ᵥ w) 0 =
      ∑ c ∈ C, ∑ i ∈ Finset.univ.filter (fun i ↦ G.connectedComponentMk i = c),
        hRI 0 i * (Θ *ᵥ v) i := by
    have hmul : ((misoChannel hRI Θ HIT) *ᵥ w) 0 = ∑ i : V, hRI 0 i * (Θ *ᵥ v) i := by
      simp only [misoChannel_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, v]; rfl
    rw [hmul, ← Finset.sum_fiberwise_of_maps_to (g := G.connectedComponentMk)
      (fun i _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ i))]
  have hnorm_le : ‖((misoChannel hRI Θ HIT) *ᵥ w) 0‖ ≤
      ∑ c ∈ C,
        Real.sqrt (∑ i ∈ Finset.univ.filter (fun i ↦ G.connectedComponentMk i = c),
          Complex.normSq (hRI 0 i)) *
        Real.sqrt (∑ i ∈ Finset.univ.filter (fun i ↦ G.connectedComponentMk i = c),
          Complex.normSq (v i)) := by
    rw [hch_eq]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ ↦ ?_)
    set s := Finset.univ.filter (fun i ↦ G.connectedComponentMk i = c)
    have htri : ‖∑ i ∈ s, hRI 0 i * (Θ *ᵥ v) i‖ ≤ ∑ i ∈ s, ‖hRI 0 i‖ * ‖(Θ *ᵥ v) i‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ by rw [norm_mul])
    have hcs : ∑ i ∈ s, ‖hRI 0 i‖ * ‖(Θ *ᵥ v) i‖ ≤
        Real.sqrt (∑ i ∈ s, Complex.normSq (hRI 0 i)) *
          Real.sqrt (∑ i ∈ s, Complex.normSq ((Θ *ᵥ v) i)) := by
      calc ∑ i ∈ s, ‖hRI 0 i‖ * ‖(Θ *ᵥ v) i‖
          ≤ Real.sqrt ((∑ i ∈ s, ‖hRI 0 i‖ ^ 2) * (∑ i ∈ s, ‖(Θ *ᵥ v) i‖ ^ 2)) :=
            Real.le_sqrt_of_sq_le
              (Finset.sum_mul_sq_le_sq_mul_sq s (fun i ↦ ‖hRI 0 i‖) (fun i ↦ ‖(Θ *ᵥ v) i‖))
        _ = Real.sqrt (∑ i ∈ s, ‖hRI 0 i‖ ^ 2) * Real.sqrt (∑ i ∈ s, ‖(Θ *ᵥ v) i‖ ^ 2) :=
            Real.sqrt_mul (Finset.sum_nonneg fun i _ ↦ sq_nonneg _) _
        _ = _ := by simp [Complex.normSq_eq_norm_sq]
    rw [← hslice_norm c]; exact htri.trans hcs
  rw [receivedPower_def, connectedComponentUpperBound_def]
  refine mul_le_mul_of_nonneg_left ?_ hPT
  rw [Complex.normSq_eq_norm_sq]
  nlinarith [norm_nonneg (((misoChannel hRI Θ HIT) *ᵥ w) 0), hnorm_le]

/-- **Appendix A inequality $\bar{P}_R^{\mathrm{DisC}} \le \bar{P}_R$**: by Cauchy–Schwarz across
connected components and the spectral-norm bound for unit-norm precoders,
`connectedComponentUpperBound PT G hRI (HIT *ᵥ w) ≤ receivedPowerUpperBound PT hRI HIT`. -/
theorem connectedComponentUpperBound_le_upperBound {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq W] {PT : ℝ} (hPT : 0 ≤ PT) (G : SimpleGraph V)
    (hRI : Matrix (Fin 1) V ℂ) (HIT : Matrix V W ℂ) {w : W → ℂ} (hw : vecNormSq w = 1) :
    connectedComponentUpperBound PT G hRI (HIT *ᵥ w) ≤ receivedPowerUpperBound PT hRI HIT := by
  classical
  let C : Finset G.ConnectedComponent := Finset.univ.image G.connectedComponentMk
  let A : G.ConnectedComponent → ℝ := fun c ↦
    ∑ i ∈ Finset.univ.filter (fun i ↦ G.connectedComponentMk i = c), Complex.normSq (hRI 0 i)
  let B : G.ConnectedComponent → ℝ := fun c ↦
    ∑ i ∈ Finset.univ.filter (fun i ↦ G.connectedComponentMk i = c), Complex.normSq ((HIT *ᵥ w) i)
  have hsumA : ∑ c ∈ C, Real.sqrt (A c) ^ 2 = vecNormSq (hRI 0) := by
    rw [Finset.sum_congr rfl fun c _ ↦ Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦
      Complex.normSq_nonneg _), vecNormSq_def]
    exact Finset.sum_fiberwise_of_maps_to (g := G.connectedComponentMk)
      (fun i _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ i)) _
  have hsumB : ∑ c ∈ C, Real.sqrt (B c) ^ 2 = vecNormSq (HIT *ᵥ w) := by
    rw [Finset.sum_congr rfl fun c _ ↦ Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦
      Complex.normSq_nonneg _), vecNormSq_def]
    exact Finset.sum_fiberwise_of_maps_to (g := G.connectedComponentMk)
      (fun i _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ i)) _
  have hHIT_le : vecNormSq (HIT *ᵥ w) ≤ ‖HIT.toEuclideanLin.toContinuousLinearMap‖ ^ 2 := by
    simpa [hw] using vecNormSq_mulVec_le_opNorm_sq HIT w
  rw [connectedComponentUpperBound_def, receivedPowerUpperBound_def, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hPT
  calc (∑ c ∈ C, Real.sqrt (A c) * Real.sqrt (B c)) ^ 2
      ≤ (∑ c ∈ C, Real.sqrt (A c) ^ 2) * (∑ c ∈ C, Real.sqrt (B c) ^ 2) :=
        Finset.sum_mul_sq_le_sq_mul_sq C (fun c ↦ Real.sqrt (A c)) (fun c ↦ Real.sqrt (B c))
    _ = vecNormSq (hRI 0) * vecNormSq (HIT *ᵥ w) := by rw [hsumA, hsumB]
    _ ≤ vecNormSq (hRI 0) * ‖HIT.toEuclideanLin.toContinuousLinearMap‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hHIT_le (vecNormSq_nonneg _)

end DisconnectedUpperBound

section Lemma1AndProposition1

/-- **Lemma 1, generic necessity (`\label{lem:connected}`, Appendix A)**: if a graph $G$ on
$N \ge 2$ ports is disconnected (`¬ G.Connected`), then for any $M \ge 1$ and $Z_0 \in \mathbb{R}$
there is a nonempty open channel neighborhood on which the BD-RIS strictly fails to reach
$\bar{P}_R$; hence `¬ IsGenericallyMISOOptimal Z0 G (Fin M)`. -/
theorem lem_connected_necessary_generic {N M : ℕ} (hN : 2 ≤ N) (hM : 1 ≤ M) (Z0 : ℝ)
    {G : SimpleGraph (Fin N)} (hdisc : ¬ G.Connected) :
    ¬ IsGenericallyMISOOptimal Z0 G (Fin M) := by
  classical
  have hne_fin : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  have hnot_all : ¬ ∀ u v : Fin N, G.Reachable u v := fun hall ↦ hdisc ⟨hall⟩
  push Not at hnot_all
  obtain ⟨u, v, huv_not_reach⟩ := hnot_all
  have hcc_ne : G.connectedComponentMk u ≠ G.connectedComponentMk v := fun hcc ↦
    huv_not_reach (SimpleGraph.ConnectedComponent.exact hcc)
  let m0 : Fin M := ⟨0, by omega⟩
  let h0 : Matrix (Fin 1) (Fin N) ℂ := Matrix.of fun _ k ↦ if k = u then 1 else 0
  let H0 : Matrix (Fin N) (Fin M) ℂ := Matrix.of fun i m ↦ if i = v ∧ m = m0 then 1 else 0
  let δ : ℝ := 1 / (16 * (((N * M : ℕ) : ℝ) + 1))
  have hδ_pos : 0 < δ := by positivity
  have hδ_lt : δ < 1 / 4 := by
    dsimp only [δ]; rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith [Nat.cast_nonneg (α := ℝ) (N * M)]
  have hNM_δ : ((N * M : ℕ) : ℝ) * δ ^ 2 ≤ 1 / 256 := by
    dsimp only [δ]
    rw [one_div, inv_pow, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hN_δ : (N : ℝ) * δ ^ 2 ≤ 1 / 256 := by
    have hle : (N : ℝ) ≤ ((N * M : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_mul_of_pos_right N (by omega : 0 < M)
    nlinarith [sq_nonneg δ]
  let U : Set (Matrix (Fin 1) (Fin N) ℂ × Matrix (Fin N) (Fin M) ℂ) :=
    {ch | (∀ k, ‖ch.1 0 k - h0 0 k‖ < δ) ∧ (∀ i m, ‖ch.2 i m - H0 i m‖ < δ)}
  have hU_open : IsOpen U := by
    rw [show U = (⋂ k : Fin N, {ch | ‖ch.1 0 k - h0 0 k‖ < δ}) ∩
      (⋂ p : Fin N × Fin M, {ch | ‖ch.2 p.1 p.2 -
        H0 p.1 p.2‖ < δ}) by ext ch; simp [U, Prod.forall]]
    exact (isOpen_iInter_of_finite fun k ↦ isOpen_lt
      (((continuous_matrix_entry 0 k).comp continuous_fst).sub continuous_const).norm
      continuous_const).inter (isOpen_iInter_of_finite fun p ↦ isOpen_lt
      (((continuous_matrix_entry p.1 p.2).comp continuous_snd).sub continuous_const).norm
      continuous_const)
  rintro ⟨S, _, hS_dense, hS_ach⟩
  obtain ⟨⟨hRI, HIT⟩, ⟨hh_close, hH_close⟩, hmemS⟩ :=
    hS_dense.inter_open_nonempty U hU_open ⟨(h0, H0), fun _ ↦ by simpa, fun _ _ ↦ by simpa⟩
  obtain ⟨B, w, hB, hsupp, hw, hopt⟩ := hS_ach (hRI, HIT) hmemS
  have hbound1 : ∀ z : ℂ, ‖z - 1‖ < δ → 3 / 4 < ‖z‖ ∧ ‖z‖ < 5 / 4 := fun z hz ↦ by
    have h1 : ‖(1 : ℂ)‖ ≤ ‖z‖ + ‖1 - z‖ := by simpa using norm_add_le z (1 - z)
    have h2 : ‖z‖ ≤ ‖(1 : ℂ)‖ + ‖z - 1‖ := by
      simpa [add_sub_cancel] using norm_add_le (1 : ℂ) (z - 1)
    rw [norm_sub_rev, norm_one] at h1; rw [norm_one] at h2; exact ⟨by linarith, by linarith⟩
  have hu_b := hbound1 (hRI 0 u) (by simpa [h0] using hh_close u)
  have hv_b := hbound1 (HIT v m0) (by simpa [H0] using hH_close v m0)
  have hhRI_lb : 9 / 16 < vecNormSq (hRI 0) := by
    have h1 : 9 / 16 < Complex.normSq (hRI 0 u) := by rw [Complex.normSq_eq_norm_sq]; nlinarith
    rw [vecNormSq_def]
    exact lt_of_lt_of_le h1 (Finset.single_le_sum (fun _ _ ↦ Complex.normSq_nonneg _)
      (Finset.mem_univ u))
  have hHIT_op_lb : 9 / 16 < ‖HIT.toEuclideanLin.toContinuousLinearMap‖ ^ 2 := by
    let e0 : Fin M → ℂ := Pi.single m0 (1 : ℂ)
    have he0 : vecNormSq e0 = 1 := by rw [vecNormSq_def]; simp [e0, Pi.single_apply]
    have hle := vecNormSq_mulVec_le_opNorm_sq HIT e0; rw [he0, mul_one] at hle
    have hsq : 9 / 16 < Complex.normSq ((HIT *ᵥ e0) v) := by
      rw [show (HIT *ᵥ e0) v = HIT v m0 by simp [e0, Matrix.mulVec, dotProduct, Pi.single_apply],
        Complex.normSq_eq_norm_sq]; nlinarith
    have h1 : 9 / 16 < vecNormSq (HIT *ᵥ e0) := by
      rw [vecNormSq_def]
      exact lt_of_lt_of_le hsq (Finset.single_le_sum (fun _ _ ↦ Complex.normSq_nonneg _)
        (Finset.mem_univ v))
    linarith
  have hub_gt : (1 / 4 : ℝ) < receivedPowerUpperBound 1 hRI HIT := by
    rw [receivedPowerUpperBound_def, one_mul]; nlinarith
  let C : Finset G.ConnectedComponent := Finset.univ.image G.connectedComponentMk
  let cu : G.ConnectedComponent := G.connectedComponentMk u
  have hcu_mem : cu ∈ C := Finset.mem_image_of_mem _ (Finset.mem_univ u)
  let A : G.ConnectedComponent → ℝ := fun c ↦
    ∑ i ∈ Finset.univ.filter (fun i ↦ G.connectedComponentMk i = c), Complex.normSq (hRI 0 i)
  let Bv : G.ConnectedComponent → ℝ := fun c ↦
    ∑ i ∈ Finset.univ.filter (fun i ↦ G.connectedComponentMk i = c), Complex.normSq ((HIT *ᵥ w) i)
  have hA_nn : ∀ c, 0 ≤ A c := fun _ ↦ Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _
  have hBv_nn : ∀ c, 0 ≤ Bv c := fun _ ↦ Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _
  have hh_off_sum : ∑ k ∈ Finset.univ.erase u, Complex.normSq (hRI 0 k) ≤ 1 / 256 := by
    calc ∑ k ∈ Finset.univ.erase u, Complex.normSq (hRI 0 k)
        ≤ ∑ _k ∈ Finset.univ.erase u, δ ^ 2 := Finset.sum_le_sum fun k hk ↦ by
          have hlt : ‖hRI 0 k‖ < δ := by simpa [h0, Finset.ne_of_mem_erase hk] using hh_close k
          rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg (hRI 0 k)]
      _ ≤ ∑ _k : Fin N, δ ^ 2 := Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
      _ = (N : ℝ) * δ ^ 2 := by simp
      _ ≤ 1 / 256 := hN_δ
  have hsplit_h : Complex.normSq (hRI 0 u) +
      ∑ k ∈ Finset.univ.erase u, Complex.normSq (hRI 0 k) = vecNormSq (hRI 0) := by
    rw [vecNormSq_def]
    exact Finset.add_sum_erase Finset.univ (fun k ↦ Complex.normSq (hRI 0 k)) (Finset.mem_univ u)
  have hA_cu_le : A cu ≤ 4 := by
    have hle : A cu ≤ vecNormSq (hRI 0) := by
      rw [vecNormSq_def]; exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Complex.normSq_nonneg _
    rw [← hsplit_h, Complex.normSq_eq_norm_sq] at hle; nlinarith [norm_nonneg (hRI 0 u)]
  have hBv_cu_le : Bv cu ≤ 1 / 256 := by
    calc Bv cu
        ≤ ∑ i ∈ Finset.univ.filter (fun i ↦ G.connectedComponentMk i = cu),
            ∑ m : Fin M, Complex.normSq (HIT i m) :=
          Finset.sum_le_sum fun i _ ↦ by simpa [hw] using row_normSq_mulVec_le HIT w i
      _ ≤ ∑ i ∈ Finset.univ.filter (fun i ↦ G.connectedComponentMk i = cu), ∑ _m : Fin M, δ ^ 2 :=
          Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum fun m _ ↦ by
            have hiv : i ≠ v := fun h ↦
              hcc_ne ((Finset.mem_filter.mp hi).2.symm.trans (congrArg G.connectedComponentMk h))
            have hlt : ‖HIT i m‖ < δ := by simpa [H0, hiv] using hH_close i m
            rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg (HIT i m)]
      _ ≤ ∑ _i : Fin N, ∑ _m : Fin M, δ ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      _ = ((N * M : ℕ) : ℝ) * δ ^ 2 := by simp [Nat.cast_mul, mul_assoc]
      _ ≤ 1 / 256 := hNM_δ
  have hA_other_le : ∑ c ∈ C.erase cu, A c ≤ 1 / 256 := by
    have hsum_all : ∑ c ∈ C, A c = vecNormSq (hRI 0) := by
      rw [vecNormSq_def]; exact Finset.sum_fiberwise_of_maps_to (g := G.connectedComponentMk)
        (fun i _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ i)) _
    have hu_in_cu : Complex.normSq (hRI 0 u) ≤ A cu :=
      Finset.single_le_sum (fun _ _ ↦ Complex.normSq_nonneg _)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ u, rfl⟩)
    have h1 : A cu + ∑ c ∈ C.erase cu, A c = vecNormSq (hRI 0) := by
      rw [Finset.add_sum_erase _ _ hcu_mem, hsum_all]
    linarith
  have hBv_other_le : ∑ c ∈ C.erase cu, Bv c ≤ 4 := by
    have hsum_all : ∑ c ∈ C, Bv c = vecNormSq (HIT *ᵥ w) := by
      rw [vecNormSq_def]; exact Finset.sum_fiberwise_of_maps_to (g := G.connectedComponentMk)
        (fun i _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ i)) _
    have hle1 : ∑ c ∈ C.erase cu, Bv c ≤ vecNormSq (HIT *ᵥ w) := by
      rw [← hsum_all]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset cu C) fun c _ _ ↦ hBv_nn c
    have hfrob : vecNormSq (HIT *ᵥ w) ≤ ∑ p : Fin N × Fin M, Complex.normSq (HIT p.1 p.2) := by
      rw [Fintype.sum_prod_type' (fun i m ↦ Complex.normSq (HIT i m))]
      simpa [hw] using vecNormSq_mulVec_le_frobenius HIT w
    have hoff : ∑ p ∈ Finset.univ.erase (v, m0), Complex.normSq (HIT p.1 p.2) ≤ 1 / 256 := by
      calc ∑ p ∈ Finset.univ.erase (v, m0), Complex.normSq (HIT p.1 p.2)
          ≤ ∑ _p ∈ Finset.univ.erase (v, m0), δ ^ 2 := Finset.sum_le_sum fun p hp ↦ by
            have hpne : ¬ (p.1 = v ∧ p.2 = m0) := fun ⟨h1, h2⟩ ↦
              Finset.ne_of_mem_erase hp (Prod.ext h1 h2)
            have hlt : ‖HIT p.1 p.2‖ < δ := by simpa [H0, hpne] using hH_close p.1 p.2
            rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg (HIT p.1 p.2)]
        _ ≤ ∑ _p : Fin N × Fin M, δ ^ 2 := Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
        _ = ((N * M : ℕ) : ℝ) * δ ^ 2 := by simp [Nat.cast_mul]
        _ ≤ 1 / 256 := hNM_δ
    rw [← Finset.add_sum_erase Finset.univ (fun p : Fin N × Fin M ↦ Complex.normSq (HIT p.1 p.2))
      (Finset.mem_univ (v, m0)), Complex.normSq_eq_norm_sq] at hfrob
    nlinarith [norm_nonneg (HIT v m0)]
  have hterm_cu : Real.sqrt (A cu) * Real.sqrt (Bv cu) ≤ 1 / 8 := by
    have h1 : Real.sqrt (A cu) ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
    have h2 : Real.sqrt (Bv cu) ≤ 1 / 16 := Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
    nlinarith [Real.sqrt_nonneg (A cu), Real.sqrt_nonneg (Bv cu)]
  have hterm_other : ∑ c ∈ C.erase cu, Real.sqrt (A c) * Real.sqrt (Bv c) ≤ 1 / 8 := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (C.erase cu)
      (fun c ↦ Real.sqrt (A c)) (fun c ↦ Real.sqrt (Bv c))
    rw [Finset.sum_congr rfl fun c _ ↦ Real.sq_sqrt (hA_nn c),
      Finset.sum_congr rfl fun c _ ↦ Real.sq_sqrt (hBv_nn c)] at hcs
    have ha0 : 0 ≤ ∑ c ∈ C.erase cu, A c := Finset.sum_nonneg fun c _ ↦ hA_nn c
    have hb0 : 0 ≤ ∑ c ∈ C.erase cu, Bv c := Finset.sum_nonneg fun c _ ↦ hBv_nn c
    have hnn : 0 ≤ ∑ c ∈ C.erase cu, Real.sqrt (A c) * Real.sqrt (Bv c) :=
      Finset.sum_nonneg fun c _ ↦ mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    nlinarith
  have hsum_le : ∑ c ∈ C, Real.sqrt (A c) * Real.sqrt (Bv c) ≤ 1 / 4 := by
    rw [← Finset.add_sum_erase _ _ hcu_mem]; linarith
  have hsum_nn : 0 ≤ ∑ c ∈ C, Real.sqrt (A c) * Real.sqrt (Bv c) :=
    Finset.sum_nonneg fun c _ ↦ mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hdisc_ub : connectedComponentUpperBound 1 G hRI (HIT *ᵥ w) ≤ 1 / 16 := by
    rw [connectedComponentUpperBound_def, one_mul]
    change (∑ c ∈ C, Real.sqrt (A c) * Real.sqrt (Bv c)) ^ 2 ≤ 1 / 16; nlinarith
  have hp_le := receivedPower_le_connectedComponentUpperBound zero_le_one Z0 hB hsupp hRI HIT w
  linarith [hopt 1 zero_le_one]

/-- **Lemma 1, necessity (`\label{lem:connected}`, Appendix A)**: if a graph $G$ on $N \ge 2$
ports is disconnected (`¬ G.Connected`), then for any $M \ge 1$ and $Z_0 \in \mathbb{R}$ the
corresponding BD-RIS is not MISO optimal (`¬ IsMISOOptimal Z0 G (Fin M)`). -/
theorem lem_connected_necessary {N M : ℕ} (hN : 2 ≤ N) (hM : 1 ≤ M) (Z0 : ℝ)
    {G : SimpleGraph (Fin N)} (hdisc : ¬ G.Connected) :
    ¬ IsMISOOptimal Z0 G (Fin M) :=
  fun hiso ↦ lem_connected_necessary_generic hN hM Z0 hdisc
    ⟨Set.univ, isOpen_univ, dense_univ, fun ch _ ↦ hiso ch.1 ch.2⟩

private def walkToDeleteEdgesOfNotMem {V : Type*} {T : SimpleGraph V} {e : Sym2 V} :
    ∀ {a b : V} (p : T.Walk a b), e ∉ p.edges → (T.deleteEdges {e}).Walk a b
  | _, _, Walk.nil, _ => Walk.nil
  | _, _, Walk.cons hadj p, hnot => by
    rw [Walk.edges_cons, List.mem_cons, not_or] at hnot
    refine Walk.cons ?_ (walkToDeleteEdgesOfNotMem p hnot.2)
    rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]
    exact ⟨hadj, Ne.symm hnot.1⟩

/-- Every connected simple graph on `Fin N` ($N \ge 1$) contains a spanning tree $T \le G$. -/
theorem exists_spanningTree_of_connected {N : ℕ} (hN : 0 < N) {G : SimpleGraph (Fin N)}
    (hG : G.Connected) :
    ∃ T : SimpleGraph (Fin N), T ≤ G ∧ T.IsTree := by
  classical
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  let S : Finset (SimpleGraph (Fin N)) := Finset.univ.filter fun H ↦ H ≤ G ∧ H.Connected
  have hGS : G ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ G, le_rfl, hG⟩
  obtain ⟨T, hTS, hTmin⟩ := Finset.exists_min_image S (fun H ↦ H.edgeFinset.card) ⟨G, hGS⟩
  obtain ⟨_, hTG, hTconn⟩ := Finset.mem_filter.mp hTS
  refine ⟨T, hTG, hTconn, fun v c hc ↦ ?_⟩
  cases c with
  | nil => exact hc.ne_nil rfl
  | @cons _ w _ hadj p =>
    have hnot_mem : s(v, w) ∉ p.edges := by
      have hnodup := hc.edges_nodup; rw [Walk.edges_cons, List.nodup_cons] at hnodup; exact hnodup.1
    let T' : SimpleGraph (Fin N) := T.deleteEdges {s(v, w)}
    have hp' : T'.Walk w v := walkToDeleteEdgesOfNotMem p hnot_mem
    have hT'conn : T'.Connected := ⟨fun a b ↦ by
      obtain ⟨q⟩ := hTconn a b
      induction q with
      | nil => exact Reachable.refl _
      | @cons x y z hxy _ ih =>
        refine Reachable.trans ?_ ih
        by_cases heq : s(x, y) = s(v, w)
        · rw [Sym2.eq_iff] at heq; rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨hp'.reverse⟩
          · exact ⟨hp'⟩
        · exact Adj.reachable ((SimpleGraph.deleteEdges_adj ..).mpr ⟨hxy, heq⟩)⟩
    have hT'S : T' ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ T', (SimpleGraph.deleteEdges_le _).trans hTG, hT'conn⟩
    have hsub : T'.edgeFinset ⊂ T.edgeFinset := Finset.ssubset_iff_subset_ne.mpr
      ⟨fun e he ↦ by
        rw [mem_edgeFinset] at he ⊢
        exact SimpleGraph.edgeSet_mono (SimpleGraph.deleteEdges_le _) he,
       fun heq ↦ by
        have hmem : s(v, w) ∈ T'.edgeFinset := by rw [heq, mem_edgeFinset]; exact hadj
        rw [mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.deleteEdges_adj,
          Set.mem_singleton_iff] at hmem; exact hmem.2 rfl⟩
    have hlt := Finset.card_lt_card hsub
    have hle : T.edgeFinset.card ≤ T'.edgeFinset.card := by convert hTmin T' hT'S
    omega

/-- **Lemma 1, generic sufficiency (`\label{lem:connected}`, Section IV.A & Appendix A)**:
given a spanning tree $T \le G$ on $N \ge 1$ ports, $Z_0 \in \mathbb{R}$, channel
$(\mathbf{h}_{RI}, \mathbf{H}_{IT})$ with $\|\mathbf{h}_{RI}\|_2 > 0$, and singular pair
$(\mathbf{w}, \mathbf{u}_{IT})$ satisfying $\|\mathbf{u}_{IT}\|_2 = 1$,
$\mathbf{H}_{IT}\mathbf{w} = \|\mathbf{H}_{IT}\|_{\mathrm{op}} \mathbf{u}_{IT}$, and
`TreeEdgeNonCollinear T α`, `algBDesign T Z0 uIT (unitConjRowVec hRI)` is symmetric, supported on
$G$, and achieves $P_R = \bar{P}_R$ for all $P_T \ge 0$. -/
theorem lem_connected_sufficient_of_spanningTree {N M : ℕ} (hN : 0 < N)
    {G T : SimpleGraph (Fin N)} [DecidableRel T.Adj] (hTG : T ≤ G) (hT : T.IsTree)
    (Z0 : ℝ) {hRI : Matrix (Fin 1) (Fin N) ℂ} (hhRI : 0 < vecNormSq (hRI 0))
    (HIT : Matrix (Fin N) (Fin M) ℂ) {w : Fin M → ℂ} {uIT : Fin N → ℂ}
    (huIT : vecNormSq uIT = 1)
    (hsing : HIT *ᵥ w = (‖HIT.toEuclideanLin.toContinuousLinearMap‖ : ℂ) • uIT)
    (hnc : TreeEdgeNonCollinear T ((Complex.I * (Z0 : ℂ)) • (uIT + unitConjRowVec hRI))) :
    let B := algBDesign T Z0 uIT (unitConjRowVec hRI)
    B.IsSymm ∧ B.IsGraphSupported G ∧
      ∀ PT : ℝ, 0 ≤ PT →
        receivedPower PT hRI (cayleyScattering Z0 B) HIT w =
          receivedPowerUpperBound PT hRI HIT := by
  intro B
  refine ⟨algBDesign_isSymm T Z0 uIT (unitConjRowVec hRI),
    (algBDesign_isGraphSupported T Z0 uIT (unitConjRowVec hRI)).mono hTG, fun PT _ ↦ ?_⟩
  have hΘu :=
    algBDesign_cayley_mulVec hN hT Z0 (huIT.trans (vecNormSq_unitConjRowVec hhRI).symm) hnc
  set σ : ℝ := ‖HIT.toEuclideanLin.toContinuousLinearMap‖
  set r : ℝ := Real.sqrt (vecNormSq (hRI 0))
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hhRI
  have hr_sq : r ^ 2 = vecNormSq (hRI 0) := Real.sq_sqrt hhRI.le
  have hch0 : ((misoChannel hRI (cayleyScattering Z0 B) HIT) *ᵥ w) 0 = (σ * r : ℂ) := by
    rw [misoChannel_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec w, ← Matrix.mulVec_mulVec w,
      hsing, Matrix.mulVec_smul, hΘu, Matrix.mulVec_apply, dotProduct]
    have hterm : ∀ k : Fin N, hRI 0 k * (((σ : ℂ) • unitConjRowVec hRI) k) =
        ((σ : ℂ) / (r : ℂ)) * (Complex.normSq (hRI 0 k) : ℂ) := fun k ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, unitConjRowVec_apply, r]
      calc hRI 0 k * ((σ : ℂ) * (star (hRI 0 k) / (r : ℂ)))
          = ((σ : ℂ) / (r : ℂ)) * (hRI 0 k * starRingEnd ℂ (hRI 0 k)) := by rw [star_def]; ring
        _ = ((σ : ℂ) / (r : ℂ)) * (Complex.normSq (hRI 0 k) : ℂ) := by rw [Complex.mul_conj]
    refine (Finset.sum_congr rfl fun k _ ↦ hterm k).trans ?_
    rw [← Finset.mul_sum, ← Complex.ofReal_sum, ← vecNormSq_def, ← hr_sq]; push_cast
    rw [sq, ← mul_assoc, div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hr_pos.ne')]
  rw [receivedPower_def, receivedPowerUpperBound_def, hch0, ← Complex.ofReal_mul,
    Complex.normSq_ofReal]
  calc PT * (σ * r * (σ * r)) = PT * r ^ 2 * σ ^ 2 := by ring
    _ = PT * vecNormSq (hRI 0) * σ ^ 2 := by rw [hr_sq]

/-- Channel-level attainment of $\bar{P}_R$ via any spanning tree $T \le G$ whenever
$\mathbf{h}_{RI} \ne 0$ and `TreeEdgeNonCollinear` holds at the dominant left singular vector. -/
theorem achievesMISOUpperBound_of_spanningTree {N M : ℕ} (hN : 0 < N) (hM : 0 < M)
    {G T : SimpleGraph (Fin N)} (hTG : T ≤ G) (hT : T.IsTree) (Z0 : ℝ)
    {hRI : Matrix (Fin 1) (Fin N) ℂ} (hhRI : 0 < vecNormSq (hRI 0))
    (HIT : Matrix (Fin N) (Fin M) ℂ)
    (hnc : TreeEdgeNonCollinear T
      ((Complex.I * (Z0 : ℂ)) • (dominantLeftSingularVec hN hM HIT + unitConjRowVec hRI))) :
    AchievesMISOUpperBound Z0 G hRI HIT := by
  classical
  have hres := lem_connected_sufficient_of_spanningTree hN hTG hT Z0 hhRI HIT
    (vecNormSq_dominantLeftSingularVec hN hM HIT) (mulVec_dominantRightSingularVec hN hM HIT) hnc
  exact ⟨algBDesign T Z0 (dominantLeftSingularVec hN hM HIT) (unitConjRowVec hRI),
    dominantRightSingularVec hN hM HIT, hres.1, hres.2.1,
    vecNormSq_dominantRightSingularVec hN hM HIT, hres.2.2⟩

private lemma exists_entrywise_ball_subset_prod {N M : ℕ}
    {U : Set (Matrix (Fin 1) (Fin N) ℂ × Matrix (Fin N) (Fin M) ℂ)}
    (hU : IsOpen U) {h0 : Matrix (Fin 1) (Fin N) ℂ} {H0 : Matrix (Fin N) (Fin M) ℂ}
    (hmem : (h0, H0) ∈ U) :
    ∃ δ > 0, ∀ (h : Matrix (Fin 1) (Fin N) ℂ) (H : Matrix (Fin N) (Fin M) ℂ),
      (∀ k, ‖h 0 k - h0 0 k‖ < δ) → (∀ i m, ‖H i m - H0 i m‖ < δ) → (h, H) ∈ U := by
  let φ : (Fin 1 → Fin N → ℂ) × (Fin N → Fin M → ℂ) →
      Matrix (Fin 1) (Fin N) ℂ × Matrix (Fin N) (Fin M) ℂ := fun p ↦ (Matrix.of p.1, Matrix.of p.2)
  have hφ : Continuous φ := continuous_id
  obtain ⟨δ, hδ, hball⟩ :=
    Metric.isOpen_iff.mp (hU.preimage hφ) (Matrix.of.symm h0, Matrix.of.symm H0) hmem
  refine ⟨δ, hδ, fun h H hh hH ↦ hball (a := (Matrix.of.symm h, Matrix.of.symm H)) ?_⟩
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, dist_pi_lt_iff hδ, dist_pi_lt_iff hδ]
  exact ⟨fun r ↦ by
      fin_cases r; exact (dist_pi_lt_iff hδ).mpr fun k ↦ by simpa [dist_eq_norm] using hh k,
    fun i ↦ (dist_pi_lt_iff hδ).mpr fun m ↦ by simpa [dist_eq_norm] using hH i m⟩

private lemma exists_entrywise_ball_subset_vec_row {N : ℕ}
    {U : Set ((Fin N → ℂ) × Matrix (Fin 1) (Fin N) ℂ)}
    (hU : IsOpen U) {u0 : Fin N → ℂ} {h1 : Matrix (Fin 1) (Fin N) ℂ} (hmem : (u0, h1) ∈ U) :
    ∃ r > 0, ∀ (u : Fin N → ℂ) (h : Matrix (Fin 1) (Fin N) ℂ),
      (∀ k, ‖u k - u0 k‖ < r) → (∀ k, ‖h 0 k - h1 0 k‖ < r) → (u, h) ∈ U := by
  let φ : (Fin N → ℂ) × (Fin 1 → Fin N → ℂ) → (Fin N → ℂ) × Matrix (Fin 1) (Fin N) ℂ :=
    fun p ↦ (p.1, Matrix.of p.2)
  have hφ : Continuous φ := continuous_id
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (hU.preimage hφ) (u0, Matrix.of.symm h1) hmem
  refine ⟨r, hr, fun u h hu hh ↦ hball (a := (u, Matrix.of.symm h)) ?_⟩
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, dist_pi_lt_iff hr, dist_pi_lt_iff hr]
  exact ⟨fun k ↦ by simpa [dist_eq_norm] using hu k, fun idx ↦ by
    fin_cases idx; exact (dist_pi_lt_iff hr).mpr fun k ↦ by simpa [dist_eq_norm] using hh k⟩

private lemma star_dominantLeft_dotProduct_mulVec_eq_zero {N M : ℕ}
    (H0 : Matrix (Fin N) (Fin M) ℂ) {w0 : Fin M → ℂ} {u0 : Fin N → ℂ}
    (hw0 : vecNormSq w0 = 1) (hu0 : vecNormSq u0 = 1)
    (hsing : H0 *ᵥ w0 = (‖H0.toEuclideanLin.toContinuousLinearMap‖ : ℂ) • u0)
    {y : Fin M → ℂ} (hy : star w0 ⬝ᵥ y = 0) :
    star u0 ⬝ᵥ (H0 *ᵥ y) = 0 := by
  set σ0 : ℝ := ‖H0.toEuclideanLin.toContinuousLinearMap‖
  by_cases hσ0 : σ0 = 0
  · have h0 : vecNormSq (H0 *ᵥ y) = 0 := by
      have hle : vecNormSq (H0 *ᵥ y) ≤ σ0 ^ 2 * vecNormSq y := vecNormSq_mulVec_le_opNorm_sq H0 y
      rw [hσ0, zero_pow two_ne_zero, zero_mul] at hle
      exact le_antisymm hle (vecNormSq_nonneg _)
    have hHy0 : H0 *ᵥ y = 0 := by
      rw [vecNormSq_def] at h0; ext i
      exact Complex.normSq_eq_zero.mp
        ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Complex.normSq_nonneg _).mp h0 i
          (Finset.mem_univ i))
    rw [hHy0, dotProduct_zero]
  · set z : ℂ := star (H0 *ᵥ w0) ⬝ᵥ (H0 *ᵥ y)
    have hre_zero : ∀ ω : ℂ, Complex.normSq ω = 1 → (ω * z).re = 0 := by
      intro ω hω
      set a : ℝ := (ω * z).re
      set b : ℝ := vecNormSq (H0 *ᵥ y) - σ0 ^ 2 * vecNormSq y
      have hquad : ∀ t : ℝ, 2 * t * a + t ^ 2 * b ≤ 0 := fun t ↦ by
        let c : ℂ := (t : ℂ) * ω
        have hc : Complex.normSq c = t ^ 2 := by
          simp [c, Complex.normSq_mul, Complex.normSq_ofReal, hω, sq]
        have hv : vecNormSq (w0 + c • y) = 1 + t ^ 2 * vecNormSq y := by
          rw [vecNormSq_add_eq, dotProduct_smul, hy, smul_zero, Complex.zero_re, mul_zero,
            add_zero, hw0, vecNormSq_smul, hc]
        have hHw0 : vecNormSq (H0 *ᵥ w0) = σ0 ^ 2 := by
          rw [hsing, vecNormSq_smul, hu0, mul_one, Complex.normSq_ofReal, sq]
        have hdot : (star (H0 *ᵥ w0) ⬝ᵥ (c • (H0 *ᵥ y))).re = t * a := by
          rw [dotProduct_smul, smul_eq_mul]
          change ((t : ℂ) * ω * z).re = t * (ω * z).re
          rw [mul_assoc, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        have hHv : vecNormSq (H0 *ᵥ (w0 + c • y)) =
            σ0 ^ 2 + 2 * t * a + t ^ 2 * vecNormSq (H0 *ᵥ y) := by
          rw [Matrix.mulVec_add, Matrix.mulVec_smul, vecNormSq_add_eq, hHw0, hdot, vecNormSq_smul,
            hc]; ring
        have hle : vecNormSq (H0 *ᵥ (w0 + c • y)) ≤ σ0 ^ 2 * vecNormSq (w0 + c • y) :=
          vecNormSq_mulVec_le_opNorm_sq H0 (w0 + c • y)
        rw [hHv, hv] at hle; dsimp only [b]; linarith
      by_contra ha
      let M0 : ℝ := |b| + 1
      have hM0 : 0 < M0 := by positivity
      have hb_ge : -M0 ≤ b := by have := neg_abs_le b; dsimp only [M0]; linarith
      let t0 : ℝ := a / (2 * M0)
      have h1 : 2 * t0 * a = a ^ 2 / M0 := by dsimp only [t0]; field_simp
      have h2 : -(a ^ 2 / (4 * M0)) ≤ t0 ^ 2 * b := by
        have ht2 : t0 ^ 2 = a ^ 2 / (4 * M0 ^ 2) := by dsimp only [t0]; field_simp; ring
        rw [ht2]
        have hmul := mul_le_mul_of_nonneg_left hb_ge (by positivity : 0 ≤ a ^ 2 / (4 * M0 ^ 2))
        have heq : a ^ 2 / (4 * M0 ^ 2) * (-M0) = -(a ^ 2 / (4 * M0)) := by field_simp
        linarith
      have hpos : 0 < 3 * a ^ 2 / (4 * M0) := by have := sq_pos_of_ne_zero ha; positivity
      have hsub : a ^ 2 / M0 - a ^ 2 / (4 * M0) = 3 * a ^ 2 / (4 * M0) := by field_simp; ring
      linarith [hquad t0, hsub]
    have hz0 : z = 0 := Complex.ext (by simpa using hre_zero 1 (by simp))
      (by simpa [Complex.mul_re] using hre_zero Complex.I (by simp))
    have hscale : (σ0 : ℂ) * (star u0 ⬝ᵥ (H0 *ᵥ y)) = 0 := by
      have hstar : star (H0 *ᵥ w0) = (σ0 : ℂ) • star u0 := by ext i; simp [hsing]
      rw [← smul_eq_mul, ← smul_dotProduct, ← hstar]; exact hz0
    exact (mul_eq_zero.mp hscale).resolve_left (Complex.ofReal_ne_zero.mpr hσ0)

private lemma rankOnePerturb_decomp {N M : ℕ} (hN : 0 < N) (hM : 0 < M)
    (H0 : Matrix (Fin N) (Fin M) ℂ) {ε : ℝ} (hε : 0 < ε) :
    let w0 := dominantRightSingularVec hN hM H0
    let u0 := dominantLeftSingularVec hN hM H0
    let σ0 := ‖H0.toEuclideanLin.toContinuousLinearMap‖
    let Htilde : Matrix (Fin N) (Fin M) ℂ :=
      Matrix.of fun i m ↦ H0 i m + (ε : ℂ) * u0 i * star (w0 m)
    Htilde *ᵥ w0 = ((σ0 + ε : ℝ) : ℂ) • u0 ∧
      ‖Htilde.toEuclideanLin.toContinuousLinearMap‖ = σ0 + ε ∧
      ∀ w : Fin M → ℂ,
        let c := star w0 ⬝ᵥ w; let y := w - c • w0
        vecNormSq w = Complex.normSq c + vecNormSq y ∧
          Htilde *ᵥ w = (((σ0 + ε : ℝ) : ℂ) * c) • u0 + H0 *ᵥ y ∧
          vecNormSq (Htilde *ᵥ w) = (σ0 + ε) ^ 2 * Complex.normSq c + vecNormSq (H0 *ᵥ y) := by
  intro w0 u0 σ0 Htilde
  have hσ0_nn : 0 ≤ σ0 := norm_nonneg _
  have hw0 : vecNormSq w0 = 1 := vecNormSq_dominantRightSingularVec hN hM H0
  have hu0 : vecNormSq u0 = 1 := vecNormSq_dominantLeftSingularVec hN hM H0
  have hsing0 : H0 *ᵥ w0 = (σ0 : ℂ) • u0 := mulVec_dominantRightSingularVec hN hM H0
  have hsw0w0 : star w0 ⬝ᵥ w0 = 1 := by
    have hsum : star w0 ⬝ᵥ w0 = (vecNormSq w0 : ℂ) := by
      rw [dotProduct, vecNormSq_def, Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun m _ ↦ by rw [Pi.star_apply, mul_comm, star_def,
        Complex.mul_conj]
    rw [hsum, hw0, Complex.ofReal_one]
  have hdecomp : ∀ w : Fin M → ℂ,
      let c := star w0 ⬝ᵥ w; let y := w - c • w0
      vecNormSq w = Complex.normSq c + vecNormSq y ∧
        Htilde *ᵥ w = (((σ0 + ε : ℝ) : ℂ) * c) • u0 + H0 *ᵥ y ∧
        vecNormSq (Htilde *ᵥ w) = (σ0 + ε) ^ 2 * Complex.normSq c + vecNormSq (H0 *ᵥ y) := by
    intro w c y
    have hy_orth : star w0 ⬝ᵥ y = 0 := by
      dsimp only [y, c]; rw [dotProduct_sub, dotProduct_smul, hsw0w0, smul_eq_mul, mul_one,
        sub_self]
    have hw_split : w = c • w0 + y := by dsimp only [y]; abel
    have hw_norm : vecNormSq w = Complex.normSq c + vecNormSq y := by
      conv_lhs => rw [hw_split]
      have hst : star (c • w0) = star c • star w0 := by ext m; simp
      rw [vecNormSq_add_eq, hst, smul_dotProduct, hy_orth, smul_zero, Complex.zero_re, mul_zero,
        add_zero, vecNormSq_smul, hw0, mul_one]
    have hHtilde_w : Htilde *ᵥ w = (((σ0 + ε : ℝ) : ℂ) * c) • u0 + H0 *ᵥ y := by
      have hadd : Htilde *ᵥ w = H0 *ᵥ w + ((ε : ℂ) * c) • u0 := by
        ext i
        simp only [Htilde, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.add_apply,
          Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib, c]
        congr 1; rw [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ ↦ by simp only [Pi.star_apply]; ring
      rw [hadd, hw_split, Matrix.mulVec_add, Matrix.mulVec_smul, hsing0, smul_smul]
      ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_add]; ring
    have hu0_orth := star_dominantLeft_dotProduct_mulVec_eq_zero H0 hw0 hu0 hsing0 hy_orth
    have hHtilde_norm :
        vecNormSq (Htilde *ᵥ w) = (σ0 + ε) ^ 2 * Complex.normSq c + vecNormSq (H0 *ᵥ y) := by
      have hst : star ((((σ0 + ε : ℝ) : ℂ) * c) • u0) =
          star (((σ0 + ε : ℝ) : ℂ) * c) • star u0 := by ext i; simp
      rw [hHtilde_w, vecNormSq_add_eq, hst, smul_dotProduct, hu0_orth, smul_zero, Complex.zero_re,
        mul_zero, add_zero, vecNormSq_smul, hu0, mul_one, Complex.normSq_mul,
        Complex.normSq_ofReal, sq]
    exact ⟨hw_norm, hHtilde_w, hHtilde_norm⟩
  have hHtilde_w0 : Htilde *ᵥ w0 = ((σ0 + ε : ℝ) : ℂ) • u0 := by
    have hd : Htilde *ᵥ w0 = (((σ0 + ε : ℝ) : ℂ) * (star w0 ⬝ᵥ w0)) • u0 +
        H0 *ᵥ (w0 - (star w0 ⬝ᵥ w0) • w0) := (hdecomp w0).2.1
    rw [hsw0w0, mul_one, one_smul, sub_self, Matrix.mulVec_zero, add_zero] at hd
    exact hd
  have hHtilde_op : ‖Htilde.toEuclideanLin.toContinuousLinearMap‖ = σ0 + ε := by
    refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ (by linarith) fun vE ↦ ?_) ?_
    · set v : Fin M → ℂ := vE.ofLp
      have hd := hdecomp v
      have hHy : vecNormSq (H0 *ᵥ (v - (star w0 ⬝ᵥ v) • w0)) ≤
          σ0 ^ 2 * vecNormSq (v - (star w0 ⬝ᵥ v) • w0) :=
        vecNormSq_mulVec_le_opNorm_sq H0 _
      have hv_sq : ‖vE‖ ^ 2 = vecNormSq v := by
        rw [EuclideanSpace.norm_sq_eq, vecNormSq_def]; simp [v, Complex.normSq_eq_norm_sq]
      have hTv_sq : ‖Htilde.toEuclideanLin.toContinuousLinearMap vE‖ ^ 2 =
          vecNormSq (Htilde *ᵥ v) := by
        have hlin : WithLp.toLp 2 (Htilde *ᵥ v) =
            Htilde.toEuclideanLin.toContinuousLinearMap vE := by
          ext i; simp [v, Matrix.toEuclideanLin]
        rw [← hlin, EuclideanSpace.norm_sq_eq, vecNormSq_def]; simp [Complex.normSq_eq_norm_sq]
      have hsq : vecNormSq (Htilde *ᵥ v) ≤ (σ0 + ε) ^ 2 * vecNormSq v := by
        rw [hd.2.2, hd.1]
        have h2 := hHy.trans (mul_le_mul_of_nonneg_right (by nlinarith : σ0 ^ 2 ≤ (σ0 + ε) ^ 2)
          (vecNormSq_nonneg _))
        linarith
      rw [← hTv_sq, ← hv_sq] at hsq
      have hrhs_nn : 0 ≤ (σ0 + ε) * ‖vE‖ := mul_nonneg (by linarith) (norm_nonneg vE)
      nlinarith [norm_nonneg (Htilde.toEuclideanLin.toContinuousLinearMap vE), hrhs_nn]
    · have hle := vecNormSq_mulVec_le_opNorm_sq Htilde w0
      rw [hHtilde_w0, vecNormSq_smul, hu0, mul_one, Complex.normSq_ofReal, sq, hw0, mul_one] at hle
      nlinarith [norm_nonneg Htilde.toEuclideanLin.toContinuousLinearMap]
  exact ⟨hHtilde_w0, hHtilde_op, hdecomp⟩

private lemma rankOnePerturb_y_bound {N M : ℕ} (hN : 0 < N) (hM : 0 < M)
    (H0 H : Matrix (Fin N) (Fin M) ℂ) {ε ρ0 η : ℝ} (hε : 0 < ε) (hρ0 : 0 < ρ0) (hρ0_le : ρ0 ≤ 1 / 4)
    (hη_eq : η = ρ0 * ε ^ 2 / (4 * (‖H0.toEuclideanLin.toContinuousLinearMap‖ + ε) *
      Real.sqrt ((N * M : ℕ) : ℝ)))
    (hH : ∀ i m, ‖H i m - (H0 i m + (ε : ℂ) * dominantLeftSingularVec hN hM H0 i *
      star (dominantRightSingularVec hN hM H0 m))‖ < η) :
    let w0 := dominantRightSingularVec hN hM H0
    let w' := dominantRightSingularVec hN hM H
    let σ0 := ‖H0.toEuclideanLin.toContinuousLinearMap‖
    let σ' := ‖H.toEuclideanLin.toContinuousLinearMap‖
    let K := Real.sqrt ((N * M : ℕ) : ℝ)
    let Htilde : Matrix (Fin N) (Fin M) ℂ :=
      Matrix.of fun i m ↦ H0 i m + (ε : ℂ) * dominantLeftSingularVec hN hM H0 i * star (w0 m)
    |σ' - (σ0 + ε)| ≤ K * η ∧ Real.sqrt (vecNormSq ((H - Htilde) *ᵥ w')) ≤ K * η ∧
      vecNormSq (w' - (star w0 ⬝ᵥ w') • w0) ≤ ρ0 := by
  intro w0 w' σ0 σ' K Htilde
  obtain ⟨hHtilde_w0, hHtilde_op, hdecomp⟩ := rankOnePerturb_decomp hN hM H0 hε
  have hσ0_nn : 0 ≤ σ0 := norm_nonneg _
  have hK_pos : 0 < K := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.mul_pos hN hM))
  have hη' : η = ρ0 * ε ^ 2 / (4 * (σ0 + ε) * K) := hη_eq
  have hη_pos : 0 < η := by rw [hη']; positivity
  have hw0 : vecNormSq w0 = 1 := vecNormSq_dominantRightSingularVec hN hM H0
  have hu0 : vecNormSq (dominantLeftSingularVec hN hM H0) = 1 :=
    vecNormSq_dominantLeftSingularVec hN hM H0
  have hw' : vecNormSq w' = 1 := vecNormSq_dominantRightSingularVec hN hM H
  have hu' : vecNormSq (dominantLeftSingularVec hN hM H) = 1 :=
    vecNormSq_dominantLeftSingularVec hN hM H
  have hdiff_le : ∀ v : Fin M → ℂ, vecNormSq v = 1 →
      Real.sqrt (vecNormSq ((H - Htilde) *ᵥ v)) ≤ K * η := fun v hv ↦ by
    have hf := vecNormSq_mulVec_le_frobenius (H - Htilde) v; rw [hv, mul_one] at hf
    have hsum : ∑ i : Fin N, ∑ m : Fin M, Complex.normSq ((H - Htilde) i m) ≤ K ^ 2 * η ^ 2 := by
      rw [Real.sq_sqrt (Nat.cast_nonneg _)]
      calc ∑ i : Fin N, ∑ m : Fin M, Complex.normSq ((H - Htilde) i m)
          ≤ ∑ _i : Fin N, ∑ _m : Fin M, η ^ 2 :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun m _ ↦ by
              rw [Matrix.sub_apply, Complex.normSq_eq_norm_sq]
              have hlt : ‖H i m - Htilde i m‖ < η := hH i m
              nlinarith [norm_nonneg (H i m - Htilde i m)]
        _ = ((N * M : ℕ) : ℝ) * η ^ 2 := by simp [Nat.cast_mul, mul_assoc]
    exact (Real.sqrt_le_sqrt (hf.trans (hsum.trans_eq (mul_pow K η 2).symm))).trans_eq
      (Real.sqrt_sq (mul_nonneg hK_pos.le hη_pos.le))
  have hHw'_rt : Real.sqrt (vecNormSq (H *ᵥ w')) = σ' := by
    rw [mulVec_dominantRightSingularVec hN hM H, vecNormSq_smul, hu', mul_one,
      Complex.normSq_ofReal, ← sq, Real.sqrt_sq (norm_nonneg _)]
  have hσ'_lb : σ0 + ε - K * η ≤ σ' := by
    have htri := sqrt_vecNormSq_add_le (H *ᵥ w0) ((Htilde - H) *ᵥ w0)
    have hneg : vecNormSq ((Htilde - H) *ᵥ w0) = vecNormSq ((H - Htilde) *ᵥ w0) := by
      rw [vecNormSq_def, vecNormSq_def]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have heq : (Htilde - H) *ᵥ w0 = -((H - Htilde) *ᵥ w0) := by
        rw [← Matrix.neg_mulVec, neg_sub]
      rw [congrFun heq i, Pi.neg_apply, Complex.normSq_neg]
    have h1 : Real.sqrt (vecNormSq (Htilde *ᵥ w0)) = σ0 + ε := by
      rw [hHtilde_w0, vecNormSq_smul, hu0, mul_one, Complex.normSq_ofReal, ← sq,
        Real.sqrt_sq (by linarith)]
    have h2 : Real.sqrt (vecNormSq (H *ᵥ w0)) ≤ σ' := by
      have hle := vecNormSq_mulVec_le_opNorm_sq H w0; rw [hw0, mul_one] at hle
      exact (Real.sqrt_le_sqrt hle).trans_eq (Real.sqrt_sq (norm_nonneg _))
    rw [← Matrix.add_mulVec, add_sub_cancel, h1, hneg] at htri
    linarith [hdiff_le w0 hw0]
  have htri_w' : σ' ≤ Real.sqrt (vecNormSq (Htilde *ᵥ w')) + K * η := by
    have htri := sqrt_vecNormSq_add_le (Htilde *ᵥ w') ((H - Htilde) *ᵥ w')
    rw [← Matrix.add_mulVec, add_sub_cancel, hHw'_rt] at htri; linarith [hdiff_le w' hw']
  have hσ'_ub : σ' ≤ σ0 + ε + K * η := by
    have h2 : Real.sqrt (vecNormSq (Htilde *ᵥ w')) ≤ σ0 + ε := by
      have hle := vecNormSq_mulVec_le_opNorm_sq Htilde w'; rw [hHtilde_op, hw', mul_one] at hle
      exact (Real.sqrt_le_sqrt hle).trans_eq (Real.sqrt_sq (by linarith))
    linarith
  have hρ_eq : 4 * (σ0 + ε) * K * η / ε ^ 2 = ρ0 := by
    rw [hη', mul_div_cancel₀ _ (by positivity), mul_div_cancel_right₀ _ (by positivity)]
  have hKη_small : 2 * K * η ≤ σ0 + ε := by
    have h1 : 4 * (σ0 + ε) * K * η = ρ0 * ε ^ 2 := (div_eq_iff (by positivity)).mp hρ_eq
    nlinarith
  have hd' := hdecomp w'
  set y' : Fin M → ℂ := w' - (star w0 ⬝ᵥ w') • w0
  have hy'_le : vecNormSq y' ≤ ρ0 := by
    have hHy' : vecNormSq (H0 *ᵥ y') ≤ σ0 ^ 2 * vecNormSq y' := vecNormSq_mulVec_le_opNorm_sq H0 y'
    have hsq_lb : (σ0 + ε - 2 * K * η) ^ 2 ≤ vecNormSq (Htilde *ᵥ w') := by
      rw [← Real.sq_sqrt (vecNormSq_nonneg (Htilde *ᵥ w'))]; nlinarith
    have hc_eq : Complex.normSq (star w0 ⬝ᵥ w') = 1 - vecNormSq y' := by
      have := hd'.1; linarith [hw']
    have hnorm_eq : vecNormSq (Htilde *ᵥ w') =
        (σ0 + ε) ^ 2 * Complex.normSq (star w0 ⬝ᵥ w') + vecNormSq (H0 *ᵥ y') := hd'.2.2
    rw [hc_eq] at hnorm_eq
    have h1 : (σ0 + ε) ^ 2 - 4 * (σ0 + ε) * K * η ≤ (σ0 + ε - 2 * K * η) ^ 2 := by
      nlinarith [sq_nonneg (2 * K * η)]
    have hnonneg : 0 ≤ 2 * σ0 * ε * vecNormSq y' :=
      mul_nonneg (by nlinarith) (vecNormSq_nonneg y')
    rw [← hρ_eq]
    exact (le_div_iff₀ (by positivity)).mpr (by nlinarith)
  exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, hdiff_le w' hw', hy'_le⟩

private lemma rankOnePerturb_leftSingular_close {N M : ℕ} (hN : 0 < N) (hM : 0 < M)
    (H0 : Matrix (Fin N) (Fin M) ℂ) {ε r : ℝ} (hε : 0 < ε) (hr : 0 < r) :
    let w0 := dominantRightSingularVec hN hM H0
    let u0 := dominantLeftSingularVec hN hM H0
    let Htilde : Matrix (Fin N) (Fin M) ℂ :=
      Matrix.of fun i m ↦ H0 i m + (ε : ℂ) * u0 i * star (w0 m)
    ∃ η > 0, ∀ H : Matrix (Fin N) (Fin M) ℂ, (∀ i m, ‖H i m - Htilde i m‖ < η) →
      ∃ ζ : ℂ, Complex.normSq ζ = 1 ∧
        ∀ k : Fin N, ‖(ζ • dominantLeftSingularVec hN hM H) k - u0 k‖ < r := by
  intro w0 u0 Htilde
  set σ0 : ℝ := ‖H0.toEuclideanLin.toContinuousLinearMap‖
  let K : ℝ := Real.sqrt ((N * M : ℕ) : ℝ)
  let ρ0 : ℝ := min (1 / 4) (min (r / 4) ((r / 4) ^ 2))
  have hσ0_nn : 0 ≤ σ0 := norm_nonneg _
  have hK_pos : 0 < K := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.mul_pos hN hM))
  have hρ0_pos : 0 < ρ0 := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hρ0_14 : ρ0 ≤ 1 / 4 := min_le_left _ _
  let η : ℝ := ρ0 * ε ^ 2 / (4 * (σ0 + ε) * K)
  refine ⟨η, by positivity, fun H hH ↦ ?_⟩
  obtain ⟨_, _, hdecomp⟩ := rankOnePerturb_decomp hN hM H0 hε
  obtain ⟨hσ_abs, hdiff_w', hy'_le⟩ :=
    rankOnePerturb_y_bound hN hM H0 H hε hρ0_pos hρ0_14 rfl hH
  let w' := dominantRightSingularVec hN hM H
  let u' := dominantLeftSingularVec hN hM H
  set σ' : ℝ := ‖H.toEuclideanLin.toContinuousLinearMap‖
  have hu0 : vecNormSq u0 = 1 := vecNormSq_dominantLeftSingularVec hN hM H0
  have hu' : vecNormSq u' = 1 := vecNormSq_dominantLeftSingularVec hN hM H
  have hd' := hdecomp w'
  let c' : ℂ := star w0 ⬝ᵥ w'
  let y' : Fin M → ℂ := w' - c' • w0
  have hy'_le' : vecNormSq y' ≤ ρ0 := hy'_le
  have hc'_normSq : Complex.normSq c' = 1 - vecNormSq y' := by
    have := hd'.1; linarith [vecNormSq_dominantRightSingularVec hN hM H]
  have hc'_pos : 0 < ‖c'‖ := by
    have hsq : (1 / 2 : ℝ) < Complex.normSq c' := by linarith
    rw [Complex.normSq_eq_norm_sq] at hsq; nlinarith [norm_nonneg c']
  let ζ : ℂ := star c' / (‖c'‖ : ℂ)
  have hζ_norm : Complex.normSq ζ = 1 := by
    rw [Complex.normSq_div, Complex.normSq_ofReal, ← sq,
      show Complex.normSq (star c') = Complex.normSq c' by simp [Complex.normSq_apply],
      Complex.normSq_eq_norm_sq, div_self (pow_ne_zero 2 hc'_pos.ne')]
  have hζ_mul : ζ * c' = (‖c'‖ : ℂ) := by
    dsimp only [ζ]
    rw [div_mul_eq_mul_div, mul_comm (star c') c', star_def, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, sq, Complex.ofReal_mul,
      mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr hc'_pos.ne')]
  have hc'_le1 : ‖c'‖ ≤ 1 := by
    have hsq : ‖c'‖ ^ 2 = 1 - vecNormSq y' := by rw [← Complex.normSq_eq_norm_sq, hc'_normSq]
    nlinarith [vecNormSq_nonneg y', norm_nonneg c']
  have h1_sub_c' : 1 - ‖c'‖ ≤ vecNormSq y' := by
    have hsq : ‖c'‖ ^ 2 = 1 - vecNormSq y' := by rw [← Complex.normSq_eq_norm_sq, hc'_normSq]
    nlinarith [norm_nonneg c', hc'_le1]
  refine ⟨ζ, hζ_norm, fun k ↦ ?_⟩
  let v_diff : Fin N → ℂ := ((σ0 + ε : ℝ) : ℂ) • (ζ • u' - u0)
  have hv_split : v_diff = (((σ0 + ε - σ' : ℝ) : ℂ) • (ζ • u')) +
      ((ζ • ((H - Htilde) *ᵥ w')) +
        (((((σ0 + ε) * (‖c'‖ - 1) : ℝ) : ℂ) • u0) + (ζ • (H0 *ᵥ y')))) := by
    have hζ_Hw' : (σ' : ℂ) • (ζ • u') = ζ • ((H - Htilde) *ᵥ w') +
        (((σ0 + ε : ℝ) : ℂ) * (‖c'‖ : ℂ)) • u0 + ζ • (H0 *ᵥ y') := by
      have hH_w' : H *ᵥ w' = (H - Htilde) *ᵥ w' + Htilde *ᵥ w' := by
        rw [← Matrix.add_mulVec, sub_add_cancel]
      calc (σ' : ℂ) • (ζ • u') = ζ • (H *ᵥ w') := by
            rw [smul_comm, mulVec_dominantRightSingularVec hN hM H]
        _ = ζ • ((H - Htilde) *ᵥ w' + ((((σ0 + ε : ℝ) : ℂ) * c') • u0 + H0 *ᵥ y')) := by
            rw [hH_w', hd'.2.1]
        _ = ζ • ((H - Htilde) *ᵥ w') + (((σ0 + ε : ℝ) : ℂ) * (‖c'‖ : ℂ)) • u0 +
              ζ • (H0 *ᵥ y') := by
            rw [smul_add, smul_add, smul_smul, add_assoc,
              show ζ * (((σ0 + ε : ℝ) : ℂ) * c') = ((σ0 + ε : ℝ) : ℂ) * (ζ * c') by ring, hζ_mul]
    ext i
    have hi := congrFun hζ_Hw' i
    simp only [v_diff, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_one] at hi ⊢
    linear_combination hi
  have hv_bound : Real.sqrt (vecNormSq v_diff) ≤
      2 * K * η + (σ0 + ε) * vecNormSq y' + σ0 * Real.sqrt (vecNormSq y') := by
    have h1 : Real.sqrt (vecNormSq (((σ0 + ε - σ' : ℝ) : ℂ) • (ζ • u'))) ≤ K * η := by
      rw [vecNormSq_smul, vecNormSq_smul, hζ_norm, hu', mul_one, mul_one, Complex.normSq_ofReal,
        ← sq, Real.sqrt_sq_eq_abs, abs_sub_comm]; exact hσ_abs
    have h2 : Real.sqrt (vecNormSq (ζ • ((H - Htilde) *ᵥ w'))) ≤ K * η := by
      rw [vecNormSq_smul, hζ_norm, one_mul]; exact hdiff_w'
    have h3 : Real.sqrt (vecNormSq ((((σ0 + ε) * (‖c'‖ - 1) : ℝ) : ℂ) • u0)) ≤
        (σ0 + ε) * vecNormSq y' := by
      rw [vecNormSq_smul, hu0, mul_one, Complex.normSq_ofReal, ← sq, Real.sqrt_sq_eq_abs, abs_mul,
        abs_of_pos (by linarith : 0 < σ0 + ε), abs_of_nonpos (by linarith [hc'_le1]), neg_sub]
      exact mul_le_mul_of_nonneg_left h1_sub_c' (by linarith)
    have h4 : Real.sqrt (vecNormSq (ζ • (H0 *ᵥ y'))) ≤ σ0 * Real.sqrt (vecNormSq y') := by
      rw [vecNormSq_smul, hζ_norm, one_mul]
      exact (Real.sqrt_le_sqrt (vecNormSq_mulVec_le_opNorm_sq H0 y')).trans_eq
        (by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hσ0_nn])
    rw [hv_split]
    have t1 := sqrt_vecNormSq_add_le (((σ0 + ε - σ' : ℝ) : ℂ) • (ζ • u'))
      ((ζ • ((H - Htilde) *ᵥ w')) +
        (((((σ0 + ε) * (‖c'‖ - 1) : ℝ) : ℂ) • u0) + (ζ • (H0 *ᵥ y'))))
    have t2 := sqrt_vecNormSq_add_le (ζ • ((H - Htilde) *ᵥ w'))
      (((((σ0 + ε) * (‖c'‖ - 1) : ℝ) : ℂ) • u0) + (ζ • (H0 *ᵥ y')))
    have t3 := sqrt_vecNormSq_add_le ((((σ0 + ε) * (‖c'‖ - 1) : ℝ) : ℂ) • u0) (ζ • (H0 *ᵥ y'))
    linarith
  have hk_le : (σ0 + ε) * ‖(ζ • u') k - u0 k‖ ≤ Real.sqrt (vecNormSq v_diff) := by
    have hnorm := norm_apply_le_sqrt_vecNormSq v_diff k
    have hvk : ‖v_diff k‖ = (σ0 + ε) * ‖(ζ • u') k - u0 k‖ := by
      dsimp only [v_diff]
      rw [Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by linarith), Pi.sub_apply]
    linarith
  have hρ_r4 : ρ0 ≤ r / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hsqrt_y' : Real.sqrt (vecNormSq y') ≤ r / 4 :=
    (Real.sqrt_le_sqrt (hy'_le'.trans ((min_le_right _ _).trans (min_le_right _ _)))).trans_eq
      (Real.sqrt_sq (by positivity))
  have h2Kη : 2 * K * η ≤ (σ0 + ε) * (r / 4) := by
    have h1 : 4 * (σ0 + ε) * K * η = ρ0 * ε ^ 2 := by
      dsimp only [η]; rw [mul_div_cancel₀ _ (by positivity)]
    have hε_le : ε ^ 2 ≤ (σ0 + ε) ^ 2 := by nlinarith
    have h3 : ρ0 * ε ^ 2 ≤ (r / 4) * (σ0 + ε) ^ 2 :=
      mul_le_mul hρ_r4 hε_le (sq_nonneg _) (by positivity)
    nlinarith
  exact lt_of_mul_lt_mul_left (by nlinarith : (σ0 + ε) * ‖(ζ • u') k - u0 k‖ < (σ0 + ε) * r)
    (by linarith)

/-- **Lemma 1, generic sufficiency (`\label{lem:connected}`, Appendix A)**: if $G$ is a connected
simple graph on $N \ge 1$ ports, $M \ge 1$, and $Z_0 \ne 0$, then the corresponding BD-RIS is
generically MISO optimal (`IsGenericallyMISOOptimal Z0 G (Fin M)`). -/
theorem lem_connected_sufficient_generic {N M : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M)
    {Z0 : ℝ} (hZ0 : Z0 ≠ 0) {G : SimpleGraph (Fin N)} (hG : G.Connected) :
    IsGenericallyMISOOptimal Z0 G (Fin M) := by
  classical
  have hN' : 0 < N := by omega
  have hM' : 0 < M := by omega
  obtain ⟨T, hTG, hT⟩ := exists_spanningTree_of_connected hN' hG
  let S : Set (Matrix (Fin 1) (Fin N) ℂ × Matrix (Fin N) (Fin M) ℂ) :=
    interior {ch | AchievesMISOUpperBound Z0 G ch.1 ch.2}
  refine ⟨S, isOpen_interior, ?_, fun _ h ↦ interior_subset h⟩
  rw [dense_iff_inter_open]
  intro U hU ⟨⟨h0, H0⟩, hmemU⟩
  obtain ⟨δ, hδ, hballU⟩ := exists_entrywise_ball_subset_prod hU hmemU
  let w0 := dominantRightSingularVec hN' hM' H0
  let u0 := dominantLeftSingularVec hN' hM' H0
  have hu0_ball : IsOpen {h : Matrix (Fin 1) (Fin N) ℂ | ∀ k, ‖h 0 k - h0 0 k‖ < δ / 2} := by
    rw [show {h : Matrix (Fin 1) (Fin N) ℂ | ∀ k, ‖h 0 k - h0 0 k‖ < δ / 2} =
      ⋂ k : Fin N, {h | ‖h 0 k - h0 0 k‖ < δ / 2} by ext h; simp]
    exact isOpen_iInter_of_finite fun k ↦
      isOpen_lt ((continuous_matrix_entry 0 k).sub continuous_const).norm continuous_const
  obtain ⟨h1, hh1_ball, hh1_pos, hh1_nc⟩ := (dense_treeEdgeNonCollinear_channel hN' hT hZ0 u0)
    |>.inter_open_nonempty _ hu0_ball ⟨h0, fun _ ↦ by simpa using half_pos hδ⟩
  let V_open : Set ((Fin N → ℂ) × Matrix (Fin 1) (Fin N) ℂ) :=
    {p | 0 < vecNormSq (p.2 0) ∧
      TreeEdgeNonCollinear T ((Complex.I * (Z0 : ℂ)) • (p.1 + unitConjRowVec p.2))}
  have hV_open : IsOpen V_open := by
    have hcont_normSq : Continuous fun p : (Fin N → ℂ) × Matrix (Fin 1) (Fin N) ℂ ↦
        vecNormSq (p.2 0) := continuous_vecNormSq_row.comp continuous_snd
    have hUpos : IsOpen {p : (Fin N → ℂ) × Matrix (Fin 1) (Fin N) ℂ | 0 < vecNormSq (p.2 0)} :=
      isOpen_lt continuous_const hcont_normSq
    have hΦ_cont : ContinuousOn (fun p : (Fin N → ℂ) × Matrix (Fin 1) (Fin N) ℂ ↦
        (Complex.I * (Z0 : ℂ)) • (p.1 + unitConjRowVec p.2)) {p | 0 < vecNormSq (p.2 0)} := by
      rw [continuousOn_pi]
      intro k
      have hdiv : ContinuousOn
          (fun p : (Fin N → ℂ) × Matrix (Fin 1) (Fin N) ℂ ↦ unitConjRowVec p.2 k)
          {p | 0 < vecNormSq (p.2 0)} := by
        simp_rw [unitConjRowVec_apply]
        refine (continuous_star.comp ((continuous_matrix_entry 0 k).comp
          continuous_snd)).continuousOn.div
          (Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp hcont_normSq)).continuousOn
          fun p (hp : 0 < vecNormSq (p.2 0)) ↦
            Complex.ofReal_ne_zero.mpr ((Real.sqrt_ne_zero hp.le).mpr hp.ne')
      exact continuous_const.continuousOn.mul
        (((continuous_apply k).comp continuous_fst).continuousOn.add hdiv)
    exact hΦ_cont.isOpen_inter_preimage hUpos (isOpen_treeEdgeNonCollinear T)
  obtain ⟨r, hr_pos, hr_sub⟩ :=
    exists_entrywise_ball_subset_vec_row hV_open (u0 := u0) (h1 := h1) ⟨hh1_pos, hh1_nc⟩
  let ε : ℝ := min (δ / 4) (1 / 2)
  have hε_pos : 0 < ε := lt_min (by positivity) (by norm_num)
  let Htilde : Matrix (Fin N) (Fin M) ℂ :=
    Matrix.of fun i m ↦ H0 i m + (ε : ℂ) * u0 i * star (w0 m)
  obtain ⟨η0, hη0_pos, hη0_close⟩ := rankOnePerturb_leftSingular_close hN' hM' H0 hε_pos hr_pos
  let δh : ℝ := min r (δ / 2)
  let η : ℝ := min η0 (δ / 4)
  let W : Set (Matrix (Fin 1) (Fin N) ℂ × Matrix (Fin N) (Fin M) ℂ) :=
    {ch | (∀ k, ‖ch.1 0 k - h1 0 k‖ < δh) ∧ (∀ i m, ‖ch.2 i m - Htilde i m‖ < η)}
  have hW_open : IsOpen W := by
    rw [show W = (⋂ k : Fin N, {ch | ‖ch.1 0 k - h1 0 k‖ < δh}) ∩
      (⋂ p : Fin N × Fin M, {ch | ‖ch.2 p.1 p.2 -
        Htilde p.1 p.2‖ < η}) by ext ch; simp [W, Prod.forall]]
    exact (isOpen_iInter_of_finite fun k ↦ isOpen_lt
      (((continuous_matrix_entry 0 k).comp continuous_fst).sub continuous_const).norm
      continuous_const).inter (isOpen_iInter_of_finite fun p ↦ isOpen_lt
      (((continuous_matrix_entry p.1 p.2).comp continuous_snd).sub continuous_const).norm
      continuous_const)
  have hW_sub_ach : W ⊆ {ch | AchievesMISOUpperBound Z0 G ch.1 ch.2} := by
    rintro ⟨h, H⟩ ⟨hh_close, hH_close⟩
    obtain ⟨ζ, hζ, hζ_close⟩ := hη0_close H fun i m ↦ (hH_close i m).trans_le (min_le_left _ _)
    have hV_mem := hr_sub (ζ • dominantLeftSingularVec hN' hM' H) h hζ_close
      (fun k ↦ (hh_close k).trans_le (min_le_left _ _))
    have hw_unit : vecNormSq (ζ • dominantRightSingularVec hN' hM' H) = 1 := by
      rw [vecNormSq_smul, hζ, vecNormSq_dominantRightSingularVec hN' hM' H, mul_one]
    have hu_unit : vecNormSq (ζ • dominantLeftSingularVec hN' hM' H) = 1 := by
      rw [vecNormSq_smul, hζ, vecNormSq_dominantLeftSingularVec hN' hM' H, mul_one]
    have hsing_ζ : H *ᵥ (ζ • dominantRightSingularVec hN' hM' H) =
        (‖H.toEuclideanLin.toContinuousLinearMap‖ : ℂ) •
          (ζ • dominantLeftSingularVec hN' hM' H) := by
      rw [Matrix.mulVec_smul, mulVec_dominantRightSingularVec hN' hM' H, smul_comm]
    have hres := lem_connected_sufficient_of_spanningTree hN' hTG hT Z0 hV_mem.1 H hu_unit
      hsing_ζ hV_mem.2
    exact ⟨algBDesign T Z0 (ζ • dominantLeftSingularVec hN' hM' H) (unitConjRowVec h),
      ζ • dominantRightSingularVec hN' hM' H, hres.1, hres.2.1, hw_unit, hres.2.2⟩
  have hδh_pos : 0 < δh := lt_min hr_pos (half_pos hδ)
  have hη_pos : 0 < η := lt_min hη0_pos (by linarith)
  have hmemW : (h1, Htilde) ∈ W := ⟨fun _ ↦ by simpa, fun _ _ ↦ by simpa⟩
  have hmemU' : (h1, Htilde) ∈ U := by
    refine hballU h1 Htilde (fun k ↦ (hh1_ball k).trans (by linarith)) fun i m ↦ ?_
    have hu0_le : ‖u0 i‖ ≤ 1 := by
      have h := norm_apply_le_sqrt_vecNormSq u0 i
      rwa [vecNormSq_dominantLeftSingularVec hN' hM' H0, Real.sqrt_one] at h
    have hw0_le : ‖w0 m‖ ≤ 1 := by
      have h := norm_apply_le_sqrt_vecNormSq w0 m
      rwa [vecNormSq_dominantRightSingularVec hN' hM' H0, Real.sqrt_one] at h
    rw [show Htilde i m - H0 i m = (ε : ℂ) * u0 i * star (w0 m) by simp [Htilde],
      norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε_pos, norm_star]
    have hprod : ‖u0 i‖ * ‖w0 m‖ ≤ 1 := by nlinarith [norm_nonneg (u0 i), norm_nonneg (w0 m)]
    exact (by nlinarith : ε * ‖u0 i‖ * ‖w0 m‖ ≤
      ε).trans_lt ((min_le_left _ _).trans_lt (by linarith))
  exact ⟨(h1, Htilde), hmemU', interior_maximal hW_sub_ach hW_open hmemW⟩

/-- **Lemma 1 (`\label{lem:connected}`, generic equivalence)**: for $N \ge 1$, $M \ge 1$, and
$Z_0 \ne 0$, a BD-RIS with graph $G$ on `Fin N` is generically MISO optimal if and only if $G$ is
connected. -/
theorem lem_connected_iff_genericallyMISOOptimal {N M : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M)
    {Z0 : ℝ} (hZ0 : Z0 ≠ 0) (G : SimpleGraph (Fin N)) :
    IsGenericallyMISOOptimal Z0 G (Fin M) ↔ G.Connected := by
  refine ⟨fun hiso ↦ ?_, fun hconn ↦ lem_connected_sufficient_generic hN hM hZ0 hconn⟩
  by_cases hN2 : 2 ≤ N
  · by_contra hdisc; exact lem_connected_necessary_generic hN2 hM Z0 hdisc hiso
  · have hN1 : N = 1 := by omega
    subst hN1; exact ⟨fun a b ↦ by rw [Subsingleton.elim a b]⟩

/-- **Proposition 1, graph bound (`\label{pro:N-1}`, Appendix B)**: every connected simple graph
$G$ on $N \ge 1$ ports has at least $N - 1$ edges. -/
theorem connected_ncard_edgeSet_ge {N : ℕ} (hN : 0 < N) {G : SimpleGraph (Fin N)}
    (hG : G.Connected) :
    N - 1 ≤ G.edgeSet.ncard := by
  obtain ⟨T, hTG, hT⟩ := exists_spanningTree_of_connected hN hG
  have htree := (SimpleGraph.isTree_iff_connected_and_card.mp hT).2
  rw [Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Fintype.card_fin] at htree
  have hle : T.edgeSet.ncard ≤ G.edgeSet.ncard := Set.ncard_le_ncard (SimpleGraph.edgeSet_mono hTG)
  omega

/-- **Proposition 1, generic form**: any generically MISO-optimal BD-RIS on
$N \ge 1$ ports ($M \ge 1$, $Z_0 \in \mathbb{R}$) has at least $N - 1$ edges and at least
$2N - 1$ tunable admittance components. -/
theorem genericallyMISOOptimal_ncard_edgeSet_ge {N M : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M) (Z0 : ℝ)
    {G : SimpleGraph (Fin N)} (hiso : IsGenericallyMISOOptimal Z0 G (Fin M)) :
    N - 1 ≤ G.edgeSet.ncard ∧ 2 * N - 1 ≤ tunableAdmittanceCount G := by
  by_cases hN2 : 2 ≤ N
  · have hconn : G.Connected := by
      by_contra hdisc; exact lem_connected_necessary_generic hN2 hM Z0 hdisc hiso
    have hedge := connected_ncard_edgeSet_ge (by omega) hconn
    refine ⟨hedge, ?_⟩
    simp only [tunableAdmittanceCount_def, Fintype.card_fin]; omega
  · have hN1 : N = 1 := by omega
    subst hN1
    simp only [Nat.sub_self, zero_le, tunableAdmittanceCount_def, Fintype.card_fin, true_and]; omega

/-- **Proposition 1**: any universally MISO-optimal BD-RIS on $N \ge 1$ ports
($M \ge 1$, $Z_0 \in \mathbb{R}$) has at least $N - 1$ edges and at least $2N - 1$ tunable
admittance components. -/
theorem misoOptimal_ncard_edgeSet_ge {N M : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M) (Z0 : ℝ)
    {G : SimpleGraph (Fin N)} (hiso : IsMISOOptimal Z0 G (Fin M)) :
    N - 1 ≤ G.edgeSet.ncard ∧ 2 * N - 1 ≤ tunableAdmittanceCount G :=
  genericallyMISOOptimal_ncard_edgeSet_ge hN hM Z0
    ⟨Set.univ, isOpen_univ, dense_univ, fun ch _ ↦ hiso ch.1 ch.2⟩

/-- A connected simple graph $G$ on $N \ge 1$ ports is a tree if and only if it has $N - 1$ edges.
-/
theorem connected_isTree_iff_ncard_edgeSet_eq {N : ℕ} (hN : 0 < N) {G : SimpleGraph (Fin N)}
    (hG : G.Connected) :
    G.IsTree ↔ G.edgeSet.ncard = N - 1 := by
  rw [SimpleGraph.isTree_iff_connected_and_card, Nat.card_coe_set_eq, Nat.card_eq_fintype_card,
    Fintype.card_fin]
  exact ⟨fun ⟨_, hcard⟩ ↦ by omega, fun hcard ↦ ⟨hG, by omega⟩⟩

/-- **Proposition 1, tree characterization**: any generically MISO-optimal
BD-RIS on $N \ge 1$ ports achieving the minimum edge count $N - 1$ has a tree graph. -/
theorem isTree_of_genericallyMISOOptimal_and_ncard_edgeSet_eq {N M : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M)
    (Z0 : ℝ) {G : SimpleGraph (Fin N)} (hiso : IsGenericallyMISOOptimal Z0 G (Fin M))
    (hedge : G.edgeSet.ncard = N - 1) :
    G.IsTree := by
  have hconn : G.Connected := by
    by_cases hN2 : 2 ≤ N
    · by_contra hdisc; exact lem_connected_necessary_generic hN2 hM Z0 hdisc hiso
    · have hN1 : N = 1 := by omega
      subst hN1; exact ⟨fun a b ↦ by rw [Subsingleton.elim a b]⟩
  exact (connected_isTree_iff_ncard_edgeSet_eq (by omega) hconn).mpr hedge

/-- **Proposition 1, sharp attainment on trees**: every tree-connected BD-RIS
on $N \ge 1$ ports ($M \ge 1$, $Z_0 \ne 0$) is generically MISO optimal and achieves the minimum
edge count $N - 1$ and minimum tunable admittance count $2N - 1$. -/
theorem tree_isGenericallyMISOOptimal_and_minEdges {N M : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M)
    {Z0 : ℝ} (hZ0 : Z0 ≠ 0) {G : SimpleGraph (Fin N)} (hG : G.IsTree) :
    IsGenericallyMISOOptimal Z0 G (Fin M) ∧ G.edgeSet.ncard = N - 1 ∧
      tunableAdmittanceCount G = 2 * N - 1 :=
  ⟨lem_connected_sufficient_generic hN hM hZ0 hG.connected,
    (connected_isTree_iff_ncard_edgeSet_eq (by omega) hG.connected).mp hG,
    tunableAdmittanceCount_tree (by omega) hG⟩

end Lemma1AndProposition1

end Papers.arxiv_2305_05013
