module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kumar Harsha, Michael Gnewuch, Marcin Wnuk,
   "Infinite-Variate $L^2$-Approximation with Nested Subspace Sampling", arXiv:2301.13177,
   https://arxiv.org/abs/2301.13177, DOI: https://doi.org/10.1007/978-3-031-59762-6_16. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_13177.CostAndComplexity

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import all Papers.arxiv_2301_13177.CostAndComplexity
import all Papers.arxiv_2301_13177.WeightedSolOp

/-!
# Optimal Linear Algorithms and Gram-Operator Decomposition on ANOVA Spaces

This module formalizes Section 3 (`sec:ANOVA`) of Harsha, Gnewuch, and Wnuk (`arXiv:2301.13177`),
establishing the optimality of the truncated-SVD linear algorithm in the nested subspace sampling
(NSS) cost model on infinite-variate ANOVA spaces, under standard Lean axioms:

- Subspace error decomposition (`le:err_decomp_A`) for algorithms mapping each $H_{\mathbf{u}}$
  into $S_{\mathbf{u}}(H_{\mathbf{u}})$;
- Finite-variate SVD truncation $A_{\mathbf{u}, \delta}^*$ (`eq:opt_algo_u`) and operator-norm
  bound $\|S_{\mathbf{u}} - A_{\mathbf{u}, \delta}^*\| \le \delta$ (`le:opt_err_u`);
- Optimal active index set $M_{\boldsymbol{\gamma}}(\varepsilon)$ (`eq:opt_set`), finiteness
  under Assumption 2, optimal linear algorithm $\mathcal{A}_{\mathrm{opt}}$ (`eq:opt_algo`),
  exact NSS cost, and worst-case error bound $e(\mathcal{A}_{\mathrm{opt}},
  H_{\boldsymbol{\gamma}}) \le \varepsilon$ (`th:opt_err`);
- Orthonormal eigenbasis $\xi_{\mathbf{u}, \mathbf{j}} = \sqrt{\gamma_{\mathbf{u}}}
  \eta_{\mathbf{u}, \mathbf{j}}$, Gram-operator decomposition
  $\mathcal{W}(f) = \sum_{\mathbf{u} \in \mathcal{U}_{\boldsymbol{\gamma}}} \gamma_{\mathbf{u}}
  W_{\mathbf{u}}(f_{\mathbf{u}})$ (`lemma:decompW`), eigenpairs (`W_eig`), and singular-value
  expansion of $\mathcal{S}$;
- Minimal NSS cost optimality of $\mathcal{A}_{\mathrm{opt}}$ among all admissible linear
  algorithms with worst-case error at most $\varepsilon$ (`th:opt_cost`) and exact formula for
  $\mathrm{comp}(\varepsilon, H_{\boldsymbol{\gamma}}^{\mathrm{A}})$.

## Main declarations

- `Papers.«arxiv-2301.13177».anova_error_decomp`: orthogonal error decomposition
  (`le:err_decomp_A`).
- `Papers.«arxiv-2301.13177».subspaceIndexSet`, `subspaceOptOp`,
  `opNorm_subspaceSolOp_sub_subspaceOptOp_le`: subspace SVD truncation (`eq:opt_algo_u`,
  `le:opt_err_u`).
- `Papers.«arxiv-2301.13177».anovaOptSet`, `anovaOptFinset`, `anovaOptLinAlgo`,
  `anovaOptLinAlgo_cost`, `anovaOptLinAlgo_apply`, `anovaOptLinAlgo_worstCaseError_le`:
  optimal algorithm (`eq:opt_set`, `eq:opt_algo`, `th:opt_err`).
- `Papers.«arxiv-2301.13177».xiBasis`, `orthonormal_xiBasis`, `infAnovaGramOp_decomp`,
  `infAnovaGramOp_xiBasis`, `infAnovaSolOp_svd`: Gram decomposition and eigenpairs
  (`lemma:decompW`, `W_eig`).
- `Papers.«arxiv-2301.13177».anovaOpt_cost_minimal`, `epsComplexity_eq_anovaOpt_cost`:
  cost optimality of $\mathcal{A}_{\mathrm{opt}}$ (`th:opt_cost`).

## Source correspondence

- `HGW_L2_Approx_MCQMC2022_rev1.tex`, Section 3 (lines 513–599,
  `\label{le:err_decomp_A}`, `\label{eq:opt_algo_u}`, `\label{eq:opt_set}`,
  `\label{eq:opt_algo}`, `\label{le:opt_err_u}`, `\label{th:opt_err}`,
  `\label{lemma:decompW}`, `\label{W_eig}`, `\label{th:opt_cost}`).

-/

public noncomputable section

open scoped ENNReal InnerProductSpace NNReal RealInnerProductSpace
open Filter MeasureTheory

namespace Papers.arxiv_2301_13177

/-! ### Orthogonal Series Helpers -/

section Helpers

private lemma inner_sum_left_eq_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ι : Type*} (g : ι → E) (horth : ∀ i j : ι, i ≠ j → ⟪g i, g j⟫ = 0)
    (s : Finset ι) :
    ‖∑ i ∈ s, g i‖ ^ 2 = ∑ i ∈ s, ‖g i‖ ^ 2 := by
  classical
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [inner_sum, Finset.sum_eq_single i]
  · exact real_inner_self_eq_norm_sq (g i)
  · intro j _ hji
    exact horth i j hji.symm
  · intro hnot
    exact (hnot hi).elim

private lemma hasSum_norm_sq_of_orthogonal {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {g : ι → E} {L : E} (hhas : HasSum g L)
    (horth : ∀ i j : ι, i ≠ j → ⟪g i, g j⟫ = 0) :
    HasSum (fun i : ι ↦ ‖g i‖ ^ 2) (‖L‖ ^ 2) := by
  have htend : Tendsto (fun s : Finset ι ↦ ‖∑ i ∈ s, g i‖ ^ 2) atTop (nhds (‖L‖ ^ 2)) :=
    hhas.norm.pow 2
  refine htend.congr fun s ↦ inner_sum_left_eq_zero g horth s

private lemma summable_of_orthogonal_norm_sq {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (g : ι → E)
    (horth : ∀ i j : ι, i ≠ j → ⟪g i, g j⟫ = 0)
    (hsum : Summable fun i : ι ↦ ‖g i‖ ^ 2) :
    Summable g := by
  have hhas : HasSum (fun i : ι ↦ ‖g i‖ ^ 2) (∑' i : ι, ‖g i‖ ^ 2) := hsum.hasSum
  classical
  have hcauchy : CauchySeq fun s : Finset ι ↦ ∑ i ∈ s, g i := by
    rw [CauchySeq, Metric.cauchy_iff]
    refine ⟨Filter.atTop_neBot.map _, fun ε hε ↦ ?_⟩
    have hε4 : 0 < (ε / 2) ^ 2 := by positivity
    obtain ⟨s₀, hs₀⟩ := Filter.eventually_atTop.mp (Metric.tendsto_nhds.mp hhas ((ε / 2) ^ 2) hε4)
    have hsub : ∀ {s : Finset ι}, s₀ ⊆ s → dist (∑ i ∈ s, g i) (∑ i ∈ s₀, g i) < ε / 2 := by
      intro s hs
      rw [dist_eq_norm, ← Finset.sum_sdiff hs, add_sub_cancel_right]
      have hsq : ‖∑ i ∈ s \ s₀, g i‖ ^ 2 < (ε / 2) ^ 2 := by
        rw [inner_sum_left_eq_zero g horth (s \ s₀)]
        have hdiff : (∑ i ∈ s \ s₀, ‖g i‖ ^ 2) =
            (∑ i ∈ s, ‖g i‖ ^ 2) - ∑ i ∈ s₀, ‖g i‖ ^ 2 := by
          rw [← Finset.sum_sdiff hs, add_sub_cancel_right]
        have hle_t : (∑ i ∈ s, ‖g i‖ ^ 2) ≤ ∑' i : ι, ‖g i‖ ^ 2 :=
          hsum.sum_le_tsum s fun _ _ ↦ sq_nonneg _
        have hs0_lt := hs₀ s₀ le_rfl
        rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr
          (hsum.sum_le_tsum s₀ fun _ _ ↦ sq_nonneg _))] at hs0_lt
        linarith
      exact (sq_lt_sq₀ (norm_nonneg _) (by positivity)).mp hsq
    refine ⟨(fun s : Finset ι ↦ ∑ i ∈ s, g i) '' {s : Finset ι | s₀ ⊆ s},
      Filter.image_mem_map (Filter.mem_atTop s₀), ?_⟩
    rintro _ ⟨s₁, hs₁, rfl⟩ _ ⟨s₂, hs₂, rfl⟩
    calc
      dist (∑ i ∈ s₁, g i) (∑ i ∈ s₂, g i)
        ≤ dist (∑ i ∈ s₁, g i) (∑ i ∈ s₀, g i) + dist (∑ i ∈ s₂, g i) (∑ i ∈ s₀, g i) :=
          dist_triangle_right _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add (hsub hs₁) (hsub hs₂)
      _ = ε := add_halves ε
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcauchy
  exact ⟨L, hL⟩

private lemma hasSum_ite_not_mem {E ι : Type*} [NormedAddCommGroup E] [DecidableEq ι]
    {term : ι → E} {L : E} (hhas : HasSum term L) (s : Finset ι) :
    HasSum (fun i : ι ↦ if i ∈ s then 0 else term i) (L - ∑ i ∈ s, term i) := by
  have hfin : HasSum (fun i : ι ↦ if i ∈ s then term i else 0) (∑ i ∈ s, term i) := by
    have hsum_eq : (∑ i ∈ s, if i ∈ s then term i else 0) = ∑ i ∈ s, term i :=
      Finset.sum_congr rfl fun i hi ↦ ite_eq_left_iff.mpr fun h ↦ absurd hi h
    rw [← hsum_eq]
    exact hasSum_sum_of_ne_finset_zero fun i hi ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hi
  refine (hhas.sub hfin).congr_fun fun i ↦ ?_
  by_cases hi : i ∈ s
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hi h, ite_eq_left_iff.mpr fun h ↦ absurd hi h,
      sub_self]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi, ite_eq_right_iff.mpr fun h ↦ absurd h hi,
      sub_zero]

end Helpers

/-! ### Error Decomposition in ANOVA Spaces (`le:err_decomp_A`) -/

section ErrorDecomp

variable {D : Type*} [MeasurableSpace D] {ρ : Measure D}
  {H₁ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
  [CompleteSpace H₁] [RKHS ℝ H₁ D ℝ]

/-- Lemma `le:err_decomp_A`: in the ANOVA setting, any continuous linear algorithm
$\mathcal{A} : H_{\boldsymbol{\gamma}}^{\mathrm{A}} \to L^2$ preserving each subspace
$H_{\mathbf{u}} \mapsto S_{\mathbf{u}}(H_{\mathbf{u}})$ satisfies the orthogonal error
decomposition `HasSum`. -/
theorem anova_error_decomp [IsProbabilityMeasure ρ] (hk : IsUnivariateKernel ρ H₁)
    (ha : IsAnovaKernel ρ H₁) {w : ProductWeights}
    (hbdd : BddAbove (Set.range fun u : ActiveSubsets w ↦
      weightSubset w u.1 * univEigval hk 1 ^ u.1.card))
    (hx₀ : Nonempty (DomainX H₁ w))
    (A : WeightedRKHS H₁ w →L[ℝ] Lp ℝ 2 (infMeasure ρ))
    (A_u : (u : ActiveSubsets w) → SubspaceRKHS H₁ u.1 → Lp ℝ 2 (prodMeasure ρ u.1))
    (hmap : ∀ (u : ActiveSubsets w) (g : SubspaceRKHS H₁ u.1),
      A (compIncl hk hx₀ u g) = infLiftL2 ρ u.1 (A_u u g))
    (hrange : ∀ (u : ActiveSubsets w) (g : SubspaceRKHS H₁ u.1),
      ∃ h : SubspaceRKHS H₁ u.1, A_u u g = subspaceSolOp hk u.1 h)
    (f : WeightedRKHS H₁ w) :
    HasSum (fun u : ActiveSubsets w ↦
        ‖subspaceSolOp hk u.1 (compProj u f) - A_u u (compProj u f)‖ ^ 2)
      (‖infAnovaSolOp hk ha hbdd f - A f‖ ^ 2) := by
  let T : WeightedRKHS H₁ w →L[ℝ] Lp ℝ 2 (infMeasure ρ) := infAnovaSolOp hk ha hbdd - A
  have hhas_T : HasSum (fun u : ActiveSubsets w ↦ T (compIncl hk hx₀ u (compProj u f))) (T f) :=
    (hasSum_compIncl_compProj hk hx₀ f).map T.toLinearMap T.continuous
  have hterm : ∀ u : ActiveSubsets w,
      T (compIncl hk hx₀ u (compProj u f)) =
        infLiftL2 ρ u.1 (subspaceSolOp hk u.1 (compProj u f) - A_u u (compProj u f)) :=
    fun u ↦ by
      simp only [T, sub_apply, infAnovaSolOp_compIncl, hmap, map_sub]
  have horth : ∀ u v : ActiveSubsets w, u ≠ v →
      ⟪T (compIncl hk hx₀ u (compProj u f)), T (compIncl hk hx₀ v (compProj v f))⟫ = 0 :=
    fun u v huv ↦ by
      rcases hrange u (compProj u f) with ⟨hu, hAu⟩
      rcases hrange v (compProj v f) with ⟨hv, hAv⟩
      rw [hterm u, hterm v, hAu, hAv, ← map_sub, ← map_sub]
      exact anova_inf_inner_eq_zero hk ha (fun h ↦ huv (Subtype.ext h)) _ _
  have hnorm_sq := hasSum_norm_sq_of_orthogonal hhas_T horth
  refine hnorm_sq.congr_fun fun u ↦ ?_
  rw [hterm u, (infLiftL2 ρ u.1).norm_map]

/-- Series-sum form of `anova_error_decomp` (`le:err_decomp_A`). -/
theorem anova_error_decomp_eq_tsum [IsProbabilityMeasure ρ] (hk : IsUnivariateKernel ρ H₁)
    (ha : IsAnovaKernel ρ H₁) {w : ProductWeights}
    (hbdd : BddAbove (Set.range fun u : ActiveSubsets w ↦
      weightSubset w u.1 * univEigval hk 1 ^ u.1.card))
    (hx₀ : Nonempty (DomainX H₁ w))
    (A : WeightedRKHS H₁ w →L[ℝ] Lp ℝ 2 (infMeasure ρ))
    (A_u : (u : ActiveSubsets w) → SubspaceRKHS H₁ u.1 → Lp ℝ 2 (prodMeasure ρ u.1))
    (hmap : ∀ (u : ActiveSubsets w) (g : SubspaceRKHS H₁ u.1),
      A (compIncl hk hx₀ u g) = infLiftL2 ρ u.1 (A_u u g))
    (hrange : ∀ (u : ActiveSubsets w) (g : SubspaceRKHS H₁ u.1),
      ∃ h : SubspaceRKHS H₁ u.1, A_u u g = subspaceSolOp hk u.1 h)
    (f : WeightedRKHS H₁ w) :
    ‖infAnovaSolOp hk ha hbdd f - A f‖ ^ 2 =
      ∑' u : ActiveSubsets w,
        ‖subspaceSolOp hk u.1 (compProj u f) - A_u u (compProj u f)‖ ^ 2 :=
  (anova_error_decomp hk ha hbdd hx₀ A A_u hmap hrange f).tsum_eq.symm

end ErrorDecomp

/-! ### Finite-Subspace Truncated SVD Algorithm (`eq:opt_algo_u`, `le:opt_err_u`) -/

section SubspaceOpt

variable {D : Type*} [MeasurableSpace D] {ρ : Measure D}
  {H₁ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
  [CompleteSpace H₁] [RKHS ℝ H₁ D ℝ]

/-- Subspace singular-value index set $J(\delta, \mathbf{u}) = \{\mathbf{j} \in
(\mathbb{N}^+)^{\mathbf{u}} : \sqrt{\lambda_{\mathbf{u}, \mathbf{j}}} > \delta\}$. -/
def subspaceIndexSet (hk : IsUnivariateKernel ρ H₁) (δ : ℝ) (u : Finset ℕ+) : Set (u → ℕ+) :=
  { j | δ < Real.sqrt (prodEigval (univEigval hk) u j) }

@[simp]
theorem mem_subspaceIndexSet_iff (hk : IsUnivariateKernel ρ H₁) (δ : ℝ) (u : Finset ℕ+)
    (j : u → ℕ+) :
    j ∈ subspaceIndexSet hk δ u ↔ δ < Real.sqrt (prodEigval (univEigval hk) u j) :=
  Iff.rfl

/-- Finiteness of $J(\delta, \mathbf{u})$ for any $\delta > 0$. -/
theorem subspaceIndexSet_finite (hk : IsUnivariateKernel ρ H₁) {δ : ℝ} (hδ : 0 < δ)
    (u : Finset ℕ+) : (subspaceIndexSet hk δ u).Finite := by
  classical
  let M₀ : ℝ := max (univEigval hk 1) 1
  have hM₀_ge1 : 1 ≤ M₀ := le_max_right _ _
  have hM₀_pos : 0 < M₀ := zero_lt_one.trans_le hM₀_ge1
  let c : ℝ := δ ^ 2 / M₀ ^ u.card
  have hc_pos : 0 < c := div_pos (sq_pos_of_pos hδ) (pow_pos hM₀_pos _)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (Metric.tendsto_nhds.mp (univEigval_tendsto hk)
    c hc_pos)
  let K₀ : Finset ℕ+ := (Finset.range (N : ℕ)).image fun m ↦ ⟨m + 1, Nat.succ_pos m⟩
  have hcoord : ∀ j ∈ subspaceIndexSet hk δ u, ∀ i : u, j i ∈ K₀ := by
    intro j hj i
    have hsqrt : δ < Real.sqrt (prodEigval (univEigval hk) u j) := hj
    have hsq : δ ^ 2 < prodEigval (univEigval hk) u j := by
      have h1 : δ < Real.sqrt (prodEigval (univEigval hk) u j) := hsqrt
      have h2 := pow_lt_pow_left₀ h1 hδ.le two_ne_zero
      rwa [Real.sq_sqrt (prodEigval_pos hk u j).le] at h2
    have hprod_le : prodEigval (univEigval hk) u j ≤ univEigval hk (j i) * M₀ ^ u.card := by
      rw [prodEigval_def, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      refine mul_le_mul_of_nonneg_left ?_ (univEigval_pos hk (j i)).le
      calc
        ∏ i' ∈ Finset.univ.erase i, univEigval hk (j i')
          ≤ ∏ _i' ∈ Finset.univ.erase i, M₀ :=
            Finset.prod_le_prod₀ (fun _ _ ↦ (univEigval_pos hk _).le) fun i' _ ↦
              (univEigval_le_one hk (j i')).trans (le_max_left _ _)
        _ = M₀ ^ (Finset.univ.erase i).card := by simp
        _ ≤ M₀ ^ u.card :=
            pow_le_pow_right₀ hM₀_ge1
              (Finset.card_erase_le.trans_eq (Finset.card_univ.trans (Fintype.card_coe u)))
    have hc_lt : c < univEigval hk (j i) :=
      (div_lt_iff₀ (pow_pos hM₀_pos _)).mpr (hsq.trans_le hprod_le)
    have hlt_N : j i < N := by
      by_contra hge
      rw [not_lt] at hge
      have hdist := hN (j i) hge
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (univEigval_pos hk (j i)).le] at hdist
      linarith
    refine Finset.mem_image.mpr ⟨(j i : ℕ) - 1, Finset.mem_range.mpr ?_, Subtype.ext ?_⟩
    · have h1 : 1 ≤ ((j i : ℕ+) : ℕ) := (j i).pos
      have h2 : ((j i : ℕ+) : ℕ) < (N : ℕ) := hlt_N
      omega
    · have h1 : 1 ≤ ((j i : ℕ+) : ℕ) := (j i).pos
      change ((j i : ℕ+) : ℕ) - 1 + 1 = ((j i : ℕ+) : ℕ)
      omega
  refine (Fintype.piFinset (fun _ : u ↦ K₀)).finite_toSet.subset fun j hj ↦ ?_
  rw [Finset.mem_coe, Fintype.mem_piFinset]
  exact fun i ↦ hcoord j hj i

/-- Finite index set $J(\delta, \mathbf{u})$ as a `Finset` when $0 < \delta$. -/
def subspaceOptFinset (hk : IsUnivariateKernel ρ H₁) {δ : ℝ} (hδ : 0 < δ)
    (u : Finset ℕ+) : Finset (u → ℕ+) :=
  (subspaceIndexSet_finite hk hδ u).toFinset

@[simp]
theorem mem_subspaceOptFinset_iff (hk : IsUnivariateKernel ρ H₁) {δ : ℝ} (hδ : 0 < δ)
    (u : Finset ℕ+) (j : u → ℕ+) :
    j ∈ subspaceOptFinset hk hδ u ↔ δ < Real.sqrt (prodEigval (univEigval hk) u j) := by
  simp [subspaceOptFinset]

theorem sqrt_prodEigval_smul_barEta [IsProbabilityMeasure ρ] (hk : IsUnivariateKernel ρ H₁)
    (u : Finset ℕ+) (j : u → ℕ+) :
    Real.sqrt (prodEigval (univEigval hk) u j) • barEta hk u j =
      subspaceSolOp hk u (prodEtaBasis hk u j) := by
  have hsqrt_pos : 0 < Real.sqrt (prodEigval (univEigval hk) u j) :=
    Real.sqrt_pos.mpr (prodEigval_pos hk u j)
  rw [barEta_def, smul_smul, mul_inv_cancel₀ hsqrt_pos.ne', one_smul]

/-- Finite-variate truncated-SVD algorithm $A_{\mathbf{u}, \delta}^*$ (`eq:opt_algo_u`). -/
def subspaceOptOp [IsProbabilityMeasure ρ] (hk : IsUnivariateKernel ρ H₁)
    {δ : ℝ} (hδ : 0 < δ) (u : Finset ℕ+) :
    SubspaceRKHS H₁ u →L[ℝ] Lp ℝ 2 (prodMeasure ρ u) :=
  ∑ j ∈ subspaceOptFinset hk hδ u,
    (innerSL ℝ (prodEtaBasis hk u j)).smulRight
      (Real.sqrt (prodEigval (univEigval hk) u j) • barEta hk u j)

@[simp]
theorem subspaceOptOp_apply [IsProbabilityMeasure ρ] (hk : IsUnivariateKernel ρ H₁)
    {δ : ℝ} (hδ : 0 < δ) (u : Finset ℕ+) (f : SubspaceRKHS H₁ u) :
    subspaceOptOp hk hδ u f =
      ∑ j ∈ subspaceOptFinset hk hδ u,
        (Real.sqrt (prodEigval (univEigval hk) u j) * ⟪f, prodEtaBasis hk u j⟫) •
          barEta hk u j := by
  simp only [subspaceOptOp, sum_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [smul_smul, real_inner_comm (prodEtaBasis hk u j) f, mul_comm]

theorem subspaceOptOp_range [IsProbabilityMeasure ρ] (hk : IsUnivariateKernel ρ H₁)
    {δ : ℝ} (hδ : 0 < δ) (u : Finset ℕ+) (g : SubspaceRKHS H₁ u) :
    ∃ h : SubspaceRKHS H₁ u, subspaceOptOp hk hδ u g = subspaceSolOp hk u h := by
  refine ⟨∑ j ∈ subspaceOptFinset hk hδ u, ⟪g, prodEtaBasis hk u j⟫ • prodEtaBasis hk u j, ?_⟩
  rw [subspaceOptOp_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, ← sqrt_prodEigval_smul_barEta hk u j, smul_smul, mul_comm]

/-- Lemma `le:opt_err_u`: $\|S_{\mathbf{u}} - A_{\mathbf{u}, \delta}^*\| \le \delta$ for
every $\mathbf{u}$ and $\delta > 0$. -/
theorem opNorm_subspaceSolOp_sub_subspaceOptOp_le [IsProbabilityMeasure ρ]
    (hk : IsUnivariateKernel ρ H₁) {δ : ℝ} (hδ : 0 < δ) (u : Finset ℕ+) :
    ‖subspaceSolOp hk u - subspaceOptOp hk hδ u‖ ≤ δ := by
  refine ContinuousLinearMap.opNorm_le_bound _ hδ.le fun f ↦ ?_
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hδ.le (norm_nonneg f))).mp ?_
  let s := subspaceOptFinset hk hδ u
  let term : (u → ℕ+) → Lp ℝ 2 (prodMeasure ρ u) := fun j ↦
    (Real.sqrt (prodEigval (univEigval hk) u j) * ⟪f, prodEtaBasis hk u j⟫) • barEta hk u j
  have hhas_tail : HasSum (fun j : u → ℕ+ ↦ if j ∈ s then 0 else term j)
      (subspaceSolOp hk u f - subspaceOptOp hk hδ u f) := by
    have hopt_eq : subspaceOptOp hk hδ u f = ∑ j ∈ s, term j := subspaceOptOp_apply hk hδ u f
    rw [hopt_eq]
    exact hasSum_ite_not_mem (hasSum_subspaceSolOp hk u f) s
  have horth : ∀ j₁ j₂ : u → ℕ+, j₁ ≠ j₂ →
      ⟪if j₁ ∈ s then 0 else term j₁, if j₂ ∈ s then 0 else term j₂⟫ = 0 := by
    intro j₁ j₂ hne
    by_cases h₁ : j₁ ∈ s <;> by_cases h₂ : j₂ ∈ s <;>
      simp [h₁, h₂, term, inner_smul_left, inner_smul_right, inner_barEta hk u j₁ j₂, hne]
  have hsq_has := hasSum_norm_sq_of_orthogonal hhas_tail horth
  have hparseval : HasSum (fun j : u → ℕ+ ↦ ⟪f, prodEtaBasis hk u j⟫ ^ 2) (‖f‖ ^ 2) := by
    simpa [real_inner_comm, sq, real_inner_self_eq_norm_sq] using
      (prodEtaBasis hk u).hasSum_inner_mul_inner f f
  have hbound_has : HasSum (fun j : u → ℕ+ ↦ δ ^ 2 * ⟪f, prodEtaBasis hk u j⟫ ^ 2)
      (δ ^ 2 * ‖f‖ ^ 2) := hparseval.mul_left (δ ^ 2)
  have hle_term : ∀ j : u → ℕ+,
      ‖if j ∈ s then (0 : Lp ℝ 2 (prodMeasure ρ u)) else term j‖ ^ 2 ≤
        δ ^ 2 * ⟪f, prodEtaBasis hk u j⟫ ^ 2 := fun j ↦ by
    by_cases hj : j ∈ s
    · simp only [hj, ↓reduceIte, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow]
      positivity
    · simp only [hj, ↓reduceIte, term, norm_smul, Real.norm_eq_abs,
        (orthonormal_barEta hk u).1 j, mul_one, sq_abs, mul_pow,
        Real.sq_sqrt (prodEigval_pos hk u j).le]
      have hnot_lt : ¬ δ < Real.sqrt (prodEigval (univEigval hk) u j) := by
        simpa only [s, mem_subspaceOptFinset_iff] using hj
      have hle_sqrt : Real.sqrt (prodEigval (univEigval hk) u j) ≤ δ := not_lt.mp hnot_lt
      have hle_eig : prodEigval (univEigval hk) u j ≤ δ ^ 2 := by
        have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hle_sqrt 2
        rwa [Real.sq_sqrt (prodEigval_pos hk u j).le] at hsq
      exact mul_le_mul_of_nonneg_right hle_eig (sq_nonneg _)
  have htsum_le := hsq_has.summable.tsum_le_tsum hle_term hbound_has.summable
  rw [hsq_has.tsum_eq, hbound_has.tsum_eq] at htsum_le
  simpa only [sub_apply, mul_pow] using htsum_le

end SubspaceOpt

/-! ### Optimal Algorithm $\mathcal{A}_{\mathrm{opt}}$ and Worst-Case Error (`th:opt_err`) -/

section AnovaOptAlgorithm

variable {D : Type*} [MeasurableSpace D] {ρ : Measure D}
  {H₁ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
  [CompleteSpace H₁] [RKHS ℝ H₁ D ℝ]

/-- Optimal index set $M_{\boldsymbol{\gamma}}(\varepsilon) = \{(\mathbf{u}, \mathbf{j}) :
\mathbf{u} \in \mathcal{U}_{\boldsymbol{\gamma}},\, \mathbf{j} \in (\mathbb{N}^+)^{\mathbf{u}},\,
\gamma_{\mathbf{u}} \lambda_{\mathbf{u}, \mathbf{j}} > \varepsilon^2\}$ (`eq:opt_set`). -/
def anovaOptSet (hk : IsUnivariateKernel ρ H₁) (w : ProductWeights) (ε : ℝ) :
    Set ((u : ActiveSubsets w) × (u.1 → ℕ+)) :=
  { p | ε ^ 2 < weightSubset w p.1.1 * prodEigval (univEigval hk) p.1.1 p.2 }

@[simp]
theorem mem_anovaOptSet_iff (hk : IsUnivariateKernel ρ H₁) (w : ProductWeights) (ε : ℝ)
    (p : (u : ActiveSubsets w) × (u.1 → ℕ+)) :
    p ∈ anovaOptSet hk w ε ↔
      ε ^ 2 < weightSubset w p.1.1 * prodEigval (univEigval hk) p.1.1 p.2 :=
  Iff.rfl

/-- Finiteness of $M_{\boldsymbol{\gamma}}(\varepsilon)$ for $\varepsilon > 0$ under Assumption 2.
-/
theorem anovaOptSet_finite [IsProbabilityMeasure ρ] (hk : IsUnivariateKernel ρ H₁)
    {w : ProductWeights} (hw : IsAssump2 hk w) {ε : ℝ} (hε : 0 < ε) :
    (anovaOptSet hk w ε).Finite := by
  have hev : ∀ᶠ u : ActiveSubsets w in cofinite,
      weightSubset w u.1 * univEigval hk 1 ^ u.1.card < ε ^ 2 := by
    filter_upwards [Metric.tendsto_nhds.mp (hw.tendsto_weightSubset_eigval hk) (ε ^ 2)
      (sq_pos_of_pos hε)] with u hu
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (weightSubset_nonneg w u.1)
      (pow_nonneg (univEigval_pos hk 1).le _))] at hu
    exact hu
  let U₀ : Set (ActiveSubsets w) :=
    { u : ActiveSubsets w | ε ^ 2 < weightSubset w u.1 * univEigval hk 1 ^ u.1.card }
  have hU₀_fin : U₀.Finite :=
    (Filter.mem_cofinite.mp hev).subset fun u (hu : ε ^ 2 < _) ↦ not_lt.mpr hu.le
  have hsigma : (U₀.sigma fun u : ActiveSubsets w ↦
      subspaceIndexSet hk (ε / Real.sqrt (weightSubset w u.1)) u.1).Finite :=
    hU₀_fin.sigma fun u _ ↦
      subspaceIndexSet_finite hk (div_pos hε (Real.sqrt_pos.mpr u.2)) u.1
  refine hsigma.subset fun p hp ↦ ?_
  rw [mem_anovaOptSet_iff] at hp
  refine ⟨?_, ?_⟩
  · exact hp.trans_le (mul_le_mul_of_nonneg_left (prodEigval_le_pow hk p.1.1 p.2)
      (weightSubset_nonneg w p.1.1))
  · rw [mem_subspaceIndexSet_iff]
    have hsqrt_pos : 0 < Real.sqrt (weightSubset w p.1.1) := Real.sqrt_pos.mpr p.1.2
    have hlt_div : (ε / Real.sqrt (weightSubset w p.1.1)) ^ 2 <
        prodEigval (univEigval hk) p.1.1 p.2 := by
      rw [div_pow, Real.sq_sqrt (weightSubset_nonneg w p.1.1)]
      exact (div_lt_iff₀' p.1.2).mpr hp
    refine (sq_lt_sq₀ (div_pos hε hsqrt_pos).le (Real.sqrt_nonneg _)).mp ?_
    rwa [Real.sq_sqrt (prodEigval_pos hk p.1.1 p.2).le]

/-- Optimal index set $M_{\boldsymbol{\gamma}}(\varepsilon)$ as a `Finset` when $\varepsilon > 0$
under Assumption 2. -/
def anovaOptFinset [IsProbabilityMeasure ρ] (hk : IsUnivariateKernel ρ H₁) {w : ProductWeights}
    (hw : IsAssump2 hk w) (ε : ℝ) (hε : 0 < ε) :
    Finset ((u : ActiveSubsets w) × (u.1 → ℕ+)) :=
  (anovaOptSet_finite hk hw hε).toFinset

@[simp]
theorem mem_anovaOptFinset_iff [IsProbabilityMeasure ρ] (hk : IsUnivariateKernel ρ H₁)
    {w : ProductWeights} (hw : IsAssump2 hk w) (ε : ℝ) (hε : 0 < ε)
    (p : (u : ActiveSubsets w) × (u.1 → ℕ+)) :
    p ∈ anovaOptFinset hk hw ε hε ↔
      ε ^ 2 < weightSubset w p.1.1 * prodEigval (univEigval hk) p.1.1 p.2 := by
  simp [anovaOptFinset]

private lemma mem_anovaOptFinset_iff_mem_subspaceOptFinset [IsProbabilityMeasure ρ]
    (hk : IsUnivariateKernel ρ H₁) {w : ProductWeights} (hw : IsAssump2 hk w)
    {ε : ℝ} (hε : 0 < ε) (u : ActiveSubsets w) (j : u.1 → ℕ+) :
    (⟨u, j⟩ : (u : ActiveSubsets w) × (u.1 → ℕ+)) ∈ anovaOptFinset hk hw ε hε ↔
      j ∈ subspaceOptFinset hk (div_pos hε (Real.sqrt_pos.mpr u.2)) u.1 := by
  rw [mem_anovaOptFinset_iff, mem_subspaceOptFinset_iff]
  have hsqrt_pos : 0 < Real.sqrt (weightSubset w u.1) := Real.sqrt_pos.mpr u.2
  constructor
  · intro hlt
    refine (sq_lt_sq₀ (div_pos hε hsqrt_pos).le (Real.sqrt_nonneg _)).mp ?_
    rw [div_pow, Real.sq_sqrt u.2.le, Real.sq_sqrt (prodEigval_pos hk u.1 j).le]
    exact (div_lt_iff₀' u.2).mpr hlt
  · intro hlt
    have hsq := pow_lt_pow_left₀ hlt (div_pos hε hsqrt_pos).le two_ne_zero
    rw [div_pow, Real.sq_sqrt u.2.le, Real.sq_sqrt (prodEigval_pos hk u.1 j).le] at hsq
    exact (div_lt_iff₀' u.2).mp hsq

/-- Optimal linear algorithm $\mathcal{A}_{\mathrm{opt}}$ (`eq:opt_algo`) packaged as an
admissible `LinAlgo D ρ H₁ w`. -/
def anovaOptLinAlgo [IsProbabilityMeasure ρ] (hk : IsUnivariateKernel ρ H₁)
    {w : ProductWeights} (hw : IsAssump2 hk w) (hx₀ : Nonempty (DomainX H₁ w))
    (ε : ℝ) (hε : 0 < ε) : LinAlgo D ρ H₁ w :=
  let M := anovaOptFinset hk hw ε hε
  let e : Fin M.card ≃ M := (Finset.equivFin M).symm
  { n := M.card
    u := fun k ↦ (e k).1.1
    η := fun k ↦ weightSubset w (e k).1.1.1 •
      compIncl hk hx₀ (e k).1.1 (prodEtaBasis hk (e k).1.1.1 (e k).1.2)
    g := fun k ↦ infLiftL2 ρ (e k).1.1.1
      (subspaceSolOp hk (e k).1.1.1 (prodEtaBasis hk (e k).1.1.1 (e k).1.2))
    support_mem := fun k v hv ↦ by
      have hv' : v = (e k).1.1 := by
        by_contra hne
        apply hv
        rw [map_smul, compProj_compIncl_of_ne hk hx₀ hne, smul_zero]
      rw [hv'] }

private lemma nssCost_def {w : ProductWeights} (cost : ℕ → ℝ) (A : LinAlgo D ρ H₁ w) :
    nssCost cost A = ∑ j : Fin A.n, cost (finsetMax (minSupport w (A.u j).1 (A.η j))) :=
  rfl

/-- NSS cost of $\mathcal{A}_{\mathrm{opt}}$ summed over $M_{\boldsymbol{\gamma}}(\varepsilon)$.
-/
theorem anovaOptLinAlgo_cost [IsProbabilityMeasure ρ] (hk : IsUnivariateKernel ρ H₁)
    {w : ProductWeights} (hw : IsAssump2 hk w) (hx₀ : Nonempty (DomainX H₁ w))
    (cost : ℕ → ℝ) {ε : ℝ} (hε : 0 < ε) :
    nssCost cost (anovaOptLinAlgo hk hw hx₀ ε hε) =
      ∑ p ∈ anovaOptFinset hk hw ε hε, cost (finsetMax p.1.1) := by
  let M := anovaOptFinset hk hw ε hε
  let e : Fin M.card ≃ M := (Finset.equivFin M).symm
  rw [nssCost_def]
  change ∑ k : Fin M.card, cost (finsetMax (minSupport w (e k).1.1.1
      (weightSubset w (e k).1.1.1 •
        compIncl hk hx₀ (e k).1.1 (prodEtaBasis hk (e k).1.1.1 (e k).1.2)))) =
    ∑ p ∈ M, cost (finsetMax p.1.1)
  have hterm : ∀ k : Fin M.card,
      minSupport w (e k).1.1.1 (weightSubset w (e k).1.1.1 •
        compIncl hk hx₀ (e k).1.1 (prodEtaBasis hk (e k).1.1.1 (e k).1.2)) = (e k).1.1.1 :=
    fun k ↦ minSupport_smul_compIncl_prodEtaBasis hk hx₀ (e k).1.1 (e k).1.2 (e k).1.1.2.ne'
  simp_rw [hterm]
  rw [Equiv.sum_comp e (fun p : M ↦ cost (finsetMax p.1.1.1))]
  exact Finset.sum_coe_sort M (fun p ↦ cost (finsetMax p.1.1))

/-- Equation `eq:opt_algo`: expansion of $\mathcal{A}_{\mathrm{opt}}(f)$ over
$M_{\boldsymbol{\gamma}}(\varepsilon)$. -/
theorem anovaOptLinAlgo_apply [IsProbabilityMeasure ρ] (hk : IsUnivariateKernel ρ H₁)
    {w : ProductWeights} (hw : IsAssump2 hk w) (hx₀ : Nonempty (DomainX H₁ w))
    {ε : ℝ} (hε : 0 < ε) (f : WeightedRKHS H₁ w) :
    (anovaOptLinAlgo hk hw hx₀ ε hε).eval f =
      ∑ p ∈ anovaOptFinset hk hw ε hε,
        ⟪compProj p.1 f, prodEtaBasis hk p.1.1 p.2⟫ •
          infLiftL2 ρ p.1.1 (subspaceSolOp hk p.1.1 (prodEtaBasis hk p.1.1 p.2)) := by
  let M := anovaOptFinset hk hw ε hε
  let e : Fin M.card ≃ M := (Finset.equivFin M).symm
  rw [LinAlgo.eval_apply]
  change ∑ k : Fin M.card,
      ⟪weightSubset w (e k).1.1.1 •
          compIncl hk hx₀ (e k).1.1 (prodEtaBasis hk (e k).1.1.1 (e k).1.2), f⟫ •
        infLiftL2 ρ (e k).1.1.1
          (subspaceSolOp hk (e k).1.1.1 (prodEtaBasis hk (e k).1.1.1 (e k).1.2)) =
    ∑ p ∈ M, ⟪compProj p.1 f, prodEtaBasis hk p.1.1 p.2⟫ •
      infLiftL2 ρ p.1.1 (subspaceSolOp hk p.1.1 (prodEtaBasis hk p.1.1 p.2))
  have hterm : ∀ k : Fin M.card,
      ⟪weightSubset w (e k).1.1.1 •
          compIncl hk hx₀ (e k).1.1 (prodEtaBasis hk (e k).1.1.1 (e k).1.2), f⟫ =
        ⟪compProj (e k).1.1 f, prodEtaBasis hk (e k).1.1.1 (e k).1.2⟫ := fun k ↦ by
    rw [inner_smul_left, RCLike.conj_to_real, real_inner_comm, inner_compIncl_left,
      ← mul_assoc, mul_inv_cancel₀ (e k).1.1.2.ne', one_mul]
  simp_rw [hterm]
  rw [Equiv.sum_comp e (fun p : M ↦
    ⟪compProj p.1.1 f, prodEtaBasis hk p.1.1.1 p.1.2⟫ •
      infLiftL2 ρ p.1.1.1 (subspaceSolOp hk p.1.1.1 (prodEtaBasis hk p.1.1.1 p.1.2)))]
  exact Finset.sum_coe_sort M (fun p ↦
    ⟪compProj p.1 f, prodEtaBasis hk p.1.1 p.2⟫ •
      infLiftL2 ρ p.1.1 (subspaceSolOp hk p.1.1 (prodEtaBasis hk p.1.1 p.2)))

theorem anovaOptLinAlgo_hasSum [IsProbabilityMeasure ρ] (hk : IsUnivariateKernel ρ H₁)
    {w : ProductWeights} (hw : IsAssump2 hk w) (hx₀ : Nonempty (DomainX H₁ w))
    {ε : ℝ} (hε : 0 < ε) (f : WeightedRKHS H₁ w) :
    HasSum (fun u : ActiveSubsets w ↦
        infLiftL2 ρ u.1
          (subspaceOptOp hk (div_pos hε (Real.sqrt_pos.mpr u.2)) u.1 (compProj u f)))
      ((anovaOptLinAlgo hk hw hx₀ ε hε).eval f) := by
  classical
  let M := anovaOptFinset hk hw ε hε
  let U₀ : Finset (ActiveSubsets w) := M.image Sigma.fst
  let term : ActiveSubsets w → Lp ℝ 2 (infMeasure ρ) := fun u ↦
    infLiftL2 ρ u.1 (subspaceOptOp hk (div_pos hε (Real.sqrt_pos.mpr u.2)) u.1 (compProj u f))
  have hterm_zero : ∀ u ∉ U₀, term u = 0 := fun u hu ↦ by
    have hempty : subspaceOptFinset hk (div_pos hε (Real.sqrt_pos.mpr u.2)) u.1 = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro j hj
      apply hu
      refine Finset.mem_image.mpr ⟨⟨u, j⟩, ?_, rfl⟩
      exact (mem_anovaOptFinset_iff_mem_subspaceOptFinset hk hw hε u j).mpr hj
    simp only [term, subspaceOptOp_apply, hempty, Finset.sum_empty, map_zero]
  have hterm_eq : ∀ u : ActiveSubsets w,
      term u = ∑ j ∈ subspaceOptFinset hk (div_pos hε (Real.sqrt_pos.mpr u.2)) u.1,
        ⟪compProj u f, prodEtaBasis hk u.1 j⟫ •
          infLiftL2 ρ u.1 (subspaceSolOp hk u.1 (prodEtaBasis hk u.1 j)) := fun u ↦ by
    simp only [term, subspaceOptOp_apply, map_sum, map_smul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_comm, ← smul_smul, ← map_smul, sqrt_prodEigval_smul_barEta hk u.1 j]
  have hM_eq : M = U₀.sigma (fun u ↦ subspaceOptFinset hk (div_pos hε (Real.sqrt_pos.mpr u.2))
      u.1) := by
    ext ⟨u, j⟩
    rw [Finset.mem_sigma, mem_anovaOptFinset_iff_mem_subspaceOptFinset hk hw hε u j]
    constructor
    · intro hj
      refine ⟨Finset.mem_image.mpr ⟨⟨u, j⟩, ?_, rfl⟩, hj⟩
      exact (mem_anovaOptFinset_iff_mem_subspaceOptFinset hk hw hε u j).mpr hj
    · exact And.right
  have hsum_eq : ∑ u ∈ U₀, term u = (anovaOptLinAlgo hk hw hx₀ ε hε).eval f := by
    rw [anovaOptLinAlgo_apply hk hw hx₀ hε f, show anovaOptFinset hk hw ε hε = M from rfl, hM_eq,
      Finset.sum_sigma]
    exact Finset.sum_congr rfl fun u _ ↦ hterm_eq u
  rw [← hsum_eq]
  exact hasSum_sum_of_ne_finset_zero hterm_zero

theorem anovaOptLinAlgo_eval_compIncl [IsProbabilityMeasure ρ] (hk : IsUnivariateKernel ρ H₁)
    {w : ProductWeights} (hw : IsAssump2 hk w) (hx₀ : Nonempty (DomainX H₁ w))
    {ε : ℝ} (hε : 0 < ε) (u : ActiveSubsets w) (g : SubspaceRKHS H₁ u.1) :
    (anovaOptLinAlgo hk hw hx₀ ε hε).eval (compIncl hk hx₀ u g) =
      infLiftL2 ρ u.1 (subspaceOptOp hk (div_pos hε (Real.sqrt_pos.mpr u.2)) u.1 g) := by
  classical
  have hhas := anovaOptLinAlgo_hasSum hk hw hx₀ hε (compIncl hk hx₀ u g)
  rw [← hhas.tsum_eq]
  have hterm : ∀ v : ActiveSubsets w,
      infLiftL2 ρ v.1 (subspaceOptOp hk (div_pos hε (Real.sqrt_pos.mpr v.2)) v.1
          (compProj v (compIncl hk hx₀ u g))) =
        if v = u then
          infLiftL2 ρ u.1 (subspaceOptOp hk (div_pos hε (Real.sqrt_pos.mpr u.2)) u.1 g)
        else 0 := fun v ↦ by
    by_cases hvu : v = u
    · subst hvu
      simp
    · simp [compProj_compIncl_of_ne hk hx₀ hvu g, hvu]
  simp_rw [hterm]
  exact tsum_ite_eq u _

/-- Corollary `th:opt_err`: the optimal algorithm $\mathcal{A}_{\mathrm{opt}}$ achieves
worst-case error at most $\varepsilon$. -/
theorem anovaOptLinAlgo_worstCaseError_le [IsProbabilityMeasure ρ]
    (hk : IsUnivariateKernel ρ H₁) (ha : IsAnovaKernel ρ H₁) {w : ProductWeights}
    (hw : IsAssump2 hk w) (hx₀ : Nonempty (DomainX H₁ w)) {ε : ℝ} (hε : 0 < ε) :
    worstCaseError (infAnovaSolOp hk ha (hw.bddAbove_weightSubset_eigval hk))
      (anovaOptLinAlgo hk hw hx₀ ε hε).eval ≤ ε := by
  refine worstCaseError_le_of_bound _ _ hε.le fun f ↦ ?_
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hε.le (norm_nonneg f))).mp ?_
  let A := anovaOptLinAlgo hk hw hx₀ ε hε
  let A_u : (u : ActiveSubsets w) → SubspaceRKHS H₁ u.1 → Lp ℝ 2 (prodMeasure ρ u.1) :=
    fun u ↦ subspaceOptOp hk (div_pos hε (Real.sqrt_pos.mpr u.2)) u.1
  have hdecomp := anova_error_decomp hk ha (hw.bddAbove_weightSubset_eigval hk) hx₀ A.eval A_u
    (anovaOptLinAlgo_eval_compIncl hk hw hx₀ hε)
    (fun u g ↦ subspaceOptOp_range hk (div_pos hε (Real.sqrt_pos.mpr u.2)) u.1 g) f
  have hparseval : HasSum (fun u : ActiveSubsets w ↦
      ε ^ 2 * ((weightSubset w u.1)⁻¹ * ‖compProj u f‖ ^ 2)) (ε ^ 2 * ‖f‖ ^ 2) := by
    rw [weightedRKHS_norm_sq_eq_tsum f]
    exact (summable_compProj_norm_sq f).hasSum.mul_left (ε ^ 2)
  have hle_term : ∀ u : ActiveSubsets w,
      ‖subspaceSolOp hk u.1 (compProj u f) - A_u u (compProj u f)‖ ^ 2 ≤
        ε ^ 2 * ((weightSubset w u.1)⁻¹ * ‖compProj u f‖ ^ 2) := fun u ↦ by
    have hδ : 0 < ε / Real.sqrt (weightSubset w u.1) := div_pos hε (Real.sqrt_pos.mpr u.2)
    have hnorm : ‖subspaceSolOp hk u.1 (compProj u f) - A_u u (compProj u f)‖ ≤
        (ε / Real.sqrt (weightSubset w u.1)) * ‖compProj u f‖ := by
      change ‖(subspaceSolOp hk u.1 - subspaceOptOp hk hδ u.1) (compProj u f)‖ ≤ _
      exact ((subspaceSolOp hk u.1 - subspaceOptOp hk hδ u.1).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (opNorm_subspaceSolOp_sub_subspaceOptOp_le hk hδ u.1)
          (norm_nonneg _))
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    refine hsq.trans_eq ?_
    rw [mul_pow, div_pow, Real.sq_sqrt u.2.le, div_eq_mul_inv]
    ring
  have htsum_le := hdecomp.summable.tsum_le_tsum hle_term hparseval.summable
  rw [hdecomp.tsum_eq, hparseval.tsum_eq] at htsum_le
  rw [mul_pow]
  exact htsum_le

end AnovaOptAlgorithm

/-! ### Gram Operator Decomposition and Eigenpairs (`lemma:decompW`, `W_eig`) -/

section GramOpDecomp

variable {D : Type*} [MeasurableSpace D] {ρ : Measure D}
  {H₁ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
  [CompleteSpace H₁] [RKHS ℝ H₁ D ℝ]

/-- Orthonormal basis vectors $\xi_{\mathbf{u}, \mathbf{j}} = \sqrt{\gamma_{\mathbf{u}}}
\eta_{\mathbf{u}, \mathbf{j}}$ in $H_{\boldsymbol{\gamma}}$ (`W_eig`). -/
def xiBasis (hk : IsUnivariateKernel ρ H₁) {w : ProductWeights} (hx₀ : Nonempty (DomainX H₁ w))
    (p : (u : ActiveSubsets w) × (u.1 → ℕ+)) : WeightedRKHS H₁ w :=
  Real.sqrt (weightSubset w p.1.1) • compIncl hk hx₀ p.1 (prodEtaBasis hk p.1.1 p.2)

theorem xiBasis_def (hk : IsUnivariateKernel ρ H₁) {w : ProductWeights}
    (hx₀ : Nonempty (DomainX H₁ w)) (p : (u : ActiveSubsets w) × (u.1 → ℕ+)) :
    xiBasis hk hx₀ p =
      Real.sqrt (weightSubset w p.1.1) • compIncl hk hx₀ p.1 (prodEtaBasis hk p.1.1 p.2) := by
  unfold xiBasis; rfl

theorem inner_xiBasis (hk : IsUnivariateKernel ρ H₁) {w : ProductWeights}
    (hx₀ : Nonempty (DomainX H₁ w)) (p q : (u : ActiveSubsets w) × (u.1 → ℕ+)) :
    ⟪xiBasis hk hx₀ p, xiBasis hk hx₀ q⟫ = if p = q then 1 else 0 := by
  classical
  rcases p with ⟨u, j₁⟩
  rcases q with ⟨v, j₂⟩
  rw [xiBasis_def, xiBasis_def, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
  by_cases huv : u = v
  · subst huv
    rw [inner_compIncl_self]
    have hfac : Real.sqrt (weightSubset w u.1) *
        (Real.sqrt (weightSubset w u.1) * ((weightSubset w u.1)⁻¹ *
          ⟪prodEtaBasis hk u.1 j₁, prodEtaBasis hk u.1 j₂⟫)) =
        ⟪prodEtaBasis hk u.1 j₁, prodEtaBasis hk u.1 j₂⟫ := by
      have hne : weightSubset w u.1 ≠ 0 := u.2.ne'
      calc
        Real.sqrt (weightSubset w u.1) *
            (Real.sqrt (weightSubset w u.1) * ((weightSubset w u.1)⁻¹ *
              ⟪prodEtaBasis hk u.1 j₁, prodEtaBasis hk u.1 j₂⟫))
          = (Real.sqrt (weightSubset w u.1) * Real.sqrt (weightSubset w u.1)) *
              (weightSubset w u.1)⁻¹ * ⟪prodEtaBasis hk u.1 j₁, prodEtaBasis hk u.1 j₂⟫ := by
              ring
        _ = weightSubset w u.1 * (weightSubset w u.1)⁻¹ *
              ⟪prodEtaBasis hk u.1 j₁, prodEtaBasis hk u.1 j₂⟫ := by
              rw [Real.mul_self_sqrt u.2.le]
        _ = ⟪prodEtaBasis hk u.1 j₁, prodEtaBasis hk u.1 j₂⟫ := by
              rw [mul_inv_cancel₀ hne, one_mul]
    rw [hfac]
    by_cases hjj : j₁ = j₂
    · subst hjj
      simp [(prodEtaBasis hk u.1).orthonormal.1 j₁]
    · have hne : (⟨u, j₁⟩ : (u : ActiveSubsets w) × (u.1 → ℕ+)) ≠ ⟨u, j₂⟩ := fun h ↦
        hjj (eq_of_heq (Sigma.ext_iff.mp h).2)
      simp [hne, (prodEtaBasis hk u.1).orthonormal.2 hjj]
  · have hne : (⟨u, j₁⟩ : (u : ActiveSubsets w) × (u.1 → ℕ+)) ≠ ⟨v, j₂⟩ := fun h ↦
      huv (Sigma.ext_iff.mp h).1
    rw [inner_compIncl_eq_zero hk hx₀ huv, mul_zero, mul_zero,
      ite_eq_right_iff.mpr fun h ↦ absurd h hne]

/-- Orthonormality of the eigenbasis $\{\xi_{\mathbf{u}, \mathbf{j}}\}$ in
$H_{\boldsymbol{\gamma}}$. -/
theorem orthonormal_xiBasis (hk : IsUnivariateKernel ρ H₁) {w : ProductWeights}
    (hx₀ : Nonempty (DomainX H₁ w)) :
    Orthonormal ℝ (xiBasis (D := D) (ρ := ρ) hk hx₀) :=
  orthonormal_iff_ite.mpr (inner_xiBasis hk hx₀)

/-- Complete Hilbert basis of $H_{\boldsymbol{\gamma}}$ formed by
$\{\xi_{\mathbf{u}, \mathbf{j}}\}$. -/
def xiHilbertBasis (hk : IsUnivariateKernel ρ H₁) {w : ProductWeights}
    (hx₀ : Nonempty (DomainX H₁ w)) :
    HilbertBasis ((u : ActiveSubsets w) × (u.1 → ℕ+)) ℝ (WeightedRKHS H₁ w) :=
  HilbertBasis.mk (orthonormal_xiBasis hk hx₀) (by
    rw [top_le_iff, ← Submodule.orthogonal_eq_bot_iff, eq_bot_iff]
    intro f hf
    refine weightedRKHS_ext_of_compProj fun u ↦ ?_
    rw [map_zero]
    have hcoeff : ∀ j : u.1 → ℕ+, ⟪compProj u f, prodEtaBasis hk u.1 j⟫ = 0 := fun j ↦ by
      have h0 : ⟪xiBasis hk hx₀ ⟨u, j⟩, f⟫ = 0 :=
        (Submodule.mem_orthogonal _ _).mp hf _
          (Submodule.le_topologicalClosure _
            (Submodule.subset_span ⟨(⟨u, j⟩ : (u : ActiveSubsets w) × (u.1 → ℕ+)), rfl⟩))
      rw [real_inner_comm, xiBasis_def, inner_smul_right, inner_compIncl_left] at h0
      have hfac : Real.sqrt (weightSubset w u.1) * (weightSubset w u.1)⁻¹ ≠ 0 :=
        mul_ne_zero (Real.sqrt_pos.mpr u.2).ne' (inv_ne_zero u.2.ne')
      rw [← mul_assoc] at h0
      exact (mul_eq_zero.mp h0).resolve_left hfac
    have hrep : (prodEtaBasis hk u.1).repr (compProj u f) = 0 := by
      ext j
      rw [HilbertBasis.repr_apply_apply, real_inner_comm, hcoeff j, lp.coeFn_zero, Pi.zero_apply]
    rw [← (prodEtaBasis hk u.1).repr.symm_apply_apply (compProj u f), hrep, map_zero])

@[simp]
theorem xiHilbertBasis_apply (hk : IsUnivariateKernel ρ H₁) {w : ProductWeights}
    (hx₀ : Nonempty (DomainX H₁ w)) (p : (u : ActiveSubsets w) × (u.1 → ℕ+)) :
    xiHilbertBasis hk hx₀ p = xiBasis hk hx₀ p := by
  simp [xiHilbertBasis]

theorem inner_compProj_prodEtaBasis_eq (hk : IsUnivariateKernel ρ H₁) {w : ProductWeights}
    (hx₀ : Nonempty (DomainX H₁ w)) (f : WeightedRKHS H₁ w)
    (p : (u : ActiveSubsets w) × (u.1 → ℕ+)) :
    ⟪compProj p.1 f, prodEtaBasis hk p.1.1 p.2⟫ =
      Real.sqrt (weightSubset w p.1.1) * ⟪f, xiBasis hk hx₀ p⟫ := by
  rw [xiBasis_def, inner_smul_right, inner_compIncl_left, ← mul_assoc, ← mul_assoc,
    Real.mul_self_sqrt p.1.2.le, mul_inv_cancel₀ p.1.2.ne', one_mul]

theorem subspaceGramOp_apply [IsProbabilityMeasure ρ] (hk : IsUnivariateKernel ρ H₁)
    (u : Finset ℕ+) (g : SubspaceRKHS H₁ u) :
    subspaceGramOp hk u g =
      ContinuousLinearMap.adjoint (subspaceSolOp hk u) (subspaceSolOp hk u g) := by
  let L : SubspaceRKHS H₁ u →L[ℝ] SubspaceRKHS H₁ u :=
    ContinuousLinearMap.adjoint (subspaceSolOp hk u) ∘L subspaceSolOp hk u
  have hL_basis : ∀ j : u → ℕ+,
      L (prodEtaBasis hk u j) = subspaceGramOp hk u (prodEtaBasis hk u j) :=
    fun j ↦ by
      apply ext_inner_right ℝ
      intro h
      let ell : SubspaceRKHS H₁ u →L[ℝ] ℝ :=
        innerSL ℝ (L (prodEtaBasis hk u j) - subspaceGramOp hk u (prodEtaBasis hk u j))
      have hell : ∀ x, ell x =
          ⟪L (prodEtaBasis hk u j) - subspaceGramOp hk u (prodEtaBasis hk u j), x⟫ :=
        fun x ↦ rfl
      have hker : ∀ k : u → ℕ+, ell (prodEtaBasis hk u k) = 0 := fun k ↦ by
        rw [hell, inner_sub_left, subspaceGramOp_prodEtaBasis, inner_smul_left,
          RCLike.conj_to_real]
        change ⟪ContinuousLinearMap.adjoint (subspaceSolOp hk u)
              (subspaceSolOp hk u (prodEtaBasis hk u j)),
            prodEtaBasis hk u k⟫ -
          prodEigval (univEigval hk) u j * ⟪prodEtaBasis hk u j, prodEtaBasis hk u k⟫ = 0
        rw [ContinuousLinearMap.adjoint_inner_left, inner_subspaceSolOp_prodEtaBasis]
        by_cases hjk : j = k
        · subst hjk
          simp [(prodEtaBasis hk u).orthonormal.1 j]
        · simp [hjk, (prodEtaBasis hk u).orthonormal.2 hjk]
      have hmem : h ∈ LinearMap.ker (ell : SubspaceRKHS H₁ u →ₗ[ℝ] ℝ) := by
        have hsub : Submodule.span ℝ (Set.range (prodEtaBasis hk u)) ≤
            LinearMap.ker (ell : SubspaceRKHS H₁ u →ₗ[ℝ] ℝ) := by
          rw [Submodule.span_le]
          rintro _ ⟨k, rfl⟩
          exact hker k
        have hclosed : IsClosed (LinearMap.ker (ell : SubspaceRKHS H₁ u →ₗ[ℝ] ℝ) :
            Set (SubspaceRKHS H₁ u)) :=
          isClosed_singleton.preimage ell.continuous
        have htop := Submodule.topologicalClosure_minimal _ hsub hclosed
        rw [(prodEtaBasis hk u).dense_span] at htop
        exact htop trivial
      have hzero : ell h = 0 := hmem
      rw [hell, inner_sub_left] at hzero
      exact sub_eq_zero.mp hzero
  have hmem : g ∈ LinearMap.ker ((L - subspaceGramOp hk u : SubspaceRKHS H₁ u →L[ℝ]
      SubspaceRKHS H₁ u) : SubspaceRKHS H₁ u →ₗ[ℝ] SubspaceRKHS H₁ u) := by
    have hsub : Submodule.span ℝ (Set.range (prodEtaBasis hk u)) ≤
        LinearMap.ker ((L - subspaceGramOp hk u : SubspaceRKHS H₁ u →L[ℝ]
          SubspaceRKHS H₁ u) : SubspaceRKHS H₁ u →ₗ[ℝ] SubspaceRKHS H₁ u) := by
      rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      simp [hL_basis j]
    have hclosed : IsClosed (LinearMap.ker ((L - subspaceGramOp hk u : SubspaceRKHS H₁ u →L[ℝ]
        SubspaceRKHS H₁ u) : SubspaceRKHS H₁ u →ₗ[ℝ] SubspaceRKHS H₁ u) :
        Set (SubspaceRKHS H₁ u)) :=
      isClosed_singleton.preimage (L - subspaceGramOp hk u).continuous
    have htop := Submodule.topologicalClosure_minimal _ hsub hclosed
    rw [(prodEtaBasis hk u).dense_span] at htop
    exact htop trivial
  have hzero : (L - subspaceGramOp hk u) g = 0 := hmem
  exact (sub_eq_zero.mp hzero).symm

theorem inner_subspaceGramOp_eq [IsProbabilityMeasure ρ] (hk : IsUnivariateKernel ρ H₁)
    (u : Finset ℕ+) (g h : SubspaceRKHS H₁ u) :
    ⟪subspaceGramOp hk u g, h⟫ = ⟪subspaceSolOp hk u g, subspaceSolOp hk u h⟫ := by
  rw [subspaceGramOp_apply, ContinuousLinearMap.adjoint_inner_left]

theorem norm_subspaceGramOp_le [IsProbabilityMeasure ρ] (hk : IsUnivariateKernel ρ H₁)
    (u : Finset ℕ+) (g : SubspaceRKHS H₁ u) :
    ‖subspaceGramOp hk u g‖ ≤ univEigval hk 1 ^ u.card * ‖g‖ := by
  have hpow_nn : 0 ≤ univEigval hk 1 ^ u.card := pow_nonneg (univEigval_pos hk 1).le _
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hpow_nn (norm_nonneg g))).mp ?_
  have hhas : HasSum (fun j : u → ℕ+ ↦
      ((prodEtaBasis hk u).repr g j * prodEigval (univEigval hk) u j) • prodEtaBasis hk u j)
      (subspaceGramOp hk u g) := by
    have hm := ((prodEtaBasis hk u).hasSum_repr g).map (subspaceGramOp hk u).toLinearMap
      (subspaceGramOp hk u).continuous
    refine hm.congr_fun fun j ↦ ?_
    simp [subspaceGramOp_prodEtaBasis, smul_smul]
  have horth : ∀ j₁ j₂ : u → ℕ+, j₁ ≠ j₂ →
      ⟪((prodEtaBasis hk u).repr g j₁ * prodEigval (univEigval hk) u j₁) • prodEtaBasis hk u j₁,
        ((prodEtaBasis hk u).repr g j₂ * prodEigval (univEigval hk) u j₂) •
          prodEtaBasis hk u j₂⟫ = 0 := fun j₁ j₂ hne ↦ by
    simp [inner_smul_left, inner_smul_right, (prodEtaBasis hk u).orthonormal.2 hne]
  have hsq_has := hasSum_norm_sq_of_orthogonal hhas horth
  have hparseval : HasSum (fun j : u → ℕ+ ↦ ((prodEtaBasis hk u).repr g j) ^ 2) (‖g‖ ^ 2) := by
    simpa [HilbertBasis.repr_apply_apply, real_inner_comm, sq, real_inner_self_eq_norm_sq] using
      (prodEtaBasis hk u).hasSum_inner_mul_inner g g
  have hbound_has := hparseval.mul_left ((univEigval hk 1 ^ u.card) ^ 2)
  have hle_term : ∀ j : u → ℕ+,
      ‖((prodEtaBasis hk u).repr g j * prodEigval (univEigval hk) u j) •
          prodEtaBasis hk u j‖ ^ 2 ≤
        (univEigval hk 1 ^ u.card) ^ 2 * ((prodEtaBasis hk u).repr g j) ^ 2 := fun j ↦ by
    rw [norm_smul, Real.norm_eq_abs, (prodEtaBasis hk u).orthonormal.1 j, mul_one, sq_abs,
      mul_pow]
    have hsq_eig : prodEigval (univEigval hk) u j ^ 2 ≤ (univEigval hk 1 ^ u.card) ^ 2 :=
      pow_le_pow_left₀ (prodEigval_pos hk u j).le (prodEigval_le_pow hk u j) 2
    calc
      ((prodEtaBasis hk u).repr g j) ^ 2 * prodEigval (univEigval hk) u j ^ 2
        ≤ ((prodEtaBasis hk u).repr g j) ^ 2 * (univEigval hk 1 ^ u.card) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq_eig (sq_nonneg _)
      _ = (univEigval hk 1 ^ u.card) ^ 2 * ((prodEtaBasis hk u).repr g j) ^ 2 := mul_comm _ _
  have htsum_le := hsq_has.summable.tsum_le_tsum hle_term hbound_has.summable
  rw [hsq_has.tsum_eq, hbound_has.tsum_eq] at htsum_le
  simpa only [mul_pow] using htsum_le

theorem infAnovaGramOp_apply [IsProbabilityMeasure ρ] (hk : IsUnivariateKernel ρ H₁)
    (ha : IsAnovaKernel ρ H₁) {w : ProductWeights}
    (hbdd : BddAbove (Set.range fun u : ActiveSubsets w ↦
      weightSubset w u.1 * univEigval hk 1 ^ u.1.card))
    (f : WeightedRKHS H₁ w) :
    infAnovaGramOp hk ha hbdd f =
      ContinuousLinearMap.adjoint (infAnovaSolOp hk ha hbdd) (infAnovaSolOp hk ha hbdd f) := by
  rfl

theorem inner_infAnovaGramOp_eq [IsProbabilityMeasure ρ] (hk : IsUnivariateKernel ρ H₁)
    (ha : IsAnovaKernel ρ H₁) {w : ProductWeights}
    (hbdd : BddAbove (Set.range fun u : ActiveSubsets w ↦
      weightSubset w u.1 * univEigval hk 1 ^ u.1.card))
    (f g : WeightedRKHS H₁ w) :
    ⟪infAnovaGramOp hk ha hbdd f, g⟫ =
      ⟪infAnovaSolOp hk ha hbdd f, infAnovaSolOp hk ha hbdd g⟫ := by
  rw [infAnovaGramOp_apply, ContinuousLinearMap.adjoint_inner_left]

/-- Lemma `lemma:decompW`: decomposition of the infinite-variate ANOVA Gram operator
$\mathcal{W}(f) = \sum_{\mathbf{u} \in \mathcal{U}_{\boldsymbol{\gamma}}} \gamma_{\mathbf{u}}
W_{\mathbf{u}}(f_{\mathbf{u}})$. -/
theorem infAnovaGramOp_decomp [IsProbabilityMeasure ρ] (hk : IsUnivariateKernel ρ H₁)
    (ha : IsAnovaKernel ρ H₁) {w : ProductWeights}
    (hbdd : BddAbove (Set.range fun u : ActiveSubsets w ↦
      weightSubset w u.1 * univEigval hk 1 ^ u.1.card))
    (hx₀ : Nonempty (DomainX H₁ w)) (f : WeightedRKHS H₁ w) :
    HasSum (fun u : ActiveSubsets w ↦
        weightSubset w u.1 • compIncl hk hx₀ u (subspaceGramOp hk u.1 (compProj u f)))
      (infAnovaGramOp hk ha hbdd f) := by
  let term : ActiveSubsets w → WeightedRKHS H₁ w := fun u ↦
    weightSubset w u.1 • compIncl hk hx₀ u (subspaceGramOp hk u.1 (compProj u f))
  have horth : ∀ u v : ActiveSubsets w, u ≠ v → ⟪term u, term v⟫ = 0 := fun u v huv ↦ by
    dsimp only [term]
    rw [inner_smul_left, inner_smul_right, inner_compIncl_eq_zero hk hx₀ huv, mul_zero, mul_zero]
  let M : ℝ := sSup (Set.range fun u : ActiveSubsets w ↦
    weightSubset w u.1 * univEigval hk 1 ^ u.1.card)
  have hterm_sq : Summable fun u : ActiveSubsets w ↦ ‖term u‖ ^ 2 := by
    refine ((summable_compProj_norm_sq f).mul_left (M ^ 2)).of_nonneg_of_le (fun _ ↦ sq_nonneg _)
      fun u ↦ ?_
    have hM_le : weightSubset w u.1 * univEigval hk 1 ^ u.1.card ≤ M := le_csSup hbdd ⟨u, rfl⟩
    have hprod_nn : 0 ≤ weightSubset w u.1 * univEigval hk 1 ^ u.1.card :=
      mul_nonneg (weightSubset_nonneg w u.1) (pow_nonneg (univEigval_pos hk 1).le _)
    have hM_sq : (weightSubset w u.1 * univEigval hk 1 ^ u.1.card) ^ 2 ≤ M ^ 2 :=
      pow_le_pow_left₀ hprod_nn hM_le 2
    have hgram_sq : ‖subspaceGramOp hk u.1 (compProj u f)‖ ^ 2 ≤
        (univEigval hk 1 ^ u.1.card * ‖compProj u f‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_subspaceGramOp_le hk u.1 (compProj u f)) 2
    dsimp only [term]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg u.2.le, mul_pow, norm_compIncl_sq]
    have hfac : weightSubset w u.1 ^ 2 *
        ((weightSubset w u.1)⁻¹ * ‖subspaceGramOp hk u.1 (compProj u f)‖ ^ 2) =
        weightSubset w u.1 * ‖subspaceGramOp hk u.1 (compProj u f)‖ ^ 2 := by
      have hne : weightSubset w u.1 ≠ 0 := u.2.ne'
      field_simp
    rw [hfac]
    calc
      weightSubset w u.1 * ‖subspaceGramOp hk u.1 (compProj u f)‖ ^ 2
        ≤ weightSubset w u.1 * (univEigval hk 1 ^ u.1.card * ‖compProj u f‖) ^ 2 :=
          mul_le_mul_of_nonneg_left hgram_sq u.2.le
      _ = (weightSubset w u.1 * univEigval hk 1 ^ u.1.card) ^ 2 *
            ((weightSubset w u.1)⁻¹ * ‖compProj u f‖ ^ 2) := by
          have hne : weightSubset w u.1 ≠ 0 := u.2.ne'
          field_simp
      _ ≤ M ^ 2 * ((weightSubset w u.1)⁻¹ * ‖compProj u f‖ ^ 2) :=
          mul_le_mul_of_nonneg_right hM_sq (mul_nonneg (inv_nonneg.mpr u.2.le) (sq_nonneg _))
  have hsum : Summable term := summable_of_orthogonal_norm_sq term horth hterm_sq
  have heq : ∑' u : ActiveSubsets w, term u = infAnovaGramOp hk ha hbdd f := by
    apply ext_inner_right ℝ
    intro h
    let ell : WeightedRKHS H₁ w →L[ℝ] ℝ := innerSL ℝ h
    have hmap := hsum.hasSum.map ell.toLinearMap ell.continuous
    have hlhs : ⟪∑' u : ActiveSubsets w, term u, h⟫ = ∑' u : ActiveSubsets w, ⟪h, term u⟫ := by
      rw [real_inner_comm]
      exact hmap.tsum_eq.symm
    have hterm_inner : ∀ u : ActiveSubsets w,
        ⟪h, term u⟫ =
          ⟪subspaceSolOp hk u.1 (compProj u f), subspaceSolOp hk u.1 (compProj u h)⟫ :=
      fun u ↦ by
        dsimp only [term]
        rw [inner_smul_right, inner_compIncl_left, ← mul_assoc, mul_inv_cancel₀ u.2.ne', one_mul,
          real_inner_comm, inner_subspaceGramOp_eq]
    rw [hlhs, tsum_congr hterm_inner, ← inner_infAnovaSolOp_eq_tsum hk ha hbdd f h,
      ← inner_infAnovaGramOp_eq]
  rw [← heq]
  exact hsum.hasSum

/-- Eigenpair identity (`W_eig`): $\mathcal{W}(\xi_{\mathbf{u}, \mathbf{j}}) =
\gamma_{\mathbf{u}} \lambda_{\mathbf{u}, \mathbf{j}} \xi_{\mathbf{u}, \mathbf{j}}$. -/
theorem infAnovaGramOp_xiBasis [IsProbabilityMeasure ρ] (hk : IsUnivariateKernel ρ H₁)
    (ha : IsAnovaKernel ρ H₁) {w : ProductWeights}
    (hbdd : BddAbove (Set.range fun u : ActiveSubsets w ↦
      weightSubset w u.1 * univEigval hk 1 ^ u.1.card))
    (hx₀ : Nonempty (DomainX H₁ w)) (p : (u : ActiveSubsets w) × (u.1 → ℕ+)) :
    infAnovaGramOp hk ha hbdd (xiBasis hk hx₀ p) =
      (weightSubset w p.1.1 * prodEigval (univEigval hk) p.1.1 p.2) • xiBasis hk hx₀ p := by
  classical
  have hhas := infAnovaGramOp_decomp hk ha hbdd hx₀ (xiBasis hk hx₀ p)
  rw [← hhas.tsum_eq]
  have hterm : ∀ u : ActiveSubsets w,
      weightSubset w u.1 •
          compIncl hk hx₀ u (subspaceGramOp hk u.1 (compProj u (xiBasis hk hx₀ p))) =
        if u = p.1 then
          (weightSubset w p.1.1 * prodEigval (univEigval hk) p.1.1 p.2) • xiBasis hk hx₀ p
        else 0 := fun u ↦ by
    by_cases hup : u = p.1
    · subst hup
      simp only [ite_true, xiBasis_def, map_smul, compProj_compIncl_self,
        subspaceGramOp_prodEtaBasis]
      rw [smul_smul, smul_smul, smul_smul]
      congr 1
      ring
    · simp only [hup, ite_false, xiBasis_def, map_smul, compProj_compIncl_of_ne hk hx₀ hup,
        smul_zero, map_zero]
  simp_rw [hterm]
  exact tsum_ite_eq p.1 _

/-- Singular-value expansion of the infinite-variate ANOVA solution operator $\mathcal{S}$. -/
theorem infAnovaSolOp_svd [IsProbabilityMeasure ρ] (hk : IsUnivariateKernel ρ H₁)
    (ha : IsAnovaKernel ρ H₁) {w : ProductWeights}
    (hbdd : BddAbove (Set.range fun u : ActiveSubsets w ↦
      weightSubset w u.1 * univEigval hk 1 ^ u.1.card))
    (hx₀ : Nonempty (DomainX H₁ w)) (f : WeightedRKHS H₁ w) :
    HasSum (fun p : (u : ActiveSubsets w) × (u.1 → ℕ+) ↦
        (Real.sqrt (weightSubset w p.1.1 * prodEigval (univEigval hk) p.1.1 p.2) *
          ⟪f, xiBasis hk hx₀ p⟫) • infLiftL2 ρ p.1.1 (barEta hk p.1.1 p.2))
      (infAnovaSolOp hk ha hbdd f) := by
  have hrepr : HasSum (fun p : (u : ActiveSubsets w) × (u.1 → ℕ+) ↦
      ⟪f, xiBasis hk hx₀ p⟫ • xiBasis hk hx₀ p) f := by
    simpa [HilbertBasis.repr_apply_apply, real_inner_comm] using
      (xiHilbertBasis hk hx₀).hasSum_repr f
  have hmap := hrepr.map (infAnovaSolOp hk ha hbdd).toLinearMap
    (infAnovaSolOp hk ha hbdd).continuous
  refine hmap.congr_fun fun p ↦ ?_
  dsimp only [Function.comp_apply]
  change (Real.sqrt (weightSubset w p.1.1 * prodEigval (univEigval hk) p.1.1 p.2) *
      ⟪f, xiBasis hk hx₀ p⟫) • infLiftL2 ρ p.1.1 (barEta hk p.1.1 p.2) =
    infAnovaSolOp hk ha hbdd (⟪f, xiBasis hk hx₀ p⟫ • xiBasis hk hx₀ p)
  rw [map_smul, xiBasis_def, map_smul, infAnovaSolOp_compIncl,
    ← sqrt_prodEigval_smul_barEta hk p.1.1 p.2, map_smul, smul_smul, smul_smul,
    Real.sqrt_mul (weightSubset_nonneg w p.1.1)]
  congr 1
  ring

end GramOpDecomp

/-! ### Optimality of $\mathcal{A}_{\mathrm{opt}}$ in the NSS Cost Model (`th:opt_cost`) -/

section Optimality

variable {D : Type*} [MeasurableSpace D] {ρ : Measure D}
  {H₁ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
  [CompleteSpace H₁] [RKHS ℝ H₁ D ℝ]

private lemma cost_eq_abel (cost : ℕ → ℝ) {m B : ℕ} (hm : m ≤ B) :
    cost m = cost 0 + ∑ k ∈ Finset.Icc 1 B, if k ≤ m then cost k - cost (k - 1) else 0 := by
  have hfilter : (Finset.Icc 1 B).filter (· ≤ m) = Finset.Icc 1 m := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨fun ⟨⟨hk1, _⟩, hkm⟩ ↦ ⟨hk1, hkm⟩, fun ⟨hk1, hkm⟩ ↦ ⟨⟨hk1, hkm.trans hm⟩, hkm⟩⟩
  rw [← Finset.sum_filter, hfilter]
  have htele : ∀ n : ℕ, ∑ k ∈ Finset.Icc 1 n, (cost k - cost (k - 1)) = cost n - cost 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
        ext k
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hn_not : n + 1 ∉ Finset.Icc 1 n := by simp
      rw [hIcc, Finset.sum_insert hn_not, ih]
      simp only [Nat.add_sub_cancel]
      ring
  rw [htele m]
  ring

private lemma epsComplexity_def {w : ProductWeights}
    (S : WeightedRKHS H₁ w →L[ℝ] Lp ℝ 2 (infMeasure ρ)) (cost : ℕ → ℝ) (ε : ℝ) :
    epsComplexity S cost ε =
      sInf { c : ℝ | ∃ A : LinAlgo D ρ H₁ w, worstCaseError S A.eval ≤ ε ∧ c = nssCost cost A } :=
  rfl

/-- Theorem `th:opt_cost`: in the nested subspace sampling (NSS) cost model,
$\mathcal{A}_{\mathrm{opt}}$ has minimal cost among all admissible linear algorithms achieving
worst-case error at most $\varepsilon$. -/
theorem anovaOpt_cost_minimal [IsProbabilityMeasure ρ] (hk : IsUnivariateKernel ρ H₁)
    (ha : IsAnovaKernel ρ H₁) {w : ProductWeights} (hw : IsAssump2 hk w)
    (hx₀ : Nonempty (DomainX H₁ w)) {cost : ℕ → ℝ} (hcost : CostFn cost)
    {ε : ℝ} (hε : 0 < ε) (A : LinAlgo D ρ H₁ w)
    (hA : worstCaseError (infAnovaSolOp hk ha (hw.bddAbove_weightSubset_eigval hk)) A.eval ≤ ε) :
    nssCost cost (anovaOptLinAlgo hk hw hx₀ ε hε) ≤ nssCost cost A := by
  classical
  obtain ⟨hcost_mono, hcost_ge1⟩ := (costFn_def cost).mp hcost
  let S := infAnovaSolOp hk ha (hw.bddAbove_weightSubset_eigval hk)
  let M := anovaOptFinset hk hw ε hε
  let M_ge (k : ℕ) : Finset ((u : ActiveSubsets w) × (u.1 → ℕ+)) :=
    M.filter (fun p ↦ k ≤ finsetMax p.1.1)
  let J_ge (k : ℕ) : Finset (Fin A.n) :=
    Finset.univ.filter (fun j : Fin A.n ↦ k ≤ finsetMax (minSupport w (A.u j).1 (A.η j)))
  have hcard : ∀ k : ℕ, (M_ge k).card ≤ (J_ge k).card := by
    intro k
    by_contra hlt
    rw [not_le] at hlt
    let L : (M_ge k → ℝ) →ₗ[ℝ] (J_ge k → ℝ) :=
      { toFun := fun c j ↦ ⟪A.η j.1, ∑ p : M_ge k, c p • xiBasis hk hx₀ p.1⟫
        map_add' := fun c₁ c₂ ↦ by
          ext j
          simp [add_smul, Finset.sum_add_distrib, inner_add_right]
        map_smul' := fun r c ↦ by
          ext j
          dsimp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
          simp_rw [mul_smul, ← Finset.smul_sum, inner_smul_right] }
    have hker_ne : LinearMap.ker L ≠ ⊥ := by
      intro hbot
      have hle := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp hbot)
      simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at hle
      omega
    obtain ⟨c₀, hc₀_mem, hc₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
    let sqSum : ℝ := ∑ p : M_ge k, c₀ p ^ 2
    have hsq_pos : 0 < sqSum := by
      have hne0 : ∃ p : M_ge k, c₀ p ≠ 0 := by
        by_contra! hall
        exact hc₀_ne (funext hall)
      obtain ⟨p₀, hp₀⟩ := hne0
      exact lt_of_lt_of_le (sq_pos_iff.mpr hp₀)
        (Finset.single_le_sum (fun p _ ↦ sq_nonneg (c₀ p)) (Finset.mem_univ p₀))
    let c : M_ge k → ℝ := (Real.sqrt sqSum)⁻¹ • c₀
    have hc_sq : ∑ p : M_ge k, c p ^ 2 = 1 := by
      calc
        ∑ p : M_ge k, ((Real.sqrt sqSum)⁻¹ * c₀ p) ^ 2
          = ((Real.sqrt sqSum) ^ 2)⁻¹ * ∑ p : M_ge k, c₀ p ^ 2 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            ring
        _ = sqSum⁻¹ * sqSum := by rw [Real.sq_sqrt hsq_pos.le]
        _ = 1 := inv_mul_cancel₀ hsq_pos.ne'
    let g : WeightedRKHS H₁ w := ∑ p : M_ge k, c p • xiBasis hk hx₀ p.1
    have hg_norm : ‖g‖ = 1 := by
      refine (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp ?_
      have horth : ∀ p₁ p₂ : M_ge k, p₁ ≠ p₂ →
          ⟪c p₁ • xiBasis hk hx₀ p₁.1, c p₂ • xiBasis hk hx₀ p₂.1⟫ = 0 := fun p₁ p₂ hne ↦ by
        have hne' : p₁.1 ≠ p₂.1 := fun h ↦ hne (Subtype.ext h)
        rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real,
          (orthonormal_xiBasis hk hx₀).2 hne', mul_zero, mul_zero]
      rw [inner_sum_left_eq_zero _ horth Finset.univ]
      have hterm : ∀ p : M_ge k, ‖c p • xiBasis hk hx₀ p.1‖ ^ 2 = c p ^ 2 := fun p ↦ by
        rw [norm_smul, Real.norm_eq_abs, (orthonormal_xiBasis hk hx₀).1 p.1, mul_one, sq_abs]
      simp_rw [hterm, hc_sq]
    have hA_eval : A.eval g = 0 := by
      have hker_c : L c = 0 := by
        change L ((Real.sqrt sqSum)⁻¹ • c₀) = 0
        rw [map_smul, LinearMap.mem_ker.mp hc₀_mem, smul_zero]
      rw [LinAlgo.eval_apply]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hj0 : ⟪A.η j, g⟫ = 0 := by
        by_cases hj : j ∈ J_ge k
        · exact congrFun hker_c ⟨j, hj⟩
        · have hj_lt : finsetMax (minSupport w (A.u j).1 (A.η j)) < k := by
            by_contra hge
            rw [not_lt] at hge
            exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hge⟩)
          rw [inner_sum]
          refine Finset.sum_eq_zero fun p _ ↦ ?_
          have hp_ge : k ≤ finsetMax p.1.1.1 := (Finset.mem_filter.mp p.2).2
          have hnot_sub : ¬ p.1.1.1 ⊆ minSupport w (A.u j).1 (A.η j) := fun hsub ↦
            (hj_lt.trans_le hp_ge).not_ge (finsetMax_mono hsub)
          have hproj0 : compProj p.1.1 (A.η j) = 0 :=
            compProj_eq_zero_of_not_subset_minSupport (A.support_mem j) hnot_sub
          rw [inner_smul_right, xiBasis_def, inner_smul_right, inner_compIncl_left, hproj0,
            inner_zero_left, mul_zero, mul_zero, mul_zero]
      rw [hj0, zero_smul]
    have hS_gt : ε ^ 2 < ‖S g‖ ^ 2 := by
      have horth_S : ∀ p₁ p₂ : M_ge k, p₁ ≠ p₂ →
          ⟪S (c p₁ • xiBasis hk hx₀ p₁.1), S (c p₂ • xiBasis hk hx₀ p₂.1)⟫ = 0 :=
        fun p₁ p₂ hne ↦ by
          have hne' : p₁.1 ≠ p₂.1 := fun h ↦ hne (Subtype.ext h)
          rw [map_smul, map_smul, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
            ← inner_infAnovaGramOp_eq, infAnovaGramOp_xiBasis, inner_smul_left,
            (orthonormal_xiBasis hk hx₀).2 hne', mul_zero, mul_zero, mul_zero]
      have hS_sq : ‖S g‖ ^ 2 = ∑ p : M_ge k,
          c p ^ 2 * (weightSubset w p.1.1.1 * prodEigval (univEigval hk) p.1.1.1 p.1.2) := by
        change ‖S (∑ p : M_ge k, c p • xiBasis hk hx₀ p.1)‖ ^ 2 = _
        rw [map_sum, inner_sum_left_eq_zero _ horth_S Finset.univ]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [← real_inner_self_eq_norm_sq, map_smul, inner_smul_left, inner_smul_right,
          RCLike.conj_to_real, ← inner_infAnovaGramOp_eq, infAnovaGramOp_xiBasis,
          inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq,
          (orthonormal_xiBasis hk hx₀).1 p.1, one_pow, mul_one, ← mul_assoc, ← sq]
      rw [hS_sq]
      obtain ⟨p₀, hp₀_ne⟩ : ∃ p₀ : M_ge k, c p₀ ≠ 0 := by
        by_contra! hall
        have h0 : ∑ p : M_ge k, c p ^ 2 = 0 := Finset.sum_eq_zero fun p _ ↦ by simp [hall p]
        rw [hc_sq] at h0
        exact one_ne_zero h0
      have hlt_sum : ∑ p : M_ge k, c p ^ 2 * ε ^ 2 <
          ∑ p : M_ge k, c p ^ 2 *
            (weightSubset w p.1.1.1 * prodEigval (univEigval hk) p.1.1.1 p.1.2) := by
        refine Finset.sum_lt_sum (fun p _ ↦ ?_) ⟨p₀, Finset.mem_univ p₀, ?_⟩
        · have hp_M : p.1 ∈ M := (Finset.mem_filter.mp p.2).1
          exact mul_le_mul_of_nonneg_left ((mem_anovaOptFinset_iff hk hw ε hε p.1).mp hp_M).le
            (sq_nonneg _)
        · have hp₀_M : p₀.1 ∈ M := (Finset.mem_filter.mp p₀.2).1
          exact mul_lt_mul_of_pos_left ((mem_anovaOptFinset_iff hk hw ε hε p₀.1).mp hp₀_M)
            (sq_pos_iff.mpr hp₀_ne)
      calc
        ε ^ 2 = (∑ p : M_ge k, c p ^ 2) * ε ^ 2 := by rw [hc_sq, one_mul]
        _ = ∑ p : M_ge k, c p ^ 2 * ε ^ 2 := Finset.sum_mul _ _ _
        _ < ∑ p : M_ge k, c p ^ 2 *
              (weightSubset w p.1.1.1 * prodEigval (univEigval hk) p.1.1.1 p.1.2) := hlt_sum
    have hS_le : ‖S g‖ ^ 2 ≤ ε ^ 2 := by
      have h1 : ‖S g - A.eval g‖ ≤ worstCaseError S A.eval * ‖g‖ :=
        norm_sub_le_worstCaseError S A.eval g
      rw [hA_eval, sub_zero, hg_norm, mul_one] at h1
      exact pow_le_pow_left₀ (norm_nonneg _) (h1.trans hA) 2
    linarith
  let B : ℕ := max (M.sup fun p ↦ finsetMax p.1.1)
    (Finset.univ.sup fun j : Fin A.n ↦ finsetMax (minSupport w (A.u j).1 (A.η j)))
  have hopt_abel : nssCost cost (anovaOptLinAlgo hk hw hx₀ ε hε) =
      (M.card : ℝ) * cost 0 +
        ∑ k ∈ Finset.Icc 1 B, ((M_ge k).card : ℝ) * (cost k - cost (k - 1)) := by
    rw [anovaOptLinAlgo_cost hk hw hx₀ cost hε]
    have hsub : ∀ p ∈ M, cost (finsetMax p.1.1) =
        cost 0 + ∑ k ∈ Finset.Icc 1 B,
          if k ≤ finsetMax p.1.1 then cost k - cost (k - 1) else 0 :=
      fun p hp ↦ cost_eq_abel cost ((Finset.le_sup (f := fun q ↦ finsetMax q.1.1) hp).trans
        (le_max_left _ _))
    rw [Finset.sum_congr rfl hsub, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [M_ge, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hA_abel : nssCost cost A =
      (A.n : ℝ) * cost 0 +
        ∑ k ∈ Finset.Icc 1 B, ((J_ge k).card : ℝ) * (cost k - cost (k - 1)) := by
    rw [nssCost_def]
    have hsub : ∀ j ∈ Finset.univ, cost (finsetMax (minSupport w (A.u j).1 (A.η j))) =
        cost 0 + ∑ k ∈ Finset.Icc 1 B,
          if k ≤ finsetMax (minSupport w (A.u j).1 (A.η j)) then
            cost k - cost (k - 1)
          else 0 :=
      fun j hj ↦ cost_eq_abel cost ((Finset.le_sup
        (f := fun i : Fin A.n ↦ finsetMax (minSupport w (A.u i).1 (A.η i))) hj).trans
        (le_max_right _ _))
    rw [Finset.sum_congr rfl hsub, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [J_ge, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [hopt_abel, hA_abel]
  have hcard0 : (M.card : ℝ) ≤ (A.n : ℝ) := by
    have h0 := hcard 0
    have hM0 : M_ge 0 = M := by simp [M_ge]
    have hJ0 : J_ge 0 = Finset.univ := by simp [J_ge]
    rw [hM0, hJ0, Finset.card_univ, Fintype.card_fin] at h0
    exact_mod_cast h0
  refine add_le_add (mul_le_mul_of_nonneg_right hcard0 (zero_le_one.trans (hcost_ge1 0)))
    (Finset.sum_le_sum fun k _ ↦ ?_)
  refine mul_le_mul_of_nonneg_right (by exact_mod_cast hcard k) ?_
  exact sub_nonneg.mpr (hcost_mono (Nat.sub_le k 1))

/-- Exact $\varepsilon$-complexity in the NSS cost model on ANOVA spaces (`th:opt_cost`). -/
theorem epsComplexity_eq_anovaOpt_cost [IsProbabilityMeasure ρ] (hk : IsUnivariateKernel ρ H₁)
    (ha : IsAnovaKernel ρ H₁) {w : ProductWeights} (hw : IsAssump2 hk w)
    (hx₀ : Nonempty (DomainX H₁ w)) {cost : ℕ → ℝ} (hcost : CostFn cost)
    {ε : ℝ} (hε : 0 < ε) :
    epsComplexity (infAnovaSolOp hk ha (hw.bddAbove_weightSubset_eigval hk)) cost ε =
      nssCost cost (anovaOptLinAlgo hk hw hx₀ ε hε) := by
  let S := infAnovaSolOp hk ha (hw.bddAbove_weightSubset_eigval hk)
  let optA := anovaOptLinAlgo hk hw hx₀ ε hε
  have herr : worstCaseError S optA.eval ≤ ε :=
    anovaOptLinAlgo_worstCaseError_le hk ha hw hx₀ hε
  apply le_antisymm
  · exact epsComplexity_le_of_error_le S hcost optA herr
  · rw [epsComplexity_def]
    refine le_csInf ⟨nssCost cost optA, optA, herr, rfl⟩ ?_
    rintro _ ⟨A, hA, rfl⟩
    exact anovaOpt_cost_minimal hk ha hw hx₀ hcost hε A hA

end Optimality

end Papers.arxiv_2301_13177
