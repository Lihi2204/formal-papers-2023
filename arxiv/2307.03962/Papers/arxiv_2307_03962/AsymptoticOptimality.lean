module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seung-Hyun Nam, Hyun-Young Park, Si-Hyeon
   Lee, "Achieving the Exactly Optimal Privacy-Utility Trade-Off with Low Communication Cost via
   Shared Randomness", arXiv:2307.03962, https://arxiv.org/abs/2307.03962. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_03962.MinimaxOptimality

import PaperLib.Probability.ProbabilityMassFunction.ProductDistribution
import Papers.arxiv_2307_03962.VanTreesPrior

/-!
# Multivariate Bayesian van Trees Minimax Lower Bound and Asymptotic Optimality

This module proves the non-asymptotic multivariate Bayesian van Trees minimax lower bound over all
(possibly biased) $\varepsilon$-LDP schemes—both with and without shared randomness—and deduces
the asymptotic minimax lower bound
$\liminf_{n \to \infty} n M_n(v, \varepsilon) \ge L_1(v, k^*, \varepsilon)$ for all $v \ge 2$ and
$\varepsilon > 0$, together with the unconditional exact asymptotic limit
$\lim_{n \to \infty} n M_n(2, \varepsilon) = L_1(2, k^*, \varepsilon)$ at $v = 2$.

## Main declarations

- `Papers.arxiv_2307_03962.vanTrees_le_noSharedSchemeLoss`,
  `Papers.arxiv_2307_03962.vanTrees_le_schemeLoss`: exact non-asymptotic polynomial van Trees
  lower bound on `noSharedSchemeLoss` and `schemeLoss` for any $\varepsilon$-LDP mechanism and
  arbitrary (possibly biased) estimator.
- `Papers.arxiv_2307_03962.vanTrees_le_noSharedOptimalPUT`,
  `Papers.arxiv_2307_03962.vanTrees_le_optimalPUT`: exact non-asymptotic van Trees lower bound
  on `noSharedOptimalPUT n v ε` and `optimalPUT n v ε`.
- `Papers.arxiv_2307_03962.noSharedOptimalPUT_pos`, `Papers.arxiv_2307_03962.optimalPUT_pos`:
  strict positivity of the unconstrained minimax risk for all $n \in \mathbb{N}$, $v \ge 2$, and
  $\varepsilon > 0$.
- `Papers.arxiv_2307_03962.forall_pos_exists_le_mul_noSharedOptimalPUT`,
  `Papers.arxiv_2307_03962.forall_pos_exists_le_mul_optimalPUT`: asymptotic minimax lower bound
  showing that for every $v \ge 2$, $\varepsilon > 0$, and $\eta > 0$, eventually
  `blockDesignRisk 1 v (kStar v ε) ε - η ≤ (n : ℝ) * optimalPUT n v ε`.
- `Papers.arxiv_2307_03962.tendsto_mul_optimalPUT_two`,
  `Papers.arxiv_2307_03962.tendsto_mul_noSharedOptimalPUT_two`: unconditional convergence
  `(n : ℝ) * optimalPUT n 2 ε → blockDesignRisk 1 2 (kStar 2 ε) ε` as $n \to \infty$.

## Source correspondence

From `block.tex`:

- Asymptotic PUT optimality over all $\varepsilon$-LDP schemes (`block.tex:185`, equation
  `\label{eq:BDWorstCaseRisk}`): `Papers.arxiv_2307_03962.vanTrees_le_optimalPUT`,
  `Papers.arxiv_2307_03962.forall_pos_exists_le_mul_optimalPUT`,
  `Papers.arxiv_2307_03962.tendsto_mul_optimalPUT_two`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators RealInnerProductSpace

namespace Papers.arxiv_2307_03962

open InformationTheory MeasureTheory ProbabilityTheory

/-! ### Non-asymptotic van Trees lower bound -/

section VanTreesLowerBound

private lemma hasDerivAt_finset_prod {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → ℝ → ℝ) (f' : ι → ℝ) (t : ℝ)
    (hf : ∀ i ∈ s, HasDerivAt (f i) (f' i) t) :
    HasDerivAt (fun r ↦ ∏ i ∈ s, f i r)
      (∑ i ∈ s, f' i * ∏ j ∈ s.erase i, f j t) t := by
  induction s using Finset.induction with
  | empty => simpa using hasDerivAt_const t (1 : ℝ)
  | insert i s hi ih =>
    simp_rw [Finset.prod_insert hi, Finset.sum_insert hi, Finset.erase_insert hi]
    have hmul := (hf i (Finset.mem_insert_self i s)).fun_mul
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
    refine hmul.congr_deriv ?_
    rw [Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hij : i ≠ j := fun h ↦ hi (h ▸ hj)
    have hmem : i ∈ (insert i s).erase j :=
      Finset.mem_erase.mpr ⟨hij, Finset.mem_insert_self i s⟩
    have her : ((insert i s).erase j).erase i = s.erase j := by
      ext m; simp only [Finset.mem_erase, Finset.mem_insert]
      exact ⟨fun ⟨hmi, hmj, hm⟩ ↦ ⟨hmj, hm.resolve_left hmi⟩,
        fun ⟨hmj, hm⟩ ↦ ⟨fun h ↦ hi (h ▸ hm), hmj, Or.inr hm⟩⟩
    rw [← Finset.mul_prod_erase ((insert i s).erase j) (fun m ↦ f m t) hmem, her]
    ring

private lemma sum_prodTypeDist_coord_eq {n : ℕ} {Z : Type*} [Fintype Z]
    {m : Z → ℝ} (hm : IsProbDist m) (j : Fin n) (f : Z → ℝ) :
    ∑ z : Fin n → Z, prodTypeDist (fun _ ↦ m) z * f (z j) = ∑ u : Z, m u * f u := by
  classical
  rw [sum_typeProfile_eq_sum_otherTypes j]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have hterm : ∀ θo : OtherTypes (fun _ : Fin n ↦ Z) j,
      prodTypeDist (fun _ ↦ m) (extendProfile j u θo) * f (extendProfile j u θo j) =
        otherTypeDist (fun _ ↦ m) j θo * (m u * f u) := fun θo ↦ by
    rw [prodTypeDist_extendProfile, extendProfile_self]; ring
  simp_rw [hterm, ← Finset.sum_mul, sum_otherTypeDist (fun _ ↦ hm) j, one_mul]

private lemma sum_prodTypeDist_pair_eq_zero {n : ℕ} {Z : Type*} [Fintype Z]
    {m : Z → ℝ} {j k : Fin n} (hjk : j ≠ k)
    {g₁ g₂ : Z → ℝ} (hg₁ : ∑ u : Z, m u * g₁ u = 0) :
    ∑ z : Fin n → Z, prodTypeDist (fun _ ↦ m) z * (g₁ (z j) * g₂ (z k)) = 0 := by
  classical
  rw [sum_typeProfile_eq_sum_otherTypes j, Finset.sum_comm]
  refine Finset.sum_eq_zero fun θo _ ↦ ?_
  have hsub : ∀ u : Z,
      prodTypeDist (fun _ ↦ m) (extendProfile j u θo) *
          (g₁ (extendProfile j u θo j) * g₂ (extendProfile j u θo k)) =
        (otherTypeDist (fun _ ↦ m) j θo * g₂ (θo ⟨k, hjk.symm⟩)) * (m u * g₁ u) := fun u ↦ by
    rw [prodTypeDist_extendProfile, extendProfile_self, extendProfile_ne hjk.symm]; ring
  simp_rw [hsub, ← Finset.mul_sum, hg₁, mul_zero]

private lemma sum_prodTypeDist_score_eq_zero {n : ℕ} {Z : Type*} [Fintype Z]
    {m : Z → ℝ} (hm : IsProbDist m) {s : Z → ℝ} (hs : ∑ u : Z, m u * s u = 0) :
    ∑ z : Fin n → Z, prodTypeDist (fun _ ↦ m) z * (∑ i : Fin n, s (z i)) = 0 := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun i _ ↦ (sum_prodTypeDist_coord_eq hm i s).trans hs

private lemma sum_prodTypeDist_score_sq_eq {n : ℕ} {Z : Type*} [Fintype Z]
    {m : Z → ℝ} (hm : IsProbDist m) {s : Z → ℝ} (hs : ∑ u : Z, m u * s u = 0) :
    ∑ z : Fin n → Z, prodTypeDist (fun _ ↦ m) z * (∑ i : Fin n, s (z i)) ^ 2 =
      (n : ℝ) * ∑ u : Z, m u * s u ^ 2 := by
  have hsq : ∀ z : Fin n → Z,
      prodTypeDist (fun _ ↦ m) z * (∑ i : Fin n, s (z i)) ^ 2 =
        ∑ i : Fin n, ∑ j : Fin n, prodTypeDist (fun _ ↦ m) z * (s (z i) * s (z j)) := fun z ↦ by
    rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
  simp_rw [hsq]
  rw [Finset.sum_comm]
  have hinner : ∀ i : Fin n,
      ∑ z : Fin n → Z, ∑ j : Fin n, prodTypeDist (fun _ ↦ m) z * (s (z i) * s (z j)) =
        ∑ u : Z, m u * s u ^ 2 := fun i ↦ by
    rw [Finset.sum_comm, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have hdiag : ∑ z : Fin n → Z, prodTypeDist (fun _ ↦ m) z * (s (z i) * s (z i)) =
        ∑ u : Z, m u * s u ^ 2 := by
      simp_rw [← sq]
      exact sum_prodTypeDist_coord_eq hm i fun u ↦ s u ^ 2
    have hoff : ∑ j ∈ Finset.univ.erase i,
        ∑ z : Fin n → Z, prodTypeDist (fun _ ↦ m) z * (s (z i) * s (z j)) = 0 :=
      Finset.sum_eq_zero fun j hj ↦
        sum_prodTypeDist_pair_eq_zero (Finset.mem_erase.mp hj).1.symm hs
    rw [hdiag, hoff, add_zero]
  simp_rw [hinner, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]

private noncomputable def clientMarginal {v : ℕ} (hv : 2 ≤ v) {Z : Type*}
    (tildeQ : Fin v → Z → ℝ) (θ : Fin (v - 1) → ℝ) (z₀ : Z) : ℝ :=
  ∑ x : Fin v, simplexCube hv θ x * tildeQ x z₀

private lemma clientMarginal_def {v : ℕ} (hv : 2 ≤ v) {Z : Type*} (tildeQ : Fin v → Z → ℝ) :
    clientMarginal hv tildeQ = fun θ z₀ ↦ ∑ x : Fin v, simplexCube hv θ x * tildeQ x z₀ := by rfl

private lemma continuous_clientMarginal {v : ℕ} (hv : 2 ≤ v) {Z : Type*}
    (tildeQ : Fin v → Z → ℝ) (z₀ : Z) :
    Continuous (fun θ ↦ clientMarginal hv tildeQ θ z₀) := by
  simp only [clientMarginal_def]
  exact continuous_finsetSum _ fun x _ ↦ (continuous_simplexCube hv x).mul continuous_const

private lemma clientMarginal_ge_of_mem_boxSet {v : ℕ} (hv : 2 ≤ v) {ε δ : ℝ}
    (hδ : 0 < δ) {Z : Type*} [Fintype Z] {tildeQ : Fin v → Z → ℝ}
    (hLDP : IsNoSharedLDP tildeQ ε) {θ : Fin (v - 1) → ℝ} (hθ : θ ∈ boxSet (v - 1) δ)
    (z₀ : Z) :
    (1 - (v : ℝ) * ((v : ℝ) - 1) * δ) * ((∑ x : Fin v, tildeQ x z₀) / (v : ℝ)) ≤
      clientMarginal hv tildeQ θ z₀ := by
  have hv_pos : (0 : ℝ) < v := Nat.cast_pos.mpr (by omega)
  have hterm : ∀ x : Fin v,
      ((1 - (v : ℝ) * ((v : ℝ) - 1) * δ) / (v : ℝ)) * tildeQ x z₀ ≤
        simplexCube hv θ x * tildeQ x z₀ := fun x ↦
    mul_le_mul_of_nonneg_right (simplexCube_ge_of_mem_boxSet hv hδ hθ x)
      ((hLDP.isProbDist x).nonneg z₀)
  calc (1 - (v : ℝ) * ((v : ℝ) - 1) * δ) * ((∑ x : Fin v, tildeQ x z₀) / (v : ℝ))
      = ∑ x : Fin v, ((1 - (v : ℝ) * ((v : ℝ) - 1) * δ) / (v : ℝ)) * tildeQ x z₀ := by
          rw [← Finset.mul_sum]; field_simp [hv_pos.ne']
    _ ≤ clientMarginal hv tildeQ θ z₀ := Finset.sum_le_sum fun x _ ↦ hterm x

private lemma clientMarginal_pos_of_mem_boxSet {v : ℕ} (hv : 2 ≤ v) {ε δ : ℝ}
    (hδ : 0 < δ) (hδ_ub : δ < 1 / ((v : ℝ) * ((v : ℝ) - 1))) {Z : Type*} [Fintype Z]
    {tildeQ : Fin v → Z → ℝ} (hLDP : IsNoSharedLDP tildeQ ε) {θ : Fin (v - 1) → ℝ}
    (hθ : θ ∈ boxSet (v - 1) δ) (z₀ : Z) :
    0 < clientMarginal hv tildeQ θ z₀ := by
  have hv_pos : (0 : ℝ) < v := Nat.cast_pos.mpr (by omega)
  have h1 := one_sub_mul_delta_pos hv hδ_ub
  obtain ⟨x₀, hx₀⟩ := hLDP.exists_pos z₀
  have hsum_pos : 0 < ∑ x : Fin v, tildeQ x z₀ :=
    Finset.sum_pos' (fun x _ ↦ (hLDP.isProbDist x).nonneg z₀) ⟨x₀, Finset.mem_univ x₀, hx₀⟩
  exact lt_of_lt_of_le (mul_pos h1 (div_pos hsum_pos hv_pos))
    (clientMarginal_ge_of_mem_boxSet hv hδ hLDP hθ z₀)

private lemma isProbDist_clientMarginal {v : ℕ} (hv : 2 ≤ v) {ε δ : ℝ}
    (hδ : 0 < δ) (hδ_ub : δ < 1 / ((v : ℝ) * ((v : ℝ) - 1))) {Z : Type*} [Fintype Z]
    {tildeQ : Fin v → Z → ℝ} (hLDP : IsNoSharedLDP tildeQ ε) {θ : Fin (v - 1) → ℝ}
    (hθ : θ ∈ boxSet (v - 1) δ) :
    IsProbDist (clientMarginal hv tildeQ θ) := by
  have hP := isProbDist_simplexCube hv hδ hδ_ub hθ
  refine isProbDist_iff.mpr ⟨fun z₀ ↦ (clientMarginal_pos_of_mem_boxSet hv hδ hδ_ub hLDP
    hθ z₀).le, ?_⟩
  simp only [clientMarginal]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, fun x ↦ (hLDP.isProbDist x).sum_eq_one, mul_one]
  exact hP.sum_eq_one

private lemma hasDerivAt_update_clientMarginal {v : ℕ} (hv : 2 ≤ v) {Z : Type*}
    (tildeQ : Fin v → Z → ℝ) (θ : Fin (v - 1) → ℝ) (k : Fin (v - 1)) (z₀ : Z) (s : ℝ) :
    HasDerivAt (fun r ↦ clientMarginal hv tildeQ (Function.update θ k r) z₀)
      (∑ x : Fin v, tangentCoord hv k x * tildeQ x z₀) s := by
  classical
  let a : ℝ := ∑ x : Fin v,
    (1 / (v : ℝ) + ∑ j ∈ Finset.univ.erase k, θ j * tangentCoord hv j x) * tildeQ x z₀
  let b : ℝ := ∑ x : Fin v, tangentCoord hv k x * tildeQ x z₀
  have hlin : ∀ r : ℝ, clientMarginal hv tildeQ (Function.update θ k r) z₀ = a + r * b := by
    intro r
    simp only [clientMarginal, simplexCube_apply]; dsimp [a, b]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), Function.update_self]
    have her : ∑ j ∈ Finset.univ.erase k, Function.update θ k r j * tangentCoord hv j x =
        ∑ j ∈ Finset.univ.erase k, θ j * tangentCoord hv j x :=
      Finset.sum_congr rfl fun j hj ↦ by
        rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
    rw [her]
    ring
  have hd : HasDerivAt (fun r : ℝ ↦ a + r * b) (0 + 1 * b) s :=
    (hasDerivAt_const s a).fun_add ((hasDerivAt_id s).mul_const b)
  exact (hd.congr_deriv (by ring)).congr_of_eventuallyEq (Filter.Eventually.of_forall hlin)

private lemma continuous_sampleWeight_simplexCube {n v : ℕ} (hv : 2 ≤ v) {Z : Type*}
    (tildeQ : Fin v → Z → ℝ) (z : Fin n → Z) :
    Continuous (fun θ ↦ noSharedSampleWeight n v (simplexCube hv θ) tildeQ z) := by
  have heq : (fun θ ↦ noSharedSampleWeight n v (simplexCube hv θ) tildeQ z) =
      fun θ ↦ ∏ i : Fin n, clientMarginal hv tildeQ θ (z i) := by
    ext θ; simp [noSharedSampleWeight_apply, clientMarginal]
  rw [heq]
  exact continuous_finsetProd _ fun i _ ↦ continuous_clientMarginal hv tildeQ (z i)

private lemma continuousOn_sampleScore {n v : ℕ} (hv : 2 ≤ v) {ε δ : ℝ}
    (hδ : 0 < δ) (hδ_ub : δ < 1 / ((v : ℝ) * ((v : ℝ) - 1)))
    {Z : Type*} [Fintype Z] {tildeQ : Fin v → Z → ℝ} (hLDP : IsNoSharedLDP tildeQ ε)
    (k : Fin (v - 1)) (z : Fin n → Z) :
    ContinuousOn (fun θ ↦ ∑ i : Fin n, (∑ x : Fin v, tangentCoord hv k x * tildeQ x (z i)) /
      clientMarginal hv tildeQ θ (z i)) (boxSet (v - 1) δ) :=
  continuousOn_finsetSum _ fun i _ ↦
    continuousOn_const.div (continuous_clientMarginal hv tildeQ (z i)).continuousOn
      fun _ hθ ↦ (clientMarginal_pos_of_mem_boxSet hv hδ hδ_ub hLDP hθ (z i)).ne'

private lemma vanTrees_cross_integral_eq_one {n v : ℕ} (hv : 2 ≤ v) {ε δ : ℝ}
    (hδ : 0 < δ) (hδ_ub : δ < 1 / ((v : ℝ) * ((v : ℝ) - 1)))
    {Z : Type*} [Fintype Z] {tildeQ : Fin v → Z → ℝ} (hLDP : IsNoSharedLDP tildeQ ε)
    (hat_θ : Fin (v - 1) → (Fin n → Z) → ℝ) (k : Fin (v - 1)) :
    (∫ θ, (∏ j ∈ Finset.univ.erase k, prior1D δ (θ j)) *
        ∑ z : Fin n → Z, (hat_θ k z - θ k) *
          (noSharedSampleWeight n v (simplexCube hv θ) tildeQ z *
              (∑ i : Fin n, (∑ x : Fin v, tangentCoord hv k x * tildeQ x (z i)) /
                clientMarginal hv tildeQ θ (z i)) * prior1D δ (θ k) +
            noSharedSampleWeight n v (simplexCube hv θ) tildeQ z *
              priorPhi δ (θ k) * priorPsi δ (θ k)) ∂(boxMeasure (v - 1) δ)) = 1 := by
  classical
  let S_k : (Fin (v - 1) → ℝ) → (Fin n → Z) → ℝ := fun θ z ↦
    ∑ i : Fin n, (∑ x : Fin v, tangentCoord hv k x * tildeQ x (z i)) /
      clientMarginal hv tildeQ θ (z i)
  let W : (Fin (v - 1) → ℝ) → (Fin n → Z) → ℝ := fun θ z ↦
    noSharedSampleWeight n v (simplexCube hv θ) tildeQ z
  let G_k : (Fin (v - 1) → ℝ) → ℝ := fun θ ↦
    ∑ z : Fin n → Z, (hat_θ k z - θ k) *
      (W θ z * S_k θ z * prior1D δ (θ k) + W θ z * priorPhi δ (θ k) * priorPsi δ (θ k))
  have hW_eq : ∀ θ z, W θ z = ∏ i : Fin n, clientMarginal hv tildeQ θ (z i) := fun θ z ↦ by
    simp [W, noSharedSampleWeight_apply, clientMarginal]
  have hW_cont : ∀ z, Continuous (fun θ ↦ W θ z) :=
    continuous_sampleWeight_simplexCube hv tildeQ
  have hS_cont : ∀ z, ContinuousOn (fun θ ↦ S_k θ z) (boxSet (v - 1) δ) :=
    continuousOn_sampleScore hv hδ hδ_ub hLDP k
  have hG_cont : ContinuousOn G_k (boxSet (v - 1) δ) := by
    refine continuousOn_finsetSum _ fun z _ ↦ ?_
    refine (continuousOn_const.sub (continuous_apply k).continuousOn).mul ?_
    refine (((hW_cont z).continuousOn.mul (hS_cont z)).mul
      ((continuous_prior1D δ).comp (continuous_apply k)).continuousOn).add ?_
    exact (((hW_cont z).continuousOn.mul
      ((continuous_priorPhi δ).comp (continuous_apply k)).continuousOn).mul
      ((continuous_priorPsi δ).comp (continuous_apply k)).continuousOn)
  refine integral_boxMeasure_erase_mul hδ k hG_cont fun θ hθ ↦ ?_
  let W_poly : (Fin n → Z) → ℝ → ℝ := fun z s ↦ W (Function.update θ k s) z
  let W_deriv : (Fin n → Z) → ℝ → ℝ := fun z s ↦
    ∑ i : Fin n, (∑ x : Fin v, tangentCoord hv k x * tildeQ x (z i)) *
      ∏ j ∈ Finset.univ.erase i, clientMarginal hv tildeQ (Function.update θ k s) (z j)
  have hWS_eq : ∀ s ∈ Set.uIcc (-δ) δ,
      G_k (Function.update θ k s) =
        ∑ z' : Fin n → Z, (hat_θ k z' - s) *
          (W_deriv z' s * prior1D δ s + W_poly z' s * priorPhi δ s * priorPsi δ s) := by
    intro s hs
    rw [Set.uIcc_of_le (by linarith : -δ ≤ δ)] at hs
    have hθs : Function.update θ k s ∈ boxSet (v - 1) δ := update_mem_boxSet hθ k hs
    dsimp [G_k]
    rw [Function.update_self]
    refine Finset.sum_congr rfl fun z' _ ↦ ?_
    have hprod_s : W (Function.update θ k s) z' * S_k (Function.update θ k s) z' =
        W_deriv z' s := by
      rw [hW_eq]
      dsimp [S_k, W_deriv]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hm_pos := clientMarginal_pos_of_mem_boxSet hv hδ hδ_ub hLDP hθs (z' i)
      rw [← Finset.mul_prod_erase Finset.univ
        (fun j ↦ clientMarginal hv tildeQ (Function.update θ k s) (z' j)) (Finset.mem_univ i)]
      field_simp [hm_pos.ne']
    rw [hprod_s]
  rw [intervalIntegral.integral_congr hWS_eq]
  have hupd_cont : Continuous (fun s : ℝ ↦ Function.update θ k s) :=
    continuous_pi fun j ↦ by
      by_cases hjk : j = k
      · subst hjk; simpa using continuous_id'
      · simpa [hjk] using continuous_const
  have hW_poly_cont : ∀ z : Fin n → Z, Continuous (W_poly z) := fun z ↦
    (hW_cont z).comp hupd_cont
  have hW_deriv_cont : ∀ z : Fin n → Z, Continuous (W_deriv z) := fun z ↦
    continuous_finsetSum _ fun i _ ↦ continuous_const.mul <|
      continuous_finsetProd _ fun j _ ↦
        (continuous_clientMarginal hv tildeQ (z j)).comp hupd_cont
  have hint_term : ∀ z : Fin n → Z,
      IntervalIntegrable (fun s ↦ (hat_θ k z - s) *
        (W_deriv z s * prior1D δ s + W_poly z s * priorPhi δ s * priorPsi δ s))
        volume (-δ) δ := fun z ↦
    ((continuous_const.sub continuous_id').mul
      (((hW_deriv_cont z).mul (continuous_prior1D δ)).add
        (((hW_poly_cont z).mul (continuous_priorPhi δ)).mul
          (continuous_priorPsi δ)))).intervalIntegrable (-δ) δ
  rw [intervalIntegral.integral_finsetSum fun z _ ↦ hint_term z]
  have hibp_z : ∀ z : Fin n → Z,
      (∫ s in (-δ)..δ, (hat_θ k z - s) *
          (W_deriv z s * prior1D δ s + W_poly z s * priorPhi δ s * priorPsi δ s)) =
        ∫ s in (-δ)..δ, W_poly z s * prior1D δ s := fun z ↦ by
    let Fz : ℝ → ℝ := fun s ↦ ((hat_θ k z - s) * W_poly z s) * prior1D δ s
    let fz : ℝ → ℝ := fun s ↦
      (hat_θ k z - s) * (W_deriv z s * prior1D δ s + W_poly z s * priorPhi δ s * priorPsi δ s) -
        W_poly z s * prior1D δ s
    have hFz_deriv : ∀ s ∈ Set.uIcc (-δ) δ, HasDerivAt Fz (fz s) s := fun s _ ↦ by
      have hdW : HasDerivAt (W_poly z) (W_deriv z s) s := by
        have heq_fn : W_poly z = fun r ↦
            ∏ i : Fin n, clientMarginal hv tildeQ (Function.update θ k r) (z i) := by
          ext r; exact hW_eq _ _
        rw [heq_fn]
        exact hasDerivAt_finset_prod Finset.univ
          (fun i r ↦ clientMarginal hv tildeQ (Function.update θ k r) (z i))
          (fun i ↦ ∑ x : Fin v, tangentCoord hv k x * tildeQ x (z i)) s
          fun i _ ↦ hasDerivAt_update_clientMarginal hv tildeQ θ k (z i) s
      have hd1 : HasDerivAt (fun r ↦ hat_θ k z - r) (0 - 1) s :=
        (hasDerivAt_const s (hat_θ k z)).fun_sub (hasDerivAt_id s)
      have hdprod := (hd1.fun_mul hdW).fun_mul (hasDerivAt_prior1D δ s)
      refine hdprod.congr_deriv ?_
      dsimp [fz]; ring
    have hint_Wp : IntervalIntegrable (fun s ↦ W_poly z s * prior1D δ s) volume (-δ) δ :=
      ((hW_poly_cont z).mul (continuous_prior1D δ)).intervalIntegrable (-δ) δ
    have hint_fz : IntervalIntegrable fz volume (-δ) δ := (hint_term z).sub hint_Wp
    have hzero : (∫ s in (-δ)..δ, fz s) = 0 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hFz_deriv hint_fz]
      dsimp only [Fz]; rw [prior1D_self, prior1D_neg_self]; ring
    rw [intervalIntegral.integral_sub (hint_term z) hint_Wp] at hzero
    linarith
  simp_rw [hibp_z]
  have hint_Wp_all : ∀ z ∈ (Finset.univ : Finset (Fin n → Z)),
      IntervalIntegrable (fun s ↦ W_poly z s * prior1D δ s) volume (-δ) δ := fun z _ ↦
    ((hW_poly_cont z).mul (continuous_prior1D δ)).intervalIntegrable (-δ) δ
  rw [← intervalIntegral.integral_finsetSum hint_Wp_all]
  have hsum_one : ∀ s ∈ Set.uIcc (-δ) δ,
      (∑ z : Fin n → Z, W_poly z s * prior1D δ s) = prior1D δ s := fun s hs ↦ by
    rw [Set.uIcc_of_le (by linarith : -δ ≤ δ)] at hs
    have hθs := update_mem_boxSet hθ k hs
    have hPs := isProbDist_simplexCube hv hδ hδ_ub hθs
    rw [← Finset.sum_mul,
      (isProbDist_noSharedSampleWeight hPs hLDP.isProbDist).sum_eq_one, one_mul]
  rw [intervalIntegral.integral_congr hsum_one, integral_prior1D hδ]

private lemma sum_channelFisher_pointwise_le {n v : ℕ} (hv : 2 ≤ v) {ε δ : ℝ} (hε : 0 < ε)
    (hδ : 0 < δ) (hδ_ub : δ < 1 / ((v : ℝ) * ((v : ℝ) - 1)))
    {Z : Type*} [Fintype Z] {tildeQ : Fin v → Z → ℝ} (hLDP : IsNoSharedLDP tildeQ ε)
    {θ : Fin (v - 1) → ℝ} (hθ : θ ∈ boxSet (v - 1) δ) :
    ∑ k : Fin (v - 1), ∑ z : Fin n → Z,
        noSharedSampleWeight n v (simplexCube hv θ) tildeQ z *
          (∑ i : Fin n, (∑ x : Fin v, tangentCoord hv k x * tildeQ x (z i)) /
            clientMarginal hv tildeQ θ (z i)) ^ 2 ≤
      (n : ℝ) / (1 - (v : ℝ) * ((v : ℝ) - 1) * δ) *
        (((v : ℝ) - 1) ^ 2 / blockDesignRisk 1 v (kStar v ε) ε) := by
  have hv_pos : (0 : ℝ) < v := Nat.cast_pos.mpr (by omega)
  have h1_pos := one_sub_mul_delta_pos hv hδ_ub
  let m : Z → ℝ := clientMarginal hv tildeQ θ
  have hm_prob : IsProbDist m := isProbDist_clientMarginal hv hδ hδ_ub hLDP hθ
  have hm_pos : ∀ z₀ : Z, 0 < m z₀ :=
    clientMarginal_pos_of_mem_boxSet hv hδ hδ_ub hLDP hθ
  have hsw : ∀ z : Fin n → Z,
      noSharedSampleWeight n v (simplexCube hv θ) tildeQ z = prodTypeDist (fun _ ↦ m) z :=
    fun z ↦ by simp [noSharedSampleWeight_apply, prodTypeDist_apply, m, clientMarginal]
  have hs_mean : ∀ k : Fin (v - 1),
      ∑ z₀ : Z, m z₀ * ((∑ x : Fin v, tangentCoord hv k x * tildeQ x z₀) / m z₀) = 0 :=
    fun k ↦ by
      have hcancel : ∀ z₀ : Z,
          m z₀ * ((∑ x : Fin v, tangentCoord hv k x * tildeQ x z₀) / m z₀) =
            ∑ x : Fin v, tangentCoord hv k x * tildeQ x z₀ := fun z₀ ↦
        mul_div_cancel₀ _ (hm_pos z₀).ne'
      simp_rw [hcancel]
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, fun x ↦ (hLDP.isProbDist x).sum_eq_one, mul_one]
      exact sum_tangentCoord_eq_zero hv k
  have hk_var : ∀ k : Fin (v - 1),
      ∑ z : Fin n → Z, noSharedSampleWeight n v (simplexCube hv θ) tildeQ z *
          (∑ i : Fin n, (∑ x : Fin v, tangentCoord hv k x * tildeQ x (z i)) / m (z i)) ^ 2 =
        (n : ℝ) * ∑ z₀ : Z, (∑ x : Fin v, tangentCoord hv k x * tildeQ x z₀) ^ 2 / m z₀ :=
    fun k ↦ by
      simp_rw [hsw]
      rw [sum_prodTypeDist_score_sq_eq hm_prob (hs_mean k)]
      congr 1
      refine Finset.sum_congr rfl fun z₀ _ ↦ ?_
      field_simp [(hm_pos z₀).ne']
  simp_rw [show clientMarginal hv tildeQ θ = m from rfl, hk_var, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  have hz₀_sum : ∀ z₀ : Z,
      ∑ k : Fin (v - 1), (∑ x : Fin v, tangentCoord hv k x * tildeQ x z₀) ^ 2 / m z₀ =
        ((∑ x : Fin v, tildeQ x z₀ ^ 2) - (∑ x : Fin v, tildeQ x z₀) ^ 2 / (v : ℝ)) / m z₀ :=
    fun z₀ ↦ by
      rw [← Finset.sum_div, sum_sq_sum_tangentCoord_mul hv (fun x ↦ tildeQ x z₀)]
  simp_rw [hz₀_sum]
  have hz₀_le : ∀ z₀ : Z,
      ((∑ x : Fin v, tildeQ x z₀ ^ 2) - (∑ x : Fin v, tildeQ x z₀) ^ 2 / (v : ℝ)) / m z₀ ≤
        (1 / (1 - (v : ℝ) * ((v : ℝ) - 1) * δ)) *
          (((∑ x : Fin v, tildeQ x z₀ ^ 2) - (∑ x : Fin v, tildeQ x z₀) ^ 2 / (v : ℝ)) /
            ((∑ x : Fin v, tildeQ x z₀) / (v : ℝ))) := fun z₀ ↦ by
    have hnum_nn : 0 ≤ (∑ x : Fin v, tildeQ x z₀ ^ 2) -
        (∑ x : Fin v, tildeQ x z₀) ^ 2 / (v : ℝ) := by
      rw [← sum_sq_sum_tangentCoord_mul hv (fun x ↦ tildeQ x z₀)]
      exact Finset.sum_nonneg fun k _ ↦ sq_nonneg _
    obtain ⟨x₀, hx₀⟩ := hLDP.exists_pos z₀
    have hq_pos : 0 < (∑ x : Fin v, tildeQ x z₀) / (v : ℝ) :=
      div_pos (Finset.sum_pos' (fun x _ ↦ (hLDP.isProbDist x).nonneg z₀)
        ⟨x₀, Finset.mem_univ x₀, hx₀⟩) hv_pos
    have hm_ge := clientMarginal_ge_of_mem_boxSet hv hδ hLDP hθ z₀
    have hdiv := div_le_div_of_nonneg_left hnum_nn (mul_pos h1_pos hq_pos) hm_ge
    refine hdiv.trans_eq ?_
    field_simp [h1_pos.ne', hq_pos.ne']
  have hsum_le : ∑ z₀ : Z,
      ((∑ x : Fin v, tildeQ x z₀ ^ 2) - (∑ x : Fin v, tildeQ x z₀) ^ 2 / (v : ℝ)) / m z₀ ≤
        (1 / (1 - (v : ℝ) * ((v : ℝ) - 1) * δ)) * uniformChannelFisher v tildeQ := by
    rw [uniformChannelFisher_def, Finset.mul_sum]
    exact Finset.sum_le_sum fun z₀ _ ↦ hz₀_le z₀
  have hfisher := uniformChannelFisher_le_div_blockDesignRisk hv hε hLDP
  calc (n : ℝ) * ∑ z₀ : Z,
          ((∑ x : Fin v, tildeQ x z₀ ^ 2) - (∑ x : Fin v, tildeQ x z₀) ^ 2 / (v : ℝ)) / m z₀
      ≤ (n : ℝ) * ((1 / (1 - (v : ℝ) * ((v : ℝ) - 1) * δ)) *
          uniformChannelFisher v tildeQ) :=
        mul_le_mul_of_nonneg_left hsum_le (Nat.cast_nonneg n)
    _ ≤ (n : ℝ) * ((1 / (1 - (v : ℝ) * ((v : ℝ) - 1) * δ)) *
          (((v : ℝ) - 1) ^ 2 / blockDesignRisk 1 v (kStar v ε) ε)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hfisher (by positivity))
          (Nat.cast_nonneg n)
    _ = (n : ℝ) / (1 - (v : ℝ) * ((v : ℝ) - 1) * δ) *
          (((v : ℝ) - 1) ^ 2 / blockDesignRisk 1 v (kStar v ε) ε) := by ring

private lemma vanTrees_sq_error_integral_le {n v : ℕ} (hv : 2 ≤ v) {ε δ : ℝ}
    (hδ : 0 < δ) (hδ_ub : δ < 1 / ((v : ℝ) * ((v : ℝ) - 1)))
    {Z : Type*} [Fintype Z] {tildeQ : Fin v → Z → ℝ} (hLDP : IsNoSharedLDP tildeQ ε)
    (tildeP_hat : (Fin n → Z) → Fin v → ℝ) :
    (∫ θ, (∏ j : Fin (v - 1), prior1D δ (θ j)) *
        ∑ z : Fin n → Z, noSharedSampleWeight n v (simplexCube hv θ) tildeQ z *
          ∑ k : Fin (v - 1),
            ((∑ x : Fin v, tangentCoord hv k x * tildeP_hat z x) - θ k) ^ 2
        ∂(boxMeasure (v - 1) δ)) ≤
      noSharedSchemeLoss tildeQ tildeP_hat := by
  let hat_θ : Fin (v - 1) → (Fin n → Z) → ℝ :=
    fun k z ↦ ∑ x : Fin v, tangentCoord hv k x * tildeP_hat z x
  let W : (Fin (v - 1) → ℝ) → (Fin n → Z) → ℝ :=
    fun θ z ↦ noSharedSampleWeight n v (simplexCube hv θ) tildeQ z
  have hW_cont : ∀ z, Continuous (fun θ ↦ W θ z) :=
    continuous_sampleWeight_simplexCube hv tildeQ
  have hA_cont : ContinuousOn (fun θ : Fin (v - 1) → ℝ ↦
      (∏ j : Fin (v - 1), prior1D δ (θ j)) *
        ∑ z : Fin n → Z, W θ z * ∑ k : Fin (v - 1), (hat_θ k z - θ k) ^ 2)
      (boxSet (v - 1) δ) := by
    refine (continuousOn_finsetProd _ fun j _ ↦
      ((continuous_prior1D δ).comp (continuous_apply j)).continuousOn).mul ?_
    refine continuousOn_finsetSum _ fun z _ ↦ (hW_cont z).continuousOn.mul ?_
    exact continuousOn_finsetSum _ fun k _ ↦
      (continuousOn_const.sub (continuous_apply k).continuousOn).pow 2
  have hpt : ∀ θ ∈ boxSet (v - 1) δ,
      (∏ j : Fin (v - 1), prior1D δ (θ j)) *
          ∑ z : Fin n → Z, W θ z * ∑ k : Fin (v - 1), (hat_θ k z - θ k) ^ 2 ≤
        (∏ j : Fin (v - 1), prior1D δ (θ j)) * noSharedSchemeLoss tildeQ tildeP_hat :=
    fun θ hθ ↦ by
      have hP := isProbDist_simplexCube hv hδ hδ_ub hθ
      refine mul_le_mul_of_nonneg_left ?_
        (Finset.prod_nonneg fun j _ ↦ prior1D_nonneg δ (θ j))
      have hbessel : ∀ z : Fin n → Z,
          ∑ k : Fin (v - 1), (hat_θ k z - θ k) ^ 2 ≤
            ∑ x : Fin v, (simplexCube hv θ x - tildeP_hat z x) ^ 2 := fun z ↦ by
        have hdiff : ∀ k : Fin (v - 1),
            (hat_θ k z - θ k) ^ 2 =
              (∑ x : Fin v, tangentCoord hv k x * (simplexCube hv θ x - tildeP_hat z x)) ^ 2 :=
          fun k ↦ by
            have hc : ∑ x : Fin v, tangentCoord hv k x * (simplexCube hv θ x - tildeP_hat z x) =
                θ k - hat_θ k z := by
              simp_rw [mul_sub, Finset.sum_sub_distrib, sum_tangentCoord_mul_simplexCube]
              rfl
            rw [hc]; ring
        simp_rw [hdiff]
        exact sum_sq_sum_tangentCoord_mul_le hv _
      calc ∑ z : Fin n → Z, W θ z * ∑ k : Fin (v - 1), (hat_θ k z - θ k) ^ 2
          ≤ ∑ z : Fin n → Z, W θ z * ∑ x : Fin v, (simplexCube hv θ x - tildeP_hat z x) ^ 2 :=
            Finset.sum_le_sum fun z _ ↦ mul_le_mul_of_nonneg_left (hbessel z)
              (noSharedSampleWeight_nonneg hP.nonneg
                (fun x z₀ ↦ (hLDP.isProbDist x).nonneg z₀) z)
        _ = noSharedExpectedSqError (simplexCube hv θ) tildeQ tildeP_hat :=
            (noSharedExpectedSqError_eq_sum _ _ _).symm
        _ ≤ noSharedSchemeLoss tildeQ tildeP_hat :=
            noSharedExpectedSqError_le_noSharedSchemeLoss hP tildeQ tildeP_hat
  have hcont_rhs : ContinuousOn (fun θ : Fin (v - 1) → ℝ ↦
      (∏ j : Fin (v - 1), prior1D δ (θ j)) * noSharedSchemeLoss tildeQ tildeP_hat)
      (boxSet (v - 1) δ) :=
    (continuousOn_finsetProd _ fun j _ ↦
      ((continuous_prior1D δ).comp (continuous_apply j)).continuousOn).mul continuousOn_const
  refine (integral_boxMeasure_mono hA_cont hcont_rhs hpt).trans_eq ?_
  rw [MeasureTheory.integral_mul_const, integral_boxMeasure_prod_prior1D (v - 1) hδ, one_mul]

private lemma vanTrees_fisher_integral_le {n v : ℕ} (hv : 2 ≤ v) {ε δ : ℝ} (hε : 0 < ε)
    (hδ : 0 < δ) (hδ_ub : δ < 1 / ((v : ℝ) * ((v : ℝ) - 1)))
    {Z : Type*} [Fintype Z] {tildeQ : Fin v → Z → ℝ} (hLDP : IsNoSharedLDP tildeQ ε) :
    (∫ θ, ∑ k : Fin (v - 1), (∏ j ∈ Finset.univ.erase k, prior1D δ (θ j)) *
        ∑ z : Fin n → Z, noSharedSampleWeight n v (simplexCube hv θ) tildeQ z *
          ((∑ i : Fin n, (∑ x : Fin v, tangentCoord hv k x * tildeQ x (z i)) /
              clientMarginal hv tildeQ θ (z i)) * priorPhi δ (θ k) +
            priorPsi δ (θ k)) ^ 2 ∂(boxMeasure (v - 1) δ)) ≤
      10 * ((v : ℝ) - 1) / δ ^ 2 +
        (n : ℝ) / (1 - (v : ℝ) * ((v : ℝ) - 1) * δ) *
          (((v : ℝ) - 1) ^ 2 / blockDesignRisk 1 v (kStar v ε) ε) := by
  classical
  let W : (Fin (v - 1) → ℝ) → (Fin n → Z) → ℝ :=
    fun θ z ↦ noSharedSampleWeight n v (simplexCube hv θ) tildeQ z
  let S_k : Fin (v - 1) → (Fin (v - 1) → ℝ) → (Fin n → Z) → ℝ :=
    fun k θ z ↦ ∑ i : Fin n, (∑ x : Fin v, tangentCoord hv k x * tildeQ x (z i)) /
      clientMarginal hv tildeQ θ (z i)
  have hW_cont : ∀ z, Continuous (fun θ ↦ W θ z) :=
    continuous_sampleWeight_simplexCube hv tildeQ
  have hS_cont : ∀ k z, ContinuousOn (fun θ ↦ S_k k θ z) (boxSet (v - 1) δ) :=
    continuousOn_sampleScore hv hδ hδ_ub hLDP
  let C_fn : (Fin (v - 1) → ℝ) → ℝ := fun θ ↦
    ∑ k : Fin (v - 1), (∏ j ∈ Finset.univ.erase k, prior1D δ (θ j)) *
      ∑ z : Fin n → Z, W θ z * (S_k k θ z * priorPhi δ (θ k) + priorPsi δ (θ k)) ^ 2
  let C_prior : (Fin (v - 1) → ℝ) → ℝ := fun θ ↦
    ∑ k : Fin (v - 1), (∏ j ∈ Finset.univ.erase k, prior1D δ (θ j)) * priorPsi δ (θ k) ^ 2
  let C_chan_const : ℝ := (n : ℝ) / (1 - (v : ℝ) * ((v : ℝ) - 1) * δ) *
    (((v : ℝ) - 1) ^ 2 / blockDesignRisk 1 v (kStar v ε) ε)
  let C_upper : (Fin (v - 1) → ℝ) → ℝ := fun θ ↦
    C_prior θ + (∏ j : Fin (v - 1), prior1D δ (θ j)) * C_chan_const
  have hC_cont : ContinuousOn C_fn (boxSet (v - 1) δ) :=
    continuousOn_finsetSum _ fun k _ ↦
      (continuousOn_finsetProd _ fun j _ ↦
        ((continuous_prior1D δ).comp (continuous_apply j)).continuousOn).mul <|
        continuousOn_finsetSum _ fun z _ ↦ (hW_cont z).continuousOn.mul <|
          (((hS_cont k z).mul
            ((continuous_priorPhi δ).comp (continuous_apply k)).continuousOn).add
            ((continuous_priorPsi δ).comp (continuous_apply k)).continuousOn).pow 2
  have hpt_C : ∀ θ ∈ boxSet (v - 1) δ, C_fn θ ≤ C_upper θ := fun θ hθ ↦ by
    let m : Z → ℝ := clientMarginal hv tildeQ θ
    have hm_prob : IsProbDist m := isProbDist_clientMarginal hv hδ hδ_ub hLDP hθ
    have hm_pos : ∀ z₀ : Z, 0 < m z₀ :=
      clientMarginal_pos_of_mem_boxSet hv hδ hδ_ub hLDP hθ
    have hW_sum1 : ∑ z : Fin n → Z, W θ z = 1 :=
      (isProbDist_noSharedSampleWeight (isProbDist_simplexCube hv hδ hδ_ub hθ)
        hLDP.isProbDist).sum_eq_one
    have hWS_zero : ∀ k : Fin (v - 1), ∑ z : Fin n → Z, W θ z * S_k k θ z = 0 := fun k ↦ by
      have hsw : ∀ z : Fin n → Z, W θ z = prodTypeDist (fun _ ↦ m) z := fun z ↦ by
        simp [W, noSharedSampleWeight_apply, prodTypeDist_apply, m, clientMarginal]
      have hs_m : ∑ z₀ : Z, m z₀ *
          ((∑ x : Fin v, tangentCoord hv k x * tildeQ x z₀) / m z₀) = 0 := by
        have hc : ∀ z₀ : Z,
            m z₀ * ((∑ x : Fin v, tangentCoord hv k x * tildeQ x z₀) / m z₀) =
              ∑ x : Fin v, tangentCoord hv k x * tildeQ x z₀ := fun z₀ ↦
          mul_div_cancel₀ _ (hm_pos z₀).ne'
        simp_rw [hc]; rw [Finset.sum_comm]
        simp_rw [← Finset.mul_sum, fun x ↦ (hLDP.isProbDist x).sum_eq_one, mul_one]
        exact sum_tangentCoord_eq_zero hv k
      simp_rw [hsw]
      exact sum_prodTypeDist_score_eq_zero hm_prob hs_m
    have hexp_C : C_fn θ = C_prior θ + (∏ j : Fin (v - 1), prior1D δ (θ j)) *
        ∑ k : Fin (v - 1), ∑ z : Fin n → Z, W θ z * S_k k θ z ^ 2 := by
      have hk_eq : ∀ k : Fin (v - 1),
          (∏ j ∈ Finset.univ.erase k, prior1D δ (θ j)) *
              ∑ z : Fin n → Z, W θ z * (S_k k θ z * priorPhi δ (θ k) + priorPsi δ (θ k)) ^ 2 =
            (∏ j ∈ Finset.univ.erase k, prior1D δ (θ j)) * priorPsi δ (θ k) ^ 2 +
              (∏ j : Fin (v - 1), prior1D δ (θ j)) *
                ∑ z : Fin n → Z, W θ z * S_k k θ z ^ 2 := fun k ↦ by
        have hz_eq : ∀ z : Fin n → Z,
            W θ z * (S_k k θ z * priorPhi δ (θ k) + priorPsi δ (θ k)) ^ 2 =
              (W θ z * S_k k θ z ^ 2) * prior1D δ (θ k) +
                (2 * priorPhi δ (θ k) * priorPsi δ (θ k)) * (W θ z * S_k k θ z) +
                W θ z * priorPsi δ (θ k) ^ 2 := fun z ↦ by
          rw [prior1D_apply]; ring
        simp_rw [hz_eq, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
          hWS_zero k, hW_sum1, mul_zero, add_zero, one_mul, mul_add]
        have hpr : (∏ j ∈ Finset.univ.erase k, prior1D δ (θ j)) *
            ((∑ z : Fin n → Z, W θ z * S_k k θ z ^ 2) * prior1D δ (θ k)) =
          (∏ j : Fin (v - 1), prior1D δ (θ j)) *
            ∑ z : Fin n → Z, W θ z * S_k k θ z ^ 2 := by
          rw [← Finset.prod_erase_mul Finset.univ (fun j ↦ prior1D δ (θ j))
            (Finset.mem_univ k)]
          ring
        rw [hpr, add_comm]
      dsimp [C_fn, C_prior]
      simp_rw [hk_eq, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hexp_C]
    have hprod_nn : 0 ≤ ∏ j : Fin (v - 1), prior1D δ (θ j) :=
      Finset.prod_nonneg fun j _ ↦ prior1D_nonneg δ (θ j)
    have hchan := mul_le_mul_of_nonneg_left
      (sum_channelFisher_pointwise_le (n := n) hv hε hδ hδ_ub hLDP hθ) hprod_nn
    dsimp [C_upper, C_chan_const]
    linarith
  have hCp_cont : ContinuousOn C_prior (boxSet (v - 1) δ) :=
    continuousOn_finsetSum _ fun k _ ↦
      (continuousOn_finsetProd _ fun j _ ↦
        ((continuous_prior1D δ).comp (continuous_apply j)).continuousOn).mul
        (((continuous_priorPsi δ).pow 2).comp (continuous_apply k)).continuousOn
  have hCu_cont : ContinuousOn C_upper (boxSet (v - 1) δ) :=
    hCp_cont.add ((continuousOn_finsetProd _ fun j _ ↦
      ((continuous_prior1D δ).comp (continuous_apply j)).continuousOn).mul continuousOn_const)
  have hint_Cp : Integrable C_prior (boxMeasure (v - 1) δ) := integrable_boxMeasure hCp_cont
  have hint_Cc : Integrable (fun θ : Fin (v - 1) → ℝ ↦
      (∏ j : Fin (v - 1), prior1D δ (θ j)) * C_chan_const) (boxMeasure (v - 1) δ) :=
    integrable_boxMeasure <|
      (continuousOn_finsetProd _ fun j _ ↦
        ((continuous_prior1D δ).comp (continuous_apply j)).continuousOn).mul continuousOn_const
  refine (integral_boxMeasure_mono hC_cont hCu_cont hpt_C).trans_eq ?_
  dsimp [C_upper]
  rw [MeasureTheory.integral_add hint_Cp hint_Cc, MeasureTheory.integral_mul_const,
    integral_boxMeasure_prod_prior1D (v - 1) hδ, one_mul]
  have hCp_eval : (∫ θ, C_prior θ ∂(boxMeasure (v - 1) δ)) =
      10 * ((v : ℝ) - 1) / δ ^ 2 := by
    dsimp only [C_prior]
    have hk_int : ∀ k ∈ (Finset.univ : Finset (Fin (v - 1))),
        Integrable (fun θ : Fin (v - 1) → ℝ ↦
          (∏ j ∈ Finset.univ.erase k, prior1D δ (θ j)) * priorPsi δ (θ k) ^ 2)
          (boxMeasure (v - 1) δ) := fun k _ ↦
      integrable_boxMeasure <|
        (continuousOn_finsetProd _ fun j _ ↦
          ((continuous_prior1D δ).comp (continuous_apply j)).continuousOn).mul
          (((continuous_priorPsi δ).pow 2).comp (continuous_apply k)).continuousOn
    rw [MeasureTheory.integral_finsetSum Finset.univ hk_int]
    have hk_psi : ∀ k : Fin (v - 1),
        (∫ θ, (∏ j ∈ Finset.univ.erase k, prior1D δ (θ j)) * priorPsi δ (θ k) ^ 2
            ∂(boxMeasure (v - 1) δ)) = 10 / δ ^ 2 := fun k ↦
      integral_boxMeasure_erase_mul hδ k
        (((continuous_priorPsi δ).pow 2).comp (continuous_apply k)).continuousOn
        fun θ _ ↦ by simpa [Function.update_self] using integral_priorPsi_sq hδ
    simp_rw [hk_psi, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
      Nat.cast_sub (by omega : 1 ≤ v), Nat.cast_one]
    ring
  rw [hCp_eval]

private lemma vanTrees_cross_sum_integral_eq {n v : ℕ} (hv : 2 ≤ v) {ε δ : ℝ}
    (hδ : 0 < δ) (hδ_ub : δ < 1 / ((v : ℝ) * ((v : ℝ) - 1)))
    {Z : Type*} [Fintype Z] {tildeQ : Fin v → Z → ℝ} (hLDP : IsNoSharedLDP tildeQ ε)
    (hat_θ : Fin (v - 1) → (Fin n → Z) → ℝ) :
    (∫ θ, ∑ k : Fin (v - 1), (∏ j ∈ Finset.univ.erase k, prior1D δ (θ j)) *
        ∑ z : Fin n → Z, (hat_θ k z - θ k) *
          (noSharedSampleWeight n v (simplexCube hv θ) tildeQ z *
              (∑ i : Fin n, (∑ x : Fin v, tangentCoord hv k x * tildeQ x (z i)) /
                clientMarginal hv tildeQ θ (z i)) * prior1D δ (θ k) +
            noSharedSampleWeight n v (simplexCube hv θ) tildeQ z *
              priorPhi δ (θ k) * priorPsi δ (θ k)) ∂(boxMeasure (v - 1) δ)) = (v : ℝ) - 1 := by
  classical
  have hW_cont := continuous_sampleWeight_simplexCube (n := n) hv tildeQ
  have hS_cont := continuousOn_sampleScore (n := n) hv hδ hδ_ub hLDP
  have hk_int : ∀ k ∈ (Finset.univ : Finset (Fin (v - 1))),
      Integrable (fun θ : Fin (v - 1) → ℝ ↦
        (∏ j ∈ Finset.univ.erase k, prior1D δ (θ j)) *
          ∑ z : Fin n → Z, (hat_θ k z - θ k) *
            (noSharedSampleWeight n v (simplexCube hv θ) tildeQ z *
                (∑ i : Fin n, (∑ x : Fin v, tangentCoord hv k x * tildeQ x (z i)) /
                  clientMarginal hv tildeQ θ (z i)) * prior1D δ (θ k) +
              noSharedSampleWeight n v (simplexCube hv θ) tildeQ z *
                priorPhi δ (θ k) * priorPsi δ (θ k))) (boxMeasure (v - 1) δ) := fun k _ ↦
    integrable_boxMeasure <|
      (continuousOn_finsetProd _ fun j _ ↦
        ((continuous_prior1D δ).comp (continuous_apply j)).continuousOn).mul
        (continuousOn_finsetSum _ fun z _ ↦
          (continuousOn_const.sub (continuous_apply k).continuousOn).mul
            ((((hW_cont z).continuousOn.mul (hS_cont k z)).mul
              ((continuous_prior1D δ).comp (continuous_apply k)).continuousOn).add
              (((hW_cont z).continuousOn.mul
                ((continuous_priorPhi δ).comp (continuous_apply k)).continuousOn).mul
                ((continuous_priorPsi δ).comp (continuous_apply k)).continuousOn)))
  rw [MeasureTheory.integral_finsetSum Finset.univ hk_int]
  simp_rw [vanTrees_cross_integral_eq_one hv hδ hδ_ub hLDP hat_θ]
  simp [Nat.cast_sub (by omega : 1 ≤ v)]

/-- Non-asymptotic multivariate Bayesian van Trees lower bound on the worst-case $\ell_2^2$
estimation loss `noSharedSchemeLoss tildeQ tildeP_hat` of any $\varepsilon$-LDP mechanism
$\tilde{Q}$ without shared randomness and any (possibly biased) estimator $\tilde{P}_n$, for
$v \ge 2$, $\varepsilon > 0$, and $0 < \delta < \frac{1}{v(v - 1)}$. -/
theorem vanTrees_le_noSharedSchemeLoss {n v : ℕ} (hv : 2 ≤ v) {ε δ : ℝ} (hε : 0 < ε)
    (hδ : 0 < δ) (hδ_ub : δ < 1 / ((v : ℝ) * ((v : ℝ) - 1)))
    {Z : Type*} [Fintype Z] {tildeQ : Fin v → Z → ℝ} (hLDP : IsNoSharedLDP tildeQ ε)
    (tildeP_hat : (Fin n → Z) → Fin v → ℝ) :
    ((v : ℝ) - 1) ^ 2 /
        (10 * ((v : ℝ) - 1) / δ ^ 2 +
          (n : ℝ) / (1 - (v : ℝ) * ((v : ℝ) - 1) * δ) *
            (((v : ℝ) - 1) ^ 2 / blockDesignRisk 1 v (kStar v ε) ε)) ≤
      noSharedSchemeLoss tildeQ tildeP_hat := by
  classical
  have hv1_pos : (0 : ℝ) < (v : ℝ) - 1 := by
    have : (2 : ℝ) ≤ v := by exact_mod_cast hv
    linarith
  have h1_pos := one_sub_mul_delta_pos hv hδ_ub
  have hR1_pos := blockDesignRisk_pos one_pos (kStar_pos hv hε) (kStar_lt hv hε) hε
  let L : ℝ := noSharedSchemeLoss tildeQ tildeP_hat
  let C : ℝ := 10 * ((v : ℝ) - 1) / δ ^ 2 +
    (n : ℝ) / (1 - (v : ℝ) * ((v : ℝ) - 1) * δ) *
      (((v : ℝ) - 1) ^ 2 / blockDesignRisk 1 v (kStar v ε) ε)
  have hC_pos : 0 < C := add_pos_of_pos_of_nonneg (by positivity) (by positivity)
  let hat_θ : Fin (v - 1) → (Fin n → Z) → ℝ :=
    fun k z ↦ ∑ x : Fin v, tangentCoord hv k x * tildeP_hat z x
  let W : (Fin (v - 1) → ℝ) → (Fin n → Z) → ℝ :=
    fun θ z ↦ noSharedSampleWeight n v (simplexCube hv θ) tildeQ z
  let S_k : Fin (v - 1) → (Fin (v - 1) → ℝ) → (Fin n → Z) → ℝ :=
    fun k θ z ↦ ∑ i : Fin n, (∑ x : Fin v, tangentCoord hv k x * tildeQ x (z i)) /
      clientMarginal hv tildeQ θ (z i)
  have hW_cont : ∀ z, Continuous (fun θ ↦ W θ z) :=
    continuous_sampleWeight_simplexCube hv tildeQ
  have hS_cont : ∀ k z, ContinuousOn (fun θ ↦ S_k k θ z) (boxSet (v - 1) δ) :=
    continuousOn_sampleScore hv hδ hδ_ub hLDP
  let A_fn : (Fin (v - 1) → ℝ) → ℝ := fun θ ↦
    (∏ j : Fin (v - 1), prior1D δ (θ j)) *
      ∑ z : Fin n → Z, W θ z * ∑ k : Fin (v - 1), (hat_θ k z - θ k) ^ 2
  let B_fn : (Fin (v - 1) → ℝ) → ℝ := fun θ ↦
    ∑ k : Fin (v - 1), (∏ j ∈ Finset.univ.erase k, prior1D δ (θ j)) *
      ∑ z : Fin n → Z, (hat_θ k z - θ k) *
        (W θ z * S_k k θ z * prior1D δ (θ k) + W θ z * priorPhi δ (θ k) * priorPsi δ (θ k))
  let C_fn : (Fin (v - 1) → ℝ) → ℝ := fun θ ↦
    ∑ k : Fin (v - 1), (∏ j ∈ Finset.univ.erase k, prior1D δ (θ j)) *
      ∑ z : Fin n → Z, W θ z * (S_k k θ z * priorPhi δ (θ k) + priorPsi δ (θ k)) ^ 2
  have hA_cont : ContinuousOn A_fn (boxSet (v - 1) δ) :=
    (continuousOn_finsetProd _ fun j _ ↦
      ((continuous_prior1D δ).comp (continuous_apply j)).continuousOn).mul <|
      continuousOn_finsetSum _ fun z _ ↦ (hW_cont z).continuousOn.mul <|
        continuousOn_finsetSum _ fun k _ ↦
          (continuousOn_const.sub (continuous_apply k).continuousOn).pow 2
  have hB_cont : ContinuousOn B_fn (boxSet (v - 1) δ) :=
    continuousOn_finsetSum _ fun k _ ↦
      (continuousOn_finsetProd _ fun j _ ↦
        ((continuous_prior1D δ).comp (continuous_apply j)).continuousOn).mul <|
        continuousOn_finsetSum _ fun z _ ↦
          (continuousOn_const.sub (continuous_apply k).continuousOn).mul <|
            (((hW_cont z).continuousOn.mul (hS_cont k z)).mul
              ((continuous_prior1D δ).comp (continuous_apply k)).continuousOn).add <|
              (((hW_cont z).continuousOn.mul
                ((continuous_priorPhi δ).comp (continuous_apply k)).continuousOn).mul
                ((continuous_priorPsi δ).comp (continuous_apply k)).continuousOn)
  have hC_cont : ContinuousOn C_fn (boxSet (v - 1) δ) :=
    continuousOn_finsetSum _ fun k _ ↦
      (continuousOn_finsetProd _ fun j _ ↦
        ((continuous_prior1D δ).comp (continuous_apply j)).continuousOn).mul <|
        continuousOn_finsetSum _ fun z _ ↦ (hW_cont z).continuousOn.mul <|
          (((hS_cont k z).mul
            ((continuous_priorPhi δ).comp (continuous_apply k)).continuousOn).add
            ((continuous_priorPsi δ).comp (continuous_apply k)).continuousOn).pow 2
  have hA_le : (∫ θ, A_fn θ ∂(boxMeasure (v - 1) δ)) ≤ L :=
    vanTrees_sq_error_integral_le hv hδ hδ_ub hLDP tildeP_hat
  have hB_eq : (∫ θ, B_fn θ ∂(boxMeasure (v - 1) δ)) = (v : ℝ) - 1 :=
    vanTrees_cross_sum_integral_eq hv hδ hδ_ub hLDP hat_θ
  have hC_le : (∫ θ, C_fn θ ∂(boxMeasure (v - 1) δ)) ≤ C :=
    vanTrees_fisher_integral_le hv hε hδ hδ_ub hLDP
  have hquad : ∀ r : ℝ, 0 ≤ L * r ^ 2 + 2 * ((v : ℝ) - 1) * r + C := fun r ↦ by
    let Q_fn : (Fin (v - 1) → ℝ) → ℝ := fun θ ↦
      ∑ k : Fin (v - 1), (∏ j ∈ Finset.univ.erase k, prior1D δ (θ j)) *
        ∑ z : Fin n → Z, W θ z *
          (r * (hat_θ k z - θ k) * priorPhi δ (θ k) +
            (S_k k θ z * priorPhi δ (θ k) + priorPsi δ (θ k))) ^ 2
    have hQ_nn : 0 ≤ ∫ θ, Q_fn θ ∂(boxMeasure (v - 1) δ) := by
      refine integral_boxMeasure_nonneg fun θ hθ ↦ Finset.sum_nonneg fun k _ ↦ ?_
      have hP := isProbDist_simplexCube hv hδ hδ_ub hθ
      exact mul_nonneg (Finset.prod_nonneg fun j _ ↦ prior1D_nonneg δ (θ j))
        (Finset.sum_nonneg fun z _ ↦ mul_nonneg
          (noSharedSampleWeight_nonneg hP.nonneg
            (fun x z₀ ↦ (hLDP.isProbDist x).nonneg z₀) z) (sq_nonneg _))
    have hQ_pt : ∀ θ : Fin (v - 1) → ℝ,
        Q_fn θ = (A_fn θ * r ^ 2 + 2 * r * B_fn θ) + C_fn θ := fun θ ↦ by
      dsimp [Q_fn, A_fn, B_fn, C_fn]
      have hk_exp : ∀ k : Fin (v - 1),
          (∏ j ∈ Finset.univ.erase k, prior1D δ (θ j)) *
              ∑ z : Fin n → Z, W θ z *
                (r * (hat_θ k z - θ k) * priorPhi δ (θ k) +
                  (S_k k θ z * priorPhi δ (θ k) + priorPsi δ (θ k))) ^ 2 =
            ((∏ j : Fin (v - 1), prior1D δ (θ j)) *
                ∑ z : Fin n → Z, W θ z * (hat_θ k z - θ k) ^ 2) * r ^ 2 +
              2 * r * ((∏ j ∈ Finset.univ.erase k, prior1D δ (θ j)) *
                ∑ z : Fin n → Z, (hat_θ k z - θ k) *
                  (W θ z * S_k k θ z * prior1D δ (θ k) +
                    W θ z * priorPhi δ (θ k) * priorPsi δ (θ k))) +
              (∏ j ∈ Finset.univ.erase k, prior1D δ (θ j)) *
                ∑ z : Fin n → Z, W θ z *
                  (S_k k θ z * priorPhi δ (θ k) + priorPsi δ (θ k)) ^ 2 := fun k ↦ by
        have hz_exp : ∀ z : Fin n → Z,
            W θ z * (r * (hat_θ k z - θ k) * priorPhi δ (θ k) +
                (S_k k θ z * priorPhi δ (θ k) + priorPsi δ (θ k))) ^ 2 =
              (W θ z * (hat_θ k z - θ k) ^ 2) * prior1D δ (θ k) * r ^ 2 +
                2 * r * ((hat_θ k z - θ k) *
                  (W θ z * S_k k θ z * prior1D δ (θ k) +
                    W θ z * priorPhi δ (θ k) * priorPsi δ (θ k))) +
                W θ z * (S_k k θ z * priorPhi δ (θ k) + priorPsi δ (θ k)) ^ 2 := fun z ↦ by
          rw [prior1D_apply]; ring
        simp_rw [hz_exp, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, mul_add]
        have hpr : (∏ j ∈ Finset.univ.erase k, prior1D δ (θ j)) *
            (((∑ z : Fin n → Z, W θ z * (hat_θ k z - θ k) ^ 2) * prior1D δ (θ k)) * r ^ 2) =
          ((∏ j : Fin (v - 1), prior1D δ (θ j)) *
            ∑ z : Fin n → Z, W θ z * (hat_θ k z - θ k) ^ 2) * r ^ 2 := by
          rw [← Finset.prod_erase_mul Finset.univ (fun j ↦ prior1D δ (θ j))
            (Finset.mem_univ k)]
          ring
        rw [hpr]
        ring
      simp_rw [hk_exp, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
      have hA_swap : ∑ k : Fin (v - 1), ∑ z : Fin n → Z, W θ z * (hat_θ k z - θ k) ^ 2 =
          ∑ z : Fin n → Z, W θ z * ∑ k : Fin (v - 1), (hat_θ k z - θ k) ^ 2 := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun z _ ↦ (Finset.mul_sum _ _ _).symm
      rw [hA_swap]
    have hint_A := integrable_boxMeasure hA_cont
    have hint_B := integrable_boxMeasure hB_cont
    have hint_C := integrable_boxMeasure hC_cont
    have hint_Ar : Integrable (fun θ ↦ A_fn θ * r ^ 2) (boxMeasure (v - 1) δ) :=
      hint_A.mul_const (r ^ 2)
    have hint_Br : Integrable (fun θ ↦ 2 * r * B_fn θ) (boxMeasure (v - 1) δ) :=
      hint_B.const_mul (2 * r)
    have hint_AB : Integrable (fun θ ↦ A_fn θ * r ^ 2 + 2 * r * B_fn θ) (boxMeasure (v - 1) δ) :=
      hint_Ar.add hint_Br
    simp_rw [hQ_pt] at hQ_nn
    rw [MeasureTheory.integral_add hint_AB hint_C,
      MeasureTheory.integral_add hint_Ar hint_Br,
      MeasureTheory.integral_mul_const, MeasureTheory.integral_const_mul, hB_eq] at hQ_nn
    have hAr : (∫ θ, A_fn θ ∂(boxMeasure (v - 1) δ)) * r ^ 2 ≤ L * r ^ 2 :=
      mul_le_mul_of_nonneg_right hA_le (sq_nonneg r)
    linarith [hQ_nn, hAr, hC_le]
  have hplug := hquad (-C / ((v : ℝ) - 1))
  have hsimp : L * (-C / ((v : ℝ) - 1)) ^ 2 + 2 * ((v : ℝ) - 1) * (-C / ((v : ℝ) - 1)) + C =
      L * (C ^ 2 / ((v : ℝ) - 1) ^ 2) - C := by
    field_simp [hv1_pos.ne']
    ring
  have hle_mul : C ≤ L * (C ^ 2 / ((v : ℝ) - 1) ^ 2) := by linarith [hplug, hsimp]
  rw [div_le_iff₀ hC_pos]
  have hmul_pos : 0 < ((v : ℝ) - 1) ^ 2 / C := by positivity
  have hm := mul_le_mul_of_nonneg_left hle_mul hmul_pos.le
  have hlhs : ((v : ℝ) - 1) ^ 2 / C * C = ((v : ℝ) - 1) ^ 2 := div_mul_cancel₀ _ hC_pos.ne'
  have hrhs : ((v : ℝ) - 1) ^ 2 / C * (L * (C ^ 2 / ((v : ℝ) - 1) ^ 2)) = L * C := by
    field_simp [hC_pos.ne', hv1_pos.ne']
  linarith

/-- Non-asymptotic multivariate Bayesian van Trees lower bound on the worst-case $\ell_2^2$
estimation loss `schemeLoss P_U Q P_hat` of any shared-randomness $\varepsilon$-LDP mechanism
$(P_U, Q)$ and any (possibly biased) estimator $\hat{P}_n$, for $v \ge 2$, $\varepsilon > 0$,
and $0 < \delta < \frac{1}{v(v - 1)}$. -/
theorem vanTrees_le_schemeLoss {n v : ℕ} (hv : 2 ≤ v) {ε δ : ℝ} (hε : 0 < ε)
    (hδ : 0 < δ) (hδ_ub : δ < 1 / ((v : ℝ) * ((v : ℝ) - 1)))
    {U Y : Type*} [Fintype U] [Fintype Y] {P_U : U → ℝ} {Q : U → Fin v → Y → ℝ}
    (hLDP : IsSharedLDP P_U Q ε) (P_hat : (Fin n → U × Y) → Fin v → ℝ) :
    ((v : ℝ) - 1) ^ 2 /
        (10 * ((v : ℝ) - 1) / δ ^ 2 +
          (n : ℝ) / (1 - (v : ℝ) * ((v : ℝ) - 1) * δ) *
            (((v : ℝ) - 1) ^ 2 / blockDesignRisk 1 v (kStar v ε) ε)) ≤
      schemeLoss P_U Q P_hat := by
  classical
  rw [← noSharedSchemeLoss_flattenSuppKernel
    (fun u x y ↦ (hLDP.isProbDist_Q u x).nonneg y) P_U P_hat]
  exact vanTrees_le_noSharedSchemeLoss hv hε hδ hδ_ub
    (isNoSharedLDP_flattenSuppKernel hLDP) (fun z ↦ P_hat fun i ↦ (z i).1)

/-- Non-asymptotic multivariate Bayesian van Trees minimax lower bound on
`noSharedOptimalPUT n v ε` for $v \ge 2$, $\varepsilon > 0$, and
$0 < \delta < \frac{1}{v(v - 1)}$. -/
theorem vanTrees_le_noSharedOptimalPUT {n v : ℕ} (hv : 2 ≤ v) {ε δ : ℝ} (hε : 0 < ε)
    (hδ : 0 < δ) (hδ_ub : δ < 1 / ((v : ℝ) * ((v : ℝ) - 1))) :
    ((v : ℝ) - 1) ^ 2 /
        (10 * ((v : ℝ) - 1) / δ ^ 2 +
          (n : ℝ) / (1 - (v : ℝ) * ((v : ℝ) - 1) * δ) *
            (((v : ℝ) - 1) ^ 2 / blockDesignRisk 1 v (kStar v ε) ε)) ≤
      noSharedOptimalPUT n v ε := by
  rw [noSharedOptimalPUT_def]
  apply le_csInf (noSharedOptimalPUT_nonempty (by omega) hε)
  rintro L ⟨Z, _, tildeQ, tildeP_hat, hLDP, rfl⟩
  exact vanTrees_le_noSharedSchemeLoss hv hε hδ hδ_ub hLDP tildeP_hat

/-- Non-asymptotic multivariate Bayesian van Trees minimax lower bound on `optimalPUT n v ε` for
$v \ge 2$, $\varepsilon > 0$, and $0 < \delta < \frac{1}{v(v - 1)}$. -/
theorem vanTrees_le_optimalPUT {n v : ℕ} (hv : 2 ≤ v) {ε δ : ℝ} (hε : 0 < ε)
    (hδ : 0 < δ) (hδ_ub : δ < 1 / ((v : ℝ) * ((v : ℝ) - 1))) :
    ((v : ℝ) - 1) ^ 2 /
        (10 * ((v : ℝ) - 1) / δ ^ 2 +
          (n : ℝ) / (1 - (v : ℝ) * ((v : ℝ) - 1) * δ) *
            (((v : ℝ) - 1) ^ 2 / blockDesignRisk 1 v (kStar v ε) ε)) ≤
      optimalPUT n v ε := by
  rw [optimalPUT_eq_noSharedOptimalPUT]
  exact vanTrees_le_noSharedOptimalPUT hv hε hδ hδ_ub

/-- Strict positivity of `noSharedOptimalPUT n v ε` for all $n \in \mathbb{N}$, $v \ge 2$, and
$\varepsilon > 0$. -/
theorem noSharedOptimalPUT_pos (n : ℕ) {v : ℕ} (hv : 2 ≤ v) {ε : ℝ} (hε : 0 < ε) :
    0 < noSharedOptimalPUT n v ε := by
  have hv2 : (2 : ℝ) ≤ v := by exact_mod_cast hv
  have hv1_pos : (0 : ℝ) < (v : ℝ) - 1 := by linarith
  have hM_pos : 0 < (v : ℝ) * ((v : ℝ) - 1) := by positivity
  let δ : ℝ := 1 / (2 * ((v : ℝ) * ((v : ℝ) - 1)))
  have hδ : 0 < δ := by positivity
  have hδ_ub : δ < 1 / ((v : ℝ) * ((v : ℝ) - 1)) := by
    dsimp [δ]
    exact div_lt_div_of_pos_left one_pos hM_pos (by linarith)
  have h1_pos := one_sub_mul_delta_pos hv hδ_ub
  have hR1_pos := blockDesignRisk_pos one_pos (kStar_pos hv hε) (kStar_lt hv hε) hε
  have hlb_pos : 0 < ((v : ℝ) - 1) ^ 2 /
      (10 * ((v : ℝ) - 1) / δ ^ 2 +
        (n : ℝ) / (1 - (v : ℝ) * ((v : ℝ) - 1) * δ) *
          (((v : ℝ) - 1) ^ 2 / blockDesignRisk 1 v (kStar v ε) ε)) := by
    have hden_pos : 0 < 10 * ((v : ℝ) - 1) / δ ^ 2 +
        (n : ℝ) / (1 - (v : ℝ) * ((v : ℝ) - 1) * δ) *
          (((v : ℝ) - 1) ^ 2 / blockDesignRisk 1 v (kStar v ε) ε) :=
      add_pos_of_pos_of_nonneg (by positivity) (by positivity)
    positivity
  exact lt_of_lt_of_le hlb_pos (vanTrees_le_noSharedOptimalPUT hv hε hδ hδ_ub)

/-- Strict positivity of `optimalPUT n v ε` for all $n \in \mathbb{N}$, $v \ge 2$, and
$\varepsilon > 0$. -/
theorem optimalPUT_pos (n : ℕ) {v : ℕ} (hv : 2 ≤ v) {ε : ℝ} (hε : 0 < ε) :
    0 < optimalPUT n v ε := by
  rw [optimalPUT_eq_noSharedOptimalPUT]
  exact noSharedOptimalPUT_pos n hv hε

end VanTreesLowerBound

/-! ### Asymptotic minimax lower bound and $v = 2$ convergence -/

section AsymptoticLowerBound

/-- Asymptotic minimax lower bound without shared randomness: for all $v \ge 2$, $\varepsilon > 0$,
and $\eta > 0$, there exists $N \in \mathbb{N}$ such that for all $n \ge N$,
`blockDesignRisk 1 v (kStar v ε) ε - η ≤ (n : ℝ) * noSharedOptimalPUT n v ε`. -/
theorem forall_pos_exists_le_mul_noSharedOptimalPUT {v : ℕ} (hv : 2 ≤ v) {ε : ℝ} (hε : 0 < ε)
    {η : ℝ} (hη : 0 < η) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      blockDesignRisk 1 v (kStar v ε) ε - η ≤ (n : ℝ) * noSharedOptimalPUT n v ε := by
  have hv2 : (2 : ℝ) ≤ v := by exact_mod_cast hv
  have ha_pos : (0 : ℝ) < (v : ℝ) - 1 := by linarith
  let a : ℝ := (v : ℝ) - 1
  let M : ℝ := (v : ℝ) * ((v : ℝ) - 1)
  have hM_pos : 0 < M := by positivity
  let R₁ : ℝ := blockDesignRisk 1 v (kStar v ε) ε
  have hR₁_pos : 0 < R₁ := blockDesignRisk_pos one_pos (kStar_pos hv hε) (kStar_lt hv hε) hε
  let δ : ℝ := min (1 / (2 * M)) (η / (2 * M * R₁))
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  have hδ_le1 : δ ≤ 1 / (2 * M) := min_le_left _ _
  have hδ_le2 : δ ≤ η / (2 * M * R₁) := min_le_right _ _
  have hδ_ub : δ < 1 / M := lt_of_le_of_lt hδ_le1
    (div_lt_div_of_pos_left one_pos hM_pos (by linarith))
  have h1M_pos : 0 < 1 - M * δ := one_sub_mul_delta_pos hv hδ_ub
  have hMδ_eta : M * δ * R₁ ≤ η / 2 := by
    have hmul := mul_le_mul_of_nonneg_left hδ_le2 (mul_pos hM_pos hR₁_pos).le
    have hrhs : (M * R₁) * (η / (2 * M * R₁)) = η / 2 := by
      field_simp [hM_pos.ne', hR₁_pos.ne']
    linarith
  let K₁ : ℝ := 10 * a / δ ^ 2
  let K₂ : ℝ := (a ^ 2 / R₁) / (1 - M * δ)
  have hK₁_pos : 0 < K₁ := by positivity
  have hK₂_pos : 0 < K₂ := by positivity
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 * (1 - M * δ) * R₁ * K₁ / (K₂ * η))
  refine ⟨max N₀ 1, fun n hn ↦ ?_⟩
  have hn_ge_N₀ : N₀ ≤ n := (le_max_left N₀ 1).trans hn
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr ((le_max_right N₀ 1).trans hn)
  have hvt := vanTrees_le_noSharedOptimalPUT (n := n) hv hε hδ_pos hδ_ub
  have hvt_mul : (n : ℝ) * (a ^ 2 / (K₁ + (n : ℝ) * K₂)) ≤ (n : ℝ) * noSharedOptimalPUT n v ε := by
    have hden_eq : 10 * ((v : ℝ) - 1) / δ ^ 2 +
        (n : ℝ) / (1 - (v : ℝ) * ((v : ℝ) - 1) * δ) *
          (((v : ℝ) - 1) ^ 2 / blockDesignRisk 1 v (kStar v ε) ε) =
        K₁ + (n : ℝ) * K₂ := by
      dsimp [K₁, K₂, a, M, R₁]; ring
    rw [← hden_eq]
    exact mul_le_mul_of_nonneg_left hvt hn_pos.le
  have hden_pos : 0 < K₁ + (n : ℝ) * K₂ := by positivity
  have hgap : (1 - M * δ) * R₁ - (n : ℝ) * (a ^ 2 / (K₁ + (n : ℝ) * K₂)) ≤ η / 2 := by
    have hdiff_eq : (1 - M * δ) * R₁ - (n : ℝ) * (a ^ 2 / (K₁ + (n : ℝ) * K₂)) =
        (1 - M * δ) * R₁ * K₁ / (K₁ + (n : ℝ) * K₂) := by
      have ha2 : (1 - M * δ) * R₁ * K₂ = a ^ 2 := by
        dsimp [K₂]
        field_simp [h1M_pos.ne', hR₁_pos.ne']
      rw [eq_div_iff hden_pos.ne']
      calc ((1 - M * δ) * R₁ - (n : ℝ) * (a ^ 2 / (K₁ + (n : ℝ) * K₂))) * (K₁ + (n : ℝ) * K₂)
          = (1 - M * δ) * R₁ * K₁ + (n : ℝ) * ((1 - M * δ) * R₁ * K₂) -
              (n : ℝ) * (a ^ 2 / (K₁ + (n : ℝ) * K₂) * (K₁ + (n : ℝ) * K₂)) := by ring
        _ = (1 - M * δ) * R₁ * K₁ := by
              rw [ha2, div_mul_cancel₀ _ hden_pos.ne']; ring
    rw [hdiff_eq, div_le_iff₀ hden_pos]
    have hN_lt : 2 * (1 - M * δ) * R₁ * K₁ / (K₂ * η) < (n : ℝ) :=
      lt_of_lt_of_le hN₀ (Nat.cast_le.mpr hn_ge_N₀)
    have hmul_lt := (div_lt_iff₀ (mul_pos hK₂_pos hη)).mp hN_lt
    nlinarith
  linarith

/-- Asymptotic minimax lower bound with shared randomness: for all $v \ge 2$, $\varepsilon > 0$,
and $\eta > 0$, there exists $N \in \mathbb{N}$ such that for all $n \ge N$,
`blockDesignRisk 1 v (kStar v ε) ε - η ≤ (n : ℝ) * optimalPUT n v ε`. -/
theorem forall_pos_exists_le_mul_optimalPUT {v : ℕ} (hv : 2 ≤ v) {ε : ℝ} (hε : 0 < ε)
    {η : ℝ} (hη : 0 < η) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      blockDesignRisk 1 v (kStar v ε) ε - η ≤ (n : ℝ) * optimalPUT n v ε := by
  simp_rw [optimalPUT_eq_noSharedOptimalPUT]
  exact forall_pos_exists_le_mul_noSharedOptimalPUT hv hε hη

/-- At $v = 2$, the normalized minimax risk `(n : ℝ) * optimalPUT n 2 ε` over all (possibly biased)
shared-randomness $\varepsilon$-LDP schemes converges to `blockDesignRisk 1 2 (kStar 2 ε) ε` as
$n \to \infty$. -/
theorem tendsto_mul_optimalPUT_two {ε : ℝ} (hε : 0 < ε) :
    Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) * optimalPUT n 2 ε) Filter.atTop
      (nhds (blockDesignRisk 1 2 (kStar 2 ε) ε)) := by
  rw [Metric.tendsto_atTop]
  intro η hη
  obtain ⟨N₁, hN₁⟩ := forall_pos_exists_le_mul_optimalPUT (v := 2) le_rfl hε (half_pos hη)
  refine ⟨max N₁ 1, fun n hn ↦ ?_⟩
  have hn_pos : 0 < n := (le_max_right N₁ 1).trans hn
  have hlo : blockDesignRisk 1 2 (kStar 2 ε) ε - η / 2 ≤ (n : ℝ) * optimalPUT n 2 ε :=
    hN₁ n ((le_max_left N₁ 1).trans hn)
  have hhi : (n : ℝ) * optimalPUT n 2 ε ≤ blockDesignRisk 1 2 (kStar 2 ε) ε := by
    calc (n : ℝ) * optimalPUT n 2 ε
        ≤ (n : ℝ) * unbiasedOptimalPUT n 2 ε :=
          mul_le_mul_of_nonneg_left
            (optimalPUT_le_unbiasedOptimalPUT hn_pos (by norm_num) hε) (Nat.cast_nonneg n)
      _ = (n : ℝ) * blockDesignRisk n 2 (kStar 2 ε) ε := by
          rw [unbiasedOptimalPUT_two hn_pos hε]
      _ = blockDesignRisk 1 2 (kStar 2 ε) ε :=
          mul_blockDesignRisk_eq_one hn_pos 2 (kStar 2 ε) ε
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- At $v = 2$, the normalized minimax risk `(n : ℝ) * noSharedOptimalPUT n 2 ε` over all (possibly
biased) no-shared-randomness $\varepsilon$-LDP schemes converges to
`blockDesignRisk 1 2 (kStar 2 ε) ε` as $n \to \infty$. -/
theorem tendsto_mul_noSharedOptimalPUT_two {ε : ℝ} (hε : 0 < ε) :
    Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) * noSharedOptimalPUT n 2 ε) Filter.atTop
      (nhds (blockDesignRisk 1 2 (kStar 2 ε) ε)) := by
  simp_rw [← optimalPUT_eq_noSharedOptimalPUT]
  exact tendsto_mul_optimalPUT_two hε

end AsymptoticLowerBound


end Papers.arxiv_2307_03962
