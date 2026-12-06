module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinpeng Li, Miao Yu, Shiyi Zheng, "On the
   calculation of upper variance under multiple probabilities", arXiv:2311.12413,
   https://arxiv.org/abs/2311.12413. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_12413.Algorithm

/-!
# Exact Closed-Form Solution of Convex Quadratic Programming

This module formalizes Section 4 ("Application: Quadratic programming") of Li, Yu, and Zheng
(`arXiv:2311.12413`): Proposition 4.1 (`variance.tex:422`), Theorem 4.2, and Remark 4.3.

## Main declarations

* `Papers.«arxiv-2311.12413».qpObjective`: the quadratic objective
  `λ ↦ λᵀ κ - (λᵀ μ)^2` on the standard simplex `Convexity.StdSimplex ℝ (Fin K)`.
* `Papers.«arxiv-2311.12413».upperVariance_eq_sSup_qpObjective`: Proposition 4.1
  (`variance.tex:422-435`), expressing `V̄(X)` as the maximum of `λᵀ κ - (λᵀ μ)^2` over `Δ^K`.
* `Papers.«arxiv-2311.12413».qpObjective_sSup_eq_closedForm`,
  `Papers.«arxiv-2311.12413».exists_qpObjective_maximizer`, and
  `Papers.«arxiv-2311.12413».qpObjective_exact_solution`: Theorem 4.2 (`variance.tex:442-480`),
  computing the exact maximum value and constructing an explicit optimal simplex weight vector
  `λ* ∈ Δ^K` supported on at most two coordinates (`i₀` or `{i₀, j₀}`).
* `Papers.«arxiv-2311.12413».exists_gaussian_realization_of_pos_variance`: Remark 4.3
  (`variance.tex:481-483`), realizing any `(μ, κ)` with `κ_i - μ_i^2 > 0` via Gaussian laws
  `P_i = N(μ_i, κ_i - μ_i^2)`.

## Source correspondence

Reference: `variance.tex` (`arXiv:2311.12413`, Section 4).

* Proposition 4.1 (`variance.tex:422-435`): `variance_simplexMixture_eq_qpObjective`,
  `upperVariance_eq_sSup_qpObjective`.
* Theorem 4.2 (`variance.tex:442-480`): `qpObjective_sSup_eq_closedForm`,
  `exists_qpObjective_maximizer`, `qpObjective_exact_solution`.
* Remark 4.3 (`variance.tex:481-483`): `exists_gaussian_realization_of_pos_variance`.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter Finset
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2311_12413

section QuadraticProgramming

/-- Quadratic objective `λ ↦ λᵀ κ - (λᵀ μ)^2` over the standard simplex
`Convexity.StdSimplex ℝ (Fin K)` (`variance.tex:424, 445`). -/
@[expose, nolint defsWithUnderscore]
def qpObjective {K : ℕ} (μ κ : Fin K → ℝ) (w : Convexity.StdSimplex ℝ (Fin K)) : ℝ :=
  (∑ i : Fin K, w.weights i * κ i) - (∑ i : Fin K, w.weights i * μ i) ^ 2

theorem qpObjective_def {K : ℕ} (μ κ : Fin K → ℝ) (w : Convexity.StdSimplex ℝ (Fin K)) :
    qpObjective μ κ w =
      (∑ i : Fin K, w.weights i * κ i) - (∑ i : Fin K, w.weights i * μ i) ^ 2 := by rfl

private theorem qpObjective_shift_right {K : ℕ} (μ κ : Fin K → ℝ) (c : ℝ)
    (w : Convexity.StdSimplex ℝ (Fin K)) :
    qpObjective μ (fun i ↦ κ i + c) w = qpObjective μ κ w + c := by
  dsimp only [qpObjective]
  have hsum : (∑ i : Fin K, w.weights i * (κ i + c)) =
      (∑ i : Fin K, w.weights i * κ i) + c := by
    simp_rw [mul_add]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, stdSimplex_weights_sum_eq_one w, one_mul]
  rw [hsum]
  ring

private theorem finset_sup'_add_const {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (f : ι → ℝ) (c : ℝ) :
    s.sup' hs (fun i ↦ f i + c) = s.sup' hs f + c := by
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le _ _ fun i hi ↦ ?_
    exact add_le_add_left (Finset.le_sup' f hi) c
  · rw [le_sub_iff_add_le.symm]
    refine Finset.sup'_le _ _ fun i hi ↦ ?_
    linarith [Finset.le_sup' (fun j ↦ f j + c) hi]

private theorem closedFormUpperVariance_shift_right {K : ℕ} [NeZero K]
    (μ κ : Fin K → ℝ) (c : ℝ) :
    closedFormUpperVariance μ (fun i ↦ κ i + c) = closedFormUpperVariance μ κ + c := by
  rw [closedFormUpperVariance_def, closedFormUpperVariance_def]
  have hsingle : Finset.univ.sup' Finset.univ_nonempty (fun i ↦ (κ i + c) - μ i ^ 2) =
      Finset.univ.sup' Finset.univ_nonempty (fun i ↦ κ i - μ i ^ 2) + c := by
    have hfun : (fun i : Fin K ↦ (κ i + c) - μ i ^ 2) =
        (fun i : Fin K ↦ (κ i - μ i ^ 2) + c) := by
      ext i; ring
    rw [hfun]
    exact finset_sup'_add_const Finset.univ Finset.univ_nonempty (fun i ↦ κ i - μ i ^ 2) c
  rw [hsingle]
  dsimp only
  split_ifs with hp
  · have hpair : ∀ p : Fin K × Fin K,
        parabolaObj (μ p.1) (κ p.1 + c)
          (pairMidpoint (μ p.1) (μ p.2) (κ p.1 + c) (κ p.2 + c)) =
        parabolaObj (μ p.1) (κ p.1)
          (pairMidpoint (μ p.1) (μ p.2) (κ p.1) (κ p.2)) + c := by
      intro p
      have hmid : pairMidpoint (μ p.1) (μ p.2) (κ p.1 + c) (κ p.2 + c) =
          pairMidpoint (μ p.1) (μ p.2) (κ p.1) (κ p.2) := by
        by_cases hlt : μ p.1 < μ p.2
        · rw [pairMidpoint_of_lt hlt, pairMidpoint_of_lt hlt]
          have hdiff : (κ p.2 + c) - (κ p.1 + c) = κ p.2 - κ p.1 := by ring
          rw [hdiff]
        · rw [pairMidpoint_of_not_lt hlt, pairMidpoint_of_not_lt hlt]
      rw [hmid, parabolaObj_def, parabolaObj_def]
      ring
    simp_rw [hpair]
    rw [finset_sup'_add_const _ hp
      (fun p : Fin K × Fin K ↦
        parabolaObj (μ p.1) (κ p.1) (pairMidpoint (μ p.1) (μ p.2) (κ p.1) (κ p.2))) c,
      max_add_add_right]
  · rfl

private theorem bddAbove_range_qpObjective {K : ℕ} [NeZero K] (μ κ : Fin K → ℝ) :
    BddAbove (Set.range (qpObjective μ κ)) := by
  refine ⟨Finset.univ.sup' Finset.univ_nonempty κ, ?_⟩
  rintro _ ⟨w, rfl⟩
  dsimp only [qpObjective]
  have h1 : ∑ i : Fin K, w.weights i * κ i ≤ Finset.univ.sup' Finset.univ_nonempty κ := by
    calc
      ∑ i : Fin K, w.weights i * κ i
        ≤ ∑ i : Fin K, w.weights i * Finset.univ.sup' Finset.univ_nonempty κ := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          exact mul_le_mul_of_nonneg_left
            (Finset.le_sup' κ (Finset.mem_univ i)) (stdSimplex_weights_nonneg w i)
      _ = (∑ i : Fin K, w.weights i) * Finset.univ.sup' Finset.univ_nonempty κ := by
          rw [Finset.sum_mul]
      _ = Finset.univ.sup' Finset.univ_nonempty κ := by
          rw [stdSimplex_weights_sum_eq_one w, one_mul]
  linarith [sq_nonneg (∑ i : Fin K, w.weights i * μ i)]

private theorem range_qpObjective_nonempty {K : ℕ} [NeZero K] (μ κ : Fin K → ℝ) :
    (Set.range (qpObjective μ κ)).Nonempty := by
  obtain ⟨w, _⟩ := Convexity.StdSimplex.mem_range_toFun_comp_weights_iff.mpr
    ⟨fun i : Fin K ↦ by change 0 ≤ if i = 0 then (1 : ℝ) else 0; split_ifs <;> norm_num,
      by change (∑ i : Fin K, if i = 0 then (1 : ℝ) else 0) = 1; simp⟩
  exact ⟨qpObjective μ κ w, w, rfl⟩

/-- Variance of `X` under the simplex mixture `P_λ = ∑ i, λ_i P_i` (`variance.tex:433`). -/
theorem variance_simplexMixture_eq_qpObjective {Ω : Type*} [MeasurableSpace Ω] {K : ℕ}
    (P : Fin K → Measure Ω) (hprob : ∀ i, IsProbabilityMeasure (P i))
    {X : Ω → ℝ} (hX : ∀ i, MemLp X 2 (P i)) (w : Convexity.StdSimplex ℝ (Fin K)) :
    Var[X; simplexMixture P w] =
      qpObjective (fun i ↦ ∫ ω, X ω ∂(P i)) (fun i ↦ ∫ ω, X ω ^ 2 ∂(P i)) w := by
  have hprob_w : IsProbabilityMeasure (simplexMixture P w) :=
    isProbabilityMeasure_simplexMixture hprob w
  have hX_w : MemLp X 2 (simplexMixture P w) := by
    rw [simplexMixture_eq_nnreal_sum]
    exact memLp_two_finset_nnreal_smul Finset.univ
      (fun i ↦ Real.toNNReal (w.weights i)) P X (fun i _ ↦ hX i)
  have h0 := integral_sub_sq_eq_variance_add hX_w 0
  have hq := integral_sub_sq_eq_quadratic hX_w 0
  simp only [sub_zero, zero_pow two_ne_zero, mul_zero, zero_add] at h0 hq
  have hint1 : ∫ ω, X ω ∂(simplexMixture P w) =
      ∑ i : Fin K, w.weights i * ∫ ω, X ω ∂(P i) :=
    integral_simplexMixture (fun i ↦ (hX i).integrable one_le_two) w
  have hint2 : ∫ ω, X ω ^ 2 ∂(simplexMixture P w) =
      ∑ i : Fin K, w.weights i * ∫ ω, X ω ^ 2 ∂(P i) := by
    have hsq_int : ∀ i, Integrable (fun ω ↦ X ω ^ 2) (P i) := fun i ↦
      (memLp_two_iff_integrable_sq_norm (hX i).aestronglyMeasurable).mp (hX i) |>.congr
        (Filter.Eventually.of_forall fun ω ↦ by simp [Real.norm_eq_abs, sq_abs])
    exact integral_simplexMixture hsq_int w
  dsimp only [qpObjective]
  rw [← hint1, ← hint2]
  linarith

/-- **Proposition 4.1 (`variance.tex:422-435`)**: for `𝒫 = {P_1, ..., P_K}`,
`V̄(X) = max_{λ ∈ Δ^K} (λᵀ κ - (λᵀ μ)^2)` where `μ_i = E_{P_i}[X]` and `κ_i = E_{P_i}[X^2]`. -/
theorem upperVariance_eq_sSup_qpObjective {Ω : Type*} [MeasurableSpace Ω] {K : ℕ} [NeZero K]
    (P : Fin K → Measure Ω) (hprob : ∀ i, IsProbabilityMeasure (P i))
    {X : Ω → ℝ} (hX : ∀ i, MemLp X 2 (P i)) :
    upperVariance (Set.range P) X =
      sSup (Set.range (qpObjective (fun i ↦ ∫ ω, X ω ∂(P i))
        (fun i ↦ ∫ ω, X ω ^ 2 ∂(P i)))) := by
  have hPset_ne : (Set.range P).Nonempty := ⟨P 0, 0, rfl⟩
  have hprob_set : ∀ Q ∈ Set.range P, IsProbabilityMeasure Q := by
    rintro _ ⟨i, rfl⟩; exact hprob i
  have hX_set : HasFiniteUpperSecondMoment (Set.range P) X :=
    (hasFiniteUpperSecondMoment_range_iff P X).mpr hX
  rw [upperVariance_eq_sSup_measureConvexHull hPset_ne hprob_set hX_set]
  congr 1
  ext v
  simp only [Set.mem_image, Set.mem_range]
  refine ⟨?_, ?_⟩
  · rintro ⟨Q, hQ, rfl⟩
    obtain ⟨w, rfl⟩ := (mem_measureConvexHull_range_iff P Q).mp hQ
    exact ⟨w, (variance_simplexMixture_eq_qpObjective P hprob hX w).symm⟩
  · rintro ⟨w, rfl⟩
    refine ⟨simplexMixture P w, (mem_measureConvexHull_range_iff P _).mpr ⟨w, rfl⟩, ?_⟩
    exact variance_simplexMixture_eq_qpObjective P hprob hX w

/-- **Remark 4.3 (`variance.tex:481-483`)**: whenever `κ_i - μ_i^2 > 0` for all `1 ≤ i ≤ K`,
the Gaussian distributions `P_i = N(μ_i, κ_i - μ_i^2)` on `ℝ` realize `E_{P_i}[X] = μ_i`,
`E_{P_i}[X^2] = κ_i`, and `V̄(X) = max_{λ ∈ Δ^K} (λᵀ κ - (λᵀ μ)^2)`. -/
theorem exists_gaussian_realization_of_pos_variance {K : ℕ} [NeZero K]
    (μ κ : Fin K → ℝ) (hpos : ∀ i, 0 < κ i - μ i ^ 2) :
    ∃ P : Fin K → Measure ℝ,
      (∀ i, IsProbabilityMeasure (P i)) ∧
      (∀ i, MemLp (id : ℝ → ℝ) 2 (P i)) ∧
      (∀ i, ∫ x : ℝ, x ∂(P i) = μ i) ∧
      (∀ i, ∫ x : ℝ, x ^ 2 ∂(P i) = κ i) ∧
      upperVariance (Set.range P) id = sSup (Set.range (qpObjective μ κ)) := by
  let v : Fin K → ℝ≥0 := fun i ↦ ⟨κ i - μ i ^ 2, le_of_lt (hpos i)⟩
  let P : Fin K → Measure ℝ := fun i ↦ gaussianReal (μ i) (v i)
  have hprob : ∀ i, IsProbabilityMeasure (P i) := fun i ↦
    instIsProbabilityMeasureGaussianReal (μ i) (v i)
  have hX : ∀ i, MemLp (id : ℝ → ℝ) 2 (P i) := fun i ↦
    memLp_id_gaussianReal (μ := μ i) (v := v i) 2
  have hm : ∀ i, ∫ x : ℝ, x ∂(P i) = μ i := fun i ↦ integral_id_gaussianReal
  have hk : ∀ i, ∫ x : ℝ, x ^ 2 ∂(P i) = κ i := by
    intro i
    have h0 := integral_sub_sq_eq_variance_add (hX i) 0
    simp only [id_eq, sub_zero] at h0
    have hvar : Var[(id : ℝ → ℝ); P i] = κ i - μ i ^ 2 := by
      change Var[fun x : ℝ ↦ x; gaussianReal (μ i) (v i)] = κ i - μ i ^ 2
      exact variance_fun_id_gaussianReal
    rw [hm i, hvar] at h0
    linarith
  refine ⟨P, hprob, hX, hm, hk, ?_⟩
  have hprop := upperVariance_eq_sSup_qpObjective P hprob hX
  have hm_fun : (fun i ↦ ∫ x : ℝ, (id : ℝ → ℝ) x ∂(P i)) = μ := funext hm
  have hk_fun : (fun i ↦ ∫ x : ℝ, (id : ℝ → ℝ) x ^ 2 ∂(P i)) = κ := funext hk
  rw [hm_fun, hk_fun] at hprop
  exact hprop

/-- **Theorem 4.2, Value Formula (`variance.tex:442-456`)**: for `μ_1 ≤ μ_2 ≤ ⋯ ≤ μ_K` and
arbitrary `κ ∈ ℝ^K`,
`max_{λ ∈ Δ^K} (λᵀ κ - (λᵀ μ)^2) = max { max_i (κ_i - μ_i^2), max_{i < j} h_{ij}(μ_{ij}) }`. -/
theorem qpObjective_sSup_eq_closedForm {K : ℕ} [NeZero K]
    (μ κ : Fin K → ℝ) (hmono : Monotone μ) :
    sSup (Set.range (qpObjective μ κ)) = closedFormUpperVariance μ κ := by
  let C : ℝ := closedFormLowerVariance μ κ
  by_cases hC : 0 < C
  · have hpos : ∀ i : Fin K, 0 < κ i - μ i ^ 2 := fun i ↦
      lt_of_lt_of_le hC (Finset.inf'_le _ (Finset.mem_univ i))
    obtain ⟨P, hprob, hX, hm, hk, hqp⟩ := exists_gaussian_realization_of_pos_variance μ κ hpos
    have hm_fun : (fun i ↦ ∫ x : ℝ, (id : ℝ → ℝ) x ∂(P i)) = μ := funext hm
    have hk_fun : (fun i ↦ ∫ x : ℝ, (id : ℝ → ℝ) x ^ 2 ∂(P i)) = κ := funext hk
    have hmono_P : Monotone (fun i ↦ ∫ x : ℝ, (id : ℝ → ℝ) x ∂(P i)) := by
      rw [hm_fun]; exact hmono
    have hclosed := upperVariance_eq_closedForm P hprob hX hmono_P
    rw [hm_fun, hk_fun] at hclosed
    rw [← hqp, hclosed]
  · push Not at hC
    let c : ℝ := -C + 1
    let κ' : Fin K → ℝ := fun i ↦ κ i + c
    have hpos' : ∀ i : Fin K, 0 < κ' i - μ i ^ 2 := by
      intro i
      have hCi : C ≤ κ i - μ i ^ 2 := Finset.inf'_le _ (Finset.mem_univ i)
      dsimp only [κ', c]
      linarith
    obtain ⟨P, hprob, hX, hm, hk, hqp'⟩ := exists_gaussian_realization_of_pos_variance μ κ' hpos'
    have hm_fun : (fun i ↦ ∫ x : ℝ, (id : ℝ → ℝ) x ∂(P i)) = μ := funext hm
    have hk_fun : (fun i ↦ ∫ x : ℝ, (id : ℝ → ℝ) x ^ 2 ∂(P i)) = κ' := funext hk
    have hmono_P : Monotone (fun i ↦ ∫ x : ℝ, (id : ℝ → ℝ) x ∂(P i)) := by
      rw [hm_fun]; exact hmono
    have hclosed' := upperVariance_eq_closedForm P hprob hX hmono_P
    rw [hm_fun, hk_fun] at hclosed'
    have hshift_range : Set.range (qpObjective μ κ') =
        (OrderIso.addRight c) '' Set.range (qpObjective μ κ) := by
      ext y
      simp only [Set.mem_range, Set.mem_image, OrderIso.addRight_apply]
      refine ⟨?_, ?_⟩
      · rintro ⟨w, rfl⟩
        exact ⟨qpObjective μ κ w, ⟨w, rfl⟩, (qpObjective_shift_right μ κ c w).symm⟩
      · rintro ⟨_, ⟨w, rfl⟩, rfl⟩
        exact ⟨w, qpObjective_shift_right μ κ c w⟩
    have hsup_shift : sSup (Set.range (qpObjective μ κ')) =
        sSup (Set.range (qpObjective μ κ)) + c := by
      rw [hshift_range]
      exact ((OrderIso.addRight c).map_csSup'
        (range_qpObjective_nonempty μ κ) (bddAbove_range_qpObjective μ κ)).symm
    have hval' : sSup (Set.range (qpObjective μ κ')) = closedFormUpperVariance μ κ' := by
      rw [← hqp', hclosed']
    rw [hsup_shift, closedFormUpperVariance_shift_right μ κ c] at hval'
    linarith

/-- **Theorem 4.2, Explicit Optimal Solution (`variance.tex:458`)**: for `μ_1 ≤ μ_2 ≤ ⋯ ≤ μ_K`,
let `V = closedFormUpperVariance μ κ`.
1. If `V = κ_{i₀} - μ_{i₀}^2` for some `i₀`, the vertex `λ* = e_{i₀}` attains `V`.
2. Otherwise, there exists `i₀ < j₀` with `V = h_{i₀ j₀}(μ_{i₀ j₀})`, and the two-point simplex
   vector `λ_{i₀}* = μ_{j₀}/(μ_{j₀} - μ_{i₀}) + (κ_{i₀} - κ_{j₀})/(2(μ_{i₀} - μ_{j₀})^2)`,
   `λ_{j₀}* = 1 - λ_{i₀}*`, `λ_j* = 0` (`j ≠ i₀, j₀`) lies in `Δ^K` and attains `V`. -/
theorem exists_qpObjective_maximizer {K : ℕ} [NeZero K]
    (μ κ : Fin K → ℝ) (hmono : Monotone μ) :
    let V : ℝ := closedFormUpperVariance μ κ
    (∀ i₀ : Fin K, V = κ i₀ - μ i₀ ^ 2 →
      ∃ w : Convexity.StdSimplex ℝ (Fin K),
        w.weights i₀ = 1 ∧ (∀ j : Fin K, j ≠ i₀ → w.weights j = 0) ∧
        qpObjective μ κ w = V) ∧
    ((¬ ∃ i₀ : Fin K, V = κ i₀ - μ i₀ ^ 2) →
      ∃ i₀ j₀ : Fin K, i₀ < j₀ ∧
        V = parabolaObj (μ i₀) (κ i₀) (pairMidpoint (μ i₀) (μ j₀) (κ i₀) (κ j₀)) ∧
        let lam0 : ℝ :=
          μ j₀ / (μ j₀ - μ i₀) + (κ i₀ - κ j₀) / (2 * (μ i₀ - μ j₀) ^ 2)
        ∃ w : Convexity.StdSimplex ℝ (Fin K),
          w.weights i₀ = lam0 ∧
          w.weights j₀ = 1 - lam0 ∧
          (∀ j : Fin K, j ≠ i₀ → j ≠ j₀ → w.weights j = 0) ∧
          qpObjective μ κ w = V) := by
  intro V
  refine ⟨?_, ?_⟩
  · intro i₀ hVi₀
    let wfun : Fin K → ℝ := fun j ↦ if j = i₀ then 1 else 0
    have hw_nonneg : ∀ j, 0 ≤ wfun j := fun j ↦ by
      dsimp only [wfun]; split_ifs <;> norm_num
    have hw_sum : ∑ j : Fin K, wfun j = 1 := by
      simp [wfun]
    obtain ⟨w, hw⟩ := Convexity.StdSimplex.mem_range_toFun_comp_weights_iff.mpr ⟨hw_nonneg, hw_sum⟩
    have hw_apply : ∀ j, w.weights j = wfun j := congr_fun hw
    refine ⟨w, ?_, ?_, ?_⟩
    · simp [hw_apply, wfun]
    · intro j hj
      simp [hw_apply, wfun, hj]
    · dsimp only [qpObjective]
      simp [hw_apply, wfun, hVi₀]
  · intro hno_single
    let singleMax : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i ↦ κ i - μ i ^ 2)
    let pairs := (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin K × Fin K ↦ p.1 < p.2)
    have hp : pairs.Nonempty := by
      by_contra hnp
      have hV_single : V = singleMax := by
        dsimp only [V]
        rw [closedFormUpperVariance_def]
        exact dite_eq_right hnp
      obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
        (fun i : Fin K ↦ κ i - μ i ^ 2)
      exact hno_single ⟨i₀, hV_single.trans hi₀⟩
    have hV_pair : V = pairs.sup' hp (fun p ↦
        parabolaObj (μ p.1) (κ p.1) (pairMidpoint (μ p.1) (μ p.2) (κ p.1) (κ p.2))) := by
      have hV_eq : V = max singleMax (pairs.sup' hp (fun p ↦
          parabolaObj (μ p.1) (κ p.1) (pairMidpoint (μ p.1) (μ p.2) (κ p.1) (κ p.2)))) := by
        dsimp only [V]
        rw [closedFormUpperVariance_def]
        exact dite_eq_left hp
      rcases max_cases singleMax (pairs.sup' hp (fun p ↦
          parabolaObj (μ p.1) (κ p.1) (pairMidpoint (μ p.1) (μ p.2) (κ p.1) (κ p.2)))) with
        ⟨hmax, _⟩ | ⟨hmax, _⟩
      · exfalso
        obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
          (fun i : Fin K ↦ κ i - μ i ^ 2)
        exact hno_single ⟨i₀, (hV_eq.trans hmax).trans hi₀⟩
      · exact hV_eq.trans hmax
    obtain ⟨⟨i₀, j₀⟩, hp_mem, hp_eq⟩ := Finset.exists_mem_eq_sup' hp (fun p ↦
      parabolaObj (μ p.1) (κ p.1) (pairMidpoint (μ p.1) (μ p.2) (κ p.1) (κ p.2)))
    have hij : i₀ < j₀ := (Finset.mem_filter.mp hp_mem).2
    have hV_ij : V = parabolaObj (μ i₀) (κ i₀) (pairMidpoint (μ i₀) (μ j₀) (κ i₀) (κ j₀)) :=
      hV_pair.trans hp_eq
    have hmu_le : μ i₀ ≤ μ j₀ := hmono hij.le
    have hmu_lt : μ i₀ < μ j₀ := by
      refine lt_of_le_of_ne hmu_le fun heq ↦ hno_single ⟨i₀, ?_⟩
      have hmid : pairMidpoint (μ i₀) (μ j₀) (κ i₀) (κ j₀) = μ i₀ := by
        rw [pairMidpoint_of_not_lt (by linarith)]
      rw [hV_ij, hmid, parabolaObj_vertex]
    let xStar : ℝ := (κ j₀ - κ i₀) / (2 * (μ j₀ - μ i₀))
    have hxStar_ge : μ i₀ ≤ xStar := by
      by_contra hlt_low
      push Not at hlt_low
      have hmid : pairMidpoint (μ i₀) (μ j₀) (κ i₀) (κ j₀) = μ i₀ := by
        rw [pairMidpoint_of_lt hmu_lt]
        have hmax : max (μ i₀) xStar = μ i₀ := max_eq_left hlt_low.le
        change min (max (μ i₀) xStar) (μ j₀) = μ i₀
        rw [hmax, min_eq_left hmu_le]
      exact hno_single ⟨i₀, by rw [hV_ij, hmid, parabolaObj_vertex]⟩
    have hxStar_le : xStar ≤ μ j₀ := by
      by_contra hgt_high
      push Not at hgt_high
      have hmid : pairMidpoint (μ i₀) (μ j₀) (κ i₀) (κ j₀) = μ j₀ := by
        rw [pairMidpoint_of_lt hmu_lt]
        have hmax : max (μ i₀) xStar = xStar := max_eq_right (hmu_le.trans hgt_high.le)
        change min (max (μ i₀) xStar) (μ j₀) = μ j₀
        rw [hmax, min_eq_right hgt_high.le]
      have hdiff : 0 < μ j₀ - μ i₀ := sub_pos.mpr hmu_lt
      have hmul : μ j₀ * (2 * (μ j₀ - μ i₀)) < κ j₀ - κ i₀ :=
        (lt_div_iff₀ (by linarith)).mp hgt_high
      have hpar_le : parabolaObj (μ i₀) (κ i₀) (μ j₀) ≤ κ j₀ - μ j₀ ^ 2 := by
        rw [parabolaObj_def]
        nlinarith
      have hsingle_le : κ j₀ - μ j₀ ^ 2 ≤ V := by
        have hle1 : κ j₀ - μ j₀ ^ 2 ≤ singleMax :=
          Finset.le_sup' (fun i : Fin K ↦ κ i - μ i ^ 2) (Finset.mem_univ j₀)
        have hle2 : singleMax ≤ V := by
          dsimp only [V]
          rw [closedFormUpperVariance_def, dite_eq_left hp]
          exact le_max_left _ _
        exact hle1.trans hle2
      exact hno_single ⟨j₀, le_antisymm (by rw [hV_ij, hmid]; exact hpar_le) hsingle_le⟩
    refine ⟨i₀, j₀, hij, hV_ij, ?_⟩
    intro lam0
    have hdiff_ne : μ j₀ - μ i₀ ≠ 0 := sub_ne_zero.mpr (ne_of_gt hmu_lt)
    have hdiff_ne' : μ i₀ - μ j₀ ≠ 0 := sub_ne_zero.mpr (ne_of_lt hmu_lt)
    have hdiff_pos : 0 < μ j₀ - μ i₀ := sub_pos.mpr hmu_lt
    have hlam0_eq : lam0 = (μ j₀ - xStar) / (μ j₀ - μ i₀) := by
      dsimp only [lam0, xStar]
      field_simp [hdiff_ne, hdiff_ne']
      ring
    have hlam1_eq : 1 - lam0 = (xStar - μ i₀) / (μ j₀ - μ i₀) := by
      rw [hlam0_eq]
      field_simp [hdiff_ne]
      ring
    have hlam0_nonneg : 0 ≤ lam0 := by
      rw [hlam0_eq]
      exact div_nonneg (sub_nonneg.mpr hxStar_le) hdiff_pos.le
    have hlam1_nonneg : 0 ≤ 1 - lam0 := by
      rw [hlam1_eq]
      exact div_nonneg (sub_nonneg.mpr hxStar_ge) hdiff_pos.le
    let wfun : Fin K → ℝ := fun j ↦ if j = i₀ then lam0 else if j = j₀ then 1 - lam0 else 0
    have hw_nonneg : ∀ j, 0 ≤ wfun j := fun j ↦ by
      dsimp only [wfun]
      split_ifs
      · exact hlam0_nonneg
      · exact hlam1_nonneg
      · exact le_rfl
    have hne_ij : i₀ ≠ j₀ := ne_of_lt hij
    have hsplit : ∀ f : Fin K → ℝ,
        ∑ j : Fin K, wfun j * f j = lam0 * f i₀ + (1 - lam0) * f j₀ := by
      intro f
      rw [← Finset.add_sum_erase Finset.univ (fun j ↦ wfun j * f j) (Finset.mem_univ i₀)]
      have hj0_mem : j₀ ∈ Finset.univ.erase i₀ :=
        Finset.mem_erase.mpr ⟨hne_ij.symm, Finset.mem_univ j₀⟩
      rw [← Finset.add_sum_erase (Finset.univ.erase i₀) (fun j ↦ wfun j * f j) hj0_mem]
      have hrest : ∑ j ∈ (Finset.univ.erase i₀).erase j₀, wfun j * f j = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hji : j ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
        have hjj : j ≠ j₀ := (Finset.mem_erase.mp hj).1
        simp [wfun, hji, hjj]
      rw [hrest, add_zero]
      simp [wfun, hne_ij.symm]
    have hw_sum : ∑ j : Fin K, wfun j = 1 := by
      have h1 := hsplit (fun _ ↦ 1)
      simpa using h1
    obtain ⟨w, hw⟩ := Convexity.StdSimplex.mem_range_toFun_comp_weights_iff.mpr ⟨hw_nonneg, hw_sum⟩
    have hw_apply : ∀ j, w.weights j = wfun j := congr_fun hw
    have hsum_f : ∀ f : Fin K → ℝ,
        ∑ j : Fin K, w.weights j * f j = lam0 * f i₀ + (1 - lam0) * f j₀ := by
      intro f
      simp_rw [hw_apply]
      exact hsplit f
    have hmid_eq : pairMidpoint (μ i₀) (μ j₀) (κ i₀) (κ j₀) = xStar := by
      rw [pairMidpoint_of_lt hmu_lt]
      change min (max (μ i₀) xStar) (μ j₀) = xStar
      rw [max_eq_right hxStar_ge, min_eq_left hxStar_le]
    refine ⟨w, ?_, ?_, ?_, ?_⟩
    · simp [hw_apply, wfun]
    · simp [hw_apply, wfun, hne_ij.symm]
    · intro j hji hjj
      simp [hw_apply, wfun, hji, hjj]
    · dsimp only [qpObjective]
      rw [hsum_f κ, hsum_f μ, hV_ij, hmid_eq, parabolaObj_def]
      dsimp only [lam0, xStar]
      field_simp [hdiff_ne, hdiff_ne']
      ring

/-- **Theorem 4.2 (Full Statement, `variance.tex:442-461`)**: combines the closed-form optimal
value `V = max_{λ ∈ Δ^K} (λᵀ κ - (λᵀ μ)^2)` with the explicit one- or two-point simplex
maximizer `λ* ∈ Δ^K`. -/
theorem qpObjective_exact_solution {K : ℕ} [NeZero K]
    (μ κ : Fin K → ℝ) (hmono : Monotone μ) :
    let V : ℝ := closedFormUpperVariance μ κ
    sSup (Set.range (qpObjective μ κ)) = V ∧
    (∀ i₀ : Fin K, V = κ i₀ - μ i₀ ^ 2 →
      ∃ w : Convexity.StdSimplex ℝ (Fin K),
        w.weights i₀ = 1 ∧ (∀ j : Fin K, j ≠ i₀ → w.weights j = 0) ∧
        qpObjective μ κ w = V) ∧
    ((¬ ∃ i₀ : Fin K, V = κ i₀ - μ i₀ ^ 2) →
      ∃ i₀ j₀ : Fin K, i₀ < j₀ ∧
        V = parabolaObj (μ i₀) (κ i₀) (pairMidpoint (μ i₀) (μ j₀) (κ i₀) (κ j₀)) ∧
        let lam0 : ℝ :=
          μ j₀ / (μ j₀ - μ i₀) + (κ i₀ - κ j₀) / (2 * (μ i₀ - μ j₀) ^ 2)
        ∃ w : Convexity.StdSimplex ℝ (Fin K),
          w.weights i₀ = lam0 ∧
          w.weights j₀ = 1 - lam0 ∧
          (∀ j : Fin K, j ≠ i₀ → j ≠ j₀ → w.weights j = 0) ∧
          qpObjective μ κ w = V) :=
  ⟨qpObjective_sSup_eq_closedForm μ κ hmono,
    (exists_qpObjective_maximizer μ κ hmono).1,
    (exists_qpObjective_maximizer μ κ hmono).2⟩

end QuadraticProgramming

end Papers.arxiv_2311_12413
