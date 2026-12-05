module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin-Martin Aigner, Andreas Bärmann,
   Kristin Braun, Frauke Liers, Sebastian Pokutta, Oskar Schneider, Kartikey Sharma, Sebastian
   Tschuppik, "Data-driven Distributionally Robust Optimization over Time", arXiv:2304.05377v1,
   https://arxiv.org/abs/2304.05377. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_05377.OnlineRegret
public import Papers.arxiv_2304_05377.PathLengths
public import Papers.arxiv_2304_05377.PathLengthsL2
public import Papers.arxiv_2304_05377.PathLengthsKernel

public import Papers.arxiv_2304_05377.Convergence

/-!
# Instantiated Dynamic Regret Bounds and Convergence across Ambiguity Sets

This module instantiates the general online robust optimization regret theorems of
`OnlineRegret.lean` (`Th:Regret_bound`, `Th:Regret_bound3`, `thm:regret_conv`) with the explicit
quadratic and linear path-length bounds formalized in `PathLengths.lean`, `PathLengthsL2.lean`, and
`PathLengthsKernel.lean` (`lemma:all_path_lengths`, `thm:path_length_bounds`), yielding end-to-end
regret bounds and asymptotic convergence for all three data-driven ambiguity-set families in Aigner
et al. (*Data-driven Distributionally Robust Optimization over Time*, `arXiv:2304.05377v1`,
Sections 2.4 and 3.1–3.2):

1. **$\ell_2$-norm ambiguity sets**: `th_regret_bound_l2`, `th_regret_bound3_l2`,
   `thm_regret_conv_l2`, and `exists_thm_regret_conv_l2` (unconditional existence of online robust
   rollout sequences achieving zero asymptotic regret with probability at least `1 - δ`).
2. **Kernel-based ambiguity sets**: `th_regret_bound_kernel`, `th_regret_bound3_kernel`,
   `thm_regret_conv_kernel`, and `exists_thm_regret_conv_kernel` (under the repaired
   `1 / √hM.isHermitian.minEigenvalue` path-length bounds).
3. **Confidence-interval ambiguity sets (general per-round containment)**: `th_regret_bound_ci`,
   `th_regret_bound3_ci`, `thm_regret_conv_ci`, and `exists_thm_regret_conv_ci`.
4. **Empirical confidence-interval ambiguity sets (`ciAmbiguitySetSeq`, zero containment binders)**:
   unconditional path-length bounds (`lemma_shrinking_difference_ci_seq`,
   `lemma_all_path_lengths_ci_seq`, `thm_path_length_bounds_ci_seq`,
   `thm_path_length_bounds_ci_seq_infinite`), unconditional dynamic regret bounds and convergence
   (`th_regret_bound_ci_seq`, `th_regret_bound3_ci_seq`, `thm_regret_conv_ci_seq`,
   `exists_thm_regret_conv_ci_seq`), and unconditional almost-sure convergence on i.i.d. streams
   (`lem_conv_of_distr_ci_seq`, `thm_asymp_consis_ci_seq`, `thm_asymp_consis_shift_ci_seq`,
   `thm_soln_conv_ci_seq`, `thm_soln_conv_shift_ci_seq`).

## Main declarations

- `Papers.«arxiv-2304.05377».th_regret_bound_l2`,
  `Papers.«arxiv-2304.05377».th_regret_bound3_l2`,
  `Papers.«arxiv-2304.05377».thm_regret_conv_l2`,
  `Papers.«arxiv-2304.05377».exists_thm_regret_conv_l2`
- `Papers.«arxiv-2304.05377».th_regret_bound_kernel`,
  `Papers.«arxiv-2304.05377».th_regret_bound3_kernel`,
  `Papers.«arxiv-2304.05377».thm_regret_conv_kernel`,
  `Papers.«arxiv-2304.05377».exists_thm_regret_conv_kernel`
- `Papers.«arxiv-2304.05377».th_regret_bound_ci`,
  `Papers.«arxiv-2304.05377».th_regret_bound3_ci`,
  `Papers.«arxiv-2304.05377».thm_regret_conv_ci`,
  `Papers.«arxiv-2304.05377».exists_thm_regret_conv_ci`
- `Papers.«arxiv-2304.05377».lemma_shrinking_difference_ci_seq`,
  `Papers.«arxiv-2304.05377».lemma_all_path_lengths_ci_seq`,
  `Papers.«arxiv-2304.05377».thm_path_length_bounds_ci_seq`,
  `Papers.«arxiv-2304.05377».thm_path_length_bounds_ci_seq_infinite`,
  `Papers.«arxiv-2304.05377».th_regret_bound_ci_seq`,
  `Papers.«arxiv-2304.05377».th_regret_bound3_ci_seq`,
  `Papers.«arxiv-2304.05377».thm_regret_conv_ci_seq`,
  `Papers.«arxiv-2304.05377».exists_thm_regret_conv_ci_seq`,
  `Papers.«arxiv-2304.05377».lem_conv_of_distr_ci_seq`,
  `Papers.«arxiv-2304.05377».thm_asymp_consis_ci_seq`,
  `Papers.«arxiv-2304.05377».thm_asymp_consis_shift_ci_seq`,
  `Papers.«arxiv-2304.05377».thm_soln_conv_ci_seq`,
  `Papers.«arxiv-2304.05377».thm_soln_conv_shift_ci_seq`

## Source correspondence

Anchored to `data_driven_dro_v2.tex` Section 2.4,
`dro_via_online_learning.tex` Sections 3.1–3.2 (`Th:Regret_bound`, `thm:regret_conv`,
`lemma:all_path_lengths`), and `extension.tex` Appendices A.1–A.2 (`lem:conv_of_distr`,
`thm:asymp_consis`, `thm:soln_conv`, `Th:Regret_bound3`, `thm:path_length_bounds`), all proved
under standard Lean axioms:

- $\ell_2$-norm regret and convergence: `th_regret_bound_l2`, `th_regret_bound3_l2`,
  `thm_regret_conv_l2`, `exists_thm_regret_conv_l2`.
- Kernel-based regret and convergence (repaired $\sqrt{\lambda}$ scaling): `th_regret_bound_kernel`,
  `th_regret_bound3_kernel`, `thm_regret_conv_kernel`, `exists_thm_regret_conv_kernel`.
- Confidence-interval regret and convergence (repaired $\sqrt{6\delta}$ scaling):
  `th_regret_bound_ci`, `th_regret_bound3_ci`, `thm_regret_conv_ci`, `exists_thm_regret_conv_ci`,
  and empirical-sequence counterparts `*_ci_seq`.

## Formalization notes

Inherits the repaired $\sqrt{6\delta}$ (Note 1) and $\sqrt{\lambda}$ (Note 2) constants in
`ciPathBound`/`ciLinearPathBound` and `kernelPathBound`/`kernelLinearPathBound`; see
`PathLengths.lean`, `PathLengthsKernel.lean`, and `README.md#formalization-notes`.
-/

public section

noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2304_05377

private lemma exists_regret_conv_of_bound {Ω χ S : Type*} [MeasurableSpace Ω]
    [TopologicalSpace χ] [Fintype S] {μ : Measure Ω} {f : χ → S → ℝ} {X : Set χ}
    (hX_ne : X.Nonempty) (hX_comp : IsCompact X)
    (hf_cont : ∀ s, ContinuousOn (fun x ↦ f x s) X) (P : ℕ → Ω → Set (S → ℝ))
    (hP_ne : ∀ ω t, (P t ω).Nonempty) (hP_comp : ∀ ω t, IsCompact (P t ω))
    (hP_conv : ∀ ω t, Convex ℝ (P t ω)) (hBound : ℕ → ℝ) (δ : ℝ)
    (hConv : ∀ {pT : ℕ → ℕ → Ω → EuclideanSpace ℝ S} {xT : ℕ → ℕ → Ω → χ}
        {G : ℝ} {η : ℕ → ℝ},
      0 < G → (∀ x' ∈ X, ∀ s, |f x' s| ≤ G) →
      (∀ T, 1 ≤ T →
        η T = Real.sqrt (2 * hBound T / (G ^ 2 * (T : ℝ) * (Fintype.card S : ℝ)))) →
      (∀ ω T, 1 ≤ T →
        IsOnlineRobustSeq f X (fun t ↦ P t ω) (η T) (fun t ↦ pT T t ω) (fun t ↦ xT T t ω)) →
      1 - δ ≤ μ.real {ω |
        Tendsto (fun T ↦ avgDynamicRegret f X (fun t ↦ P t ω) (fun t ↦ xT T t ω) T)
          atTop (𝓝 0)}) :
    ∃ (G : ℝ) (η : ℕ → ℝ) (pT : ℕ → ℕ → Ω → EuclideanSpace ℝ S) (xT : ℕ → ℕ → Ω → χ),
      0 < G ∧ (∀ x' ∈ X, ∀ s, |f x' s| ≤ G) ∧
      (∀ T, 1 ≤ T →
        η T = Real.sqrt (2 * hBound T / (G ^ 2 * (T : ℝ) * (Fintype.card S : ℝ)))) ∧
      (∀ ω T, 1 ≤ T →
        IsOnlineRobustSeq f X (fun t ↦ P t ω) (η T) (fun t ↦ pT T t ω) (fun t ↦ xT T t ω)) ∧
      1 - δ ≤ μ.real {ω |
        Tendsto (fun T ↦ avgDynamicRegret f X (fun t ↦ P t ω) (fun t ↦ xT T t ω) T)
          atTop (𝓝 0)} := by
  obtain ⟨G₀, hG₀, hf₀⟩ := exists_uniform_bound_of_isCompact hX_comp hf_cont
  let G : ℝ := G₀ + 1
  have hG : 0 < G := by linarith
  have hf : ∀ x' ∈ X, ∀ s, |f x' s| ≤ G := fun x' hx' s ↦ (hf₀ x' hx' s).trans (by linarith)
  let η : ℕ → ℝ := fun T ↦
    Real.sqrt (2 * hBound T / (G ^ 2 * (T : ℝ) * (Fintype.card S : ℝ)))
  have hEx : ∀ (ω : Ω) (T : ℕ), ∃ (p : ℕ → EuclideanSpace ℝ S) (x : ℕ → χ),
      IsOnlineRobustSeq f X (fun t ↦ P t ω) (η T) p x := fun ω T ↦
    exists_isOnlineRobustSeq_of_isCompact hX_ne hX_comp hf_cont
      (hP_ne ω) (hP_comp ω) (hP_conv ω) (η T)
  let pT : ℕ → ℕ → Ω → EuclideanSpace ℝ S := fun T t ω ↦ (hEx ω T).choose t
  let xT : ℕ → ℕ → Ω → χ := fun T t ω ↦ (hEx ω T).choose_spec.choose t
  have hSeq : ∀ ω T, 1 ≤ T →
      IsOnlineRobustSeq f X (fun t ↦ P t ω) (η T)
        (fun t ↦ pT T t ω) (fun t ↦ xT T t ω) := fun ω T _ ↦
    (hEx ω T).choose_spec.choose_spec
  exact ⟨G, η, pT, xT, hG, hf, fun _ _ ↦ rfl, hSeq, hConv hG hf (fun _ _ ↦ rfl) hSeq⟩

/-! ### 1. $\ell_2$-Norm Ambiguity Sets -/

section L2RegretBounds

/-- Instantiated quadratic dynamic regret bound for $\ell_2$-norm ambiguity sets
`l2AmbiguitySetSeq Xobs δ` using `l2PathBound S δ T`. -/
theorem th_regret_bound_l2 {Ω χ S : Type*} [MeasurableSpace Ω] [Fintype S] [Nonempty S]
    [DecidableEq S] {μ : Measure Ω} [IsProbabilityMeasure μ] {f : χ → S → ℝ} {X : Set χ}
    (Xobs : ℕ → Ω → S) {p : ℕ → Ω → EuclideanSpace ℝ S} {x : ℕ → Ω → χ}
    {T : ℕ} {G η δ : ℝ} (hT : 1 ≤ T) (hX_ne : X.Nonempty) (hG : 0 < G)
    (hf : ∀ x' ∈ X, ∀ s, |f x' s| ≤ G) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hη : η = Real.sqrt (2 * l2PathBound S δ T / (G ^ 2 * (T : ℝ) * (Fintype.card S : ℝ))))
    (hSeq : ∀ ω, IsOnlineRobustSeq f X (fun t ↦ l2AmbiguitySetSeq Xobs δ t ω) η
      (fun t ↦ p t ω) (fun t ↦ x t ω)) :
    1 - δ ≤ μ.real {ω | avgDynamicRegret f X (fun t ↦ l2AmbiguitySetSeq Xobs δ t ω)
      (fun t ↦ x t ω) T ≤
      G * Real.sqrt (2 * (Fintype.card S : ℝ) * l2PathBound S δ T / (T : ℝ)) +
        2 * G / (T : ℝ)} :=
  th_regret_bound hT hX_ne hG hf
    (fun ω t _ ↦ l2AmbiguitySetSeq_subset_probSimplex Xobs δ t ω)
    (fun ω t _ ↦ isCompact_l2AmbiguitySetSeq Xobs δ t ω)
    (fun ω t _ ↦ l2AmbiguitySetSeq_nonempty Xobs δ t ω)
    (l2PathBound_nonneg S hδ0 hδ1 hT) hη hSeq
    (lemma_all_path_lengths_l2 Xobs hδ0 hδ1 hT)

/-- Instantiated linear dynamic regret bound (`Th:Regret_bound3`) for $\ell_2$-norm ambiguity sets
`l2AmbiguitySetSeq Xobs δ` using `l2LinearPathBound S δ T`. -/
theorem th_regret_bound3_l2 {Ω χ S : Type*} [MeasurableSpace Ω] [Fintype S] [Nonempty S]
    [DecidableEq S] {μ : Measure Ω} [IsProbabilityMeasure μ] {f : χ → S → ℝ} {X : Set χ}
    (Xobs : ℕ → Ω → S) {p : ℕ → Ω → EuclideanSpace ℝ S} {x : ℕ → Ω → χ}
    {T : ℕ} {G η δ : ℝ} (hT : 1 ≤ T) (hX_ne : X.Nonempty) (hG : 0 < G)
    (hf : ∀ x' ∈ X, ∀ s, |f x' s| ≤ G) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hη : η = Real.sqrt ((3 + 2 * l2LinearPathBound S δ T) /
      ((T : ℝ) * G ^ 2 * (Fintype.card S : ℝ))))
    (hSeq : ∀ ω, IsOnlineRobustSeq f X (fun t ↦ l2AmbiguitySetSeq Xobs δ t ω) η
      (fun t ↦ p t ω) (fun t ↦ x t ω)) :
    1 - δ ≤ μ.real {ω | avgDynamicRegret f X (fun t ↦ l2AmbiguitySetSeq Xobs δ t ω)
      (fun t ↦ x t ω) T ≤
      G * Real.sqrt ((3 * (Fintype.card S : ℝ) +
        2 * (Fintype.card S : ℝ) * l2LinearPathBound S δ T) / (T : ℝ)) + 2 * G / (T : ℝ)} :=
  th_regret_bound3 hT hX_ne hG hf
    (fun ω t _ ↦ l2AmbiguitySetSeq_subset_probSimplex Xobs δ t ω)
    (fun ω t _ ↦ isCompact_l2AmbiguitySetSeq Xobs δ t ω)
    (fun ω t _ ↦ l2AmbiguitySetSeq_nonempty Xobs δ t ω)
    (l2LinearPathBound_nonneg S δ T) hη hSeq
    ((thm_path_length_bounds_l2 Xobs hδ0 hδ1 hT).trans (measureReal_mono fun _ hω ↦ hω.2))

/-- Convergence of dynamic regret (`thm:regret_conv`) for $\ell_2$-norm ambiguity sets
`l2AmbiguitySetSeq Xobs δ`. -/
theorem thm_regret_conv_l2 {Ω χ S : Type*} [MeasurableSpace Ω] [Fintype S] [Nonempty S]
    [DecidableEq S] {μ : Measure Ω} [IsProbabilityMeasure μ] {f : χ → S → ℝ} {X : Set χ}
    (Xobs : ℕ → Ω → S) {pT : ℕ → ℕ → Ω → EuclideanSpace ℝ S} {xT : ℕ → ℕ → Ω → χ}
    {G δ : ℝ} {η : ℕ → ℝ} (hX_ne : X.Nonempty) (hG : 0 < G)
    (hf : ∀ x' ∈ X, ∀ s, |f x' s| ≤ G) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hη : ∀ T, 1 ≤ T →
      η T = Real.sqrt (2 * l2PathBound S δ T / (G ^ 2 * (T : ℝ) * (Fintype.card S : ℝ))))
    (hSeq : ∀ ω T, 1 ≤ T →
      IsOnlineRobustSeq f X (fun t ↦ l2AmbiguitySetSeq Xobs δ t ω) (η T)
        (fun t ↦ pT T t ω) (fun t ↦ xT T t ω)) :
    1 - δ ≤ μ.real {ω |
      Tendsto (fun T ↦ avgDynamicRegret f X (fun t ↦ l2AmbiguitySetSeq Xobs δ t ω)
        (fun t ↦ xT T t ω) T) atTop (𝓝 0)} :=
  thm_regret_conv hX_ne hG hf
    (fun ω t ↦ l2AmbiguitySetSeq_subset_probSimplex Xobs δ t ω)
    (fun ω t _ ↦ isCompact_l2AmbiguitySetSeq Xobs δ t ω)
    (fun ω t ↦ l2AmbiguitySetSeq_nonempty Xobs δ t ω)
    (fun _ hT ↦ l2PathBound_nonneg S hδ0 hδ1 hT) hη hSeq
    ((thm_path_length_bounds_l2_infinite Xobs hδ0 hδ1).trans
      (measureReal_mono fun _ hω T hT ↦ (hω T hT).1))
    (l2PathBound_div_tendsto_zero S hδ0)

/-- Existence of online projected-gradient rollout sequences on nonempty compact `X` whose
$\ell_2$-norm dynamic regret converges to `0` with probability at least `1 - δ`. -/
theorem exists_thm_regret_conv_l2 {Ω χ S : Type*} [MeasurableSpace Ω] [TopologicalSpace χ]
    [Fintype S] [Nonempty S] [DecidableEq S] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : χ → S → ℝ} {X : Set χ} (hX_ne : X.Nonempty) (hX_comp : IsCompact X)
    (hf_cont : ∀ s, ContinuousOn (fun x ↦ f x s) X) (Xobs : ℕ → Ω → S)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ (G : ℝ) (η : ℕ → ℝ) (pT : ℕ → ℕ → Ω → EuclideanSpace ℝ S) (xT : ℕ → ℕ → Ω → χ),
      0 < G ∧ (∀ x' ∈ X, ∀ s, |f x' s| ≤ G) ∧
      (∀ T, 1 ≤ T →
        η T = Real.sqrt (2 * l2PathBound S δ T / (G ^ 2 * (T : ℝ) * (Fintype.card S : ℝ)))) ∧
      (∀ ω T, 1 ≤ T →
        IsOnlineRobustSeq f X (fun t ↦ l2AmbiguitySetSeq Xobs δ t ω) (η T)
          (fun t ↦ pT T t ω) (fun t ↦ xT T t ω)) ∧
      1 - δ ≤ μ.real {ω |
        Tendsto (fun T ↦ avgDynamicRegret f X (fun t ↦ l2AmbiguitySetSeq Xobs δ t ω)
          (fun t ↦ xT T t ω) T) atTop (𝓝 0)} :=
  exists_regret_conv_of_bound hX_ne hX_comp hf_cont (l2AmbiguitySetSeq Xobs δ)
    (fun ω t ↦ l2AmbiguitySetSeq_nonempty Xobs δ t ω)
    (fun ω t ↦ isCompact_l2AmbiguitySetSeq Xobs δ t ω)
    (fun ω t ↦ convex_l2AmbiguitySetSeq Xobs δ t ω)
    (fun T ↦ l2PathBound S δ T) δ
    (fun hG hf hη hSeq ↦ thm_regret_conv_l2 Xobs hX_ne hG hf hδ0 hδ1 hη hSeq)

end L2RegretBounds

/-! ### 2. Kernel-Based Ambiguity Sets -/

section KernelRegretBounds

/-- Instantiated quadratic dynamic regret bound for kernel-based ambiguity sets
`kernelAmbiguitySetSeq M C Xobs δ` using the repaired
`kernelPathBound C hM.isHermitian.minEigenvalue T δ`. -/
theorem th_regret_bound_kernel {Ω χ S : Type*} [MeasurableSpace Ω] [Fintype S] [Nonempty S]
    [DecidableEq S] {μ : Measure Ω} [IsProbabilityMeasure μ] {f : χ → S → ℝ} {X : Set χ}
    {M : Matrix S S ℝ} (hM : M.PosDef) {C : ℝ} (hdiag : ∀ s, M s s ≤ C)
    (Xobs : ℕ → Ω → S) {p : ℕ → Ω → EuclideanSpace ℝ S} {x : ℕ → Ω → χ}
    {T : ℕ} {G η δ : ℝ} (hT : 1 ≤ T) (hX_ne : X.Nonempty) (hG : 0 < G)
    (hf : ∀ x' ∈ X, ∀ s, |f x' s| ≤ G) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hη : η = Real.sqrt (2 * kernelPathBound C hM.isHermitian.minEigenvalue T δ /
      (G ^ 2 * (T : ℝ) * (Fintype.card S : ℝ))))
    (hSeq : ∀ ω, IsOnlineRobustSeq f X (fun t ↦ kernelAmbiguitySetSeq M C Xobs δ t ω) η
      (fun t ↦ p t ω) (fun t ↦ x t ω)) :
    1 - δ ≤ μ.real {ω | avgDynamicRegret f X (fun t ↦ kernelAmbiguitySetSeq M C Xobs δ t ω)
      (fun t ↦ x t ω) T ≤
      G * Real.sqrt (2 * (Fintype.card S : ℝ) *
        kernelPathBound C hM.isHermitian.minEigenvalue T δ / (T : ℝ)) + 2 * G / (T : ℝ)} :=
  have hdiag0 : 0 ≤ M (Classical.arbitrary S) (Classical.arbitrary S) := hM.posSemidef.diag_nonneg
  have hC : 0 ≤ C := hdiag0.trans (hdiag _)
  th_regret_bound hT hX_ne hG hf
    (fun ω t _ ↦ kernelAmbiguitySetSeq_subset_probSimplex M C Xobs δ t ω)
    (fun ω t _ ↦ isCompact_kernelAmbiguitySetSeq M C Xobs δ t ω)
    (fun ω t _ ↦ kernelAmbiguitySetSeq_nonempty M C Xobs δ t ω)
    (kernelPathBound_nonneg hC hM.minEigenvalue_pos hδ0 hδ1 hT) hη hSeq
    (lemma_all_path_lengths_kernel hM hdiag Xobs hδ0 hδ1 hT)

/-- Instantiated linear dynamic regret bound (`Th:Regret_bound3`) for kernel-based ambiguity sets
`kernelAmbiguitySetSeq M C Xobs δ` using the repaired `kernelLinearPathBound`. -/
theorem th_regret_bound3_kernel {Ω χ S : Type*} [MeasurableSpace Ω] [Fintype S] [Nonempty S]
    [DecidableEq S] {μ : Measure Ω} [IsProbabilityMeasure μ] {f : χ → S → ℝ} {X : Set χ}
    {M : Matrix S S ℝ} (hM : M.PosDef) {C : ℝ} (hdiag : ∀ s, M s s ≤ C)
    (Xobs : ℕ → Ω → S) {p : ℕ → Ω → EuclideanSpace ℝ S} {x : ℕ → Ω → χ}
    {T : ℕ} {G η δ : ℝ} (hT : 1 ≤ T) (hX_ne : X.Nonempty) (hG : 0 < G)
    (hf : ∀ x' ∈ X, ∀ s, |f x' s| ≤ G) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hη : η = Real.sqrt ((3 + 2 * kernelLinearPathBound C hM.isHermitian.minEigenvalue T δ) /
      ((T : ℝ) * G ^ 2 * (Fintype.card S : ℝ))))
    (hSeq : ∀ ω, IsOnlineRobustSeq f X (fun t ↦ kernelAmbiguitySetSeq M C Xobs δ t ω) η
      (fun t ↦ p t ω) (fun t ↦ x t ω)) :
    1 - δ ≤ μ.real {ω | avgDynamicRegret f X (fun t ↦ kernelAmbiguitySetSeq M C Xobs δ t ω)
      (fun t ↦ x t ω) T ≤
      G * Real.sqrt ((3 * (Fintype.card S : ℝ) +
        2 * (Fintype.card S : ℝ) *
          kernelLinearPathBound C hM.isHermitian.minEigenvalue T δ) / (T : ℝ)) +
        2 * G / (T : ℝ)} :=
  th_regret_bound3 hT hX_ne hG hf
    (fun ω t _ ↦ kernelAmbiguitySetSeq_subset_probSimplex M C Xobs δ t ω)
    (fun ω t _ ↦ isCompact_kernelAmbiguitySetSeq M C Xobs δ t ω)
    (fun ω t _ ↦ kernelAmbiguitySetSeq_nonempty M C Xobs δ t ω)
    (kernelLinearPathBound_nonneg C hM.isHermitian.minEigenvalue T δ) hη hSeq
    ((thm_path_length_bounds_kernel hM hdiag Xobs hδ0 hδ1 hT).trans
      (measureReal_mono fun _ hω ↦ hω.2))

/-- Convergence of dynamic regret (`thm:regret_conv`) for kernel-based ambiguity sets
`kernelAmbiguitySetSeq M C Xobs δ`. -/
theorem thm_regret_conv_kernel {Ω χ S : Type*} [MeasurableSpace Ω] [Fintype S] [Nonempty S]
    [DecidableEq S] {μ : Measure Ω} [IsProbabilityMeasure μ] {f : χ → S → ℝ} {X : Set χ}
    {M : Matrix S S ℝ} (hM : M.PosDef) {C : ℝ} (hdiag : ∀ s, M s s ≤ C)
    (Xobs : ℕ → Ω → S) {pT : ℕ → ℕ → Ω → EuclideanSpace ℝ S} {xT : ℕ → ℕ → Ω → χ}
    {G δ : ℝ} {η : ℕ → ℝ} (hX_ne : X.Nonempty) (hG : 0 < G)
    (hf : ∀ x' ∈ X, ∀ s, |f x' s| ≤ G) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hη : ∀ T, 1 ≤ T →
      η T = Real.sqrt (2 * kernelPathBound C hM.isHermitian.minEigenvalue T δ /
        (G ^ 2 * (T : ℝ) * (Fintype.card S : ℝ))))
    (hSeq : ∀ ω T, 1 ≤ T →
      IsOnlineRobustSeq f X (fun t ↦ kernelAmbiguitySetSeq M C Xobs δ t ω) (η T)
        (fun t ↦ pT T t ω) (fun t ↦ xT T t ω)) :
    1 - δ ≤ μ.real {ω |
      Tendsto (fun T ↦ avgDynamicRegret f X (fun t ↦ kernelAmbiguitySetSeq M C Xobs δ t ω)
        (fun t ↦ xT T t ω) T) atTop (𝓝 0)} :=
  have hdiag0 : 0 ≤ M (Classical.arbitrary S) (Classical.arbitrary S) := hM.posSemidef.diag_nonneg
  have hC : 0 ≤ C := hdiag0.trans (hdiag _)
  thm_regret_conv hX_ne hG hf
    (fun ω t ↦ kernelAmbiguitySetSeq_subset_probSimplex M C Xobs δ t ω)
    (fun ω t _ ↦ isCompact_kernelAmbiguitySetSeq M C Xobs δ t ω)
    (fun ω t ↦ kernelAmbiguitySetSeq_nonempty M C Xobs δ t ω)
    (fun _ hT ↦ kernelPathBound_nonneg hC hM.minEigenvalue_pos hδ0 hδ1 hT) hη hSeq
    ((thm_path_length_bounds_kernel_infinite hM hdiag Xobs hδ0 hδ1).trans
      (measureReal_mono fun _ hω T hT ↦ (hω T hT).1))
    (kernelPathBound_div_tendsto_zero C hM.isHermitian.minEigenvalue hδ0)

/-- Existence of online projected-gradient rollout sequences on nonempty compact `X` whose
kernel-based dynamic regret converges to `0` with probability at least `1 - δ`. -/
theorem exists_thm_regret_conv_kernel {Ω χ S : Type*} [MeasurableSpace Ω] [TopologicalSpace χ]
    [Fintype S] [Nonempty S] [DecidableEq S] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : χ → S → ℝ} {X : Set χ} (hX_ne : X.Nonempty) (hX_comp : IsCompact X)
    (hf_cont : ∀ s, ContinuousOn (fun x ↦ f x s) X)
    {M : Matrix S S ℝ} (hM : M.PosDef) {C : ℝ} (hdiag : ∀ s, M s s ≤ C)
    (Xobs : ℕ → Ω → S) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ (G : ℝ) (η : ℕ → ℝ) (pT : ℕ → ℕ → Ω → EuclideanSpace ℝ S) (xT : ℕ → ℕ → Ω → χ),
      0 < G ∧ (∀ x' ∈ X, ∀ s, |f x' s| ≤ G) ∧
      (∀ T, 1 ≤ T →
        η T = Real.sqrt (2 * kernelPathBound C hM.isHermitian.minEigenvalue T δ /
          (G ^ 2 * (T : ℝ) * (Fintype.card S : ℝ)))) ∧
      (∀ ω T, 1 ≤ T →
        IsOnlineRobustSeq f X (fun t ↦ kernelAmbiguitySetSeq M C Xobs δ t ω) (η T)
          (fun t ↦ pT T t ω) (fun t ↦ xT T t ω)) ∧
      1 - δ ≤ μ.real {ω |
        Tendsto (fun T ↦ avgDynamicRegret f X (fun t ↦ kernelAmbiguitySetSeq M C Xobs δ t ω)
          (fun t ↦ xT T t ω) T) atTop (𝓝 0)} :=
  exists_regret_conv_of_bound hX_ne hX_comp hf_cont (kernelAmbiguitySetSeq M C Xobs δ)
    (fun ω t ↦ kernelAmbiguitySetSeq_nonempty M C Xobs δ t ω)
    (fun ω t ↦ isCompact_kernelAmbiguitySetSeq M C Xobs δ t ω)
    (fun ω t ↦ convex_kernelAmbiguitySetSeq hM.posSemidef C Xobs δ t ω)
    (fun T ↦ kernelPathBound C hM.isHermitian.minEigenvalue T δ) δ
    (fun hG hf hη hSeq ↦ thm_regret_conv_kernel hM hdiag Xobs hX_ne hG hf hδ0 hδ1 hη hSeq)

end KernelRegretBounds

/-! ### 3. Confidence-Interval Ambiguity Sets -/

section CIRegretBounds

/-- Instantiated quadratic dynamic regret bound for confidence-interval ambiguity sets
`ciAmbiguitySet (pHat t ω) δ t` using the repaired `ciPathBound S δ T`. -/
theorem th_regret_bound_ci {Ω χ S : Type*} [MeasurableSpace Ω] [Fintype S]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : χ → S → ℝ} {X : Set χ}
    {pHat : ℕ → Ω → S → ℝ} {pStar : S → ℝ} (hpStar : pStar ∈ probSimplex S)
    {p : ℕ → Ω → EuclideanSpace ℝ S} {x : ℕ → Ω → χ}
    {T : ℕ} {G η δ : ℝ} (hT : 1 ≤ T) (hX_ne : X.Nonempty) (hG : 0 < G)
    (hf : ∀ x' ∈ X, ∀ s, |f x' s| ≤ G) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hP_ne : ∀ ω, ∀ t ≤ T, (ciAmbiguitySet (pHat t ω) δ t).Nonempty)
    (hmeas : ∀ t ∈ Finset.Icc 1 T, NullMeasurableSet {ω | pStar ∈ ciAmbiguitySet (pHat t ω) δ t} μ)
    (hPt : ∀ t ∈ Finset.Icc 1 T,
      1 - deltaSeq δ t ≤ μ.real {ω | pStar ∈ ciAmbiguitySet (pHat t ω) δ t})
    (hη : η = Real.sqrt (2 * ciPathBound S δ T / (G ^ 2 * (T : ℝ) * (Fintype.card S : ℝ))))
    (hSeq : ∀ ω, IsOnlineRobustSeq f X (fun t ↦ ciAmbiguitySet (pHat t ω) δ t) η
      (fun t ↦ p t ω) (fun t ↦ x t ω)) :
    1 - δ ≤ μ.real {ω | avgDynamicRegret f X (fun t ↦ ciAmbiguitySet (pHat t ω) δ t)
      (fun t ↦ x t ω) T ≤
      G * Real.sqrt (2 * (Fintype.card S : ℝ) * ciPathBound S δ T / (T : ℝ)) +
        2 * G / (T : ℝ)} :=
  th_regret_bound hT hX_ne hG hf
    (fun ω t _ ↦ ciAmbiguitySet_subset_probSimplex (pHat t ω) δ t)
    (fun ω t _ ↦ isCompact_ciAmbiguitySet (pHat t ω) δ t) hP_ne
    (ciPathBound_nonneg S hδ0 hδ1 hT) hη hSeq
    (lemma_all_path_lengths_ci hpStar hδ0 hδ1 hT hmeas hPt)

/-- Instantiated linear dynamic regret bound (`Th:Regret_bound3`) for confidence-interval ambiguity
sets `ciAmbiguitySet (pHat t ω) δ t` using the repaired `ciLinearPathBound S δ T`. -/
theorem th_regret_bound3_ci {Ω χ S : Type*} [MeasurableSpace Ω] [Fintype S]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : χ → S → ℝ} {X : Set χ}
    {pHat : ℕ → Ω → S → ℝ} {pStar : S → ℝ} (hpStar : pStar ∈ probSimplex S)
    {p : ℕ → Ω → EuclideanSpace ℝ S} {x : ℕ → Ω → χ}
    {T : ℕ} {G η δ : ℝ} (hT : 1 ≤ T) (hX_ne : X.Nonempty) (hG : 0 < G)
    (hf : ∀ x' ∈ X, ∀ s, |f x' s| ≤ G) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hP_ne : ∀ ω, ∀ t ≤ T, (ciAmbiguitySet (pHat t ω) δ t).Nonempty)
    (hmeas : ∀ t ∈ Finset.Icc 1 T, NullMeasurableSet {ω | pStar ∈ ciAmbiguitySet (pHat t ω) δ t} μ)
    (hPt : ∀ t ∈ Finset.Icc 1 T,
      1 - deltaSeq δ t ≤ μ.real {ω | pStar ∈ ciAmbiguitySet (pHat t ω) δ t})
    (hη : η = Real.sqrt ((3 + 2 * ciLinearPathBound S δ T) /
      ((T : ℝ) * G ^ 2 * (Fintype.card S : ℝ))))
    (hSeq : ∀ ω, IsOnlineRobustSeq f X (fun t ↦ ciAmbiguitySet (pHat t ω) δ t) η
      (fun t ↦ p t ω) (fun t ↦ x t ω)) :
    1 - δ ≤ μ.real {ω | avgDynamicRegret f X (fun t ↦ ciAmbiguitySet (pHat t ω) δ t)
      (fun t ↦ x t ω) T ≤
      G * Real.sqrt ((3 * (Fintype.card S : ℝ) +
        2 * (Fintype.card S : ℝ) * ciLinearPathBound S δ T) / (T : ℝ)) + 2 * G / (T : ℝ)} :=
  th_regret_bound3 hT hX_ne hG hf
    (fun ω t _ ↦ ciAmbiguitySet_subset_probSimplex (pHat t ω) δ t)
    (fun ω t _ ↦ isCompact_ciAmbiguitySet (pHat t ω) δ t) hP_ne
    (ciLinearPathBound_nonneg S δ T) hη hSeq
    ((thm_path_length_bounds_ci hpStar hδ0 hδ1 hT hmeas hPt).trans
      (measureReal_mono fun _ hω ↦ hω.2))

/-- Convergence of dynamic regret (`thm:regret_conv`) for confidence-interval ambiguity sets
`ciAmbiguitySet (pHat t ω) δ t` under per-round containment guarantees `1 - deltaSeq δ t`. -/
theorem thm_regret_conv_ci {Ω χ S : Type*} [MeasurableSpace Ω] [Fintype S]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : χ → S → ℝ} {X : Set χ}
    {pHat : ℕ → Ω → S → ℝ} {pStar : S → ℝ} (hpStar : pStar ∈ probSimplex S)
    {pT : ℕ → ℕ → Ω → EuclideanSpace ℝ S} {xT : ℕ → ℕ → Ω → χ}
    {G δ : ℝ} {η : ℕ → ℝ} (hX_ne : X.Nonempty) (hG : 0 < G)
    (hf : ∀ x' ∈ X, ∀ s, |f x' s| ≤ G) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hP_ne : ∀ ω t, (ciAmbiguitySet (pHat t ω) δ t).Nonempty)
    (hmeas : ∀ t : ℕ, 1 ≤ t → NullMeasurableSet {ω | pStar ∈ ciAmbiguitySet (pHat t ω) δ t} μ)
    (hPt : ∀ t : ℕ, 1 ≤ t →
      1 - deltaSeq δ t ≤ μ.real {ω | pStar ∈ ciAmbiguitySet (pHat t ω) δ t})
    (hη : ∀ T, 1 ≤ T →
      η T = Real.sqrt (2 * ciPathBound S δ T / (G ^ 2 * (T : ℝ) * (Fintype.card S : ℝ))))
    (hSeq : ∀ ω T, 1 ≤ T →
      IsOnlineRobustSeq f X (fun t ↦ ciAmbiguitySet (pHat t ω) δ t) (η T)
        (fun t ↦ pT T t ω) (fun t ↦ xT T t ω)) :
    1 - δ ≤ μ.real {ω |
      Tendsto (fun T ↦ avgDynamicRegret f X (fun t ↦ ciAmbiguitySet (pHat t ω) δ t)
        (fun t ↦ xT T t ω) T) atTop (𝓝 0)} :=
  thm_regret_conv hX_ne hG hf
    (fun ω t ↦ ciAmbiguitySet_subset_probSimplex (pHat t ω) δ t)
    (fun ω t _ ↦ isCompact_ciAmbiguitySet (pHat t ω) δ t) hP_ne
    (fun _ hT ↦ ciPathBound_nonneg S hδ0 hδ1 hT) hη hSeq
    ((thm_path_length_bounds_ci_infinite hpStar hδ0 hδ1 hmeas hPt).trans
      (measureReal_mono fun _ hω T hT ↦ (hω T hT).1))
    (ciPathBound_div_tendsto_zero S hδ0)

/-- Existence of online projected-gradient rollout sequences on nonempty compact `X` whose
confidence-interval dynamic regret converges to `0` with probability at least `1 - δ` whenever
the point estimates `pHat t ω` lie in `probSimplex S`. -/
theorem exists_thm_regret_conv_ci {Ω χ S : Type*} [MeasurableSpace Ω] [TopologicalSpace χ]
    [Fintype S] {μ : Measure Ω} [IsProbabilityMeasure μ] {f : χ → S → ℝ} {X : Set χ}
    (hX_ne : X.Nonempty) (hX_comp : IsCompact X)
    (hf_cont : ∀ s, ContinuousOn (fun x ↦ f x s) X)
    {pHat : ℕ → Ω → S → ℝ} (hpHat : ∀ ω t, pHat t ω ∈ probSimplex S)
    {pStar : S → ℝ} (hpStar : pStar ∈ probSimplex S)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hmeas : ∀ t : ℕ, 1 ≤ t → NullMeasurableSet {ω | pStar ∈ ciAmbiguitySet (pHat t ω) δ t} μ)
    (hPt : ∀ t : ℕ, 1 ≤ t →
      1 - deltaSeq δ t ≤ μ.real {ω | pStar ∈ ciAmbiguitySet (pHat t ω) δ t}) :
    ∃ (G : ℝ) (η : ℕ → ℝ) (pT : ℕ → ℕ → Ω → EuclideanSpace ℝ S) (xT : ℕ → ℕ → Ω → χ),
      0 < G ∧ (∀ x' ∈ X, ∀ s, |f x' s| ≤ G) ∧
      (∀ T, 1 ≤ T →
        η T = Real.sqrt (2 * ciPathBound S δ T / (G ^ 2 * (T : ℝ) * (Fintype.card S : ℝ)))) ∧
      (∀ ω T, 1 ≤ T →
        IsOnlineRobustSeq f X (fun t ↦ ciAmbiguitySet (pHat t ω) δ t) (η T)
          (fun t ↦ pT T t ω) (fun t ↦ xT T t ω)) ∧
      1 - δ ≤ μ.real {ω |
        Tendsto (fun T ↦ avgDynamicRegret f X (fun t ↦ ciAmbiguitySet (pHat t ω) δ t)
          (fun t ↦ xT T t ω) T) atTop (𝓝 0)} :=
  exists_regret_conv_of_bound hX_ne hX_comp hf_cont
    (fun t ω ↦ ciAmbiguitySet (pHat t ω) δ t)
    (fun ω t ↦ ⟨pHat t ω, center_mem_ciAmbiguitySet (hpHat ω t) hδ0 hδ1 t⟩)
    (fun ω t ↦ isCompact_ciAmbiguitySet (pHat t ω) δ t)
    (fun ω t ↦ convex_ciAmbiguitySet (pHat t ω) δ t)
    (fun T ↦ ciPathBound S δ T) δ
    (fun hG hf hη hSeq ↦
      thm_regret_conv_ci hpStar hX_ne hG hf hδ0 hδ1
        (fun ω t ↦ ⟨pHat t ω, center_mem_ciAmbiguitySet (hpHat ω t) hδ0 hδ1 t⟩)
        hmeas hPt hη hSeq)

end CIRegretBounds

/-! ### 4. Empirical Confidence-Interval Ambiguity Sets (`ciAmbiguitySetSeq`) -/

section EmpiricalCIRegretAndConvergence

private lemma ci_empiricalDist_step_l2Norm_le {Ω S : Type*} [Fintype S] [DecidableEq S]
    (X : ℕ → Ω → S) {t : ℕ} (ht : 2 ≤ t) (ω : Ω) :
    l2Norm (empiricalDist X (t - 1) ω - empiricalDist X t ω) ≤ Real.sqrt 2 / (t : ℝ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
  have hm : 1 ≤ m := by omega
  have hsub : empiricalDist X m ω - empiricalDist X (m + 1) ω =
      (((m + 1 : ℕ) : ℝ)⁻¹) •
        (empiricalDist X m ω - fun s ↦ if X m ω = s then (1 : ℝ) else 0) := by
    ext s
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, empiricalDist_def,
      ProbabilityTheory.empiricalFreq_def]
    have hsplit : (∑ k : Fin (m + 1), if X (k : ℕ) ω = s then (1 : ℝ) else 0) =
        (∑ k : Fin m, if X (k : ℕ) ω = s then (1 : ℝ) else 0) +
          (if X m ω = s then (1 : ℝ) else 0) := by
      rw [Fin.sum_univ_castSucc]; simp [Fin.val_castSucc, Fin.val_last]
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hm1_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [hsplit]; push_cast at hm1_ne ⊢; field_simp [hm_ne, hm1_ne]; ring
  rw [Nat.succ_sub_one, hsub]
  have hnorm_smul : ∀ (a : ℝ) (q : S → ℝ), l2Norm (a • q) = |a| * l2Norm q := fun a q ↦ by
    rw [l2Norm_def, l2Norm_def]
    simp_rw [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum, Real.sqrt_mul (sq_nonneg a),
      Real.sqrt_sq_eq_abs]
  rw [hnorm_smul, abs_of_nonneg (by positivity)]
  have h1 := empiricalDist_mem_probSimplex X hm ω
  have h2 : (fun s : S ↦ if X m ω = s then (1 : ℝ) else 0) ∈ probSimplex S := by
    simpa only [eq_comm] using single_mem_probSimplex (X m ω)
  calc ((m + 1 : ℕ) : ℝ)⁻¹ * l2Norm (empiricalDist X m ω - fun s ↦ if X m ω = s then 1 else 0)
      ≤ ((m + 1 : ℕ) : ℝ)⁻¹ * Real.sqrt 2 :=
        mul_le_mul_of_nonneg_left (l2Norm_sub_le_sqrt_two h1 h2) (by positivity)
    _ = Real.sqrt 2 / ((m + 1 : ℕ) : ℝ) := by ring

private lemma ci_shrinking_diff_seq_step_le {Ω S : Type*} [Fintype S] [DecidableEq S]
    (X : ℕ → Ω → S) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (ω : Ω) {t : ℕ} (ht : 2 ≤ t)
    {x y : S → ℝ} (hx : x ∈ ciAmbiguitySetSeq X δ (t - 1) ω)
    (hy : y ∈ ciAmbiguitySetSeq X δ t ω) :
    l2Norm (x - y) ≤
      Real.sqrt (16 * (Fintype.card S : ℝ) *
        Real.log (Real.pi * ((t - 1 : ℕ) : ℝ) / Real.sqrt (6 * δ)) / ((t - 1 : ℕ) : ℝ)) := by
  have hx_simp := ciAmbiguitySetSeq_subset_probSimplex X δ (t - 1) ω hx
  have hy_simp := ciAmbiguitySetSeq_subset_probSimplex X δ t ω hy
  by_cases hS : Fintype.card S ≤ 1
  · rw [l2Norm_sub_eq_zero_of_card_le_one hS hx_simp hy_simp]
    exact Real.sqrt_nonneg _
  · have hS2 : (2 : ℝ) ≤ Fintype.card S := by exact_mod_cast (by omega : 2 ≤ Fintype.card S)
    rcases eq_or_lt_of_le ht with rfl | ht3
    · have hlog := one_div_eight_le_log_pi_div_sqrt_six_mul hδ0 hδ1
      refine (l2Norm_sub_le_sqrt_two hx_simp hy_simp).trans (Real.sqrt_le_sqrt ?_)
      simp only [Nat.reduceSub, Nat.cast_one, mul_one, div_one]
      nlinarith
    · have ht1_ge2 : 2 ≤ t - 1 := by omega
      have ht1_pos : 1 ≤ t - 1 := by omega
      have ht_pos : 1 ≤ t := by omega
      let R₀ : ℝ :=
        Real.sqrt ((Fintype.card S : ℝ) *
          Real.log (Real.pi * ((t - 1 : ℕ) : ℝ) / Real.sqrt (6 * δ)) / ((t - 1 : ℕ) : ℝ))
      have h1 : l2Norm (x - empiricalDist X (t - 1) ω) ≤ R₀ :=
        l2Norm_sub_center_ciAmbiguitySet_le _ hδ0 hδ1 ht1_pos hx
      have h2_raw := l2Norm_sub_center_ciAmbiguitySet_le _ hδ0 hδ1 ht_pos hy
      have hmono := log_mul_div_le_of_le (nine_div_eight_le_pi_div_sqrt_six_mul hδ0 hδ1)
        ht1_ge2 (by omega : t - 1 ≤ t)
      have hmono' :
          Real.log (Real.pi * (t : ℝ) / Real.sqrt (6 * δ)) / (t : ℝ) ≤
            Real.log (Real.pi * ((t - 1 : ℕ) : ℝ) / Real.sqrt (6 * δ)) / ((t - 1 : ℕ) : ℝ) := by
        simpa [mul_div_right_comm] using hmono
      have h2 : l2Norm (y - empiricalDist X t ω) ≤ R₀ := by
        refine h2_raw.trans (Real.sqrt_le_sqrt ?_)
        simpa [mul_div_assoc'] using
          mul_le_mul_of_nonneg_left hmono' (Nat.cast_nonneg (Fintype.card S))
      have hstep := ci_empiricalDist_step_l2Norm_le X ht ω
      have hstep_le : Real.sqrt 2 / (t : ℝ) ≤ 2 * R₀ := by
        have ht_r : (0 : ℝ) < t := by exact_mod_cast ht_pos
        have ht1_r : (0 : ℝ) < ((t - 1 : ℕ) : ℝ) := by exact_mod_cast ht1_pos
        have ht1_ge1 : (1 : ℝ) ≤ ((t - 1 : ℕ) : ℝ) := by exact_mod_cast ht1_pos
        have hlog1 := one_div_eight_le_log_pi_div_sqrt_six_mul hδ0 hδ1
        have hle_arg : Real.pi / Real.sqrt (6 * δ) ≤
            Real.pi * ((t - 1 : ℕ) : ℝ) / Real.sqrt (6 * δ) :=
          div_le_div_of_nonneg_right (le_mul_of_one_le_right Real.pi_pos.le ht1_ge1)
            (Real.sqrt_nonneg _)
        have hlog_ge : 1 / 8 ≤ Real.log (Real.pi * ((t - 1 : ℕ) : ℝ) / Real.sqrt (6 * δ)) :=
          hlog1.trans (Real.log_le_log (by positivity) hle_arg)
        have hnum_ge : (1 : ℝ) ≤ 4 * (Fintype.card S : ℝ) *
            Real.log (Real.pi * ((t - 1 : ℕ) : ℝ) / Real.sqrt (6 * δ)) := by nlinarith
        have hden_le : 2 * ((t - 1 : ℕ) : ℝ) ≤ (t : ℝ) ^ 2 := by
          have ht_sub : ((t - 1 : ℕ) : ℝ) = (t : ℝ) - 1 := by
            simpa using Nat.cast_sub (R := ℝ) ht_pos
          rw [ht_sub]
          nlinarith [sq_nonneg ((t : ℝ) - 1)]
        have hsq_le : (Real.sqrt 2 / (t : ℝ)) ^ 2 ≤ (2 * R₀) ^ 2 := by
          rw [div_pow, Real.sq_sqrt (by norm_num), mul_pow]
          dsimp only [R₀]
          rw [Real.sq_sqrt (by positivity), show (2 : ℝ) ^ 2 *
              ((Fintype.card S : ℝ) *
                Real.log (Real.pi * ((t - 1 : ℕ) : ℝ) / Real.sqrt (6 * δ)) /
                ((t - 1 : ℕ) : ℝ)) =
              (4 * (Fintype.card S : ℝ) *
                Real.log (Real.pi * ((t - 1 : ℕ) : ℝ) / Real.sqrt (6 * δ))) /
                ((t - 1 : ℕ) : ℝ) by ring,
            div_le_div_iff₀ (by positivity) ht1_r]
          nlinarith
        have hR0_nn : 0 ≤ 2 * R₀ := mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
        nlinarith [sq_nonneg (Real.sqrt 2 / (t : ℝ) - 2 * R₀),
          show (0 : ℝ) ≤ Real.sqrt 2 / (t : ℝ) by positivity]
      have htri : l2Norm (x - y) ≤ 4 * R₀ := by
        have ht1 := l2Norm_sub_le x (empiricalDist X (t - 1) ω) y
        have ht2 := l2Norm_sub_le (empiricalDist X (t - 1) ω) (empiricalDist X t ω) y
        rw [l2Norm_sub_comm (empiricalDist X t ω) y] at ht2
        linarith
      have hR_eq : 4 * R₀ =
          Real.sqrt (16 * (Fintype.card S : ℝ) *
            Real.log (Real.pi * ((t - 1 : ℕ) : ℝ) / Real.sqrt (6 * δ)) / ((t - 1 : ℕ) : ℝ)) := by
        dsimp only [R₀]
        have hsqrt16 : (4 : ℝ) = Real.sqrt 16 := by
          rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        rw [hsqrt16, ← Real.sqrt_mul (by norm_num)]
        congr 1
        ring
      linarith

/-- **Unconditional consecutive distance bound for empirical confidence-interval sets**
`ciAmbiguitySetSeq X δ` (`\label{lemma:shrinking_difference}`): holds deterministically on every
sample path `ω` without any finite-sample containment assumption. -/
theorem lemma_shrinking_difference_ci_seq {Ω S : Type*} [MeasurableSpace Ω] [Fintype S]
    [DecidableEq S] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (X : ℕ → Ω → S) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (T : ℕ) :
    1 - δ ≤ μ.real {ω |
      (∀ x ∈ ciAmbiguitySetSeq X δ 0 ω, ∀ y ∈ ciAmbiguitySetSeq X δ 1 ω,
        l2Norm (x - y) ≤
          Real.sqrt (16 * (Fintype.card S : ℝ) * Real.log (Real.pi / Real.sqrt (6 * δ)))) ∧
      (∀ t ∈ Finset.Icc 2 T,
        ∀ x ∈ ciAmbiguitySetSeq X δ (t - 1) ω,
          ∀ y ∈ ciAmbiguitySetSeq X δ t ω,
            l2Norm (x - y) ≤
              Real.sqrt (16 * (Fintype.card S : ℝ) *
                Real.log (Real.pi * ((t - 1 : ℕ) : ℝ) / Real.sqrt (6 * δ)) /
                ((t - 1 : ℕ) : ℝ)))} := by
  have heq : {ω |
      (∀ x ∈ ciAmbiguitySetSeq X δ 0 ω, ∀ y ∈ ciAmbiguitySetSeq X δ 1 ω,
        l2Norm (x - y) ≤
          Real.sqrt (16 * (Fintype.card S : ℝ) * Real.log (Real.pi / Real.sqrt (6 * δ)))) ∧
      (∀ t ∈ Finset.Icc 2 T,
        ∀ x ∈ ciAmbiguitySetSeq X δ (t - 1) ω,
          ∀ y ∈ ciAmbiguitySetSeq X δ t ω,
            l2Norm (x - y) ≤
              Real.sqrt (16 * (Fintype.card S : ℝ) *
                Real.log (Real.pi * ((t - 1 : ℕ) : ℝ) / Real.sqrt (6 * δ)) /
                ((t - 1 : ℕ) : ℝ)))} = Set.univ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    refine ⟨fun x hx y hy ↦ ci_shrinking_diff_one_le (fun t ↦ empiricalDist X t ω) hδ0 hδ1 hx hy,
      fun t ht x hx y hy ↦
        ci_shrinking_diff_seq_step_le X hδ0 hδ1 ω (Finset.mem_Icc.mp ht).1 hx hy⟩
  rw [heq, probReal_univ]
  linarith

/-- **Unconditional quadratic path-length bound for empirical confidence-interval sets**
`ciAmbiguitySetSeq X δ` (`\label{lemma:all_path_lengths}`, item 1). -/
theorem lemma_all_path_lengths_ci_seq {Ω S : Type*} [MeasurableSpace Ω] [Fintype S]
    [DecidableEq S] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (X : ℕ → Ω → S) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) {T : ℕ} (hT : 1 ≤ T) :
    1 - δ ≤ μ.real {ω | ∀ (pt qt : ℕ → EuclideanSpace ℝ S),
      (∀ t ∈ Finset.Icc 1 T,
        WithLp.ofLp (pt t) ∈ ciAmbiguitySetSeq X δ (t - 1) ω ∧
          WithLp.ofLp (qt t) ∈ ciAmbiguitySetSeq X δ t ω) →
        ∑ t ∈ Finset.Icc 1 T, (1 / 2 : ℝ) * ‖pt t - qt t‖ ^ 2 ≤ ciPathBound S δ T} := by
  have heq : {ω | ∀ (pt qt : ℕ → EuclideanSpace ℝ S),
      (∀ t ∈ Finset.Icc 1 T,
        WithLp.ofLp (pt t) ∈ ciAmbiguitySetSeq X δ (t - 1) ω ∧
          WithLp.ofLp (qt t) ∈ ciAmbiguitySetSeq X δ t ω) →
        ∑ t ∈ Finset.Icc 1 T, (1 / 2 : ℝ) * ‖pt t - qt t‖ ^ 2 ≤
          ciPathBound S δ T} = Set.univ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    intro pt qt hmem
    exact ci_quad_path_le_of_step (fun t ↦ empiricalDist X t ω) hδ0 hδ1 hT
      (fun t ht _ hx _ hy ↦ ci_shrinking_diff_seq_step_le X hδ0 hδ1 ω
        (Finset.mem_Icc.mp ht).1 hx hy) hmem
  rw [heq, probReal_univ]
  linarith

/-- **Unconditional joint path-length bounds for empirical confidence-interval sets**
`ciAmbiguitySetSeq X δ` (`\label{thm:path_length_bounds}`, item 1). -/
theorem thm_path_length_bounds_ci_seq {Ω S : Type*} [MeasurableSpace Ω] [Fintype S]
    [DecidableEq S] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (X : ℕ → Ω → S) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) {T : ℕ} (hT : 1 ≤ T) :
    1 - δ ≤ μ.real {ω |
      (∀ (pt qt : ℕ → EuclideanSpace ℝ S),
        (∀ t ∈ Finset.Icc 1 T,
          WithLp.ofLp (pt t) ∈ ciAmbiguitySetSeq X δ (t - 1) ω ∧
            WithLp.ofLp (qt t) ∈ ciAmbiguitySetSeq X δ t ω) →
          ∑ t ∈ Finset.Icc 1 T, (1 / 2 : ℝ) * ‖pt t - qt t‖ ^ 2 ≤ ciPathBound S δ T) ∧
      (∀ (pt qt : ℕ → EuclideanSpace ℝ S),
        (∀ t ∈ Finset.Icc 2 T,
          WithLp.ofLp (pt t) ∈ ciAmbiguitySetSeq X δ (t - 1) ω ∧
            WithLp.ofLp (qt t) ∈ ciAmbiguitySetSeq X δ t ω) →
          ∑ t ∈ Finset.Icc 2 T, ‖pt t - qt t‖ ≤ ciLinearPathBound S δ T)} := by
  have heq : {ω |
      (∀ (pt qt : ℕ → EuclideanSpace ℝ S),
        (∀ t ∈ Finset.Icc 1 T,
          WithLp.ofLp (pt t) ∈ ciAmbiguitySetSeq X δ (t - 1) ω ∧
            WithLp.ofLp (qt t) ∈ ciAmbiguitySetSeq X δ t ω) →
          ∑ t ∈ Finset.Icc 1 T, (1 / 2 : ℝ) * ‖pt t - qt t‖ ^ 2 ≤ ciPathBound S δ T) ∧
      (∀ (pt qt : ℕ → EuclideanSpace ℝ S),
        (∀ t ∈ Finset.Icc 2 T,
          WithLp.ofLp (pt t) ∈ ciAmbiguitySetSeq X δ (t - 1) ω ∧
            WithLp.ofLp (qt t) ∈ ciAmbiguitySetSeq X δ t ω) →
          ∑ t ∈ Finset.Icc 2 T, ‖pt t - qt t‖ ≤ ciLinearPathBound S δ T)} = Set.univ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    have hst : ∀ t ∈ Finset.Icc 2 T, ∀ x ∈ ciAmbiguitySetSeq X δ (t - 1) ω,
        ∀ y ∈ ciAmbiguitySetSeq X δ t ω, l2Norm (x - y) ≤
          Real.sqrt (16 * (Fintype.card S : ℝ) *
            Real.log (Real.pi * ((t - 1 : ℕ) : ℝ) / Real.sqrt (6 * δ)) / ((t - 1 : ℕ) : ℝ)) :=
      fun t ht _ hx _ hy ↦ ci_shrinking_diff_seq_step_le X hδ0 hδ1 ω
        (Finset.mem_Icc.mp ht).1 hx hy
    exact ⟨fun pt qt hmem ↦ ci_quad_path_le_of_step (fun t ↦ empiricalDist X t ω) hδ0 hδ1 hT
        hst hmem,
      fun pt qt hmem ↦ ci_linear_path_le_of_step (fun t ↦ empiricalDist X t ω) hδ0 hδ1 hT
        hst hmem⟩
  rw [heq, probReal_univ]
  linarith

/-- **Unconditional infinite-horizon path-length bounds for empirical confidence-interval sets**
`ciAmbiguitySetSeq X δ`. -/
theorem thm_path_length_bounds_ci_seq_infinite {Ω S : Type*} [MeasurableSpace Ω] [Fintype S]
    [DecidableEq S] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (X : ℕ → Ω → S) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    1 - δ ≤ μ.real {ω | ∀ T : ℕ, 1 ≤ T →
      (∀ (pt qt : ℕ → EuclideanSpace ℝ S),
        (∀ t ∈ Finset.Icc 1 T,
          WithLp.ofLp (pt t) ∈ ciAmbiguitySetSeq X δ (t - 1) ω ∧
            WithLp.ofLp (qt t) ∈ ciAmbiguitySetSeq X δ t ω) →
          ∑ t ∈ Finset.Icc 1 T, (1 / 2 : ℝ) * ‖pt t - qt t‖ ^ 2 ≤ ciPathBound S δ T) ∧
      (∀ (pt qt : ℕ → EuclideanSpace ℝ S),
        (∀ t ∈ Finset.Icc 2 T,
          WithLp.ofLp (pt t) ∈ ciAmbiguitySetSeq X δ (t - 1) ω ∧
            WithLp.ofLp (qt t) ∈ ciAmbiguitySetSeq X δ t ω) →
          ∑ t ∈ Finset.Icc 2 T, ‖pt t - qt t‖ ≤ ciLinearPathBound S δ T)} := by
  have heq : {ω | ∀ T : ℕ, 1 ≤ T →
      (∀ (pt qt : ℕ → EuclideanSpace ℝ S),
        (∀ t ∈ Finset.Icc 1 T,
          WithLp.ofLp (pt t) ∈ ciAmbiguitySetSeq X δ (t - 1) ω ∧
            WithLp.ofLp (qt t) ∈ ciAmbiguitySetSeq X δ t ω) →
          ∑ t ∈ Finset.Icc 1 T, (1 / 2 : ℝ) * ‖pt t - qt t‖ ^ 2 ≤ ciPathBound S δ T) ∧
      (∀ (pt qt : ℕ → EuclideanSpace ℝ S),
        (∀ t ∈ Finset.Icc 2 T,
          WithLp.ofLp (pt t) ∈ ciAmbiguitySetSeq X δ (t - 1) ω ∧
            WithLp.ofLp (qt t) ∈ ciAmbiguitySetSeq X δ t ω) →
          ∑ t ∈ Finset.Icc 2 T, ‖pt t - qt t‖ ≤ ciLinearPathBound S δ T)} = Set.univ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    intro T hT
    have hst : ∀ t ∈ Finset.Icc 2 T, ∀ x ∈ ciAmbiguitySetSeq X δ (t - 1) ω,
        ∀ y ∈ ciAmbiguitySetSeq X δ t ω, l2Norm (x - y) ≤
          Real.sqrt (16 * (Fintype.card S : ℝ) *
            Real.log (Real.pi * ((t - 1 : ℕ) : ℝ) / Real.sqrt (6 * δ)) / ((t - 1 : ℕ) : ℝ)) :=
      fun t ht _ hx _ hy ↦ ci_shrinking_diff_seq_step_le X hδ0 hδ1 ω
        (Finset.mem_Icc.mp ht).1 hx hy
    exact ⟨fun pt qt hmem ↦ ci_quad_path_le_of_step (fun t ↦ empiricalDist X t ω) hδ0 hδ1 hT
        hst hmem,
      fun pt qt hmem ↦ ci_linear_path_le_of_step (fun t ↦ empiricalDist X t ω) hδ0 hδ1 hT
        hst hmem⟩
  rw [heq, probReal_univ]
  linarith

/-- Unconditional quadratic dynamic regret bound for empirical confidence-interval ambiguity sets
`ciAmbiguitySetSeq Xobs δ` using the repaired `ciPathBound S δ T`. -/
theorem th_regret_bound_ci_seq {Ω χ S : Type*} [MeasurableSpace Ω] [Fintype S] [Nonempty S]
    [DecidableEq S] {μ : Measure Ω} [IsProbabilityMeasure μ] {f : χ → S → ℝ} {X : Set χ}
    (Xobs : ℕ → Ω → S) {p : ℕ → Ω → EuclideanSpace ℝ S} {x : ℕ → Ω → χ}
    {T : ℕ} {G η δ : ℝ} (hT : 1 ≤ T) (hX_ne : X.Nonempty) (hG : 0 < G)
    (hf : ∀ x' ∈ X, ∀ s, |f x' s| ≤ G) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hη : η = Real.sqrt (2 * ciPathBound S δ T / (G ^ 2 * (T : ℝ) * (Fintype.card S : ℝ))))
    (hSeq : ∀ ω, IsOnlineRobustSeq f X (fun t ↦ ciAmbiguitySetSeq Xobs δ t ω) η
      (fun t ↦ p t ω) (fun t ↦ x t ω)) :
    1 - δ ≤ μ.real {ω | avgDynamicRegret f X (fun t ↦ ciAmbiguitySetSeq Xobs δ t ω)
      (fun t ↦ x t ω) T ≤
      G * Real.sqrt (2 * (Fintype.card S : ℝ) * ciPathBound S δ T / (T : ℝ)) +
        2 * G / (T : ℝ)} :=
  th_regret_bound hT hX_ne hG hf
    (fun ω t _ ↦ ciAmbiguitySetSeq_subset_probSimplex Xobs δ t ω)
    (fun ω t _ ↦ isCompact_ciAmbiguitySetSeq Xobs δ t ω)
    (fun ω t _ ↦ ciAmbiguitySetSeq_nonempty Xobs hδ0 hδ1 t ω)
    (ciPathBound_nonneg S hδ0 hδ1 hT) hη hSeq
    (lemma_all_path_lengths_ci_seq Xobs hδ0 hδ1 hT)

/-- Unconditional linear dynamic regret bound (`Th:Regret_bound3`) for empirical confidence-interval
ambiguity sets `ciAmbiguitySetSeq Xobs δ` using the repaired `ciLinearPathBound S δ T`. -/
theorem th_regret_bound3_ci_seq {Ω χ S : Type*} [MeasurableSpace Ω] [Fintype S] [Nonempty S]
    [DecidableEq S] {μ : Measure Ω} [IsProbabilityMeasure μ] {f : χ → S → ℝ} {X : Set χ}
    (Xobs : ℕ → Ω → S) {p : ℕ → Ω → EuclideanSpace ℝ S} {x : ℕ → Ω → χ}
    {T : ℕ} {G η δ : ℝ} (hT : 1 ≤ T) (hX_ne : X.Nonempty) (hG : 0 < G)
    (hf : ∀ x' ∈ X, ∀ s, |f x' s| ≤ G) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hη : η = Real.sqrt ((3 + 2 * ciLinearPathBound S δ T) /
      ((T : ℝ) * G ^ 2 * (Fintype.card S : ℝ))))
    (hSeq : ∀ ω, IsOnlineRobustSeq f X (fun t ↦ ciAmbiguitySetSeq Xobs δ t ω) η
      (fun t ↦ p t ω) (fun t ↦ x t ω)) :
    1 - δ ≤ μ.real {ω | avgDynamicRegret f X (fun t ↦ ciAmbiguitySetSeq Xobs δ t ω)
      (fun t ↦ x t ω) T ≤
      G * Real.sqrt ((3 * (Fintype.card S : ℝ) +
        2 * (Fintype.card S : ℝ) * ciLinearPathBound S δ T) / (T : ℝ)) + 2 * G / (T : ℝ)} :=
  th_regret_bound3 hT hX_ne hG hf
    (fun ω t _ ↦ ciAmbiguitySetSeq_subset_probSimplex Xobs δ t ω)
    (fun ω t _ ↦ isCompact_ciAmbiguitySetSeq Xobs δ t ω)
    (fun ω t _ ↦ ciAmbiguitySetSeq_nonempty Xobs hδ0 hδ1 t ω)
    (ciLinearPathBound_nonneg S δ T) hη hSeq
    ((thm_path_length_bounds_ci_seq Xobs hδ0 hδ1 hT).trans (measureReal_mono fun _ hω ↦ hω.2))

/-- Unconditional convergence of dynamic regret (`thm:regret_conv`) for empirical
confidence-interval ambiguity sets `ciAmbiguitySetSeq Xobs δ`. -/
theorem thm_regret_conv_ci_seq {Ω χ S : Type*} [MeasurableSpace Ω] [Fintype S] [Nonempty S]
    [DecidableEq S] {μ : Measure Ω} [IsProbabilityMeasure μ] {f : χ → S → ℝ} {X : Set χ}
    (Xobs : ℕ → Ω → S) {pT : ℕ → ℕ → Ω → EuclideanSpace ℝ S} {xT : ℕ → ℕ → Ω → χ}
    {G δ : ℝ} {η : ℕ → ℝ} (hX_ne : X.Nonempty) (hG : 0 < G)
    (hf : ∀ x' ∈ X, ∀ s, |f x' s| ≤ G) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hη : ∀ T, 1 ≤ T →
      η T = Real.sqrt (2 * ciPathBound S δ T / (G ^ 2 * (T : ℝ) * (Fintype.card S : ℝ))))
    (hSeq : ∀ ω T, 1 ≤ T →
      IsOnlineRobustSeq f X (fun t ↦ ciAmbiguitySetSeq Xobs δ t ω) (η T)
        (fun t ↦ pT T t ω) (fun t ↦ xT T t ω)) :
    1 - δ ≤ μ.real {ω |
      Tendsto (fun T ↦ avgDynamicRegret f X (fun t ↦ ciAmbiguitySetSeq Xobs δ t ω)
        (fun t ↦ xT T t ω) T) atTop (𝓝 0)} :=
  thm_regret_conv hX_ne hG hf
    (fun ω t ↦ ciAmbiguitySetSeq_subset_probSimplex Xobs δ t ω)
    (fun ω t _ ↦ isCompact_ciAmbiguitySetSeq Xobs δ t ω)
    (fun ω t ↦ ciAmbiguitySetSeq_nonempty Xobs hδ0 hδ1 t ω)
    (fun _ hT ↦ ciPathBound_nonneg S hδ0 hδ1 hT) hη hSeq
    ((thm_path_length_bounds_ci_seq_infinite Xobs hδ0 hδ1).trans
      (measureReal_mono fun _ hω T hT ↦ (hω T hT).1))
    (ciPathBound_div_tendsto_zero S hδ0)

/-- Unconditional existence of online projected-gradient rollout sequences on nonempty compact `X`
whose empirical confidence-interval dynamic regret converges to `0` with probability at least
`1 - δ`. -/
theorem exists_thm_regret_conv_ci_seq {Ω χ S : Type*} [MeasurableSpace Ω] [TopologicalSpace χ]
    [Fintype S] [Nonempty S] [DecidableEq S] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : χ → S → ℝ} {X : Set χ} (hX_ne : X.Nonempty) (hX_comp : IsCompact X)
    (hf_cont : ∀ s, ContinuousOn (fun x ↦ f x s) X) (Xobs : ℕ → Ω → S)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ (G : ℝ) (η : ℕ → ℝ) (pT : ℕ → ℕ → Ω → EuclideanSpace ℝ S) (xT : ℕ → ℕ → Ω → χ),
      0 < G ∧ (∀ x' ∈ X, ∀ s, |f x' s| ≤ G) ∧
      (∀ T, 1 ≤ T →
        η T = Real.sqrt (2 * ciPathBound S δ T / (G ^ 2 * (T : ℝ) * (Fintype.card S : ℝ)))) ∧
      (∀ ω T, 1 ≤ T →
        IsOnlineRobustSeq f X (fun t ↦ ciAmbiguitySetSeq Xobs δ t ω) (η T)
          (fun t ↦ pT T t ω) (fun t ↦ xT T t ω)) ∧
      1 - δ ≤ μ.real {ω |
        Tendsto (fun T ↦ avgDynamicRegret f X (fun t ↦ ciAmbiguitySetSeq Xobs δ t ω)
          (fun t ↦ xT T t ω) T) atTop (𝓝 0)} :=
  exists_regret_conv_of_bound hX_ne hX_comp hf_cont (ciAmbiguitySetSeq Xobs δ)
    (fun ω t ↦ ciAmbiguitySetSeq_nonempty Xobs hδ0 hδ1 t ω)
    (fun ω t ↦ isCompact_ciAmbiguitySetSeq Xobs δ t ω)
    (fun ω t ↦ convex_ciAmbiguitySetSeq Xobs δ t ω)
    (fun T ↦ ciPathBound S δ T) δ
    (fun hG hf hη hSeq ↦ thm_regret_conv_ci_seq Xobs hX_ne hG hf hδ0 hδ1 hη hSeq)

/-- Unconditional almost-sure convergence of `ciAmbiguitySetSeq Xobs δ` to `{pStar}` on an i.i.d.
observation stream (`\label{lem:conv_of_distr}`), deduced without finite-sample Gaussian
containment hypotheses from almost-sure empirical convergence (`lem_conv_of_distr_l2`) and
vanishing confidence-interval width (`tendsto_ciAmbRadius_deltaSeq`). -/
theorem lem_conv_of_distr_ci_seq {Ω S : Type*} [MeasurableSpace Ω] [Fintype S]
    [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Xobs : ℕ → Ω → S}
    (hXobs : ∀ k, Measurable (Xobs k)) (h_indep : iIndepFun Xobs μ) {pStar : S → ℝ}
    (hpStar : pStar ∈ probSimplex S) (hlaw : ∀ k s, μ.real {ω | Xobs k ω = s} = pStar s)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∀ᵐ ω ∂μ, Tendsto (fun t ↦ ambRadiusToTrue (ciAmbiguitySetSeq Xobs δ t ω) pStar)
      atTop (𝓝 0) := by
  have hS : Nonempty S := nonempty_of_mem_probSimplex hpStar
  filter_upwards [lem_conv_of_distr_l2 hXobs h_indep hpStar hlaw hδ0 hδ1] with ω hl2
  have hsum : Tendsto (fun t ↦ 2 * Real.sqrt (Fintype.card S) * ciRadius δ t +
      ambRadiusToTrue (l2AmbiguitySetSeq Xobs δ t ω) pStar) atTop (𝓝 0) := by
    simpa using (tendsto_ciAmbRadius_deltaSeq S hδ0 hδ1).add hl2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (Eventually.of_forall fun t ↦ ambRadiusToTrue_nonneg (ciAmbiguitySetSeq Xobs δ t ω) pStar) ?_
  filter_upwards [eventually_ge_atTop 1] with t ht
  have ht0 : t ≠ 0 := by omega
  have hemp_simp := empiricalDist_mem_probSimplex Xobs ht ω
  have hcenter_ci := center_mem_ciAmbiguitySet hemp_simp hδ0 hδ1 t
  have hcenter_l2 : empiricalDist Xobs t ω ∈ l2AmbiguitySetSeq Xobs δ t ω := by
    rw [l2AmbiguitySetSeq_def, ite_eq_right_iff.mpr (fun h ↦ absurd h ht0)]
    exact center_mem_l2AmbiguitySet hemp_simp (l2Radius_nonneg S t (deltaSeq δ t))
  have hemp_to_star :
      l2Norm (empiricalDist Xobs t ω - pStar) ≤
        ambRadiusToTrue (l2AmbiguitySetSeq Xobs δ t ω) pStar :=
    le_ambRadiusToTrue
      (bddAbove_l2Norm_image_of_subset (l2AmbiguitySetSeq_subset_probSimplex Xobs δ t ω) pStar)
      hcenter_l2
  refine ambRadiusToTrue_le_of_forall ⟨empiricalDist Xobs t ω, hcenter_ci⟩ fun p hp ↦ ?_
  have hp_to_emp :
      l2Norm (p - empiricalDist Xobs t ω) ≤ 2 * Real.sqrt (Fintype.card S) * ciRadius δ t :=
    (le_ambRadiusToTrue
      (bddAbove_l2Norm_image_of_subset
        (ciAmbiguitySet_subset_probSimplex (empiricalDist Xobs t ω) δ t)
        (empiricalDist Xobs t ω)) hp).trans
      (ambRadiusToTrue_ciAmbiguitySet_le ht hcenter_ci)
  linarith [l2Norm_sub_le p (empiricalDist Xobs t ω) pStar]

/-- Deterministic asymptotic consistency requiring only eventual nonemptiness `(P t).Nonempty`
(rather than `pStar ∈ P t`) alongside `P t ⊆ probSimplex S` and `ambRadiusToTrue (P t) pStar → 0`.
-/
theorem tendsto_droOptVal_of_nonempty_of_tendsto_ambRadiusToTrue {χ S : Type*} [Fintype S]
    {f : χ → S → ℝ} {X : Set χ} {P : ℕ → Set (S → ℝ)} {pStar : S → ℝ} {G : ℝ}
    (hX_ne : X.Nonempty) (hf : ∀ x ∈ X, ∀ s, |f x s| ≤ G)
    (hpStar : pStar ∈ probSimplex S) (hP_ne : ∀ᶠ t in atTop, (P t).Nonempty)
    (hP_sub : ∀ᶠ t in atTop, P t ⊆ probSimplex S)
    (hP_rad : Tendsto (fun t ↦ ambRadiusToTrue (P t) pStar) atTop (𝓝 0)) :
    Tendsto (fun t ↦ droOptVal f X (P t)) atTop (𝓝 (soOptVal f X pStar)) := by
  have ⟨x₀, hx₀⟩ := hX_ne
  have ⟨s₀⟩ := nonempty_of_mem_probSimplex hpStar
  have hG : 0 ≤ G := (abs_nonneg (f x₀ s₀)).trans (hf x₀ hx₀ s₀)
  let C : ℝ := Real.sqrt (Fintype.card S) * G
  have hC : 0 ≤ C := mul_nonneg (Real.sqrt_nonneg _) hG
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hso_lt : soOptVal f X pStar < soOptVal f X pStar + ε / 2 := by linarith
  have hbdd_so : BddBelow ((fun x ↦ expectedObj f x pStar) '' X) :=
    bddBelow_expectedObj_image hpStar hf
  rw [soOptVal_def, csInf_lt_iff hbdd_so (hX_ne.image _)] at hso_lt
  obtain ⟨_, ⟨x_ε, hx_ε, rfl⟩, hx_ε_lt⟩ := hso_lt
  have hrad_mul : Tendsto (fun t ↦ C * ambRadiusToTrue (P t) pStar) atTop (𝓝 0) := by
    simpa using hP_rad.const_mul C
  have hrad_ev := hrad_mul.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < ε / 2))
  have hev : ∀ᶠ t in atTop, dist (droOptVal f X (P t)) (soOptVal f X pStar) < ε := by
    filter_upwards [hP_ne, hP_sub, hrad_ev] with t ht_ne ht_sub ht_rad
    obtain ⟨p₀, hp₀⟩ := ht_ne
    have hbdd_norm := bddAbove_l2Norm_image_of_subset ht_sub pStar
    have hlo : soOptVal f X pStar - C * ambRadiusToTrue (P t) pStar ≤ droOptVal f X (P t) := by
      rw [droOptVal_def]
      refine le_csInf (hX_ne.image _) ?_
      rintro _ ⟨x, hx, rfl⟩
      have hso_le : soOptVal f X pStar ≤ expectedObj f x pStar := by
        rw [soOptVal_def]
        exact csInf_le hbdd_so ⟨x, hx, rfl⟩
      have hdiff := (abs_le.mp (abs_expectedObj_sub_expectedObj_le (p := p₀) (q := pStar)
        (hf x hx))).1
      have hmul := mul_le_mul_of_nonneg_left (le_ambRadiusToTrue hbdd_norm hp₀) hC
      have hexp_le := expectedObj_le_droInnerVal ht_sub hp₀ (f := f) (x := x)
      dsimp only [C] at hmul ht_rad ⊢
      linarith
    have hinner : droInnerVal f (P t) x_ε ≤
        expectedObj f x_ε pStar + C * ambRadiusToTrue (P t) pStar := by
      rw [droInnerVal_def]
      refine csSup_le (Set.Nonempty.image _ ⟨p₀, hp₀⟩) ?_
      rintro _ ⟨p, hp, rfl⟩
      have hdiff := (abs_le.mp (abs_expectedObj_sub_expectedObj_le (p := p) (q := pStar)
        (hf x_ε hx_ε))).2
      have hmul := mul_le_mul_of_nonneg_left (le_ambRadiusToTrue hbdd_norm hp) hC
      dsimp only [C] at hmul ⊢
      linarith
    have hhi : droOptVal f X (P t) ≤ droInnerVal f (P t) x_ε := by
      rw [droOptVal_def]
      exact csInf_le (bddBelow_droInnerVal_image ⟨p₀, hp₀⟩ ht_sub hf) ⟨x_ε, hx_ε, rfl⟩
    dsimp only at hx_ε_lt ht_rad
    rw [← soOptVal_def] at hx_ε_lt
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  exact eventually_atTop.mp hev

/-- Unconditional asymptotic consistency (`\label{thm:asymp_consis}`) for empirical
confidence-interval ambiguity sets `ciAmbiguitySetSeq Xobs δ` on an i.i.d. observation stream. -/
theorem thm_asymp_consis_ci_seq {Ω χ S : Type*} [MeasurableSpace Ω]
    [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : χ → S → ℝ} {X : Set χ} {G : ℝ}
    (hX_ne : X.Nonempty) (hf : ∀ x ∈ X, ∀ s, |f x s| ≤ G)
    {Xobs : ℕ → Ω → S} (hXobs : ∀ k, Measurable (Xobs k)) (h_indep : iIndepFun Xobs μ)
    {pStar : S → ℝ} (hpStar : pStar ∈ probSimplex S)
    (hlaw : ∀ k s, μ.real {ω | Xobs k ω = s} = pStar s)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∀ᵐ ω ∂μ, Tendsto (fun t ↦ droOptVal f X (ciAmbiguitySetSeq Xobs δ t ω))
      atTop (𝓝 (soOptVal f X pStar)) := by
  have hS : Nonempty S := nonempty_of_mem_probSimplex hpStar
  filter_upwards [lem_conv_of_distr_ci_seq hXobs h_indep hpStar hlaw hδ0 hδ1] with ω hrad
  exact tendsto_droOptVal_of_nonempty_of_tendsto_ambRadiusToTrue hX_ne hf hpStar
    (Eventually.of_forall fun t ↦ ciAmbiguitySetSeq_nonempty Xobs hδ0 hδ1 t ω)
    (Eventually.of_forall fun t ↦ ciAmbiguitySetSeq_subset_probSimplex Xobs δ t ω) hrad

/-- Shifted-index unconditional asymptotic consistency for `ciAmbiguitySetSeq Xobs δ`. -/
theorem thm_asymp_consis_shift_ci_seq {Ω χ S : Type*} [MeasurableSpace Ω]
    [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : χ → S → ℝ} {X : Set χ} {G : ℝ}
    (hX_ne : X.Nonempty) (hf : ∀ x ∈ X, ∀ s, |f x s| ≤ G)
    {Xobs : ℕ → Ω → S} (hXobs : ∀ k, Measurable (Xobs k)) (h_indep : iIndepFun Xobs μ)
    {pStar : S → ℝ} (hpStar : pStar ∈ probSimplex S)
    (hlaw : ∀ k s, μ.real {ω | Xobs k ω = s} = pStar s)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∀ᵐ ω ∂μ, Tendsto (fun t ↦ droOptVal f X (ciAmbiguitySetSeq Xobs δ (t - 1) ω))
      atTop (𝓝 (soOptVal f X pStar)) := by
  have hsub1 : Tendsto (fun t : ℕ ↦ t - 1) atTop atTop :=
    tendsto_atTop_atTop.mpr fun N ↦ ⟨N + 1, fun _ ht ↦ by omega⟩
  filter_upwards [thm_asymp_consis_ci_seq hX_ne hf hXobs h_indep hpStar hlaw hδ0 hδ1] with ω hω
  exact hω.comp hsub1

/-- Deterministic optimal-solution cluster-point lemma requiring only eventual nonemptiness
`(P t).Nonempty` (rather than `pStar ∈ P t`) alongside `ambRadiusToTrue (P t) pStar → 0`. -/
theorem isMinOn_of_mapClusterPt_of_tendsto_ambRadiusToTrue {χ S : Type*} [TopologicalSpace χ]
    [T2Space χ] [Fintype S] {f : χ → S → ℝ} {X : Set χ} {P : ℕ → Set (S → ℝ)} {x : ℕ → χ}
    {pStar : S → ℝ} (hX_comp : IsCompact X)
    (hf_cont : ∀ s, ContinuousOn (fun y ↦ f y s) X)
    (hpStar : pStar ∈ probSimplex S) (hP_ne : ∀ᶠ t in atTop, (P t).Nonempty)
    (hP_sub : ∀ᶠ t in atTop, P t ⊆ probSimplex S)
    (hP_rad : Tendsto (fun t ↦ ambRadiusToTrue (P t) pStar) atTop (𝓝 0))
    (hx_mem : ∀ᶠ t in atTop, x t ∈ X)
    (hx_min : ∀ᶠ t in atTop, IsMinOn (droInnerVal f (P t)) X (x t))
    {xStar : χ} (hxStar : MapClusterPt xStar atTop x) :
    xStar ∈ X ∧ IsMinOn (fun y ↦ expectedObj f y pStar) X xStar := by
  have hxStar_mem : xStar ∈ X := hX_comp.isClosed.mem_of_mapClusterPt hxStar hx_mem
  refine ⟨hxStar_mem, ?_⟩
  obtain ⟨G, -, hfG⟩ := exists_uniform_bound_of_isCompact hX_comp hf_cont
  have ⟨s₀⟩ := nonempty_of_mem_probSimplex hpStar
  have hG : 0 ≤ G := (abs_nonneg (f xStar s₀)).trans (hfG xStar hxStar_mem s₀)
  let C : ℝ := Real.sqrt (Fintype.card S) * G
  have hC : 0 ≤ C := mul_nonneg (Real.sqrt_nonneg _) hG
  have hval := tendsto_droOptVal_of_nonempty_of_tendsto_ambRadiusToTrue
    ⟨xStar, hxStar_mem⟩ hfG hpStar hP_ne hP_sub hP_rad
  let g : χ → ℝ := fun y ↦ expectedObj f y pStar
  have hg_cont : ContinuousOn g X := by
    simp only [g, expectedObj_def]
    exact continuousOn_finsetSum _ fun s _ ↦ (hf_cont s).mul continuousOn_const
  have hg_le_dro : ∀ᶠ t in atTop,
      g (x t) ≤ droOptVal f X (P t) + C * ambRadiusToTrue (P t) pStar := by
    filter_upwards [hP_ne, hP_sub, hx_mem, hx_min] with t ht_ne ht_sub ht_x ht_min
    obtain ⟨p₀, hp₀⟩ := ht_ne
    have hbdd_norm := bddAbove_l2Norm_image_of_subset ht_sub pStar
    have hdiff := (abs_le.mp (abs_expectedObj_sub_expectedObj_le (p := p₀) (q := pStar)
      (hfG (x t) ht_x))).1
    have hmul := mul_le_mul_of_nonneg_left (le_ambRadiusToTrue hbdd_norm hp₀) hC
    have hexp_le := expectedObj_le_droInnerVal ht_sub hp₀ (f := f) (x := x t)
    have hmin_eq := droInnerVal_eq_droOptVal_of_isMinOn ht_x ht_min
    dsimp only [g, C] at hmul ⊢
    linarith
  have hupper_tendsto :
      Tendsto (fun t ↦ droOptVal f X (P t) + C * ambRadiusToTrue (P t) pStar)
        atTop (𝓝 (soOptVal f X pStar)) := by
    simpa using hval.add (hP_rad.const_mul C)
  have hmap_le : 𝓝 xStar ⊓ map x atTop ≤ 𝓝[X] xStar :=
    inf_le_inf_left _ (le_principal_iff.mpr (mem_map.mpr hx_mem))
  have hg_cluster : MapClusterPt (g xStar) atTop (g ∘ x) :=
    hxStar.tendsto_comp' ((hg_cont xStar hxStar_mem).tendsto.mono_left hmap_le)
  have hg_le_so : g xStar ≤ soOptVal f X pStar := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hev_upper : ∀ᶠ t in atTop, g (x t) < soOptVal f X pStar + ε / 2 := by
      filter_upwards [hg_le_dro, hupper_tendsto.eventually (gt_mem_nhds (by linarith :
        soOptVal f X pStar < soOptVal f X pStar + ε / 2))] with t h1 h2
      exact h1.trans_lt h2
    obtain ⟨t, h1, h2⟩ := ((hg_cluster.frequently
      (lt_mem_nhds (by linarith : g xStar - ε / 2 < g xStar))).and_eventually hev_upper).exists
    dsimp only [Function.comp_def] at h1
    linarith
  have hbdd_g : BddBelow (g '' X) := (hX_comp.image_of_continuousOn hg_cont).bddBelow
  intro y hy
  refine hg_le_so.trans ?_
  rw [soOptVal_def]
  exact csInf_le hbdd_g ⟨y, hy, rfl⟩

/-- Unconditional convergence of optimal solutions (`\label{thm:soln_conv}`) for empirical
confidence-interval ambiguity sets `ciAmbiguitySetSeq Xobs δ` on an i.i.d. observation stream. -/
theorem thm_soln_conv_ci_seq {Ω χ S : Type*} [MeasurableSpace Ω] [TopologicalSpace χ] [T2Space χ]
    [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : χ → S → ℝ} {X : Set χ}
    (hX_comp : IsCompact X) (hf_cont : ∀ s, ContinuousOn (fun y ↦ f y s) X)
    {Xobs : ℕ → Ω → S} (hXobs : ∀ k, Measurable (Xobs k)) (h_indep : iIndepFun Xobs μ)
    {pStar : S → ℝ} (hpStar : pStar ∈ probSimplex S)
    (hlaw : ∀ k s, μ.real {ω | Xobs k ω = s} = pStar s)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) {x : ℕ → Ω → χ}
    (hx_min : ∀ ω t, 1 ≤ t →
      x t ω ∈ X ∧ IsMinOn (droInnerVal f (ciAmbiguitySetSeq Xobs δ t ω)) X (x t ω)) :
    ∀ᵐ ω ∂μ, ∀ xStar, MapClusterPt xStar atTop (fun t ↦ x t ω) →
      xStar ∈ X ∧ IsMinOn (fun y ↦ expectedObj f y pStar) X xStar := by
  have hS : Nonempty S := nonempty_of_mem_probSimplex hpStar
  filter_upwards [lem_conv_of_distr_ci_seq hXobs h_indep hpStar hlaw hδ0 hδ1]
    with ω hrad xStar hxStar
  exact isMinOn_of_mapClusterPt_of_tendsto_ambRadiusToTrue hX_comp hf_cont hpStar
    (Eventually.of_forall fun t ↦ ciAmbiguitySetSeq_nonempty Xobs hδ0 hδ1 t ω)
    (Eventually.of_forall fun t ↦ ciAmbiguitySetSeq_subset_probSimplex Xobs δ t ω) hrad
    (eventually_atTop.mpr ⟨1, fun t ht ↦ (hx_min ω t ht).1⟩)
    (eventually_atTop.mpr ⟨1, fun t ht ↦ (hx_min ω t ht).2⟩) hxStar

/-- Shifted-index unconditional convergence of optimal solutions (`\label{thm:soln_conv}`) for
`ciAmbiguitySetSeq Xobs δ` along `IsDroOverTimeSeq`. -/
theorem thm_soln_conv_shift_ci_seq {Ω χ S : Type*} [MeasurableSpace Ω] [TopologicalSpace χ]
    [T2Space χ] [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : χ → S → ℝ} {X : Set χ}
    (hX_comp : IsCompact X) (hf_cont : ∀ s, ContinuousOn (fun y ↦ f y s) X)
    {Xobs : ℕ → Ω → S} (hXobs : ∀ k, Measurable (Xobs k)) (h_indep : iIndepFun Xobs μ)
    {pStar : S → ℝ} (hpStar : pStar ∈ probSimplex S)
    (hlaw : ∀ k s, μ.real {ω | Xobs k ω = s} = pStar s)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) {x : ℕ → Ω → χ}
    (hSeq : IsDroOverTimeSeq f X (ciAmbiguitySetSeq Xobs δ) x) :
    ∀ᵐ ω ∂μ, ∀ xStar, MapClusterPt xStar atTop (fun t ↦ x t ω) →
      xStar ∈ X ∧ IsMinOn (fun y ↦ expectedObj f y pStar) X xStar := by
  have hS : Nonempty S := nonempty_of_mem_probSimplex hpStar
  have hsub1 : Tendsto (fun t : ℕ ↦ t - 1) atTop atTop :=
    tendsto_atTop_atTop.mpr fun N ↦ ⟨N + 1, fun _ ht ↦ by omega⟩
  filter_upwards [lem_conv_of_distr_ci_seq hXobs h_indep hpStar hlaw hδ0 hδ1]
    with ω hrad xStar hxStar
  exact isMinOn_of_mapClusterPt_of_tendsto_ambRadiusToTrue
    (P := fun t ↦ ciAmbiguitySetSeq Xobs δ (t - 1) ω) hX_comp hf_cont hpStar
    (Eventually.of_forall fun t ↦ ciAmbiguitySetSeq_nonempty Xobs hδ0 hδ1 (t - 1) ω)
    (Eventually.of_forall fun t ↦ ciAmbiguitySetSeq_subset_probSimplex Xobs δ (t - 1) ω)
    (hrad.comp hsub1)
    (eventually_atTop.mpr ⟨1, fun t ht ↦ (hSeq ω t ht).1⟩)
    (eventually_atTop.mpr ⟨1, fun t ht ↦ (hSeq ω t ht).2⟩) hxStar

end EmpiricalCIRegretAndConvergence

end Papers.arxiv_2304_05377

end
