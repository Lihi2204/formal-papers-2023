module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Łukasz Stępień, "Adaptive step-size control
   for global approximation of SDEs driven by countably dimensional Wiener process",
   arXiv:2303.13171 (v1), https://arxiv.org/abs/2303.13171. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_13171.LowerBounds

/-!
# Asymptotically Optimal Algorithm in the Equidistant Class $\chi_{eq}^{\bar{M}}$ (Section 4.1)

This module formalizes Section 4.1 (`\label{sec:equidistant}`, equations `(22)`–`(26)`) of
Łukasz Stępień, *Adaptive step-size control for global approximation of SDEs driven by countably
dimensional Wiener process* (`arXiv:2303.13171v1`, submitted 2023-03-23) under standard Lean
axioms:

1. **Equidistant piecewise-linear Euler method (`equidistantEulerMethod`)**: for any truncation
   sequence `M ∈ admissibleTruncations δ`, constructs the implementable algorithm
   $X_{M_n^*, n}^{Eq*} \in \chi_{eq}$ on the equidistant partition `equidistantMesh` via
   `eulerInterpMap`, and proves `isEquidistant_equidistantEulerMethod`.
2. **Sharp asymptotic error analysis**: proves equations `\label{eq:equiv_optimal_1}`
   (`equiv_optimal_1`), `\label{eq:equiv_optimal_2}` (`equiv_optimal_2`), and
   `\label{eq:eq_limit_final}` (`eq_limit_final`), establishing
   $\lim_{n \to \infty} n^{1/2} \|X - X_{M_n^*, n}^{Eq*}\|_2 = \mathcal{C}_{eq}$.
3. **Asymptotic optimality in $\chi_{eq}^{\bar{M}}$**: proves `equidistantEulerMethod_asympEq`
   (`main.tex:535`), showing that $X_{M_n^*, n}^{Eq*}$ attains the asymptotic constant
   $(M_n^*)^{1/2} \mathcal{C}_{eq}$ whenever $\sigma \not\equiv 0$ on $[0, T]$.

## Main declarations

* `Papers.arxiv_2303_13171.memLp_prod_eulerInterpMap`,
  `Papers.arxiv_2303_13171.l2ProcessNorm_sub_eulerInterpMap_eq`
* `Papers.arxiv_2303_13171.equidistantMesh`,
  `Papers.arxiv_2303_13171.equidistantEulerMethod`,
  `Papers.arxiv_2303_13171.isEquidistant_equidistantEulerMethod`
* `Papers.arxiv_2303_13171.equiv_optimal_1`,
  `Papers.arxiv_2303_13171.equiv_optimal_2`,
  `Papers.arxiv_2303_13171.eq_limit_final`,
  `Papers.arxiv_2303_13171.equidistantEulerMethod_asympEq`

## Source correspondence

* `main.tex` (`arXiv:2303.13171v1`, lines 491–538):
  * `\label{euler_eq_scheme}`: `equidistantMesh`, `equidistantEulerMethod`.
  * `\label{eq:equiv_optimal_1}`: `equiv_optimal_1`.
  * `\label{eq:equiv_optimal_2}`: `equiv_optimal_2`.
  * `\label{eq:eq_limit_final}`: `eq_limit_final`, `equidistantEulerMethod_asympEq`.

## Formalization Notes

None.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2303_13171

/-! ### Section 1: Shared $L^2(\Omega \times [0, T])$ helpers for `eulerInterpMap` -/

section InterpMapHelpers

/-- Product-$L^2(\Omega \times (0, T])$ membership of `eulerInterpMap` on `gridWienerVec`. -/
theorem memLp_prod_eulerInterpMap {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℕ → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsNormalCylindricalBrownian ℱ W P) {T C₁ C₂ : ℝ} {δ : ℕ → ℝ}
    {a : ℝ → ℝ → ℝ} {σ : ℝ → SeqL2} (ha : DriftHypotheses T C₁ a)
    (hσ : DiffusionHypotheses T C₂ δ σ) (x₀ : ℝ) (M : ℕ) (π : TimePartition T) :
    MemLp (fun p : Ω × ℝ ↦
      eulerInterpMap a σ x₀ M π (gridWienerVec W M π.steps π.grid p.1, p.2)) 2
      (P.prod (volume.restrict (Ioc 0 T))) := by
  refine (memLp_prod_eulerInterp hW ha hσ x₀ M π).ae_eq ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae
    (eulerInterp_ae_eq_eulerInterpMap hW a σ x₀ M π),
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)] with p hp hpt
  exact hp p.2 (Ioc_subset_Icc_self hpt)

/-- Product-$L^2$ norm invariance when replacing `eulerInterpMap (gridWienerVec ..., t)` by
`eulerInterp`. -/
theorem l2ProcessNorm_sub_eulerInterpMap_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℕ → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsNormalCylindricalBrownian ℱ W P) {T C₁ C₂ : ℝ} {δ : ℕ → ℝ}
    {a : ℝ → ℝ → ℝ} {σ : ℝ → SeqL2} (ha : DriftHypotheses T C₁ a)
    (hσ : DiffusionHypotheses T C₂ δ σ) (x₀ : ℝ) (M : ℕ) (π : TimePartition T)
    {Z : ℝ → Ω → ℝ}
    (hZ : MemLp (fun p : Ω × ℝ ↦ Z p.2 p.1) 2 (P.prod (volume.restrict (Ioc 0 T)))) :
    l2ProcessNorm P T (fun t ω ↦
      Z t ω - eulerInterpMap a σ x₀ M π (gridWienerVec W M π.steps π.grid ω, t)) =
      l2ProcessNorm P T (fun t ω ↦ Z t ω - eulerInterp W a σ x₀ M π t ω) := by
  have := hW.isProbabilityMeasure
  have h1 := memLp_prod_eulerInterpMap hW ha hσ x₀ M π
  have h2 := memLp_prod_eulerInterp hW ha hσ x₀ M π
  rw [l2ProcessNorm_def, l2ProcessNorm_def,
    l2ProcessNormSq_eq_integral_prod hσ.pos_T.le (hZ.sub h1),
    l2ProcessNormSq_eq_integral_prod hσ.pos_T.le (hZ.sub h2)]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae
    (eulerInterp_ae_eq_eulerInterpMap hW a σ x₀ M π),
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)] with p hp hpt
  rw [hp p.2 (Ioc_subset_Icc_self hpt)]

/-- Reverse triangle inequality in `l2ProcessNorm`: `|‖X - Z‖₂ - ‖Y - Z‖₂| ≤ ‖X - Y‖₂`. -/
theorem abs_l2ProcessNorm_sub_sub_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {T : ℝ} (hT : 0 ≤ T)
    {X Y Z : ℝ → Ω → ℝ}
    (hX : MemLp (fun p : Ω × ℝ ↦ X p.2 p.1) 2 (P.prod (volume.restrict (Ioc 0 T))))
    (hY : MemLp (fun p : Ω × ℝ ↦ Y p.2 p.1) 2 (P.prod (volume.restrict (Ioc 0 T))))
    (hZ : MemLp (fun p : Ω × ℝ ↦ Z p.2 p.1) 2 (P.prod (volume.restrict (Ioc 0 T)))) :
    |l2ProcessNorm P T (fun t ω ↦ X t ω - Z t ω) -
        l2ProcessNorm P T (fun t ω ↦ Y t ω - Z t ω)| ≤
      l2ProcessNorm P T (fun t ω ↦ X t ω - Y t ω) := by
  rw [abs_sub_le_iff]
  refine ⟨?_, ?_⟩
  · have htri := l2ProcessNorm_sub_le hT (X := X) (Y := Y) (Z := Z) (hX.sub hY) (hY.sub hZ)
    linarith
  · have htri := l2ProcessNorm_sub_le hT (X := Y) (Y := X) (Z := Z) (hY.sub hX) (hX.sub hZ)
    rw [l2ProcessNorm_sub_comm P T Y X] at htri
    linarith

end InterpMapHelpers

/-! ### Section 2: Equidistant Euler-bridge method and Section 4.1 optimality -/

section EquidistantOptimality

/-- Equidistant partition $\Delta_{\max(1, n)}^{eq}$ of `[0, T]`, coinciding with $\Delta_n^{eq}$
for every `n ≥ 1`. -/
noncomputable def equidistantMesh {T : ℝ} (hT : 0 < T) (n : ℕ) : TimePartition T :=
  equidistantPartition hT (max 1 n) (lt_of_lt_of_le Nat.one_pos (le_max_left 1 n))

/-- Step count of `equidistantMesh hT n` equals `max 1 n`. -/
@[simp, grind =]
theorem equidistantMesh_steps {T : ℝ} (hT : 0 < T) (n : ℕ) :
    (equidistantMesh hT n).steps = max 1 n := by
  rw [equidistantMesh, equidistantPartition_steps]

/-- Grid node formula for `equidistantMesh hT n`. -/
@[simp, grind =]
theorem equidistantMesh_grid {T : ℝ} (hT : 0 < T) (n j : ℕ) :
    (equidistantMesh hT n).grid j = T * (j : ℝ) / ((max 1 n : ℕ) : ℝ) := by
  rw [equidistantMesh, equidistantPartition_grid]

/-- Implementable piecewise-linear equidistant Euler method $X_{M_n^*, n}^{Eq*} \in \chi_{eq}$
(`main.tex`, Section 4.1, lines 494–509). -/
noncomputable def equidistantEulerMethod {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℕ → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsNormalCylindricalBrownian ℱ W P) {T C₁ C₂ : ℝ} {δ : ℕ → ℝ}
    {a : ℝ → ℝ → ℝ} {σ : ℝ → SeqL2} (ha : DriftHypotheses T C₁ a)
    (hσ : DiffusionHypotheses T C₂ δ σ) (x₀ : ℝ)
    (M : ℕ → ℕ) (hM : M ∈ admissibleTruncations δ) :
    AdmissibleMethod W P T δ where
  M := M
  π := fun n ↦ equidistantMesh hσ.pos_T n
  Φ := fun n ↦ eulerInterpMap a σ x₀ (M n) (equidistantMesh hσ.pos_T n)
  mem_trunc := hM
  steps_bounds := ⟨1, zero_lt_one, 1, zero_lt_one, 1, fun n hn ↦ by
    have hsteps : (equidistantMesh hσ.pos_T n).steps = n := by
      rw [equidistantMesh_steps, max_eq_right hn]
    rw [hsteps, one_mul, one_mul]
    have hn_real : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    exact ⟨Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩, le_rfl⟩⟩
  measurable_Φ := fun n ↦ measurable_eulerInterpMap ha σ x₀ (M n) (equidistantMesh hσ.pos_T n)
  memLp_eval := fun n ↦ memLp_prod_eulerInterpMap hW ha hσ x₀ (M n) (equidistantMesh hσ.pos_T n)

/-- `equidistantEulerMethod` belongs to the equidistant subclass $\chi_{eq}$. -/
theorem isEquidistant_equidistantEulerMethod {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℕ → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsNormalCylindricalBrownian ℱ W P) {T C₁ C₂ : ℝ} {δ : ℕ → ℝ}
    {a : ℝ → ℝ → ℝ} {σ : ℝ → SeqL2} (ha : DriftHypotheses T C₁ a)
    (hσ : DiffusionHypotheses T C₂ δ σ) (x₀ : ℝ)
    (M : ℕ → ℕ) (hM : M ∈ admissibleTruncations δ) :
    (equidistantEulerMethod hW ha hσ x₀ M hM).IsEquidistant hσ.pos_T := by
  rw [AdmissibleMethod.isEquidistant_iff]
  exact ⟨0, fun n _ j _ ↦ by simp [equidistantEulerMethod]⟩

/-- Equation `(23)` (`\label{eq:equiv_optimal_1}`, `main.tex:511-513`): reverse triangle inequality
comparing `‖X - X^{Eq*}‖₂` with `‖X̃^{E, eq} - X^{Eq*}‖₂`. -/
theorem equiv_optimal_1 {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℕ → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsNormalCylindricalBrownian ℱ W P) {T C₁ C₂ : ℝ} {δ : ℕ → ℝ}
    {a : ℝ → ℝ → ℝ} {σ : ℝ → SeqL2} (ha : DriftHypotheses T C₁ a)
    (hσ : DiffusionHypotheses T C₂ δ σ) (x₀ : ℝ)
    (M : ℕ → ℕ) (hM : M ∈ admissibleTruncations δ) (n : ℕ) :
    let π_n := equidistantMesh hσ.pos_T n
    let alg := equidistantEulerMethod hW ha hσ x₀ M hM
    Real.sqrt (n : ℝ) *
      |l2ProcessNorm P T (fun t ω ↦ sol ℱ W P T a σ x₀ t ω - alg.eval n t ω) -
        l2ProcessNorm P T
          (fun t ω ↦ eulerProcess W a σ x₀ (M n) π_n t ω - eulerInterp W a σ x₀ (M n) π_n t ω)| ≤
      Real.sqrt (n : ℝ) *
        l2ProcessNorm P T
          (fun t ω ↦ sol ℱ W P T a σ x₀ t ω - eulerProcess W a σ x₀ (M n) π_n t ω) := by
  have := hW.isProbabilityMeasure
  intro π_n alg
  have hX := memLp_prod_sol hW ha hσ x₀
  have hE := memLp_prod_eulerProcess hW ha hσ x₀ (M n) π_n
  have hI := memLp_prod_eulerInterp hW ha hσ x₀ (M n) π_n
  have heval_eq : l2ProcessNorm P T (fun t ω ↦ sol ℱ W P T a σ x₀ t ω - alg.eval n t ω) =
      l2ProcessNorm P T
        (fun t ω ↦ sol ℱ W P T a σ x₀ t ω - eulerInterp W a σ x₀ (M n) π_n t ω) := by
    have hfn : (fun t ω ↦ sol ℱ W P T a σ x₀ t ω - alg.eval n t ω) =
        fun t ω ↦ sol ℱ W P T a σ x₀ t ω -
          eulerInterpMap a σ x₀ (M n) π_n (gridWienerVec W (M n) π_n.steps π_n.grid ω, t) := by
      ext t ω; simp [alg, equidistantEulerMethod, π_n]
    rw [hfn]
    exact l2ProcessNorm_sub_eulerInterpMap_eq hW ha hσ x₀ (M n) π_n hX
  rw [heval_eq]
  exact mul_le_mul_of_nonneg_left (abs_l2ProcessNorm_sub_sub_le hσ.pos_T.le hX hE hI)
    (Real.sqrt_nonneg _)

/-- Equation `(24)` (`\label{eq:equiv_optimal_2}`, `main.tex:515-520`): quantitative $O(n^{-1/2} +
n^{1/2} \delta(M_n^*))$ bound on the scaled norm discrepancy. -/
theorem equiv_optimal_2 {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℕ → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsNormalCylindricalBrownian ℱ W P) {T C₁ C₂ : ℝ} {δ : ℕ → ℝ}
    {a : ℝ → ℝ → ℝ} {σ : ℝ → SeqL2} (ha : DriftHypotheses T C₁ a)
    (hσ : DiffusionHypotheses T C₂ δ σ) (x₀ : ℝ)
    (M : ℕ → ℕ) (hM : M ∈ admissibleTruncations δ) :
    ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, 1 ≤ n →
      let π_n := equidistantMesh hσ.pos_T n
      let alg := equidistantEulerMethod hW ha hσ x₀ M hM
      Real.sqrt (n : ℝ) *
        |l2ProcessNorm P T (fun t ω ↦ sol ℱ W P T a σ x₀ t ω - alg.eval n t ω) -
          l2ProcessNorm P T
            (fun t ω ↦ eulerProcess W a σ x₀ (M n) π_n t ω -
              eulerInterp W a σ x₀ (M n) π_n t ω)| ≤
        K * T / Real.sqrt (n : ℝ) + K * Real.sqrt (n : ℝ) * δ (M n) := by
  obtain ⟨K₀, hK₀_pos, hK₀⟩ := l2ProcessNorm_sol_sub_eulerProcess_le hW ha hσ x₀
  let K : ℝ := Real.sqrt T * K₀
  have hK_pos : 0 < K := by positivity [hσ.pos_T]
  refine ⟨K, hK_pos, fun n hn ↦ ?_⟩
  intro π_n alg
  have h1 := equiv_optimal_1 hW ha hσ x₀ M hM n
  have h2 := mul_le_mul_of_nonneg_left (hK₀ (M n) π_n) (Real.sqrt_nonneg (n : ℝ))
  have hmesh : π_n.meshSize = T / (n : ℝ) := by
    dsimp only [π_n, equidistantMesh]
    rw [equidistantPartition_meshSize, max_eq_right hn]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have halg_id : Real.sqrt (n : ℝ) * (Real.sqrt T * K₀ * (T / (n : ℝ) + δ (M n))) =
      K * T / Real.sqrt (n : ℝ) + K * Real.sqrt (n : ℝ) * δ (M n) := by
    dsimp only [K]
    have hsq2 : (Real.sqrt (n : ℝ)) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
    nth_rw 2 [← hsq2]
    field_simp [hsqn_pos.ne']
  rw [hmesh] at h2
  exact h1.trans (halg_id ▸ h2)

/-- Equation `(25)` (`\label{eq:eq_limit_final}`, `main.tex:526-532`): exact asymptotic limit
$\lim_{n \to \infty} n^{1/2} \|X - X_{M_n^*, n}^{Eq*}\|_2 = \mathcal{C}_{eq}$. -/
theorem eq_limit_final {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℕ → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsNormalCylindricalBrownian ℱ W P) {T C₁ C₂ : ℝ} {δ : ℕ → ℝ}
    {a : ℝ → ℝ → ℝ} {σ : ℝ → SeqL2} (ha : DriftHypotheses T C₁ a)
    (hσ : DiffusionHypotheses T C₂ δ σ) (x₀ : ℝ)
    (M : ℕ → ℕ) (hM : M ∈ admissibleTruncations δ) :
    Tendsto (fun n : ℕ ↦
        Real.sqrt (n : ℝ) * l2ProcessNorm P T
          (fun t ω ↦ eulerProcess W a σ x₀ (M n) (equidistantMesh hσ.pos_T n) t ω -
            eulerInterp W a σ x₀ (M n) (equidistantMesh hσ.pos_T n) t ω))
      atTop (𝓝 (constEq T σ)) ∧
    Tendsto (fun n : ℕ ↦
        Real.sqrt (n : ℝ) * l2ProcessNorm P T
          (fun t ω ↦ sol ℱ W P T a σ x₀ t ω -
            (equidistantEulerMethod hW ha hσ x₀ M hM).eval n t ω))
      atTop (𝓝 (constEq T σ)) := by
  let π_n (n : ℕ) := equidistantMesh hσ.pos_T n
  have hbridge_lim : Tendsto (fun n : ℕ ↦
      Real.sqrt (n : ℝ) * l2ProcessNorm P T
        (fun t ω ↦ eulerProcess W a σ x₀ (M n) (π_n n) t ω -
          eulerInterp W a σ x₀ (M n) (π_n n) t ω))
      atTop (𝓝 (constEq T σ)) := by
    let R_n (n : ℕ) : ℝ := ∑ j ∈ range (π_n n).steps,
      ‖projL2 (M n) (σ ((π_n n).grid j))‖ ^ 2 * ((π_n n).grid (j + 1) - (π_n n).grid j)
    have hR_lim : Tendsto R_n atTop (𝓝 (∫ s in (0 : ℝ)..T, ‖σ s‖ ^ 2)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      have hδM_lim : Tendsto (fun n ↦ δ (M n)) atTop (𝓝 0) :=
        hσ.decay.tendsto.comp (mem_admissibleTruncations_iff.mp hM).2.1
      have hinv_lim : Tendsto (fun n : ℕ ↦ T * ((max 1 n : ℕ) : ℝ)⁻¹) atTop (𝓝 0) := by
        have hmax_top : Tendsto (fun n : ℕ ↦ ((max 1 n : ℕ) : ℝ)) atTop atTop :=
          tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (le_max_right 1) tendsto_id)
        simpa using (tendsto_inv_atTop_zero.comp hmax_top).const_mul T
      have hrem_lim : Tendsto (fun n : ℕ ↦
          2 * C₂ ^ 2 * (1 + T) * T * (T * ((max 1 n : ℕ) : ℝ)⁻¹ + δ (M n))) atTop (𝓝 0) := by
        simpa using (hinv_lim.add hδM_lim).const_mul (2 * C₂ ^ 2 * (1 + T) * T)
      obtain ⟨N, hN⟩ := eventually_atTop.mp (hrem_lim.eventually (Iio_mem_nhds hε))
      refine ⟨N, fun n hn ↦ ?_⟩
      have hstep_bd : ∀ j < (π_n n).steps,
          (π_n n).grid (j + 1) - (π_n n).grid j ≤ T * ((max 1 n : ℕ) : ℝ)⁻¹ := by
        intro j hj
        refine ((π_n n).step_le_meshSize hj).trans ?_
        dsimp only [π_n, equidistantMesh]
        rw [equidistantPartition_meshSize, div_eq_mul_inv]
      have hbd := norm_sq_sum_projL2_sub_integral_le hσ (π_n n).grid_zero (π_n n).grid_last
        (π_n n).monotoneOn hstep_bd (M n)
      rw [Real.dist_eq]
      exact hbd.trans_lt (hN n hn)
    have hprod_lim : Tendsto (fun n : ℕ ↦ (T / 6) * R_n n) atTop
        (𝓝 ((T / 6) * ∫ s in (0 : ℝ)..T, ‖σ s‖ ^ 2)) := hR_lim.const_mul (T / 6)
    have hsqrt_lim : Tendsto (fun n : ℕ ↦ Real.sqrt ((T / 6) * R_n n)) atTop
        (𝓝 (Real.sqrt ((T / 6) * ∫ s in (0 : ℝ)..T, ‖σ s‖ ^ 2))) :=
      (Real.continuous_sqrt.continuousAt.tendsto.comp hprod_lim).congr fun _ ↦ rfl
    have hceq : Real.sqrt ((T / 6) * ∫ s in (0 : ℝ)..T, ‖σ s‖ ^ 2) = constEq T σ := by
      rw [constEq_def, Real.sqrt_mul (by positivity [hσ.pos_T.le])]
    rw [hceq] at hsqrt_lim
    refine hsqrt_lim.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [l2ProcessNorm_def, l2ProcessNormSq_eulerProcess_sub_eulerInterp hW,
      ← Real.sqrt_mul hn_pos.le]
    congr 1
    have hsteps : (π_n n).steps = n := by rw [equidistantMesh_steps, max_eq_right hn]
    have hdt : ∀ j ∈ range (π_n n).steps,
        (π_n n).grid (j + 1) - (π_n n).grid j = T / (n : ℝ) := by
      intro j hj
      dsimp only [π_n]
      rw [equidistantMesh_grid, equidistantMesh_grid, max_eq_right hn]
      push_cast
      field_simp [hn_pos.ne']
      ring
    dsimp only [R_n]
    rw [← mul_assoc, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [hdt j hj]
    field_simp [hn_pos.ne']
  refine ⟨hbridge_lim, ?_⟩
  obtain ⟨K, hK_pos, hK⟩ := equiv_optimal_2 hW ha hσ x₀ M hM
  have hsqrt_top : Tendsto (fun n : ℕ ↦ Real.sqrt (n : ℝ)) atTop atTop := by
    have h1 : Tendsto (fun x : ℝ ↦ Real.sqrt x) atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro b
      refine ⟨max 0 b ^ 2, fun x hx ↦ ?_⟩
      calc b ≤ max 0 b := le_max_right 0 b
        _ = Real.sqrt (max 0 b ^ 2) := (Real.sqrt_sq (le_max_left 0 b)).symm
        _ ≤ Real.sqrt x := Real.sqrt_le_sqrt hx
    exact h1.comp tendsto_natCast_atTop_atTop
  have hrhs_lim : Tendsto (fun n : ℕ ↦
      K * T / Real.sqrt (n : ℝ) + K * Real.sqrt (n : ℝ) * δ (M n)) atTop (𝓝 0) := by
    have hp1 : Tendsto (fun n : ℕ ↦ K * T * (Real.sqrt (n : ℝ))⁻¹) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.comp hsqrt_top).const_mul (K * T)
    have hp2 : Tendsto (fun n : ℕ ↦ K * (Real.sqrt (n : ℝ) * δ (M n))) atTop (𝓝 0) := by
      simpa using (mem_admissibleTruncations_iff.mp hM).2.2.const_mul K
    simpa [div_eq_mul_inv, mul_assoc] using hp1.add hp2
  have hdiff_zero : Tendsto (fun n : ℕ ↦
      Real.sqrt (n : ℝ) * l2ProcessNorm P T
        (fun t ω ↦ sol ℱ W P T a σ x₀ t ω -
          (equidistantEulerMethod hW ha hσ x₀ M hM).eval n t ω) -
      Real.sqrt (n : ℝ) * l2ProcessNorm P T
        (fun t ω ↦ eulerProcess W a σ x₀ (M n) (π_n n) t ω -
          eulerInterp W a σ x₀ (M n) (π_n n) t ω)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hrhs_lim
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact hK n hn
  simpa using hdiff_zero.add hbridge_lim

/-- Asymptotic optimality of `equidistantEulerMethod` in $\chi_{eq}^{\bar{M}}$ (`main.tex:535`):
when $\sigma \not\equiv 0$ on $[0, T]$,
`√(methodCost ...) * ‖X - X^{Eq*}_n‖₂ ≈ √(M_n) * constEq T σ`. -/
theorem equidistantEulerMethod_asympEq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℕ → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsNormalCylindricalBrownian ℱ W P) {T C₁ C₂ : ℝ} {δ : ℕ → ℝ}
    {a : ℝ → ℝ → ℝ} {σ : ℝ → SeqL2} (ha : DriftHypotheses T C₁ a)
    (hσ : DiffusionHypotheses T C₂ δ σ) (x₀ : ℝ)
    (hσ_ne : ∃ t ∈ Icc 0 T, σ t ≠ 0) (M : ℕ → ℕ) (hM : M ∈ admissibleTruncations δ) :
    let alg := equidistantEulerMethod hW ha hσ x₀ M hM
    AsympEq (fun n ↦ Real.sqrt (methodCost T σ alg n) *
        l2ProcessNorm P T (fun t ω ↦ sol ℱ W P T a σ x₀ t ω - alg.eval n t ω))
      (fun n ↦ Real.sqrt (M n : ℝ) * constEq T σ) := by
  intro alg
  have hc_pos : 0 < constEq T σ := (constEq_pos_iff hσ).mpr hσ_ne
  have hM_pos : ∀ᶠ n in atTop, 1 ≤ M n :=
    (mem_admissibleTruncations_iff.mp hM).2.1.eventually_ge_atTop 1
  have hb_pos : ∀ᶠ n in atTop, 0 < Real.sqrt (M n : ℝ) * constEq T σ := by
    filter_upwards [hM_pos] with n hn
    have : (0 : ℝ) < (M n : ℝ) := Nat.cast_pos.mpr (by omega)
    positivity
  rw [asympEq_iff]
  refine ⟨hb_pos, ?_⟩
  have hlim := (eq_limit_final hW ha hσ x₀ M hM).2
  have hquot : Tendsto (fun n : ℕ ↦
      (Real.sqrt (n : ℝ) *
        l2ProcessNorm P T (fun t ω ↦ sol ℱ W P T a σ x₀ t ω - alg.eval n t ω)) /
        constEq T σ) atTop (𝓝 1) := by
    simpa [div_self hc_pos.ne'] using hlim.div_const (constEq T σ)
  refine hquot.congr' ?_
  filter_upwards [hM_pos, eventually_ge_atTop 1] with n hM1 hn1
  have hM_real : (0 : ℝ) < (M n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqM_ne : Real.sqrt (M n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hM_real).ne'
  have hsteps : (alg.π n).steps = n := by
    simp [alg, equidistantEulerMethod, max_eq_right hn1]
  rw [methodCost_of_exists_ne_zero hσ_ne]
  change (Real.sqrt (n : ℝ) *
      l2ProcessNorm P T (fun t ω ↦ sol ℱ W P T a σ x₀ t ω - alg.eval n t ω)) /
      constEq T σ =
    (Real.sqrt ((M n : ℝ) * ((alg.π n).steps : ℝ)) *
      l2ProcessNorm P T (fun t ω ↦ sol ℱ W P T a σ x₀ t ω - alg.eval n t ω)) /
      (Real.sqrt (M n : ℝ) * constEq T σ)
  rw [hsteps, Real.sqrt_mul hM_real.le, mul_assoc, mul_div_mul_left _ _ hsqM_ne]

end EquidistantOptimality

end Papers.arxiv_2303_13171
