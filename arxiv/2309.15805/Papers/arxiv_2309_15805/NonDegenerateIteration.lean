module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anar Assanova, Elmira Bakirova, Roza
   Uteshova, "Novel approach for solving multipoint boundary value problem for
   integro-differential equation", arXiv:2309.15805, https://arxiv.org/abs/2309.15805. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_15805.DegenerateWellPosedness

import Mathlib.Topology.MetricSpace.Sequences
import TauCeti.Analysis.Matrix.Normed

/-!
# Iterative Approximation Process and Well-Posedness Equivalence (Section 4)

Formalization of Section 4 (`main.tex`, lines 625–729):

1. **Canonical degenerate-kernel solver and residual-corrected iteration (Equations (4.2)–(4.5))**:
   given a well-posed `ε`-approximating degenerate-kernel multipoint problem (2.1)–(2.2), the
   canonical solution operator `degSolve`, residual-corrected forcing `iterForcing`, and iterative
   sequence `iterSeq` (`x^{(0)}, x^{(1)}, …`).
2. **Convergence and geometric error bound (Theorem 4.1, Equations (4.6)–(4.9))**:
   when `q_k^ε = C_k · ε < 1`, the sequence `x^{(i)}` converges uniformly on `[0, T]` to the unique
   classical solution `x*` of the general Fredholm integro-differential problem (1.1)–(1.2) with
   `‖x* - x^{(i)}‖_1 ≤ (1 - q_k^ε)⁻¹ (q_k^ε)^i C_k max(‖f‖_1, ‖d‖)`.
3. **Explicit well-posedness constant for (1.1)–(1.2) (Theorem 4.2)**:
   when `Δ_m ∈ σ(k, [0, T])`, `Q_*(Δ_m)` is invertible, and `δ_k^ε = 𝒩(k, Δ_m) · ε < 1`, problem
   (1.1)–(1.2) is well-posed with explicit constant `C = (1 - δ_k^ε)⁻¹ 𝒩(k, Δ_m)`.
4. **Necessary and sufficient well-posedness criterion (Theorem 4.3, Equation (4.10))**:
   the general problem (1.1)–(1.2) is well-posed if and only if there exists an `ε`-approximating
   well-posed degenerate-kernel problem (2.1)–(2.2) with constant `C_k` satisfying `C_k · ε < 1`.
5. **Non-vacuous concrete instantiation**:
   verification of `IsGeneralWellPosed` on a concrete 2-dimensional multipoint problem on `[0, 1]`.

## Main declarations

* `Papers.arxiv_2309_15805.degSolve`,
  `Papers.arxiv_2309_15805.isDegenerateSolution_degSolve`,
  `Papers.arxiv_2309_15805.degSolve_eq_of_isDegenerateSolution`,
  `Papers.arxiv_2309_15805.norm_degSolve_le`:
  canonical solver for well-posed degenerate-kernel problems (2.1)–(2.2).
* `Papers.arxiv_2309_15805.iterForcing`,
  `Papers.arxiv_2309_15805.iterForcing_apply`,
  `Papers.arxiv_2309_15805.norm_iterForcing_sub_le`:
  residual-corrected forcing and Lipschitz contraction estimate (Equations (4.2), (4.4)).
* `Papers.arxiv_2309_15805.iterSeq`,
  `Papers.arxiv_2309_15805.iterSeq_zero`,
  `Papers.arxiv_2309_15805.iterSeq_succ`,
  `Papers.arxiv_2309_15805.isDegenerateSolution_iterSeq_succ`:
  iterative approximation sequence `x^{(i)}` (Step 0 and Step `i`).
* `Papers.arxiv_2309_15805.theorem_4_1`:
  convergence and geometric error bound (Theorem 4.1, Equations (4.6)–(4.9)).
* `Papers.arxiv_2309_15805.theorem_4_2`:
  explicit well-posedness constant `C = (1 - 𝒩(k, Δ_m) ε)⁻¹ 𝒩(k, Δ_m)` (Theorem 4.2).
* `Papers.arxiv_2309_15805.theorem_4_3`:
  equivalence between well-posedness of (1.1)–(1.2) and contractively well-posed degenerate
  approximations (Theorem 4.3, Equation (4.10)).
* `Papers.arxiv_2309_15805.nonvacuous_example_wellPosed`:
  concrete non-vacuous instantiation on `n = 2`, `T = 1`.

## Source correspondence

- Section 4, Equations (4.2)–(4.5) (`main.tex`, lines 636–656):
  `Papers.arxiv_2309_15805.degSolve`,
  `Papers.arxiv_2309_15805.iterForcing`,
  `Papers.arxiv_2309_15805.iterSeq`.
- Section 4, Theorem 4.1, Equations (4.6)–(4.9) (`main.tex`, lines 661–685):
  `Papers.arxiv_2309_15805.theorem_4_1`.
- Section 4, Theorem 4.2 (`main.tex`, lines 689–703):
  `Papers.arxiv_2309_15805.theorem_4_2`.
- Section 4, Theorem 4.3, Equation (4.10) (`main.tex`, lines 707–729):
  `Papers.arxiv_2309_15805.theorem_4_3`.

## Formalization Notes

None.
-/

public section

open scoped Matrix Matrix.Norms.Operator Topology

namespace Papers.arxiv_2309_15805

/-! ### Internal Linearity, Integral Equivalence, and Contraction Helpers -/

section IterationHelpers

private theorem continuous_finset_sum_it {ι X E : Type*} [TopologicalSpace X] [AddCommMonoid E]
    [TopologicalSpace E] [ContinuousAdd E] (s : Finset ι) {f : ι → X → E}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem tendsto_finset_sum_it {ι E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    [ContinuousAdd E] (s : Finset ι) {f : ι → ℕ → E} {a : ι → E}
    (hf : ∀ i ∈ s, Filter.Tendsto (f i) Filter.atTop (nhds (a i))) :
    Filter.Tendsto (fun n ↦ ∑ i ∈ s, f i n) Filter.atTop (nhds (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert x s hx ih =>
    simp_rw [Finset.sum_insert hx]
    exact (hf x (Finset.mem_insert_self x s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem tendsto_eval_of_tendsto_cmap {α β : Type*} [TopologicalSpace α]
    [CompactSpace α] [NormedAddCommGroup β] {u : ℕ → C(α, β)} {x : C(α, β)}
    (hu : Filter.Tendsto u Filter.atTop (nhds x)) (a : α) :
    Filter.Tendsto (fun i : ℕ ↦ u i a) Filter.atTop (nhds (x a)) :=
  tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun i ↦ ContinuousMap.norm_coe_le_norm (u i - x) a)
      (tendsto_iff_norm_sub_tendsto_zero.mp hu))

private theorem continuous_kernelMulVec_it {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (R : C(Set.Icc 0 T × Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ))
    (x : C(Set.Icc 0 T, Fin n → ℝ)) :
    Continuous fun q : Set.Icc 0 T × ℝ ↦
      R (q.1, Set.projIcc 0 T hT q.2) *ᵥ extendVec hT x q.2 := by
  refine continuous_pi fun i ↦ ?_
  simp only [Matrix.mulVec, dotProduct]
  refine continuous_finset_sum_it Finset.univ fun j _ ↦ ?_
  have hRij : Continuous fun q : Set.Icc 0 T × ℝ ↦
      R (q.1, Set.projIcc 0 T hT q.2) i j :=
    (continuous_apply j).comp ((continuous_apply i).comp
      (R.continuous.comp (continuous_fst.prodMk (continuous_projIcc.comp continuous_snd))))
  exact hRij.mul ((continuous_apply j).comp ((continuous_extendVec hT x).comp continuous_snd))

private theorem continuous_norm_matrix_it {n : ℕ} {X : Type*} [TopologicalSpace X]
    {f : X → Matrix (Fin n) (Fin n) ℝ} (hf : Continuous f) : Continuous fun x ↦ ‖f x‖ := by
  let _ : TopologicalSpace (Matrix (Fin n) (Fin n) ℝ) :=
    Matrix.linftyOpTopologicalSpace (Fin n) (Fin n) ℝ
  have hf' : @Continuous X (Matrix (Fin n) (Fin n) ℝ) _
      (Matrix.linftyOpTopologicalSpace (Fin n) (Fin n) ℝ) f := by
    rwa [Matrix.linftyOpTopologicalSpace_eq (Fin n) (Fin n) ℝ]
  exact hf'.norm

private noncomputable def kernelSupNorm {n : ℕ} {T : ℝ}
    (K : C(Set.Icc 0 T × Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ)) : ℝ :=
  sSup (Set.range fun q : Set.Icc 0 T × Set.Icc 0 T ↦ ‖K q‖)

private theorem norm_apply_le_kernelSupNorm {n : ℕ} {T : ℝ}
    (K : C(Set.Icc 0 T × Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ))
    (q : Set.Icc 0 T × Set.Icc 0 T) :
    ‖K q‖ ≤ kernelSupNorm K := by
  have hb : BddAbove (Set.range fun p : Set.Icc 0 T × Set.Icc 0 T ↦ ‖K p‖) :=
    (isCompact_range (continuous_norm_matrix_it K.continuous)).bddAbove
  exact le_csSup hb (Set.mem_range_self q)

private theorem kernelSupNorm_nonneg {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (K : C(Set.Icc 0 T × Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ)) :
    0 ≤ kernelSupNorm K := by
  let p₀ : Set.Icc 0 T × Set.Icc 0 T :=
    (⟨0, Set.left_mem_Icc.mpr hT⟩, ⟨0, Set.left_mem_Icc.mpr hT⟩)
  exact (norm_nonneg (K p₀)).trans (norm_apply_le_kernelSupNorm K p₀)

private def IsKernelL1Bound {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (R : C(Set.Icc 0 T × Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ)) (ε : ℝ) : Prop :=
  ∀ t : Set.Icc 0 T, (∫ τ in (0 : ℝ)..T, ‖R (t, Set.projIcc 0 T hT τ)‖) < ε

private theorem pos_of_isKernelL1Bound {n : ℕ} {T : ℝ} {hT : 0 ≤ T}
    {R : C(Set.Icc 0 T × Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ)} {ε : ℝ}
    (hR : IsKernelL1Bound hT R ε) : 0 < ε := by
  let t₀ : Set.Icc 0 T := ⟨0, Set.left_mem_Icc.mpr hT⟩
  exact (intervalIntegral.integral_nonneg hT fun _ _ ↦ norm_nonneg _).trans_lt (hR t₀)

private theorem isKernelL1Bound_sub_degenerate {n k : ℕ} {T : ℝ} {hT : 0 ≤ T}
    {K : C(Set.Icc 0 T × Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ)}
    {φ ψ : Fin k → C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ)} {ε : ℝ}
    (h : IsEpsKernelApprox hT K φ ψ ε) :
    IsKernelL1Bound hT (K - degenerateKernel φ ψ) ε := by
  rw [isEpsKernelApprox_iff] at h
  intro t
  have heq :
      (fun τ : ℝ ↦ ‖(K - degenerateKernel φ ψ) (t, Set.projIcc 0 T hT τ)‖) =
        fun τ : ℝ ↦ ‖K (t, Set.projIcc 0 T hT τ) -
          ∑ j : Fin k, φ j t * ψ j (Set.projIcc 0 T hT τ)‖ := by
    ext τ
    simp [ContinuousMap.sub_apply, degenerateKernel_apply]
  rw [heq]
  exact h t

private theorem isKernelL1Bound_degenerate_sub {n k : ℕ} {T : ℝ} {hT : 0 ≤ T}
    {K : C(Set.Icc 0 T × Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ)}
    {φ ψ : Fin k → C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ)} {ε : ℝ}
    (h : IsEpsKernelApprox hT K φ ψ ε) :
    IsKernelL1Bound hT (degenerateKernel φ ψ - K) ε := by
  rw [isEpsKernelApprox_iff] at h
  intro t
  have heq :
      (fun τ : ℝ ↦ ‖(degenerateKernel φ ψ - K) (t, Set.projIcc 0 T hT τ)‖) =
        fun τ : ℝ ↦ ‖K (t, Set.projIcc 0 T hT τ) -
          ∑ j : Fin k, φ j t * ψ j (Set.projIcc 0 T hT τ)‖ := by
    ext τ
    simp only [ContinuousMap.sub_apply, degenerateKernel_apply]
    exact norm_sub_rev _ _
  rw [heq]
  exact h t

private noncomputable def residForcing {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (R : C(Set.Icc 0 T × Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ))
    (f x_prev : C(Set.Icc 0 T, Fin n → ℝ)) :
    C(Set.Icc 0 T, Fin n → ℝ) where
  toFun t := f t + ∫ τ in (0 : ℝ)..T, R (t, Set.projIcc 0 T hT τ) *ᵥ extendVec hT x_prev τ
  continuous_toFun :=
    f.continuous.add (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (continuous_kernelMulVec_it hT R x_prev) 0 T)

private theorem residForcing_zero {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (R : C(Set.Icc 0 T × Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ))
    (f : C(Set.Icc 0 T, Fin n → ℝ)) :
    residForcing hT R f 0 = f := by
  ext t i
  have hzero :
      (fun τ : ℝ ↦
        R (t, Set.projIcc 0 T hT τ) *ᵥ extendVec hT (0 : C(Set.Icc 0 T, Fin n → ℝ)) τ) =
      fun _ ↦ 0 := by
    ext τ j
    simp [extendVec_def]
  simp [residForcing, hzero]

private theorem norm_residForcing_sub_le {n : ℕ} {T : ℝ} {hT : 0 ≤ T}
    {R : C(Set.Icc 0 T × Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ)} {ε : ℝ}
    (hR : IsKernelL1Bound hT R ε) (f x y : C(Set.Icc 0 T, Fin n → ℝ)) :
    ‖residForcing hT R f x - residForcing hT R f y‖ ≤ ε * ‖x - y‖ := by
  have hε : 0 ≤ ε := (pos_of_isKernelL1Bound hR).le
  refine (ContinuousMap.norm_le _ (mul_nonneg hε (norm_nonneg _))).mpr fun t ↦ ?_
  have hint_x : IntervalIntegrable
      (fun τ : ℝ ↦ R (t, Set.projIcc 0 T hT τ) *ᵥ extendVec hT x τ) MeasureTheory.volume 0 T :=
    ((continuous_kernelMulVec_it hT R x).comp (Continuous.prodMk_right t)).intervalIntegrable 0 T
  have hint_y : IntervalIntegrable
      (fun τ : ℝ ↦ R (t, Set.projIcc 0 T hT τ) *ᵥ extendVec hT y τ) MeasureTheory.volume 0 T :=
    ((continuous_kernelMulVec_it hT R y).comp (Continuous.prodMk_right t)).intervalIntegrable 0 T
  have hdiff_eq : (residForcing hT R f x - residForcing hT R f y) t =
      ∫ τ in (0 : ℝ)..T, R (t, Set.projIcc 0 T hT τ) *ᵥ extendVec hT (x - y) τ := by
    simp only [ContinuousMap.sub_apply, residForcing, ContinuousMap.coe_mk, add_sub_add_left_eq_sub]
    rw [← intervalIntegral.integral_sub hint_x hint_y]
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    rw [← Matrix.mulVec_sub]
    congr 1
    simp [extendVec_def]
  rw [hdiff_eq]
  set D : ℝ → Matrix (Fin n) (Fin n) ℝ := fun τ ↦ R (t, Set.projIcc 0 T hT τ)
  have hD : Continuous D :=
    R.continuous.comp (continuous_const.prodMk continuous_projIcc)
  have hint_bound : IntervalIntegrable (fun τ ↦ ‖D τ‖ * ‖x - y‖) MeasureTheory.volume 0 T :=
    ((continuous_norm_matrix_it hD).mul continuous_const).intervalIntegrable 0 T
  have hpt : ∀ τ : ℝ, ‖D τ *ᵥ extendVec hT (x - y) τ‖ ≤ ‖D τ‖ * ‖x - y‖ := fun τ ↦ by
    rw [extendVec_def]
    exact (Matrix.linfty_opNorm_mulVec (D τ) _).trans
      (mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm (x - y) _) (norm_nonneg _))
  calc ‖∫ τ in (0 : ℝ)..T, D τ *ᵥ extendVec hT (x - y) τ‖
      ≤ ∫ τ in (0 : ℝ)..T, ‖D τ‖ * ‖x - y‖ := intervalIntegral.norm_integral_le_of_norm_le hT
          (Filter.Eventually.of_forall fun τ _ ↦ hpt τ) hint_bound
    _ = (∫ τ in (0 : ℝ)..T, ‖D τ‖) * ‖x - y‖ := intervalIntegral.integral_mul_const _ _
    _ ≤ ε * ‖x - y‖ := mul_le_mul_of_nonneg_right (hR t).le (norm_nonneg _)

private theorem fredholmRhs_sub_eq {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (A : C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ))
    (K : C(Set.Icc 0 T × Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ))
    (f₁ f₂ x₁ x₂ : C(Set.Icc 0 T, Fin n → ℝ)) (t : ℝ) :
    fredholmRhs hT A K f₁ x₁ t - fredholmRhs hT A K f₂ x₂ t =
      fredholmRhs hT A K (f₁ - f₂) (x₁ - x₂) t := by
  rw [fredholmRhs_def, fredholmRhs_def, fredholmRhs_def]
  dsimp only
  set t' := Set.projIcc 0 T hT t
  have hint₁ : IntervalIntegrable
      (fun τ : ℝ ↦ K (t', Set.projIcc 0 T hT τ) *ᵥ extendVec hT x₁ τ) MeasureTheory.volume 0 T :=
    ((continuous_kernelMulVec_it hT K x₁).comp (Continuous.prodMk_right t')).intervalIntegrable 0 T
  have hint₂ : IntervalIntegrable
      (fun τ : ℝ ↦ K (t', Set.projIcc 0 T hT τ) *ᵥ extendVec hT x₂ τ) MeasureTheory.volume 0 T :=
    ((continuous_kernelMulVec_it hT K x₂).comp (Continuous.prodMk_right t')).intervalIntegrable 0 T
  have hint_sub :
      (∫ τ in (0 : ℝ)..T, K (t', Set.projIcc 0 T hT τ) *ᵥ extendVec hT x₁ τ) -
      (∫ τ in (0 : ℝ)..T, K (t', Set.projIcc 0 T hT τ) *ᵥ extendVec hT x₂ τ) =
      ∫ τ in (0 : ℝ)..T, K (t', Set.projIcc 0 T hT τ) *ᵥ extendVec hT (x₁ - x₂) τ := by
    rw [← intervalIntegral.integral_sub hint₁ hint₂]
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    rw [← Matrix.mulVec_sub]
    congr 1
    simp [extendVec_def]
  rw [ContinuousMap.sub_apply, ContinuousMap.sub_apply, Matrix.mulVec_sub, ← hint_sub]
  abel

private theorem isSolution_sub {n : ℕ} {T : ℝ}
    {A : C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ)}
    {K : C(Set.Icc 0 T × Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ)}
    {Δ : Partition T} {B : Fin (Δ.m + 1) → Matrix (Fin n) (Fin n) ℝ}
    {f₁ f₂ : C(Set.Icc 0 T, Fin n → ℝ)} {d₁ d₂ : Fin n → ℝ}
    {x₁ x₂ : C(Set.Icc 0 T, Fin n → ℝ)}
    (hx₁ : IsSolution A K Δ B f₁ d₁ x₁) (hx₂ : IsSolution A K Δ B f₂ d₂ x₂) :
    IsSolution A K Δ B (f₁ - f₂) (d₁ - d₂) (x₁ - x₂) := by
  rw [isSolution_def] at hx₁ hx₂ ⊢
  refine ⟨fun t ht ↦ ?_, ?_⟩
  · have hext : extendVec Δ.zero_le_T (x₁ - x₂) =
        fun τ ↦ extendVec Δ.zero_le_T x₁ τ - extendVec Δ.zero_le_T x₂ τ := by
      ext τ i
      simp [extendVec_def]
    rw [hext, ← fredholmRhs_sub_eq]
    exact (hx₁.1 t ht).sub (hx₂.1 t ht)
  · simp only [ContinuousMap.sub_apply, Matrix.mulVec_sub, Finset.sum_sub_distrib, hx₁.2, hx₂.2]

private theorem fredholmRhs_add_kernel_residForcing {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (A : C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ))
    (K₀ R : C(Set.Icc 0 T × Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ))
    (f x : C(Set.Icc 0 T, Fin n → ℝ)) (t : ℝ) :
    fredholmRhs hT A K₀ (residForcing hT R f x) x t =
      fredholmRhs hT A (K₀ + R) f x t := by
  rw [fredholmRhs_def, fredholmRhs_def]
  dsimp only [residForcing, ContinuousMap.coe_mk]
  set t' := Set.projIcc 0 T hT t
  have hint₀ : IntervalIntegrable
      (fun τ : ℝ ↦ K₀ (t', Set.projIcc 0 T hT τ) *ᵥ extendVec hT x τ) MeasureTheory.volume 0 T :=
    ((continuous_kernelMulVec_it hT K₀ x).comp (Continuous.prodMk_right t')).intervalIntegrable 0 T
  have hintR : IntervalIntegrable
      (fun τ : ℝ ↦ R (t', Set.projIcc 0 T hT τ) *ᵥ extendVec hT x τ) MeasureTheory.volume 0 T :=
    ((continuous_kernelMulVec_it hT R x).comp (Continuous.prodMk_right t')).intervalIntegrable 0 T
  have hint_add :
      (∫ τ in (0 : ℝ)..T, K₀ (t', Set.projIcc 0 T hT τ) *ᵥ extendVec hT x τ) +
      (∫ τ in (0 : ℝ)..T, R (t', Set.projIcc 0 T hT τ) *ᵥ extendVec hT x τ) =
      ∫ τ in (0 : ℝ)..T, (K₀ + R) (t', Set.projIcc 0 T hT τ) *ᵥ extendVec hT x τ := by
    rw [← intervalIntegral.integral_add hint₀ hintR]
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    simp [ContinuousMap.add_apply, Matrix.add_mulVec]
  rw [← hint_add]
  abel

private theorem isSolution_residForcing_iff {n : ℕ} {T : ℝ}
    {A : C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ)}
    {K₀ R : C(Set.Icc 0 T × Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ)}
    {Δ : Partition T} {B : Fin (Δ.m + 1) → Matrix (Fin n) (Fin n) ℝ}
    {f : C(Set.Icc 0 T, Fin n → ℝ)} {d : Fin n → ℝ}
    {x : C(Set.Icc 0 T, Fin n → ℝ)} :
    IsSolution A K₀ Δ B (residForcing Δ.zero_le_T R f x) d x ↔
      IsSolution A (K₀ + R) Δ B f d x := by
  rw [isSolution_def, isSolution_def]
  simp_rw [fredholmRhs_add_kernel_residForcing]

private theorem integral_eq_of_hasDerivAt_Ioo {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (x : C(Set.Icc 0 T, Fin n → ℝ)) {G : ℝ → (Fin n → ℝ)} (hG : Continuous G)
    (hderiv : ∀ t ∈ Set.Ioo 0 T, HasDerivAt (extendVec hT x) (G t) t)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    x ⟨t, ht⟩ = x ⟨0, Set.left_mem_Icc.mpr hT⟩ + ∫ s in (0 : ℝ)..t, G s := by
  have hcont : ContinuousOn (extendVec hT x) (Set.Icc 0 t) :=
    (continuous_extendVec hT x).continuousOn
  have hderiv_sub : ∀ s ∈ Set.Ioo 0 t, HasDerivAt (extendVec hT x) (G s) s :=
    fun s hs ↦ hderiv s ⟨hs.1, hs.2.trans_le ht.2⟩
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 hcont hderiv_sub
    (hG.intervalIntegrable 0 t)
  rw [extendVec_apply_mem hT x ht, extendVec_apply_mem hT x (Set.left_mem_Icc.mpr hT)] at hftc
  exact eq_add_of_sub_eq' hftc.symm

private theorem hasDerivAt_of_integral_eq {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (x : C(Set.Icc 0 T, Fin n → ℝ)) {G : ℝ → (Fin n → ℝ)} (hG : Continuous G)
    (hint : ∀ (t : ℝ) (ht : t ∈ Set.Icc 0 T),
      x ⟨t, ht⟩ = x ⟨0, Set.left_mem_Icc.mpr hT⟩ + ∫ s in (0 : ℝ)..t, G s)
    {t : ℝ} (ht : t ∈ Set.Ioo 0 T) :
    HasDerivAt (extendVec hT x) (G t) t := by
  have hd_int : HasDerivAt (fun u : ℝ ↦ x ⟨0, Set.left_mem_Icc.mpr hT⟩ + ∫ s in (0 : ℝ)..u, G s)
      (G t) t := by
    have h1 := (hasDerivAt_const t (x ⟨0, Set.left_mem_Icc.mpr hT⟩)).add
      (intervalIntegral.integral_hasDerivAt_right (hG.intervalIntegrable 0 t)
        (hG.stronglyMeasurableAtFilter _ _) hG.continuousAt)
    rwa [zero_add] at h1
  refine hd_int.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds ht] with u hu
  have hu_mem : u ∈ Set.Icc 0 T := ⟨hu.1.le, hu.2.le⟩
  rw [extendVec_apply_mem hT x hu_mem, hint u hu_mem]

private theorem fredholmRhs_diff_bound {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (A : C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ))
    (K₀ R : C(Set.Icc 0 T × Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ))
    {ε : ℝ} (hR : IsKernelL1Bound hT R ε)
    (f x y z : C(Set.Icc 0 T, Fin n → ℝ)) (t : ℝ) :
    ‖fredholmRhs hT A K₀ (residForcing hT R f y) x t -
        fredholmRhs hT A (K₀ + R) f z t‖ ≤
      (matSupNorm A + T * kernelSupNorm K₀) * ‖x - z‖ + ε * ‖y - z‖ := by
  rw [← fredholmRhs_add_kernel_residForcing]
  rw [fredholmRhs_def, fredholmRhs_def]
  dsimp only [residForcing, ContinuousMap.coe_mk]
  set t' := Set.projIcc 0 T hT t
  have hintK_x : IntervalIntegrable
      (fun τ : ℝ ↦ K₀ (t', Set.projIcc 0 T hT τ) *ᵥ extendVec hT x τ) MeasureTheory.volume 0 T :=
    ((continuous_kernelMulVec_it hT K₀ x).comp (Continuous.prodMk_right t')).intervalIntegrable 0 T
  have hintK_z : IntervalIntegrable
      (fun τ : ℝ ↦ K₀ (t', Set.projIcc 0 T hT τ) *ᵥ extendVec hT z τ) MeasureTheory.volume 0 T :=
    ((continuous_kernelMulVec_it hT K₀ z).comp (Continuous.prodMk_right t')).intervalIntegrable 0 T
  have hintR_y : IntervalIntegrable
      (fun τ : ℝ ↦ R (t', Set.projIcc 0 T hT τ) *ᵥ extendVec hT y τ) MeasureTheory.volume 0 T :=
    ((continuous_kernelMulVec_it hT R y).comp (Continuous.prodMk_right t')).intervalIntegrable 0 T
  have hintR_z : IntervalIntegrable
      (fun τ : ℝ ↦ R (t', Set.projIcc 0 T hT τ) *ᵥ extendVec hT z τ) MeasureTheory.volume 0 T :=
    ((continuous_kernelMulVec_it hT R z).comp (Continuous.prodMk_right t')).intervalIntegrable 0 T
  have hK_sub :
      (∫ τ in (0 : ℝ)..T, K₀ (t', Set.projIcc 0 T hT τ) *ᵥ extendVec hT x τ) -
      (∫ τ in (0 : ℝ)..T, K₀ (t', Set.projIcc 0 T hT τ) *ᵥ extendVec hT z τ) =
      ∫ τ in (0 : ℝ)..T, K₀ (t', Set.projIcc 0 T hT τ) *ᵥ extendVec hT (x - z) τ := by
    rw [← intervalIntegral.integral_sub hintK_x hintK_z]
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    rw [← Matrix.mulVec_sub]; congr 1; simp [extendVec_def]
  have hR_sub :
      (∫ τ in (0 : ℝ)..T, R (t', Set.projIcc 0 T hT τ) *ᵥ extendVec hT y τ) -
      (∫ τ in (0 : ℝ)..T, R (t', Set.projIcc 0 T hT τ) *ᵥ extendVec hT z τ) =
      ∫ τ in (0 : ℝ)..T, R (t', Set.projIcc 0 T hT τ) *ᵥ extendVec hT (y - z) τ := by
    rw [← intervalIntegral.integral_sub hintR_y hintR_z]
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    rw [← Matrix.mulVec_sub]; congr 1; simp [extendVec_def]
  have hrew :
      (A t' *ᵥ x t' + (∫ τ in (0 : ℝ)..T, K₀ (t', Set.projIcc 0 T hT τ) *ᵥ extendVec hT x τ) +
        (f t' + ∫ τ in (0 : ℝ)..T, R (t', Set.projIcc 0 T hT τ) *ᵥ extendVec hT y τ)) -
      (A t' *ᵥ z t' + (∫ τ in (0 : ℝ)..T, K₀ (t', Set.projIcc 0 T hT τ) *ᵥ extendVec hT z τ) +
        (f t' + ∫ τ in (0 : ℝ)..T, R (t', Set.projIcc 0 T hT τ) *ᵥ extendVec hT z τ)) =
      A t' *ᵥ (x - z) t' +
        (∫ τ in (0 : ℝ)..T, K₀ (t', Set.projIcc 0 T hT τ) *ᵥ extendVec hT (x - z) τ) +
        (∫ τ in (0 : ℝ)..T, R (t', Set.projIcc 0 T hT τ) *ᵥ extendVec hT (y - z) τ) := by
    rw [ContinuousMap.sub_apply, Matrix.mulVec_sub, ← hK_sub, ← hR_sub]
    abel
  rw [hrew]
  have h1 : ‖A t' *ᵥ (x - z) t'‖ ≤ matSupNorm A * ‖x - z‖ :=
    (Matrix.linfty_opNorm_mulVec (A t') ((x - z) t')).trans
      (mul_le_mul (norm_apply_le_matSupNorm A t') (ContinuousMap.norm_coe_le_norm (x - z) t')
        (norm_nonneg _) (matSupNorm_nonneg hT A))
  have h2 : ‖∫ τ in (0 : ℝ)..T, K₀ (t', Set.projIcc 0 T hT τ) *ᵥ extendVec hT (x - z) τ‖ ≤
      T * kernelSupNorm K₀ * ‖x - z‖ := by
    have hpt : ∀ τ : ℝ, ‖K₀ (t', Set.projIcc 0 T hT τ) *ᵥ extendVec hT (x - z) τ‖ ≤
        kernelSupNorm K₀ * ‖x - z‖ := fun τ ↦ by
      rw [extendVec_def]
      exact (Matrix.linfty_opNorm_mulVec _ _).trans
        (mul_le_mul (norm_apply_le_kernelSupNorm K₀ _)
          (ContinuousMap.norm_coe_le_norm (x - z) _) (norm_nonneg _) (kernelSupNorm_nonneg hT K₀))
    calc ‖∫ τ in (0 : ℝ)..T, K₀ (t', Set.projIcc 0 T hT τ) *ᵥ extendVec hT (x - z) τ‖
        ≤ ∫ _ in (0 : ℝ)..T, kernelSupNorm K₀ * ‖x - z‖ :=
            intervalIntegral.norm_integral_le_of_norm_le hT
              (Filter.Eventually.of_forall fun τ _ ↦ hpt τ) intervalIntegrable_const
      _ = T * kernelSupNorm K₀ * ‖x - z‖ := by
            rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_assoc]
  have h3 : ‖∫ τ in (0 : ℝ)..T, R (t', Set.projIcc 0 T hT τ) *ᵥ extendVec hT (y - z) τ‖ ≤
      ε * ‖y - z‖ := by
    set D : ℝ → Matrix (Fin n) (Fin n) ℝ := fun τ ↦ R (t', Set.projIcc 0 T hT τ)
    have hD : Continuous D := R.continuous.comp (continuous_const.prodMk continuous_projIcc)
    have hint_b : IntervalIntegrable (fun τ ↦ ‖D τ‖ * ‖y - z‖) MeasureTheory.volume 0 T :=
      ((continuous_norm_matrix_it hD).mul continuous_const).intervalIntegrable 0 T
    have hpt : ∀ τ : ℝ, ‖D τ *ᵥ extendVec hT (y - z) τ‖ ≤ ‖D τ‖ * ‖y - z‖ := fun τ ↦ by
      rw [extendVec_def]
      exact (Matrix.linfty_opNorm_mulVec (D τ) _).trans
        (mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm (y - z) _) (norm_nonneg _))
    calc ‖∫ τ in (0 : ℝ)..T, D τ *ᵥ extendVec hT (y - z) τ‖
        ≤ ∫ τ in (0 : ℝ)..T, ‖D τ‖ * ‖y - z‖ := intervalIntegral.norm_integral_le_of_norm_le hT
            (Filter.Eventually.of_forall fun τ _ ↦ hpt τ) hint_b
      _ = (∫ τ in (0 : ℝ)..T, ‖D τ‖) * ‖y - z‖ := intervalIntegral.integral_mul_const _ _
      _ ≤ ε * ‖y - z‖ := mul_le_mul_of_nonneg_right (hR t').le (norm_nonneg _)
  calc ‖A t' *ᵥ (x - z) t' +
          (∫ τ in (0 : ℝ)..T, K₀ (t', Set.projIcc 0 T hT τ) *ᵥ extendVec hT (x - z) τ) +
          (∫ τ in (0 : ℝ)..T, R (t', Set.projIcc 0 T hT τ) *ᵥ extendVec hT (y - z) τ)‖
      ≤ ‖A t' *ᵥ (x - z) t' +
          (∫ τ in (0 : ℝ)..T, K₀ (t', Set.projIcc 0 T hT τ) *ᵥ extendVec hT (x - z) τ)‖ +
        ‖∫ τ in (0 : ℝ)..T, R (t', Set.projIcc 0 T hT τ) *ᵥ extendVec hT (y - z) τ‖ :=
          norm_add_le _ _
    _ ≤ (‖A t' *ᵥ (x - z) t'‖ +
          ‖∫ τ in (0 : ℝ)..T, K₀ (t', Set.projIcc 0 T hT τ) *ᵥ extendVec hT (x - z) τ‖) +
        ‖∫ τ in (0 : ℝ)..T, R (t', Set.projIcc 0 T hT τ) *ᵥ extendVec hT (y - z) τ‖ :=
          add_le_add_left (norm_add_le _ _) _
    _ ≤ (matSupNorm A * ‖x - z‖ + T * kernelSupNorm K₀ * ‖x - z‖) + ε * ‖y - z‖ :=
          add_le_add (add_le_add h1 h2) h3
    _ = (matSupNorm A + T * kernelSupNorm K₀) * ‖x - z‖ + ε * ‖y - z‖ := by ring

private noncomputable def contractSeq {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (R : C(Set.Icc 0 T × Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ))
    (solve : C(Set.Icc 0 T, Fin n → ℝ) → (Fin n → ℝ) → C(Set.Icc 0 T, Fin n → ℝ))
    (f : C(Set.Icc 0 T, Fin n → ℝ)) (d : Fin n → ℝ) :
    ℕ → C(Set.Icc 0 T, Fin n → ℝ)
  | 0 => solve f d
  | i + 1 => solve (residForcing hT R f (contractSeq hT R solve f d i)) d

private theorem contracting_bvp_convergence {n : ℕ} {T : ℝ}
    {A : C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ)}
    {K₀ R : C(Set.Icc 0 T × Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ)}
    {Δ : Partition T} {B : Fin (Δ.m + 1) → Matrix (Fin n) (Fin n) ℝ}
    {solve : C(Set.Icc 0 T, Fin n → ℝ) → (Fin n → ℝ) → C(Set.Icc 0 T, Fin n → ℝ)}
    {C₀ ε : ℝ} (hC₀ : 0 ≤ C₀)
    (hsolve_sol : ∀ f' d', IsSolution A K₀ Δ B f' d' (solve f' d'))
    (hsolve_bound : ∀ f' d' x', IsSolution A K₀ Δ B f' d' x' → ‖x'‖ ≤ C₀ * max ‖f'‖ ‖d'‖)
    (hR : IsKernelL1Bound Δ.zero_le_T R ε)
    (hq : C₀ * ε < 1)
    (f : C(Set.Icc 0 T, Fin n → ℝ)) (d : Fin n → ℝ) :
    (∃! xStar : C(Set.Icc 0 T, Fin n → ℝ), IsSolution A (K₀ + R) Δ B f d xStar) ∧
      ∀ xStar : C(Set.Icc 0 T, Fin n → ℝ), IsSolution A (K₀ + R) Δ B f d xStar →
        Filter.Tendsto (contractSeq Δ.zero_le_T R solve f d) Filter.atTop (nhds xStar) ∧
          ∀ i : ℕ, ‖xStar - contractSeq Δ.zero_le_T R solve f d i‖ ≤
            (1 / (1 - C₀ * ε)) * (C₀ * ε) ^ i * C₀ * max ‖f‖ ‖d‖ := by
  have hT := Δ.zero_le_T
  have hε_pos : 0 < ε := pos_of_isKernelL1Bound hR
  set q : ℝ := C₀ * ε
  have hq_nonneg : 0 ≤ q := mul_nonneg hC₀ hε_pos.le
  set M₀ : ℝ := C₀ * max ‖f‖ ‖d‖
  have hM₀_nonneg : 0 ≤ M₀ :=
    mul_nonneg hC₀ ((norm_nonneg d).trans (le_max_right ‖f‖ ‖d‖))
  set x : ℕ → C(Set.Icc 0 T, Fin n → ℝ) := contractSeq hT R solve f d
  have hx0_norm : ‖x 0‖ ≤ M₀ := hsolve_bound f d (x 0) (hsolve_sol f d)
  have hstep1 : ‖x 1 - x 0‖ ≤ q * M₀ := by
    have hsub_sol : IsSolution A K₀ Δ B (residForcing hT R f (x 0) - f) (d - d) (x 1 - x 0) :=
      isSolution_sub (hsolve_sol (residForcing hT R f (x 0)) d) (hsolve_sol f d)
    rw [sub_self] at hsub_sol
    have hb := hsolve_bound _ _ _ hsub_sol
    have hmax : max ‖residForcing hT R f (x 0) - f‖ ‖(0 : Fin n → ℝ)‖ =
        ‖residForcing hT R f (x 0) - f‖ := by
      rw [norm_zero]
      exact max_eq_left (norm_nonneg _)
    rw [hmax] at hb
    have hfor : ‖residForcing hT R f (x 0) - f‖ ≤ ε * M₀ := by
      calc ‖residForcing hT R f (x 0) - f‖
          = ‖residForcing hT R f (x 0) - residForcing hT R f 0‖ := by rw [residForcing_zero]
        _ ≤ ε * ‖x 0 - 0‖ := norm_residForcing_sub_le hR f (x 0) 0
        _ = ε * ‖x 0‖ := by rw [sub_zero]
        _ ≤ ε * M₀ := mul_le_mul_of_nonneg_left hx0_norm hε_pos.le
    calc ‖x 1 - x 0‖ ≤ C₀ * ‖residForcing hT R f (x 0) - f‖ := hb
      _ ≤ C₀ * (ε * M₀) := mul_le_mul_of_nonneg_left hfor hC₀
      _ = q * M₀ := by simp only [q]; ring
  have hgeom : ∀ i : ℕ, dist (x i) (x (i + 1)) ≤ (q * M₀) * q ^ i := by
    intro i
    induction i with
    | zero =>
      rw [dist_eq_norm, norm_sub_rev, pow_zero, mul_one]
      exact hstep1
    | succ i ih =>
      have hsub_sol :
          IsSolution A K₀ Δ B
            (residForcing hT R f (x (i + 1)) - residForcing hT R f (x i)) (d - d)
            (x (i + 2) - x (i + 1)) :=
        isSolution_sub
          (hsolve_sol (residForcing hT R f (x (i + 1))) d)
          (hsolve_sol (residForcing hT R f (x i)) d)
      rw [sub_self] at hsub_sol
      have hb := hsolve_bound _ _ _ hsub_sol
      have hmax : max ‖residForcing hT R f (x (i + 1)) - residForcing hT R f (x i)‖
          ‖(0 : Fin n → ℝ)‖ =
          ‖residForcing hT R f (x (i + 1)) - residForcing hT R f (x i)‖ := by
        rw [norm_zero]; exact max_eq_left (norm_nonneg _)
      rw [hmax] at hb
      rw [dist_eq_norm, norm_sub_rev] at ih ⊢
      calc ‖x (i + 2) - x (i + 1)‖
          ≤ C₀ * ‖residForcing hT R f (x (i + 1)) - residForcing hT R f (x i)‖ := hb
        _ ≤ C₀ * (ε * ‖x (i + 1) - x i‖) :=
            mul_le_mul_of_nonneg_left (norm_residForcing_sub_le hR f (x (i + 1)) (x i)) hC₀
        _ = q * ‖x (i + 1) - x i‖ := by simp only [q]; ring
        _ ≤ q * ((q * M₀) * q ^ i) := mul_le_mul_of_nonneg_left ih hq_nonneg
        _ = (q * M₀) * q ^ (i + 1) := by rw [pow_succ']; ring
  have hcauchy : CauchySeq x := cauchySeq_of_le_geometric q (q * M₀) hq hgeom
  have hcomp : ∃ xLim : C(Set.Icc 0 T, Fin n → ℝ), Filter.Tendsto x Filter.atTop (nhds xLim) :=
    cauchySeq_tendsto_of_complete hcauchy
  rcases hcomp with ⟨xLim, hLim⟩
  have hxLim_sol : IsSolution A (K₀ + R) Δ B f d xLim := by
    rw [isSolution_def]
    refine ⟨?_, ?_⟩
    · have hG_cont : Continuous (fredholmRhs hT A (K₀ + R) f xLim) :=
        continuous_fredholmRhs hT A (K₀ + R) f xLim
      intro t₀ ht₀
      refine hasDerivAt_of_integral_eq hT xLim hG_cont (fun t ht ↦ ?_) ht₀
      have hLHS : Filter.Tendsto (fun i : ℕ ↦ x (i + 1) ⟨t, ht⟩) Filter.atTop
          (nhds (xLim ⟨t, ht⟩)) :=
        tendsto_eval_of_tendsto_cmap (hLim.comp (Filter.tendsto_add_atTop_nat 1)) ⟨t, ht⟩
      have h0 : Filter.Tendsto (fun i : ℕ ↦ x (i + 1) ⟨0, Set.left_mem_Icc.mpr hT⟩) Filter.atTop
          (nhds (xLim ⟨0, Set.left_mem_Icc.mpr hT⟩)) :=
        tendsto_eval_of_tendsto_cmap
          (hLim.comp (Filter.tendsto_add_atTop_nat 1)) ⟨0, Set.left_mem_Icc.mpr hT⟩
      have hint_lim : Filter.Tendsto
          (fun i : ℕ ↦ ∫ s in (0 : ℝ)..t,
            fredholmRhs hT A K₀ (residForcing hT R f (x i)) (x (i + 1)) s)
          Filter.atTop (nhds (∫ s in (0 : ℝ)..t, fredholmRhs hT A (K₀ + R) f xLim s)) := by
        rw [tendsto_iff_norm_sub_tendsto_zero]
        set L : ℝ := matSupNorm A + T * kernelSupNorm K₀
        have hlim_succ : Filter.Tendsto (fun i : ℕ ↦ ‖x (i + 1) - xLim‖) Filter.atTop (nhds 0) :=
          tendsto_iff_norm_sub_tendsto_zero.mp (hLim.comp (Filter.tendsto_add_atTop_nat 1))
        have hlim_curr : Filter.Tendsto (fun i : ℕ ↦ ‖x i - xLim‖) Filter.atTop (nhds 0) :=
          tendsto_iff_norm_sub_tendsto_zero.mp hLim
        have hbound_lim : Filter.Tendsto
            (fun i : ℕ ↦ t * (L * ‖x (i + 1) - xLim‖ + ε * ‖x i - xLim‖))
            Filter.atTop (nhds 0) := by
          simpa using tendsto_const_nhds.mul
            ((tendsto_const_nhds.mul hlim_succ).add (tendsto_const_nhds.mul hlim_curr))
        refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun i ↦ ?_) hbound_lim
        set Gi := fredholmRhs hT A K₀ (residForcing hT R f (x i)) (x (i + 1))
        set G := fredholmRhs hT A (K₀ + R) f xLim
        have hGi_cont : Continuous Gi :=
          continuous_fredholmRhs hT A K₀ (residForcing hT R f (x i)) (x (i + 1))
        rw [← intervalIntegral.integral_sub (hGi_cont.intervalIntegrable 0 t)
          (hG_cont.intervalIntegrable 0 t)]
        have hpt : ∀ s ∈ Set.Ioc 0 t,
            ‖Gi s - G s‖ ≤ L * ‖x (i + 1) - xLim‖ + ε * ‖x i - xLim‖ :=
          fun s _ ↦ fredholmRhs_diff_bound hT A K₀ R hR f (x (i + 1)) (x i) xLim s
        calc ‖∫ s in (0 : ℝ)..t, (Gi s - G s)‖
            ≤ ∫ _ in (0 : ℝ)..t, (L * ‖x (i + 1) - xLim‖ + ε * ‖x i - xLim‖) :=
              intervalIntegral.norm_integral_le_of_norm_le ht.1
                (Filter.Eventually.of_forall hpt) intervalIntegrable_const
          _ = t * (L * ‖x (i + 1) - xLim‖ + ε * ‖x i - xLim‖) := by
              rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      have heq_seq : ∀ i : ℕ, x (i + 1) ⟨t, ht⟩ =
          x (i + 1) ⟨0, Set.left_mem_Icc.mpr hT⟩ +
            ∫ s in (0 : ℝ)..t, fredholmRhs hT A K₀ (residForcing hT R f (x i)) (x (i + 1)) s := by
        intro i
        have hsol_i := (isSolution_def _ _ _ _ _ _ _).mp (hsolve_sol (residForcing hT R f (x i)) d)
        exact integral_eq_of_hasDerivAt_Ioo hT (x (i + 1))
          (continuous_fredholmRhs hT A K₀ (residForcing hT R f (x i)) (x (i + 1))) hsol_i.1 ht
      exact tendsto_nhds_unique hLHS (by simpa [heq_seq] using h0.add hint_lim)
    · have hbc_lim : Filter.Tendsto
          (fun i : ℕ ↦ ∑ r : Fin (Δ.m + 1), B r *ᵥ x i ⟨Δ.nodes r, Δ.node_mem_Icc r⟩)
          Filter.atTop
          (nhds (∑ r : Fin (Δ.m + 1), B r *ᵥ xLim ⟨Δ.nodes r, Δ.node_mem_Icc r⟩)) := by
        refine tendsto_finset_sum_it Finset.univ fun r _ ↦ ?_
        have heval := tendsto_eval_of_tendsto_cmap hLim ⟨Δ.nodes r, Δ.node_mem_Icc r⟩
        exact (B r).mulVecLin.toContinuousLinearMap.continuous.continuousAt.tendsto.comp heval
      have hbc_const : (fun i : ℕ ↦ ∑ r : Fin (Δ.m + 1), B r *ᵥ x i ⟨Δ.nodes r, Δ.node_mem_Icc r⟩) =
          fun _ ↦ d := by
        funext i
        cases i with
        | zero => exact ((isSolution_def _ _ _ _ _ _ _).mp (hsolve_sol f d)).2
        | succ i =>
          exact ((isSolution_def _ _ _ _ _ _ _).mp
            (hsolve_sol (residForcing hT R f (x i)) d)).2
      rw [hbc_const] at hbc_lim
      exact tendsto_nhds_unique hbc_lim tendsto_const_nhds
  have hunique : ∀ y : C(Set.Icc 0 T, Fin n → ℝ), IsSolution A (K₀ + R) Δ B f d y → y = xLim := by
    intro y hy
    have hy' : IsSolution A K₀ Δ B (residForcing hT R f y) d y :=
      isSolution_residForcing_iff.mpr hy
    have hx' : IsSolution A K₀ Δ B (residForcing hT R f xLim) d xLim :=
      isSolution_residForcing_iff.mpr hxLim_sol
    have hsub := isSolution_sub hy' hx'
    rw [sub_self] at hsub
    have hb := hsolve_bound _ _ _ hsub
    have hmax : max ‖residForcing hT R f y - residForcing hT R f xLim‖ ‖(0 : Fin n → ℝ)‖ =
        ‖residForcing hT R f y - residForcing hT R f xLim‖ := by
      rw [norm_zero]; exact max_eq_left (norm_nonneg _)
    rw [hmax] at hb
    have hcontr : ‖y - xLim‖ ≤ q * ‖y - xLim‖ := by
      calc ‖y - xLim‖ ≤ C₀ * ‖residForcing hT R f y - residForcing hT R f xLim‖ := hb
        _ ≤ C₀ * (ε * ‖y - xLim‖) :=
            mul_le_mul_of_nonneg_left (norm_residForcing_sub_le hR f y xLim) hC₀
        _ = q * ‖y - xLim‖ := by simp only [q]; ring
    have hzero : ‖y - xLim‖ = 0 := by
      nlinarith [norm_nonneg (y - xLim)]
    exact sub_eq_zero.mp (norm_eq_zero.mp hzero)
  refine ⟨⟨xLim, hxLim_sol, hunique⟩, fun xStar hxStar ↦ ?_⟩
  have hx_eq : xStar = xLim := hunique xStar hxStar
  rw [hx_eq]
  refine ⟨hLim, fun i ↦ ?_⟩
  have hdist := dist_le_of_le_geometric_of_tendsto q (q * M₀) hq hgeom hLim i
  rw [dist_eq_norm, norm_sub_rev] at hdist
  have h1q : 0 < 1 - q := sub_pos.mpr hq
  have hpow : q ^ (i + 1) ≤ q ^ i := by
    rw [pow_succ]
    exact mul_le_of_le_one_right (pow_nonneg hq_nonneg i) hq.le
  calc ‖xLim - x i‖ ≤ (q * M₀) * q ^ i / (1 - q) := hdist
    _ = (1 / (1 - q)) * q ^ (i + 1) * M₀ := by rw [pow_succ]; ring
    _ ≤ (1 / (1 - q)) * q ^ i * M₀ := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hpow (one_div_nonneg.mpr h1q.le)) hM₀_nonneg
    _ = (1 / (1 - C₀ * ε)) * (C₀ * ε) ^ i * C₀ * max ‖f‖ ‖d‖ := by
        simp only [q, M₀]; ring

end IterationHelpers

/-! ### Iterative Algorithm (Equations (4.2)–(4.5)) -/

section IterativeProcess

/-- Canonical solution operator for a well-posed degenerate-kernel multipoint boundary value
problem (2.1)–(2.2). -/
noncomputable def degSolve {n k : ℕ} {T : ℝ}
    {A : C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ)}
    {φ ψ : Fin k → C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ)}
    {Δ : Partition T} {B : Fin (Δ.m + 1) → Matrix (Fin n) (Fin n) ℝ}
    (hwp : IsWellPosed A φ ψ Δ B)
    (f : C(Set.Icc 0 T, Fin n → ℝ)) (d : Fin n → ℝ) :
    C(Set.Icc 0 T, Fin n → ℝ) :=
  Classical.choose (((isWellPosed_def A φ ψ Δ B ▸ hwp).choose_spec.2 f d).1)

private theorem degSolve_spec {n k : ℕ} {T : ℝ}
    {A : C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ)}
    {φ ψ : Fin k → C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ)}
    {Δ : Partition T} {B : Fin (Δ.m + 1) → Matrix (Fin n) (Fin n) ℝ}
    (hwp : IsWellPosed A φ ψ Δ B)
    (f : C(Set.Icc 0 T, Fin n → ℝ)) (d : Fin n → ℝ) :
    IsDegenerateSolution A φ ψ Δ B f d (degSolve hwp f d) ∧
      ∀ y : C(Set.Icc 0 T, Fin n → ℝ), IsDegenerateSolution A φ ψ Δ B f d y →
        y = degSolve hwp f d :=
  (((isWellPosed_def A φ ψ Δ B ▸ hwp).choose_spec.2 f d).1).choose_spec

/-- `degSolve hwp f d` solves the degenerate-kernel multipoint problem (2.1)–(2.2). -/
theorem isDegenerateSolution_degSolve {n k : ℕ} {T : ℝ}
    {A : C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ)}
    {φ ψ : Fin k → C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ)}
    {Δ : Partition T} {B : Fin (Δ.m + 1) → Matrix (Fin n) (Fin n) ℝ}
    (hwp : IsWellPosed A φ ψ Δ B)
    (f : C(Set.Icc 0 T, Fin n → ℝ)) (d : Fin n → ℝ) :
    IsDegenerateSolution A φ ψ Δ B f d (degSolve hwp f d) :=
  (degSolve_spec hwp f d).1

/-- Uniqueness characterization of `degSolve hwp f d`. -/
theorem degSolve_eq_of_isDegenerateSolution {n k : ℕ} {T : ℝ}
    {A : C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ)}
    {φ ψ : Fin k → C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ)}
    {Δ : Partition T} {B : Fin (Δ.m + 1) → Matrix (Fin n) (Fin n) ℝ}
    (hwp : IsWellPosed A φ ψ Δ B)
    {f : C(Set.Icc 0 T, Fin n → ℝ)} {d : Fin n → ℝ}
    {x : C(Set.Icc 0 T, Fin n → ℝ)}
    (hx : IsDegenerateSolution A φ ψ Δ B f d x) :
    degSolve hwp f d = x :=
  ((degSolve_spec hwp f d).2 x hx).symm

/-- A priori well-posedness norm bound for `degSolve hwp f d`. -/
theorem norm_degSolve_le {n k : ℕ} {T : ℝ}
    {A : C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ)}
    {φ ψ : Fin k → C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ)}
    {Δ : Partition T} {B : Fin (Δ.m + 1) → Matrix (Fin n) (Fin n) ℝ}
    (hwp : IsWellPosed A φ ψ Δ B) {C_k : ℝ}
    (hCk : ∀ (f' : C(Set.Icc 0 T, Fin n → ℝ)) (d' : Fin n → ℝ)
      (x' : C(Set.Icc 0 T, Fin n → ℝ)),
      IsDegenerateSolution A φ ψ Δ B f' d' x' → ‖x'‖ ≤ C_k * max ‖f'‖ ‖d'‖)
    (f : C(Set.Icc 0 T, Fin n → ℝ)) (d : Fin n → ℝ) :
    ‖degSolve hwp f d‖ ≤ C_k * max ‖f‖ ‖d‖ :=
  hCk f d (degSolve hwp f d) (isDegenerateSolution_degSolve hwp f d)

/-- Residual-corrected forcing term
`f(t) + ∫_0^T [K(t, τ) - ∑_{j=1}^k φ_j(t) ψ_j(τ)] x_prev(τ) dτ` used at Step `i` of the
iterative algorithm (Equations (4.2) and (4.4)). -/
noncomputable def iterForcing {n k : ℕ} {T : ℝ}
    (K : C(Set.Icc 0 T × Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ))
    (φ ψ : Fin k → C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ))
    (Δ : Partition T)
    (f x_prev : C(Set.Icc 0 T, Fin n → ℝ)) :
    C(Set.Icc 0 T, Fin n → ℝ) where
  toFun t := f t + ∫ τ in (0 : ℝ)..T,
    (K (t, Set.projIcc 0 T Δ.zero_le_T τ) -
      ∑ j : Fin k, φ j t * ψ j (Set.projIcc 0 T Δ.zero_le_T τ)) *ᵥ
        extendVec Δ.zero_le_T x_prev τ
  continuous_toFun := by
    have heq :
        (fun t : Set.Icc 0 T ↦ f t + ∫ τ in (0 : ℝ)..T,
          (K (t, Set.projIcc 0 T Δ.zero_le_T τ) -
            ∑ j : Fin k, φ j t * ψ j (Set.projIcc 0 T Δ.zero_le_T τ)) *ᵥ
              extendVec Δ.zero_le_T x_prev τ) =
        residForcing Δ.zero_le_T (K - degenerateKernel φ ψ) f x_prev := by
      ext t i
      simp [residForcing, ContinuousMap.sub_apply, degenerateKernel_apply]
    rw [heq]
    exact (residForcing Δ.zero_le_T (K - degenerateKernel φ ψ) f x_prev).continuous

private theorem iterForcing_eq_residForcing {n k : ℕ} {T : ℝ}
    (K : C(Set.Icc 0 T × Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ))
    (φ ψ : Fin k → C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ))
    (Δ : Partition T)
    (f x_prev : C(Set.Icc 0 T, Fin n → ℝ)) :
    iterForcing K φ ψ Δ f x_prev =
      residForcing Δ.zero_le_T (K - degenerateKernel φ ψ) f x_prev := by
  ext t i
  simp [iterForcing, residForcing, ContinuousMap.sub_apply, degenerateKernel_apply]

/-- Pointwise evaluation of `Papers.arxiv_2309_15805.iterForcing`. -/
@[simp]
theorem iterForcing_apply {n k : ℕ} {T : ℝ}
    (K : C(Set.Icc 0 T × Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ))
    (φ ψ : Fin k → C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ))
    (Δ : Partition T)
    (f x_prev : C(Set.Icc 0 T, Fin n → ℝ)) (t : Set.Icc 0 T) :
    iterForcing K φ ψ Δ f x_prev t =
      f t + ∫ τ in (0 : ℝ)..T,
        (K (t, Set.projIcc 0 T Δ.zero_le_T τ) -
          ∑ j : Fin k, φ j t * ψ j (Set.projIcc 0 T Δ.zero_le_T τ)) *ᵥ
            extendVec Δ.zero_le_T x_prev τ := by
  rw [iterForcing, ContinuousMap.coe_mk]

/-- Lipschitz contraction bound `‖iterForcing ... x - iterForcing ... y‖ ≤ ε * ‖x - y‖` under an
`ε`-kernel approximation (Equations (4.8)–(4.9)). -/
theorem norm_iterForcing_sub_le {n k : ℕ} {T : ℝ}
    {K : C(Set.Icc 0 T × Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ)}
    {φ ψ : Fin k → C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ)}
    {Δ : Partition T} {ε : ℝ}
    (happrox : IsEpsKernelApprox Δ.zero_le_T K φ ψ ε)
    (f x y : C(Set.Icc 0 T, Fin n → ℝ)) :
    ‖iterForcing K φ ψ Δ f x - iterForcing K φ ψ Δ f y‖ ≤ ε * ‖x - y‖ := by
  rw [iterForcing_eq_residForcing, iterForcing_eq_residForcing]
  exact norm_residForcing_sub_le (isKernelL1Bound_sub_degenerate happrox) f x y

/-- Iterative approximation sequence `(x^{(i)})_{i ≥ 0}` constructed by Step 0 and Step `i`
(Equations (4.2)–(4.5), lines 636–656). -/
noncomputable def iterSeq {n k : ℕ} {T : ℝ}
    (K : C(Set.Icc 0 T × Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ))
    (A : C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ))
    (φ ψ : Fin k → C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ))
    (Δ : Partition T) (B : Fin (Δ.m + 1) → Matrix (Fin n) (Fin n) ℝ)
    (hwp : IsWellPosed A φ ψ Δ B)
    (f : C(Set.Icc 0 T, Fin n → ℝ)) (d : Fin n → ℝ) :
    ℕ → C(Set.Icc 0 T, Fin n → ℝ)
  | 0 => degSolve hwp f d
  | i + 1 => degSolve hwp (iterForcing K φ ψ Δ f (iterSeq K A φ ψ Δ B hwp f d i)) d

/-- Initial iterate `x^{(0)}` of Step 0. -/
@[simp]
theorem iterSeq_zero {n k : ℕ} {T : ℝ}
    (K : C(Set.Icc 0 T × Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ))
    (A : C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ))
    (φ ψ : Fin k → C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ))
    (Δ : Partition T) (B : Fin (Δ.m + 1) → Matrix (Fin n) (Fin n) ℝ)
    (hwp : IsWellPosed A φ ψ Δ B)
    (f : C(Set.Icc 0 T, Fin n → ℝ)) (d : Fin n → ℝ) :
    iterSeq K A φ ψ Δ B hwp f d 0 = degSolve hwp f d := by
  rw [iterSeq]

/-- Step `i + 1` iterate `x^{(i+1)}` of Equations (4.4)–(4.5). -/
@[simp]
theorem iterSeq_succ {n k : ℕ} {T : ℝ}
    (K : C(Set.Icc 0 T × Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ))
    (A : C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ))
    (φ ψ : Fin k → C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ))
    (Δ : Partition T) (B : Fin (Δ.m + 1) → Matrix (Fin n) (Fin n) ℝ)
    (hwp : IsWellPosed A φ ψ Δ B)
    (f : C(Set.Icc 0 T, Fin n → ℝ)) (d : Fin n → ℝ) (i : ℕ) :
    iterSeq K A φ ψ Δ B hwp f d (i + 1) =
      degSolve hwp (iterForcing K φ ψ Δ f (iterSeq K A φ ψ Δ B hwp f d i)) d := by
  rw [iterSeq]

/-- Each iterate `x^{(i+1)}` solves the residual-corrected degenerate-kernel problem
(4.4)–(4.5). -/
theorem isDegenerateSolution_iterSeq_succ {n k : ℕ} {T : ℝ}
    (K : C(Set.Icc 0 T × Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ))
    (A : C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ))
    (φ ψ : Fin k → C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ))
    (Δ : Partition T) (B : Fin (Δ.m + 1) → Matrix (Fin n) (Fin n) ℝ)
    (hwp : IsWellPosed A φ ψ Δ B)
    (f : C(Set.Icc 0 T, Fin n → ℝ)) (d : Fin n → ℝ) (i : ℕ) :
    IsDegenerateSolution A φ ψ Δ B
      (iterForcing K φ ψ Δ f (iterSeq K A φ ψ Δ B hwp f d i)) d
      (iterSeq K A φ ψ Δ B hwp f d (i + 1)) := by
  rw [iterSeq_succ]
  exact isDegenerateSolution_degSolve hwp _ d

end IterativeProcess

/-! ### Convergence and Well-Posedness Theorems (Theorems 4.1, 4.2, and 4.3) -/

section MainTheorems

/-- **Theorem 4.1 (Convergence and error estimate for the iterative process, Equations (4.6)–(4.9),
`main.tex`, lines 661–685).** If the `ε`-approximating degenerate-kernel problem (2.1)–(2.2) is
well-posed with constant `C_k` satisfying `q_k^ε = C_k · ε < 1`, then for every `f` and `d`,
problem (1.1)–(1.2) admits a unique solution `x*`, the iterative sequence `(x^{(i)})` converges
uniformly on `[0, T]` to `x*`, and
`‖x* - x^{(i)}‖_1 ≤ (1 - q_k^ε)⁻¹ (q_k^ε)^i C_k max(‖f‖_1, ‖d‖)`. -/
theorem theorem_4_1 {n k : ℕ} {T : ℝ}
    {A : C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ)}
    {K : C(Set.Icc 0 T × Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ)}
    {φ ψ : Fin k → C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ)}
    {Δ : Partition T} {B : Fin (Δ.m + 1) → Matrix (Fin n) (Fin n) ℝ}
    (hwp : IsWellPosed A φ ψ Δ B)
    {C_k ε : ℝ} (hCk : 0 ≤ C_k)
    (hCk_bound : ∀ (f' : C(Set.Icc 0 T, Fin n → ℝ)) (d' : Fin n → ℝ)
      (x' : C(Set.Icc 0 T, Fin n → ℝ)),
      IsDegenerateSolution A φ ψ Δ B f' d' x' → ‖x'‖ ≤ C_k * max ‖f'‖ ‖d'‖)
    (happrox : IsEpsKernelApprox Δ.zero_le_T K φ ψ ε)
    (hq : C_k * ε < 1)
    (f : C(Set.Icc 0 T, Fin n → ℝ)) (d : Fin n → ℝ) :
    (∃! xStar : C(Set.Icc 0 T, Fin n → ℝ), IsSolution A K Δ B f d xStar) ∧
      ∀ xStar : C(Set.Icc 0 T, Fin n → ℝ), IsSolution A K Δ B f d xStar →
        Filter.Tendsto (iterSeq K A φ ψ Δ B hwp f d) Filter.atTop (nhds xStar) ∧
          ∀ i : ℕ, ‖xStar - iterSeq K A φ ψ Δ B hwp f d i‖ ≤
            (1 / (1 - C_k * ε)) * (C_k * ε) ^ i * C_k * max ‖f‖ ‖d‖ := by
  have hK_eq : degenerateKernel φ ψ + (K - degenerateKernel φ ψ) = K :=
    add_sub_cancel (degenerateKernel φ ψ) K
  have hseq_eq : iterSeq K A φ ψ Δ B hwp f d =
      contractSeq Δ.zero_le_T (K - degenerateKernel φ ψ) (degSolve hwp) f d := by
    ext i : 1
    induction i with
    | zero => rw [iterSeq_zero, contractSeq]
    | succ i ih =>
      rw [iterSeq_succ, contractSeq, ih, iterForcing_eq_residForcing]
  have hconv := contracting_bvp_convergence
    (K₀ := degenerateKernel φ ψ) (R := K - degenerateKernel φ ψ)
    (solve := degSolve hwp) hCk
    (fun f' d' ↦ Eq.mp (isDegenerateSolution_def _ _ _ _ _ _ _ _)
      (isDegenerateSolution_degSolve hwp f' d'))
    (fun f' d' x' hx' ↦ hCk_bound f' d' x'
      (Eq.mpr (isDegenerateSolution_def _ _ _ _ _ _ _ _) hx'))
    (isKernelL1Bound_sub_degenerate happrox) hq f d
  rw [hK_eq, ← hseq_eq] at hconv
  exact hconv

/-- **Theorem 4.2 (`main.tex`, lines 689–703).**
Suppose `(φ, ψ)` is an `ε`-approximating set for `K`, `Δ_m ∈ σ(k, [0, T])`, `Q_*(Δ_m)` is
invertible, and `δ_k^ε = 𝒩(k, Δ_m) · ε < 1`. Then the general multipoint problem (1.1)–(1.2) is
well-posed with constant `C = (1 - δ_k^ε)⁻¹ · 𝒩(k, Δ_m)`. -/
theorem theorem_4_2 {n k : ℕ} {T : ℝ}
    {A : C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ)}
    {K : C(Set.Icc 0 T × Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ)}
    {φ ψ : Fin k → C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ)}
    {Δ : Partition T} {B : Fin (Δ.m + 1) → Matrix (Fin n) (Fin n) ℝ} {ε : ℝ}
    (happrox : IsEpsKernelApprox Δ.zero_le_T K φ ψ ε)
    (hreg : IsRegularPartition A φ ψ Δ)
    (hQ : IsUnit (matrixQStar A φ ψ Δ B))
    (hδ : wellPosedConstN A φ ψ Δ B * ε < 1) :
    IsGeneralWellPosed A K Δ B ∧
      ∀ (f : C(Set.Icc 0 T, Fin n → ℝ)) (d : Fin n → ℝ)
        (x : C(Set.Icc 0 T, Fin n → ℝ)),
        IsSolution A K Δ B f d x →
          ‖x‖ ≤ (1 / (1 - wellPosedConstN A φ ψ Δ B * ε)) *
            wellPosedConstN A φ ψ Δ B * max ‖f‖ ‖d‖ := by
  let N := wellPosedConstN A φ ψ Δ B
  have hN : 0 ≤ N := wellPosedConstN_nonneg A φ ψ Δ B
  have hwp : IsWellPosed A φ ψ Δ B := (theorem_2_2 hreg B).mpr hQ
  have hC : 0 ≤ (1 / (1 - N * ε)) * N :=
    mul_nonneg (one_div_nonneg.mpr (sub_nonneg.mpr hδ.le)) hN
  have hN_bound : ∀ (f' : C(Set.Icc 0 T, Fin n → ℝ)) (d' : Fin n → ℝ)
      (x' : C(Set.Icc 0 T, Fin n → ℝ)),
      IsDegenerateSolution A φ ψ Δ B f' d' x' → ‖x'‖ ≤ N * max ‖f'‖ ‖d'‖ :=
    fun f' d' x' hx' ↦ ((theorem_2_1 hreg hQ f' d').2 x' hx').trans_eq (by rw [max_comm])
  have hR := isKernelL1Bound_sub_degenerate happrox
  have hK_eq : degenerateKernel φ ψ + (K - degenerateKernel φ ψ) = K :=
    add_sub_cancel (degenerateKernel φ ψ) K
  have hall (f : C(Set.Icc 0 T, Fin n → ℝ)) (d : Fin n → ℝ) :
      (∃! xStar : C(Set.Icc 0 T, Fin n → ℝ), IsSolution A K Δ B f d xStar) ∧
        ∀ xStar : C(Set.Icc 0 T, Fin n → ℝ), IsSolution A K Δ B f d xStar →
          ‖xStar‖ ≤ (1 / (1 - N * ε)) * N * max ‖f‖ ‖d‖ := by
    obtain ⟨huniq, _⟩ := theorem_4_1 hwp hN hN_bound happrox hδ f d
    refine ⟨huniq, fun xStar hxStar ↦ ?_⟩
    have hx_deg : IsDegenerateSolution A φ ψ Δ B
        (residForcing Δ.zero_le_T (K - degenerateKernel φ ψ) f xStar) d xStar := by
      rw [isDegenerateSolution_def]
      exact isSolution_residForcing_iff.mpr
        (Eq.mpr (congrArg (fun K' ↦ IsSolution A K' Δ B f d xStar) hK_eq) hxStar)
    have hb1 := hN_bound _ _ _ hx_deg
    have hfor_bound :
        ‖residForcing Δ.zero_le_T (K - degenerateKernel φ ψ) f xStar‖ ≤ ‖f‖ + ε * ‖xStar‖ := by
      have hsub := norm_residForcing_sub_le hR f xStar 0
      rw [residForcing_zero, sub_zero] at hsub
      calc ‖residForcing Δ.zero_le_T (K - degenerateKernel φ ψ) f xStar‖
          ≤ ‖f‖ + ‖residForcing Δ.zero_le_T (K - degenerateKernel φ ψ) f xStar - f‖ :=
            norm_le_insert' _ f
        _ ≤ ‖f‖ + ε * ‖xStar‖ := by gcongr
    have hmax_le : max ‖residForcing Δ.zero_le_T (K - degenerateKernel φ ψ) f xStar‖ ‖d‖ ≤
        max ‖f‖ ‖d‖ + ε * ‖xStar‖ := by
      refine max_le ?_ ?_
      · exact hfor_bound.trans (by gcongr; exact le_max_left ‖f‖ ‖d‖)
      · exact (le_max_right ‖f‖ ‖d‖).trans
          (le_add_of_nonneg_right
            (mul_nonneg (pos_of_isEpsKernelApprox happrox).le (norm_nonneg xStar)))
    have hb2 : ‖xStar‖ ≤ N * max ‖f‖ ‖d‖ + (N * ε) * ‖xStar‖ := by
      calc ‖xStar‖ ≤ N * max ‖residForcing Δ.zero_le_T (K - degenerateKernel φ ψ) f xStar‖ ‖d‖ :=
            hb1
        _ ≤ N * (max ‖f‖ ‖d‖ + ε * ‖xStar‖) := mul_le_mul_of_nonneg_left hmax_le hN
        _ = N * max ‖f‖ ‖d‖ + (N * ε) * ‖xStar‖ := by ring
    have h1_sub : 0 < 1 - N * ε := sub_pos.mpr hδ
    have hmul : (1 - N * ε) * ‖xStar‖ ≤ N * max ‖f‖ ‖d‖ := by linarith
    calc ‖xStar‖ = (1 / (1 - N * ε)) * ((1 - N * ε) * ‖xStar‖) := by
          field_simp [h1_sub.ne']
      _ ≤ (1 / (1 - N * ε)) * (N * max ‖f‖ ‖d‖) :=
          mul_le_mul_of_nonneg_left hmul (one_div_nonneg.mpr h1_sub.le)
      _ = (1 / (1 - N * ε)) * N * max ‖f‖ ‖d‖ := by ring
  refine ⟨?_, fun f d x hx ↦ (hall f d).2 x hx⟩
  rw [isGeneralWellPosed_def]
  exact ⟨(1 / (1 - N * ε)) * N, hC, hall⟩

/-- **Theorem 4.3 (Necessary and sufficient criterion for well-posedness of (1.1)–(1.2),
Equation (4.10), `main.tex`, lines 707–729).** The general Fredholm integro-differential
multipoint problem (1.1)–(1.2) is well-posed if and only if there exist `ε > 0`, `k ∈ ℕ`,
an `ε`-approximating family `(φ, ψ)` for `K`, and a well-posedness constant `C_k ≥ 0` for the
corresponding degenerate-kernel problem (2.1)–(2.2) satisfying `C_k · ε < 1`. -/
theorem theorem_4_3 {n : ℕ} {T : ℝ}
    (A : C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ))
    (K : C(Set.Icc 0 T × Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ))
    (Δ : Partition T) (B : Fin (Δ.m + 1) → Matrix (Fin n) (Fin n) ℝ) :
    IsGeneralWellPosed A K Δ B ↔
      ∃ (ε : ℝ) (k : ℕ)
        (φ ψ : Fin k → C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ)) (C_k : ℝ),
        IsEpsKernelApprox Δ.zero_le_T K φ ψ ε ∧ 0 ≤ C_k ∧
          (∀ (f' : C(Set.Icc 0 T, Fin n → ℝ)) (d' : Fin n → ℝ),
            (∃! x : C(Set.Icc 0 T, Fin n → ℝ), IsDegenerateSolution A φ ψ Δ B f' d' x) ∧
            (∀ x : C(Set.Icc 0 T, Fin n → ℝ), IsDegenerateSolution A φ ψ Δ B f' d' x →
              ‖x‖ ≤ C_k * max ‖f'‖ ‖d'‖)) ∧
          C_k * ε < 1 := by
  constructor
  · intro hgwp
    rw [isGeneralWellPosed_def] at hgwp
    rcases hgwp with ⟨C, hC, hgwp⟩
    set ε : ℝ := 1 / (2 * (C + 1))
    have hε : 0 < ε := by positivity
    have hCε_lt : C * ε < 1 / 2 := by
      simp only [ε]
      rw [← mul_div_assoc, mul_one, div_lt_div_iff₀ (by positivity) zero_lt_two]
      linarith
    obtain ⟨k, φ, ψ, happrox⟩ := exists_isEpsKernelApprox Δ.zero_le_T K hε
    let genSolve (f' : C(Set.Icc 0 T, Fin n → ℝ)) (d' : Fin n → ℝ) :
        C(Set.Icc 0 T, Fin n → ℝ) :=
      Classical.choose ((hgwp f' d').1)
    have hgen_sol : ∀ f' d', IsSolution A K Δ B f' d' (genSolve f' d') :=
      fun f' d' ↦ ((hgwp f' d').1).choose_spec.1
    have hgen_bound : ∀ f' d' x', IsSolution A K Δ B f' d' x' → ‖x'‖ ≤ C * max ‖f'‖ ‖d'‖ :=
      fun f' d' ↦ (hgwp f' d').2
    have hR := isKernelL1Bound_degenerate_sub happrox
    have hK_eq : K + (degenerateKernel φ ψ - K) = degenerateKernel φ ψ :=
      add_sub_cancel K (degenerateKernel φ ψ)
    have hq_gen : C * ε < 1 := by linarith
    refine ⟨ε, k, φ, ψ, 2 * C, happrox, by linarith, fun f' d' ↦ ?_, by linarith⟩
    have hdual := contracting_bvp_convergence
      (K₀ := K) (R := degenerateKernel φ ψ - K) (solve := genSolve)
      hC hgen_sol hgen_bound hR hq_gen f' d'
    rw [hK_eq] at hdual
    have huniq_deg : ∃! x : C(Set.Icc 0 T, Fin n → ℝ), IsDegenerateSolution A φ ψ Δ B f' d' x := by
      simpa only [isDegenerateSolution_def] using hdual.1
    refine ⟨huniq_deg, fun x hx ↦ ?_⟩
    rw [isDegenerateSolution_def] at hx
    have hx_gen :
        IsSolution A K Δ B (residForcing Δ.zero_le_T (degenerateKernel φ ψ - K) f' x) d' x :=
      isSolution_residForcing_iff.mpr (hK_eq.symm ▸ hx)
    have hb1 : ‖x‖ ≤ C * max ‖residForcing Δ.zero_le_T (degenerateKernel φ ψ - K) f' x‖ ‖d'‖ :=
      hgen_bound _ _ _ hx_gen
    have hfor_bound :
        ‖residForcing Δ.zero_le_T (degenerateKernel φ ψ - K) f' x‖ ≤ ‖f'‖ + ε * ‖x‖ := by
      have hsub := norm_residForcing_sub_le hR f' x 0
      rw [residForcing_zero, sub_zero] at hsub
      calc ‖residForcing Δ.zero_le_T (degenerateKernel φ ψ - K) f' x‖
          ≤ ‖f'‖ + ‖residForcing Δ.zero_le_T (degenerateKernel φ ψ - K) f' x - f'‖ :=
            norm_le_insert' _ f'
        _ ≤ ‖f'‖ + ε * ‖x‖ := by gcongr
    have hmax_le : max ‖residForcing Δ.zero_le_T (degenerateKernel φ ψ - K) f' x‖ ‖d'‖ ≤
        max ‖f'‖ ‖d'‖ + ε * ‖x‖ := by
      refine max_le ?_ ?_
      · exact hfor_bound.trans (by gcongr; exact le_max_left ‖f'‖ ‖d'‖)
      · exact (le_max_right ‖f'‖ ‖d'‖).trans
          (le_add_of_nonneg_right (mul_nonneg hε.le (norm_nonneg x)))
    have hb2 : ‖x‖ ≤ C * max ‖f'‖ ‖d'‖ + (C * ε) * ‖x‖ := by
      calc ‖x‖ ≤ C * max ‖residForcing Δ.zero_le_T (degenerateKernel φ ψ - K) f' x‖ ‖d'‖ := hb1
        _ ≤ C * (max ‖f'‖ ‖d'‖ + ε * ‖x‖) := mul_le_mul_of_nonneg_left hmax_le hC
        _ = C * max ‖f'‖ ‖d'‖ + (C * ε) * ‖x‖ := by ring
    have h1_sub : 1 / 2 ≤ 1 - C * ε := by linarith
    have hmax_nonneg : 0 ≤ max ‖f'‖ ‖d'‖ := (norm_nonneg d').trans (le_max_right ‖f'‖ ‖d'‖)
    nlinarith [norm_nonneg x]
  · rintro ⟨ε, k, φ, ψ, C_k, happrox, hCk, hwp_all, hq⟩
    have hwp : IsWellPosed A φ ψ Δ B := (isWellPosed_def A φ ψ Δ B).mpr ⟨C_k, hCk, hwp_all⟩
    have h1q_pos : 0 < 1 - C_k * ε := sub_pos.mpr hq
    rw [isGeneralWellPosed_def]
    refine ⟨(1 / (1 - C_k * ε) + 1) * C_k,
      mul_nonneg (add_nonneg (one_div_nonneg.mpr h1q_pos.le) zero_le_one) hCk,
      fun f d ↦ ?_⟩
    obtain ⟨huniq, hconv⟩ := theorem_4_1 hwp hCk (fun f' d' ↦ (hwp_all f' d').2) happrox hq f d
    refine ⟨huniq, fun xStar hxStar ↦ ?_⟩
    have h0_bound := (hconv xStar hxStar).2 0
    rw [pow_zero, mul_one, iterSeq_zero] at h0_bound
    have hx0_bound : ‖degSolve hwp f d‖ ≤ C_k * max ‖f‖ ‖d‖ :=
      norm_degSolve_le hwp (fun f' d' ↦ (hwp_all f' d').2) f d
    calc ‖xStar‖ ≤ ‖degSolve hwp f d‖ + ‖xStar - degSolve hwp f d‖ :=
          norm_le_insert' xStar (degSolve hwp f d)
      _ ≤ C_k * max ‖f‖ ‖d‖ + (1 / (1 - C_k * ε)) * C_k * max ‖f‖ ‖d‖ :=
          add_le_add hx0_bound h0_bound
      _ = (1 / (1 - C_k * ε) + 1) * C_k * max ‖f‖ ‖d‖ := by ring

end MainTheorems

/-! ### Non-Vacuous Concrete Instantiation -/

section NonVacuousExample

/-- Concrete non-vacuous instantiation of Theorem 4.3 on `n = 2`, `T = 1`, uniform 2-subinterval
partition `Δ`, nontrivial matrix coefficient `A`, nontrivial Fredholm kernel `K`, and
Dirichlet-type multipoint condition `B_0 = I, B_1 = 0, B_2 = 0`. -/
theorem nonvacuous_example_wellPosed :
    ∃ (Δ : Partition (1 : ℝ))
      (A : C(Set.Icc (0 : ℝ) 1, Matrix (Fin 2) (Fin 2) ℝ))
      (K : C(Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1, Matrix (Fin 2) (Fin 2) ℝ))
      (B : Fin (Δ.m + 1) → Matrix (Fin 2) (Fin 2) ℝ),
      Δ.m = 2 ∧ A ≠ 0 ∧ K ≠ 0 ∧ (∀ i, B i = if i = 0 then 1 else 0) ∧
        IsGeneralWellPosed A K Δ B := by
  let Δ : Partition (1 : ℝ) := Partition.uniform zero_lt_one 2 (by norm_num)
  let A0 : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 1 then (1 / 2 : ℝ) else 0
  let A : C(Set.Icc (0 : ℝ) 1, Matrix (Fin 2) (Fin 2) ℝ) := ContinuousMap.const _ A0
  let K : C(Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1, Matrix (Fin 2) (Fin 2) ℝ) :=
    ⟨fun p ↦ Matrix.of fun i j : Fin 2 ↦
      if i = 0 ∧ j = 0 then (1 / 16 : ℝ) * p.1.1 * p.2.1
      else if i = 1 ∧ j = 1 then (1 / 16 : ℝ) * (1 - p.1.1)
      else 0, by
      refine continuous_matrix fun i j ↦ ?_
      simp only [Matrix.of_apply]
      split_ifs <;> fun_prop⟩
  let B : Fin (Δ.m + 1) → Matrix (Fin 2) (Fin 2) ℝ :=
    fun i ↦ if i = 0 then 1 else 0
  have hm_eq : Δ.m = 2 := Partition.uniform_m zero_lt_one 2 (by norm_num)
  have hT : (0 : ℝ) ≤ 1 := zero_le_one
  have hA_ne : A ≠ 0 := by
    intro h0
    have hval := congr_fun (congr_fun (DFunLike.congr_fun h0 ⟨0, Set.left_mem_Icc.mpr hT⟩) 0) 1
    simp [A, A0] at hval
  have hK_ne : K ≠ 0 := by
    intro h0
    let p₀ : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 :=
      (⟨0, Set.left_mem_Icc.mpr hT⟩, ⟨0, Set.left_mem_Icc.mpr hT⟩)
    have hval := congr_fun (congr_fun (DFunLike.congr_fun h0 p₀) 1) 1
    simp [K, p₀] at hval
  refine ⟨Δ, A, K, B, hm_eq, hA_ne, hK_ne, fun _ ↦ rfl, ?_⟩
  have hA0_norm : ‖A0‖ ≤ (1 / 2 : ℝ) := by
    rw [Matrix.linfty_opNorm_def]
    change ((Finset.univ.sup fun i : Fin 2 ↦ ∑ j : Fin 2, ‖A0 i j‖₊ : NNReal) : ℝ) ≤
      ((1 / 2 : NNReal) : ℝ)
    refine NNReal.coe_le_coe.mpr (Finset.sup_le fun i _ ↦ ?_)
    fin_cases i <;> norm_num [A0, Fin.sum_univ_two]
  have hA_bound : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖extendMatrix hT A s‖ ≤ 1 / 2 := by
    intro s _
    simpa [extendMatrix_def, A] using hA0_norm
  have hK_bound : ∀ p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1, ‖K p‖ ≤ 1 / 16 := by
    intro ⟨⟨t, ht⟩, ⟨τ, hτ⟩⟩
    rw [Matrix.linfty_opNorm_def]
    change
      ((Finset.univ.sup fun i : Fin 2 ↦ ∑ j : Fin 2, ‖K (⟨t, ht⟩, ⟨τ, hτ⟩) i j‖₊ : NNReal) : ℝ) ≤
        ((1 / 16 : NNReal) : ℝ)
    refine NNReal.coe_le_coe.mpr (Finset.sup_le fun i _ ↦ ?_)
    rw [← NNReal.coe_le_coe]
    fin_cases i
    · have h1 : |(1 / 16 : ℝ) * t * τ| ≤ 1 / 16 := by
        rw [abs_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) ht.1) hτ.1)]
        nlinarith [ht.1, ht.2, hτ.1, hτ.2]
      simpa [K, Fin.sum_univ_two, Real.norm_eq_abs] using h1
    · have h2 : |(1 / 16 : ℝ) * (1 - t)| ≤ 1 / 16 := by
        rw [abs_of_nonneg (mul_nonneg (by norm_num) (by linarith [ht.2]))]
        nlinarith [ht.1, ht.2]
      simpa [K, Fin.sum_univ_two, Real.norm_eq_abs] using h2
  have happrox : IsEpsKernelApprox Δ.zero_le_T K Fin.elim0 Fin.elim0 (1 / 8) := by
    rw [isEpsKernelApprox_iff]
    intro t
    have hpt : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
        ‖K (t, Set.projIcc 0 1 Δ.zero_le_T τ) -
          ∑ j : Fin 0, (Fin.elim0 j : C(Set.Icc (0 : ℝ) 1, Matrix (Fin 2) (Fin 2) ℝ)) t *
            (Fin.elim0 j : C(Set.Icc (0 : ℝ) 1, Matrix (Fin 2) (Fin 2) ℝ))
              (Set.projIcc 0 1 Δ.zero_le_T τ)‖ ≤ 1 / 16 := by
      intro τ _
      simp only [Finset.univ_eq_empty, Finset.sum_empty, sub_zero]
      exact hK_bound _
    have hint_cont : Continuous fun τ : ℝ ↦
        ‖K (t, Set.projIcc 0 1 Δ.zero_le_T τ) -
          ∑ j : Fin 0, (Fin.elim0 j : C(Set.Icc (0 : ℝ) 1, Matrix (Fin 2) (Fin 2) ℝ)) t *
            (Fin.elim0 j : C(Set.Icc (0 : ℝ) 1, Matrix (Fin 2) (Fin 2) ℝ))
              (Set.projIcc 0 1 Δ.zero_le_T τ)‖ :=
      continuous_norm_matrix_it (by
        simp only [Finset.univ_eq_empty, Finset.sum_empty, sub_zero]
        exact K.continuous.comp (continuous_const.prodMk continuous_projIcc))
    have hle : (∫ τ in (0 : ℝ)..1,
        ‖K (t, Set.projIcc 0 1 Δ.zero_le_T τ) -
          ∑ j : Fin 0, (Fin.elim0 j : C(Set.Icc (0 : ℝ) 1, Matrix (Fin 2) (Fin 2) ℝ)) t *
            (Fin.elim0 j : C(Set.Icc (0 : ℝ) 1, Matrix (Fin 2) (Fin 2) ℝ))
              (Set.projIcc 0 1 Δ.zero_le_T τ)‖) ≤ 1 * (1 / 16 : ℝ) := by
      refine (intervalIntegral.integral_mono_on zero_le_one (hint_cont.intervalIntegrable 0 1)
        intervalIntegrable_const hpt).trans_eq ?_
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    linarith
  have hbc_iff (x : C(Set.Icc (0 : ℝ) 1, Fin 2 → ℝ)) (d' : Fin 2 → ℝ) :
      (∑ i : Fin (Δ.m + 1), B i *ᵥ x ⟨Δ.nodes i, Δ.node_mem_Icc i⟩) = d' ↔
        x ⟨0, Set.left_mem_Icc.mpr hT⟩ = d' := by
    have hsum : (∑ i : Fin (Δ.m + 1), B i *ᵥ x ⟨Δ.nodes i, Δ.node_mem_Icc i⟩) =
        x ⟨0, Set.left_mem_Icc.mpr hT⟩ := by
      rw [Finset.sum_eq_single (0 : Fin (Δ.m + 1))]
      · simp only [B, ↓reduceIte, Matrix.one_mulVec]
        congr 1
        exact Subtype.ext Δ.left_eq
      · intro i _ hi
        simp [B, hi]
      · intro hmem
        exact (hmem (Finset.mem_univ _)).elim
    rw [hsum]
  have hdeg_iff (f' : C(Set.Icc (0 : ℝ) 1, Fin 2 → ℝ)) (d' : Fin 2 → ℝ)
      (x : C(Set.Icc (0 : ℝ) 1, Fin 2 → ℝ)) :
      IsDegenerateSolution A Fin.elim0 Fin.elim0 Δ B f' d' x ↔
        ∀ t : Set.Icc (0 : ℝ) 1,
          x t = TauCeti.linearPropagator (extendMatrix hT A) t.1 0 *ᵥ d' +
            ∫ s in (0 : ℝ)..t.1,
              TauCeti.linearPropagator (extendMatrix hT A) t.1 s *ᵥ extendVec hT f' s := by
    rw [isDegenerateSolution_def, isSolution_def, hbc_iff]
    have hrhs (t : ℝ) : fredholmRhs Δ.zero_le_T A (degenerateKernel Fin.elim0 Fin.elim0) f' x t =
        extendMatrix hT A t *ᵥ extendVec hT x t + extendVec hT f' t := by
      rw [fredholmRhs_def]
      dsimp only
      have hzero : (fun τ : ℝ ↦
          degenerateKernel (n := 2) (T := 1) Fin.elim0 Fin.elim0
            (Set.projIcc 0 1 Δ.zero_le_T t, Set.projIcc 0 1 Δ.zero_le_T τ) *ᵥ
            extendVec Δ.zero_le_T x τ) = fun _ ↦ 0 := by
        ext τ j
        simp [degenerateKernel_apply]
      rw [hzero, intervalIntegral.integral_zero, add_zero, extendMatrix_def, extendVec_def,
        extendVec_def]
    constructor
    · rintro ⟨hode, hx0⟩ ⟨t, ht⟩
      have heq := eq_linearPropagator_mulVec_add_integral_of_Icc
        (continuous_extendMatrix hT A) (continuous_extendVec hT f') zero_lt_one
        (continuous_extendVec hT x).continuousOn
        (fun s hs ↦ by simpa [hrhs s] using hode s hs) ht
      rw [extendVec_apply_mem hT x ht, extendVec_apply_mem hT x (Set.left_mem_Icc.mpr hT), hx0]
        at heq
      exact heq
    · intro hrep
      refine ⟨fun t ht ↦ ?_, ?_⟩
      · have hd := hasDerivAt_linearPropagator_mulVec_add_integral
          (continuous_extendMatrix hT A) (continuous_extendVec hT f') 0 d' t
        rw [hrhs t]
        have hev : extendVec hT x =ᶠ[𝓝 t] fun τ ↦
            TauCeti.linearPropagator (extendMatrix hT A) τ 0 *ᵥ d' +
              ∫ s in (0 : ℝ)..τ,
                TauCeti.linearPropagator (extendMatrix hT A) τ s *ᵥ extendVec hT f' s := by
          filter_upwards [isOpen_Ioo.mem_nhds ht] with τ hτ
          have hτ_mem : τ ∈ Set.Icc (0 : ℝ) 1 := ⟨hτ.1.le, hτ.2.le⟩
          rw [extendVec_apply_mem hT x hτ_mem]
          exact hrep ⟨τ, hτ_mem⟩
        exact (hd.congr_of_eventuallyEq hev).congr_deriv (by rw [hev.eq_of_nhds])
      · have h0 := hrep ⟨0, Set.left_mem_Icc.mpr hT⟩
        have hA' : @Continuous ℝ (Matrix (Fin 2) (Fin 2) ℝ) _
            (Matrix.linftyOpTopologicalSpace (Fin 2) (Fin 2) ℝ) (extendMatrix hT A) := by
          rw [Matrix.linftyOpTopologicalSpace_eq]
          exact continuous_extendMatrix hT A
        simpa [TauCeti.linearPropagator_self hA' 0] using h0
  rw [theorem_4_3]
  refine ⟨1 / 8, 0, Fin.elim0, Fin.elim0, 4, happrox, by norm_num, fun f' d' ↦ ?_, by norm_num⟩
  let xSol : C(Set.Icc (0 : ℝ) 1, Fin 2 → ℝ) :=
    ⟨fun t ↦ TauCeti.linearPropagator (extendMatrix hT A) t.1 0 *ᵥ d' +
      ∫ s in (0 : ℝ)..t.1,
        TauCeti.linearPropagator (extendMatrix hT A) t.1 s *ᵥ extendVec hT f' s,
      ((continuous_iff_continuousAt.mpr fun τ ↦
        (hasDerivAt_linearPropagator_mulVec_add_integral
          (continuous_extendMatrix hT A) (continuous_extendVec hT f') 0 d' τ).continuousAt).comp
        continuous_subtype_val)⟩
  refine ⟨⟨xSol, (hdeg_iff f' d' xSol).mpr fun t ↦ rfl, fun y hy ↦ ?_⟩, fun x hx ↦ ?_⟩
  · ext t i
    exact congr_fun ((hdeg_iff f' d' y).mp hy t) i
  · have hexp_le : Real.exp (1 / 2) ≤ 2 := by
      have h1 : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2) := by
        linarith [Real.add_one_le_exp (-1 / 2 : ℝ)]
      have h2 : Real.exp (-1 / 2) = (Real.exp (1 / 2))⁻¹ := by
        rw [← Real.exp_neg]; ring_nf
      rw [h2, le_inv_comm₀ (by positivity) (Real.exp_pos _)] at h1
      linarith
    refine (ContinuousMap.norm_le x (mul_nonneg (by norm_num)
      ((norm_nonneg d').trans (le_max_right ‖f'‖ ‖d'‖)))).mpr fun t ↦ ?_
    rw [(hdeg_iff f' d' x).mp hx t]
    have hterm1 : ‖TauCeti.linearPropagator (extendMatrix hT A) t.1 0 *ᵥ d'‖ ≤
        Real.exp ((1 / 2) * (t.1 - 0)) * ‖d'‖ :=
      (Matrix.linfty_opNorm_mulVec _ d').trans
        (mul_le_mul_of_nonneg_right
          (norm_linearPropagator_le_exp (continuous_extendMatrix hT A) hA_bound
            le_rfl t.2.1 t.2.2) (norm_nonneg d'))
    have hterm2 : ‖∫ s in (0 : ℝ)..t.1,
        TauCeti.linearPropagator (extendMatrix hT A) t.1 s *ᵥ extendVec hT f' s‖ ≤
        Real.exp ((1 / 2) * (t.1 - 0)) * ∫ s in (0 : ℝ)..t.1, ‖extendVec hT f' s‖ :=
      norm_integral_linearPropagator_mulVec_le (continuous_extendMatrix hT A) hA_bound
        (continuous_extendVec hT f').continuousOn t.2
    have hexp_t : Real.exp ((1 / 2) * (t.1 - 0)) ≤ 2 := by
      calc Real.exp ((1 / 2) * (t.1 - 0))
          ≤ Real.exp (1 / 2) := Real.exp_le_exp.mpr (by nlinarith [t.2.1, t.2.2])
        _ ≤ 2 := hexp_le
    have hint_f : (∫ s in (0 : ℝ)..t.1, ‖extendVec hT f' s‖) ≤ ‖f'‖ := by
      have hle : (∫ s in (0 : ℝ)..t.1, ‖extendVec hT f' s‖) ≤ (t.1 - 0) * ‖f'‖ := by
        refine (intervalIntegral.integral_mono_on t.2.1
          ((continuous_extendVec hT f').norm.intervalIntegrable 0 t.1)
          (intervalIntegrable_const (c := ‖f'‖)) fun s _ ↦ ?_).trans_eq ?_
        · rw [extendVec_def]
          exact ContinuousMap.norm_coe_le_norm f' _
        · rw [intervalIntegral.integral_const, smul_eq_mul]
      calc (∫ s in (0 : ℝ)..t.1, ‖extendVec hT f' s‖)
          ≤ (t.1 - 0) * ‖f'‖ := hle
        _ ≤ 1 * ‖f'‖ := mul_le_mul_of_nonneg_right (by linarith [t.2.2]) (norm_nonneg f')
        _ = ‖f'‖ := one_mul _
    calc ‖TauCeti.linearPropagator (extendMatrix hT A) t.1 0 *ᵥ d' +
            ∫ s in (0 : ℝ)..t.1,
              TauCeti.linearPropagator (extendMatrix hT A) t.1 s *ᵥ extendVec hT f' s‖
        ≤ ‖TauCeti.linearPropagator (extendMatrix hT A) t.1 0 *ᵥ d'‖ +
            ‖∫ s in (0 : ℝ)..t.1,
              TauCeti.linearPropagator (extendMatrix hT A) t.1 s *ᵥ extendVec hT f' s‖ :=
          norm_add_le _ _
      _ ≤ 2 * ‖d'‖ + 2 * ‖f'‖ := add_le_add
          (hterm1.trans (mul_le_mul_of_nonneg_right hexp_t (norm_nonneg d')))
          (hterm2.trans (mul_le_mul hexp_t hint_f
            (intervalIntegral.integral_nonneg t.2.1 fun _ _ ↦ norm_nonneg _) zero_le_two))
      _ ≤ 4 * max ‖f'‖ ‖d'‖ := by
          have := le_max_left ‖f'‖ ‖d'‖
          have := le_max_right ‖f'‖ ‖d'‖
          linarith

end NonVacuousExample

end Papers.arxiv_2309_15805
