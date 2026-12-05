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

public import PaperLib.Analysis.ODE.Wronskian

import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import TauCeti.Analysis.Matrix.Normed

/-!
# Degenerate-Kernel Approximation, Matrix Perturbation, and Propagator Norm Bounds

Analytical foundations for approximating and estimating multipoint boundary value problems for
systems of Fredholm integro-differential equations:

1. **Uniform degenerate-kernel approximation**: Stone–Weierstrass density of finite sums of
   separable matrix products `φ_j(t) ψ_j(τ)` on `[0, T] × [0, T]`, equivalence between pointwise
   and uniform-supremum `L¹`-kernel error bounds over `[0, T]`, and operator-norm bounds on the
   residual Fredholm integral operator.
2. **Banach–Neumann matrix perturbation invertibility**: invertibility and explicit `L∞`
   operator-norm inverse estimates for `1 - G` when `‖G‖ < 1`, and for perturbed matrices `Q`
   near an invertible matrix `Q_approx` when `‖Q_approx⁻¹‖ * ε_bound < 1`.
3. **Linear propagator Grönwall and variation-of-constants norm estimates**: exponential growth
   `‖linearPropagator A t τ‖ ≤ exp (α (t - τ))`, the integral identity
   `linearPropagator A t a - 1 = ∫ τ in a..t, linearPropagator A t τ * A τ`, and matrix and vector
   Duhamel integral bounds.

## Main declarations

* `Papers.arxiv_2309_15805.IsEpsKernelApprox`,
  `Papers.arxiv_2309_15805.isEpsKernelApprox_def`,
  `Papers.arxiv_2309_15805.isEpsKernelApprox_iff`,
  `Papers.arxiv_2309_15805.isEpsKernelApprox_iff_sSup_lt`,
  `Papers.arxiv_2309_15805.pos_of_isEpsKernelApprox`: uniform `L¹` degenerate-kernel
  approximation over `[0, T]`.
* `Papers.arxiv_2309_15805.norm_integral_kernel_sub_mulVec_le`,
  `Papers.arxiv_2309_15805.norm_integral_deg_sub_kernel_mulVec_le`,
  `Papers.arxiv_2309_15805.exists_isEpsKernelApprox`: residual Fredholm operator bounds and
  Stone–Weierstrass existence of finite separable continuous matrix approximations.
* `Papers.arxiv_2309_15805.isUnit_one_sub_of_norm_lt_one_matrix`,
  `Papers.arxiv_2309_15805.norm_inv_one_sub_le_of_norm_lt_one_matrix`,
  `Papers.arxiv_2309_15805.isUnit_of_norm_sub_le_of_mul_lt_one`,
  `Papers.arxiv_2309_15805.norm_inv_le_of_norm_sub_le_of_mul_lt_one`: Neumann-series and
  nearby-matrix invertibility criteria with explicit `L∞`-operator-norm inverse bounds.
* `Papers.arxiv_2309_15805.norm_linearPropagator_le_exp`,
  `Papers.arxiv_2309_15805.linearPropagator_sub_one_eq_integral`,
  `Papers.arxiv_2309_15805.norm_integral_linearPropagator_mul_self_le`,
  `Papers.arxiv_2309_15805.norm_integral_linearPropagator_mul_le`,
  `Papers.arxiv_2309_15805.norm_integral_linearPropagator_mulVec_le`: Grönwall and Duhamel
  estimates for `TauCeti.linearPropagator`.

## Source correspondence

- Section 2, Equations (2.25)–(2.29) (`main.tex`, lines 326–390):
  `Papers.arxiv_2309_15805.norm_linearPropagator_le_exp`,
  `Papers.arxiv_2309_15805.linearPropagator_sub_one_eq_integral`,
  `Papers.arxiv_2309_15805.norm_integral_linearPropagator_mul_self_le`,
  `Papers.arxiv_2309_15805.norm_integral_linearPropagator_mul_le`,
  `Papers.arxiv_2309_15805.norm_integral_linearPropagator_mulVec_le`.
- Section 3, perturbation invertibility criterion (`main.tex`, lines 595–600):
  `Papers.arxiv_2309_15805.isUnit_one_sub_of_norm_lt_one_matrix`,
  `Papers.arxiv_2309_15805.norm_inv_one_sub_le_of_norm_lt_one_matrix`,
  `Papers.arxiv_2309_15805.isUnit_of_norm_sub_le_of_mul_lt_one`,
  `Papers.arxiv_2309_15805.norm_inv_le_of_norm_sub_le_of_mul_lt_one`.
- Section 4, Equation (4.1) and residual kernel estimates (`main.tex`, lines 629–634, 671–675,
  717–720): `Papers.arxiv_2309_15805.IsEpsKernelApprox`,
  `Papers.arxiv_2309_15805.isEpsKernelApprox_iff_sSup_lt`,
  `Papers.arxiv_2309_15805.pos_of_isEpsKernelApprox`,
  `Papers.arxiv_2309_15805.norm_integral_kernel_sub_mulVec_le`,
  `Papers.arxiv_2309_15805.norm_integral_deg_sub_kernel_mulVec_le`,
  `Papers.arxiv_2309_15805.exists_isEpsKernelApprox`.

## Formalization Notes

None.
-/

public section

open scoped Matrix Matrix.Norms.Operator Topology

namespace Papers.arxiv_2309_15805

/-! ### Degenerate-Kernel Weierstrass Approximation -/

section KernelApprox

/-- Uniform `L¹`-error predicate stating that the finite family of continuous matrix factors
`φ, ψ : Fin k → C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ)` approximates `K` on `[0, T] × [0, T]`
within `ε` in the `L¹([0, T])` integral norm uniformly in `t ∈ [0, T]`. -/
def IsEpsKernelApprox {n k : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (K : C(Set.Icc 0 T × Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ))
    (φ ψ : Fin k → C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ)) (ε : ℝ) : Prop :=
  ∀ t : Set.Icc 0 T,
    (∫ τ in (0 : ℝ)..T,
      ‖K (t, Set.projIcc 0 T hT τ) - ∑ j : Fin k, φ j t * ψ j (Set.projIcc 0 T hT τ)‖) < ε

/-- Definitional unfolding of `IntegroDiffBVP.IsEpsKernelApprox`. -/
theorem isEpsKernelApprox_def {n k : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (K : C(Set.Icc 0 T × Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ))
    (φ ψ : Fin k → C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ)) (ε : ℝ) :
    IsEpsKernelApprox hT K φ ψ ε = ∀ t : Set.Icc 0 T,
      (∫ τ in (0 : ℝ)..T,
        ‖K (t, Set.projIcc 0 T hT τ) - ∑ j : Fin k, φ j t * ψ j (Set.projIcc 0 T hT τ)‖) < ε := by
  rfl

@[simp, grind =]
theorem isEpsKernelApprox_iff {n k : ℕ} {T : ℝ} {hT : 0 ≤ T}
    {K : C(Set.Icc 0 T × Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ)}
    {φ ψ : Fin k → C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ)} {ε : ℝ} :
    IsEpsKernelApprox hT K φ ψ ε ↔ ∀ t : Set.Icc 0 T,
      (∫ τ in (0 : ℝ)..T,
        ‖K (t, Set.projIcc 0 T hT τ) - ∑ j : Fin k, φ j t * ψ j (Set.projIcc 0 T hT τ)‖) < ε := by
  rfl

private theorem continuous_finset_sum_map {ι X E : Type*} [TopologicalSpace X] [AddCommMonoid E]
    [TopologicalSpace E] [ContinuousAdd E] (s : Finset ι) {f : ι → X → E}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem continuous_kernelError {n k : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (K : C(Set.Icc 0 T × Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ))
    (φ ψ : Fin k → C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ)) :
    Continuous fun q : Set.Icc 0 T × ℝ ↦
      K (q.1, Set.projIcc 0 T hT q.2) - ∑ j : Fin k, φ j q.1 * ψ j (Set.projIcc 0 T hT q.2) := by
  have hproj : Continuous fun q : Set.Icc 0 T × ℝ ↦ Set.projIcc 0 T hT q.2 :=
    continuous_projIcc.comp continuous_snd
  have hK : Continuous fun q : Set.Icc 0 T × ℝ ↦ K (q.1, Set.projIcc 0 T hT q.2) :=
    K.continuous.comp (continuous_fst.prodMk hproj)
  refine hK.sub (continuous_finset_sum_map Finset.univ fun j _ ↦ ?_)
  exact ((φ j).continuous.comp continuous_fst).mul ((ψ j).continuous.comp hproj)

private theorem continuous_norm_matrix {n : ℕ} {X : Type*} [TopologicalSpace X]
    {f : X → Matrix (Fin n) (Fin n) ℝ} (hf : Continuous f) : Continuous fun x ↦ ‖f x‖ := by
  let _ : TopologicalSpace (Matrix (Fin n) (Fin n) ℝ) :=
    Matrix.linftyOpTopologicalSpace (Fin n) (Fin n) ℝ
  have hf' : @Continuous X (Matrix (Fin n) (Fin n) ℝ) _
      (Matrix.linftyOpTopologicalSpace (Fin n) (Fin n) ℝ) f := by
    rwa [Matrix.linftyOpTopologicalSpace_eq (Fin n) (Fin n) ℝ]
  exact hf'.norm

/-- Equivalence between `Papers.arxiv_2309_15805.IsEpsKernelApprox` and the strict bound `< ε` on
the supremum over `t ∈ [0, T]` of the `L¹([0, T])` kernel approximation error. -/
theorem isEpsKernelApprox_iff_sSup_lt {n k : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (K : C(Set.Icc 0 T × Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ))
    (φ ψ : Fin k → C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ)) (ε : ℝ) :
    IsEpsKernelApprox hT K φ ψ ε ↔
      sSup (Set.range fun t : Set.Icc 0 T ↦ ∫ τ in (0 : ℝ)..T,
        ‖K (t, Set.projIcc 0 T hT τ) - ∑ j : Fin k, φ j t * ψ j (Set.projIcc 0 T hT τ)‖) < ε := by
  have hne_type : Nonempty (Set.Icc 0 T) := ⟨⟨0, Set.left_mem_Icc.mpr hT⟩⟩
  set g : Set.Icc 0 T → ℝ := fun t ↦ ∫ τ in (0 : ℝ)..T,
    ‖K (t, Set.projIcc 0 T hT τ) - ∑ j : Fin k, φ j t * ψ j (Set.projIcc 0 T hT τ)‖
  have hg : Continuous g := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (continuous_norm_matrix (continuous_kernelError hT K φ ψ)) 0 T
  have hbdd : BddAbove (Set.range g) := (isCompact_range hg).bddAbove
  rw [isEpsKernelApprox_iff]
  refine ⟨fun hall ↦ ?_, fun hsup t ↦ (le_csSup hbdd (Set.mem_range_self t)).trans_lt hsup⟩
  obtain ⟨t₀, -, hmax⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hg.continuousOn
  refine (csSup_le (Set.range_nonempty g) ?_).trans_lt (hall t₀)
  rintro _ ⟨t, rfl⟩
  exact hmax (Set.mem_univ t)

/-- Any tolerance `ε` witnessing `Papers.arxiv_2309_15805.IsEpsKernelApprox` is strictly
positive. -/
theorem pos_of_isEpsKernelApprox {n k : ℕ} {T : ℝ} {hT : 0 ≤ T}
    {K : C(Set.Icc 0 T × Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ)}
    {φ ψ : Fin k → C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ)} {ε : ℝ}
    (h : IsEpsKernelApprox hT K φ ψ ε) : 0 < ε := by
  let t₀ : Set.Icc 0 T := ⟨0, Set.left_mem_Icc.mpr hT⟩
  exact (intervalIntegral.integral_nonneg hT fun _ _ ↦ norm_nonneg _).trans_lt (h t₀)

/-- Under an `ε`-kernel approximation on `[0, T]`, the residual integral operator with kernel
`K - ∑ j, φ j * ψ j` applied to any `y : C(Set.Icc 0 T, Fin n → ℝ)` has norm at most `ε * ‖y‖` at
every `t ∈ [0, T]`. -/
theorem norm_integral_kernel_sub_mulVec_le {n k : ℕ} {T : ℝ} {hT : 0 ≤ T}
    {K : C(Set.Icc 0 T × Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ)}
    {φ ψ : Fin k → C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ)} {ε : ℝ}
    (h : IsEpsKernelApprox hT K φ ψ ε) (y : C(Set.Icc 0 T, Fin n → ℝ)) (t : Set.Icc 0 T) :
    ‖∫ τ in (0 : ℝ)..T,
        (K (t, Set.projIcc 0 T hT τ) - ∑ j : Fin k, φ j t * ψ j (Set.projIcc 0 T hT τ)) *ᵥ
          y (Set.projIcc 0 T hT τ)‖ ≤ ε * ‖y‖ := by
  set D : ℝ → Matrix (Fin n) (Fin n) ℝ := fun τ ↦
    K (t, Set.projIcc 0 T hT τ) - ∑ j : Fin k, φ j t * ψ j (Set.projIcc 0 T hT τ)
  have hD : Continuous D := (continuous_kernelError hT K φ ψ).comp (Continuous.prodMk_right t)
  have hint : IntervalIntegrable (fun τ ↦ ‖D τ‖ * ‖y‖) MeasureTheory.volume 0 T :=
    ((continuous_norm_matrix hD).mul continuous_const).intervalIntegrable 0 T
  have hpt : ∀ τ : ℝ, ‖D τ *ᵥ y (Set.projIcc 0 T hT τ)‖ ≤ ‖D τ‖ * ‖y‖ := fun τ ↦
    (Matrix.linfty_opNorm_mulVec (D τ) _).trans
      (mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm y _) (norm_nonneg _))
  calc ‖∫ τ in (0 : ℝ)..T, D τ *ᵥ y (Set.projIcc 0 T hT τ)‖
      ≤ ∫ τ in (0 : ℝ)..T, ‖D τ‖ * ‖y‖ := intervalIntegral.norm_integral_le_of_norm_le hT
          (Filter.Eventually.of_forall fun τ _ ↦ hpt τ) hint
    _ = (∫ τ in (0 : ℝ)..T, ‖D τ‖) * ‖y‖ := intervalIntegral.integral_mul_const _ _
    _ ≤ ε * ‖y‖ := mul_le_mul_of_nonneg_right (h t).le (norm_nonneg y)

/-- Symmetric companion to `Papers.arxiv_2309_15805.norm_integral_kernel_sub_mulVec_le` for the
negated residual kernel `(∑ j, φ j * ψ j) - K`. -/
theorem norm_integral_deg_sub_kernel_mulVec_le {n k : ℕ} {T : ℝ} {hT : 0 ≤ T}
    {K : C(Set.Icc 0 T × Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ)}
    {φ ψ : Fin k → C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ)} {ε : ℝ}
    (h : IsEpsKernelApprox hT K φ ψ ε) (y : C(Set.Icc 0 T, Fin n → ℝ)) (t : Set.Icc 0 T) :
    ‖∫ τ in (0 : ℝ)..T,
        ((∑ j : Fin k, φ j t * ψ j (Set.projIcc 0 T hT τ)) - K (t, Set.projIcc 0 T hT τ)) *ᵥ
          y (Set.projIcc 0 T hT τ)‖ ≤ ε * ‖y‖ := by
  have heq :
      (fun τ : ℝ ↦ ((∑ j : Fin k, φ j t * ψ j (Set.projIcc 0 T hT τ)) -
          K (t, Set.projIcc 0 T hT τ)) *ᵥ y (Set.projIcc 0 T hT τ)) =
        fun τ : ℝ ↦ -((K (t, Set.projIcc 0 T hT τ) -
          ∑ j : Fin k, φ j t * ψ j (Set.projIcc 0 T hT τ)) *ᵥ y (Set.projIcc 0 T hT τ)) := by
    ext τ i
    simp only [← neg_sub (K (t, Set.projIcc 0 T hT τ)), Matrix.neg_mulVec, Pi.neg_apply]
  rw [heq, intervalIntegral.integral_neg, norm_neg]
  exact norm_integral_kernel_sub_mulVec_le h y t

private noncomputable def separableSubalgebra (X : Type*) [TopologicalSpace X] :
    Subalgebra ℝ C(X × X, ℝ) :=
  Algebra.adjoin ℝ {h : C(X × X, ℝ) | ∃ (u v : C(X, ℝ)),
    h = (u.comp (.fst : C(X × X, X))) * (v.comp (.snd : C(X × X, X)))}

private theorem exists_fin_sum_eq_of_mem_separableSubalgebra {X : Type*} [TopologicalSpace X]
    {g : C(X × X, ℝ)} (hg : g ∈ separableSubalgebra X) :
    ∃ (m : ℕ) (u v : Fin m → C(X, ℝ)), ∀ p : X × X, g p = ∑ r : Fin m, u r p.1 * v r p.2 := by
  induction hg using Algebra.adjoin_induction with
  | mem h hh =>
    obtain ⟨u, v, rfl⟩ := hh
    exact ⟨1, fun _ ↦ u, fun _ ↦ v, fun p ↦ by simp⟩
  | algebraMap c =>
    exact ⟨1, fun _ ↦ .const X c, fun _ ↦ .const X 1, fun p ↦ by simp⟩
  | add f₁ f₂ _ _ ih₁ ih₂ =>
    obtain ⟨m₁, u₁, v₁, h₁⟩ := ih₁
    obtain ⟨m₂, u₂, v₂, h₂⟩ := ih₂
    refine ⟨m₁ + m₂, Fin.append u₁ u₂, Fin.append v₁ v₂, fun p ↦ ?_⟩
    rw [ContinuousMap.add_apply, h₁ p, h₂ p, Fin.sum_univ_add]
    simp [Fin.append_left, Fin.append_right]
  | mul f₁ f₂ _ _ ih₁ ih₂ =>
    obtain ⟨m₁, u₁, v₁, h₁⟩ := ih₁
    obtain ⟨m₂, u₂, v₂, h₂⟩ := ih₂
    let e : Fin (m₁ * m₂) ≃ Fin m₁ × Fin m₂ := finProdFinEquiv.symm
    refine ⟨m₁ * m₂, fun r ↦ u₁ (e r).1 * u₂ (e r).2, fun r ↦ v₁ (e r).1 * v₂ (e r).2, fun p ↦ ?_⟩
    rw [ContinuousMap.mul_apply, h₁ p, h₂ p, Finset.sum_mul_sum]
    have hprod_sum :
        (∑ i : Fin m₁, ∑ j : Fin m₂, u₁ i p.1 * v₁ i p.2 * (u₂ j p.1 * v₂ j p.2)) =
          ∑ q : Fin m₁ × Fin m₂, (u₁ q.1 p.1 * u₂ q.2 p.1) * (v₁ q.1 p.2 * v₂ q.2 p.2) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hprod_sum, ← e.sum_comp]
    rfl

private theorem exists_separable_scalar_approx {T : ℝ}
    (f : C(Set.Icc 0 T × Set.Icc 0 T, ℝ)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (m : ℕ) (u v : Fin m → C(Set.Icc 0 T, ℝ)),
      ∀ p : Set.Icc 0 T × Set.Icc 0 T, |f p - ∑ r : Fin m, u r p.1 * v r p.2| < δ := by
  have hsep : (separableSubalgebra (Set.Icc 0 T)).SeparatesPoints := by
    intro x y hxy
    have hxy' : (x.1 : ℝ) ≠ y.1 ∨ (x.2 : ℝ) ≠ y.2 := by
      by_contra hno
      push Not at hno
      exact hxy (Prod.ext (Subtype.ext hno.1) (Subtype.ext hno.2))
    let idMap : C(Set.Icc 0 T, ℝ) := ⟨Subtype.val, continuous_subtype_val⟩
    rcases hxy' with h1 | h2
    · let g : C(Set.Icc 0 T × Set.Icc 0 T, ℝ) :=
        (idMap.comp .fst) * ((ContinuousMap.const _ (1 : ℝ)).comp .snd)
      exact ⟨g, ⟨g, Algebra.subset_adjoin ⟨idMap, .const _ 1, rfl⟩, rfl⟩, by simpa [g, idMap]⟩
    · let g : C(Set.Icc 0 T × Set.Icc 0 T, ℝ) :=
        ((ContinuousMap.const _ (1 : ℝ)).comp .fst) * (idMap.comp .snd)
      exact ⟨g, ⟨g, Algebra.subset_adjoin ⟨.const _ 1, idMap, rfl⟩, rfl⟩, by simpa [g, idMap]⟩
  obtain ⟨⟨g, hg⟩, hnear⟩ :=
    ContinuousMap.exists_mem_subalgebra_near_continuous_of_separatesPoints
      (separableSubalgebra (Set.Icc 0 T)) hsep f f.continuous δ hδ
  obtain ⟨m, u, v, huv⟩ := exists_fin_sum_eq_of_mem_separableSubalgebra hg
  exact ⟨m, u, v, fun p ↦ by rw [← huv p, abs_sub_comm]; exact hnear p⟩

private theorem linfty_opNorm_le_of_entry_le {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) {C : ℝ}
    (hC : 0 ≤ C) (hM : ∀ i j : Fin n, |M i j| ≤ C) : ‖M‖ ≤ n * C := by
  rw [Matrix.linfty_opNorm_def]
  let c : NNReal := ⟨C, hC⟩
  have hsup : ((Finset.univ : Finset (Fin n)).sup fun i ↦ ∑ j : Fin n, ‖M i j‖₊) ≤
      (n : NNReal) * c := Finset.sup_le fun i _ ↦ by
    calc (∑ j : Fin n, ‖M i j‖₊) ≤ ∑ _ : Fin n, c := Finset.sum_le_sum fun j _ ↦
          Subtype.mk_le_mk.mpr (by simpa [Real.norm_eq_abs] using hM i j)
      _ = (n : NNReal) * c := by simp [nsmul_eq_mul]
  exact NNReal.coe_le_coe.mpr hsup

/-- **Weierstrass degenerate-kernel approximation theorem.** For every continuous matrix kernel
`K : C(Set.Icc 0 T × Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ)` on `[0, T] × [0, T]` with `0 ≤ T`
and every `ε > 0`, there exist `k : ℕ` and continuous matrix factors
`φ, ψ : Fin k → C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ)` satisfying
`IsEpsKernelApprox hT K φ ψ ε`. -/
theorem exists_isEpsKernelApprox {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (K : C(Set.Icc 0 T × Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (k : ℕ) (φ ψ : Fin k → C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ)),
      IsEpsKernelApprox hT K φ ψ ε := by
  rcases eq_zero_or_pos n with rfl | hn
  · refine ⟨0, Fin.elim0, Fin.elim0, fun t ↦ ?_⟩
    have hzero : (fun τ : ℝ ↦ ‖K (t, Set.projIcc 0 T hT τ) -
        ∑ j : Fin 0, (Fin.elim0 j : C(Set.Icc 0 T, Matrix (Fin 0) (Fin 0) ℝ)) t *
          (Fin.elim0 j : C(Set.Icc 0 T, Matrix (Fin 0) (Fin 0) ℝ))
            (Set.projIcc 0 T hT τ)‖) = fun _ ↦ 0 := by
      ext τ
      rw [Subsingleton.elim (K (t, Set.projIcc 0 T hT τ) - _) 0, norm_zero]
    rwa [hzero, intervalIntegral.integral_zero]
  rcases hT.eq_or_lt with rfl | hTpos
  · exact ⟨0, Fin.elim0, Fin.elim0, fun _ ↦ by simpa using hε⟩
  set δ : ℝ := ε / (2 * n * T)
  have hδ : 0 < δ := by positivity
  have hentry (p : Fin n × Fin n) : ∃ (m : ℕ) (u v : Fin m → C(Set.Icc 0 T, ℝ)),
      ∀ q : Set.Icc 0 T × Set.Icc 0 T, |K q p.1 p.2 - ∑ r : Fin m, u r q.1 * v r q.2| < δ := by
    let Kp : C(Set.Icc 0 T × Set.Icc 0 T, ℝ) := ⟨fun q ↦ K q p.1 p.2,
      (continuous_apply p.2).comp ((continuous_apply p.1).comp K.continuous)⟩
    exact exists_separable_scalar_approx Kp hδ
  choose m u v huv using hentry
  let i₀ : Fin n := ⟨0, hn⟩
  let S := Σ p : Fin n × Fin n, Fin (m p)
  let e : Fin (Fintype.card S) ≃ S := (Fintype.equivFin S).symm
  let φ : Fin (Fintype.card S) → C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ) := fun l ↦
    ⟨fun t ↦ Matrix.single (e l).1.1 i₀ (u (e l).1 (e l).2 t), continuous_matrix fun i j ↦ by
      simp only [Matrix.single]
      by_cases h : (e l).1.1 = i ∧ i₀ = j
      · simpa [h] using (u (e l).1 (e l).2).continuous
      · simpa [h] using continuous_const⟩
  let ψ : Fin (Fintype.card S) → C(Set.Icc 0 T, Matrix (Fin n) (Fin n) ℝ) := fun l ↦
    ⟨fun τ ↦ Matrix.single i₀ (e l).1.2 (v (e l).1 (e l).2 τ), continuous_matrix fun i j ↦ by
      simp only [Matrix.single]
      by_cases h : i₀ = i ∧ (e l).1.2 = j
      · simpa [h] using (v (e l).1 (e l).2).continuous
      · simpa [h] using continuous_const⟩
  refine ⟨Fintype.card S, φ, ψ, fun t ↦ ?_⟩
  have hsum_eq (q : Set.Icc 0 T × Set.Icc 0 T) :
      (∑ l : Fin (Fintype.card S), φ l q.1 * ψ l q.2) =
        Matrix.of fun i j ↦ ∑ r : Fin (m (i, j)), u (i, j) r q.1 * v (i, j) r q.2 := by
    have hcomp : (∑ l : Fin (Fintype.card S), φ l q.1 * ψ l q.2) =
        ∑ s : S, Matrix.single s.1.1 i₀ (u s.1 s.2 q.1) *
          Matrix.single i₀ s.1.2 (v s.1 s.2 q.2) :=
      e.sum_comp (fun s : S ↦
        Matrix.single s.1.1 i₀ (u s.1 s.2 q.1) * Matrix.single i₀ s.1.2 (v s.1 s.2 q.2))
    rw [hcomp]
    simp_rw [Matrix.single_mul_single_same]
    rw [Fintype.sum_sigma]
    ext i j
    rw [Matrix.sum_apply, Matrix.of_apply, Finset.sum_eq_single (i, j)]
    · simp [Matrix.sum_apply, Matrix.single]
    · intro p _ hp
      rw [Matrix.sum_apply]
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      simp only [Matrix.single, Matrix.of_apply, ite_eq_right_iff, and_imp]
      rintro rfl rfl
      exact (hp rfl).elim
    · intro hmem
      exact (hmem (Finset.mem_univ _)).elim
  have hnorm_le (q : Set.Icc 0 T × Set.Icc 0 T) :
      ‖K q - ∑ l : Fin (Fintype.card S), φ l q.1 * ψ l q.2‖ ≤ n * δ := by
    refine linfty_opNorm_le_of_entry_le _ hδ.le fun i j ↦ ?_
    rw [hsum_eq q, Matrix.sub_apply, Matrix.of_apply]
    exact (huv (i, j) q).le
  have hint_cont : Continuous fun τ : ℝ ↦
      ‖K (t, Set.projIcc 0 T hT τ) -
        ∑ l : Fin (Fintype.card S), φ l t * ψ l (Set.projIcc 0 T hT τ)‖ :=
    continuous_norm_matrix ((continuous_kernelError hT K φ ψ).comp (Continuous.prodMk_right t))
  have hint_le :
      (∫ τ in (0 : ℝ)..T, ‖K (t, Set.projIcc 0 T hT τ) -
          ∑ l : Fin (Fintype.card S), φ l t * ψ l (Set.projIcc 0 T hT τ)‖) ≤ T * (n * δ) := by
    refine (intervalIntegral.integral_mono_on hT (hint_cont.intervalIntegrable 0 T)
      intervalIntegrable_const fun τ _ ↦ hnorm_le (t, Set.projIcc 0 T hT τ)).trans_eq ?_
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hcalc : T * (n * δ) = ε / 2 := by simp only [δ]; field_simp
  exact hint_le.trans_lt (by linarith)

end KernelApprox

/-! ### Banach–Neumann Matrix Perturbation Invertibility -/

section MatrixPerturbation

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Neumann-series invertibility for real square matrices.** If the `L∞` operator norm of
`G : Matrix ι ι ℝ` satisfies `‖G‖ < 1`, then `1 - G` is invertible. -/
theorem isUnit_one_sub_of_norm_lt_one_matrix {G : Matrix ι ι ℝ} (hG : ‖G‖ < 1) :
    IsUnit (1 - G) :=
  isUnit_one_sub_of_norm_lt_one hG

/-- **Neumann-series inverse norm bound for real square matrices.** On a nonempty index type `ι`,
if `‖G‖ < 1`, then `‖(1 - G)⁻¹‖ ≤ (1 - ‖G‖)⁻¹`. -/
theorem norm_inv_one_sub_le_of_norm_lt_one_matrix [Nonempty ι] {G : Matrix ι ι ℝ}
    (hG : ‖G‖ < 1) : ‖(1 - G)⁻¹‖ ≤ (1 - ‖G‖)⁻¹ := by
  rw [Matrix.nonsing_inv_eq_ringInverse, ← geom_series_eq_inverse G hG]
  have h := tsum_geometric_le_of_norm_lt_one G hG
  rwa [norm_one, sub_self, zero_add] at h

/-- **Banach perturbation invertibility for square matrices.** If `Q_approx : Matrix ι ι ℝ` is
invertible, `‖Q - Q_approx‖ ≤ ε_bound`, and `‖Q_approx⁻¹‖ * ε_bound < 1`, then `Q` is invertible. -/
theorem isUnit_of_norm_sub_le_of_mul_lt_one {Q Q_approx : Matrix ι ι ℝ}
    (hUnit : IsUnit Q_approx) {ε_bound : ℝ} (hdiff : ‖Q - Q_approx‖ ≤ ε_bound)
    (hlt : ‖Q_approx⁻¹‖ * ε_bound < 1) : IsUnit Q := by
  have hdet : IsUnit Q_approx.det := Q_approx.isUnit_iff_isUnit_det.mp hUnit
  set E : Matrix ι ι ℝ := Q_approx⁻¹ * (Q_approx - Q)
  have hEnorm : ‖E‖ < 1 := by
    calc ‖E‖ ≤ ‖Q_approx⁻¹‖ * ‖Q_approx - Q‖ := norm_mul_le _ _
      _ = ‖Q_approx⁻¹‖ * ‖Q - Q_approx‖ := by rw [norm_sub_rev]
      _ ≤ ‖Q_approx⁻¹‖ * ε_bound := mul_le_mul_of_nonneg_left hdiff (norm_nonneg _)
      _ < 1 := hlt
  have hQ : Q = Q_approx * (1 - E) := by
    simp only [E, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv Q_approx hdet, Matrix.one_mul, sub_sub_cancel]
  rw [hQ]
  exact hUnit.mul (isUnit_one_sub_of_norm_lt_one_matrix hEnorm)

/-- **Banach perturbation inverse norm bound for square matrices.** On a nonempty index type `ι`,
if `Q_approx` is invertible, `‖Q - Q_approx‖ ≤ ε_bound`, and `‖Q_approx⁻¹‖ * ε_bound < 1`, then
`‖Q⁻¹‖ ≤ ‖Q_approx⁻¹‖ / (1 - ‖Q_approx⁻¹‖ * ε_bound)`. -/
theorem norm_inv_le_of_norm_sub_le_of_mul_lt_one [Nonempty ι] {Q Q_approx : Matrix ι ι ℝ}
    (hUnit : IsUnit Q_approx) {ε_bound : ℝ} (hdiff : ‖Q - Q_approx‖ ≤ ε_bound)
    (hlt : ‖Q_approx⁻¹‖ * ε_bound < 1) :
    ‖Q⁻¹‖ ≤ ‖Q_approx⁻¹‖ / (1 - ‖Q_approx⁻¹‖ * ε_bound) := by
  have hdet : IsUnit Q_approx.det := Q_approx.isUnit_iff_isUnit_det.mp hUnit
  set E : Matrix ι ι ℝ := Q_approx⁻¹ * (Q_approx - Q)
  have hE_le : ‖E‖ ≤ ‖Q_approx⁻¹‖ * ε_bound := by
    calc ‖E‖ ≤ ‖Q_approx⁻¹‖ * ‖Q_approx - Q‖ := norm_mul_le _ _
      _ = ‖Q_approx⁻¹‖ * ‖Q - Q_approx‖ := by rw [norm_sub_rev]
      _ ≤ ‖Q_approx⁻¹‖ * ε_bound := mul_le_mul_of_nonneg_left hdiff (norm_nonneg _)
  have hEnorm : ‖E‖ < 1 := hE_le.trans_lt hlt
  have h1E_det : IsUnit (1 - E).det :=
    (1 - E).isUnit_iff_isUnit_det.mp (isUnit_one_sub_of_norm_lt_one_matrix hEnorm)
  have hQ : Q = Q_approx * (1 - E) := by
    simp only [E, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv Q_approx hdet, Matrix.one_mul, sub_sub_cancel]
  have hQinv : Q⁻¹ = (1 - E)⁻¹ * Q_approx⁻¹ := Matrix.inv_eq_right_inv <| by
    calc Q * ((1 - E)⁻¹ * Q_approx⁻¹)
        = Q_approx * ((1 - E) * (1 - E)⁻¹) * Q_approx⁻¹ := by rw [hQ]; simp only [Matrix.mul_assoc]
      _ = Q_approx * Q_approx⁻¹ := by rw [Matrix.mul_nonsing_inv (1 - E) h1E_det, Matrix.mul_one]
      _ = 1 := Matrix.mul_nonsing_inv Q_approx hdet
  rw [hQinv, div_eq_mul_inv, mul_comm ‖Q_approx⁻¹‖]
  calc ‖(1 - E)⁻¹ * Q_approx⁻¹‖ ≤ ‖(1 - E)⁻¹‖ * ‖Q_approx⁻¹‖ := norm_mul_le _ _
    _ ≤ (1 - ‖E‖)⁻¹ * ‖Q_approx⁻¹‖ := mul_le_mul_of_nonneg_right
        (norm_inv_one_sub_le_of_norm_lt_one_matrix hEnorm) (norm_nonneg _)
    _ ≤ (1 - ‖Q_approx⁻¹‖ * ε_bound)⁻¹ * ‖Q_approx⁻¹‖ :=
        mul_le_mul_of_nonneg_right (inv_anti₀ (by linarith) (by linarith)) (norm_nonneg _)

end MatrixPerturbation

/-! ### Linear Propagator Grönwall and Variation-of-Constants Norm Bounds -/

section PropagatorBounds

/-- **Grönwall exponential growth bound for the matrix linear propagator.** If `A` is continuous
and `‖A s‖ ≤ α` on `[a, b]`, then `‖TauCeti.linearPropagator A t τ‖ ≤ exp (α (t - τ))`
for all `a ≤ τ ≤ t ≤ b`. -/
theorem norm_linearPropagator_le_exp {n : ℕ} {A : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hAcont : Continuous A) {a b α : ℝ} (hA : ∀ s ∈ Set.Icc a b, ‖A s‖ ≤ α) {τ t : ℝ}
    (haτ : a ≤ τ) (hτt : τ ≤ t) (htb : t ≤ b) :
    ‖TauCeti.linearPropagator A t τ‖ ≤ Real.exp (α * (t - τ)) := by
  rcases eq_zero_or_pos n with rfl | hn
  · rw [Subsingleton.elim (TauCeti.linearPropagator A t τ) 0, norm_zero]
    exact (Real.exp_pos _).le
  have hne : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let _ : TopologicalSpace (Matrix (Fin n) (Fin n) ℝ) :=
    Matrix.linftyOpTopologicalSpace (Fin n) (Fin n) ℝ
  have hAcont' : @Continuous ℝ (Matrix (Fin n) (Fin n) ℝ) _
      (Matrix.linftyOpTopologicalSpace (Fin n) (Fin n) ℝ) A := by
    rwa [Matrix.linftyOpTopologicalSpace_eq (Fin n) (Fin n) ℝ]
  let f : ℝ → Matrix (Fin n) (Fin n) ℝ := fun s ↦ TauCeti.linearPropagator A s τ
  have hf_cont : ContinuousOn f (Set.Icc τ t) :=
    ((TauCeti.continuous_linearPropagator hAcont').comp
      (continuous_id.prodMk continuous_const)).continuousOn
  have hf_deriv : ∀ s ∈ Set.Ico τ t, HasDerivWithinAt f (A s * f s) (Set.Ici s) s :=
    fun s _ ↦ (TauCeti.hasDerivAt_linearPropagator_left hAcont' s τ).hasDerivWithinAt
  have hf0 : ‖f τ‖ ≤ 1 := by
    simp only [f, TauCeti.linearPropagator_self hAcont' τ, norm_one, le_rfl]
  have hbound : ∀ s ∈ Set.Ico τ t, ‖A s * f s‖ ≤ α * ‖f s‖ + 0 := fun s hs ↦ by
    rw [add_zero]
    exact (norm_mul_le (A s) (f s)).trans
      (mul_le_mul_of_nonneg_right (hA s ⟨haτ.trans hs.1, hs.2.le.trans htb⟩) (norm_nonneg _))
  have hgr := norm_le_gronwallBound_of_norm_deriv_right_le hf_cont hf_deriv hf0 hbound t
    ⟨hτt, le_rfl⟩
  rwa [gronwallBound_ε0, one_mul] at hgr

/-- **Integral representation of `linearPropagator A t a - 1`.** By the backward differential
equation `∂_τ linearPropagator A t τ = -(linearPropagator A t τ * A τ)`, subtracting the identity
matrix from `linearPropagator A t a` equals `∫ τ in a..t, linearPropagator A t τ * A τ`. -/
theorem linearPropagator_sub_one_eq_integral {n : ℕ} {A : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hAcont : Continuous A) (a t : ℝ) :
    TauCeti.linearPropagator A t a - 1 = ∫ τ in a..t, TauCeti.linearPropagator A t τ * A τ := by
  let _ : TopologicalSpace (Matrix (Fin n) (Fin n) ℝ) :=
    Matrix.linftyOpTopologicalSpace (Fin n) (Fin n) ℝ
  have hAcont' : @Continuous ℝ (Matrix (Fin n) (Fin n) ℝ) _
      (Matrix.linftyOpTopologicalSpace (Fin n) (Fin n) ℝ) A := by
    rwa [Matrix.linftyOpTopologicalSpace_eq (Fin n) (Fin n) ℝ]
  have hderiv : ∀ τ ∈ Set.uIcc a t, HasDerivAt (fun σ ↦ TauCeti.linearPropagator A t σ)
      (-(TauCeti.linearPropagator A t τ * A τ)) τ :=
    fun τ _ ↦ TauCeti.hasDerivAt_linearPropagator_right hAcont' t τ
  have hcont_prod : Continuous fun τ : ℝ ↦ TauCeti.linearPropagator A t τ * A τ :=
    ((TauCeti.continuous_linearPropagator hAcont').comp
      (continuous_const.prodMk continuous_id)).mul hAcont'
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (hcont_prod.neg.intervalIntegrable a t)
  rw [intervalIntegral.integral_neg, TauCeti.linearPropagator_self hAcont' t] at hftc
  rw [← neg_sub (1 : Matrix (Fin n) (Fin n) ℝ), ← hftc, neg_neg]

/-- **Norm bound for the self-generator propagator integral.** If `A` is continuous and
`‖A s‖ ≤ α` on `[a, b]`, then
`‖∫ τ in a..t, linearPropagator A t τ * A τ‖ ≤ exp (α (t - a)) - 1` for all `t ∈ [a, b]`. -/
theorem norm_integral_linearPropagator_mul_self_le {n : ℕ} {A : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hAcont : Continuous A) {a b α : ℝ}
    (hA : ∀ s ∈ Set.Icc a b, ‖A s‖ ≤ α) {t : ℝ} (ht : t ∈ Set.Icc a b) :
    ‖∫ τ in a..t, TauCeti.linearPropagator A t τ * A τ‖ ≤ Real.exp (α * (t - a)) - 1 := by
  let _ : TopologicalSpace (Matrix (Fin n) (Fin n) ℝ) :=
    Matrix.linftyOpTopologicalSpace (Fin n) (Fin n) ℝ
  have hint_exp : IntervalIntegrable (fun τ ↦ Real.exp (α * (t - τ)) * α)
      MeasureTheory.volume a t :=
    (by fun_prop : Continuous fun τ : ℝ ↦ Real.exp (α * (t - τ)) * α).intervalIntegrable a t
  have hpt : ∀ τ ∈ Set.Ioc a t,
      ‖TauCeti.linearPropagator A t τ * A τ‖ ≤ Real.exp (α * (t - τ)) * α := fun τ hτ ↦
    (norm_mul_le _ _).trans <|
      mul_le_mul (norm_linearPropagator_le_exp hAcont hA hτ.1.le hτ.2 ht.2)
        (hA τ ⟨hτ.1.le, hτ.2.trans ht.2⟩) (norm_nonneg _) (Real.exp_pos _).le
  have hderiv : ∀ τ ∈ Set.uIcc a t,
      HasDerivAt (fun σ ↦ -Real.exp (α * (t - σ))) (Real.exp (α * (t - τ)) * α) τ := fun τ _ ↦ by
    have hlin : HasDerivAt (fun σ : ℝ ↦ α * (t - σ)) (-α) τ := by
      simpa using ((hasDerivAt_const τ t).sub (hasDerivAt_id τ)).const_mul α
    exact hlin.exp.neg.congr_deriv (by ring)
  have heval : (∫ τ in a..t, Real.exp (α * (t - τ)) * α) = Real.exp (α * (t - a)) - 1 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_exp]
    simp only [sub_self, mul_zero, Real.exp_zero]; ring
  rw [← heval]
  exact intervalIntegral.norm_integral_le_of_norm_le ht.1 (.of_forall hpt) hint_exp

/-- **Matrix Duhamel integral norm bound.** If `A` is continuous with `‖A s‖ ≤ α` on `[a, b]`
and `M : ℝ → Matrix (Fin n) (Fin n) ℝ` is continuous on `[a, b]`, then for every `t ∈ [a, b]`,
`‖∫ τ in a..t, linearPropagator A t τ * M τ‖ ≤ exp (α (t - a)) * ∫ τ in a..t, ‖M τ‖`. -/
theorem norm_integral_linearPropagator_mul_le {n : ℕ} {A : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hAcont : Continuous A) {a b α : ℝ}
    (hA : ∀ s ∈ Set.Icc a b, ‖A s‖ ≤ α) {M : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hM : ContinuousOn M (Set.Icc a b)) {t : ℝ} (ht : t ∈ Set.Icc a b) :
    ‖∫ τ in a..t, TauCeti.linearPropagator A t τ * M τ‖ ≤
      Real.exp (α * (t - a)) * ∫ τ in a..t, ‖M τ‖ := by
  have hα : 0 ≤ α := (norm_nonneg (A a)).trans (hA a ⟨le_rfl, ht.1.trans ht.2⟩)
  let _ : TopologicalSpace (Matrix (Fin n) (Fin n) ℝ) :=
    Matrix.linftyOpTopologicalSpace (Fin n) (Fin n) ℝ
  have hM' : @ContinuousOn ℝ (Matrix (Fin n) (Fin n) ℝ) _
      (Matrix.linftyOpTopologicalSpace (Fin n) (Fin n) ℝ) M (Set.Icc a b) := by
    rwa [Matrix.linftyOpTopologicalSpace_eq (Fin n) (Fin n) ℝ]
  have hM_sub : ContinuousOn M (Set.uIcc a t) :=
    Set.uIcc_of_le ht.1 ▸ hM'.mono (Set.Icc_subset_Icc_right ht.2)
  have hint : IntervalIntegrable (fun τ ↦ Real.exp (α * (t - a)) * ‖M τ‖)
      MeasureTheory.volume a t := (continuousOn_const.mul hM_sub.norm).intervalIntegrable
  have hpt : ∀ τ ∈ Set.Ioc a t,
      ‖TauCeti.linearPropagator A t τ * M τ‖ ≤ Real.exp (α * (t - a)) * ‖M τ‖ := fun τ hτ ↦ by
    have hexp : Real.exp (α * (t - τ)) ≤ Real.exp (α * (t - a)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [hτ.1]) hα)
    exact (norm_mul_le _ _).trans <| (mul_le_mul_of_nonneg_right
      (norm_linearPropagator_le_exp hAcont hA hτ.1.le hτ.2 ht.2) (norm_nonneg _)).trans
        (mul_le_mul_of_nonneg_right hexp (norm_nonneg _))
  exact (intervalIntegral.norm_integral_le_of_norm_le ht.1 (.of_forall hpt) hint).trans_eq
    (intervalIntegral.integral_const_mul _ _)

/-- **Vector Duhamel integral norm bound.** If `A` is continuous with `‖A s‖ ≤ α` on `[a, b]`
and `g : ℝ → (Fin n → ℝ)` is continuous on `[a, b]`, then for every `t ∈ [a, b]`,
`‖∫ τ in a..t, linearPropagator A t τ *ᵥ g τ‖ ≤ exp (α (t - a)) * ∫ τ in a..t, ‖g τ‖`. -/
theorem norm_integral_linearPropagator_mulVec_le {n : ℕ} {A : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hAcont : Continuous A) {a b α : ℝ}
    (hA : ∀ s ∈ Set.Icc a b, ‖A s‖ ≤ α) {g : ℝ → (Fin n → ℝ)}
    (hg : ContinuousOn g (Set.Icc a b)) {t : ℝ} (ht : t ∈ Set.Icc a b) :
    ‖∫ τ in a..t, TauCeti.linearPropagator A t τ *ᵥ g τ‖ ≤
      Real.exp (α * (t - a)) * ∫ τ in a..t, ‖g τ‖ := by
  have hα : 0 ≤ α := (norm_nonneg (A a)).trans (hA a ⟨le_rfl, ht.1.trans ht.2⟩)
  have hg_sub : ContinuousOn g (Set.uIcc a t) :=
    Set.uIcc_of_le ht.1 ▸ hg.mono (Set.Icc_subset_Icc_right ht.2)
  have hint : IntervalIntegrable (fun τ ↦ Real.exp (α * (t - a)) * ‖g τ‖)
      MeasureTheory.volume a t := (continuousOn_const.mul hg_sub.norm).intervalIntegrable
  have hpt : ∀ τ ∈ Set.Ioc a t,
      ‖TauCeti.linearPropagator A t τ *ᵥ g τ‖ ≤ Real.exp (α * (t - a)) * ‖g τ‖ := fun τ hτ ↦ by
    have hexp : Real.exp (α * (t - τ)) ≤ Real.exp (α * (t - a)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [hτ.1]) hα)
    exact (Matrix.linfty_opNorm_mulVec _ _).trans <| (mul_le_mul_of_nonneg_right
      (norm_linearPropagator_le_exp hAcont hA hτ.1.le hτ.2 ht.2) (norm_nonneg _)).trans
        (mul_le_mul_of_nonneg_right hexp (norm_nonneg _))
  exact (intervalIntegral.norm_integral_le_of_norm_le ht.1 (.of_forall hpt) hint).trans_eq
    (intervalIntegral.integral_const_mul _ _)

end PropagatorBounds

end Papers.arxiv_2309_15805
