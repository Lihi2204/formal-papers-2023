module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ayush Bharadwaj, Serkan Hoşten, "Complex
   Critical Points of Deep Linear Neural Networks", arXiv:2301.12651 (v1),
   https://arxiv.org/abs/2301.12651v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_12651.AffineBezout
public import Papers.arxiv_2301_12651.NetworkModel

import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Bases
import TauCeti.Analysis.Calculus.InverseFunctionTheorem
import TauCeti.MeasureTheory.Measure.Haar.Lipschitz

/-!
# Generic Nondegeneracy of Critical Systems and Affine Bézout Bound

This module formalizes the generic isolatedness and nondegeneracy of complex critical points of the
regularized deep linear neural network loss function (`[MCTH22]` Theorems 1–2, referenced in
Section 1 of `arXiv:2301.12651v1`) together with the classical affine Bézout upper bound
`(2 * H + 1) ^ N` on the number of complex critical points (Proposition 1 / `prop:Bezout`,
Section 2 of `arXiv:2301.12651v1`).

## Main declarations

* `criticalPointSet` and `isNondegenerateCriticalSystem`: the common zero locus of
  `gradLossPoly X Y Λ` and the condition that its Jacobian determinant is nonzero at every
  critical point.
* `badLambdaSet` and `isConstructible_badLambdaSet`: Zariski constructibility of the discriminant
  locus of regularization parameters `Λ` admitting a degenerate critical point.
* `addHaar_badLambdaSet_eq_zero`: support-stratified implicit-function and holomorphic Sard proof
  that `badLambdaSet X Y` has additive Haar measure zero on `WeightIdx d → ℂ`.
* `exists_poly_ne_zero_isNondegenerateCriticalSystem` and
  `exists_real_poly_ne_zero_isNondegenerateCriticalSystem`: existence of nonzero complex and real
  discriminant polynomials outside whose zero loci every complex critical point is nondegenerate.
* `finite_and_ncard_criticalPointSet_le_bezout`,
  `exists_poly_ne_zero_ncard_criticalPointSet_le_bezout`, and
  `exists_real_poly_ne_zero_ncard_criticalPointSet_le_bezout`: finiteness and the classical
  Bézout bound `(2 * H + 1) ^ Fintype.card (WeightIdx d)` on the number of complex critical
  points.
-/

@[expose] public section
namespace Papers.arxiv_2301_12651
open scoped NNReal
section CriticalPointDefs

/-- The set of critical points of the regularized loss `Loss^Λ`, defined as the common zero locus
of the gradient polynomial system `gradLossPoly X Y Λ`. -/
def criticalPointSet {R : Type*} [CommRing R] {H m : ℕ} {d : Fin (H + 2) → ℕ}
    (X : Matrix (Fin (d 0)) (Fin m) R) (Y : Matrix (Fin (d (Fin.last (H + 1)))) (Fin m) R)
    (Λ : WeightTuple R H d) : Set (WeightIdx d → R) :=
  {w | ∀ e : WeightIdx d, MvPolynomial.eval w (gradLossPoly X Y Λ e) = 0}
theorem criticalPointSet_def {R : Type*} [CommRing R] {H m : ℕ} {d : Fin (H + 2) → ℕ}
    (X : Matrix (Fin (d 0)) (Fin m) R) (Y : Matrix (Fin (d (Fin.last (H + 1)))) (Fin m) R)
    (Λ : WeightTuple R H d) :
    criticalPointSet X Y Λ =
      {w | ∀ e : WeightIdx d, MvPolynomial.eval w (gradLossPoly X Y Λ e) = 0} := rfl
@[simp] theorem mem_criticalPointSet_iff {R : Type*} [CommRing R] {H m : ℕ} {d : Fin (H + 2) → ℕ}
    (X : Matrix (Fin (d 0)) (Fin m) R) (Y : Matrix (Fin (d (Fin.last (H + 1)))) (Fin m) R)
    (Λ : WeightTuple R H d) (w : WeightIdx d → R) :
    w ∈ criticalPointSet X Y Λ ↔
      ∀ e : WeightIdx d, MvPolynomial.eval w (gradLossPoly X Y Λ e) = 0 := Iff.rfl
/-- Nondegeneracy of the gradient polynomial system `gradLossPoly X Y Λ`: at every critical point
`w ∈ criticalPointSet X Y Λ`, the Jacobian determinant `(jacobiMatrixAt ... w).det` is nonzero. -/
def isNondegenerateCriticalSystem {R : Type*} [CommRing R] {H m : ℕ} {d : Fin (H + 2) → ℕ}
    (X : Matrix (Fin (d 0)) (Fin m) R) (Y : Matrix (Fin (d (Fin.last (H + 1)))) (Fin m) R)
    (Λ : WeightTuple R H d) : Prop :=
  ∀ w ∈ criticalPointSet X Y Λ, (TauCeti.jacobiMatrixAt (gradLossPoly X Y Λ) w).det ≠ 0
theorem isNondegenerateCriticalSystem_def {R : Type*} [CommRing R] {H m : ℕ} {d : Fin (H + 2) → ℕ}
    (X : Matrix (Fin (d 0)) (Fin m) R) (Y : Matrix (Fin (d (Fin.last (H + 1)))) (Fin m) R)
    (Λ : WeightTuple R H d) :
    isNondegenerateCriticalSystem X Y Λ ↔
      ∀ w ∈ criticalPointSet X Y Λ, (TauCeti.jacobiMatrixAt (gradLossPoly X Y Λ) w).det ≠ 0 :=
  Iff.rfl

/-- The bad locus of flattened complex regularization parameters `lam : WeightIdx d → ℂ` for which
the gradient system admits at least one critical point with vanishing Jacobian determinant. -/
def badLambdaSet {H m : ℕ} {d : Fin (H + 2) → ℕ}
    (X : Matrix (Fin (d 0)) (Fin m) ℂ) (Y : Matrix (Fin (d (Fin.last (H + 1)))) (Fin m) ℂ) :
    Set (WeightIdx d → ℂ) :=
  {lam | ∃ w : WeightIdx d → ℂ,
    (∀ e : WeightIdx d, MvPolynomial.eval w (gradLossPoly X Y (weightEquiv.symm lam) e) = 0) ∧
      (TauCeti.jacobiMatrixAt (gradLossPoly X Y (weightEquiv.symm lam)) w).det = 0}

theorem mem_badLambdaSet_iff {H m : ℕ} {d : Fin (H + 2) → ℕ}
    (X : Matrix (Fin (d 0)) (Fin m) ℂ) (Y : Matrix (Fin (d (Fin.last (H + 1)))) (Fin m) ℂ)
    (lam : WeightIdx d → ℂ) :
    lam ∈ badLambdaSet X Y ↔ ∃ w : WeightIdx d → ℂ,
      (∀ e : WeightIdx d, MvPolynomial.eval w (gradLossPoly X Y (weightEquiv.symm lam) e) = 0) ∧
      (TauCeti.jacobiMatrixAt (gradLossPoly X Y (weightEquiv.symm lam)) w).det = 0 := Iff.rfl

theorem isNondegenerateCriticalSystem_of_notMem_badLambdaSet {H m : ℕ} {d : Fin (H + 2) → ℕ}
    {X : Matrix (Fin (d 0)) (Fin m) ℂ} {Y : Matrix (Fin (d (Fin.last (H + 1)))) (Fin m) ℂ}
    {Λ : WeightTuple ℂ H d} (hΛ : weightEquiv Λ ∉ badLambdaSet X Y) :
    isNondegenerateCriticalSystem X Y Λ := by
  intro w hw hdet; apply hΛ
  rw [mem_badLambdaSet_iff, weightEquiv.symm_apply_apply]; exact ⟨w, hw, hdet⟩
end CriticalPointDefs
section Constructibility

private noncomputable def universalGradPoly {H m : ℕ} {d : Fin (H + 2) → ℕ}
    (X : Matrix (Fin (d 0)) (Fin m) ℂ) (Y : Matrix (Fin (d (Fin.last (H + 1)))) (Fin m) ℂ)
    (e : WeightIdx d) : MvPolynomial (WeightIdx d ⊕ WeightIdx d) ℂ :=
  MvPolynomial.rename Sum.inl (gradLossBasePoly X Y e) +
    MvPolynomial.X (Sum.inr e) * MvPolynomial.X (Sum.inl e)
private lemma eval_universalGradPoly {H m : ℕ} {d : Fin (H + 2) → ℕ}
    (X : Matrix (Fin (d 0)) (Fin m) ℂ) (Y : Matrix (Fin (d (Fin.last (H + 1)))) (Fin m) ℂ)
    (z : WeightIdx d ⊕ WeightIdx d → ℂ) (e : WeightIdx d) :
    MvPolynomial.eval z (universalGradPoly X Y e) =
      MvPolynomial.eval (z ∘ Sum.inl) (gradLossPoly X Y (weightEquiv.symm (z ∘ Sum.inr)) e) := by
  simp [universalGradPoly, gradLossPoly_def, MvPolynomial.eval_rename]
private noncomputable def universalJacobiEntryPoly {H m : ℕ} {d : Fin (H + 2) → ℕ}
    (X : Matrix (Fin (d 0)) (Fin m) ℂ) (Y : Matrix (Fin (d (Fin.last (H + 1)))) (Fin m) ℂ)
    (e e' : WeightIdx d) : MvPolynomial (WeightIdx d ⊕ WeightIdx d) ℂ :=
  MvPolynomial.rename Sum.inl (MvPolynomial.pderiv e' (gradLossBasePoly X Y e)) +
    if e = e' then MvPolynomial.X (Sum.inr e) else 0
private lemma eval_universalJacobiEntryPoly {H m : ℕ} {d : Fin (H + 2) → ℕ}
    (X : Matrix (Fin (d 0)) (Fin m) ℂ) (Y : Matrix (Fin (d (Fin.last (H + 1)))) (Fin m) ℂ)
    (z : WeightIdx d ⊕ WeightIdx d → ℂ) (e e' : WeightIdx d) :
    MvPolynomial.eval z (universalJacobiEntryPoly X Y e e') =
      TauCeti.jacobiMatrixAt (gradLossPoly X Y (weightEquiv.symm (z ∘ Sum.inr)))
        (z ∘ Sum.inl) e e' := by
  rw [universalJacobiEntryPoly, map_add, MvPolynomial.eval_rename,
    TauCeti.jacobiMatrixAt_apply, gradLossPoly_def, map_add, map_add, MvPolynomial.pderiv_C_mul,
    MvPolynomial.pderiv_X]
  by_cases hee : e = e'
  · subst hee; simp
  · simp [hee]
private noncomputable def universalJacobiDetPoly {H m : ℕ} {d : Fin (H + 2) → ℕ}
    (X : Matrix (Fin (d 0)) (Fin m) ℂ) (Y : Matrix (Fin (d (Fin.last (H + 1)))) (Fin m) ℂ) :
    MvPolynomial (WeightIdx d ⊕ WeightIdx d) ℂ :=
  (Matrix.of fun e e' ↦ universalJacobiEntryPoly X Y e e').det
private lemma eval_universalJacobiDetPoly {H m : ℕ} {d : Fin (H + 2) → ℕ}
    (X : Matrix (Fin (d 0)) (Fin m) ℂ) (Y : Matrix (Fin (d (Fin.last (H + 1)))) (Fin m) ℂ)
    (z : WeightIdx d ⊕ WeightIdx d → ℂ) :
    MvPolynomial.eval z (universalJacobiDetPoly X Y) =
      (TauCeti.jacobiMatrixAt (gradLossPoly X Y (weightEquiv.symm (z ∘ Sum.inr)))
        (z ∘ Sum.inl)).det := by
  rw [universalJacobiDetPoly, RingHom.map_det]
  congr 1; ext e e'; exact eval_universalJacobiEntryPoly X Y z e e'

/-- The bad regularization parameter locus `badLambdaSet X Y` is Zariski-constructible in
`AlgebraicGeometry.affineZariskiTopology ℂ (WeightIdx d)`. -/
theorem isConstructible_badLambdaSet {H m : ℕ} {d : Fin (H + 2) → ℕ}
    (X : Matrix (Fin (d 0)) (Fin m) ℂ) (Y : Matrix (Fin (d (Fin.last (H + 1)))) (Fin m) ℂ) :
    @Topology.IsConstructible (WeightIdx d → ℂ)
      (AlgebraicGeometry.affineZariskiTopology ℂ (WeightIdx d)) (badLambdaSet X Y) := by
  let S_poly : Set (MvPolynomial (WeightIdx d ⊕ WeightIdx d) ℂ) :=
    insert (universalJacobiDetPoly X Y) (Set.range (universalGradPoly X Y))
  let Z_pair : Set (WeightIdx d ⊕ WeightIdx d → ℂ) :=
    MvPolynomial.zeroLocus ℂ (Ideal.span S_poly)
  have hZ_closed : @IsClosed (WeightIdx d ⊕ WeightIdx d → ℂ)
      (AlgebraicGeometry.affineZariskiTopology ℂ (WeightIdx d ⊕ WeightIdx d)) Z_pair :=
    AlgebraicGeometry.isClosed_affineZariski_zeroLocus (Ideal.span S_poly)
  have hZ_cons : @Topology.IsConstructible (WeightIdx d ⊕ WeightIdx d → ℂ)
      (AlgebraicGeometry.affineZariskiTopology ℂ (WeightIdx d ⊕ WeightIdx d)) Z_pair :=
    AlgebraicGeometry.isConstructible_affineZariski_of_isClosed hZ_closed
  have himg : badLambdaSet X Y =
      (fun z : WeightIdx d ⊕ WeightIdx d → ℂ ↦ z ∘ Sum.inr) '' Z_pair := by
    ext lam
    simp only [mem_badLambdaSet_iff, Set.mem_image, Z_pair, MvPolynomial.mem_zeroLocus_iff]
    constructor
    · rintro ⟨w, hw, hdet⟩
      refine ⟨Sum.elim w lam, ?_, ?_⟩
      · intro p hp
        simp only [MvPolynomial.aeval_eq_eval]
        refine Submodule.span_induction
          (p := fun q _ ↦ MvPolynomial.eval (Sum.elim w lam) q = 0) ?_ ?_ ?_ ?_ hp
        · rintro q (rfl | ⟨e, rfl⟩)
          · rw [eval_universalJacobiDetPoly]; simpa [Function.comp_def] using hdet
          · rw [eval_universalGradPoly]; simpa [Function.comp_def] using hw e
        · simp
        · intro a b _ _ ha hb; rw [map_add, ha, hb, add_zero]
        · intro r a _ ha; rw [smul_eq_mul, map_mul, ha, mul_zero]
      · ext e; rfl
    · rintro ⟨z, hz, rfl⟩
      refine ⟨z ∘ Sum.inl, fun e ↦ ?_, ?_⟩
      · have hmem := hz (universalGradPoly X Y e)
          (Ideal.subset_span (Set.mem_insert_of_mem _ ⟨e, rfl⟩))
        simpa only [MvPolynomial.aeval_eq_eval, eval_universalGradPoly] using hmem
      · have hmem := hz (universalJacobiDetPoly X Y)
          (Ideal.subset_span (Set.mem_insert _ _))
        simpa only [MvPolynomial.aeval_eq_eval, eval_universalJacobiDetPoly] using hmem
  rw [himg]
  exact AlgebraicGeometry.isConstructible_affineZariski_image_precomp Sum.inr hZ_cons
end Constructibility
section PolynomialCalculusAndLipschitz
private lemma hasFDerivAt_mvPolynomial_eval
    {𝕜 σ : Type*} [NontriviallyNormedField 𝕜] [Fintype σ]
    (p : MvPolynomial σ 𝕜) (x : σ → 𝕜) :
    HasFDerivAt (fun x' : σ → 𝕜 ↦ MvPolynomial.eval x' p)
      (∑ j : σ, MvPolynomial.eval x (MvPolynomial.pderiv j p) •
        ContinuousLinearMap.proj (R := 𝕜) (φ := fun _ ↦ 𝕜) j) x := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simpa [MvPolynomial.pderiv_C] using hasFDerivAt_const (𝕜 := 𝕜) a x
  | add p q ihp ihq =>
    have hfun : (fun x' : σ → 𝕜 ↦ MvPolynomial.eval x' (p + q)) =
        (fun x' : σ → 𝕜 ↦ MvPolynomial.eval x' p) +
          (fun x' : σ → 𝕜 ↦ MvPolynomial.eval x' q) := by ext x'; simp
    rw [hfun]
    refine (ihp.add ihq).congr_fderiv ?_
    ext v; simp [map_add, add_mul, Finset.sum_add_distrib]
  | mul_X p i ihp =>
    have hfun : (fun x' : σ → 𝕜 ↦ MvPolynomial.eval x' (p * MvPolynomial.X i)) =
        (fun x' : σ → 𝕜 ↦ MvPolynomial.eval x' p) * (fun x' : σ → 𝕜 ↦ x' i) := by ext x'; simp
    rw [hfun]
    have hX : HasFDerivAt (fun x' : σ → 𝕜 ↦ x' i)
        (ContinuousLinearMap.proj (R := 𝕜) (φ := fun _ ↦ 𝕜) i) x := hasFDerivAt_apply i x
    refine (ihp.mul hX).congr_fderiv ?_
    ext v
    simp only [add_apply, smul_apply, sum_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
      MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, map_add, map_mul, MvPolynomial.eval_X,
      Finset.mul_sum]
    simp_rw [add_mul]; rw [Finset.sum_add_distrib, add_comm]; congr 1
    · refine Finset.sum_congr rfl fun j _ ↦ by ring
    · rw [Finset.sum_eq_single i]
      · simp [mul_comm]
      · intro j _ hji; simp [Pi.single_eq_of_ne (Ne.symm hji)]
      · intro hi; exact (hi (Finset.mem_univ i)).elim

private lemma continuous_finset_sum {X M ι : Type*} [TopologicalSpace X]
    [AddCommMonoid M] [TopologicalSpace M] [ContinuousAdd M]
    (s : Finset ι) {f : ι → X → M} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert i s' hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s')).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma continuous_clm_comp_left {X E F G : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    (L : F →L[ℂ] G) {f : X → E →L[ℂ] F} (hf : Continuous f) :
    Continuous (fun x ↦ L.comp (f x)) :=
  (ContinuousLinearMap.compL ℂ E F G L).continuous.comp hf

private lemma continuous_clm_comp_right {X E F G : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    {f : X → F →L[ℂ] G} (hf : Continuous f) (R : E →L[ℂ] F) :
    Continuous (fun x ↦ (f x).comp R) :=
  ((ContinuousLinearMap.compL ℂ E F G).flip R).continuous.comp hf

private lemma continuous_clm_prod {X E F₁ F₂ : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F₁] [NormedSpace ℂ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℂ F₂]
    {f : X → E →L[ℂ] F₁} {g : X → E →L[ℂ] F₂} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x ↦ (f x).prod (g x)) := by
  have heq : (fun x ↦ (f x).prod (g x)) = fun x ↦
      (ContinuousLinearMap.inl ℂ F₁ F₂).comp (f x) +
        (ContinuousLinearMap.inr ℂ F₁ F₂).comp (g x) := by ext x v <;> simp
  rw [heq]; exact (continuous_clm_comp_left _ hf).add (continuous_clm_comp_left _ hg)

private lemma continuous_clm_pi {X E α : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [Finite α]
    {f : X → α → E →L[ℂ] ℂ} (hf : ∀ a, Continuous (fun x ↦ f x a)) :
    Continuous (fun x ↦ ContinuousLinearMap.pi (f x)) := by
  classical
  cases nonempty_fintype α
  have heq : (fun x ↦ ContinuousLinearMap.pi (f x)) = fun x ↦
      ∑ a : α, (ContinuousLinearMap.single ℂ (fun _ : α ↦ ℂ) a).comp (f x a) := by
    ext x v b; simp [ContinuousLinearMap.single_apply]
  rw [heq]
  exact continuous_finset_sum Finset.univ fun a _ ↦ continuous_clm_comp_left _ (hf a)

private lemma addHaar_image_eq_zero_of_hasFDerivAtOn
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℝ E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    (μ : MeasureTheory.Measure E) [MeasureTheory.Measure.IsAddHaarMeasure μ]
    (ν : MeasureTheory.Measure F) [MeasureTheory.Measure.IsAddHaarMeasure ν]
    (hdim : Module.finrank ℝ E ≤ Module.finrank ℝ F)
    {U : Set E} (hU : IsOpen U) {f : E → F} {f' : E → E →L[ℂ] F}
    (hf : ∀ x ∈ U, HasFDerivAt f (f' x) x)
    (hf'_cont : ContinuousOn (fun x ↦ f' x) U)
    {s : Set E} (hsU : s ⊆ U) (hs : μ s = 0) :
    ν (f '' s) = 0 := by
  have hex_ball : ∀ x : U, ∃ r > (0 : ℝ), Metric.ball x.1 r ⊆ U ∧
      ∃ C : ℝ≥0, LipschitzOnWith C f (Metric.ball x.1 r) := by
    rintro ⟨x, hxU⟩
    let C : ℝ≥0 := ‖f' x‖₊ + 1
    have hnorm_cont : ContinuousOn (fun y ↦ ‖f' y‖₊) U :=
      continuous_nnNorm.comp_continuousOn hf'_cont
    have hopen_nbhd : IsOpen {y ∈ U | ‖f' y‖₊ < C} :=
      hnorm_cont.isOpen_inter_preimage hU isOpen_Iio
    have hx_mem : x ∈ {y ∈ U | ‖f' y‖₊ < C} := ⟨hxU, lt_add_one _⟩
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hopen_nbhd x hx_mem
    refine ⟨r, hr_pos, fun y hy ↦ (hr_sub hy).1, C, ?_⟩
    refine (convex_ball x r).lipschitzOnWith_of_nnNorm_fderiv_le (𝕜 := ℝ)
      (fun y hy ↦ ((hf y (hr_sub hy).1).restrictScalars ℝ).differentiableAt)
      (fun y hy ↦ ?_)
    rw [((hf y (hr_sub hy).1).restrictScalars ℝ).fderiv]
    have hle : ‖(f' y).restrictScalars ℝ‖₊ ≤ ‖f' y‖₊ := by
      rw [← NNReal.coe_le_coe]
      exact ContinuousLinearMap.opNorm_le_bound _ (NNReal.coe_nonneg _) fun v ↦ (f' y).le_opNorm v
    exact hle.trans (hr_sub hy).2.le
  choose r hr_pos hr_sub C hlip using hex_ball
  have hunion : (⋃ x : U, Metric.ball x.1 (r x)) = U := by
    ext y
    simp only [Set.mem_iUnion, Metric.mem_ball]
    exact ⟨fun ⟨x, hx⟩ ↦ hr_sub x (Metric.mem_ball.mpr hx),
      fun hy ↦ ⟨⟨y, hy⟩, by simpa [dist_self] using hr_pos ⟨y, hy⟩⟩⟩
  obtain ⟨T, hT_count, hT_cov⟩ :=
    TopologicalSpace.isOpen_iUnion_countable (fun x : U ↦ Metric.ball x.1 (r x))
      (fun _ ↦ Metric.isOpen_ball)
  rw [hunion] at hT_cov
  have himg_sub : f '' s ⊆ ⋃ x ∈ T, f '' (s ∩ Metric.ball x.1 (r x)) := by
    rintro _ ⟨y, hy, rfl⟩
    have hyU : y ∈ U := hsU hy
    rw [← hT_cov] at hyU
    simp only [Set.mem_iUnion, Set.mem_image] at hyU ⊢
    obtain ⟨x, hxT, hxb⟩ := hyU
    exact ⟨x, hxT, y, ⟨hy, hxb⟩, rfl⟩
  exact MeasureTheory.measure_mono_null himg_sub
    ((MeasureTheory.measure_biUnion_null_iff hT_count).mpr fun x _ ↦
      ((hlip x).mono Set.inter_subset_right).addHaar_image_eq_zero μ ν hdim
        (MeasureTheory.measure_mono_null Set.inter_subset_left hs))

private lemma eval_finSuccEquiv_eval {n : ℕ} (P : MvPolynomial (Fin (n + 1)) ℂ)
    (t : ℂ) (y : Fin n → ℂ) :
    Polynomial.eval t ((MvPolynomial.finSuccEquiv ℂ n P).map (MvPolynomial.eval y)) =
      MvPolynomial.eval (Fin.cons t y) P := by
  induction P using MvPolynomial.induction_on with
  | C a => rw [← MvPolynomial.algebraMap_eq, AlgEquiv.commutes]; simp
  | add p q ihp ihq => simp [map_add, ihp, ihq]
  | mul_X p i ihp =>
    cases i using Fin.cases with
    | zero => simp [map_mul, MvPolynomial.finSuccEquiv_X_zero, ihp]
    | succ j => simp [map_mul, MvPolynomial.finSuccEquiv_X_succ, ihp]

private lemma addHaar_zeroLocus_mvPolynomial_fin_eq_zero :
    ∀ (n : ℕ) (P : MvPolynomial (Fin n) ℂ), P ≠ 0 →
      (MeasureTheory.Measure.addHaar : MeasureTheory.Measure (Fin n → ℂ))
        {x : Fin n → ℂ | MvPolynomial.eval x P = 0} = 0
  | 0, P, hP => by
    have hdeg0 : P.totalDegree = 0 :=
      Nat.le_zero.mp (Finset.sup_le fun s _ ↦ by simp [Finsupp.sum_fintype])
    have hP_eq : P = MvPolynomial.C (P.coeff 0) :=
      MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hdeg0
    have hc : P.coeff 0 ≠ 0 := fun h0 ↦ hP (by rw [hP_eq, h0, map_zero])
    have hemp : {x : Fin 0 → ℂ | MvPolynomial.eval x P = 0} = ∅ := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rw [hP_eq, MvPolynomial.eval_C]; exact hc
    rw [hemp, MeasureTheory.measure_empty]
  | n + 1, P, hP => by
    let Q : Polynomial (MvPolynomial (Fin n) ℂ) := MvPolynomial.finSuccEquiv ℂ n P
    have hQ : Q ≠ 0 := fun h0 ↦
      hP ((MvPolynomial.finSuccEquiv ℂ n).injective (by simpa [Q] using h0))
    have hlc : Q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ
    let μ0 : MeasureTheory.Measure ℂ := MeasureTheory.Measure.addHaar
    let μn : MeasureTheory.Measure (Fin n → ℂ) := MeasureTheory.Measure.addHaar
    let Z_prod : Set (ℂ × (Fin n → ℂ)) :=
      {p : ℂ × (Fin n → ℂ) | MvPolynomial.eval (Fin.cons p.1 p.2) P = 0}
    have hZ_prod_meas : MeasurableSet Z_prod := by
      have hcont : Continuous (fun p : ℂ × (Fin n → ℂ) ↦ MvPolynomial.eval (Fin.cons p.1 p.2) P) :=
        (MvPolynomial.continuous_eval P).comp
          (continuous_pi fun i ↦
            Fin.cases continuous_fst (fun j ↦ (continuous_apply j).comp continuous_snd) i)
      exact (isClosed_singleton.preimage hcont).measurableSet
    have hZ_prod_null : (μ0.prod μn) Z_prod = 0 := by
      rw [MeasureTheory.Measure.prod_apply_symm hZ_prod_meas]
      refine (MeasureTheory.lintegral_eq_zero_iff
        (measurable_measure_prodMk_right hZ_prod_meas)).mpr ?_
      filter_upwards [MeasureTheory.compl_mem_ae_iff.mpr
        (addHaar_zeroLocus_mvPolynomial_fin_eq_zero n Q.leadingCoeff hlc)] with y hy
      let qy : Polynomial ℂ := Q.map (MvPolynomial.eval y)
      have hqy_ne : qy ≠ 0 := fun h0 ↦ hy (by
        simpa [qy, Polynomial.coeff_map] using
          congrArg (fun r : Polynomial ℂ ↦ r.coeff Q.natDegree) h0)
      have hslice : (fun t : ℂ ↦ (t, y)) ⁻¹' Z_prod = {t : ℂ | qy.IsRoot t} := by
        ext t; simp only [Set.mem_preimage, Z_prod, Set.mem_ofPred_eq, Polynomial.IsRoot, qy, Q,
          eval_finSuccEquiv_eval]
      rw [hslice]
      exact (Polynomial.finite_setOfPred_isRoot hqy_ne).measure_zero μ0
    let L : (ℂ × (Fin n → ℂ)) →L[ℂ] (Fin (n + 1) → ℂ) :=
      { toFun := fun p ↦ Fin.cons p.1 p.2
        map_add' := fun p q ↦ by ext i; cases i using Fin.cases <;> rfl
        map_smul' := fun c p ↦ by ext i; cases i using Fin.cases <;> rfl
        cont := continuous_pi fun i ↦
          Fin.cases continuous_fst (fun j ↦ (continuous_apply j).comp continuous_snd) i }
    have himg : {x : Fin (n + 1) → ℂ | MvPolynomial.eval x P = 0} = L '' Z_prod := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_image, Z_prod, L, ContinuousLinearMap.coe_mk',
        LinearMap.coe_mk, AddHom.coe_mk]
      exact ⟨fun hx ↦ ⟨(x 0, Fin.tail x), by simpa [Fin.cons_self_tail] using hx,
        Fin.cons_self_tail x⟩, fun ⟨p, hp, hpx⟩ ↦ hpx ▸ hp⟩
    rw [himg]
    have hdim : Module.finrank ℝ (ℂ × (Fin n → ℂ)) ≤ Module.finrank ℝ (Fin (n + 1) → ℂ) := by
      simp [Module.finrank_prod, Module.finrank_pi_fintype]; linarith
    exact LipschitzOnWith.addHaar_image_eq_zero (μ0.prod μn) MeasureTheory.Measure.addHaar hdim
      L.lipschitzWith.lipschitzOnWith hZ_prod_null

private lemma addHaar_zeroLocus_mvPolynomial_eq_zero
    {τ : Type*} [Finite τ] (P : MvPolynomial τ ℂ) (hP : P ≠ 0) :
    (MeasureTheory.Measure.addHaar : MeasureTheory.Measure (τ → ℂ))
      {x : τ → ℂ | MvPolynomial.eval x P = 0} = 0 := by
  let _ : Fintype τ := Fintype.ofFinite τ
  let e : Fin (Fintype.card τ) ≃ τ := (Fintype.equivFin τ).symm
  let P' : MvPolynomial (Fin (Fintype.card τ)) ℂ := MvPolynomial.rename e.symm P
  have hP' : P' ≠ 0 := fun h0 ↦ hP (by
    simpa [P', MvPolynomial.rename_rename] using congrArg (MvPolynomial.rename e) h0)
  let L : (Fin (Fintype.card τ) → ℂ) →L[ℂ] (τ → ℂ) :=
    { toFun := fun y ↦ y ∘ e.symm
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      cont := continuous_pi fun t ↦ continuous_apply (e.symm t) }
  have himg : {x : τ → ℂ | MvPolynomial.eval x P = 0} =
      L '' {y : Fin (Fintype.card τ) → ℂ | MvPolynomial.eval y P' = 0} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_image, P', MvPolynomial.eval_rename, L,
      ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk]
    refine ⟨fun hx ↦ ?_, fun ⟨y, hy, hyx⟩ ↦ hyx ▸ hy⟩
    have hxeq : (x ∘ e) ∘ e.symm = x := by ext t; simp
    exact ⟨x ∘ e, by rwa [hxeq], hxeq⟩
  rw [himg]
  have hdim : Module.finrank ℝ (Fin (Fintype.card τ) → ℂ) ≤ Module.finrank ℝ (τ → ℂ) := by
    simp [Module.finrank_pi_fintype]
  exact LipschitzOnWith.addHaar_image_eq_zero MeasureTheory.Measure.addHaar
    MeasureTheory.Measure.addHaar hdim L.lipschitzWith.lipschitzOnWith
    (addHaar_zeroLocus_mvPolynomial_fin_eq_zero (Fintype.card τ) P' hP')

end PolynomialCalculusAndLipschitz

section SupportStrataNullity
private abbrev SubS {ι : Type*} (S : Finset ι) : Type _ := {e : ι // e ∈ S}
private abbrev SubSc {ι : Type*} (S : Finset ι) : Type _ := {e : ι // e ∉ S}
private def mkW {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (u : SubS S → ℂ) (v : SubSc S → ℂ) (e : ι) : ℂ :=
  if h : e ∈ S then u ⟨e, h⟩ else v ⟨e, h⟩
private def extZero {ι : Type*} [DecidableEq ι] (S : Finset ι) (u : SubS S → ℂ) : ι → ℂ :=
  mkW S u 0
private lemma mkW_mem {ι : Type*} [DecidableEq ι] {S : Finset ι}
    (u : SubS S → ℂ) (v : SubSc S → ℂ) (a : SubS S) : mkW S u v a.1 = u a := by simp [mkW, a.2]
private lemma mkW_notMem {ι : Type*} [DecidableEq ι] {S : Finset ι}
    (u : SubS S → ℂ) (v : SubSc S → ℂ) (b : SubSc S) : mkW S u v b.1 = v b := by simp [mkW, b.2]
private lemma sum_eq_sum_subS_add_sum_subSc {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset ι) (f : ι → ℂ) :
    ∑ e : ι, f e = (∑ a : SubS S, f a.1) + (∑ b : SubSc S, f b.1) := by
  rw [← (Equiv.sumCompl (· ∈ S)).sum_comp f, Fintype.sum_sum_type]; rfl
private def mkWLin {ι : Type*} [DecidableEq ι] (S : Finset ι) :
    ((SubS S → ℂ) × (SubSc S → ℂ)) →L[ℂ] (ι → ℂ) :=
  { toFun := fun p ↦ mkW S p.1 p.2
    map_add' := fun p q ↦ by ext e; by_cases he : e ∈ S <;> simp [mkW, he]
    map_smul' := fun c p ↦ by ext e; by_cases he : e ∈ S <;> simp [mkW, he]
    cont := continuous_pi fun e ↦ by
      by_cases he : e ∈ S
      · have hfun : (fun p : (SubS S → ℂ) × (SubSc S → ℂ) ↦ mkW S p.1 p.2 e) =
            fun p ↦ p.1 ⟨e, he⟩ := funext fun p ↦ dite_eq_left he
        rw [hfun]; exact (continuous_apply (⟨e, he⟩ : SubS S)).comp continuous_fst
      · have hfun : (fun p : (SubS S → ℂ) × (SubSc S → ℂ) ↦ mkW S p.1 p.2 e) =
            fun p ↦ p.2 ⟨e, he⟩ := funext fun p ↦ dite_eq_right he
        rw [hfun]; exact (continuous_apply (⟨e, he⟩ : SubSc S)).comp continuous_snd }
private noncomputable def gradBaseEval {H m : ℕ} {d : Fin (H + 2) → ℕ}
    (X : Matrix (Fin (d 0)) (Fin m) ℂ) (Y : Matrix (Fin (d (Fin.last (H + 1)))) (Fin m) ℂ)
    (w : WeightIdx d → ℂ) (e : WeightIdx d) : ℂ :=
  MvPolynomial.eval w (gradLossBasePoly X Y e)
private noncomputable def gradBaseJacobi {H m : ℕ} {d : Fin (H + 2) → ℕ}
    (X : Matrix (Fin (d 0)) (Fin m) ℂ) (Y : Matrix (Fin (d (Fin.last (H + 1)))) (Fin m) ℂ)
    (w : WeightIdx d → ℂ) : Matrix (WeightIdx d) (WeightIdx d) ℂ :=
  TauCeti.jacobiMatrixAt (gradLossBasePoly X Y) w
private noncomputable def minorJacobi {H m : ℕ} {d : Fin (H + 2) → ℕ}
    (X : Matrix (Fin (d 0)) (Fin m) ℂ) (Y : Matrix (Fin (d (Fin.last (H + 1)))) (Fin m) ℂ)
    (S : Finset (WeightIdx d)) (u : SubS S → ℂ) (lamB : SubSc S → ℂ) :
    Matrix (SubSc S) (SubSc S) ℂ :=
  (gradBaseJacobi X Y (extZero S u)).submatrix Subtype.val Subtype.val + Matrix.diagonal lamB

private lemma sum_finsupp_single_one {τ : Type*} (s : Finset τ) :
    (∑ b ∈ s, Finsupp.single b (1 : ℕ)).sum (fun _ k ↦ k) = s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s' hx ih =>
    rw [Finset.sum_insert hx, Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
      Finsupp.sum_single_index rfl, ih, Finset.card_insert_of_notMem hx]
    omega

private lemma prod_C_add_X_totalDegree_and_coeff {τ : Type*} (c : τ → ℂ) (s : Finset τ) :
    (∏ b ∈ s, (MvPolynomial.C (c b) + MvPolynomial.X b)).totalDegree ≤ s.card ∧
      (∏ b ∈ s, (MvPolynomial.C (c b) + MvPolynomial.X b)).coeff
        (∑ b ∈ s, Finsupp.single b 1) = 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    set P := ∏ b ∈ s, (MvPolynomial.C (c b) + MvPolynomial.X b)
    set m := ∑ b ∈ s, Finsupp.single b 1
    have hdeg_lin : (MvPolynomial.C (c a) + MvPolynomial.X a).totalDegree ≤ 1 := by
      refine (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp) ?_)
      rw [MvPolynomial.X]; exact (MvPolynomial.totalDegree_monomial_le _ _).trans_eq (by simp)
    refine ⟨(MvPolynomial.totalDegree_mul _ _).trans (by linarith [ih.1]), ?_⟩
    rw [add_mul]; simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    have hC_deg : (MvPolynomial.C (c a) * P).totalDegree < s.card + 1 := by
      refine (MvPolynomial.totalDegree_mul _ _).trans_lt ?_
      simp only [MvPolynomial.totalDegree_C, zero_add]; omega
    have hm_deg : (Finsupp.single a 1 + m).sum (fun _ k ↦ k) = s.card + 1 := by
      rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), Finsupp.sum_single_index rfl,
        sum_finsupp_single_one]; omega
    have hC_lt : (MvPolynomial.C (c a) * P).totalDegree <
        (Finsupp.single a 1 + m).sum (fun _ k ↦ k) := by rw [hm_deg]; exact hC_deg
    have hC_coeff : (MvPolynomial.C (c a) * P).coeff (Finsupp.single a 1 + m) = 0 :=
      MvPolynomial.coeff_eq_zero_of_totalDegree_lt hC_lt
    have hX_coeff : (MvPolynomial.X a * P).coeff (Finsupp.single a 1 + m) = P.coeff m := by
      rw [MvPolynomial.X, MvPolynomial.coeff_monomial_mul, one_mul]
    rw [hC_coeff, zero_add, hX_coeff, ih.2]

private noncomputable def minorCharPoly {H m : ℕ} {d : Fin (H + 2) → ℕ}
    (X : Matrix (Fin (d 0)) (Fin m) ℂ) (Y : Matrix (Fin (d (Fin.last (H + 1)))) (Fin m) ℂ)
    (S : Finset (WeightIdx d)) (u : SubS S → ℂ) : MvPolynomial (SubSc S) ℂ :=
  ((Matrix.of fun b₁ b₂ : SubSc S ↦
      MvPolynomial.C (gradBaseJacobi X Y (extZero S u) b₁.1 b₂.1)) +
    Matrix.diagonal (fun b : SubSc S ↦ MvPolynomial.X b)).det

private lemma eval_minorCharPoly {H m : ℕ} {d : Fin (H + 2) → ℕ}
    (X : Matrix (Fin (d 0)) (Fin m) ℂ) (Y : Matrix (Fin (d (Fin.last (H + 1)))) (Fin m) ℂ)
    (S : Finset (WeightIdx d)) (u : SubS S → ℂ) (lamB : SubSc S → ℂ) :
    MvPolynomial.eval lamB (minorCharPoly X Y S u) = (minorJacobi X Y S u lamB).det := by
  rw [minorCharPoly, RingHom.map_det]
  congr 1; ext b₁ b₂
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.add_apply, Matrix.of_apply,
    Matrix.diagonal_apply, map_add, MvPolynomial.eval_C, minorJacobi, Matrix.submatrix_apply]
  split_ifs <;> simp

private lemma minorCharPoly_ne_zero {H m : ℕ} {d : Fin (H + 2) → ℕ}
    (X : Matrix (Fin (d 0)) (Fin m) ℂ) (Y : Matrix (Fin (d (Fin.last (H + 1)))) (Fin m) ℂ)
    (S : Finset (WeightIdx d)) (u : SubS S → ℂ) :
    minorCharPoly X Y S u ≠ 0 := by
  classical
  let A : Matrix (SubSc S) (SubSc S) ℂ :=
    (gradBaseJacobi X Y (extZero S u)).submatrix Subtype.val Subtype.val
  let M : Matrix (SubSc S) (SubSc S) (MvPolynomial (SubSc S) ℂ) :=
    Matrix.of (fun b₁ b₂ ↦ MvPolynomial.C (A b₁ b₂)) +
      Matrix.diagonal (fun b ↦ MvPolynomial.X b)
  let mAll : SubSc S →₀ ℕ := ∑ b : SubSc S, Finsupp.single b 1
  have hmAll_deg : mAll.sum (fun _ k ↦ k) = Fintype.card (SubSc S) :=
    sum_finsupp_single_one Finset.univ
  have hcoeff1 : M.det.coeff mAll = 1 := by
    rw [Matrix.det_apply, MvPolynomial.coeff_sum]
    rw [Finset.sum_eq_single (1 : Equiv.Perm (SubSc S))]
    · simp only [Equiv.Perm.sign_one, one_smul, Equiv.Perm.coe_one, id_eq, M, Matrix.add_apply,
        Matrix.of_apply, Matrix.diagonal_apply, ↓reduceIte]
      exact (prod_C_add_X_totalDegree_and_coeff (fun b ↦ A b b) Finset.univ).2
    · intro σ _ hσ1
      have hex : ∃ b₀ : SubSc S, σ b₀ ≠ b₀ := by
        by_contra hall; push Not at hall; exact hσ1 (Equiv.ext hall)
      obtain ⟨b₀, hb₀⟩ := hex
      have hdeg_lt : (∏ b : SubSc S, M (σ b) b).totalDegree < Fintype.card (SubSc S) := by
        rw [← Finset.mul_prod_erase Finset.univ (fun b ↦ M (σ b) b) (Finset.mem_univ b₀)]
        have hb₀_eq : M (σ b₀) b₀ = MvPolynomial.C (A (σ b₀) b₀) := by simp [M, hb₀]
        refine (MvPolynomial.totalDegree_mul _ _).trans_lt ?_
        rw [hb₀_eq, MvPolynomial.totalDegree_C, zero_add]
        have hrest : (∏ b ∈ Finset.univ.erase b₀, M (σ b) b).totalDegree ≤
            ∑ b ∈ Finset.univ.erase b₀, 1 := by
          refine (MvPolynomial.totalDegree_finsetProd _ _).trans (Finset.sum_le_sum fun b _ ↦ ?_)
          simp only [M, Matrix.add_apply, Matrix.of_apply, Matrix.diagonal_apply]
          refine (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp) ?_)
          split_ifs
          · rw [MvPolynomial.X]
            exact (MvPolynomial.totalDegree_monomial_le _ _).trans_eq (by simp)
          · simp
        simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ b₀),
          Finset.card_univ, smul_eq_mul, mul_one] at hrest
        have hpos : 0 < Fintype.card (SubSc S) := Fintype.card_pos_iff.mpr ⟨b₀⟩
        omega
      have hlt' : (∏ b : SubSc S, M (σ b) b).totalDegree < mAll.sum (fun _ k ↦ k) := by
        rw [hmAll_deg]; exact hdeg_lt
      rw [MvPolynomial.coeff_smul, MvPolynomial.coeff_eq_zero_of_totalDegree_lt hlt', smul_zero]
    · intro h1; exact (h1 (Finset.mem_univ _)).elim
  intro h0
  have h1 : (minorCharPoly X Y S u).coeff mAll = 1 := hcoeff1
  simp [h0] at h1

private def badLambdaSetOfSupport {H m : ℕ} {d : Fin (H + 2) → ℕ}
    (X : Matrix (Fin (d 0)) (Fin m) ℂ)
    (Y : Matrix (Fin (d (Fin.last (H + 1)))) (Fin m) ℂ)
    (S : Finset (WeightIdx d)) : Set (WeightIdx d → ℂ) :=
  {lam | ∃ w : WeightIdx d → ℂ,
    (∀ e ∈ S, w e ≠ 0) ∧ (∀ e ∉ S, w e = 0) ∧
    (∀ e : WeightIdx d, MvPolynomial.eval w (gradLossPoly X Y (weightEquiv.symm lam) e) = 0) ∧
    (TauCeti.jacobiMatrixAt (gradLossPoly X Y (weightEquiv.symm lam)) w).det = 0}

private def badLambdaSetDegenerateMinor {H m : ℕ} {d : Fin (H + 2) → ℕ}
    (X : Matrix (Fin (d 0)) (Fin m) ℂ)
    (Y : Matrix (Fin (d (Fin.last (H + 1)))) (Fin m) ℂ)
    (S : Finset (WeightIdx d)) : Set (WeightIdx d → ℂ) :=
  {lam | ∃ (u : SubS S → ℂ) (lamB : SubSc S → ℂ),
    (∀ a : SubS S, u a ≠ 0) ∧
    (∀ a : SubS S, lam a.1 = -gradBaseEval X Y (extZero S u) a.1 / u a) ∧
    (∀ b : SubSc S, lam b.1 = lamB b) ∧
    (minorJacobi X Y S u lamB).det = 0}

private def badLambdaSetInvertibleMinor {H m : ℕ} {d : Fin (H + 2) → ℕ}
    (X : Matrix (Fin (d 0)) (Fin m) ℂ)
    (Y : Matrix (Fin (d (Fin.last (H + 1)))) (Fin m) ℂ)
    (S : Finset (WeightIdx d)) : Set (WeightIdx d → ℂ) :=
  {lam | ∃ (u : SubS S → ℂ) (lamB : SubSc S → ℂ),
    (∀ a : SubS S, u a ≠ 0) ∧
    (∀ a : SubS S, lam a.1 = -gradBaseEval X Y (extZero S u) a.1 / u a) ∧
    (∀ b : SubSc S, lam b.1 = lamB b) ∧
    (∀ b : SubSc S, gradBaseEval X Y (extZero S u) b.1 = 0) ∧
    (minorJacobi X Y S u lamB).det ≠ 0 ∧
    (TauCeti.jacobiMatrixAt (gradLossPoly X Y (weightEquiv.symm lam)) (extZero S u)).det = 0}

private lemma badLambdaSetOfSupport_subset_union {H m : ℕ} {d : Fin (H + 2) → ℕ}
    (X : Matrix (Fin (d 0)) (Fin m) ℂ)
    (Y : Matrix (Fin (d (Fin.last (H + 1)))) (Fin m) ℂ)
    (S : Finset (WeightIdx d)) :
    badLambdaSetOfSupport X Y S ⊆
      badLambdaSetDegenerateMinor X Y S ∪ badLambdaSetInvertibleMinor X Y S := by
  rintro lam ⟨w, hwS, hwSc, hgrad, hdet⟩
  let u : SubS S → ℂ := fun a ↦ w a.1
  let lamB : SubSc S → ℂ := fun b ↦ lam b.1
  have hw_eq : w = extZero S u := by
    ext e
    by_cases he : e ∈ S
    · simp [extZero, mkW, he, u]
    · simp [extZero, mkW, he, hwSc e he]
  have hu_ne : ∀ a : SubS S, u a ≠ 0 := fun a ↦ hwS a.1 a.2
  have hlamA : ∀ a : SubS S, lam a.1 = -gradBaseEval X Y (extZero S u) a.1 / u a := by
    intro a
    have h1 := hgrad a.1
    rw [gradLossPoly_def, map_add, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X] at h1
    simp only [weightEquiv_symm_apply] at h1
    change gradBaseEval X Y w a.1 + lam a.1 * w a.1 = 0 at h1
    rw [hw_eq] at h1
    have hwa : extZero S u a.1 = u a := mkW_mem u 0 a
    rw [hwa] at h1
    exact eq_div_of_mul_eq (hu_ne a) (eq_neg_of_add_eq_zero_right h1)
  have hbaseB : ∀ b : SubSc S, gradBaseEval X Y (extZero S u) b.1 = 0 := by
    intro b
    have h1 := hgrad b.1
    rw [gradLossPoly_def, map_add, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X] at h1
    simp only [weightEquiv_symm_apply] at h1
    change gradBaseEval X Y w b.1 + lam b.1 * w b.1 = 0 at h1
    rw [hw_eq] at h1
    have hwb : extZero S u b.1 = 0 := mkW_notMem u 0 b
    simpa [hwb] using h1
  by_cases hminor : (minorJacobi X Y S u lamB).det = 0
  · exact Or.inl ⟨u, lamB, hu_ne, hlamA, fun _ ↦ rfl, hminor⟩
  · exact Or.inr ⟨u, lamB, hu_ne, hlamA, fun _ ↦ rfl, hbaseB, hminor, hw_eq ▸ hdet⟩

private lemma addHaar_badLambdaSetDegenerateMinor_eq_zero {H m : ℕ} {d : Fin (H + 2) → ℕ}
    (X : Matrix (Fin (d 0)) (Fin m) ℂ) (Y : Matrix (Fin (d (Fin.last (H + 1)))) (Fin m) ℂ)
    (S : Finset (WeightIdx d)) :
    (MeasureTheory.Measure.addHaar : MeasureTheory.Measure (WeightIdx d → ℂ))
      (badLambdaSetDegenerateMinor X Y S) = 0 := by
  let U_alpha : Set (SubS S → ℂ) := {u | ∀ a : SubS S, u a ≠ 0}
  have hU_alpha : IsOpen U_alpha := by
    have heq : U_alpha = ⋂ a : SubS S, {u : SubS S → ℂ | u a ≠ 0} := by ext u; simp [U_alpha]
    rw [heq]; exact isOpen_iInter_of_finite fun a ↦
      isClosed_singleton.isOpen_compl.preimage (continuous_apply a)
  let U_prod : Set ((SubS S → ℂ) × (SubSc S → ℂ)) := U_alpha ×ˢ Set.univ
  have hU_prod : IsOpen U_prod := hU_alpha.prod isOpen_univ
  let Φ : (SubS S → ℂ) × (SubSc S → ℂ) → (WeightIdx d → ℂ) := fun p ↦
    mkW S (fun a ↦ -gradBaseEval X Y (extZero S p.1) a.1 / p.1 a) p.2
  let D_deg : Set ((SubS S → ℂ) × (SubSc S → ℂ)) :=
    {p ∈ U_prod | (minorJacobi X Y S p.1 p.2).det = 0}
  have hsub : badLambdaSetDegenerateMinor X Y S ⊆ Φ '' D_deg := by
    rintro lam ⟨u, lamB, hu, hlamA, hlamB, hdet⟩
    refine ⟨(u, lamB), ⟨⟨hu, trivial⟩, hdet⟩, ?_⟩
    ext e; dsimp only [Φ, mkW]; split_ifs with he
    · exact (hlamA ⟨e, he⟩).symm
    · exact (hlamB ⟨e, he⟩).symm
  let extLin : (SubS S → ℂ) →L[ℂ] (WeightIdx d → ℂ) :=
    (mkWLin S).comp (ContinuousLinearMap.inl ℂ (SubS S → ℂ) (SubSc S → ℂ))
  let fBaseDeriv : (SubS S → ℂ) → WeightIdx d → (SubS S → ℂ) →L[ℂ] ℂ := fun u e ↦
    (∑ j : WeightIdx d,
      MvPolynomial.eval (extZero S u) (MvPolynomial.pderiv j (gradLossBasePoly X Y e)) •
        ContinuousLinearMap.proj (R := ℂ) (φ := fun _ ↦ ℂ) j) ∘L extLin
  have hfBase : ∀ (u : SubS S → ℂ) (e : WeightIdx d),
      HasFDerivAt (fun u' ↦ gradBaseEval X Y (extZero S u') e) (fBaseDeriv u e) u := fun u e ↦
    (hasFDerivAt_mvPolynomial_eval (gradLossBasePoly X Y e) (extZero S u)).comp u
      extLin.hasFDerivAt
  have hfBase_cont : ∀ e : WeightIdx d, Continuous (fun u : SubS S → ℂ ↦ fBaseDeriv u e) := fun e ↦
    continuous_clm_comp_right
      (continuous_finset_sum Finset.univ fun j _ ↦
        ((MvPolynomial.continuous_eval _).comp extLin.continuous).smul continuous_const) extLin
  let quotDeriv : (SubS S → ℂ) → SubS S → (SubS S → ℂ) →L[ℂ] ℂ := fun u a ↦
    ((u a) ^ 2)⁻¹ • ((u a) • (-(fBaseDeriv u a.1)) -
      (-gradBaseEval X Y (extZero S u) a.1) •
        ContinuousLinearMap.proj (R := ℂ) (φ := fun _ ↦ ℂ) a)
  have hquot : ∀ (u : SubS S → ℂ) (hu : u ∈ U_alpha) (a : SubS S),
      HasFDerivAt (fun u' : SubS S → ℂ ↦ -gradBaseEval X Y (extZero S u') a.1 / u' a)
        (quotDeriv u a) u := fun u hu a ↦ by
    have heq : (fun u' : SubS S → ℂ ↦ -gradBaseEval X Y (extZero S u') a.1 / u' a) =
        fun u' ↦ (-gradBaseEval X Y (extZero S u') a.1) * (u' a)⁻¹ :=
      funext fun u' ↦ div_eq_mul_inv _ _
    rw [heq]
    refine ((hfBase u a.1).neg.mul ((hasFDerivAt_inv (hu a)).comp u
      (hasFDerivAt_apply a u))).congr_fderiv ?_
    ext v; simp only [quotDeriv, add_apply, smul_apply, sub_apply, Pi.neg_apply,
      Function.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.toSpanSingleton_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
    have hua : u a ≠ 0 := hu a
    field_simp [hua]; ring
  have hquot_cont : ∀ a : SubS S, ContinuousOn (fun u : SubS S → ℂ ↦ quotDeriv u a) U_alpha :=
    fun a ↦ ContinuousOn.smul
      (ContinuousOn.inv₀ ((continuous_apply a).pow 2).continuousOn
        fun u (hu : u ∈ U_alpha) ↦ pow_ne_zero 2 (hu a))
      (((continuous_apply a).continuousOn.smul (hfBase_cont a.1).neg.continuousOn).sub
        (((MvPolynomial.continuous_eval _).comp extLin.continuous).neg.continuousOn.smul
          continuousOn_const))
  let fstDom : ((SubS S → ℂ) × (SubSc S → ℂ)) →L[ℂ] (SubS S → ℂ) :=
    ContinuousLinearMap.fst ℂ (SubS S → ℂ) (SubSc S → ℂ)
  let sndDom : ((SubS S → ℂ) × (SubSc S → ℂ)) →L[ℂ] (SubSc S → ℂ) :=
    ContinuousLinearMap.snd ℂ (SubS S → ℂ) (SubSc S → ℂ)
  let Φ' : (SubS S → ℂ) × (SubSc S → ℂ) →
      ((SubS S → ℂ) × (SubSc S → ℂ)) →L[ℂ] (WeightIdx d → ℂ) := fun p ↦
    (mkWLin S).comp
      ((ContinuousLinearMap.pi fun a : SubS S ↦ (quotDeriv p.1 a).comp fstDom).prod sndDom)
  have hΦ : ∀ p ∈ U_prod, HasFDerivAt Φ (Φ' p) p := fun p hp ↦ by
    have h1 : HasFDerivAt
        (fun q : (SubS S → ℂ) × (SubSc S → ℂ) ↦
          fun a : SubS S ↦ -gradBaseEval X Y (extZero S q.1) a.1 / q.1 a)
        (ContinuousLinearMap.pi fun a : SubS S ↦ (quotDeriv p.1 a).comp fstDom) p :=
      hasFDerivAt_pi'.mpr fun a ↦ (hquot p.1 hp.1 a).comp p fstDom.hasFDerivAt
    exact (mkWLin S).hasFDerivAt.comp p (h1.prodMk sndDom.hasFDerivAt)
  have hΦ'_cont : ContinuousOn Φ' U_prod := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine continuous_clm_comp_left (mkWLin S) (continuous_clm_prod ?_ continuous_const)
    refine continuous_clm_pi fun a ↦ continuous_clm_comp_right ?_ fstDom
    exact ((hquot_cont a).comp continuous_fst.continuousOn
      fun _ (hp : _ ∈ U_prod) ↦ hp.1).domRestrict
  let μA : MeasureTheory.Measure (SubS S → ℂ) := MeasureTheory.Measure.addHaar
  let μB : MeasureTheory.Measure (SubSc S → ℂ) := MeasureTheory.Measure.addHaar
  have hD_meas : MeasurableSet D_deg := by
    have hdet_cont : Continuous (fun p : (SubS S → ℂ) × (SubSc S → ℂ) ↦
        (minorJacobi X Y S p.1 p.2).det) := by
      refine Continuous.matrix_det (continuous_matrix fun b₁ b₂ ↦ ?_)
      simp only [minorJacobi, gradBaseJacobi, TauCeti.jacobiMatrixAt_apply, Matrix.add_apply,
        Matrix.submatrix_apply, Matrix.diagonal_apply]
      refine Continuous.add ((MvPolynomial.continuous_eval _).comp
        (extLin.continuous.comp continuous_fst)) ?_
      split_ifs
      · exact (continuous_apply b₁).comp continuous_snd
      · exact continuous_const
    exact hU_prod.measurableSet.inter (isClosed_singleton.preimage hdet_cont).measurableSet
  have hD_null : (μA.prod μB) D_deg = 0 := by
    rw [MeasureTheory.Measure.prod_apply hD_meas]
    refine (MeasureTheory.lintegral_eq_zero_iff (measurable_measure_prodMk_left hD_meas)).mpr
      (Filter.Eventually.of_forall fun u ↦ ?_)
    have hslice_sub : Prod.mk u ⁻¹' D_deg ⊆
        {lamB : SubSc S → ℂ | MvPolynomial.eval lamB (minorCharPoly X Y S u) = 0} := fun lamB h ↦ by
      simp only [Set.mem_ofPred_eq, eval_minorCharPoly]; exact h.2
    exact MeasureTheory.measure_mono_null hslice_sub
      (addHaar_zeroLocus_mvPolynomial_eq_zero (minorCharPoly X Y S u)
        (minorCharPoly_ne_zero X Y S u))
  have hdim : Module.finrank ℝ ((SubS S → ℂ) × (SubSc S → ℂ)) ≤
      Module.finrank ℝ (WeightIdx d → ℂ) := by
    simp only [Module.finrank_prod, Module.finrank_pi_fintype, Finset.sum_const,
      Finset.card_univ, smul_eq_mul]
    have hcard : Fintype.card (SubS S) + Fintype.card (SubSc S) = Fintype.card (WeightIdx d) := by
      rw [← Fintype.card_sum]; exact Fintype.card_congr (Equiv.sumCompl (· ∈ S))
    rw [← add_mul, hcard]
  exact MeasureTheory.measure_mono_null hsub
    (addHaar_image_eq_zero_of_hasFDerivAtOn (μA.prod μB) MeasureTheory.Measure.addHaar
      hdim hU_prod hΦ hΦ'_cont (fun _ h ↦ h.1) hD_null)

private lemma addHaar_badLambdaSetInvertibleMinor_eq_zero {H m : ℕ} {d : Fin (H + 2) → ℕ}
    (X : Matrix (Fin (d 0)) (Fin m) ℂ)
    (Y : Matrix (Fin (d (Fin.last (H + 1)))) (Fin m) ℂ)
    (S : Finset (WeightIdx d)) :
    (MeasureTheory.Measure.addHaar : MeasureTheory.Measure (WeightIdx d → ℂ))
      (badLambdaSetInvertibleMinor X Y S) = 0 := by
  let EDom := (SubS S → ℂ) × (SubSc S → ℂ)
  let EDep := (SubS S → ℂ) × (SubSc S → ℂ)
  let EAll := EDom × EDep
  let p11 : EAll →L[ℂ] (SubS S → ℂ) :=
    (ContinuousLinearMap.fst ℂ _ _).comp (ContinuousLinearMap.fst ℂ EDom EDep)
  let p12 : EAll →L[ℂ] (SubSc S → ℂ) :=
    (ContinuousLinearMap.snd ℂ _ _).comp (ContinuousLinearMap.fst ℂ EDom EDep)
  let p21 : EAll →L[ℂ] (SubS S → ℂ) :=
    (ContinuousLinearMap.fst ℂ _ _).comp (ContinuousLinearMap.snd ℂ EDom EDep)
  let p22 : EAll →L[ℂ] (SubSc S → ℂ) :=
    (ContinuousLinearMap.snd ℂ _ _).comp (ContinuousLinearMap.snd ℂ EDom EDep)
  let wLin : EAll →L[ℂ] (WeightIdx d → ℂ) := (mkWLin S).comp (p11.prod p22)
  let Ψ : EAll → EAll := fun p ↦
    (p.1,
      (fun a : SubS S ↦ gradBaseEval X Y (wLin p) a.1 + p.2.1 a * p.1.1 a,
       fun b : SubSc S ↦ gradBaseEval X Y (wLin p) b.1 + p.1.2 b * p.2.2 b))
  let dΨ : EAll → EAll →L[ℂ] EAll := fun p ↦
    (ContinuousLinearMap.fst ℂ EDom EDep).prod
      ((ContinuousLinearMap.pi fun a : SubS S ↦
          ((∑ j : WeightIdx d,
            MvPolynomial.eval (wLin p) (MvPolynomial.pderiv j (gradLossBasePoly X Y a.1)) •
              ContinuousLinearMap.proj (R := ℂ) (φ := fun _ ↦ ℂ) j) ∘L wLin) +
          (p.2.1 a • ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ ↦ ℂ) a).comp p11) +
           p.1.1 a • ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ ↦ ℂ) a).comp p21))).prod
       (ContinuousLinearMap.pi fun b : SubSc S ↦
          ((∑ j : WeightIdx d,
            MvPolynomial.eval (wLin p) (MvPolynomial.pderiv j (gradLossBasePoly X Y b.1)) •
              ContinuousLinearMap.proj (R := ℂ) (φ := fun _ ↦ ℂ) j) ∘L wLin) +
          (p.1.2 b • ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ ↦ ℂ) b).comp p22) +
           p.2.2 b • ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ ↦ ℂ) b).comp p12))))
  have hΨ_fderiv : ∀ p : EAll, HasFDerivAt Ψ (dΨ p) p := by
    intro p
    refine (ContinuousLinearMap.fst ℂ EDom EDep).hasFDerivAt.prodMk ?_
    refine (hasFDerivAt_pi'.mpr fun a ↦ ?_).prodMk (hasFDerivAt_pi'.mpr fun b ↦ ?_)
    · exact ((hasFDerivAt_mvPolynomial_eval (gradLossBasePoly X Y a.1) (wLin p)).comp
        p wLin.hasFDerivAt).add
        (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ ↦ ℂ) a).comp p21).hasFDerivAt.mul
          ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ ↦ ℂ) a).comp p11).hasFDerivAt)
    · exact ((hasFDerivAt_mvPolynomial_eval (gradLossBasePoly X Y b.1) (wLin p)).comp
        p wLin.hasFDerivAt).add
        (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ ↦ ℂ) b).comp p12).hasFDerivAt.mul
          ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ ↦ ℂ) b).comp p22).hasFDerivAt)
  have hdΨ_cont : Continuous dΨ := by
    refine continuous_clm_prod continuous_const (continuous_clm_prod ?_ ?_)
    · refine continuous_clm_pi fun a ↦ Continuous.add ?_ (Continuous.add ?_ ?_)
      · refine continuous_clm_comp_right (continuous_finset_sum Finset.univ fun j _ ↦
          ((MvPolynomial.continuous_eval _).comp wLin.continuous).smul continuous_const) wLin
      · exact ((continuous_apply a).comp p21.continuous).smul continuous_const
      · exact ((continuous_apply a).comp p11.continuous).smul continuous_const
    · refine continuous_clm_pi fun b ↦ Continuous.add ?_ (Continuous.add ?_ ?_)
      · refine continuous_clm_comp_right (continuous_finset_sum Finset.univ fun j _ ↦
          ((MvPolynomial.continuous_eval _).comp wLin.continuous).smul continuous_const) wLin
      · exact ((continuous_apply b).comp p12.continuous).smul continuous_const
      · exact ((continuous_apply b).comp p22.continuous).smul continuous_const
  have hΨ_contDiff : ContDiff ℂ 1 Ψ := by
    rw [contDiff_one_iff_fderiv]
    exact ⟨fun p ↦ (hΨ_fderiv p).differentiableAt,
      by convert hdΨ_cont using 1; exact funext fun p ↦ (hΨ_fderiv p).fderiv⟩
  let Ω : Set EAll :=
    {p : EAll |
      (∀ a : SubS S, p.1.1 a ≠ 0) ∧
      p.2.2 = 0 ∧
      (∀ a : SubS S, gradBaseEval X Y (extZero S p.1.1) a.1 + p.2.1 a * p.1.1 a = 0) ∧
      (∀ b : SubSc S, gradBaseEval X Y (extZero S p.1.1) b.1 = 0) ∧
      (minorJacobi X Y S p.1.1 p.1.2).det ≠ 0 ∧
      (TauCeti.jacobiMatrixAt (gradLossPoly X Y (weightEquiv.symm (mkW S p.2.1 p.1.2)))
        (extZero S p.1.1)).det = 0}
  have hΩ_img : badLambdaSetInvertibleMinor X Y S ⊆ (fun p : EAll ↦ mkW S p.2.1 p.1.2) '' Ω := by
    rintro lam ⟨u, lamB, hu, hlamA, hlamB, hbaseB, hminor, hdet⟩
    let κ : SubS S → ℂ := fun a ↦ -gradBaseEval X Y (extZero S u) a.1 / u a
    have hlam_eq : mkW S κ lamB = lam := by
      ext e
      by_cases he : e ∈ S
      · simp [mkW, he, κ, hlamA ⟨e, he⟩]
      · simp [mkW, he, hlamB ⟨e, he⟩]
    refine ⟨((u, lamB), (κ, 0)), ⟨hu, rfl, fun a ↦ ?_, hbaseB, hminor, ?_⟩, hlam_eq⟩
    · simp [κ, div_mul_cancel₀ _ (hu a)]
    · rwa [hlam_eq]
  have hlocal_null : ∀ p₀ : Ω, ∃ W : Set EAll, IsOpen W ∧ p₀.1 ∈ W ∧
      (MeasureTheory.Measure.addHaar : MeasureTheory.Measure (WeightIdx d → ℂ))
        ((fun p : EAll ↦ mkW S p.2.1 p.1.2) '' (Ω ∩ W)) = 0 := by
    rintro ⟨p₀, hp₀_u, hp₀_v, hp₀_gA, hp₀_gB, hp₀_minor, _⟩
    let u₀ := p₀.1.1
    let lamB₀ := p₀.1.2
    let κ₀ := p₀.2.1
    let B₀ : Matrix (SubSc S) (SubSc S) ℂ := minorJacobi X Y S u₀ lamB₀
    have hB₀_unit : IsUnit B₀.det := isUnit_iff_ne_zero.mpr hp₀_minor
    let duLin : EAll →ₗ[ℂ] (SubS S → ℂ) := p11.toLinearMap
    let dlamBLin : EAll →ₗ[ℂ] (SubSc S → ℂ) := p12.toLinearMap
    let yALin : EAll →ₗ[ℂ] (SubS S → ℂ) := p21.toLinearMap
    let yBLin : EAll →ₗ[ℂ] (SubSc S → ℂ) := p22.toLinearMap
    let rhsBLin : EAll →ₗ[ℂ] (SubSc S → ℂ) :=
      yBLin - LinearMap.pi fun b : SubSc S ↦
        ∑ a : SubS S, gradBaseJacobi X Y (extZero S u₀) b.1 a.1 •
          ((LinearMap.proj (R := ℂ) (φ := fun _ ↦ ℂ) a).comp duLin)
    let dvLin : EAll →ₗ[ℂ] (SubSc S → ℂ) := (Matrix.mulVecLin B₀⁻¹).comp rhsBLin
    let dκLin : EAll →ₗ[ℂ] (SubS S → ℂ) :=
      LinearMap.pi fun a : SubS S ↦
        (u₀ a)⁻¹ •
          ((LinearMap.proj (R := ℂ) (φ := fun _ ↦ ℂ) a).comp yALin -
           κ₀ a • ((LinearMap.proj (R := ℂ) (φ := fun _ ↦ ℂ) a).comp duLin) -
           ∑ e : WeightIdx d, gradBaseJacobi X Y (extZero S u₀) a.1 e •
             ((LinearMap.proj (R := ℂ) (φ := fun _ ↦ ℂ) e).comp
               ((mkWLin S).toLinearMap.comp (duLin.prod dvLin))))
    let invLin : EAll →ₗ[ℂ] EAll := (duLin.prod dlamBLin).prod (dκLin.prod dvLin)
    have hdv_lin : ∀ q : EAll, dvLin q = B₀⁻¹.mulVec fun b : SubSc S ↦
        q.2.2 b - ∑ a : SubS S, gradBaseJacobi X Y (extZero S u₀) b.1 a.1 * q.1.1 a := fun q ↦ by
      refine congrArg B₀⁻¹.mulVec (funext fun b ↦ ?_)
      simp only [rhsBLin, duLin, yBLin, LinearMap.sub_apply, Pi.sub_apply, LinearMap.pi_apply,
        LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.proj_apply,
        ContinuousLinearMap.coe_coe, smul_eq_mul]; rfl
    have hinv_eq : ∀ q : EAll, invLin q =
        let dv := B₀⁻¹.mulVec fun b : SubSc S ↦
          q.2.2 b - ∑ a : SubS S, gradBaseJacobi X Y (extZero S u₀) b.1 a.1 * q.1.1 a
        ((q.1.1, q.1.2),
         (fun a : SubS S ↦ (u₀ a)⁻¹ * (q.2.1 a - κ₀ a * q.1.1 a -
            ∑ e : WeightIdx d, gradBaseJacobi X Y (extZero S u₀) a.1 e * mkW S q.1.1 dv e),
          dv)) := fun q ↦ by
      ext a
      · rfl
      · rfl
      · change (dκLin q) a = _
        simp only [dκLin, duLin, yALin, LinearMap.pi_apply, LinearMap.smul_apply,
          LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply,
          LinearMap.prod_apply, Function.prod_apply, ContinuousLinearMap.coe_coe, smul_eq_mul,
          mkWLin, hdv_lin]; rfl
      · exact congrFun (hdv_lin q) a
    have hleft : ∀ dp : EAll, invLin (dΨ p₀ dp) = dp := by
      intro dp
      rcases dp with ⟨⟨du, dlamB⟩, ⟨dκ, dv⟩⟩
      rw [hinv_eq]
      have hw₀ : wLin p₀ = extZero S u₀ := by
        ext e; change mkW S p₀.1.1 p₀.2.2 e = mkW S u₀ 0 e; rw [hp₀_v]
      have hB_eq : B₀.mulVec dv = fun b : SubSc S ↦
          (∑ e : WeightIdx d, gradBaseJacobi X Y (extZero S u₀) b.1 e * mkW S du dv e) +
            lamB₀ b * dv b -
          ∑ a : SubS S, gradBaseJacobi X Y (extZero S u₀) b.1 a.1 * du a := by
        ext b
        simp only [B₀, minorJacobi, Matrix.mulVec, dotProduct, Matrix.add_apply,
          Matrix.submatrix_apply, Matrix.diagonal_apply, add_mul]
        rw [Finset.sum_add_distrib, sum_eq_sum_subS_add_sum_subSc S]
        have hsum_A : ∑ a : SubS S, gradBaseJacobi X Y (extZero S u₀) b.1 a.1 * mkW S du dv a.1 =
            ∑ a : SubS S, gradBaseJacobi X Y (extZero S u₀) b.1 a.1 * du a :=
          Finset.sum_congr rfl fun a _ ↦ by rw [mkW_mem]
        have hsum_B :
            ∑ b' : SubSc S, gradBaseJacobi X Y (extZero S u₀) b.1 b'.1 * mkW S du dv b'.1 =
            ∑ b' : SubSc S, gradBaseJacobi X Y (extZero S u₀) b.1 b'.1 * dv b' :=
          Finset.sum_congr rfl fun b' _ ↦ by rw [mkW_notMem]
        have hdiag :
            (∑ b' : SubSc S, (if b = b' then lamB₀ b else 0) * dv b') = lamB₀ b * dv b := by
          rw [Finset.sum_eq_single b]
          · simp
          · intro b' _ hb'; simp [Ne.symm hb']
          · intro hb; exact (hb (Finset.mem_univ b)).elim
        rw [hsum_A, hsum_B, hdiag]; ring
      have hdv_eq : B₀⁻¹.mulVec (fun b : SubSc S ↦
          (dΨ p₀ ((du, dlamB), (dκ, dv))).2.2 b -
          ∑ a : SubS S, gradBaseJacobi X Y (extZero S u₀) b.1 a.1 * du a) = dv := by
        have harg : (fun b : SubSc S ↦ (dΨ p₀ ((du, dlamB), (dκ, dv))).2.2 b -
            ∑ a : SubS S, gradBaseJacobi X Y (extZero S u₀) b.1 a.1 * du a) = B₀.mulVec dv := by
          rw [hB_eq]; ext b
          simp only [dΨ]
          rw [ContinuousLinearMap.prod_apply, ContinuousLinearMap.prod_apply]
          simp only [ContinuousLinearMap.pi_apply, add_apply, ContinuousLinearMap.comp_apply,
            sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
            gradBaseJacobi, TauCeti.jacobiMatrixAt_apply]
          change (∑ e : WeightIdx d,
              MvPolynomial.eval (wLin p₀) (MvPolynomial.pderiv e (gradLossBasePoly X Y b.1)) *
                mkW S du dv e) + (p₀.1.2 b * dv b + p₀.2.2 b * dlamB b) - _ = _
          rw [hw₀, hp₀_v, Pi.zero_apply, zero_mul, add_zero]
        rw [harg, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul B₀ hB₀_unit, Matrix.one_mulVec]
      dsimp only
      have hdu_eq : ((dΨ p₀) ((du, dlamB), (dκ, dv))).1.1 = du := rfl
      rw [hdu_eq, hdv_eq]
      ext a
      · rfl
      · rfl
      · simp only [dΨ]
        rw [ContinuousLinearMap.prod_apply, ContinuousLinearMap.prod_apply]
        simp only [ContinuousLinearMap.pi_apply, add_apply, ContinuousLinearMap.comp_apply,
          sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
          gradBaseJacobi, TauCeti.jacobiMatrixAt_apply, hw₀]
        change (u₀ a)⁻¹ * ((∑ e : WeightIdx d,
            MvPolynomial.eval (extZero S u₀) (MvPolynomial.pderiv e (gradLossBasePoly X Y a.1)) *
              mkW S du dv e) + (p₀.2.1 a * du a + p₀.1.1 a * dκ a) - κ₀ a * du a -
          ∑ e : WeightIdx d,
            MvPolynomial.eval (extZero S u₀) (MvPolynomial.pderiv e (gradLossBasePoly X Y a.1)) *
              mkW S du dv e) = dκ a
        have hcancel : (∑ e : WeightIdx d,
              MvPolynomial.eval (extZero S u₀) (MvPolynomial.pderiv e (gradLossBasePoly X Y a.1)) *
                mkW S du dv e) +
            (p₀.2.1 a * du a + p₀.1.1 a * dκ a) - κ₀ a * du a -
            ∑ e : WeightIdx d,
              MvPolynomial.eval (extZero S u₀) (MvPolynomial.pderiv e (gradLossBasePoly X Y a.1)) *
                mkW S du dv e = u₀ a * dκ a := by
          dsimp only [u₀, κ₀]; ring
        rw [hcancel, inv_mul_cancel_left₀ (hp₀_u a)]
      · rfl
    have hright : ∀ q : EAll, dΨ p₀ (invLin q) = q := by
      intro q
      rcases q with ⟨⟨du, dlamB⟩, ⟨yA, yB⟩⟩
      rw [hinv_eq]
      have hw₀ : wLin p₀ = extZero S u₀ := by
        ext e; change mkW S p₀.1.1 p₀.2.2 e = mkW S u₀ 0 e; rw [hp₀_v]
      set rhsB : SubSc S → ℂ := fun b ↦
        yB b - ∑ a : SubS S, gradBaseJacobi X Y (extZero S u₀) b.1 a.1 * du a
      set dv : SubSc S → ℂ := B₀⁻¹.mulVec rhsB
      have hB_mul : B₀.mulVec dv = rhsB := by
        dsimp only [dv]
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv B₀ hB₀_unit, Matrix.one_mulVec]
      dsimp only
      set dκ_sol : SubS S → ℂ := fun a ↦ (u₀ a)⁻¹ * (yA a - κ₀ a * du a -
        ∑ e : WeightIdx d, gradBaseJacobi X Y (extZero S u₀) a.1 e * mkW S du dv e)
      ext a
      · rfl
      · rfl
      · simp only [dΨ]
        rw [ContinuousLinearMap.prod_apply, ContinuousLinearMap.prod_apply]
        simp only [ContinuousLinearMap.pi_apply, add_apply, ContinuousLinearMap.comp_apply,
          sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
        have hp11 : p11 ((du, dlamB), (dκ_sol, dv)) = du := rfl
        have hp21 : p21 ((du, dlamB), (dκ_sol, dv)) = dκ_sol := rfl
        have hwLin : wLin ((du, dlamB), (dκ_sol, dv)) = mkW S du dv := rfl
        rw [hw₀, hp11, hp21, hwLin]
        dsimp only [dκ_sol, u₀, κ₀, gradBaseJacobi]
        rw [mul_inv_cancel_left₀ (hp₀_u a)]
        simp only [TauCeti.jacobiMatrixAt_apply]; ring
      · simp only [dΨ]
        rw [ContinuousLinearMap.prod_apply, ContinuousLinearMap.prod_apply]
        simp only [ContinuousLinearMap.pi_apply, add_apply, ContinuousLinearMap.comp_apply,
          sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
        have hp12 : p12 ((du, dlamB), (dκ_sol, dv)) = dlamB := rfl
        have hp22 : p22 ((du, dlamB), (dκ_sol, dv)) = dv := rfl
        have hwLin : wLin ((du, dlamB), (dκ_sol, dv)) = mkW S du dv := rfl
        rw [hw₀, hp12, hp22, hwLin, hp₀_v, Pi.zero_apply, zero_mul, add_zero]
        have hrow := congrFun hB_mul a
        simp only [B₀, minorJacobi, Matrix.mulVec, dotProduct, Matrix.add_apply,
          Matrix.submatrix_apply, Matrix.diagonal_apply, add_mul, rhsB] at hrow
        rw [Finset.sum_add_distrib] at hrow
        have hdiag :
            (∑ b' : SubSc S, (if a = b' then lamB₀ a else 0) * dv b') = lamB₀ a * dv a := by
          rw [Finset.sum_eq_single a]
          · simp
          · intro b' _ hb'; simp [Ne.symm hb']
          · intro ha; exact (ha (Finset.mem_univ a)).elim
        rw [hdiag] at hrow
        have hsum_split : (∑ j : WeightIdx d,
            MvPolynomial.eval (extZero S u₀) (MvPolynomial.pderiv j (gradLossBasePoly X Y a.1)) *
              mkW S du dv j) =
            (∑ a' : SubS S, gradBaseJacobi X Y (extZero S u₀) a.1 a'.1 * du a') +
            (∑ b' : SubSc S, gradBaseJacobi X Y (extZero S u₀) a.1 b'.1 * dv b') := by
          rw [sum_eq_sum_subS_add_sum_subSc S]
          congr 1
          · exact Finset.sum_congr rfl fun a' _ ↦ by
              simp [gradBaseJacobi, TauCeti.jacobiMatrixAt_apply, mkW_mem]
          · exact Finset.sum_congr rfl fun b' _ ↦ by
              simp [gradBaseJacobi, TauCeti.jacobiMatrixAt_apply, mkW_notMem]
        rw [hsum_split]
        linear_combination hrow
    let leq : EAll ≃ₗ[ℂ] EAll :=
      { toFun := dΨ p₀, invFun := invLin, left_inv := hleft, right_inv := hright,
        map_add' := (dΨ p₀).map_add, map_smul' := (dΨ p₀).map_smul }
    let cleq : EAll ≃L[ℂ] EAll := leq.toContinuousLinearEquiv
    have hcleq_coe : (cleq : EAll →L[ℂ] EAll) = dΨ p₀ := by ext v <;> rfl
    have hf'₀ : HasStrictFDerivAt Ψ (cleq : EAll →L[ℂ] EAll) p₀ :=
      hΨ_contDiff.contDiffAt.hasStrictFDerivAt (hcleq_coe ▸ hΨ_fderiv p₀) one_ne_zero
    let φ : OpenPartialHomeomorph EAll EAll := hf'₀.toOpenPartialHomeomorph Ψ
    have hp₀_src : p₀ ∈ φ.source := hf'₀.mem_toOpenPartialHomeomorph_source
    have hφ_symm_contDiff : ContDiffOn ℂ 1 φ.symm φ.target :=
      hf'₀.contDiffOn_toOpenPartialHomeomorph_symm hΨ_contDiff.contDiffOn
    let embedDom : EDom → EAll := fun x ↦ (x, ((0 : SubS S → ℂ), (0 : SubSc S → ℂ)))
    let V : Set EDom := embedDom ⁻¹' φ.target
    have hV_open : IsOpen V := φ.open_target.preimage (continuous_id.prodMk continuous_const)
    let σ : EDom → (WeightIdx d → ℂ) := fun x ↦ mkW S (φ.symm (embedDom x)).2.1 x.2
    let W : Set EAll := φ.source ∩ (Prod.fst ⁻¹' V)
    have hW_open : IsOpen W := φ.open_source.inter (hV_open.preimage continuous_fst)
    have hΨ_eq_embed : ∀ q : EAll, q.2.2 = 0 →
        (∀ a : SubS S, gradBaseEval X Y (extZero S q.1.1) a.1 + q.2.1 a * q.1.1 a = 0) →
        (∀ b : SubSc S, gradBaseEval X Y (extZero S q.1.1) b.1 = 0) →
        Ψ q = embedDom q.1 := by
      intro q hqv hqgA hqgB
      have hwq : wLin q = extZero S q.1.1 := by
        ext e; change mkW S q.1.1 q.2.2 e = mkW S q.1.1 0 e; rw [hqv]
      ext a
      · rfl
      · rfl
      · simpa [Ψ, embedDom, hwq] using hqgA a
      · simpa [Ψ, embedDom, hwq, hqv] using hqgB a
    have hΨp₀_eq : Ψ p₀ = embedDom p₀.1 := hΨ_eq_embed p₀ hp₀_v hp₀_gA hp₀_gB
    have hp₀_W : p₀ ∈ W := ⟨hp₀_src, by
      change embedDom p₀.1 ∈ φ.target; rw [← hΨp₀_eq]; exact φ.map_source hp₀_src⟩
    have hσ_diff : ∀ x ∈ V, DifferentiableAt ℂ σ x := by
      intro x hxV
      have hsymm_diff : DifferentiableAt ℂ φ.symm (embedDom x) :=
        (hφ_symm_contDiff.differentiableOn (by simp)).differentiableAt
          (φ.open_target.mem_nhds hxV)
      have hcomp := hsymm_diff.comp x (differentiableAt_id.prodMk (differentiableAt_const _))
      have hκ_diff : DifferentiableAt ℂ (fun y : EDom ↦ (φ.symm (embedDom y)).2.1) x :=
        differentiableAt_fst.comp _ (differentiableAt_snd.comp _ hcomp)
      exact (mkWLin S).differentiableAt.comp x (hκ_diff.prodMk differentiableAt_snd)
    let eDomEquiv : EDom ≃ₗ[ℂ] (WeightIdx d → ℂ) :=
      { toFun := fun x ↦ mkW S x.1 x.2
        invFun := fun w ↦ (fun a : SubS S ↦ w a.1, fun b : SubSc S ↦ w b.1)
        left_inv := fun x ↦
          Prod.ext (funext fun a ↦ mkW_mem x.1 x.2 a) (funext fun b ↦ mkW_notMem x.1 x.2 b)
        right_inv := fun w ↦ by ext e; by_cases he : e ∈ S <;> simp [mkW, he]
        map_add' := (mkWLin S).map_add
        map_smul' := (mkWLin S).map_smul }
    let eDomCLE : EDom ≃L[ℂ] (WeightIdx d → ℂ) := eDomEquiv.toContinuousLinearEquiv
    let σ_flat : (WeightIdx d → ℂ) → (WeightIdx d → ℂ) := σ ∘ eDomCLE.symm
    let V_flat : Set (WeightIdx d → ℂ) := eDomCLE.symm ⁻¹' V
    let bStd := Pi.basisFun ℂ (WeightIdx d)
    let J_flat : (WeightIdx d → ℂ) → Matrix (WeightIdx d) (WeightIdx d) ℂ := fun z ↦
      LinearMap.toMatrix bStd bStd (fderiv ℂ σ_flat z).toLinearMap
    have hJ_lin : ∀ z, Matrix.toLin' (J_flat z) = (fderiv ℂ σ_flat z).toLinearMap := fun z ↦
      (LinearMap.toMatrix bStd bStd).symm_apply_apply (fderiv ℂ σ_flat z).toLinearMap
    have hσ_flat_fderiv : ∀ z ∈ V_flat,
        HasFDerivAt σ_flat (Matrix.toLin' (J_flat z)).toContinuousLinearMap z := by
      intro z hz
      refine ((hσ_diff (eDomCLE.symm z) hz).comp z
        eDomCLE.symm.differentiableAt).hasFDerivAt.congr_fderiv ?_
      ext v e
      change (fderiv ℂ σ_flat z).toLinearMap v e = Matrix.toLin' (J_flat z) v e
      exact (congrFun (LinearMap.congr_fun (hJ_lin z) v) e).symm
    have hsub_crit : (fun p : EAll ↦ mkW S p.2.1 p.1.2) '' (Ω ∩ W) ⊆
        σ_flat '' (V_flat ∩ {z : WeightIdx d → ℂ | (J_flat z).det = 0}) := by
      rintro _ ⟨p, ⟨⟨hp_u, hp_v, hp_gA, hp_gB, hp_minor, hp_det⟩, hp_src, hp_V⟩, rfl⟩
      let x := p.1
      have hΨp : Ψ p = embedDom x := hΨ_eq_embed p hp_v hp_gA hp_gB
      have hsymm_eq : φ.symm (embedDom x) = p := by rw [← hΨp]; exact φ.left_inv hp_src
      have hσx : σ x = mkW S p.2.1 p.1.2 := by simp [σ, hsymm_eq, x]
      let z := eDomCLE x
      have hz_V : z ∈ V_flat := by change eDomCLE.symm (eDomCLE x) ∈ V; simpa using hp_V
      have hσ_flat_z : σ_flat z = mkW S p.2.1 p.1.2 := by simp [σ_flat, z, hσx]
      refine ⟨z, ⟨hz_V, ?_⟩, hσ_flat_z⟩
      simp only [Set.mem_ofPred_eq]
      obtain ⟨dw, hdw_ne, hJ_ker⟩ := (Matrix.exists_mulVec_eq_zero_iff).mpr hp_det
      let u1 := p.1.1
      let lamB1 := p.1.2
      let κ1 := p.2.1
      let B1 : Matrix (SubSc S) (SubSc S) ℂ := minorJacobi X Y S u1 lamB1
      let du : SubS S → ℂ := fun a ↦ dw a.1
      let dv : SubSc S → ℂ := fun b ↦ dw b.1
      have hdw_mk : mkW S du dv = dw := by
        ext e; by_cases he : e ∈ S <;> simp [mkW, du, dv, he]
      have hJ_row : ∀ e : WeightIdx d,
          (∑ j : WeightIdx d,
            MvPolynomial.eval (extZero S u1) (MvPolynomial.pderiv j (gradLossBasePoly X Y e)) *
              dw j) + mkW S κ1 lamB1 e * dw e = 0 := by
        intro e
        have h1 := congrFun hJ_ker e
        simp only [Matrix.mulVec, dotProduct, TauCeti.jacobiMatrixAt_apply, gradLossPoly_def,
          map_add, MvPolynomial.eval_C, MvPolynomial.pderiv_C_mul, MvPolynomial.pderiv_X,
          Pi.single_apply, apply_ite, Pi.zero_apply, weightEquiv_symm_apply, mul_one, mul_zero,
          add_zero] at h1
        have hsplit : (∑ j : WeightIdx d,
            (if e = j then
              MvPolynomial.eval (extZero S u1) (MvPolynomial.pderiv j (gradLossBasePoly X Y e)) +
                mkW S κ1 lamB1 e
            else
              MvPolynomial.eval (extZero S u1) (MvPolynomial.pderiv j (gradLossBasePoly X Y e))) *
              dw j) =
            (∑ j : WeightIdx d,
              MvPolynomial.eval (extZero S u1) (MvPolynomial.pderiv j (gradLossBasePoly X Y e)) *
                dw j) +
            ∑ j : WeightIdx d, (if e = j then mkW S κ1 lamB1 e else 0) * dw j := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          split_ifs <;> ring
        rw [hsplit] at h1
        have hdiag_sum : (∑ j : WeightIdx d,
            (if e = j then mkW S κ1 lamB1 e else 0) * dw j) = mkW S κ1 lamB1 e * dw e := by
          rw [Finset.sum_eq_single e]
          · simp
          · intro j _ hej; simp [Ne.symm hej]
          · intro he; exact (he (Finset.mem_univ e)).elim
        rwa [hdiag_sum] at h1
      have hB1_dw : ∀ b : SubSc S,
          (∑ a : SubS S, gradBaseJacobi X Y (extZero S u1) b.1 a.1 * du a) +
            B1.mulVec dv b = 0 := by
        intro b
        have hb := hJ_row b.1
        rw [sum_eq_sum_subS_add_sum_subSc S, mkW_notMem κ1 lamB1 b] at hb
        simp only [B1, minorJacobi, Matrix.mulVec, dotProduct, Matrix.add_apply,
          Matrix.submatrix_apply, Matrix.diagonal_apply, add_mul]
        rw [Finset.sum_add_distrib]
        have hdiag :
            (∑ b' : SubSc S, (if b = b' then lamB1 b else 0) * dv b') = lamB1 b * dv b := by
          rw [Finset.sum_eq_single b]
          · simp
          · intro b' _ hb'; simp [Ne.symm hb']
          · intro hb'; exact (hb' (Finset.mem_univ b)).elim
        rw [hdiag]
        simp only [gradBaseJacobi, TauCeti.jacobiMatrixAt_apply]
        dsimp only [du, dv]
        linear_combination hb
      have hB1_inj : ∀ v : SubSc S → ℂ, B1.mulVec v = 0 → v = 0 := fun v hv ↦ by
        by_contra hv_ne
        exact hp_minor ((Matrix.exists_mulVec_eq_zero_iff).mp ⟨v, hv_ne, hv⟩)
      let dx : EDom := (du, 0)
      have hdx_ne : dx ≠ 0 := by
        intro hdx0
        have hdu0 : du = 0 := congrArg Prod.fst hdx0
        have hdv0 : dv = 0 := hB1_inj dv (by
          ext b; have hb := hB1_dw b
          simp only [hdu0, Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add] at hb
          exact hb)
        apply hdw_ne
        rw [← hdw_mk, hdu0, hdv0]
        ext e; simp [mkW]
      have hid_on : ∀ y ∈ V, Ψ (φ.symm (embedDom y)) = embedDom y := fun y hy ↦ φ.right_inv hy
      have hid_deriv : fderiv ℂ (fun y : EDom ↦ Ψ (φ.symm (embedDom y))) x =
          fderiv ℂ embedDom x :=
        Filter.EventuallyEq.fderiv_eq (Filter.eventuallyEq_of_mem (hV_open.mem_nhds hp_V) hid_on)
      have hsymm_diff : DifferentiableAt ℂ φ.symm (embedDom x) :=
        (hφ_symm_contDiff.differentiableOn (by simp)).differentiableAt
          (φ.open_target.mem_nhds hp_V)
      have hembed_diff : DifferentiableAt ℂ embedDom x :=
        differentiableAt_id.prodMk (differentiableAt_const _)
      have hchain : fderiv ℂ (fun y : EDom ↦ Ψ (φ.symm (embedDom y))) x =
          (dΨ p).comp (fderiv ℂ (fun y : EDom ↦ φ.symm (embedDom y)) x) := by
        have h1 := fderiv_comp x (hΨ_fderiv (φ.symm (embedDom x))).differentiableAt
          (hsymm_diff.comp x hembed_diff)
        simp only [Function.comp_def] at h1
        rw [hsymm_eq, (hΨ_fderiv p).fderiv] at h1
        exact h1
      let dp_sol := fderiv ℂ (fun y : EDom ↦ φ.symm (embedDom y)) x dx
      have hΨ_dp : dΨ p dp_sol = fderiv ℂ embedDom x dx :=
        DFunLike.congr_fun (hchain.symm.trans hid_deriv) dx
      have hembed_fderiv : fderiv ℂ embedDom x dx = (dx, (0, 0)) := by
        have hemb : HasFDerivAt embedDom
            ((ContinuousLinearMap.id ℂ EDom).prod (0 : EDom →L[ℂ] EDep)) x :=
          (hasFDerivAt_id x).prodMk (hasFDerivAt_const _ x)
        rw [hemb.fderiv]; rfl
      rw [hembed_fderiv] at hΨ_dp
      have hdp_fst : dp_sol.1 = dx := congrArg Prod.fst hΨ_dp
      let dκ := dp_sol.2.1
      let dv' := dp_sol.2.2
      have hwp : wLin p = extZero S u1 := by
        ext e; change mkW S p.1.1 p.2.2 e = mkW S p.1.1 0 e; rw [hp_v]
      have hw_dp : wLin dp_sol = mkW S du dv' := by
        ext j; change mkW S dp_sol.1.1 dp_sol.2.2 j = mkW S dx.1 dp_sol.2.2 j; rw [hdp_fst]
      have hG_zero := congrArg Prod.snd hΨ_dp
      have hGA_zero := congrArg Prod.fst hG_zero
      have hGB_zero := congrArg Prod.snd hG_zero
      have hdv'_eq : dv' = dv := by
        suffices hdiff : B1.mulVec (dv' - dv) = 0 from sub_eq_zero.mp (hB1_inj _ hdiff)
        ext b; dsimp only [Pi.zero_apply]
        have hb : ((dΨ p) dp_sol).2.2 b = 0 := by
          simpa only [Pi.zero_apply] using congrFun hGB_zero b
        dsimp only [EAll, EDom, EDep] at hb
        simp only [dΨ, ContinuousLinearMap.prod_apply] at hb
        rw [ContinuousLinearMap.prod_apply] at hb
        simp only [ContinuousLinearMap.pi_apply, add_apply,
          ContinuousLinearMap.comp_apply, sum_apply,
          smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul] at hb
        change (∑ j : WeightIdx d,
            MvPolynomial.eval (wLin p) (MvPolynomial.pderiv j (gradLossBasePoly X Y b.1)) *
              wLin dp_sol j) + (p.1.2 b * dp_sol.2.2 b + p.2.2 b * dp_sol.1.2 b) = 0 at hb
        rw [hw_dp, hwp, hp_v, Pi.zero_apply, zero_mul, add_zero,
          sum_eq_sum_subS_add_sum_subSc S] at hb
        have hsumA : (∑ a : SubS S,
            MvPolynomial.eval (extZero S u1) (MvPolynomial.pderiv a.1 (gradLossBasePoly X Y b.1)) *
              mkW S du dv' a.1) =
            ∑ a : SubS S, gradBaseJacobi X Y (extZero S u1) b.1 a.1 * du a :=
          Finset.sum_congr rfl fun a _ ↦ by
            simp [gradBaseJacobi, TauCeti.jacobiMatrixAt_apply, mkW_mem]
        have hsumB : (∑ b' : SubSc S,
            MvPolynomial.eval (extZero S u1) (MvPolynomial.pderiv b'.1 (gradLossBasePoly X Y b.1)) *
              mkW S du dv' b'.1) =
            ∑ b' : SubSc S, gradBaseJacobi X Y (extZero S u1) b.1 b'.1 * dv' b' :=
          Finset.sum_congr rfl fun b' _ ↦ by
            simp [gradBaseJacobi, TauCeti.jacobiMatrixAt_apply, mkW_notMem]
        rw [hsumA, hsumB] at hb
        have hb_B1 : (∑ a : SubS S, gradBaseJacobi X Y (extZero S u1) b.1 a.1 * du a) +
            B1.mulVec dv' b = 0 := by
          simp only [B1, minorJacobi, Matrix.mulVec, dotProduct, Matrix.add_apply,
            Matrix.submatrix_apply, Matrix.diagonal_apply, add_mul]
          rw [Finset.sum_add_distrib]
          have hdiag :
              (∑ b' : SubSc S, (if b = b' then lamB1 b else 0) * dv' b') = lamB1 b * dv' b := by
            rw [Finset.sum_eq_single b]
            · simp
            · intro b' _ hb'; simp [Ne.symm hb']
            · intro hb'; exact (hb' (Finset.mem_univ b)).elim
          rw [hdiag]; linear_combination hb
        rw [Matrix.mulVec_sub, Pi.sub_apply]
        linear_combination hb_B1 - hB1_dw b
      have hw_dp_dw : wLin dp_sol = dw := by rw [hw_dp, hdv'_eq, hdw_mk]
      have hdκ_zero : dκ = 0 := by
        ext a; dsimp only [Pi.zero_apply]
        have ha : ((dΨ p) dp_sol).2.1 a = 0 := by
          simpa only [Pi.zero_apply] using congrFun hGA_zero a
        dsimp only [EAll, EDom, EDep] at ha
        simp only [dΨ, ContinuousLinearMap.prod_apply] at ha
        rw [ContinuousLinearMap.prod_apply] at ha
        simp only [ContinuousLinearMap.pi_apply, add_apply,
          ContinuousLinearMap.comp_apply, sum_apply,
          smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul] at ha
        change (∑ j : WeightIdx d,
            MvPolynomial.eval (wLin p) (MvPolynomial.pderiv j (gradLossBasePoly X Y a.1)) *
              wLin dp_sol j) + (p.2.1 a * dp_sol.1.1 a + p.1.1 a * dp_sol.2.1 a) = 0 at ha
        rw [hw_dp_dw, hwp, hdp_fst] at ha
        have ha_dw := hJ_row a.1
        rw [mkW_mem κ1 lamB1 a] at ha_dw
        have hmul0 : u1 a * dκ a = 0 := by linear_combination ha - ha_dw
        exact (mul_eq_zero.mp hmul0).resolve_left (hp_u a)
      have hσ_dx_zero : fderiv ℂ σ x dx = 0 := by
        have hκ_diff : DifferentiableAt ℂ (fun y : EDom ↦ (φ.symm (embedDom y)).2.1) x :=
          differentiableAt_fst.comp _
            (differentiableAt_snd.comp _ (hsymm_diff.comp x hembed_diff))
        have hσ_fderiv : HasFDerivAt σ
            ((mkWLin S).comp
              ((fderiv ℂ (fun y : EDom ↦ (φ.symm (embedDom y)).2.1) x).prod
                (ContinuousLinearMap.snd ℂ (SubS S → ℂ) (SubSc S → ℂ)))) x :=
          (mkWLin S).hasFDerivAt.comp x
            (hκ_diff.hasFDerivAt.prodMk
              (ContinuousLinearMap.snd ℂ (SubS S → ℂ) (SubSc S → ℂ)).hasFDerivAt)
        have h21_has : HasFDerivAt (fun y : EDom ↦ (φ.symm (embedDom y)).2.1)
            ((ContinuousLinearMap.fst ℂ (SubS S → ℂ) (SubSc S → ℂ)).comp
              ((ContinuousLinearMap.snd ℂ EDom EDep).comp
                (fderiv ℂ (fun y : EDom ↦ φ.symm (embedDom y)) x))) x :=
          (ContinuousLinearMap.fst ℂ (SubS S → ℂ) (SubSc S → ℂ)).hasFDerivAt.comp x
            ((ContinuousLinearMap.snd ℂ EDom EDep).hasFDerivAt.comp x
              (hsymm_diff.comp x hembed_diff).hasFDerivAt)
        rw [hσ_fderiv.fderiv, h21_has.fderiv]
        change mkW S dκ dx.2 = 0
        rw [hdκ_zero]; ext e; simp [mkW, dx]
      let dz : WeightIdx d → ℂ := eDomCLE dx
      have hdz_ne : dz ≠ 0 := fun h0 ↦ hdx_ne (eDomCLE.injective (by simpa [dz] using h0))
      have hz_symm : eDomCLE.symm z = x := eDomCLE.symm_apply_apply x
      have hσ_flat_dz : fderiv ℂ σ_flat z dz = 0 := by
        have hcomp_fderiv : fderiv ℂ σ_flat z =
            (fderiv ℂ σ (eDomCLE.symm z)).comp
              (eDomCLE.symm : (WeightIdx d → ℂ) →L[ℂ] EDom) := by
          simpa [σ_flat, ContinuousLinearEquiv.fderiv] using
            fderiv_comp z (hσ_diff _ hz_V) eDomCLE.symm.differentiableAt
        rw [hcomp_fderiv]
        simp only [ContinuousLinearMap.comp_apply, dz, ContinuousLinearEquiv.coe_coe, hz_symm]
        rw [eDomCLE.symm_apply_apply dx]
        exact hσ_dx_zero
      have hJ_dz : (J_flat z).mulVec dz = 0 := by
        rw [← Matrix.toLin'_apply, LinearMap.congr_fun (hJ_lin z) dz]
        exact hσ_flat_dz
      exact (Matrix.exists_mulVec_eq_zero_iff).mp ⟨dz, hdz_ne, hJ_dz⟩
    exact ⟨W, hW_open, hp₀_W,
      MeasureTheory.measure_mono_null hsub_crit (addHaar_image_det_eq_zero hσ_flat_fderiv)⟩
  choose W hW_open hp₀_W hW_null using hlocal_null
  obtain ⟨T, hT_count, hT_cov⟩ := TopologicalSpace.isOpen_iUnion_countable W hW_open
  have himg_sub : (fun p : EAll ↦ mkW S p.2.1 p.1.2) '' Ω ⊆
      ⋃ p₀ ∈ T, (fun p : EAll ↦ mkW S p.2.1 p.1.2) '' (Ω ∩ W p₀) := by
    rintro _ ⟨p, hp, rfl⟩
    have hp_union : p ∈ ⋃ p₀ : Ω, W p₀ := Set.mem_iUnion.mpr ⟨⟨p, hp⟩, hp₀_W ⟨p, hp⟩⟩
    rw [← hT_cov] at hp_union
    simp only [Set.mem_iUnion, Set.mem_image] at hp_union ⊢
    obtain ⟨p₀, hp₀T, hpW⟩ := hp_union
    exact ⟨p₀, hp₀T, p, ⟨hp, hpW⟩, rfl⟩
  exact MeasureTheory.measure_mono_null hΩ_img
    (MeasureTheory.measure_mono_null himg_sub
      ((MeasureTheory.measure_biUnion_null_iff hT_count).mpr fun p₀ _ ↦ hW_null p₀))

/-- The bad regularization parameter locus `badLambdaSet X Y` has additive Haar measure zero on
`WeightIdx d → ℂ`. -/
theorem addHaar_badLambdaSet_eq_zero {H m : ℕ} {d : Fin (H + 2) → ℕ}
    (X : Matrix (Fin (d 0)) (Fin m) ℂ) (Y : Matrix (Fin (d (Fin.last (H + 1)))) (Fin m) ℂ) :
    (MeasureTheory.Measure.addHaar : MeasureTheory.Measure (WeightIdx d → ℂ))
      (badLambdaSet X Y) = 0 := by
  classical
  have hunion : badLambdaSet X Y ⊆ ⋃ S : Finset (WeightIdx d), badLambdaSetOfSupport X Y S := by
    rintro lam ⟨w, hw, hdet⟩
    rw [Set.mem_iUnion]
    refine ⟨Finset.univ.filter (fun e ↦ w e ≠ 0), w, fun e he ↦ (Finset.mem_filter.mp he).2,
      fun e he ↦ by by_contra hw0; exact he (Finset.mem_filter.mpr ⟨Finset.mem_univ e, hw0⟩),
      hw, hdet⟩
  exact MeasureTheory.measure_mono_null hunion
    (MeasureTheory.measure_iUnion_null fun S ↦
      MeasureTheory.measure_mono_null (badLambdaSetOfSupport_subset_union X Y S)
        (MeasureTheory.measure_union_null
          (addHaar_badLambdaSetDegenerateMinor_eq_zero X Y S)
          (addHaar_badLambdaSetInvertibleMinor_eq_zero X Y S)))
end SupportStrataNullity
section MainTheorems

/-- **`[MCTH22]` Theorems 1–2 (Generic nondegeneracy over `ℂ`)**: for any deep linear network
architecture `(H, d)` and data matrices `(X, Y)`, there exists a nonzero complex polynomial `Q` in
the regularization entries `Λ` such that whenever `Q(Λ) ≠ 0`, every complex critical point of
`gradLossPoly X Y Λ` is nondegenerate (invertible Jacobian). -/
theorem exists_poly_ne_zero_isNondegenerateCriticalSystem {H m : ℕ} {d : Fin (H + 2) → ℕ}
    (X : Matrix (Fin (d 0)) (Fin m) ℂ) (Y : Matrix (Fin (d (Fin.last (H + 1)))) (Fin m) ℂ) :
    ∃ Q : MvPolynomial (WeightIdx d) ℂ, Q ≠ 0 ∧
      ∀ Λ : WeightTuple ℂ H d, MvPolynomial.eval (weightEquiv Λ) Q ≠ 0 →
        isNondegenerateCriticalSystem X Y Λ := by
  obtain ⟨Q, hQ, hsub⟩ := exists_poly_ne_zero_subset_compl_of_isConstructible_of_addHaar_eq_zero
    (isConstructible_badLambdaSet X Y) (addHaar_badLambdaSet_eq_zero X Y)
  exact ⟨Q, hQ, fun Λ hΛ ↦ isNondegenerateCriticalSystem_of_notMem_badLambdaSet (hsub _ hΛ)⟩

/-- **`[MCTH22]` Theorems 1–2 (Generic nondegeneracy for real regularization matrices)**: for any
real data matrices `(X, Y)`, there exists a nonzero real polynomial `QR` in the regularization
entries `Λ` such that for every real regularization tuple `Λ` with `QR(Λ) ≠ 0`, the complexified
gradient system `gradLossPoly X_ℂ Y_ℂ Λ_ℂ` is nondegenerate at all complex critical points. -/
theorem exists_real_poly_ne_zero_isNondegenerateCriticalSystem {H m : ℕ} {d : Fin (H + 2) → ℕ}
    (X : Matrix (Fin (d 0)) (Fin m) ℝ) (Y : Matrix (Fin (d (Fin.last (H + 1)))) (Fin m) ℝ) :
    ∃ QR : MvPolynomial (WeightIdx d) ℝ, QR ≠ 0 ∧
      ∀ Λ : WeightTuple ℝ H d, MvPolynomial.eval (weightEquiv Λ) QR ≠ 0 →
        isNondegenerateCriticalSystem (X.map Complex.ofReal) (Y.map Complex.ofReal)
          (fun i ↦ (Λ i).map Complex.ofReal) := by
  obtain ⟨QR, hQR, hsub⟩ :=
    exists_real_poly_ne_zero_subset_compl_of_isConstructible_of_addHaar_eq_zero
      (isConstructible_badLambdaSet (X.map Complex.ofReal) (Y.map Complex.ofReal))
      (addHaar_badLambdaSet_eq_zero (X.map Complex.ofReal) (Y.map Complex.ofReal))
  refine ⟨QR, hQR, fun Λ hΛ ↦ isNondegenerateCriticalSystem_of_notMem_badLambdaSet ?_⟩
  have hcomp : Complex.ofReal ∘ weightEquiv Λ = weightEquiv (fun i ↦ (Λ i).map Complex.ofReal) := by
    ext e; rfl
  rw [← hcomp]; exact hsub _ hΛ

private lemma eval_pderiv_rename_equiv {K σ τ : Type*} [CommRing K]
    (e : σ ≃ τ) (p : MvPolynomial τ K) (x : σ → K) (k : σ) :
    MvPolynomial.eval x (MvPolynomial.pderiv k (MvPolynomial.rename e.symm p)) =
      MvPolynomial.eval (x ∘ e.symm) (MvPolynomial.pderiv (e k) p) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q ihp ihq => simp [map_add, ihp, ihq]
  | mul_X p i ihp =>
    simp only [map_mul, MvPolynomial.rename_X, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X,
      map_add, MvPolynomial.eval_rename, MvPolynomial.eval_X, ihp, Function.comp_apply]
    congr 2
    by_cases hki : k = e.symm i
    · subst hki; simp
    · have hne : e k ≠ i := fun h ↦ hki (by simp [← h])
      simp [hki, hne]

/-- **Proposition 1 (`prop:Bezout`, `[MCTH22]` Proposition 3)**: whenever the gradient polynomial
system `gradLossPoly X Y Λ` over an algebraically closed field `K` is nondegenerate at all critical
points, `criticalPointSet X Y Λ` is finite and has at most
`(2 * H + 1) ^ Fintype.card (WeightIdx d)` points. -/
theorem finite_and_ncard_criticalPointSet_le_bezout {K : Type*} [Field K] [IsAlgClosed K]
    {H m : ℕ} {d : Fin (H + 2) → ℕ}
    (X : Matrix (Fin (d 0)) (Fin m) K) (Y : Matrix (Fin (d (Fin.last (H + 1)))) (Fin m) K)
    (Λ : WeightTuple K H d) (hnondeg : isNondegenerateCriticalSystem X Y Λ) :
    (criticalPointSet X Y Λ).Finite ∧
      (criticalPointSet X Y Λ).ncard ≤ (2 * H + 1) ^ Fintype.card (WeightIdx d) := by
  classical
  let M := Fintype.card (WeightIdx d)
  let eFin : Fin M ≃ WeightIdx d := (Fintype.equivFin (WeightIdx d)).symm
  let g : Fin M → MvPolynomial (Fin M) K := fun j ↦
    MvPolynomial.rename eFin.symm (gradLossPoly X Y Λ (eFin j))
  have hdeg : ∀ j : Fin M, (g j).totalDegree ≤ 2 * H + 1 := fun j ↦
    (MvPolynomial.totalDegree_rename_le eFin.symm _).trans
      (totalDegree_gradLossPoly_le X Y Λ (eFin j))
  have hnondeg_fin : ∀ x : Fin M → K, MvPolynomial.eval x (1 : MvPolynomial (Fin M) K) ≠ 0 →
      (∀ j : Fin M, MvPolynomial.eval x (g j) = 0) → (TauCeti.jacobiMatrixAt g x).det ≠ 0 := by
    intro x _ hx
    have hx_crit : x ∘ eFin.symm ∈ criticalPointSet X Y Λ := fun e ↦ by
      simpa [g, MvPolynomial.eval_rename] using hx (eFin.symm e)
    have hjac : TauCeti.jacobiMatrixAt g x =
        (TauCeti.jacobiMatrixAt (gradLossPoly X Y Λ) (x ∘ eFin.symm)).submatrix eFin eFin := by
      ext j k
      simp only [g, TauCeti.jacobiMatrixAt_apply, Matrix.submatrix_apply]
      exact eval_pderiv_rename_equiv eFin (gradLossPoly X Y Λ (eFin j)) x k
    rw [hjac, Matrix.det_submatrix_equiv_self]
    exact hnondeg (x ∘ eFin.symm) hx_crit
  obtain ⟨hfin0, hcard0⟩ := finite_and_ncard_zeroLocus_le_pow_of_det_ne_zero
    (1 : MvPolynomial (Fin M) K) g (2 * H + 1) hdeg hnondeg_fin
  let φ : (WeightIdx d → K) → (Fin M → K) := fun w ↦ w ∘ eFin
  have hφ_inj : Function.Injective φ := fun _ _ h ↦
    funext fun e ↦ by simpa [φ] using congrFun h (eFin.symm e)
  have himg : φ '' criticalPointSet X Y Λ =
      {x : Fin M → K | MvPolynomial.eval x (1 : MvPolynomial (Fin M) K) ≠ 0 ∧
        ∀ j : Fin M, MvPolynomial.eval x (g j) = 0} := by
    ext x
    simp only [Set.mem_image, mem_criticalPointSet_iff, Set.mem_ofPred_eq, map_one,
      ne_eq, one_ne_zero, not_false_eq_true, true_and, g, MvPolynomial.eval_rename, φ]
    refine ⟨fun ⟨w, hw, hwx⟩ j ↦ ?_, fun hx ↦ ⟨x ∘ eFin.symm, fun e ↦ ?_, by ext j; simp⟩⟩
    · have hweq : (w ∘ eFin) ∘ eFin.symm = w := by ext e; simp
      rw [← hwx, hweq]; exact hw (eFin j)
    · have hxeq : (x ∘ eFin.symm) ∘ eFin = x := by ext j; simp
      simpa [hxeq] using hx (eFin.symm e)
  refine ⟨(himg.symm ▸ hfin0).of_finite_image hφ_inj.injOn, ?_⟩
  rw [← Set.ncard_image_of_injective (criticalPointSet X Y Λ) hφ_inj, himg]; exact hcard0

/-- Combined generic nondegeneracy and classical Bézout bound over `ℂ`: outside the zero locus of a
nonzero polynomial `Q`, the regularized loss has finitely many complex critical points and at most
`(2 * H + 1) ^ Fintype.card (WeightIdx d)` of them. -/
theorem exists_poly_ne_zero_ncard_criticalPointSet_le_bezout {H m : ℕ} {d : Fin (H + 2) → ℕ}
    (X : Matrix (Fin (d 0)) (Fin m) ℂ) (Y : Matrix (Fin (d (Fin.last (H + 1)))) (Fin m) ℂ) :
    ∃ Q : MvPolynomial (WeightIdx d) ℂ, Q ≠ 0 ∧
      ∀ Λ : WeightTuple ℂ H d, MvPolynomial.eval (weightEquiv Λ) Q ≠ 0 →
        (criticalPointSet X Y Λ).Finite ∧
          (criticalPointSet X Y Λ).ncard ≤ (2 * H + 1) ^ Fintype.card (WeightIdx d) := by
  obtain ⟨Q, hQ, hnondeg⟩ := exists_poly_ne_zero_isNondegenerateCriticalSystem X Y
  exact ⟨Q, hQ, fun Λ hΛ ↦ finite_and_ncard_criticalPointSet_le_bezout X Y Λ (hnondeg Λ hΛ)⟩

/-- Combined generic nondegeneracy and classical Bézout bound for real regularization matrices:
outside the zero locus of a nonzero real polynomial `QR`, the complexified regularized loss has
finitely many complex critical points and at most `(2 * H + 1) ^ Fintype.card (WeightIdx d)` of
them. -/
theorem exists_real_poly_ne_zero_ncard_criticalPointSet_le_bezout {H m : ℕ} {d : Fin (H + 2) → ℕ}
    (X : Matrix (Fin (d 0)) (Fin m) ℝ) (Y : Matrix (Fin (d (Fin.last (H + 1)))) (Fin m) ℝ) :
    ∃ QR : MvPolynomial (WeightIdx d) ℝ, QR ≠ 0 ∧
      ∀ Λ : WeightTuple ℝ H d, MvPolynomial.eval (weightEquiv Λ) QR ≠ 0 →
        (criticalPointSet (X.map Complex.ofReal) (Y.map Complex.ofReal)
          (fun i ↦ (Λ i).map Complex.ofReal)).Finite ∧
        (criticalPointSet (X.map Complex.ofReal) (Y.map Complex.ofReal)
          (fun i ↦ (Λ i).map Complex.ofReal)).ncard ≤
            (2 * H + 1) ^ Fintype.card (WeightIdx d) := by
  obtain ⟨QR, hQR, hnondeg⟩ := exists_real_poly_ne_zero_isNondegenerateCriticalSystem X Y
  exact ⟨QR, hQR, fun Λ hΛ ↦ finite_and_ncard_criticalPointSet_le_bezout _ _ _ (hnondeg Λ hΛ)⟩
end MainTheorems
end Papers.arxiv_2301_12651
