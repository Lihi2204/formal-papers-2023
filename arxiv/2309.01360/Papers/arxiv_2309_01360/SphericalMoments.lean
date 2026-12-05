module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frank Qiu, "Random Projections of Sparse
   Adjacency Matrices", arXiv:2309.01360, https://arxiv.org/abs/2309.01360. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_01360.Defs
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic

import Mathlib.MeasureTheory.Function.LpSeminorm.ChebyshevMarkov
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Real
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.Probability.Distributions.Uniform.Sphere.Moments

/-!
# Spherical dot-product moments, exact query variances, and first-order scaling

This module formalizes the sound probabilistic results from `arXiv:2309.01360`:

* **Lemma A.1 (`Lemma:DPMoments`, `main.tex:267-269`)**: the dot product `X = ⟨U, V⟩` of two
  independent uniformly distributed unit vectors on `𝕊^{d-1}` satisfies `𝔼[X] = 0` and
  `𝔼[X²] = 1 / d`.
* **Exact first-order edge-query moments and variance (`main.tex:295-301, 308`)**: for any
  oriented directed graph `E` (no self-loops and no 2-cycles), true edge queries satisfy
  `𝔼[T] = 1` and `𝔼[(T - 1)²] = m / d + (k - m) / d²`, and false queries on non-adjacent
  distinct pairs satisfy `𝔼[F] = 0` and `𝔼[F²] = q / d + (k + 1 - q) / d²`.
* **Property 1 (`Prop:FirstOrderScaling`, `main.tex:138-140`)**: combining the exact variance
  formulas with Chebyshev's inequality yields an unconditional first-order scaling theorem:
  when maximum total degree is `O(√k)` and `d = Ω(√k)`, both true and false first-order edge
  queries concentrate around `1` and `0` respectively.
* **Exact Frobenius inner-product expectation (`main.tex:408`)**: for loopless graphs with no
  opposite edges, `𝔼[⟨π_V(A_G), π_V(A_H)⟩_F] = ⟨A_G, A_H⟩_F = |E_G ∩ E_H|`.
* **Exact second-order 2-edge path bias (`main.tex:345-349`)**: even for a simple 2-edge directed
  path `0 → 1 → 2` with zero nuisance edges, `𝔼[p_0ᵀ π_V(A)² p_2] = 1 + 1 / d² ≠ 1`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Metric
open scoped BigOperators ENNReal InnerProductSpace Matrix.Norms.Frobenius

namespace Papers.arxiv_2309_01360

private lemma inner_self_sphere_eq_one {d : ℕ} (x : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    ⟪(x : EuclideanSpace ℝ (Fin d)), (x : EuclideanSpace ℝ (Fin d))⟫_ℝ = 1 := by
  rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp x.2, one_pow]

section LemmaDPMoments

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Mean of the inner product of two independent uniform spherical vectors (`Lemma:DPMoments`,
`main.tex:267-269`): `𝔼[⟨u, v⟩] = 0` on any finite-dimensional real inner product space `E`. -/
theorem integral_inner_prod_uniformSphereMeasure :
    ∫ p : sphere (0 : E) 1 × sphere (0 : E) 1, ⟪(p.1 : E), (p.2 : E)⟫_ℝ
      ∂((TauCeti.Probability.uniformSphereMeasure E).prod
        (TauCeti.Probability.uniformSphereMeasure E)) = 0 := by
  have hint : Integrable (fun p : sphere (0 : E) 1 × sphere (0 : E) 1 ↦ ⟪(p.1 : E), (p.2 : E)⟫_ℝ)
      ((TauCeti.Probability.uniformSphereMeasure E).prod
        (TauCeti.Probability.uniformSphereMeasure E)) :=
    (by fun_prop : Continuous _).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [integral_prod _ hint]
  refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun u ↦ ?_)
  change ∫ y : sphere (0 : E) 1, ⟪(u : E), (y : E)⟫_ℝ
      ∂TauCeti.Probability.uniformSphereMeasure E = 0
  rw [integral_inner ((TauCeti.Probability.memLp_coe_uniformSphereMeasure 1).integrable le_rfl),
    TauCeti.Probability.integral_coe_uniformSphereMeasure, inner_zero_right]

/-- Second moment of the inner product of two independent uniform spherical vectors
(`Lemma:DPMoments`, `main.tex:267-269`): `𝔼[⟨u, v⟩²] = 1 / dim(E)` on any nontrivial
finite-dimensional real inner product space `E`. -/
theorem integral_inner_sq_prod_uniformSphereMeasure [Nontrivial E] :
    ∫ p : sphere (0 : E) 1 × sphere (0 : E) 1, ⟪(p.1 : E), (p.2 : E)⟫_ℝ ^ 2
      ∂((TauCeti.Probability.uniformSphereMeasure E).prod
        (TauCeti.Probability.uniformSphereMeasure E)) =
      1 / (Module.finrank ℝ E : ℝ) := by
  have hint : Integrable
      (fun p : sphere (0 : E) 1 × sphere (0 : E) 1 ↦ ⟪(p.1 : E), (p.2 : E)⟫_ℝ ^ 2)
      ((TauCeti.Probability.uniformSphereMeasure E).prod
        (TauCeti.Probability.uniformSphereMeasure E)) :=
    (by fun_prop : Continuous _).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [integral_prod _ hint]
  have hinner : ∀ u : sphere (0 : E) 1,
      ∫ v : sphere (0 : E) 1, ⟪(u : E), (v : E)⟫_ℝ ^ 2
        ∂TauCeti.Probability.uniformSphereMeasure E = 1 / (Module.finrank ℝ E : ℝ) := by
    intro u
    simp_rw [sq]
    rw [TauCeti.Probability.integral_inner_mul_inner_uniformSphereMeasure,
      real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp u.2, one_pow]
  simp_rw [hinner]
  rw [integral_const, probReal_univ, one_smul]

/-- **Lemma A.1 (`Lemma:DPMoments`, `main.tex:267-269`), general random-variable form**:
if `U` and `V` are independent and uniformly distributed on the unit sphere of a nontrivial
finite-dimensional real inner product space `E`, then `𝔼[⟨U, V⟩] = 0` and
`𝔼[⟨U, V⟩²] = 1 / dim(E)`. -/
theorem lemma_dp_moments_hasLaw [Nontrivial E] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U V : Ω → sphere (0 : E) 1}
    (hU : HasLaw U (TauCeti.Probability.uniformSphereMeasure E) P)
    (hV : HasLaw V (TauCeti.Probability.uniformSphereMeasure E) P)
    (hind : IndepFun U V P) :
    (∫ ω, ⟪(U ω : E), (V ω : E)⟫_ℝ ∂P = 0) ∧
      (∫ ω, ⟪(U ω : E), (V ω : E)⟫_ℝ ^ 2 ∂P = 1 / (Module.finrank ℝ E : ℝ)) := by
  have : IsProbabilityMeasure P := hU.isProbabilityMeasure
  have hpair : HasLaw (fun ω ↦ (U ω, V ω))
      ((TauCeti.Probability.uniformSphereMeasure E).prod
        (TauCeti.Probability.uniformSphereMeasure E)) P :=
    (indepFun_iff_hasLaw_prodMk_prod hU hV).mp hind
  constructor
  · have hcomp := hpair.integral_comp
      (f := fun p : sphere (0 : E) 1 × sphere (0 : E) 1 ↦ ⟪(p.1 : E), (p.2 : E)⟫_ℝ) (by fun_prop)
    simpa only [Function.comp_def] using hcomp.trans integral_inner_prod_uniformSphereMeasure
  · have hcomp := hpair.integral_comp
      (f := fun p : sphere (0 : E) 1 × sphere (0 : E) 1 ↦ ⟪(p.1 : E), (p.2 : E)⟫_ℝ ^ 2)
      (by fun_prop)
    simpa only [Function.comp_def] using hcomp.trans integral_inner_sq_prod_uniformSphereMeasure

/-- **Lemma A.1 (`Lemma:DPMoments`, `main.tex:267-269`) on `𝕊^{d-1} ⊂ ℝ^d`**:
for `d ≥ 1` and two vectors sampled uniformly and independently from `𝕊^{d-1}`, their dot product
`X` satisfies `𝔼[X] = 0` and `𝔼[X²] = 1 / d`. -/
theorem lemma_dp_moments (d : ℕ) [NeZero d] :
    (∫ p : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      ⟪(p.1 : EuclideanSpace ℝ (Fin d)), (p.2 : EuclideanSpace ℝ (Fin d))⟫_ℝ
      ∂((TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).prod
        (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d)))) = 0) ∧
    (∫ p : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      ⟪(p.1 : EuclideanSpace ℝ (Fin d)), (p.2 : EuclideanSpace ℝ (Fin d))⟫_ℝ ^ 2
      ∂((TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).prod
        (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d)))) =
      1 / (d : ℝ)) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    Module.nontrivial_of_finrank_pos (by
      rw [finrank_euclideanSpace_fin]
      exact Nat.pos_of_ne_zero (NeZero.ne d))
  refine ⟨integral_inner_prod_uniformSphereMeasure, ?_⟩
  rw [integral_inner_sq_prod_uniformSphereMeasure, finrank_euclideanSpace_fin]

end LemmaDPMoments

section SampleMomentHelpers

variable {V : Type*} [Fintype V]

private lemma integrable_of_continuous_sphereSample {d : ℕ} [NeZero d]
    {f : (V → sphere (0 : EuclideanSpace ℝ (Fin d)) 1) → ℝ} (hf : Continuous f) :
    Integrable f (sphereSampleMeasure V d) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma integral_neg_uniformSphere_eq_zero {d : ℕ}
    {g : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ}
    (hg : Continuous g) (hodd : ∀ x, g (-x) = -g x) :
    ∫ x, g x ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) = 0 := by
  let μ := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))
  have hneg : μ.map (fun x : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦ -x) = μ :=
    (LinearIsometryEquiv.neg ℝ).map_uniformSphereMeasure
  have heq : ∫ x, g x ∂μ = ∫ x, g (-x) ∂μ := by
    conv_lhs => rw [← hneg]
    exact integral_map measurable_neg.aemeasurable hg.aestronglyMeasurable
  have hneg_eq : ∫ x, g (-x) ∂μ = -(∫ x, g x ∂μ) := by
    simp_rw [hodd]
    exact integral_neg g
  linarith

/-- Sign-flip vanishing on `sphereSampleMeasure`: if negating the single coordinate `w` flips the
sign of a continuous function `f`, then `∫ P, f P ∂(sphereSampleMeasure V d) = 0`. -/
private lemma integral_eq_zero_of_flipAt_neg [DecidableEq V] {d : ℕ} [NeZero d]
    {f : (V → sphere (0 : EuclideanSpace ℝ (Fin d)) 1) → ℝ} (hf : Continuous f) (w : V)
    (hodd : ∀ P x, f (Function.update P w (-x)) = -f (Function.update P w x)) :
    ∫ P, f P ∂sphereSampleMeasure V d = 0 := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    Module.nontrivial_of_finrank_pos (by
      rw [finrank_euclideanSpace_fin]
      exact Nat.pos_of_ne_zero (NeZero.ne d))
  rw [sphereSampleMeasure_eq_pi, ← TauCeti.integral_integral_update_pi _ w
    (sphereSampleMeasure_eq_pi V d ▸ integrable_of_continuous_sphereSample hf)]
  refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun P ↦ ?_)
  refine integral_neg_uniformSphere_eq_zero ?_ (fun x ↦ hodd P x)
  exact hf.comp (continuous_const.update w continuous_id)

private lemma integral_inner_sq_sphereSample {d : ℕ} [NeZero d] {u v : V} (huv : u ≠ v) :
    ∫ P, ⟪(P u : EuclideanSpace ℝ (Fin d)), (P v : EuclideanSpace ℝ (Fin d))⟫_ℝ ^ 2
      ∂sphereSampleMeasure V d = 1 / (d : ℝ) := by
  classical
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    Module.nontrivial_of_finrank_pos (by
      rw [finrank_euclideanSpace_fin]
      exact Nat.pos_of_ne_zero (NeZero.ne d))
  have hf : Continuous (fun P : V → sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
      ⟪(P u : EuclideanSpace ℝ (Fin d)), (P v : EuclideanSpace ℝ (Fin d))⟫_ℝ ^ 2) := by
    fun_prop
  rw [sphereSampleMeasure_eq_pi, ← TauCeti.integral_integral_update_pi _ v
    (sphereSampleMeasure_eq_pi V d ▸ integrable_of_continuous_sphereSample hf)]
  have hinner (P : V → sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
      ∫ y : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        ⟪(Function.update P v y u : EuclideanSpace ℝ (Fin d)),
          (Function.update P v y v : EuclideanSpace ℝ (Fin d))⟫_ℝ ^ 2
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) = 1 / (d : ℝ) := by
    simp only [Function.update_of_ne huv, Function.update_self, sq]
    rw [TauCeti.Probability.integral_inner_mul_inner_uniformSphereMeasure,
      real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp (P u).2, one_pow,
      finrank_euclideanSpace_fin]
  simp_rw [hinner]
  rw [integral_const, probReal_univ, one_smul]

private lemma integral_inner_mul_inner_of_ne {d : ℕ} [NeZero d] {a b c e : V}
    (h : (a = b ∧ c = e) ∨ (a = c ∧ b = e) ∨ (a = e ∧ b = c) → False) :
    ∫ P,
      ⟪(P a : EuclideanSpace ℝ (Fin d)), (P b : EuclideanSpace ℝ (Fin d))⟫_ℝ *
        ⟪(P c : EuclideanSpace ℝ (Fin d)), (P e : EuclideanSpace ℝ (Fin d))⟫_ℝ
      ∂sphereSampleMeasure V d = 0 := by
  classical
  have hcont : Continuous (fun P : V → sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
      ⟪(P a : EuclideanSpace ℝ (Fin d)), (P b : EuclideanSpace ℝ (Fin d))⟫_ℝ *
        ⟪(P c : EuclideanSpace ℝ (Fin d)), (P e : EuclideanSpace ℝ (Fin d))⟫_ℝ) := by
    fun_prop
  by_cases hab : a = b
  · subst hab
    have hce : c ≠ e := fun hce ↦ h (Or.inl ⟨rfl, hce⟩)
    by_cases hac : a = c
    · subst hac
      refine integral_eq_zero_of_flipAt_neg hcont e fun P x ↦ ?_
      simp [Function.update_of_ne hce, inner_neg_right]
    · refine integral_eq_zero_of_flipAt_neg hcont c fun P x ↦ ?_
      simp [Function.update_of_ne hac, Function.update_of_ne hce.symm, inner_neg_left]
  · by_cases hac : a = c
    · subst hac
      have hbe : b ≠ e := fun hbe ↦ h (Or.inr (Or.inl ⟨rfl, hbe⟩))
      refine integral_eq_zero_of_flipAt_neg hcont b fun P x ↦ ?_
      simp [Function.update_of_ne hab, Function.update_of_ne hbe.symm, inner_neg_right]
    · by_cases hae : a = e
      · subst hae
        have hbc : b ≠ c := fun hbc ↦ h (Or.inr (Or.inr ⟨rfl, hbc⟩))
        refine integral_eq_zero_of_flipAt_neg hcont b fun P x ↦ ?_
        simp [Function.update_of_ne hab, Function.update_of_ne hbc.symm, inner_neg_right]
      · refine integral_eq_zero_of_flipAt_neg hcont a fun P x ↦ ?_
        simp [Function.update_of_ne (Ne.symm hab), Function.update_of_ne (Ne.symm hac),
          Function.update_of_ne (Ne.symm hae), inner_neg_left]

private lemma integral_inner_sq_mul_inner_sq_sphereSample {d : ℕ} [NeZero d]
    {u v i j : V} (hiu : i ≠ u) (hjv : j ≠ v) (hij : i ≠ j)
    (hnotopp : ¬(i = v ∧ j = u)) :
    ∫ P,
      (⟪(P u : EuclideanSpace ℝ (Fin d)), (P i : EuclideanSpace ℝ (Fin d))⟫_ℝ *
        ⟪(P v : EuclideanSpace ℝ (Fin d)), (P j : EuclideanSpace ℝ (Fin d))⟫_ℝ) ^ 2
      ∂sphereSampleMeasure V d = 1 / (d : ℝ) ^ 2 := by
  classical
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    Module.nontrivial_of_finrank_pos (by
      rw [finrank_euclideanSpace_fin]
      exact Nat.pos_of_ne_zero (NeZero.ne d))
  have hf : Continuous (fun P : V → sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
      (⟪(P u : EuclideanSpace ℝ (Fin d)), (P i : EuclideanSpace ℝ (Fin d))⟫_ℝ *
        ⟪(P v : EuclideanSpace ℝ (Fin d)), (P j : EuclideanSpace ℝ (Fin d))⟫_ℝ) ^ 2) := by
    fun_prop
  by_cases hiv : i = v
  · have hju : j ≠ u := fun hju ↦ hnotopp ⟨hiv, hju⟩
    rw [sphereSampleMeasure_eq_pi, ← TauCeti.integral_integral_update_pi _ j
      (sphereSampleMeasure_eq_pi V d ▸ integrable_of_continuous_sphereSample hf)]
    have hinner (P : V → sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
        ∫ y : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
          (⟪(Function.update P j y u : EuclideanSpace ℝ (Fin d)),
              (Function.update P j y i : EuclideanSpace ℝ (Fin d))⟫_ℝ *
            ⟪(Function.update P j y v : EuclideanSpace ℝ (Fin d)),
              (Function.update P j y j : EuclideanSpace ℝ (Fin d))⟫_ℝ) ^ 2
          ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) =
          ⟪(P u : EuclideanSpace ℝ (Fin d)), (P i : EuclideanSpace ℝ (Fin d))⟫_ℝ ^ 2 *
            (1 / (d : ℝ)) := by
      simp only [Function.update_of_ne hju.symm, Function.update_of_ne hij,
        Function.update_of_ne hjv.symm, Function.update_self, mul_pow]
      rw [integral_const_mul]
      congr 1
      simp_rw [sq]
      rw [TauCeti.Probability.integral_inner_mul_inner_uniformSphereMeasure,
        real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp (P v).2, one_pow,
        finrank_euclideanSpace_fin]
    simp_rw [hinner]
    rw [integral_mul_const, ← sphereSampleMeasure_eq_pi, integral_inner_sq_sphereSample hiu.symm]
    ring
  · rw [sphereSampleMeasure_eq_pi, ← TauCeti.integral_integral_update_pi _ i
      (sphereSampleMeasure_eq_pi V d ▸ integrable_of_continuous_sphereSample hf)]
    have hinner (P : V → sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
        ∫ y : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
          (⟪(Function.update P i y u : EuclideanSpace ℝ (Fin d)),
              (Function.update P i y i : EuclideanSpace ℝ (Fin d))⟫_ℝ *
            ⟪(Function.update P i y v : EuclideanSpace ℝ (Fin d)),
              (Function.update P i y j : EuclideanSpace ℝ (Fin d))⟫_ℝ) ^ 2
          ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) =
          (1 / (d : ℝ)) *
            ⟪(P v : EuclideanSpace ℝ (Fin d)), (P j : EuclideanSpace ℝ (Fin d))⟫_ℝ ^ 2 := by
      simp only [Function.update_of_ne hiu.symm, Function.update_self,
        Function.update_of_ne (Ne.symm hiv), Function.update_of_ne hij.symm, mul_pow]
      rw [integral_mul_const]
      congr 1
      simp_rw [sq]
      rw [TauCeti.Probability.integral_inner_mul_inner_uniformSphereMeasure,
        real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp (P u).2, one_pow,
        finrank_euclideanSpace_fin]
    simp_rw [hinner]
    rw [integral_const_mul, ← sphereSampleMeasure_eq_pi, integral_inner_sq_sphereSample hjv.symm]
    ring

/-- Cross-term vanishing for two distinct edges `e₁ ≠ e₂` of an oriented graph in a first-order
edge query at `(u, v)`. -/
private lemma integral_cross_edgeQuery_eq_zero {d : ℕ} [NeZero d] {u v : V}
    {e₁ e₂ : V × V} (hloop1 : e₁.1 ≠ e₁.2)
    (hne : e₁ ≠ e₂) (hnopp : e₁.1 ≠ e₂.2 ∨ e₁.2 ≠ e₂.1) :
    ∫ P,
      (⟪(P u : EuclideanSpace ℝ (Fin d)), (P e₁.1 : EuclideanSpace ℝ (Fin d))⟫_ℝ *
        ⟪(P v : EuclideanSpace ℝ (Fin d)), (P e₁.2 : EuclideanSpace ℝ (Fin d))⟫_ℝ) *
      (⟪(P u : EuclideanSpace ℝ (Fin d)), (P e₂.1 : EuclideanSpace ℝ (Fin d))⟫_ℝ *
        ⟪(P v : EuclideanSpace ℝ (Fin d)), (P e₂.2 : EuclideanSpace ℝ (Fin d))⟫_ℝ)
      ∂sphereSampleMeasure V d = 0 := by
  classical
  have hcont : Continuous (fun P : V → sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
      (⟪(P u : EuclideanSpace ℝ (Fin d)), (P e₁.1 : EuclideanSpace ℝ (Fin d))⟫_ℝ *
        ⟪(P v : EuclideanSpace ℝ (Fin d)), (P e₁.2 : EuclideanSpace ℝ (Fin d))⟫_ℝ) *
      (⟪(P u : EuclideanSpace ℝ (Fin d)), (P e₂.1 : EuclideanSpace ℝ (Fin d))⟫_ℝ *
        ⟪(P v : EuclideanSpace ℝ (Fin d)), (P e₂.2 : EuclideanSpace ℝ (Fin d))⟫_ℝ)) := by
    fun_prop
  -- Helper: flipping `w` flips the sign whenever `w` occurs once in `{e₁.1, e₁.2, e₂.1, e₂.2}`.
  have flip_one (w : V)
      (h1 : (w = e₁.1 ∧ w ≠ e₁.2 ∧ w ≠ e₂.1 ∧ w ≠ e₂.2) ∨
            (w ≠ e₁.1 ∧ w = e₁.2 ∧ w ≠ e₂.1 ∧ w ≠ e₂.2) ∨
            (w ≠ e₁.1 ∧ w ≠ e₁.2 ∧ w = e₂.1 ∧ w ≠ e₂.2) ∨
            (w ≠ e₁.1 ∧ w ≠ e₁.2 ∧ w ≠ e₂.1 ∧ w = e₂.2)) :
      ∫ P,
        (⟪(P u : EuclideanSpace ℝ (Fin d)), (P e₁.1 : EuclideanSpace ℝ (Fin d))⟫_ℝ *
          ⟪(P v : EuclideanSpace ℝ (Fin d)), (P e₁.2 : EuclideanSpace ℝ (Fin d))⟫_ℝ) *
        (⟪(P u : EuclideanSpace ℝ (Fin d)), (P e₂.1 : EuclideanSpace ℝ (Fin d))⟫_ℝ *
          ⟪(P v : EuclideanSpace ℝ (Fin d)), (P e₂.2 : EuclideanSpace ℝ (Fin d))⟫_ℝ)
        ∂sphereSampleMeasure V d = 0 := by
    refine integral_eq_zero_of_flipAt_neg hcont w fun P x ↦ ?_
    have hsign (a b : V) :
        ⟪(Function.update P w (-x) a : EuclideanSpace ℝ (Fin d)),
          (Function.update P w (-x) b : EuclideanSpace ℝ (Fin d))⟫_ℝ =
        (if a = w then -1 else 1) * (if b = w then -1 else 1) *
          ⟪(Function.update P w x a : EuclideanSpace ℝ (Fin d)),
            (Function.update P w x b : EuclideanSpace ℝ (Fin d))⟫_ℝ := by
      by_cases haw : a = w <;> by_cases hbw : b = w <;>
        simp [haw, hbw, inner_neg_left, inner_neg_right]
    rw [hsign u e₁.1, hsign v e₁.2, hsign u e₂.1, hsign v e₂.2]
    have hsq (p : Prop) [Decidable p] : ((if p then (-1 : ℝ) else 1) * (if p then -1 else 1)) = 1 :=
      by split_ifs <;> norm_num
    rcases h1 with ⟨rfl, h12, h13, h14⟩ | ⟨h11, rfl, h13, h14⟩ |
        ⟨h11, h12, rfl, h14⟩ | ⟨h11, h12, h13, rfl⟩
    · simp only [↓reduceIte, h12.symm, h13.symm, h14.symm]
      calc
        _ = ((if u = e₁.1 then (-1 : ℝ) else 1) * (if u = e₁.1 then -1 else 1)) *
            ((if v = e₁.1 then (-1 : ℝ) else 1) * (if v = e₁.1 then -1 else 1)) *
            (-((⟪(Function.update P e₁.1 x u : EuclideanSpace ℝ (Fin d)),
                  (Function.update P e₁.1 x e₁.1 : EuclideanSpace ℝ (Fin d))⟫_ℝ *
                ⟪(Function.update P e₁.1 x v : EuclideanSpace ℝ (Fin d)),
                  (Function.update P e₁.1 x e₁.2 : EuclideanSpace ℝ (Fin d))⟫_ℝ) *
              (⟪(Function.update P e₁.1 x u : EuclideanSpace ℝ (Fin d)),
                  (Function.update P e₁.1 x e₂.1 : EuclideanSpace ℝ (Fin d))⟫_ℝ *
                ⟪(Function.update P e₁.1 x v : EuclideanSpace ℝ (Fin d)),
                  (Function.update P e₁.1 x e₂.2 : EuclideanSpace ℝ (Fin d))⟫_ℝ))) := by ring
        _ = _ := by rw [hsq, hsq]; ring
    · simp only [↓reduceIte, h11.symm, h13.symm, h14.symm]
      calc
        _ = ((if u = e₁.2 then (-1 : ℝ) else 1) * (if u = e₁.2 then -1 else 1)) *
            ((if v = e₁.2 then (-1 : ℝ) else 1) * (if v = e₁.2 then -1 else 1)) *
            (-((⟪(Function.update P e₁.2 x u : EuclideanSpace ℝ (Fin d)),
                  (Function.update P e₁.2 x e₁.1 : EuclideanSpace ℝ (Fin d))⟫_ℝ *
                ⟪(Function.update P e₁.2 x v : EuclideanSpace ℝ (Fin d)),
                  (Function.update P e₁.2 x e₁.2 : EuclideanSpace ℝ (Fin d))⟫_ℝ) *
              (⟪(Function.update P e₁.2 x u : EuclideanSpace ℝ (Fin d)),
                  (Function.update P e₁.2 x e₂.1 : EuclideanSpace ℝ (Fin d))⟫_ℝ *
                ⟪(Function.update P e₁.2 x v : EuclideanSpace ℝ (Fin d)),
                  (Function.update P e₁.2 x e₂.2 : EuclideanSpace ℝ (Fin d))⟫_ℝ))) := by ring
        _ = _ := by rw [hsq, hsq]; ring
    · simp only [↓reduceIte, h11.symm, h12.symm, h14.symm]
      calc
        _ = ((if u = e₂.1 then (-1 : ℝ) else 1) * (if u = e₂.1 then -1 else 1)) *
            ((if v = e₂.1 then (-1 : ℝ) else 1) * (if v = e₂.1 then -1 else 1)) *
            (-((⟪(Function.update P e₂.1 x u : EuclideanSpace ℝ (Fin d)),
                  (Function.update P e₂.1 x e₁.1 : EuclideanSpace ℝ (Fin d))⟫_ℝ *
                ⟪(Function.update P e₂.1 x v : EuclideanSpace ℝ (Fin d)),
                  (Function.update P e₂.1 x e₁.2 : EuclideanSpace ℝ (Fin d))⟫_ℝ) *
              (⟪(Function.update P e₂.1 x u : EuclideanSpace ℝ (Fin d)),
                  (Function.update P e₂.1 x e₂.1 : EuclideanSpace ℝ (Fin d))⟫_ℝ *
                ⟪(Function.update P e₂.1 x v : EuclideanSpace ℝ (Fin d)),
                  (Function.update P e₂.1 x e₂.2 : EuclideanSpace ℝ (Fin d))⟫_ℝ))) := by ring
        _ = _ := by rw [hsq, hsq]; ring
    · simp only [↓reduceIte, h11.symm, h12.symm, h13.symm]
      calc
        _ = ((if u = e₂.2 then (-1 : ℝ) else 1) * (if u = e₂.2 then -1 else 1)) *
            ((if v = e₂.2 then (-1 : ℝ) else 1) * (if v = e₂.2 then -1 else 1)) *
            (-((⟪(Function.update P e₂.2 x u : EuclideanSpace ℝ (Fin d)),
                  (Function.update P e₂.2 x e₁.1 : EuclideanSpace ℝ (Fin d))⟫_ℝ *
                ⟪(Function.update P e₂.2 x v : EuclideanSpace ℝ (Fin d)),
                  (Function.update P e₂.2 x e₁.2 : EuclideanSpace ℝ (Fin d))⟫_ℝ) *
              (⟪(Function.update P e₂.2 x u : EuclideanSpace ℝ (Fin d)),
                  (Function.update P e₂.2 x e₂.1 : EuclideanSpace ℝ (Fin d))⟫_ℝ *
                ⟪(Function.update P e₂.2 x v : EuclideanSpace ℝ (Fin d)),
                  (Function.update P e₂.2 x e₂.2 : EuclideanSpace ℝ (Fin d))⟫_ℝ))) := by ring
        _ = _ := by rw [hsq, hsq]; ring
  by_cases h13 : e₁.1 = e₂.1
  · have h24 : e₁.2 ≠ e₂.2 := fun h24 ↦ hne (Prod.ext h13 h24)
    have h23 : e₁.2 ≠ e₂.1 := h13 ▸ hloop1.symm
    exact flip_one e₁.2 (Or.inr (Or.inl ⟨hloop1.symm, rfl, h23, h24⟩))
  · by_cases h14 : e₁.1 = e₂.2
    · have h23 : e₁.2 ≠ e₂.1 := by
        rcases hnopp with h | h
        · exact (h h14).elim
        · exact h
      have h24 : e₁.2 ≠ e₂.2 := h14 ▸ hloop1.symm
      exact flip_one e₁.2 (Or.inr (Or.inl ⟨hloop1.symm, rfl, h23, h24⟩))
    · exact flip_one e₁.1 (Or.inl ⟨rfl, hloop1, h13, h14⟩)

end SampleMomentHelpers

section FirstOrderMomentsAndScaling

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Exact mean of a true first-order edge query on an oriented directed graph (`main.tex:297`):
if `E` is oriented and `(u, v) ∈ E`, then `𝔼[p_uᵀ π_V(A_E) p_v] = 1`. -/
theorem firstOrder_trueQuery_mean {d : ℕ} [NeZero d] {E : Finset (V × V)}
    (hori : IsOriented E) {u v : V} (huv : (u, v) ∈ E) :
    ∫ P, edgeQuery P (randomProjection P (adjacencyMatrix E)) u v
      ∂sphereSampleMeasure V d = 1 := by
  simp_rw [edgeQuery_randomProjection_eq_sum]
  rw [integral_finsetSum _ fun e _ ↦
    integrable_of_continuous_sphereSample (by fun_prop)]
  rw [Finset.sum_eq_single (u, v)]
  · simp [integral_const]
  · rintro ⟨a, b⟩ he hne
    have hloop_uv : u ≠ v := fun h ↦ hori.isLoopless.not_self u (h ▸ huv)
    refine integral_inner_mul_inner_of_ne ?_
    rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact hne (Prod.ext h1.symm h2.symm)
    · exact hloop_uv h1
    · subst h1 h2; exact hori.not_rev huv he
  · intro hnot
    exact (hnot huv).elim

/-- Exact mean of a false first-order edge query on an oriented directed graph (`main.tex:308`):
if `s ≠ t`, `(s, t) ∉ E`, and `(t, s) ∉ E`, then `𝔼[p_sᵀ π_V(A_E) p_t] = 0`. -/
theorem firstOrder_falseQuery_mean {d : ℕ} [NeZero d] {E : Finset (V × V)}
    {s t : V} (hst : s ≠ t) (hnot : (s, t) ∉ E) (hnopp : (t, s) ∉ E) :
    ∫ P, edgeQuery P (randomProjection P (adjacencyMatrix E)) s t
      ∂sphereSampleMeasure V d = 0 := by
  simp_rw [edgeQuery_randomProjection_eq_sum]
  rw [integral_finsetSum _ fun e _ ↦
    integrable_of_continuous_sphereSample (by fun_prop)]
  refine Finset.sum_eq_zero fun e he ↦ ?_
  rcases e with ⟨a, b⟩
  refine integral_inner_mul_inner_of_ne ?_
  rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
  · subst h1 h2; exact hnot he
  · exact hst h1
  · subst h1 h2; exact hnopp he

/-- Exact second moment of the error `T - 1` for a true first-order edge query on an oriented
graph (`main.tex:297`):
`𝔼[(T - 1)²] = m / d + (|E| - 1 - m) / d²`, where `m` is the number of other edges sharing
source `u` or target `v`. -/
theorem firstOrder_trueQuery_secondMoment {d : ℕ} [NeZero d] {E : Finset (V × V)}
    (hori : IsOriented E) {u v : V} (huv : (u, v) ∈ E) :
    ∫ P, (edgeQuery P (randomProjection P (adjacencyMatrix E)) u v - 1) ^ 2
        ∂sphereSampleMeasure V d =
      (((E.erase (u, v)).filter fun e ↦ e.1 = u ∨ e.2 = v).card : ℝ) / (d : ℝ) +
        (((E.erase (u, v)).filter fun e ↦ ¬(e.1 = u ∨ e.2 = v)).card : ℝ) / (d : ℝ) ^ 2 := by
  have hsub (P : V → sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
      edgeQuery P (randomProjection P (adjacencyMatrix E)) u v - 1 =
        ∑ e ∈ E.erase (u, v),
          ⟪(P u : EuclideanSpace ℝ (Fin d)), (P e.1 : EuclideanSpace ℝ (Fin d))⟫_ℝ *
            ⟪(P v : EuclideanSpace ℝ (Fin d)), (P e.2 : EuclideanSpace ℝ (Fin d))⟫_ℝ := by
    rw [edgeQuery_randomProjection_eq_sum, ← Finset.add_sum_erase _ _ huv]
    simp
  simp_rw [hsub, sq, Finset.sum_mul, Finset.mul_sum]
  rw [integral_finsetSum _ fun e₁ _ ↦
    integrable_of_continuous_sphereSample (by fun_prop)]
  have hdiag :
      ∑ e₁ ∈ E.erase (u, v),
        ∫ P, ∑ e₂ ∈ E.erase (u, v),
          (⟪(P u : EuclideanSpace ℝ (Fin d)), (P e₁.1 : EuclideanSpace ℝ (Fin d))⟫_ℝ *
            ⟪(P v : EuclideanSpace ℝ (Fin d)), (P e₁.2 : EuclideanSpace ℝ (Fin d))⟫_ℝ) *
          (⟪(P u : EuclideanSpace ℝ (Fin d)), (P e₂.1 : EuclideanSpace ℝ (Fin d))⟫_ℝ *
            ⟪(P v : EuclideanSpace ℝ (Fin d)), (P e₂.2 : EuclideanSpace ℝ (Fin d))⟫_ℝ)
          ∂sphereSampleMeasure V d =
      ∑ e ∈ E.erase (u, v),
        if e.1 = u ∨ e.2 = v then (1 : ℝ) / (d : ℝ) else 1 / (d : ℝ) ^ 2 := by
    refine Finset.sum_congr rfl fun e₁ he₁ ↦ ?_
    rw [integral_finsetSum _ fun e₂ _ ↦
      integrable_of_continuous_sphereSample (by fun_prop)]
    rw [Finset.sum_eq_single e₁]
    · rcases e₁ with ⟨a₁, b₁⟩
      have he₁E : (a₁, b₁) ∈ E := Finset.mem_of_mem_erase he₁
      have hne_uv : (a₁, b₁) ≠ (u, v) := Finset.ne_of_mem_erase he₁
      have hloop₁ : a₁ ≠ b₁ := fun h ↦ hori.isLoopless.not_self a₁ (h ▸ he₁E)
      have hnopp₁ : ¬(a₁ = v ∧ b₁ = u) := by
        rintro ⟨rfl, rfl⟩
        exact hori.not_rev huv he₁E
      simp_rw [← sq]
      by_cases hshare : a₁ = u ∨ b₁ = v
      · simp only [hshare, ↓reduceIte]
        rcases hshare with h1 | h2
        · have h2ne : b₁ ≠ v := fun h2 ↦ hne_uv (Prod.ext h1 h2)
          simp only [h1, inner_self_sphere_eq_one, one_mul]
          exact integral_inner_sq_sphereSample h2ne.symm
        · have h1ne : a₁ ≠ u := fun h1 ↦ hne_uv (Prod.ext h1 h2)
          simp only [h2, inner_self_sphere_eq_one, mul_one]
          exact integral_inner_sq_sphereSample h1ne.symm
      · simp only [hshare, ↓reduceIte]
        push Not at hshare
        exact integral_inner_sq_mul_inner_sq_sphereSample hshare.1 hshare.2 hloop₁ hnopp₁
    · intro e₂ he₂ hne
      rcases e₁ with ⟨a₁, b₁⟩
      rcases e₂ with ⟨a₂, b₂⟩
      have he₁E : (a₁, b₁) ∈ E := Finset.mem_of_mem_erase he₁
      have he₂E : (a₂, b₂) ∈ E := Finset.mem_of_mem_erase he₂
      have hloop1 : a₁ ≠ b₁ := fun h ↦ hori.isLoopless.not_self a₁ (h ▸ he₁E)
      have hnopp : a₁ ≠ b₂ ∨ b₁ ≠ a₂ := by
        by_contra h
        push Not at h
        exact hori.not_rev he₁E (by simpa [h.1, h.2] using he₂E)
      exact integral_cross_edgeQuery_eq_zero hloop1 hne.symm hnopp
    · intro hnot
      exact (hnot he₁).elim
  rw [hdiag, Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
  ring

/-- Exact second moment of a false first-order edge query on an oriented graph (`main.tex:308`):
`𝔼[F²] = q / d + (|E| - q) / d²`, where `q` is the number of edges sharing source `s` or
target `t`. -/
theorem firstOrder_falseQuery_secondMoment {d : ℕ} [NeZero d] {E : Finset (V × V)}
    (hori : IsOriented E) {s t : V} (hnot : (s, t) ∉ E) (hnopp : (t, s) ∉ E) :
    ∫ P, (edgeQuery P (randomProjection P (adjacencyMatrix E)) s t) ^ 2
        ∂sphereSampleMeasure V d =
      ((E.filter fun e ↦ e.1 = s ∨ e.2 = t).card : ℝ) / (d : ℝ) +
        ((E.filter fun e ↦ ¬(e.1 = s ∨ e.2 = t)).card : ℝ) / (d : ℝ) ^ 2 := by
  simp_rw [edgeQuery_randomProjection_eq_sum, sq, Finset.sum_mul, Finset.mul_sum]
  rw [integral_finsetSum _ fun e₁ _ ↦
    integrable_of_continuous_sphereSample (by fun_prop)]
  have hdiag :
      ∑ e₁ ∈ E,
        ∫ P, ∑ e₂ ∈ E,
          (⟪(P s : EuclideanSpace ℝ (Fin d)), (P e₁.1 : EuclideanSpace ℝ (Fin d))⟫_ℝ *
            ⟪(P t : EuclideanSpace ℝ (Fin d)), (P e₁.2 : EuclideanSpace ℝ (Fin d))⟫_ℝ) *
          (⟪(P s : EuclideanSpace ℝ (Fin d)), (P e₂.1 : EuclideanSpace ℝ (Fin d))⟫_ℝ *
            ⟪(P t : EuclideanSpace ℝ (Fin d)), (P e₂.2 : EuclideanSpace ℝ (Fin d))⟫_ℝ)
          ∂sphereSampleMeasure V d =
      ∑ e ∈ E,
        if e.1 = s ∨ e.2 = t then (1 : ℝ) / (d : ℝ) else 1 / (d : ℝ) ^ 2 := by
    refine Finset.sum_congr rfl fun e₁ he₁ ↦ ?_
    rw [integral_finsetSum _ fun e₂ _ ↦
      integrable_of_continuous_sphereSample (by fun_prop)]
    rw [Finset.sum_eq_single e₁]
    · rcases e₁ with ⟨a₁, b₁⟩
      have hne_st : (a₁, b₁) ≠ (s, t) := fun h ↦ hnot (h ▸ he₁)
      have hloop₁ : a₁ ≠ b₁ := fun h ↦ hori.isLoopless.not_self a₁ (h ▸ he₁)
      have hnopp₁ : ¬(a₁ = t ∧ b₁ = s) := by
        rintro ⟨rfl, rfl⟩
        exact hnopp he₁
      simp_rw [← sq]
      by_cases hshare : a₁ = s ∨ b₁ = t
      · simp only [hshare, ↓reduceIte]
        rcases hshare with h1 | h2
        · have h2ne : b₁ ≠ t := fun h2 ↦ hne_st (Prod.ext h1 h2)
          simp only [h1, inner_self_sphere_eq_one, one_mul]
          exact integral_inner_sq_sphereSample h2ne.symm
        · have h1ne : a₁ ≠ s := fun h1 ↦ hne_st (Prod.ext h1 h2)
          simp only [h2, inner_self_sphere_eq_one, mul_one]
          exact integral_inner_sq_sphereSample h1ne.symm
      · simp only [hshare, ↓reduceIte]
        push Not at hshare
        exact integral_inner_sq_mul_inner_sq_sphereSample hshare.1 hshare.2 hloop₁ hnopp₁
    · intro e₂ he₂ hne
      rcases e₁ with ⟨a₁, b₁⟩
      rcases e₂ with ⟨a₂, b₂⟩
      have hloop1 : a₁ ≠ b₁ := fun h ↦ hori.isLoopless.not_self a₁ (h ▸ he₁)
      have hnopp' : a₁ ≠ b₂ ∨ b₁ ≠ a₂ := by
        by_contra h
        push Not at h
        exact hori.not_rev he₁ (by simpa [h.1, h.2] using he₂)
      exact integral_cross_edgeQuery_eq_zero hloop1 hne.symm hnopp'
    · intro hnot'
      exact (hnot' he₁).elim
  rw [hdiag, Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
  ring

omit [Fintype V] in
private lemma card_filter_share_le_add_totalDegree (E : Finset (V × V)) (u v : V) :
    (E.filter fun e ↦ e.1 = u ∨ e.2 = v).card ≤ totalDegree E u + totalDegree E v := by
  have hunion : (E.filter fun e ↦ e.1 = u ∨ e.2 = v) =
      (E.filter fun e ↦ e.1 = u) ∪ (E.filter fun e ↦ e.2 = v) := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_union]
    tauto
  calc
    (E.filter fun e ↦ e.1 = u ∨ e.2 = v).card
        = ((E.filter fun e ↦ e.1 = u) ∪ (E.filter fun e ↦ e.2 = v)).card := by rw [hunion]
    _ ≤ (E.filter fun e ↦ e.1 = u).card + (E.filter fun e ↦ e.2 = v).card :=
          Finset.card_union_le _ _
    _ = outDegree E u + inDegree E v := by
          rw [outDegree_eq_card_filter, inDegree_eq_card_filter]
    _ ≤ totalDegree E u + totalDegree E v :=
          Nat.add_le_add (outDegree_le_totalDegree E u) (inDegree_le_totalDegree E v)

private lemma variance_mono_share {d : ℕ} [NeZero d] {m l k : ℝ} (hml : m ≤ l) :
    m / (d : ℝ) + (k - m) / (d : ℝ) ^ 2 ≤ l / (d : ℝ) + (k - l) / (d : ℝ) ^ 2 := by
  have hd : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne d)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
  have hdiff : (l / (d : ℝ) + (k - l) / (d : ℝ) ^ 2) - (m / (d : ℝ) + (k - m) / (d : ℝ) ^ 2) =
      (l - m) * ((d : ℝ) - 1) / (d : ℝ) ^ 2 := by
    field_simp
    ring
  have hnn : 0 ≤ (l - m) * ((d : ℝ) - 1) / (d : ℝ) ^ 2 :=
    div_nonneg (mul_nonneg (sub_nonneg.mpr hml) (sub_nonneg.mpr hd)) (sq_nonneg _)
  linarith

private lemma measureReal_abs_gt_le_secondMoment_div_sq {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : Integrable (fun ω ↦ f ω ^ 2) μ)
    {ε : ℝ} (hε : 0 < ε) :
    μ.real {ω | ε < |f ω|} ≤ (∫ ω, f ω ^ 2 ∂μ) / ε ^ 2 := by
  have hsub : {ω | ε < |f ω|} ⊆ {ω | ε ^ 2 ≤ f ω ^ 2} := by
    intro ω hω
    have hlt : ε < |f ω| := hω
    have hle : ε ^ 2 ≤ |f ω| ^ 2 := by nlinarith [abs_nonneg (f ω)]
    simpa [sq_abs] using hle
  have hmarkov : ε ^ 2 * μ.real {ω | ε ^ 2 ≤ f ω ^ 2} ≤ ∫ ω, f ω ^ 2 ∂μ := by
    have h := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun ω ↦ sq_nonneg (f ω)) hf (ε ^ 2)
    simpa [Measure.real] using h
  have hmono : μ.real {ω | ε < |f ω|} ≤ μ.real {ω | ε ^ 2 ≤ f ω ^ 2} :=
    measureReal_mono hsub
  have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
  rw [le_div_iff₀ hε2]
  nlinarith

/-- Unconditional Chebyshev tail bound for a true first-order edge query on an oriented graph
(`main.tex:275, 297, 320`): if `E` is oriented with `|E| = k + 1` and maximum total degree at
most `l / 2` (encoded as `∀ w, 2 * totalDegree E w ≤ l`), then
`P(|T - 1| > ε) ≤ (l / d + (k - l) / d²) / ε²`. -/
theorem firstOrder_trueQuery_chebyshev {d k l : ℕ} [NeZero d] {E : Finset (V × V)}
    (hori : IsOriented E) (hcard : E.card = k + 1) (hdeg : ∀ w, 2 * totalDegree E w ≤ l)
    {u v : V} (huv : (u, v) ∈ E) {ε : ℝ} (hε : 0 < ε) :
    (sphereSampleMeasure V d).real
        {P | ε < |edgeQuery P (randomProjection P (adjacencyMatrix E)) u v - 1|} ≤
      ((l : ℝ) / (d : ℝ) + ((k : ℝ) - (l : ℝ)) / (d : ℝ) ^ 2) / ε ^ 2 := by
  have hcheb := measureReal_abs_gt_le_secondMoment_div_sq
    (μ := sphereSampleMeasure V d)
    (f := fun P ↦ edgeQuery P (randomProjection P (adjacencyMatrix E)) u v - 1)
    (integrable_of_continuous_sphereSample (by fun_prop)) hε
  rw [firstOrder_trueQuery_secondMoment hori huv] at hcheb
  set m := ((E.erase (u, v)).filter fun e ↦ e.1 = u ∨ e.2 = v).card
  set m' := ((E.erase (u, v)).filter fun e ↦ ¬(e.1 = u ∨ e.2 = v)).card
  have hsum : m + m' = k := by
    have h1 := (Finset.card_union_of_disjoint
      (Finset.disjoint_filter_filter_not (E.erase (u, v)) (E.erase (u, v))
        (fun e : V × V ↦ e.1 = u ∨ e.2 = v))).symm
    rw [Finset.filter_union_filter_not_eq, Finset.card_erase_of_mem huv, hcard] at h1
    simpa [m, m'] using h1
  have hm'_eq : (m' : ℝ) = (k : ℝ) - (m : ℝ) := by
    have : (m : ℝ) + (m' : ℝ) = (k : ℝ) := by exact_mod_cast hsum
    linarith
  have hm_le : m ≤ l := by
    have hsub : m ≤ (E.filter fun e ↦ e.1 = u ∨ e.2 = v).card :=
      Finset.card_le_card (Finset.filter_subset_filter _ (Finset.erase_subset _ _))
    have htot := card_filter_share_le_add_totalDegree E u v
    have hu := hdeg u
    have hv := hdeg v
    omega
  rw [hm'_eq] at hcheb
  exact hcheb.trans (div_le_div_of_nonneg_right
    (variance_mono_share (by exact_mod_cast hm_le)) (sq_nonneg ε))

/-- Unconditional Chebyshev tail bound for a false first-order edge query on an oriented graph
(`main.tex:281, 308, 320`): if `E` is oriented with `|E| = k + 1` and maximum total degree at
most `l / 2`, then for any non-adjacent distinct pair `(s, t)` with `(s, t), (t, s) ∉ E`,
`P(|F| > ε) ≤ (l / d + (k + 1 - l) / d²) / ε²`. -/
theorem firstOrder_falseQuery_chebyshev {d k l : ℕ} [NeZero d] {E : Finset (V × V)}
    (hori : IsOriented E) (hcard : E.card = k + 1) (hdeg : ∀ w, 2 * totalDegree E w ≤ l)
    {s t : V} (hnot : (s, t) ∉ E) (hnopp : (t, s) ∉ E) {ε : ℝ} (hε : 0 < ε) :
    (sphereSampleMeasure V d).real
        {P | ε < |edgeQuery P (randomProjection P (adjacencyMatrix E)) s t|} ≤
      ((l : ℝ) / (d : ℝ) + ((k : ℝ) + 1 - (l : ℝ)) / (d : ℝ) ^ 2) / ε ^ 2 := by
  have hcheb := measureReal_abs_gt_le_secondMoment_div_sq
    (μ := sphereSampleMeasure V d)
    (f := fun P ↦ edgeQuery P (randomProjection P (adjacencyMatrix E)) s t)
    (integrable_of_continuous_sphereSample (by fun_prop)) hε
  rw [firstOrder_falseQuery_secondMoment hori hnot hnopp] at hcheb
  set q := (E.filter fun e ↦ e.1 = s ∨ e.2 = t).card
  set q' := (E.filter fun e ↦ ¬(e.1 = s ∨ e.2 = t)).card
  have hsum : q + q' = k + 1 := by
    have h1 := (Finset.card_union_of_disjoint
      (Finset.disjoint_filter_filter_not E E (fun e : V × V ↦ e.1 = s ∨ e.2 = t))).symm
    rw [Finset.filter_union_filter_not_eq, hcard] at h1
    simpa [q, q'] using h1
  have hq'_eq : (q' : ℝ) = (k : ℝ) + 1 - (q : ℝ) := by
    have : (q : ℝ) + (q' : ℝ) = (k : ℝ) + 1 := by exact_mod_cast hsum
    linarith
  have hq_le : q ≤ l := by
    have htot := card_filter_share_le_add_totalDegree E s t
    have hs := hdeg s
    have ht := hdeg t
    omega
  rw [hq'_eq] at hcheb
  exact hcheb.trans (div_le_div_of_nonneg_right
    (variance_mono_share (by exact_mod_cast hq_le)) (sq_nonneg ε))

/-- **Property 1 (`Prop:FirstOrderScaling`, `main.tex:138-140`, rigorous Chebyshev form)**:
for any degree constant `C ≥ 0`, error tolerance `ε > 0`, and failure probability `δ > 0`, there
exists `D > 0` such that for any finite oriented graph `E` with `k + 1` edges (`1 ≤ k`) and
maximum total degree at most `C * √k`, any projection dimension `d ≥ D * √k` (`d ≥ 1`) retains
accurate true and false first-order edge queries with failure probability at most `δ`. -/
theorem property_firstOrderScaling {C ε δ : ℝ} (hC : 0 ≤ C) (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ D : ℝ, 0 < D ∧
      ∀ {W : Type*} [Fintype W] [DecidableEq W] {k d : ℕ} [NeZero d] {E : Finset (W × W)},
        1 ≤ k → E.card = k + 1 → IsOriented E →
        (∀ w, (totalDegree E w : ℝ) ≤ C * Real.sqrt (k : ℝ)) →
        D * Real.sqrt (k : ℝ) ≤ (d : ℝ) →
        (∀ u v, (u, v) ∈ E →
          (sphereSampleMeasure W d).real
            {P | ε < |edgeQuery P (randomProjection P (adjacencyMatrix E)) u v - 1|} ≤ δ) ∧
        (∀ s t, (s, t) ∉ E → (t, s) ∉ E →
          (sphereSampleMeasure W d).real
            {P | ε < |edgeQuery P (randomProjection P (adjacencyMatrix E)) s t|} ≤ δ) := by
  refine ⟨max 1 ((2 * C + 2) / (δ * ε ^ 2)), by positivity, ?_⟩
  intro W _ _ k d _ E hk hcard hori hdeg hd
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hk
  have hsqk : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hk_pos
  have hD1 : (1 : ℝ) ≤ max 1 ((2 * C + 2) / (δ * ε ^ 2)) := le_max_left _ _
  have hD2 : (2 * C + 2) / (δ * ε ^ 2) ≤ max 1 ((2 * C + 2) / (δ * ε ^ 2)) := le_max_right _ _
  have hD_pos : 0 < max 1 ((2 * C + 2) / (δ * ε ^ 2)) := lt_of_lt_of_le zero_lt_one hD1
  have hd_pos : (0 : ℝ) < (d : ℝ) := lt_of_lt_of_le (mul_pos hD_pos hsqk) hd
  have hsqk_sq : Real.sqrt (k : ℝ) ^ 2 = (k : ℝ) := Real.sq_sqrt hk_pos.le
  have hk_le_d2 : (k : ℝ) + 1 ≤ 2 * (k : ℝ) := by
    have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hd_sq_lb : max 1 ((2 * C + 2) / (δ * ε ^ 2)) ^ 2 * (k : ℝ) ≤ (d : ℝ) ^ 2 := by
    have := mul_self_le_mul_self (mul_nonneg hD_pos.le hsqk.le) hd
    nlinarith [hsqk_sq]
  have hbound : (2 * C * Real.sqrt (k : ℝ)) / (d : ℝ) + (2 * (k : ℝ)) / (d : ℝ) ^ 2 ≤
      δ * ε ^ 2 := by
    have h1 : (2 * C * Real.sqrt (k : ℝ)) / (d : ℝ) ≤
        (2 * C) / max 1 ((2 * C + 2) / (δ * ε ^ 2)) := by
      rw [div_le_div_iff₀ hd_pos hD_pos]
      have : 2 * C * (max 1 ((2 * C + 2) / (δ * ε ^ 2)) * Real.sqrt (k : ℝ)) ≤
          2 * C * (d : ℝ) := mul_le_mul_of_nonneg_left hd (by linarith)
      linarith
    have h2 : (2 * (k : ℝ)) / (d : ℝ) ^ 2 ≤ 2 / max 1 ((2 * C + 2) / (δ * ε ^ 2)) := by
      rw [div_le_div_iff₀ (sq_pos_of_pos hd_pos) hD_pos]
      have hD_le_sq : max 1 ((2 * C + 2) / (δ * ε ^ 2)) ≤
          max 1 ((2 * C + 2) / (δ * ε ^ 2)) ^ 2 := by nlinarith
      nlinarith
    have h3 : (2 * C) / max 1 ((2 * C + 2) / (δ * ε ^ 2)) +
        2 / max 1 ((2 * C + 2) / (δ * ε ^ 2)) ≤ δ * ε ^ 2 := by
      rw [← add_div, div_le_iff₀ hD_pos]
      have hmul := mul_le_mul_of_nonneg_right hD2 (mul_pos hδ (sq_pos_of_pos hε)).le
      rw [div_mul_cancel₀ _ (mul_pos hδ (sq_pos_of_pos hε)).ne'] at hmul
      linarith
    linarith
  constructor
  · intro u v huv
    have hcheb := measureReal_abs_gt_le_secondMoment_div_sq
      (μ := sphereSampleMeasure W d)
      (f := fun P ↦ edgeQuery P (randomProjection P (adjacencyMatrix E)) u v - 1)
      (integrable_of_continuous_sphereSample (by fun_prop)) hε
    rw [firstOrder_trueQuery_secondMoment hori huv] at hcheb
    have hm_le : (((E.erase (u, v)).filter fun e ↦ e.1 = u ∨ e.2 = v).card : ℝ) ≤
        2 * C * Real.sqrt (k : ℝ) := by
      have h1 : ((E.erase (u, v)).filter fun e ↦ e.1 = u ∨ e.2 = v).card ≤
          totalDegree E u + totalDegree E v :=
        (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.erase_subset _ _))).trans
          (card_filter_share_le_add_totalDegree E u v)
      have h1r : (((E.erase (u, v)).filter fun e ↦ e.1 = u ∨ e.2 = v).card : ℝ) ≤
          (totalDegree E u : ℝ) + (totalDegree E v : ℝ) := by exact_mod_cast h1
      linarith [hdeg u, hdeg v]
    have hm'_le : (((E.erase (u, v)).filter fun e ↦ ¬(e.1 = u ∨ e.2 = v)).card : ℝ) ≤
        2 * (k : ℝ) := by
      have h1 : ((E.erase (u, v)).filter fun e ↦ ¬(e.1 = u ∨ e.2 = v)).card ≤ k := by
        calc
          _ ≤ (E.erase (u, v)).card := Finset.card_filter_le _ _
          _ = k := by rw [Finset.card_erase_of_mem huv, hcard]; omega
      have h1r : (((E.erase (u, v)).filter fun e ↦ ¬(e.1 = u ∨ e.2 = v)).card : ℝ) ≤ (k : ℝ) := by
        exact_mod_cast h1
      linarith
    have hnum : (((E.erase (u, v)).filter fun e ↦ e.1 = u ∨ e.2 = v).card : ℝ) / (d : ℝ) +
        (((E.erase (u, v)).filter fun e ↦ ¬(e.1 = u ∨ e.2 = v)).card : ℝ) / (d : ℝ) ^ 2 ≤
        δ * ε ^ 2 := by
      have ha := div_le_div_of_nonneg_right hm_le hd_pos.le
      have hb := div_le_div_of_nonneg_right hm'_le (sq_nonneg (d : ℝ))
      linarith
    exact hcheb.trans ((div_le_iff₀ (sq_pos_of_pos hε)).mpr hnum)
  · intro s t hnot hnopp
    have hcheb := measureReal_abs_gt_le_secondMoment_div_sq
      (μ := sphereSampleMeasure W d)
      (f := fun P ↦ edgeQuery P (randomProjection P (adjacencyMatrix E)) s t)
      (integrable_of_continuous_sphereSample (by fun_prop)) hε
    rw [firstOrder_falseQuery_secondMoment hori hnot hnopp] at hcheb
    have hq_le : ((E.filter fun e ↦ e.1 = s ∨ e.2 = t).card : ℝ) ≤
        2 * C * Real.sqrt (k : ℝ) := by
      have h1 : (E.filter fun e ↦ e.1 = s ∨ e.2 = t).card ≤
          totalDegree E s + totalDegree E t := card_filter_share_le_add_totalDegree E s t
      have h1r : ((E.filter fun e ↦ e.1 = s ∨ e.2 = t).card : ℝ) ≤
          (totalDegree E s : ℝ) + (totalDegree E t : ℝ) := by exact_mod_cast h1
      linarith [hdeg s, hdeg t]
    have hq'_le : ((E.filter fun e ↦ ¬(e.1 = s ∨ e.2 = t)).card : ℝ) ≤ 2 * (k : ℝ) := by
      have h1 : (E.filter fun e ↦ ¬(e.1 = s ∨ e.2 = t)).card ≤ k + 1 := by
        calc
          _ ≤ E.card := Finset.card_filter_le _ _
          _ = k + 1 := hcard
      have h1r : ((E.filter fun e ↦ ¬(e.1 = s ∨ e.2 = t)).card : ℝ) ≤ (k : ℝ) + 1 := by
        exact_mod_cast h1
      linarith
    have hnum : ((E.filter fun e ↦ e.1 = s ∨ e.2 = t).card : ℝ) / (d : ℝ) +
        ((E.filter fun e ↦ ¬(e.1 = s ∨ e.2 = t)).card : ℝ) / (d : ℝ) ^ 2 ≤ δ * ε ^ 2 := by
      have ha := div_le_div_of_nonneg_right hq_le hd_pos.le
      have hb := div_le_div_of_nonneg_right hq'_le (sq_nonneg (d : ℝ))
      linarith
    exact hcheb.trans ((div_le_iff₀ (sq_pos_of_pos hε)).mpr hnum)

end FirstOrderMomentsAndScaling

section InnerProductMeanAndSecondOrderBias

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Exact unbiasedness of the projected Frobenius inner product (`main.tex:408`):
if `E₁` and `E₂` are loopless directed graphs with no opposite edge pair `(i, j) ∈ E₁`,
`(j, i) ∈ E₂`, then `𝔼[⟨π_V(A_{E₁}), π_V(A_{E₂})⟩_F] = ⟨A_{E₁}, A_{E₂}⟩_F = |E₁ ∩ E₂|`. -/
theorem graphInner_randomProjection_mean {d : ℕ} [NeZero d] {E₁ E₂ : Finset (V × V)}
    (hloop1 : IsLoopless E₁)
    (hnopp : ∀ u v : V, (u, v) ∈ E₁ → (v, u) ∉ E₂) :
    ∫ P, graphInner (randomProjection P (adjacencyMatrix E₁))
        (randomProjection P (adjacencyMatrix E₂)) ∂sphereSampleMeasure V d =
      graphInner (adjacencyMatrix E₁) (adjacencyMatrix E₂) := by
  rw [graphInner_adjacencyMatrix_eq_card_inter]
  simp_rw [graphInner_randomProjection_eq_sum]
  rw [integral_finsetSum _ fun e₁ _ ↦
    integrable_of_continuous_sphereSample (by fun_prop)]
  have hsum :
      ∑ e₁ ∈ E₁,
        ∫ P, ∑ e₂ ∈ E₂,
          ⟪(P e₁.1 : EuclideanSpace ℝ (Fin d)), (P e₂.1 : EuclideanSpace ℝ (Fin d))⟫_ℝ *
            ⟪(P e₁.2 : EuclideanSpace ℝ (Fin d)), (P e₂.2 : EuclideanSpace ℝ (Fin d))⟫_ℝ
          ∂sphereSampleMeasure V d =
      ∑ e₁ ∈ E₁, if e₁ ∈ E₂ then (1 : ℝ) else 0 := by
    refine Finset.sum_congr rfl fun e₁ he₁ ↦ ?_
    rw [integral_finsetSum _ fun e₂ _ ↦
      integrable_of_continuous_sphereSample (by fun_prop)]
    rcases e₁ with ⟨a₁, b₁⟩
    by_cases hmem : (a₁, b₁) ∈ E₂
    · simp only [hmem, ↓reduceIte]
      rw [Finset.sum_eq_single (a₁, b₁)]
      · simp [integral_const]
      · rintro ⟨a₂, b₂⟩ he₂ hne
        refine integral_inner_mul_inner_of_ne ?_
        rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact hne (Prod.ext h1.symm h2.symm)
        · exact hloop1.not_self a₁ (h1 ▸ he₁)
        · subst h1 h2; exact hnopp _ _ he₁ he₂
      · intro hnot
        exact (hnot hmem).elim
    · simp only [hmem, ↓reduceIte]
      refine Finset.sum_eq_zero fun e₂ he₂ ↦ ?_
      rcases e₂ with ⟨a₂, b₂⟩
      refine integral_inner_mul_inner_of_ne ?_
      rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
      · subst h1 h2; exact hmem he₂
      · exact hloop1.not_self a₁ (h1 ▸ he₁)
      · subst h1 h2; exact hnopp _ _ he₁ he₂
  rw [hsum, Finset.sum_boole]
  congr 2

/-- The minimal 2-edge directed path `0 → 1 → 2` on `Fin 3`. -/
def pathTwo : Finset (Fin 3 × Fin 3) :=
  {(0, 1), (1, 2)}

/-- Exact bias of the second-order true edge query on the minimal 2-edge path `0 → 1 → 2`
(`main.tex:345-349`): for every `d ≥ 1`, `𝔼[p_0ᵀ π_V(A)² p_2] = 1 + 1 / d² ≠ 1`, because the
triple product `⟨p_0, p_1⟩ ⟨p_1, p_2⟩ ⟨p_2, p_0⟩` is not a product of independent dot products
and has positive mean `1 / d²`. -/
theorem secondOrder_pathTwo_query_mean (d : ℕ) [NeZero d] :
    ∫ P, secondOrderQuery P (adjacencyMatrix pathTwo) 0 2
      ∂sphereSampleMeasure (Fin 3) d = 1 + 1 / (d : ℝ) ^ 2 := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    Module.nontrivial_of_finrank_pos (by
      rw [finrank_euclideanSpace_fin]
      exact Nat.pos_of_ne_zero (NeZero.ne d))
  have hexpand (P : Fin 3 → sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
      secondOrderQuery P (adjacencyMatrix pathTwo) 0 2 =
        1 +
          2 * (⟪(P 0 : EuclideanSpace ℝ (Fin d)), (P 1 : EuclideanSpace ℝ (Fin d))⟫_ℝ *
            ⟪(P 1 : EuclideanSpace ℝ (Fin d)), (P 2 : EuclideanSpace ℝ (Fin d))⟫_ℝ) +
          ⟪(P 0 : EuclideanSpace ℝ (Fin d)), (P 1 : EuclideanSpace ℝ (Fin d))⟫_ℝ *
            ⟪(P 1 : EuclideanSpace ℝ (Fin d)), (P 2 : EuclideanSpace ℝ (Fin d))⟫_ℝ *
            ⟪(P 2 : EuclideanSpace ℝ (Fin d)), (P 0 : EuclideanSpace ℝ (Fin d))⟫_ℝ := by
    rw [secondOrderQuery_randomProjection_eq_sum, pathTwo]
    have hne : ((0 : Fin 3), (1 : Fin 3)) ≠ ((1 : Fin 3), (2 : Fin 3)) := by decide
    simp only [Finset.sum_pair hne, inner_self_sphere_eq_one]
    rw [real_inner_comm (P 1 : EuclideanSpace ℝ (Fin d)) (P 0 : EuclideanSpace ℝ (Fin d)),
      real_inner_comm (P 2 : EuclideanSpace ℝ (Fin d)) (P 1 : EuclideanSpace ℝ (Fin d))]
    ring
  simp_rw [hexpand]
  let f1 : (Fin 3 → sphere (0 : EuclideanSpace ℝ (Fin d)) 1) → ℝ := fun _ ↦ 1
  let f2 : (Fin 3 → sphere (0 : EuclideanSpace ℝ (Fin d)) 1) → ℝ := fun P ↦
    2 * (⟪(P 0 : EuclideanSpace ℝ (Fin d)), (P 1 : EuclideanSpace ℝ (Fin d))⟫_ℝ *
      ⟪(P 1 : EuclideanSpace ℝ (Fin d)), (P 2 : EuclideanSpace ℝ (Fin d))⟫_ℝ)
  let f3 : (Fin 3 → sphere (0 : EuclideanSpace ℝ (Fin d)) 1) → ℝ := fun P ↦
    ⟪(P 0 : EuclideanSpace ℝ (Fin d)), (P 1 : EuclideanSpace ℝ (Fin d))⟫_ℝ *
      ⟪(P 1 : EuclideanSpace ℝ (Fin d)), (P 2 : EuclideanSpace ℝ (Fin d))⟫_ℝ *
      ⟪(P 2 : EuclideanSpace ℝ (Fin d)), (P 0 : EuclideanSpace ℝ (Fin d))⟫_ℝ
  have hint1 : Integrable f1 (sphereSampleMeasure (Fin 3) d) := integrable_const 1
  have hint2 : Integrable f2 (sphereSampleMeasure (Fin 3) d) :=
    integrable_of_continuous_sphereSample (by fun_prop)
  have hint3 : Integrable f3 (sphereSampleMeasure (Fin 3) d) :=
    integrable_of_continuous_sphereSample (by fun_prop)
  have h12 : Integrable (fun P ↦ f1 P + f2 P) (sphereSampleMeasure (Fin 3) d) := hint1.add hint2
  change ∫ P, (f1 P + f2 P) + f3 P ∂sphereSampleMeasure (Fin 3) d = 1 + 1 / (d : ℝ) ^ 2
  rw [integral_add h12 hint3, integral_add hint1 hint2]
  have hi1 : ∫ P, f1 P ∂sphereSampleMeasure (Fin 3) d = 1 := by
    simp [f1, integral_const]
  have hi2 : ∫ P, f2 P ∂sphereSampleMeasure (Fin 3) d = 0 := by
    dsimp [f2]
    rw [integral_const_mul]
    have hmid :
        ∫ P, ⟪(P 0 : EuclideanSpace ℝ (Fin d)), (P 1 : EuclideanSpace ℝ (Fin d))⟫_ℝ *
          ⟪(P 1 : EuclideanSpace ℝ (Fin d)), (P 2 : EuclideanSpace ℝ (Fin d))⟫_ℝ
          ∂sphereSampleMeasure (Fin 3) d = 0 := by
      refine integral_inner_mul_inner_of_ne ?_
      decide
    rw [hmid, mul_zero]
  have hi3 : ∫ P, f3 P ∂sphereSampleMeasure (Fin 3) d = 1 / (d : ℝ) ^ 2 := by
    dsimp [f3]
    rw [sphereSampleMeasure_eq_pi, ← TauCeti.integral_integral_update_pi _ (1 : Fin 3)
      (sphereSampleMeasure_eq_pi (Fin 3) d ▸ hint3)]
    have hinner (P : Fin 3 → sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
        ∫ y : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
          ⟪(Function.update P 1 y 0 : EuclideanSpace ℝ (Fin d)),
              (Function.update P 1 y 1 : EuclideanSpace ℝ (Fin d))⟫_ℝ *
            ⟪(Function.update P 1 y 1 : EuclideanSpace ℝ (Fin d)),
              (Function.update P 1 y 2 : EuclideanSpace ℝ (Fin d))⟫_ℝ *
            ⟪(Function.update P 1 y 2 : EuclideanSpace ℝ (Fin d)),
              (Function.update P 1 y 0 : EuclideanSpace ℝ (Fin d))⟫_ℝ
          ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) =
          ⟪(P 0 : EuclideanSpace ℝ (Fin d)), (P 2 : EuclideanSpace ℝ (Fin d))⟫_ℝ ^ 2 /
            (d : ℝ) := by
      have h01 : (0 : Fin 3) ≠ 1 := by decide
      have h21 : (2 : Fin 3) ≠ 1 := by decide
      simp only [Function.update_of_ne h01, Function.update_of_ne h21, Function.update_self]
      rw [integral_mul_const]
      have hswap : ∀ y : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
          ⟪(P 0 : EuclideanSpace ℝ (Fin d)), (y : EuclideanSpace ℝ (Fin d))⟫_ℝ *
            ⟪(y : EuclideanSpace ℝ (Fin d)), (P 2 : EuclideanSpace ℝ (Fin d))⟫_ℝ =
          ⟪(P 0 : EuclideanSpace ℝ (Fin d)), (y : EuclideanSpace ℝ (Fin d))⟫_ℝ *
            ⟪(P 2 : EuclideanSpace ℝ (Fin d)), (y : EuclideanSpace ℝ (Fin d))⟫_ℝ := fun y ↦ by
        rw [real_inner_comm (y : EuclideanSpace ℝ (Fin d)) (P 2 : EuclideanSpace ℝ (Fin d))]
      simp_rw [hswap]
      rw [TauCeti.Probability.integral_inner_mul_inner_uniformSphereMeasure,
        finrank_euclideanSpace_fin,
        real_inner_comm (P 2 : EuclideanSpace ℝ (Fin d)) (P 0 : EuclideanSpace ℝ (Fin d))]
      ring
    simp_rw [hinner]
    rw [integral_div, ← sphereSampleMeasure_eq_pi,
      integral_inner_sq_sphereSample (by decide : (0 : Fin 3) ≠ 2)]
    ring
  rw [hi1, hi2, add_zero, hi3]

end InnerProductMeanAndSecondOrderBias

end Papers.arxiv_2309_01360
