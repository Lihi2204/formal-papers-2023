module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piotr Michał Bies, Tomasz Cieślak,
   "Global-in-time regular unique solutions with positive temperature to the 1d
   thermoelasticity", arXiv:2303.12522, https://arxiv.org/abs/2303.12522. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_12522.BoxCalculus

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Higher-Dimensional Formal Fisher-Information Identity (`arXiv:2303.12522`)

This module formalizes the higher-dimensional formal Fisher-information identity stated in
Section 6 (`\label{eq_dim}`) of Bies and Cieślak (*Global-in-time regular unique solutions with
positive temperature to the 1d thermoelasticity*, `arXiv:2303.12522`), verified on periodic
hyperrectangles $B = \prod_{i=1}^d [a_i, b_i] \subset \mathbb{R}^d$.

## Main declarations

* `Papers.«arxiv-2303.12522».IsPeriodicSmoothSolutionND`: smooth periodic solution predicate on
  $[0, T] \times B$.
* `Papers.«arxiv-2303.12522».isPeriodicSmoothSolutionND_const_temp`: nontrivial equilibrium
  witness $u \equiv 0$, $\theta \equiv \theta_c > 0$.
* `Papers.«arxiv-2303.12522».higher_dim_fisher_identity`: Section 6 Proposition (`\label{eq_dim}`),
  time derivative of $\int_B (|\nabla\theta|^2/\theta + |\mathrm{div} u_t|^2 +
  |\nabla\mathrm{div} u|^2)\,dx$ along smooth periodic solutions to the $d$-dimensional
  minimal thermoelasticity system.

## Source correspondence

* `main.tex`:
  * System `\label{eq_dim}` and Section 6 Proposition: `higher_dim_fisher_identity`.

-/

public section
noncomputable section
namespace Papers.arxiv_2303_12522
open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace Interval Real Topology
/-! ### Smooth Periodic Solutions and Higher-Dimensional Fisher Identity -/

/-- Smooth periodic regular solution `(u, θ)` on `[0, T] × boxSet a b` for the higher-dimensional
system (`Section 6`, `\label{eq_dim}`). -/
@[expose] def IsPeriodicSmoothSolutionND {d : ℕ} (a b : Fin d → ℝ) (T μ : ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (θ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  IsClassicalSolutionND (boxSet a b) T μ u θ ∧
    ContDiff ℝ 3 (Function.uncurry θ) ∧
    (∀ t ∈ Icc 0 T,
      IsPeriodicOnBox a b (fun x ↦ θ t x) ∧
      (∀ i : Fin d, IsPeriodicOnBox a b (coordDeriv (fun x ↦ θ t x) i)) ∧
      (∀ i j : Fin d, IsPeriodicOnBox a b (coordDeriv (coordDeriv (fun x ↦ θ t x) i) j)) ∧
      (∀ k : Fin d, IsPeriodicOnBox a b (fun x ↦ deriv (fun s ↦ u s x) t k)) ∧
      (∀ k i : Fin d, IsPeriodicOnBox a b (coordDeriv (fun x ↦ u t x k) i)) ∧
      (∀ k i : Fin d, IsPeriodicOnBox a b (coordDeriv (fun x ↦ deriv (fun s ↦ u s x) t k) i)) ∧
      (∀ k i j : Fin d, IsPeriodicOnBox a b (coordDeriv (coordDeriv (fun x ↦ u t x k) i) j)))

/-- Uniform-temperature equilibrium `u ≡ 0`, `θ ≡ θ_c > 0` satisfies `IsPeriodicSmoothSolutionND`
for every hyperrectangle `boxSet a b` and `T, μ`. -/
theorem isPeriodicSmoothSolutionND_const_temp {d : ℕ} (a b : Fin d → ℝ) (T μ θc : ℝ)
    (hθ : 0 < θc) :
    IsPeriodicSmoothSolutionND a b T μ (fun _ _ ↦ 0) (fun _ _ ↦ θc) := by
  have hc0 : ∀ (c : ℝ) (y : EuclideanSpace ℝ (Fin d)), fderiv ℝ (fun _ ↦ c) y = 0 :=
    fun c y ↦ (hasFDerivAt_const c y).fderiv
  have hcd0 : ∀ (c : ℝ) (i : Fin d), coordDeriv (fun _ : EuclideanSpace ℝ (Fin d) ↦ c) i = 0 := by
    intro c i; ext y; rw [coordDeriv_def]; simp [hc0]
  have hcd_zero : ∀ i : Fin d, coordDeriv (0 : EuclideanSpace ℝ (Fin d) → ℝ) i = 0 := hcd0 0
  refine ⟨⟨contDiff_const, contDiff_const, fun _ _ _ _ ↦ hθ,
    fun t _ x _ i ↦ by rw [spatialLaplacian_def]; simp [hc0],
    fun t _ x _ ↦ by rw [spatialLaplacian_def, spatialDiv_def]; simp [hc0]⟩, contDiff_const,
    fun t _ ↦ ⟨fun _ _ ↦ rfl, fun i _ _ ↦ by simp [hcd0], fun i j _ _ ↦ by simp [hcd0, hcd_zero],
      fun _ _ _ ↦ by simp, fun k i _ _ ↦ by simp [hcd0],
      fun k i _ _ ↦ by rw [coordDeriv_def, coordDeriv_def]; simp [hc0],
      fun k i j _ _ ↦ by simp [hcd0, hcd_zero]⟩⟩

private lemma fderiv_prod_dir_sp {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ × EuclideanSpace ℝ (Fin d) → E} (hg : ContDiff ℝ 1 g)
    (s : ℝ) (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    fderiv ℝ (fun y ↦ g (s, y)) x (EuclideanSpace.single i 1) =
      fderiv ℝ g (s, x) (0, EuclideanSpace.single i 1) := by
  have hd1 := ((hg.differentiable one_ne_zero (s, x)).hasFDerivAt.comp x
    ((hasFDerivAt_const s x).prodMk (hasFDerivAt_id x)))
  have hd2 := ((hg.comp ((contDiff_const (c := s)).prodMk contDiff_id)).differentiable
    one_ne_zero x).hasFDerivAt
  have heq := congrArg (fun L : EuclideanSpace ℝ (Fin d) →L[ℝ] E ↦ L (EuclideanSpace.single i 1))
    (hd1.unique hd2)
  exact heq.symm

private lemma deriv_prod_time_eq {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ × EuclideanSpace ℝ (Fin d) → E} (hg : ContDiff ℝ 1 g)
    (s : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    deriv (fun r ↦ g (r, x)) s = fderiv ℝ g (s, x) (1, 0) := by
  have hd := ((hg.differentiable one_ne_zero (s, x)).hasFDerivAt.comp s
    ((hasDerivAt_id' s).prodMk (hasDerivAt_const s x))).hasDerivAt
  have h2 : (fderiv ℝ g (s, x) ∘SL (ContinuousLinearMap.toSpanSingleton ℝ 1).prod
      (ContinuousLinearMap.toSpanSingleton ℝ 0)) 1 = fderiv ℝ g (s, x) (1, 0) := by simp
  rw [← h2]; exact hd.deriv

private lemma integral_box_finset_sum {d : ℕ} {a b : Fin d → ℝ} {ι : Type*} (s : Finset ι)
    {f : ι → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ∀ i ∈ s, IntegrableOn (f i) (boxSet a b) volume) :
    (∫ x in boxSet a b, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in boxSet a b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    have hs_mem : ∀ j ∈ s, IntegrableOn (f j) (boxSet a b) volume :=
      fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    have hs_int : IntegrableOn (fun x ↦ ∑ j ∈ s, f j x) (boxSet a b) volume := by
      clear ih hf hi i; revert hs_mem
      induction s using Finset.induction_on with
      | empty => intro _; simp
      | insert j t hj iht =>
        intro hs_mem; simp only [Finset.sum_insert hj]
        exact (hs_mem j (Finset.mem_insert_self j t)).add
          (iht fun k hk ↦ hs_mem k (Finset.mem_insert_of_mem hk))
    rw [integral_add (hf i (Finset.mem_insert_self i s)) hs_int, ih hs_mem]

private lemma coordDeriv_finset_sum {d : ℕ} {ι : Type*} (s : Finset ι)
    {f : ι → EuclideanSpace ℝ (Fin d) → ℝ} (j : Fin d) (x : EuclideanSpace ℝ (Fin d))
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) x) :
    coordDeriv (fun y ↦ ∑ i ∈ s, f i y) j x = ∑ i ∈ s, coordDeriv (f i) j x := by
  classical
  revert hf
  induction s using Finset.induction_on with
  | empty => intro _; rw [coordDeriv_def]; simp
  | insert i s hi ih =>
    intro hf
    simp only [Finset.sum_insert hi, coordDeriv_def]
    have hd1 := (hf i (Finset.mem_insert_self i s)).hasFDerivAt
    have hs_mem : ∀ k ∈ s, DifferentiableAt ℝ (f k) x :=
      fun k hk ↦ hf k (Finset.mem_insert_of_mem hk)
    have hd2 : DifferentiableAt ℝ (fun y ↦ ∑ k ∈ s, f k y) x := by
      clear ih hf hd1 i hi
      revert hs_mem
      induction s using Finset.induction_on with
      | empty => intro _; simp
      | insert a t ha iha =>
        intro hs_mem
        have hsum : (fun y ↦ ∑ k ∈ insert a t, f k y) = fun y ↦ f a y + ∑ k ∈ t, f k y := by
          ext y; simp [Finset.sum_insert ha]
        rw [hsum]
        exact (hs_mem a (Finset.mem_insert_self a t)).add
          (iha fun b hb ↦ hs_mem b (Finset.mem_insert_of_mem hb))
    change (fderiv ℝ (f i + fun y ↦ ∑ k ∈ s, f k y) x) (EuclideanSpace.single j 1) = _
    rw [(hd1.add hd2.hasFDerivAt).fderiv, add_apply]
    congr 1
    exact ih hs_mem

private lemma continuousOn_finset_sum {α ι : Type*} [TopologicalSpace α] {s : Set α}
    (I : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ I, ContinuousOn (f i) s) :
    ContinuousOn (fun x ↦ ∑ i ∈ I, f i x) s := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert i I hi ih =>
    have heq : (fun x ↦ ∑ j ∈ insert i I, f j x) = fun x ↦ f i x + ∑ j ∈ I, f j x := by
      ext x; simp [Finset.sum_insert hi]
    rw [heq]
    exact (hf i (Finset.mem_insert_self i I)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma integral_div_u_sp_deriv_eq {d : ℕ} {a b : Fin d → ℝ}
    (hab : ∀ i : Fin d, a i < b i) (t : ℝ)
    {u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hu3 : ContDiff ℝ 3 (Function.uncurry u))
    (hper_u2 : ∀ k i j : Fin d, IsPeriodicOnBox a b (coordDeriv (coordDeriv (fun x ↦ u t x k) i) j))
    (div_u_sp div_u_sp_t : Fin d → ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (hdiv_u_sp_eq : ∀ s x j,
      coordDeriv (fun y ↦ spatialDiv (fun z ↦ u s z) y) j x = div_u_sp j (s, x))
    (div_v : EuclideanSpace ℝ (Fin d) → ℝ) (hdiv_v_c1 : ContDiff ℝ 1 div_v)
    (hper_div_v : IsPeriodicOnBox a b div_v)
    (hdiv_u_sp_t_comm : ∀ j x, div_u_sp_t j (t, x) = coordDeriv div_v j x) :
    (∫ x in boxSet a b, ∑ j : Fin d, 2 * div_u_sp j (t, x) * div_u_sp_t j (t, x)) =
      2 * ∑ i : Fin d, ∫ x in boxSet a b,
        coordDeriv div_v i x * spatialLaplacian (fun z ↦ u t z i) x := by
  have hdiv_v_diff : Differentiable ℝ div_v := hdiv_v_c1.differentiable one_ne_zero
  have hdiv_v_i_c0 : ∀ i : Fin d, ContDiff ℝ 0 (coordDeriv div_v i) := fun i ↦
    ((hdiv_v_c1.fderiv_right (m := 0) le_rfl).clm_apply contDiff_const)
  have hu_sp_c3 : ContDiff ℝ 3 (fun z ↦ u t z) :=
    hu3.comp (contDiff_const.prodMk contDiff_id)
  have hu_coord_c3 : ∀ i : Fin d, ContDiff ℝ 3 (fun z ↦ u t z i) := fun i ↦
    (contDiff_euclid_apply hu3 i).comp (contDiff_const.prodMk contDiff_id)
  have hdiv_u_eq : (fun y ↦ spatialDiv (fun z ↦ u t z) y) =
      fun y ↦ ∑ i : Fin d, coordDeriv (fun z ↦ u t z i) i y := by
    ext y; simp only [spatialDiv_def, coordDeriv_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hd := (euclidCoordCLM i).hasFDerivAt.comp y
      ((hu_sp_c3.differentiable (by decide) y).hasFDerivAt)
    have hcomp_eq : (⇑(euclidCoordCLM i) ∘ fun z ↦ u t z) = fun z ↦ u t z i :=
      funext fun z ↦ euclidCoordCLM_apply i (u t z)
    have h1 := congrArg
      (fun L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ ↦ L (EuclideanSpace.single i 1))
      hd.fderiv.symm
    rw [hcomp_eq] at h1
    simpa only [ContinuousLinearMap.coe_comp, Function.comp_apply,
      euclidCoordCLM_apply] using h1
  have hdiv_u_c2 : ContDiff ℝ 2 (fun y ↦ spatialDiv (fun z ↦ u t z) y) := by
    rw [hdiv_u_eq]
    exact ContDiff.sum fun i _ ↦
      ((hu_coord_c3 i).fderiv_right (m := 2) (by decide)).clm_apply contDiff_const
  have hdiv_u_j_eq : ∀ j y, div_u_sp j (t, y) =
      coordDeriv (fun z ↦ spatialDiv (fun w ↦ u t w) z) j y := fun j y ↦
    (hdiv_u_sp_eq t y j).symm
  have hdiv_u_j_c1 : ∀ j, ContDiff ℝ 1 (fun y ↦ div_u_sp j (t, y)) := fun j ↦ by
    have heq : (fun y ↦ div_u_sp j (t, y)) =
        coordDeriv (fun z ↦ spatialDiv (fun w ↦ u t w) z) j :=
      funext (hdiv_u_j_eq j)
    rw [heq]
    exact (hdiv_u_c2.fderiv_right (m := 1) le_rfl).clm_apply contDiff_const
  have hdiv_u_jj_c0 : ∀ j, ContDiff ℝ 0 (coordDeriv (fun y ↦ div_u_sp j (t, y)) j) := fun j ↦
    ((hdiv_u_j_c1 j).fderiv_right (m := 0) le_rfl).clm_apply contDiff_const
  have hper_div_u_j : ∀ j, IsPeriodicOnBox a b (fun y ↦ div_u_sp j (t, y)) := by
    intro j k x
    dsimp only
    rw [hdiv_u_j_eq j, hdiv_u_j_eq j, hdiv_u_eq]
    rw [coordDeriv_finset_sum Finset.univ
        (f := fun i y ↦ coordDeriv (fun z ↦ u t z i) i y) j _ (fun i _ ↦
          (((hu_coord_c3 i).of_le (by decide)).fderiv_right (m := 1) le_rfl |>.clm_apply
            contDiff_const |>.differentiable one_ne_zero _)),
      coordDeriv_finset_sum Finset.univ
        (f := fun i y ↦ coordDeriv (fun z ↦ u t z i) i y) j _ (fun i _ ↦
          (((hu_coord_c3 i).of_le (by decide)).fderiv_right (m := 1) le_rfl |>.clm_apply
            contDiff_const |>.differentiable one_ne_zero _))]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact hper_u2 i i j k x
  have hibp_div_u : ∀ j : Fin d,
      (∫ x in boxSet a b, div_u_sp j (t, x) * coordDeriv div_v j x) =
        -(∫ x in boxSet a b, coordDeriv (fun y ↦ div_u_sp j (t, y)) j x * div_v x) :=
    fun j ↦ integral_box_mul_fderiv_eq_neg hab
      (f := fun y ↦ div_u_sp j (t, y)) (g := div_v)
      (fun x _ ↦ ((hdiv_u_j_c1 j).differentiable one_ne_zero x).hasFDerivAt)
      (fun x _ ↦ (hdiv_v_diff x).hasFDerivAt)
      (hdiv_u_j_c1 j).continuous.continuousOn hdiv_v_c1.continuous.continuousOn j
      (hdiv_u_jj_c0 j).continuous.continuousOn (hdiv_v_i_c0 j).continuous.continuousOn
      (hper_div_u_j j) hper_div_v
  have hlap_i_c1 : ∀ i : Fin d, ContDiff ℝ 1 (fun z ↦ spatialLaplacian (fun w ↦ u t w i) z) :=
    fun i ↦ ContDiff.sum fun j _ ↦
      (((hu_coord_c3 i).fderiv_right (m := 2) (by decide)).clm_apply contDiff_const |>.fderiv_right
        (m := 1) le_rfl |>.clm_apply contDiff_const)
  have hlap_ij_c0 : ∀ i j : Fin d,
      ContDiff ℝ 0 (coordDeriv (fun z ↦ spatialLaplacian (fun w ↦ u t w i) z) j) :=
    fun i j ↦ ((hlap_i_c1 i).fderiv_right (m := 0) le_rfl).clm_apply contDiff_const
  have hper_lap_i : ∀ i : Fin d,
      IsPeriodicOnBox a b (fun z ↦ spatialLaplacian (fun w ↦ u t w i) z) := by
    intro i k x
    simp only [spatialLaplacian_def]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact hper_u2 i j j k x
  have hibp_lap_i : ∀ i : Fin d,
      (∫ x in boxSet a b,
        coordDeriv (fun z ↦ spatialLaplacian (fun w ↦ u t w i) z) i x * div_v x) =
        -(∫ x in boxSet a b,
          spatialLaplacian (fun w ↦ u t w i) x * coordDeriv div_v i x) := fun i ↦ by
    have h0 := integral_box_mul_fderiv_eq_neg hab
      (f := fun z ↦ spatialLaplacian (fun w ↦ u t w i) z) (g := div_v)
      (fun x _ ↦ ((hlap_i_c1 i).differentiable one_ne_zero x).hasFDerivAt)
      (fun x _ ↦ (hdiv_v_diff x).hasFDerivAt)
      (hlap_i_c1 i).continuous.continuousOn hdiv_v_c1.continuous.continuousOn i
      (hlap_ij_c0 i i).continuous.continuousOn (hdiv_v_i_c0 i).continuous.continuousOn
      (hper_lap_i i) hper_div_v
    change (∫ x in boxSet a b,
        spatialLaplacian (fun w ↦ u t w i) x * coordDeriv div_v i x) =
      -(∫ x in boxSet a b,
        coordDeriv (fun z ↦ spatialLaplacian (fun w ↦ u t w i) z) i x * div_v x) at h0
    linarith
  have hcomm_lap_div : ∀ x,
      (∑ j : Fin d, coordDeriv (fun y ↦ div_u_sp j (t, y)) j x) =
        ∑ i : Fin d, coordDeriv (fun z ↦ spatialLaplacian (fun w ↦ u t w i) z) i x := by
    intro x
    have hterm : ∀ j : Fin d, coordDeriv (fun y ↦ div_u_sp j (t, y)) j x =
        ∑ i : Fin d, coordDeriv (coordDeriv (coordDeriv (fun w ↦ u t w i) i) j) j x := by
      intro j
      have heq_f : (fun y ↦ div_u_sp j (t, y)) =
          fun y ↦ ∑ i : Fin d, coordDeriv (coordDeriv (fun w ↦ u t w i) i) j y := by
        ext y
        rw [hdiv_u_j_eq j y, hdiv_u_eq]
        exact coordDeriv_finset_sum Finset.univ j y fun i _ ↦
          (((hu_coord_c3 i).of_le (by decide)).fderiv_right (m := 1) le_rfl |>.clm_apply
            contDiff_const |>.differentiable one_ne_zero y)
      rw [heq_f]
      exact coordDeriv_finset_sum Finset.univ j x fun i _ ↦
        (((hu_coord_c3 i).fderiv_right (m := 2) (by decide)).clm_apply
          contDiff_const |>.fderiv_right (m := 1) le_rfl |>.clm_apply
          contDiff_const |>.differentiable one_ne_zero x)
    have hterm2 : ∀ i : Fin d,
        coordDeriv (fun z ↦ spatialLaplacian (fun w ↦ u t w i) z) i x =
          ∑ j : Fin d, coordDeriv (coordDeriv (coordDeriv (fun w ↦ u t w i) j) j) i x := by
      intro i
      have hlap_f : (fun z ↦ spatialLaplacian (fun w ↦ u t w i) z) =
          fun z ↦ ∑ j : Fin d, coordDeriv (coordDeriv (fun w ↦ u t w i) j) j z := rfl
      rw [hlap_f]
      exact coordDeriv_finset_sum Finset.univ i x fun j _ ↦
        (((hu_coord_c3 i).fderiv_right (m := 2) (by decide)).clm_apply
          contDiff_const |>.fderiv_right (m := 1) le_rfl |>.clm_apply
          contDiff_const |>.differentiable one_ne_zero x)
    simp_rw [hterm, hterm2]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hc_j : ContDiff ℝ 2 (coordDeriv (fun w ↦ u t w i) j) :=
      ((hu_coord_c3 i).fderiv_right (m := 2) (by decide)).clm_apply contDiff_const
    have h1 : coordDeriv (coordDeriv (coordDeriv (fun w ↦ u t w i) i) j) j x =
        coordDeriv (coordDeriv (coordDeriv (fun w ↦ u t w i) j) i) j x := by
      congr 1; ext y; exact coordDeriv_comm ((hu_coord_c3 i).of_le (by decide)) i j y
    rw [h1, coordDeriv_comm hc_j i j x]
  have hcongr3 : EqOn (fun x ↦ ∑ j : Fin d, 2 * div_u_sp j (t, x) * div_u_sp_t j (t, x))
      (fun x ↦ 2 * ∑ j : Fin d, div_u_sp j (t, x) * coordDeriv div_v j x) (boxSet a b) := by
    intro x _
    dsimp only
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hdiv_u_sp_t_comm j x]; ring
  rw [setIntegral_congr_fun (isCompact_boxSet a b).measurableSet hcongr3,
    integral_const_mul,
    integral_box_finset_sum (f := fun j x ↦ div_u_sp j (t, x) * coordDeriv div_v j x)
      Finset.univ (fun j _ ↦ ((hdiv_u_j_c1 j).continuous.mul
        (hdiv_v_i_c0 j).continuous).continuousOn.integrableOn_compact (isCompact_boxSet a b))]
  simp_rw [hibp_div_u, Finset.sum_neg_distrib]
  rw [← integral_box_finset_sum
    (f := fun j x ↦ coordDeriv (fun y ↦ div_u_sp j (t, y)) j x * div_v x)
    Finset.univ (fun j _ ↦ ((hdiv_u_jj_c0 j).continuous.mul
      hdiv_v_c1.continuous).continuousOn.integrableOn_compact (isCompact_boxSet a b))]
  have hcongr_swap :
      EqOn (fun x ↦ ∑ j : Fin d, coordDeriv (fun y ↦ div_u_sp j (t, y)) j x * div_v x)
        (fun x ↦ ∑ i : Fin d,
          coordDeriv (fun z ↦ spatialLaplacian (fun w ↦ u t w i) z) i x * div_v x)
        (boxSet a b) := fun x _ ↦ by
    dsimp only; rw [← Finset.sum_mul, hcomm_lap_div x, Finset.sum_mul]
  rw [setIntegral_congr_fun (isCompact_boxSet a b).measurableSet hcongr_swap,
    integral_box_finset_sum
      (f := fun i x ↦ coordDeriv (fun z ↦ spatialLaplacian (fun w ↦ u t w i) z) i x * div_v x)
      Finset.univ (fun i _ ↦
        ((hlap_ij_c0 i i).continuous.mul hdiv_v_c1.continuous).continuousOn.integrableOn_compact
          (isCompact_boxSet a b))]
  simp_rw [hibp_lap_i, Finset.sum_neg_distrib, neg_neg]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦
    setIntegral_congr_fun (isCompact_boxSet a b).measurableSet fun y _ ↦ mul_comm _ _

/-- **Section 6 Proposition (`\label{eq_dim}`):** Exact time-derivative identity for the
higher-dimensional Fisher-information functional
$$F_d(t) = \int_B \frac{|\nabla\theta|^2}{\theta}\,dx + \int_B |\mathrm{div}(u_t)|^2\,dx
  + \int_B |\nabla \mathrm{div} u|^2\,dx$$
along smooth periodic solutions $(u, \theta)$ to the $d$-dimensional minimal thermoelasticity
system on $B = \prod_{i=1}^d [a_i, b_i]$. -/
theorem higher_dim_fisher_identity {d : ℕ} {a b : Fin d → ℝ}
    (hab : ∀ i : Fin d, a i < b i) {T μ : ℝ} (hT : 0 < T)
    {u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {θ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsol : IsPeriodicSmoothSolutionND a b T μ u θ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivAt
      (fun s ↦
        (∫ x in boxSet a b,
          (∑ i : Fin d, coordDeriv (fun y ↦ θ s y) i x ^ 2) / θ s x) +
        (∫ x in boxSet a b, spatialDiv (fun y ↦ deriv (fun r ↦ u r y) s) x ^ 2) +
        (∫ x in boxSet a b,
          ∑ i : Fin d, coordDeriv (fun y ↦ spatialDiv (fun z ↦ u s z) y) i x ^ 2))
      (2 * (-(∫ x in boxSet a b, θ t x *
          ∑ i : Fin d, ∑ j : Fin d,
            coordDeriv (coordDeriv (fun y ↦ Real.log (θ t y)) i) j x ^ 2) +
        (μ / 2 : ℝ) * (∫ x in boxSet a b,
          ((∑ i : Fin d, coordDeriv (fun y ↦ θ t y) i x ^ 2) / θ t x) *
            spatialDiv (fun y ↦ deriv (fun s ↦ u s y) t) x))) t := by
  have : IsFiniteMeasure (volume.restrict (boxSet a b)) := isFiniteMeasure_boxSet a b
  let U : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := Function.uncurry u
  let Θ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := Function.uncurry θ
  have hu3 : ContDiff ℝ 3 U := hsol.1.1; have hθ3 : ContDiff ℝ 3 Θ := hsol.2.1
  have hpos := hsol.1.2.2.1; have hmom := hsol.1.2.2.2.1; have hent := hsol.1.2.2.2.2
  obtain ⟨hper_θ, hper_θ1, hper_θ2, hper_ut, hper_u1, hper_ut1, hper_u2⟩ := hsol.2.2 t ht
  obtain ⟨U_open, V_open, hU_open, _, ht_U, hbox_V, hUV_pos⟩ :=
    generalized_tube_lemma (isCompact_singleton (x := t)) (isCompact_boxSet a b)
      (isOpen_lt continuous_const hθ3.continuous)
      (by
        rintro ⟨s, x⟩ ⟨hs_mem, hx_mem⟩
        rw [mem_singleton_iff] at hs_mem
        subst hs_mem
        exact hpos s ht x hx_mem)
  obtain ⟨δ₀, hδ₀, hball_U⟩ := Metric.isOpen_iff.mp hU_open t (ht_U (mem_singleton t))
  let δ : ℝ := δ₀ / 2
  have hδ : 0 < δ := half_pos hδ₀
  have hbox_pos : ∀ p ∈ Icc (t - δ) (t + δ) ×ˢ boxSet a b, 0 < Θ p := by
    intro p hp
    have h1 : p.1 ∈ Metric.ball t δ₀ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      have hδ_le : δ ≤ δ₀ / 2 := le_rfl
      exact ⟨by linarith [hp.1.1, hδ_le], by linarith [hp.1.2, hδ_le]⟩
    exact hUV_pos ⟨hball_U h1, hbox_V hp.2⟩
  -- Define product-level partial derivatives
  let θ_time : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun p ↦ fderiv ℝ Θ p (1, 0)
  let θ_sp : Fin d → ℝ × EuclideanSpace ℝ (Fin d) → ℝ :=
    fun i p ↦ fderiv ℝ Θ p (0, EuclideanSpace.single i 1)
  let θ_sp_t : Fin d → ℝ × EuclideanSpace ℝ (Fin d) → ℝ :=
    fun i p ↦ fderiv ℝ (θ_sp i) p (1, 0)
  let u_time : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun p ↦ fderiv ℝ U p (1, 0)
  let div_ut : ℝ × EuclideanSpace ℝ (Fin d) → ℝ :=
    fun p ↦ ∑ i : Fin d, fderiv ℝ u_time p (0, EuclideanSpace.single i 1) i
  let div_ut_t : ℝ × EuclideanSpace ℝ (Fin d) → ℝ :=
    fun p ↦ fderiv ℝ div_ut p (1, 0)
  let div_u_sp : Fin d → ℝ × EuclideanSpace ℝ (Fin d) → ℝ :=
    fun j p ↦ fderiv ℝ (fun q ↦ ∑ i : Fin d, fderiv ℝ U q (0, EuclideanSpace.single i 1) i) p
      (0, EuclideanSpace.single j 1)
  let div_u_sp_t : Fin d → ℝ × EuclideanSpace ℝ (Fin d) → ℝ :=
    fun j p ↦ fderiv ℝ (div_u_sp j) p (1, 0)
  -- Smoothness of product partial derivatives
  have hθ_time_c2 : ContDiff ℝ 2 θ_time :=
    (hθ3.fderiv_right (m := 2) (by decide)).clm_apply contDiff_const
  have hθ_sp_c2 : ∀ i, ContDiff ℝ 2 (θ_sp i) := fun i ↦
    (hθ3.fderiv_right (m := 2) (by decide)).clm_apply contDiff_const
  have hθ_sp_t_c1 : ∀ i, ContDiff ℝ 1 (θ_sp_t i) := fun i ↦
    ((hθ_sp_c2 i).fderiv_right (m := 1) le_rfl).clm_apply contDiff_const
  have hu_time_c2 : ContDiff ℝ 2 u_time :=
    (hu3.fderiv_right (m := 2) (by decide)).clm_apply contDiff_const
  have hdiv_ut_c1 : ContDiff ℝ 1 div_ut :=
    ContDiff.sum fun i _ ↦
      contDiff_euclid_apply (((hu_time_c2.fderiv_right (m := 1) le_rfl).clm_apply contDiff_const)) i
  have hdiv_ut_t_c0 : ContDiff ℝ 0 div_ut_t :=
    (hdiv_ut_c1.fderiv_right (m := 0) le_rfl).clm_apply contDiff_const
  have hdiv_u_c2 : ContDiff ℝ 2
      (fun q ↦ ∑ i : Fin d, fderiv ℝ U q (0, EuclideanSpace.single i 1) i) :=
    ContDiff.sum fun i _ ↦
      contDiff_euclid_apply (((hu3.fderiv_right (m := 2) (by decide)).clm_apply contDiff_const)) i
  have hdiv_u_sp_c1 : ∀ j, ContDiff ℝ 1 (div_u_sp j) := fun j ↦
    (hdiv_u_c2.fderiv_right (m := 1) le_rfl).clm_apply contDiff_const
  have hdiv_u_sp_t_c0 : ∀ j, ContDiff ℝ 0 (div_u_sp_t j) := fun j ↦
    ((hdiv_u_sp_c1 j).fderiv_right (m := 0) le_rfl).clm_apply contDiff_const
  -- Slice equalities linking product derivatives to `deriv` and `coordDeriv`
  have hθ_sp_eq : ∀ s x i, coordDeriv (fun y ↦ θ s y) i x = θ_sp i (s, x) := fun s x i ↦
    fderiv_prod_dir_sp (hθ3.of_le (by decide)) s x i
  have hθ_time_eq : ∀ s x, deriv (fun r ↦ θ r x) s = θ_time (s, x) := fun s x ↦
    deriv_prod_time_eq (hθ3.of_le (by decide)) s x
  have hu_time_eq : ∀ s x, deriv (fun r ↦ u r x) s = u_time (s, x) := fun s x ↦
    deriv_prod_time_eq (hu3.of_le (by decide)) s x
  have hdiv_ut_eq : ∀ s x, spatialDiv (fun y ↦ deriv (fun r ↦ u r y) s) x = div_ut (s, x) := by
    intro s x
    simp only [spatialDiv_def, div_ut]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have heq_u : (fun y ↦ deriv (fun r ↦ u r y) s) = fun y ↦ u_time (s, y) := funext (hu_time_eq s)
    rw [heq_u]
    exact congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i)
      (fderiv_prod_dir_sp (hu_time_c2.of_le (by decide)) s x i)
  have hdiv_u_sp_eq : ∀ s x j,
      coordDeriv (fun y ↦ spatialDiv (fun z ↦ u s z) y) j x = div_u_sp j (s, x) := by
    intro s x j
    have hdiv_s : (fun y ↦ spatialDiv (fun z ↦ u s z) y) =
        fun y ↦ ∑ i : Fin d, fderiv ℝ U (s, y) (0, EuclideanSpace.single i 1) i := by
      ext y; simp only [spatialDiv_def]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      exact congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i)
        (fderiv_prod_dir_sp (hu3.of_le (by decide)) s y i)
    rw [coordDeriv_def, hdiv_s]
    exact fderiv_prod_dir_sp (hdiv_u_c2.of_le (by decide)) s x j
  -- Rewrite the three time-dependent integrals in terms of product functions
  have hfn1 : ∀ s, (∫ x in boxSet a b,
      (∑ i : Fin d, coordDeriv (fun y ↦ θ s y) i x ^ 2) / θ s x) =
      ∫ x in boxSet a b, (∑ i : Fin d, θ_sp i (s, x) ^ 2) / Θ (s, x) := by
    intro s; refine setIntegral_congr_fun (isCompact_boxSet a b).measurableSet fun x _ ↦ ?_
    simp [hθ_sp_eq, Θ]
  have hfn2 : ∀ s, (∫ x in boxSet a b, spatialDiv (fun y ↦ deriv (fun r ↦ u r y) s) x ^ 2) =
      ∫ x in boxSet a b, div_ut (s, x) ^ 2 := by
    intro s; refine setIntegral_congr_fun (isCompact_boxSet a b).measurableSet fun x _ ↦ ?_
    rw [hdiv_ut_eq]
  have hfn3 : ∀ s, (∫ x in boxSet a b,
      ∑ j : Fin d, coordDeriv (fun y ↦ spatialDiv (fun z ↦ u s z) y) j x ^ 2) =
      ∫ x in boxSet a b, ∑ j : Fin d, div_u_sp j (s, x) ^ 2 := by
    intro s; refine setIntegral_congr_fun (isCompact_boxSet a b).measurableSet fun x _ ↦ ?_
    simp [hdiv_u_sp_eq]
  have hfn_tot : (fun s ↦
        (∫ x in boxSet a b, (∑ i : Fin d, coordDeriv (fun y ↦ θ s y) i x ^ 2) / θ s x) +
        (∫ x in boxSet a b, spatialDiv (fun y ↦ deriv (fun r ↦ u r y) s) x ^ 2) +
        (∫ x in boxSet a b,
          ∑ i : Fin d, coordDeriv (fun y ↦ spatialDiv (fun z ↦ u s z) y) i x ^ 2)) =
      fun s ↦
        (∫ x in boxSet a b, (∑ i : Fin d, θ_sp i (s, x) ^ 2) / Θ (s, x)) +
        (∫ x in boxSet a b, div_ut (s, x) ^ 2) +
        (∫ x in boxSet a b, ∑ j : Fin d, div_u_sp j (s, x) ^ 2) := by
    ext s; rw [hfn1 s, hfn2 s, hfn3 s]
  rw [hfn_tot]
  -- Parametric derivatives at `t` for the three integrals
  let G₁ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ :=
    fun p ↦ (∑ i : Fin d, θ_sp i p ^ 2) / Θ p
  let G₁' : ℝ × EuclideanSpace ℝ (Fin d) → ℝ :=
    fun p ↦ ((2 * ∑ i : Fin d, θ_sp i p * θ_sp_t i p) * Θ p -
      (∑ i : Fin d, θ_sp i p ^ 2) * θ_time p) / Θ p ^ 2
  have hI1 : HasDerivAt (fun s ↦ ∫ x in boxSet a b, G₁ (s, x))
      (∫ x in boxSet a b, G₁' (t, x)) t := by
    refine hasDerivAt_integral_box_param hδ ?_ ?_ (fun s hs x hx ↦ ?_)
    · exact (continuousOn_finset_sum Finset.univ fun i _ ↦
          ((hθ_sp_c2 i).continuous.pow 2).continuousOn).div
        hθ3.continuous.continuousOn (fun p hp ↦ (hbox_pos p hp).ne')
    · have hnum : ContinuousOn (fun p ↦
          (2 * ∑ i : Fin d, θ_sp i p * θ_sp_t i p) * Θ p -
            (∑ i : Fin d, θ_sp i p ^ 2) * θ_time p)
          (Icc (t - δ) (t + δ) ×ˢ boxSet a b) :=
        (((continuousOn_const.mul (continuousOn_finset_sum Finset.univ fun i _ ↦
          ((hθ_sp_c2 i).continuous.mul (hθ_sp_t_c1 i).continuous).continuousOn)).mul
            hθ3.continuous.continuousOn).sub
          ((continuousOn_finset_sum Finset.univ fun i _ ↦
            ((hθ_sp_c2 i).continuous.pow 2).continuousOn).mul hθ_time_c2.continuous.continuousOn))
      exact hnum.div (hθ3.continuous.pow 2).continuousOn
        (fun p hp ↦ pow_ne_zero 2 (hbox_pos p hp).ne')
    · have hp_pos : 0 < Θ (s, x) := hbox_pos (s, x) ⟨Ioo_subset_Icc_self hs, hx⟩
      have hd_sum : HasDerivAt (fun r ↦ ∑ i : Fin d, θ_sp i (r, x) ^ 2)
          (2 * ∑ i : Fin d, θ_sp i (s, x) * θ_sp_t i (s, x)) s := by
        have hsum0 := HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦
          (((hθ_sp_c2 i).differentiable (by decide) (s, x)).hasFDerivAt.comp s
            ((hasDerivAt_id' s).prodMk (hasDerivAt_const s x))).hasDerivAt.pow 2
        refine hsum0.congr_deriv ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        dsimp only [Function.comp_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.prod_apply, ContinuousLinearMap.toSpanSingleton_apply,
          one_smul, zero_smul, θ_sp_t]; norm_num; ring
      have hd_Θ : HasDerivAt (fun r ↦ Θ (r, x)) (θ_time (s, x)) s := by
        refine (((hθ3.differentiable (by decide) (s, x)).hasFDerivAt.comp s
          ((hasDerivAt_id' s).prodMk (hasDerivAt_const s x))).hasDerivAt).congr_deriv ?_
        simp [θ_time]
      exact hd_sum.div hd_Θ hp_pos.ne'
  have hI2 : HasDerivAt (fun s ↦ ∫ x in boxSet a b, div_ut (s, x) ^ 2)
      (∫ x in boxSet a b, 2 * div_ut (t, x) * div_ut_t (t, x)) t := by
    refine hasDerivAt_integral_box_param
      (G := fun p ↦ div_ut p ^ 2) (G' := fun p ↦ 2 * div_ut p * div_ut_t p) hδ
      ((hdiv_ut_c1.continuous.pow 2).continuousOn)
      (((continuous_const.mul hdiv_ut_c1.continuous).mul hdiv_ut_t_c0.continuous).continuousOn)
      (fun s _ x _ ↦ ?_)
    have h0 := ((hdiv_ut_c1.differentiable one_ne_zero (s, x)).hasFDerivAt.comp s
      ((hasDerivAt_id' s).prodMk (hasDerivAt_const s x))).hasDerivAt.pow 2
    refine h0.congr_deriv ?_
    dsimp only [Function.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.toSpanSingleton_apply,
      one_smul, zero_smul, div_ut_t]; norm_num
  have hI3 : HasDerivAt (fun s ↦ ∫ x in boxSet a b, ∑ j : Fin d, div_u_sp j (s, x) ^ 2)
      (∫ x in boxSet a b, ∑ j : Fin d, 2 * div_u_sp j (t, x) * div_u_sp_t j (t, x)) t := by
    refine hasDerivAt_integral_box_param
      (G := fun p ↦ ∑ j : Fin d, div_u_sp j p ^ 2)
      (G' := fun p ↦ ∑ j : Fin d, 2 * div_u_sp j p * div_u_sp_t j p) hδ
      ((ContDiff.sum fun j _ ↦ (hdiv_u_sp_c1 j).pow 2).continuous.continuousOn)
      (continuousOn_finset_sum Finset.univ fun j _ ↦
        (((continuous_const.mul (hdiv_u_sp_c1 j).continuous).mul
          (hdiv_u_sp_t_c0 j).continuous)).continuousOn)
      (fun s _ x _ ↦ ?_)
    have hsum0 := HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦
      (((hdiv_u_sp_c1 j).differentiable one_ne_zero (s, x)).hasFDerivAt.comp s
        ((hasDerivAt_id' s).prodMk (hasDerivAt_const s x))).hasDerivAt.pow 2
    refine hsum0.congr_deriv ?_; refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [Function.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.toSpanSingleton_apply,
      one_smul, zero_smul, div_u_sp_t]; norm_num
  let θ_s : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ θ t x
  let θ_i : Fin d → EuclideanSpace ℝ (Fin d) → ℝ := fun i ↦ coordDeriv θ_s i
  let θ_ij : Fin d → Fin d → EuclideanSpace ℝ (Fin d) → ℝ := fun i j ↦ coordDeriv (θ_i i) j
  let θ_ijk : Fin d → Fin d → Fin d → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun i j k ↦ coordDeriv (θ_ij i j) k
  let Δθ : EuclideanSpace ℝ (Fin d) → ℝ := spatialLaplacian θ_s
  let v_s : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun x ↦ deriv (fun r ↦ u r x) t
  let div_v : EuclideanSpace ℝ (Fin d) → ℝ := spatialDiv v_s
  have hθ_s_c3 : ContDiff ℝ 3 θ_s := hθ3.comp (contDiff_const.prodMk contDiff_id)
  have hθ_i_c2 : ∀ i, ContDiff ℝ 2 (θ_i i) := fun i ↦
    (hθ_s_c3.fderiv_right (m := 2) (by decide)).clm_apply contDiff_const
  have hθ_ij_c1 : ∀ i j, ContDiff ℝ 1 (θ_ij i j) := fun i j ↦
    ((hθ_i_c2 i).fderiv_right (m := 1) le_rfl).clm_apply contDiff_const
  have hθ_ijk_c0 : ∀ i j k, ContDiff ℝ 0 (θ_ijk i j k) := fun i j k ↦
    ((hθ_ij_c1 i j).fderiv_right (m := 0) le_rfl).clm_apply contDiff_const
  have hΔθ_eq : Δθ = fun x ↦ ∑ i : Fin d, θ_ij i i x := by
    ext x; refine Finset.sum_congr rfl fun i _ ↦ rfl
  have hΔθ_c1 : ContDiff ℝ 1 Δθ := by rw [hΔθ_eq]; exact ContDiff.sum fun i _ ↦ hθ_ij_c1 i i
  have hper_Δθ : IsPeriodicOnBox a b Δθ := by
    rw [hΔθ_eq]; intro k x; exact Finset.sum_congr rfl fun i _ ↦ hper_θ2 i i k x
  have hv_s_c2 : ContDiff ℝ 2 v_s := by
    have heq : v_s = fun x ↦ u_time (t, x) := funext (hu_time_eq t)
    rw [heq]; exact hu_time_c2.comp (contDiff_const.prodMk contDiff_id)
  have hdiv_v_c1 : ContDiff ℝ 1 div_v :=
    ContDiff.sum fun i _ ↦
      contDiff_euclid_apply (((hv_s_c2.fderiv_right (m := 1) le_rfl).clm_apply contDiff_const)) i
  have hper_div_v : IsPeriodicOnBox a b div_v := by
    let projCLM : Fin d → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := fun i ↦
      { toFun := fun x ↦ x.ofLp i, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
        cont := (continuous_apply i).comp (PiLp.continuous_ofLp 2 _) }
    have hcomp_eq : ∀ (i : Fin d) (z : EuclideanSpace ℝ (Fin d)),
        ((fderiv ℝ v_s z) (EuclideanSpace.single i 1)).ofLp i =
          coordDeriv (fun w ↦ (deriv (fun s ↦ u s w) t).ofLp i) i z := by
      intro i z
      have hd_c : HasFDerivAt (fun w ↦ (v_s w).ofLp i)
          ((projCLM i).comp (fderiv ℝ v_s z)) z :=
        (projCLM i).hasFDerivAt.comp z (hv_s_c2.differentiable (by decide) z).hasFDerivAt
      have hev := congrArg (fun L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ ↦
        L (EuclideanSpace.single i 1)) hd_c.fderiv
      change (fderiv ℝ (fun w ↦ (v_s w).ofLp i) z) (EuclideanSpace.single i 1) =
        ((fderiv ℝ v_s z) (EuclideanSpace.single i 1)).ofLp i at hev
      simpa [coordDeriv_def, v_s] using hev.symm
    intro k x; simp only [div_v, spatialDiv_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hcomp_eq, hcomp_eq]; exact hper_ut1 i i k x
  have hθ_s_pos : ∀ x ∈ boxSet a b, 0 < θ_s x := fun x hx ↦ hpos t ht x hx
  have hθ_sp_t_comm : ∀ i x, θ_sp_t i (t, x) = coordDeriv (fun y ↦ θ_time (t, y)) i x := by
    intro i x
    have h1 : HasFDerivAt (fun p ↦ fderiv ℝ Θ p (0, EuclideanSpace.single i 1))
        (fderiv ℝ Θ (t, x) ∘SL 0 +
          (fderiv ℝ (fderiv ℝ Θ) (t, x)).flip (0, EuclideanSpace.single i 1)) (t, x) :=
      ((hθ3.fderiv_right (m := 1) (by decide)).differentiable one_ne_zero (t, x)).hasFDerivAt
        |>.clm_apply (hasFDerivAt_const _ _)
    have h2 : HasFDerivAt (fun p ↦ fderiv ℝ Θ p (1, 0))
        (fderiv ℝ Θ (t, x) ∘SL 0 + (fderiv ℝ (fderiv ℝ Θ) (t, x)).flip (1, 0)) (t, x) :=
      ((hθ3.fderiv_right (m := 1) (by decide)).differentiable one_ne_zero (t, x)).hasFDerivAt
        |>.clm_apply (hasFDerivAt_const _ _)
    have hd_sp_t : θ_sp_t i (t, x) =
        fderiv ℝ (fderiv ℝ Θ) (t, x) (1, 0) (0, EuclideanSpace.single i 1) := by
      simp [θ_sp_t, θ_sp, h1.fderiv, ContinuousLinearMap.comp_zero, zero_add,
        ContinuousLinearMap.flip_apply]
    have hd_t_sp : coordDeriv (fun y ↦ θ_time (t, y)) i x =
        fderiv ℝ (fderiv ℝ Θ) (t, x) (0, EuclideanSpace.single i 1) (1, 0) := by
      have hcomp := h2.comp x ((hasFDerivAt_const t x).prodMk (hasFDerivAt_id x))
      have hcomp2 : HasFDerivAt (fun y ↦ θ_time (t, y)) _ x :=
        ((hθ_time_c2.comp ((contDiff_const (c := t)).prodMk contDiff_id)).differentiable
          (by decide) x).hasFDerivAt
      have hder := congrArg (fun L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ ↦
        L (EuclideanSpace.single i 1)) (hcomp.unique hcomp2)
      have hfunc_eq : (θ_time ∘ fun x ↦ (t, id x)) = fun y ↦ θ_time (t, y) := rfl
      rw [hfunc_eq] at hder
      simp only [coordDeriv_def, θ_time]; rw [← hder]
      simp [ContinuousLinearMap.comp_zero, zero_add, ContinuousLinearMap.flip_apply]
    rw [hd_sp_t, hd_t_sp]
    exact (((hθ3.of_le (by decide) : ContDiff ℝ 2 Θ).contDiffAt :
      ContDiffAt ℝ 2 Θ (t, x)).isSymmSndFDerivAt (by norm_num)).eq _ _
  have hlog_multi :
      (∫ x in boxSet a b,
        (-(Δθ x ^ 2 / θ_s x) + (1 / 2 : ℝ) * ((∑ i : Fin d, θ_i i x ^ 2) * Δθ x / θ_s x ^ 2))) =
      -(∫ x in boxSet a b, θ_s x * ∑ i : Fin d, ∑ j : Fin d,
        coordDeriv (coordDeriv (fun y ↦ Real.log (θ_s y)) i) j x ^ 2) := by
    have hθ_s_diff : Differentiable ℝ θ_s := hθ_s_c3.differentiable (by decide)
    have hθ_i_diff : ∀ i, Differentiable ℝ (θ_i i) := fun i ↦ (hθ_i_c2 i).differentiable (by decide)
    have hθ_ij_diff : ∀ i j, Differentiable ℝ (θ_ij i j) := fun i j ↦
      (hθ_ij_c1 i j).differentiable one_ne_zero
    have hΔθ_diff : Differentiable ℝ Δθ := hΔθ_c1.differentiable one_ne_zero
    have hibp_lap1 : (∫ x in boxSet a b, Δθ x ^ 2 / θ_s x) =
        ∑ i : Fin d, ∑ j : Fin d,
          ∫ x in boxSet a b, (-(θ_i i x * θ_ijk j j i x / θ_s x) +
            θ_i i x ^ 2 * θ_ij j j x / θ_s x ^ 2) := by
      have hsplit : (∫ x in boxSet a b, Δθ x ^ 2 / θ_s x) =
          ∑ i : Fin d, ∫ x in boxSet a b, (Δθ x / θ_s x) * θ_ij i i x := by
        rw [← integral_box_finset_sum (f := fun i x ↦ (Δθ x / θ_s x) * θ_ij i i x) Finset.univ
          (fun i _ ↦ ((hΔθ_c1.continuous.continuousOn.div hθ_s_c3.continuous.continuousOn
            (fun x hx ↦ (hθ_s_pos x hx).ne')).mul
            (hθ_ij_c1 i i).continuous.continuousOn).integrableOn_compact (isCompact_boxSet a b))]
        refine setIntegral_congr_fun (isCompact_boxSet a b).measurableSet fun x _ ↦ ?_
        rw [hΔθ_eq]; dsimp only; rw [sq, Finset.mul_sum, Finset.sum_div]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hsplit]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hΔ_der : ∀ x,
          fderiv ℝ Δθ x (EuclideanSpace.single i 1) = ∑ j : Fin d, θ_ijk j j i x := by
        intro x
        have hd_sum : HasFDerivAt Δθ (∑ j : Fin d, fderiv ℝ (θ_ij j j) x) x := by
          convert HasFDerivAt.sum fun j _ ↦ (hθ_ij_diff j j x).hasFDerivAt using 1
          ext y; simp [hΔθ_eq]
        simp [hd_sum.fderiv, θ_ijk, coordDeriv_def]
      have hibp_i := integral_box_mul_fderiv_eq_neg hab
        (f := fun x ↦ Δθ x / θ_s x) (g := θ_i i)
        (fun x hx ↦ by
          convert (hΔθ_diff x).hasFDerivAt.mul
            ((hasDerivAt_inv (hθ_s_pos x hx).ne').comp_hasFDerivAt x (hθ_s_diff x).hasFDerivAt)
            using 1
          ext z; simp [div_eq_mul_inv])
        (fun x _ ↦ (hθ_i_diff i x).hasFDerivAt)
        (hΔθ_c1.continuous.continuousOn.div hθ_s_c3.continuous.continuousOn
          (fun x hx ↦ (hθ_s_pos x hx).ne'))
        (hθ_i_c2 i).continuous.continuousOn i
        (((((hΔθ_c1.fderiv_right (m := 0) le_rfl).clm_apply
            contDiff_const).continuous.continuousOn.mul
          hθ_s_c3.continuous.continuousOn |>.sub
          (hΔθ_c1.continuous.continuousOn.mul
            ((hθ_s_c3.fderiv_right (m := 0) (by decide)).clm_apply
              contDiff_const).continuous.continuousOn))
          |>.div (hθ_s_c3.continuous.pow 2).continuousOn
            (fun x hx ↦ pow_ne_zero 2 (hθ_s_pos x hx).ne')).congr
          (fun x hx ↦ by
            have hne : θ_s x ≠ 0 := (hθ_s_pos x hx).ne'
            simp only [Pi.div_apply, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply,
              Function.comp_apply, add_apply, smul_apply, smul_eq_mul]
            field_simp; ring))
        ((hθ_ij_c1 i i).continuous.continuousOn)
        (fun k x ↦ by
          dsimp only [θ_s]; rw [hper_Δθ k x]; exact congrArg (fun r ↦ _ / r) (hper_θ k x))
        (hper_θ1 i)
      have hi_j : ∀ j : Fin d,
          IntegrableOn (fun x ↦ -(θ_i i x * θ_ijk j j i x / θ_s x) +
            θ_i i x ^ 2 * θ_ij j j x / θ_s x ^ 2) (boxSet a b) volume := fun j ↦
        ((((hθ_i_c2 i).continuous.mul (hθ_ijk_c0 j j i).continuous).continuousOn.div
          hθ_s_c3.continuous.continuousOn (fun x hx ↦ (hθ_s_pos x hx).ne')).neg.add
          ((((hθ_i_c2 i).continuous.pow 2).mul (hθ_ij_c1 j j).continuous).continuousOn.div
            (hθ_s_c3.continuous.pow 2).continuousOn
            (fun x hx ↦ pow_ne_zero 2 (hθ_s_pos x hx).ne'))).integrableOn_compact
          (isCompact_boxSet a b)
      change (∫ x in boxSet a b,
          Δθ x / θ_s x * (fderiv ℝ (θ_i i) x) (EuclideanSpace.single i 1)) = _
      rw [hibp_i, ← integral_neg, ← integral_box_finset_sum _ (fun j _ ↦ hi_j j)]
      refine setIntegral_congr_fun (isCompact_boxSet a b).measurableSet fun x hx ↦ ?_
      have hne : θ_s x ≠ 0 := (hθ_s_pos x hx).ne'
      simp only [Function.comp_apply, add_apply, smul_apply, smul_eq_mul, hΔ_der]
      dsimp only [θ_ij, θ_i]; simp only [coordDeriv_def]
      rw [hΔθ_eq]; dsimp only [θ_ij, θ_i]; simp only [coordDeriv_def]
      simp only [add_mul, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib,
        ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      field_simp; ring
    -- IBP 2: `∫ (θ_i / θ_s) * θ_ijj = - ∫ (θ_ij^2 / θ_s - θ_i * θ_j * θ_ij / θ_s^2)`
    have hibp_lap2 : ∀ i j : Fin d,
        (∫ x in boxSet a b, θ_i i x * θ_ijk j j i x / θ_s x) =
          -(∫ x in boxSet a b, θ_ij i j x ^ 2 / θ_s x -
            θ_i i x * θ_i j x * θ_ij i j x / θ_s x ^ 2) := by
      intro i j
      have hcomm3 : θ_ijk j j i = coordDeriv (θ_ij i j) j := by
        ext x
        have h2 : coordDeriv (θ_i j) i = θ_ij i j := by
          ext y; exact coordDeriv_comm (hθ_s_c3.of_le (by norm_num)) j i y
        calc θ_ijk j j i x = coordDeriv (coordDeriv (θ_i j) j) i x := rfl
          _ = coordDeriv (coordDeriv (θ_i j) i) j x := coordDeriv_comm (hθ_i_c2 j) j i x
          _ = coordDeriv (θ_ij i j) j x := by rw [h2]
      have hibp_j := integral_box_mul_fderiv_eq_neg hab
        (f := fun x ↦ θ_i i x / θ_s x) (g := θ_ij i j)
        (fun x hx ↦ by
          convert (hθ_i_diff i x).hasFDerivAt.mul
            ((hasDerivAt_inv (hθ_s_pos x hx).ne').comp_hasFDerivAt x (hθ_s_diff x).hasFDerivAt)
            using 1
          ext z; simp [div_eq_mul_inv])
        (fun x _ ↦ (hθ_ij_diff i j x).hasFDerivAt)
        ((hθ_i_c2 i).continuous.continuousOn.div hθ_s_c3.continuous.continuousOn
          (fun x hx ↦ (hθ_s_pos x hx).ne'))
        (hθ_ij_c1 i j).continuous.continuousOn j
        (((((hθ_ij_c1 i j).continuous.mul hθ_s_c3.continuous).sub
          ((hθ_i_c2 i).continuous.mul (hθ_i_c2 j).continuous)).continuousOn.div
          (hθ_s_c3.continuous.pow 2).continuousOn
          (fun x hx ↦ pow_ne_zero 2 (hθ_s_pos x hx).ne')).congr
          (fun x hx ↦ by
            have hne : θ_s x ≠ 0 := (hθ_s_pos x hx).ne'
            simp only [Pi.div_apply, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply,
              Function.comp_apply, add_apply, smul_apply, smul_eq_mul]
            dsimp only [θ_ij, θ_i]; simp only [coordDeriv_def]; field_simp; ring))
        ((hθ_ijk_c0 i j j).continuous.continuousOn)
        (fun k x ↦ by
          dsimp only [θ_i, θ_s]; rw [hper_θ1 i k x]; exact congrArg (fun r ↦ _ / r) (hper_θ k x))
        (hper_θ2 i j)
      have hcongr_l : EqOn (fun x ↦ θ_i i x * θ_ijk j j i x / θ_s x)
          (fun x ↦ (θ_i i x / θ_s x) * fderiv ℝ (θ_ij i j) x (EuclideanSpace.single j 1))
          (boxSet a b) := fun x _ ↦ by
        rw [hcomm3]; simp only [coordDeriv_def]; ring
      rw [setIntegral_congr_fun (isCompact_boxSet a b).measurableSet hcongr_l, hibp_j]
      congr 1
      refine setIntegral_congr_fun (isCompact_boxSet a b).measurableSet fun x hx ↦ ?_
      have hne : θ_s x ≠ 0 := (hθ_s_pos x hx).ne'
      simp only [Function.comp_apply, add_apply, smul_apply, smul_eq_mul]
      dsimp only [θ_ij, θ_i]; simp only [coordDeriv_def]; field_simp; ring
    -- IBP 3: `(1/2) ∫ (θ_i^2 / θ_s^2) θ_jj = ∫ (-θ_i θ_j θ_ij / θ_s^2 + θ_i^2 θ_j^2 / θ_s^3)`
    have hibp_lap3 : ∀ i j : Fin d,
        (1 / 2 : ℝ) * (∫ x in boxSet a b, θ_i i x ^ 2 * θ_ij j j x / θ_s x ^ 2) =
          ∫ x in boxSet a b, -(θ_i i x * θ_i j x * θ_ij i j x / θ_s x ^ 2) +
            θ_i i x ^ 2 * θ_i j x ^ 2 / θ_s x ^ 3 := by
      intro i j
      have hibp_j := integral_box_mul_fderiv_eq_neg hab
        (f := fun x ↦ θ_i i x ^ 2 / θ_s x ^ 2) (g := θ_i j)
        (fun x hx ↦ by
          convert ((hθ_i_diff i x).hasFDerivAt.pow 2).mul
            ((hasDerivAt_inv (pow_ne_zero 2 (hθ_s_pos x hx).ne')).comp_hasFDerivAt x
              ((hθ_s_diff x).hasFDerivAt.pow 2)) using 1
          ext z
          simp [div_eq_mul_inv])
        (fun x _ ↦ (hθ_i_diff j x).hasFDerivAt)
        (((hθ_i_c2 i).continuous.pow 2).continuousOn.div
          (hθ_s_c3.continuous.pow 2).continuousOn
          (fun x hx ↦ pow_ne_zero 2 (hθ_s_pos x hx).ne'))
        (hθ_i_c2 j).continuous.continuousOn j
        ((((((hθ_i_c2 i).continuous.const_mul 2).mul (hθ_ij_c1 i j).continuous).mul
            (hθ_s_c3.continuous.pow 2)).sub
          (((hθ_i_c2 i).continuous.pow 2).mul
            ((hθ_s_c3.continuous.const_mul 2).mul (hθ_i_c2 j).continuous))
          |>.continuousOn.div (hθ_s_c3.continuous.pow 4).continuousOn
            (fun x hx ↦ pow_ne_zero 4 (hθ_s_pos x hx).ne')).congr
          (fun x hx ↦ by
            have hne : θ_s x ≠ 0 := (hθ_s_pos x hx).ne'
            simp only [Pi.div_apply, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply,
              Function.comp_apply, add_apply, smul_apply, smul_eq_mul, nsmul_eq_mul,
              Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
            dsimp only [θ_ij, θ_i]; simp only [coordDeriv_def]
            field_simp; ring))
        ((hθ_ij_c1 j j).continuous.continuousOn)
        (fun k x ↦ by
          dsimp only [θ_i, θ_s]
          rw [hper_θ1 i k x]
          exact congrArg (fun r ↦ _ / r ^ 2) (hper_θ k x))
        (hper_θ1 j)
      have hcongr_l : EqOn (fun x ↦ θ_i i x ^ 2 * θ_ij j j x / θ_s x ^ 2)
          (fun x ↦ (θ_i i x ^ 2 / θ_s x ^ 2) * fderiv ℝ (θ_i j) x (EuclideanSpace.single j 1))
          (boxSet a b) := fun x _ ↦ by
        simp only [θ_ij, coordDeriv_def]; ring
      rw [setIntegral_congr_fun (isCompact_boxSet a b).measurableSet hcongr_l, hibp_j,
        mul_neg, ← integral_const_mul, ← integral_neg]
      refine setIntegral_congr_fun (isCompact_boxSet a b).measurableSet fun x hx ↦ ?_
      have hne : θ_s x ≠ 0 := (hθ_s_pos x hx).ne'
      simp only [Function.comp_apply, add_apply, smul_apply, smul_eq_mul, nsmul_eq_mul,
        Nat.add_one_sub_one, pow_one]
      dsimp only [θ_ij, θ_i]; simp only [coordDeriv_def]
      field_simp; ring
    -- Combine `hibp_lap1`, `hibp_lap2`, `hibp_lap3` and identify `(log θ_s)_{ij}^2`
    have hsum_rhs : (∫ x in boxSet a b,
        (1 / 2 : ℝ) * ((∑ i : Fin d, θ_i i x ^ 2) * Δθ x / θ_s x ^ 2)) =
        ∑ i : Fin d, ∑ j : Fin d,
          (1 / 2 : ℝ) * (∫ x in boxSet a b, θ_i i x ^ 2 * θ_ij j j x / θ_s x ^ 2) := by
      have hi_ij : ∀ i j : Fin d,
          IntegrableOn (fun x ↦ (1 / 2 : ℝ) * (θ_i i x ^ 2 * θ_ij j j x / θ_s x ^ 2))
            (boxSet a b) volume := fun i j ↦
        (continuousOn_const.mul ((((hθ_i_c2 i).continuous.pow 2).mul
          (hθ_ij_c1 j j).continuous).continuousOn.div
          (hθ_s_c3.continuous.pow 2).continuousOn
          (fun x hx ↦ pow_ne_zero 2 (hθ_s_pos x hx).ne'))).integrableOn_compact
          (isCompact_boxSet a b)
      have hi_i : ∀ i : Fin d,
          IntegrableOn (fun x ↦ ∑ j : Fin d,
            (1 / 2 : ℝ) * (θ_i i x ^ 2 * θ_ij j j x / θ_s x ^ 2)) (boxSet a b) volume := fun i ↦ by
        induction (Finset.univ : Finset (Fin d)) using Finset.induction_on with
        | empty => simp
        | @insert j s hj ih =>
            have h_add : IntegrableOn (fun x ↦
                (1 / 2 : ℝ) * (θ_i i x ^ 2 * θ_ij j j x / θ_s x ^ 2) +
                ∑ x_1 ∈ s, (1 / 2 : ℝ) * (θ_i i x ^ 2 * θ_ij x_1 x_1 x / θ_s x ^ 2))
                (boxSet a b) volume := (hi_ij i j).add ih
            simpa [Finset.sum_insert hj] using h_add
      have hcongr_s : EqOn (fun x ↦ (1 / 2 : ℝ) * ((∑ i : Fin d, θ_i i x ^ 2) * Δθ x / θ_s x ^ 2))
          (fun x ↦ ∑ i : Fin d, ∑ j : Fin d,
            (1 / 2 : ℝ) * (θ_i i x ^ 2 * θ_ij j j x / θ_s x ^ 2)) (boxSet a b) := fun x _ ↦ by
        rw [hΔθ_eq]
        dsimp only
        rw [Finset.sum_mul, Finset.sum_div, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum, Finset.sum_div, Finset.mul_sum]
      rw [setIntegral_congr_fun (isCompact_boxSet a b).measurableSet hcongr_s,
        integral_box_finset_sum _ (fun i _ ↦ hi_i i)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [integral_box_finset_sum _ (fun j _ ↦ hi_ij i j)]
      refine Finset.sum_congr rfl fun j _ ↦ integral_const_mul _ _
    have hsplit_lhs : (∫ x in boxSet a b,
        (-(Δθ x ^ 2 / θ_s x) + (1 / 2 : ℝ) * ((∑ i : Fin d, θ_i i x ^ 2) * Δθ x / θ_s x ^ 2))) =
        -(∫ x in boxSet a b, Δθ x ^ 2 / θ_s x) +
          (∫ x in boxSet a b, (1 / 2 : ℝ) * ((∑ i : Fin d, θ_i i x ^ 2) * Δθ x / θ_s x ^ 2)) := by
      have hi1 : IntegrableOn (fun x ↦ -(Δθ x ^ 2 / θ_s x)) (boxSet a b) volume :=
        ((hΔθ_c1.continuous.pow 2).continuousOn.div hθ_s_c3.continuous.continuousOn
          (fun x hx ↦ (hθ_s_pos x hx).ne')).neg.integrableOn_compact (isCompact_boxSet a b)
      have hi2 : IntegrableOn
          (fun x ↦ (1 / 2 : ℝ) * ((∑ i : Fin d, θ_i i x ^ 2) * Δθ x / θ_s x ^ 2))
          (boxSet a b) volume :=
        (continuousOn_const.mul (((continuousOn_finset_sum Finset.univ fun i _ ↦
          ((hθ_i_c2 i).continuous.pow 2).continuousOn).mul hΔθ_c1.continuous.continuousOn).div
          (hθ_s_c3.continuous.pow 2).continuousOn
          (fun x hx ↦ pow_ne_zero 2 (hθ_s_pos x hx).ne'))).integrableOn_compact
          (isCompact_boxSet a b)
      rw [integral_add hi1 hi2, integral_neg]
    rw [hsplit_lhs, hibp_lap1, hsum_rhs, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    have hlog_hess_pt : ∀ (i j : Fin d) {x : EuclideanSpace ℝ (Fin d)}, x ∈ boxSet a b →
        coordDeriv (coordDeriv (fun y ↦ Real.log (θ_s y)) i) j x =
          θ_ij i j x / θ_s x - θ_i i x * θ_i j x / θ_s x ^ 2 := by
      intro i j x hx
      have hopen : IsOpen {y : EuclideanSpace ℝ (Fin d) | 0 < θ_s y} :=
        isOpen_lt continuous_const hθ_s_c3.continuous
      have hcongr_log : EqOn (coordDeriv (fun y ↦ Real.log (θ_s y)) i)
          (fun y ↦ θ_i i y / θ_s y) {y : EuclideanSpace ℝ (Fin d) | 0 < θ_s y} := by
        intro y hy
        have hlin : HasDerivAt (fun r : ℝ ↦ y + r • EuclideanSpace.single i (1 : ℝ))
            (EuclideanSpace.single i 1) 0 := by
          simpa using
            ((hasDerivAt_id' (0 : ℝ)).smul_const (EuclideanSpace.single i (1 : ℝ))).const_add y
        have hf_s : HasFDerivAt θ_s (fderiv ℝ θ_s y)
            (y + (0 : ℝ) • EuclideanSpace.single i (1 : ℝ)) := by
          convert (hθ_s_diff y).hasFDerivAt using 2
          simp
        have hd_in := hf_s.comp_hasDerivAt (0 : ℝ) hlin
        simp only [Function.comp_def] at hd_in
        have hlog_at : HasDerivAt Real.log
            (θ_s (y + (0 : ℝ) • EuclideanSpace.single i (1 : ℝ)))⁻¹
            (θ_s (y + (0 : ℝ) • EuclideanSpace.single i (1 : ℝ))) := by
          convert Real.hasDerivAt_log (ne_of_gt hy) using 2 <;> simp
        have hd_log := hlog_at.comp (0 : ℝ) hd_in
        simp only [Function.comp_def, zero_smul, add_zero] at hd_log
        have hd_at : DifferentiableAt ℝ (fun z ↦ Real.log (θ_s z)) y :=
          (hθ_s_diff y).log (ne_of_gt hy)
        have hf_log : HasFDerivAt (fun z ↦ Real.log (θ_s z))
            (fderiv ℝ (fun z ↦ Real.log (θ_s z)) y)
            (y + (0 : ℝ) • EuclideanSpace.single i (1 : ℝ)) := by
          convert hd_at.hasFDerivAt using 2
          simp
        have hd_in0 := hf_log.comp_hasDerivAt (0 : ℝ) hlin
        simp only [Function.comp_def] at hd_in0
        have heq_d := hd_in0.unique hd_log
        dsimp only [θ_i] at heq_d ⊢; simp only [coordDeriv_def] at heq_d ⊢
        rw [heq_d]; ring
      have hder_eq : fderiv ℝ (coordDeriv (fun y ↦ Real.log (θ_s y)) i) x =
          fderiv ℝ (fun y ↦ θ_i i y / θ_s y) x :=
        Filter.EventuallyEq.fderiv_eq
          (Filter.eventuallyEq_of_mem (hopen.mem_nhds (hθ_s_pos x hx)) hcongr_log)
      have hquot : HasFDerivAt (fun y ↦ θ_i i y / θ_s y)
          ((θ_s x)⁻¹ • fderiv ℝ (θ_i i) x +
            θ_i i x • (-(θ_s x ^ 2)⁻¹ • fderiv ℝ θ_s x)) x := by
        convert (hθ_i_diff i x).hasFDerivAt.mul
          ((hasDerivAt_inv (hθ_s_pos x hx).ne').comp_hasFDerivAt x (hθ_s_diff x).hasFDerivAt)
          using 1
        · ext z
          simp [div_eq_mul_inv]
        · ext z
          simp only [Function.comp_apply, add_apply]
          abel
      simp only [coordDeriv_def, hder_eq, hquot.fderiv, add_apply, smul_apply, smul_eq_mul]
      have hne : θ_s x ≠ 0 := (hθ_s_pos x hx).ne'
      dsimp only [θ_ij, θ_i]; simp only [coordDeriv_def]
      field_simp; ring
    have hterm_i : ∀ i : Fin d,
        (-(∑ j : Fin d, ∫ x in boxSet a b, (-(θ_i i x * θ_ijk j j i x / θ_s x) +
          θ_i i x ^ 2 * θ_ij j j x / θ_s x ^ 2)) +
          ∑ j : Fin d, (1 / 2 : ℝ) * (∫ x in boxSet a b, θ_i i x ^ 2 * θ_ij j j x / θ_s x ^ 2)) =
        -(∫ x in boxSet a b, θ_s x * ∑ j : Fin d,
          coordDeriv (coordDeriv (fun y ↦ Real.log (θ_s y)) i) j x ^ 2) := by
      intro i
      rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      have hinner : ∀ j : Fin d,
          (-(∫ x in boxSet a b, (-(θ_i i x * θ_ijk j j i x / θ_s x) +
              θ_i i x ^ 2 * θ_ij j j x / θ_s x ^ 2)) +
            (1 / 2 : ℝ) * (∫ x in boxSet a b, θ_i i x ^ 2 * θ_ij j j x / θ_s x ^ 2)) =
          -(∫ x in boxSet a b, θ_s x *
            coordDeriv (coordDeriv (fun y ↦ Real.log (θ_s y)) i) j x ^ 2) := by
        intro j
        have hiA_neg : IntegrableOn (fun x ↦ -(θ_i i x * θ_ijk j j i x / θ_s x))
            (boxSet a b) volume :=
          (((hθ_i_c2 i).continuous.mul (hθ_ijk_c0 j j i).continuous).continuousOn.div
            hθ_s_c3.continuous.continuousOn (fun x hx ↦ (hθ_s_pos x hx).ne')).neg
            |>.integrableOn_compact (isCompact_boxSet a b)
        have hiB : IntegrableOn (fun x ↦ θ_i i x ^ 2 * θ_ij j j x / θ_s x ^ 2)
            (boxSet a b) volume :=
          ((((hθ_i_c2 i).continuous.pow 2).mul (hθ_ij_c1 j j).continuous).continuousOn.div
            (hθ_s_c3.continuous.pow 2).continuousOn
            (fun x hx ↦ pow_ne_zero 2 (hθ_s_pos x hx).ne')).integrableOn_compact
            (isCompact_boxSet a b)
        have hsplit_j : (∫ x in boxSet a b, (-(θ_i i x * θ_ijk j j i x / θ_s x) +
              θ_i i x ^ 2 * θ_ij j j x / θ_s x ^ 2)) =
            -(∫ x in boxSet a b, θ_i i x * θ_ijk j j i x / θ_s x) +
              (∫ x in boxSet a b, θ_i i x ^ 2 * θ_ij j j x / θ_s x ^ 2) := by
          rw [integral_add hiA_neg hiB, integral_neg]
        rw [hsplit_j, hibp_lap2 i j, neg_neg]
        have hcomb_j : (-((∫ x in boxSet a b, θ_ij i j x ^ 2 / θ_s x -
              θ_i i x * θ_i j x * θ_ij i j x / θ_s x ^ 2) +
            (∫ x in boxSet a b, θ_i i x ^ 2 * θ_ij j j x / θ_s x ^ 2)) +
            (1 / 2 : ℝ) * (∫ x in boxSet a b, θ_i i x ^ 2 * θ_ij j j x / θ_s x ^ 2)) =
            -(∫ x in boxSet a b, θ_ij i j x ^ 2 / θ_s x -
              θ_i i x * θ_i j x * θ_ij i j x / θ_s x ^ 2) -
            (1 / 2 : ℝ) * (∫ x in boxSet a b, θ_i i x ^ 2 * θ_ij j j x / θ_s x ^ 2) := by
          ring
        rw [hcomb_j, hibp_lap3 i j, sub_eq_add_neg, ← neg_add]
        have hiC : IntegrableOn (fun x ↦ θ_ij i j x ^ 2 / θ_s x -
              θ_i i x * θ_i j x * θ_ij i j x / θ_s x ^ 2) (boxSet a b) volume :=
          ((((hθ_ij_c1 i j).continuous.pow 2).continuousOn.div hθ_s_c3.continuous.continuousOn
            (fun x hx ↦ (hθ_s_pos x hx).ne')).sub
            ((((hθ_i_c2 i).continuous.mul (hθ_i_c2 j).continuous).mul
              (hθ_ij_c1 i j).continuous).continuousOn.div (hθ_s_c3.continuous.pow 2).continuousOn
              (fun x hx ↦ pow_ne_zero 2 (hθ_s_pos x hx).ne'))).integrableOn_compact
            (isCompact_boxSet a b)
        have hiD : IntegrableOn (fun x ↦ -(θ_i i x * θ_i j x * θ_ij i j x / θ_s x ^ 2) +
              θ_i i x ^ 2 * θ_i j x ^ 2 / θ_s x ^ 3) (boxSet a b) volume :=
          ((((((hθ_i_c2 i).continuous.mul (hθ_i_c2 j).continuous).mul
              (hθ_ij_c1 i j).continuous).neg.continuousOn.div
              (hθ_s_c3.continuous.pow 2).continuousOn
              (fun x hx ↦ pow_ne_zero 2 (hθ_s_pos x hx).ne')).add
            ((((hθ_i_c2 i).continuous.pow 2).mul ((hθ_i_c2 j).continuous.pow 2)).continuousOn.div
              (hθ_s_c3.continuous.pow 3).continuousOn
              (fun x hx ↦ pow_ne_zero 3 (hθ_s_pos x hx).ne'))).congr
            (fun x _ ↦ by
              dsimp only [Pi.add_apply, Pi.div_apply, Pi.neg_apply, Pi.mul_apply, Pi.pow_apply]
              ring)).integrableOn_compact
            (isCompact_boxSet a b)
        rw [← integral_add hiC hiD]
        congr 1
        refine setIntegral_congr_fun (isCompact_boxSet a b).measurableSet fun x hx ↦ ?_
        rw [hlog_hess_pt i j hx]
        have hne : θ_s x ≠ 0 := (hθ_s_pos x hx).ne'
        field_simp; ring
      simp_rw [hinner]
      rw [Finset.sum_neg_distrib,
        ← integral_box_finset_sum _ (fun j _ ↦
          (hθ_s_c3.continuous.continuousOn.mul
            ((((hθ_ij_c1 i j).continuous.continuousOn.div hθ_s_c3.continuous.continuousOn
              (fun x hx ↦ (hθ_s_pos x hx).ne')).sub
              (((hθ_i_c2 i).continuous.mul (hθ_i_c2 j).continuous).continuousOn.div
                (hθ_s_c3.continuous.pow 2).continuousOn
                (fun x hx ↦ pow_ne_zero 2 (hθ_s_pos x hx).ne'))).pow 2)).congr
            (fun x hx ↦ by simp [hlog_hess_pt i j hx]) |>.integrableOn_compact
            (isCompact_boxSet a b))]
      congr 1
      refine setIntegral_congr_fun (isCompact_boxSet a b).measurableSet fun x _ ↦ ?_
      rw [Finset.mul_sum]
    simp_rw [hterm_i]
    rw [Finset.sum_neg_distrib,
      ← integral_box_finset_sum _ (fun i _ ↦
        (hθ_s_c3.continuous.continuousOn.mul
          (continuousOn_finset_sum Finset.univ fun j _ ↦
            ((((hθ_ij_c1 i j).continuous.continuousOn.div hθ_s_c3.continuous.continuousOn
              (fun x hx ↦ (hθ_s_pos x hx).ne')).sub
              (((hθ_i_c2 i).continuous.mul (hθ_i_c2 j).continuous).continuousOn.div
                (hθ_s_c3.continuous.pow 2).continuousOn
                (fun x hx ↦ pow_ne_zero 2 (hθ_s_pos x hx).ne'))).pow 2))).congr
          (fun x hx ↦ by
            dsimp only [Pi.mul_apply]
            congr 1
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            dsimp only [Pi.pow_apply, Pi.sub_apply, Pi.div_apply, Pi.mul_apply]
            rw [hlog_hess_pt i j hx]) |>.integrableOn_compact
          (isCompact_boxSet a b))]
    congr 1
    refine setIntegral_congr_fun (isCompact_boxSet a b).measurableSet fun x _ ↦ ?_
    rw [Finset.mul_sum]
  -- Step 2: Periodicity of `θ_time (t, ·)` and `u_{tt}(t, ·)` via time differentiation
  have hper_θ_time : IsPeriodicOnBox a b (fun x ↦ θ_time (t, x)) := by
    intro k x
    let xa : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (Function.update x.ofLp k (a k))
    let xb : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (Function.update x.ofLp k (b k))
    have heq_on : EqOn (fun r ↦ θ r xa) (fun r ↦ θ r xb) (Icc 0 T) := fun r hr ↦
      (hsol.2.2 r hr).1 k x
    have hda : HasDerivWithinAt (fun r ↦ θ r xa) (θ_time (t, xa)) (Icc 0 T) t := by
      have h0 := ((hθ3.differentiable (by decide) (t, xa)).hasFDerivAt.comp t
        ((hasDerivAt_id' t).prodMk (hasDerivAt_const t xa))).hasDerivAt
      have h2 : (fderiv ℝ Θ (t, xa) ∘SL (ContinuousLinearMap.toSpanSingleton ℝ 1).prod
          (ContinuousLinearMap.toSpanSingleton ℝ 0)) 1 = θ_time (t, xa) := by simp [θ_time]
      rw [← h2]; exact h0.hasDerivWithinAt
    have hdb : HasDerivWithinAt (fun r ↦ θ r xb) (θ_time (t, xb)) (Icc 0 T) t := by
      have h0 := ((hθ3.differentiable (by decide) (t, xb)).hasFDerivAt.comp t
        ((hasDerivAt_id' t).prodMk (hasDerivAt_const t xb))).hasDerivAt
      have h2 : (fderiv ℝ Θ (t, xb) ∘SL (ContinuousLinearMap.toSpanSingleton ℝ 1).prod
          (ContinuousLinearMap.toSpanSingleton ℝ 0)) 1 = θ_time (t, xb) := by simp [θ_time]
      rw [← h2]; exact h0.hasDerivWithinAt
    exact (uniqueDiffOn_Icc hT t ht).eq_deriv _
      (hda.congr heq_on.symm (heq_on ht).symm) hdb
  let u_tt_s : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun x ↦ fderiv ℝ u_time (t, x) (1, 0)
  have hu_tt_s_c1 : ContDiff ℝ 1 u_tt_s :=
    ((hu_time_c2.fderiv_right (m := 1) le_rfl).clm_apply contDiff_const).comp
      (contDiff_const.prodMk contDiff_id)
  have hd_ut : ∀ y : EuclideanSpace ℝ (Fin d),
      HasDerivAt (fun r ↦ u_time (r, y)) (u_tt_s y) t := fun y ↦ by
    have h0 := ((hu_time_c2.differentiable (by decide) (t, y)).hasFDerivAt.comp t
      ((hasDerivAt_id' t).prodMk (hasDerivAt_const t y))).hasDerivAt
    have h2 : (fderiv ℝ u_time (t, y) ∘SL (ContinuousLinearMap.toSpanSingleton ℝ 1).prod
        (ContinuousLinearMap.toSpanSingleton ℝ 0)) 1 = u_tt_s y := by simp [u_tt_s]
    exact h2 ▸ h0
  have hu_tt_s_eq : ∀ x i, iteratedDeriv 2 (fun r ↦ u r x i) t = u_tt_s x i := by
    intro x i
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    have h1 : (fun r ↦ deriv (fun s ↦ u s x i) r) = fun r ↦ u_time (r, x) i := by
      ext r
      have hd_u := ((hu3.differentiable (by decide) (r, x)).hasFDerivAt.comp r
        ((hasDerivAt_id' r).prodMk (hasDerivAt_const r x))).hasDerivAt
      have h2 : (fderiv ℝ U (r, x) ∘SL (ContinuousLinearMap.toSpanSingleton ℝ 1).prod
          (ContinuousLinearMap.toSpanSingleton ℝ 0)) 1 = u_time (r, x) := by simp [u_time]
      have hd_u' : HasDerivAt (fun s ↦ u s x) (u_time (r, x)) r := h2 ▸ hd_u
      exact (hasDerivAt_euclid_apply hd_u' i).deriv
    change deriv (fun r ↦ deriv (fun s ↦ u s x i) r) t = u_tt_s x i
    rw [h1]
    exact (hasDerivAt_euclid_apply (hd_ut x) i).deriv
  have hper_utt : ∀ i : Fin d, IsPeriodicOnBox a b (fun x ↦ u_tt_s x i) := by
    intro i k x
    let xa : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (Function.update x.ofLp k (a k))
    let xb : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (Function.update x.ofLp k (b k))
    have heq_on : EqOn (fun r ↦ u_time (r, xa) i) (fun r ↦ u_time (r, xb) i) (Icc 0 T) := by
      intro r hr
      dsimp only
      rw [← hu_time_eq r xa, ← hu_time_eq r xb]
      exact (hsol.2.2 r hr).2.2.2.1 i k x
    have hda : HasDerivWithinAt (fun r ↦ u_time (r, xa) i) (u_tt_s xa i) (Icc 0 T) t :=
      (hasDerivAt_euclid_apply (hd_ut xa) i).hasDerivWithinAt
    have hdb : HasDerivWithinAt (fun r ↦ u_time (r, xb) i) (u_tt_s xb i) (Icc 0 T) t :=
      (hasDerivAt_euclid_apply (hd_ut xb) i).hasDerivWithinAt
    exact (uniqueDiffOn_Icc hT t ht).eq_deriv _
      (hda.congr heq_on.symm (heq_on ht).symm) hdb
  -- Step 3: Evaluate `∫ G₁' (t, x)`
  have hI1_val : (∫ x in boxSet a b, G₁' (t, x)) =
      2 * (-(∫ x in boxSet a b, θ_s x * ∑ i : Fin d, ∑ j : Fin d,
          coordDeriv (coordDeriv (fun y ↦ Real.log (θ_s y)) i) j x ^ 2)) -
        2 * μ * (∫ x in boxSet a b, Δθ x * div_v x) +
        μ * (∫ x in boxSet a b, ((∑ i : Fin d, θ_i i x ^ 2) / θ_s x) * div_v x) := by
    have hθ_s_diff : Differentiable ℝ θ_s := hθ_s_c3.differentiable (by decide)
    have hθ_i_diff : ∀ i, Differentiable ℝ (θ_i i) := fun i ↦ (hθ_i_c2 i).differentiable (by decide)
    have hθ_time_s_diff : Differentiable ℝ (fun y ↦ θ_time (t, y)) :=
      (hθ_time_c2.comp (contDiff_const.prodMk contDiff_id)).differentiable (by decide)
    have hibp_g1 : ∀ i : Fin d,
        (∫ x in boxSet a b, (θ_i i x / θ_s x) * θ_sp_t i (t, x)) =
          -(∫ x in boxSet a b, (θ_ij i i x * θ_s x - θ_i i x ^ 2) / θ_s x ^ 2 * θ_time (t, x)) := by
      intro i
      have hcongr_i : EqOn (fun x ↦ (θ_i i x / θ_s x) * θ_sp_t i (t, x))
          (fun x ↦ (θ_i i x / θ_s x) * fderiv ℝ (fun y ↦ θ_time (t, y)) x
            (EuclideanSpace.single i 1)) (boxSet a b) := fun x _ ↦ by
        dsimp only; rw [hθ_sp_t_comm i x]; rfl
      have hibp := integral_box_mul_fderiv_eq_neg hab
        (f := fun x ↦ θ_i i x / θ_s x) (g := fun y ↦ θ_time (t, y))
        (f' := fun x ↦ θ_i i x • (-(θ_s x ^ 2)⁻¹ • fderiv ℝ θ_s x) +
          (θ_s x)⁻¹ • fderiv ℝ (θ_i i) x)
        (fun x hx ↦ ((hθ_i_diff i x).hasFDerivAt.mul
          ((hasDerivAt_inv (hθ_s_pos x hx).ne').comp_hasFDerivAt x ((hθ_s_diff x).hasFDerivAt))))
        (fun x _ ↦ (hθ_time_s_diff x).hasFDerivAt)
        ((hθ_i_c2 i).continuous.continuousOn.div hθ_s_c3.continuous.continuousOn
          (fun x hx ↦ (hθ_s_pos x hx).ne'))
        (hθ_time_c2.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn i
        (((((hθ_ij_c1 i i).continuous.mul hθ_s_c3.continuous).sub
          ((hθ_i_c2 i).continuous.pow 2)).continuousOn.div (hθ_s_c3.continuous.pow 2).continuousOn
          (fun x hx ↦ pow_ne_zero 2 (hθ_s_pos x hx).ne')).congr (fun x hx ↦ by
            have hne : θ_s x ≠ 0 := (hθ_s_pos x hx).ne'
            simp only [add_apply, smul_apply, smul_eq_mul]
            change θ_i i x * (-(θ_s x ^ 2)⁻¹ * θ_i i x) + (θ_s x)⁻¹ * θ_ij i i x = _
            dsimp only [Pi.div_apply, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply]
            field_simp
            ring))
        (((hθ_sp_t_c1 i).continuous.comp (continuous_const.prodMk continuous_id)).continuousOn.congr
          (fun x _ ↦ (hθ_sp_t_comm i x).symm))
        (fun k x ↦ by
          change coordDeriv (fun y ↦ θ t y) i (WithLp.toLp 2 (Function.update x.ofLp k (a k))) /
              θ t (WithLp.toLp 2 (Function.update x.ofLp k (a k))) =
            coordDeriv (fun y ↦ θ t y) i (WithLp.toLp 2 (Function.update x.ofLp k (b k))) /
              θ t (WithLp.toLp 2 (Function.update x.ofLp k (b k)))
          rw [hper_θ1 i k x]; congr 1; exact hper_θ k x)
        hper_θ_time
      rw [setIntegral_congr_fun (isCompact_boxSet a b).measurableSet hcongr_i, hibp]
      congr 1
      refine setIntegral_congr_fun (isCompact_boxSet a b).measurableSet fun x hx ↦ ?_
      have hne : θ_s x ≠ 0 := (hθ_s_pos x hx).ne'
      simp only [add_apply, smul_apply, smul_eq_mul]
      change (θ_i i x * (-(θ_s x ^ 2)⁻¹ * θ_i i x) + (θ_s x)⁻¹ * θ_ij i i x) * θ_time (t, x) = _
      field_simp
      ring
    have hG1_split : (∫ x in boxSet a b, G₁' (t, x)) =
        2 * (∑ i : Fin d, ∫ x in boxSet a b, (θ_i i x / θ_s x) * θ_sp_t i (t, x)) -
          (∫ x in boxSet a b, ((∑ i : Fin d, θ_i i x ^ 2) / θ_s x ^ 2) * θ_time (t, x)) := by
      have hi1 : IntegrableOn (fun x ↦ 2 * ∑ i : Fin d, (θ_i i x / θ_s x) * θ_sp_t i (t, x))
          (boxSet a b) volume :=
        (continuousOn_const.mul (continuousOn_finset_sum Finset.univ fun i _ ↦
          ((hθ_i_c2 i).continuous.continuousOn.div hθ_s_c3.continuous.continuousOn
            (fun x hx ↦ (hθ_s_pos x hx).ne')).mul
            ((hθ_sp_t_c1 i).continuous.comp
              (continuous_const.prodMk continuous_id)).continuousOn)).integrableOn_compact
          (isCompact_boxSet a b)
      have hi2 : IntegrableOn (fun x ↦ ((∑ i : Fin d, θ_i i x ^ 2) / θ_s x ^ 2) * θ_time (t, x))
          (boxSet a b) volume :=
        (((continuousOn_finset_sum Finset.univ fun i _ ↦
            ((hθ_i_c2 i).continuous.pow 2).continuousOn).div
          (hθ_s_c3.continuous.pow 2).continuousOn
          (fun x hx ↦ pow_ne_zero 2 (hθ_s_pos x hx).ne')).mul
          (hθ_time_c2.continuous.comp
            (continuous_const.prodMk continuous_id)).continuousOn).integrableOn_compact
          (isCompact_boxSet a b)
      have hcongr_g : EqOn (fun x ↦ G₁' (t, x))
          (fun x ↦ 2 * (∑ i : Fin d, (θ_i i x / θ_s x) * θ_sp_t i (t, x)) -
            ((∑ i : Fin d, θ_i i x ^ 2) / θ_s x ^ 2) * θ_time (t, x)) (boxSet a b) := by
        intro x hx
        have hne : θ_s x ≠ 0 := (hθ_s_pos x hx).ne'
        dsimp only [G₁', Θ]; simp only [← hθ_sp_eq t x]
        change ((2 * ∑ i : Fin d, θ_i i x * θ_sp_t i (t, x)) * θ_s x -
            (∑ i : Fin d, θ_i i x ^ 2) * θ_time (t, x)) / θ_s x ^ 2 =
          2 * (∑ i : Fin d, (θ_i i x / θ_s x) * θ_sp_t i (t, x)) -
            ((∑ i : Fin d, θ_i i x ^ 2) / θ_s x ^ 2) * θ_time (t, x)
        rw [sub_div]; congr 1
        · rw [mul_assoc 2, mul_div_assoc, Finset.sum_mul, Finset.sum_div]
          congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_; field_simp
        · exact (div_mul_eq_mul_div _ _ _).symm
      rw [setIntegral_congr_fun (isCompact_boxSet a b).measurableSet hcongr_g,
        integral_sub hi1 hi2, integral_const_mul,
        integral_box_finset_sum (f := fun i x ↦ (θ_i i x / θ_s x) * θ_sp_t i (t, x))
          Finset.univ (fun i _ ↦
            (((hθ_i_c2 i).continuous.continuousOn.div hθ_s_c3.continuous.continuousOn
              (fun x hx ↦ (hθ_s_pos x hx).ne')).mul
              ((hθ_sp_t_c1 i).continuous.comp
                (continuous_const.prodMk continuous_id)).continuousOn).integrableOn_compact
              (isCompact_boxSet a b))]
    have hent_eq : ∀ {x : EuclideanSpace ℝ (Fin d)}, x ∈ boxSet a b →
        θ_time (t, x) = Δθ x + μ * θ_s x * div_v x := by
      intro x hx; have he := hent t ht x hx; rw [hθ_time_eq t x] at he; linarith
    rw [hG1_split]; simp_rw [hibp_g1]
    have hneg_sum : (∑ i : Fin d, -∫ x in boxSet a b,
          (θ_ij i i x * θ_s x - θ_i i x ^ 2) / θ_s x ^ 2 * θ_time (t, x)) =
        -(∑ i : Fin d, ∫ x in boxSet a b,
          (θ_ij i i x * θ_s x - θ_i i x ^ 2) / θ_s x ^ 2 * θ_time (t, x)) :=
      Finset.sum_neg_distrib (f := fun i : Fin d ↦
        ∫ x in boxSet a b, (θ_ij i i x * θ_s x - θ_i i x ^ 2) / θ_s x ^ 2 * θ_time (t, x))
    rw [hneg_sum, ← integral_box_finset_sum
      (f := fun i x ↦ (θ_ij i i x * θ_s x - θ_i i x ^ 2) / θ_s x ^ 2 * θ_time (t, x))
      Finset.univ (fun i _ ↦
        ((((hθ_ij_c1 i i).continuous.mul hθ_s_c3.continuous).sub
          ((hθ_i_c2 i).continuous.pow 2)).continuousOn.div (hθ_s_c3.continuous.pow 2).continuousOn
          (fun x hx ↦ pow_ne_zero 2 (hθ_s_pos x hx).ne')).mul
          (hθ_time_c2.continuous.comp
            (continuous_const.prodMk continuous_id)).continuousOn |>.integrableOn_compact
          (isCompact_boxSet a b))]
    have hcomb_int :
        2 * -(∫ x in boxSet a b, ∑ i : Fin d,
            (θ_ij i i x * θ_s x - θ_i i x ^ 2) / θ_s x ^ 2 * θ_time (t, x)) -
          (∫ x in boxSet a b, ((∑ i : Fin d, θ_i i x ^ 2) / θ_s x ^ 2) * θ_time (t, x)) =
        2 * (∫ x in boxSet a b,
            -(Δθ x ^ 2 / θ_s x) + (1 / 2 : ℝ) * ((∑ i : Fin d, θ_i i x ^ 2) * Δθ x / θ_s x ^ 2)) -
          2 * μ * (∫ x in boxSet a b, Δθ x * div_v x) +
          μ * (∫ x in boxSet a b, ((∑ i : Fin d, θ_i i x ^ 2) / θ_s x) * div_v x) := by
      have hi_1 : IntegrableOn (fun x ↦ ∑ i : Fin d,
          (θ_ij i i x * θ_s x - θ_i i x ^ 2) / θ_s x ^ 2 * θ_time (t, x)) (boxSet a b) volume :=
        (continuousOn_finset_sum Finset.univ fun i _ ↦
          ((((hθ_ij_c1 i i).continuous.mul hθ_s_c3.continuous).sub
            ((hθ_i_c2 i).continuous.pow 2)).continuousOn.div (hθ_s_c3.continuous.pow 2).continuousOn
            (fun x hx ↦ pow_ne_zero 2 (hθ_s_pos x hx).ne')).mul
            (hθ_time_c2.continuous.comp
              (continuous_const.prodMk continuous_id)).continuousOn).integrableOn_compact
          (isCompact_boxSet a b)
      have hi_2 : IntegrableOn (fun x ↦ ((∑ i : Fin d, θ_i i x ^ 2) / θ_s x ^ 2) * θ_time (t, x))
          (boxSet a b) volume :=
        (((continuousOn_finset_sum Finset.univ fun i _ ↦
            ((hθ_i_c2 i).continuous.pow 2).continuousOn).div
          (hθ_s_c3.continuous.pow 2).continuousOn
          (fun x hx ↦ pow_ne_zero 2 (hθ_s_pos x hx).ne')).mul
          (hθ_time_c2.continuous.comp
            (continuous_const.prodMk continuous_id)).continuousOn).integrableOn_compact
          (isCompact_boxSet a b)
      have hi_r1 : IntegrableOn (fun x ↦ -(Δθ x ^ 2 / θ_s x) +
          (1 / 2 : ℝ) * ((∑ i : Fin d, θ_i i x ^ 2) * Δθ x / θ_s x ^ 2)) (boxSet a b) volume :=
        (((hΔθ_c1.continuous.pow 2).continuousOn.div hθ_s_c3.continuous.continuousOn
          (fun x hx ↦ (hθ_s_pos x hx).ne')).neg.add
          (continuousOn_const.mul (((continuousOn_finset_sum Finset.univ fun i _ ↦
            ((hθ_i_c2 i).continuous.pow 2).continuousOn).mul hΔθ_c1.continuous.continuousOn).div
            (hθ_s_c3.continuous.pow 2).continuousOn
            (fun x hx ↦ pow_ne_zero 2 (hθ_s_pos x hx).ne')))).integrableOn_compact
          (isCompact_boxSet a b)
      have hi_r2 : IntegrableOn (fun x ↦ Δθ x * div_v x) (boxSet a b) volume :=
        (hΔθ_c1.continuous.mul hdiv_v_c1.continuous).continuousOn.integrableOn_compact
          (isCompact_boxSet a b)
      have hi_r3 : IntegrableOn (fun x ↦ ((∑ i : Fin d, θ_i i x ^ 2) / θ_s x) * div_v x)
          (boxSet a b) volume :=
        (((continuousOn_finset_sum Finset.univ fun i _ ↦
            ((hθ_i_c2 i).continuous.pow 2).continuousOn).div
          hθ_s_c3.continuous.continuousOn (fun x hx ↦ (hθ_s_pos x hx).ne')).mul
          hdiv_v_c1.continuous.continuousOn).integrableOn_compact (isCompact_boxSet a b)
      have hl_merge : 2 * -(∫ x in boxSet a b, ∑ i : Fin d,
            (θ_ij i i x * θ_s x - θ_i i x ^ 2) / θ_s x ^ 2 * θ_time (t, x)) -
          (∫ x in boxSet a b, ((∑ i : Fin d, θ_i i x ^ 2) / θ_s x ^ 2) * θ_time (t, x)) =
          ∫ x in boxSet a b, (-(2 * ∑ i : Fin d,
            (θ_ij i i x * θ_s x - θ_i i x ^ 2) / θ_s x ^ 2 * θ_time (t, x)) -
            ((∑ i : Fin d, θ_i i x ^ 2) / θ_s x ^ 2) * θ_time (t, x)) := by
        rw [mul_neg, ← integral_const_mul, ← integral_neg]
        exact (integral_sub
          (f := fun x ↦ -(2 * ∑ i : Fin d,
            (θ_ij i i x * θ_s x - θ_i i x ^ 2) / θ_s x ^ 2 * θ_time (t, x)))
          (g := fun x ↦ ((∑ i : Fin d, θ_i i x ^ 2) / θ_s x ^ 2) * θ_time (t, x))
          (hi_1.const_mul 2).neg hi_2).symm
      have hr_merge : 2 * (∫ x in boxSet a b,
            -(Δθ x ^ 2 / θ_s x) + (1 / 2 : ℝ) * ((∑ i : Fin d, θ_i i x ^ 2) * Δθ x / θ_s x ^ 2)) -
          2 * μ * (∫ x in boxSet a b, Δθ x * div_v x) +
          μ * (∫ x in boxSet a b, ((∑ i : Fin d, θ_i i x ^ 2) / θ_s x) * div_v x) =
          ∫ x in boxSet a b, (2 * (-(Δθ x ^ 2 / θ_s x) +
            (1 / 2 : ℝ) * ((∑ i : Fin d, θ_i i x ^ 2) * Δθ x / θ_s x ^ 2)) -
            2 * μ * (Δθ x * div_v x) +
            μ * (((∑ i : Fin d, θ_i i x ^ 2) / θ_s x) * div_v x)) := by
        rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
          ← integral_sub (hi_r1.const_mul 2) (hi_r2.const_mul (2 * μ))]
        exact (integral_add
          (f := fun x ↦ 2 * (-(Δθ x ^ 2 / θ_s x) +
              (1 / 2 : ℝ) * ((∑ i : Fin d, θ_i i x ^ 2) * Δθ x / θ_s x ^ 2)) -
            2 * μ * (Δθ x * div_v x))
          (g := fun x ↦ μ * (((∑ i : Fin d, θ_i i x ^ 2) / θ_s x) * div_v x))
          ((hi_r1.const_mul 2).sub (hi_r2.const_mul (2 * μ))) (hi_r3.const_mul μ)).symm
      rw [hl_merge, hr_merge]
      refine setIntegral_congr_fun (isCompact_boxSet a b).measurableSet fun x hx ↦ ?_
      have hne : θ_s x ≠ 0 := (hθ_s_pos x hx).ne'
      have hsum_id : (∑ i : Fin d, (θ_ij i i x * θ_s x - θ_i i x ^ 2) / θ_s x ^ 2) =
          Δθ x / θ_s x - (∑ i : Fin d, θ_i i x ^ 2) / θ_s x ^ 2 := by
        rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.sum_mul, hΔθ_eq, sub_div]
        congr 1; field_simp
      rw [← Finset.sum_mul, hsum_id, hent_eq hx]; field_simp; ring
    rw [hcomb_int, hlog_multi]
  -- Step 4: Evaluate `∫ 2 div_ut div_ut_t + ∑ 2 div_u_sp div_u_sp_t = 2 μ ∫ Δθ div_v`
  let projCLM : Fin d → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := fun i ↦
    { toFun := fun z ↦ z.ofLp i, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
      cont := (continuous_apply i).comp (PiLp.continuous_ofLp 2 _) }
  have hdiv_ut_t_comm : ∀ x, div_ut_t (t, x) =
      ∑ i : Fin d, coordDeriv (fun y ↦ u_tt_s y i) i x := by
    intro x
    have hi1 : ∀ i : Fin d,
        HasFDerivAt (fun p ↦ fderiv ℝ u_time p (0, EuclideanSpace.single i 1)) _ (t, x) :=
      fun i ↦ ((hu_time_c2.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero (t, x))
        |>.hasFDerivAt.clm_apply (hasFDerivAt_const _ _)
    have hd_sum := HasFDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦
      (projCLM i).hasFDerivAt.comp (t, x) (hi1 i)
    dsimp only [div_ut_t, div_ut]
    change (fderiv ℝ (fun a ↦ ∑ c, (⇑(projCLM c) ∘ fun p ↦
      (fderiv ℝ u_time p) (0, EuclideanSpace.single c 1)) a) (t, x)) (1, 0) = _
    rw [hd_sum.fderiv]
    simp only [sum_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
      ContinuousLinearMap.comp_zero, zero_add, ContinuousLinearMap.flip_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [((hu_time_c2.contDiffAt : ContDiffAt ℝ 2 u_time (t, x)).isSymmSndFDerivAt (by norm_num)).eq]
    have hi2 := ((hu_time_c2.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero (t, x))
      |>.hasFDerivAt.clm_apply (hasFDerivAt_const (1, (0 : EuclideanSpace ℝ (Fin d))) (t, x))
    have hsp' : HasFDerivAt u_tt_s
        ((fderiv ℝ u_time (t, x) ∘SL 0 + (fderiv ℝ (fderiv ℝ u_time) (t, x)).flip (1, 0)) ∘SL
          (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d)))) x :=
      hi2.comp x ((hasFDerivAt_const t x).prodMk (hasFDerivAt_id x))
    have hproj_sp : HasFDerivAt (fun y ↦ u_tt_s y i) ((projCLM i).comp (fderiv ℝ u_tt_s x)) x :=
      (projCLM i).hasFDerivAt.comp x (hu_tt_s_c1.differentiable one_ne_zero x).hasFDerivAt
    simp only [coordDeriv_def, hproj_sp.fderiv, hsp'.fderiv, ContinuousLinearMap.coe_comp,
      Function.comp_apply, ContinuousLinearMap.inr_apply, ContinuousLinearMap.comp_zero,
      zero_add, ContinuousLinearMap.flip_apply]
  have hdiv_u_sp_t_comm : ∀ j x, div_u_sp_t j (t, x) = coordDeriv div_v j x := by
    intro j x
    let div_u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ :=
      fun q ↦ ∑ i : Fin d, fderiv ℝ U q (0, EuclideanSpace.single i 1) i
    have h1 : HasFDerivAt (fun p ↦ fderiv ℝ div_u p (0, EuclideanSpace.single j 1))
        (fderiv ℝ div_u (t, x) ∘SL 0 +
          (fderiv ℝ (fderiv ℝ div_u) (t, x)).flip (0, EuclideanSpace.single j 1)) (t, x) :=
      ((hdiv_u_c2.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero (t, x)).hasFDerivAt
        |>.clm_apply (hasFDerivAt_const _ _)
    have h2 : HasFDerivAt (fun p ↦ fderiv ℝ div_u p (1, 0))
        (fderiv ℝ div_u (t, x) ∘SL 0 + (fderiv ℝ (fderiv ℝ div_u) (t, x)).flip (1, 0)) (t, x) :=
      ((hdiv_u_c2.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero (t, x)).hasFDerivAt
        |>.clm_apply (hasFDerivAt_const _ _)
    have hd_sp_t : div_u_sp_t j (t, x) =
        fderiv ℝ (fderiv ℝ div_u) (t, x) (1, 0) (0, EuclideanSpace.single j 1) := by
      simp [div_u_sp_t, div_u_sp, div_u, h1.fderiv, ContinuousLinearMap.comp_zero, zero_add,
        ContinuousLinearMap.flip_apply]
    have hdiv_u_time : ∀ y, fderiv ℝ div_u (t, y) (1, 0) = div_v y := by
      intro y
      have hi : ∀ i : Fin d,
          HasFDerivAt (fun p ↦ fderiv ℝ U p (0, EuclideanSpace.single i 1)) _ (t, y) :=
        fun i ↦ ((hu3.fderiv_right (m := 1) (by decide)).differentiable one_ne_zero (t, y))
          |>.hasFDerivAt.clm_apply (hasFDerivAt_const _ _)
      have hd_s := HasFDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦
        (projCLM i).hasFDerivAt.comp (t, y) (hi i)
      change (fderiv ℝ (fun a ↦ ∑ c, (⇑(projCLM c) ∘ fun p ↦
        (fderiv ℝ U p) (0, EuclideanSpace.single c 1)) a) (t, y)) (1, 0) = div_v y
      rw [hd_s.fderiv]
      simp only [sum_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
        ContinuousLinearMap.comp_zero, zero_add,
        ContinuousLinearMap.flip_apply, div_v, spatialDiv_def]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [(((hu3.of_le (by decide) : ContDiff ℝ 2 U).contDiffAt :
        ContDiffAt ℝ 2 U (t, y)).isSymmSndFDerivAt (by norm_num)).eq]
      have heq : v_s = fun z ↦ u_time (t, z) := funext (hu_time_eq t)
      have hi2 := ((hu3.fderiv_right (m := 1) (by decide)).differentiable one_ne_zero (t, y))
        |>.hasFDerivAt.clm_apply (hasFDerivAt_const (1, (0 : EuclideanSpace ℝ (Fin d))) (t, y))
      have hv_sp' : HasFDerivAt (fun z ↦ u_time (t, z))
          ((fderiv ℝ U (t, y) ∘SL 0 + (fderiv ℝ (fderiv ℝ U) (t, y)).flip (1, 0)) ∘SL
            (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d)))) y :=
        hi2.comp y ((hasFDerivAt_const t y).prodMk (hasFDerivAt_id y))
      rw [heq, hv_sp'.fderiv]
      simp [ContinuousLinearMap.comp_zero, zero_add, ContinuousLinearMap.flip_apply]; rfl
    have hd_t_sp : coordDeriv div_v j x =
        fderiv ℝ (fderiv ℝ div_u) (t, x) (0, EuclideanSpace.single j 1) (1, 0) := by
      have hcomp : HasFDerivAt (fun r : EuclideanSpace ℝ (Fin d) ↦
          fderiv ℝ div_u (t, r) (1, 0))
          ((fderiv ℝ div_u (t, x) ∘SL 0 + (fderiv ℝ (fderiv ℝ div_u) (t, x)).flip (1, 0)) ∘L
            (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d)))) x :=
        h2.comp x ((hasFDerivAt_const (x := x) t).prodMk (hasFDerivAt_id x))
      have hcomp2 := ((hdiv_v_c1.differentiable one_ne_zero x).hasFDerivAt)
      have hcongr_v : (fun r : EuclideanSpace ℝ (Fin d) ↦
          fderiv ℝ div_u (t, r) (1, 0)) = div_v := funext hdiv_u_time
      have hcomp' : HasFDerivAt div_v
          ((fderiv ℝ div_u (t, x) ∘SL 0 + (fderiv ℝ (fderiv ℝ div_u) (t, x)).flip (1, 0)) ∘L
            (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d)))) x :=
        hcongr_v ▸ hcomp
      have hder := congrArg (fun L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ ↦
        L (EuclideanSpace.single j 1)) (hcomp'.unique hcomp2)
      simp only [coordDeriv_def]; rw [← hder]
      simp [ContinuousLinearMap.comp_zero, zero_add, ContinuousLinearMap.flip_apply]
    rw [hd_sp_t, hd_t_sp]
    exact ((hdiv_u_c2.contDiffAt : ContDiffAt ℝ 2 div_u (t, x)).isSymmSndFDerivAt
      (by norm_num)).eq _ _
  have hI23_val : (∫ x in boxSet a b, 2 * div_ut (t, x) * div_ut_t (t, x)) +
      (∫ x in boxSet a b, ∑ j : Fin d, 2 * div_u_sp j (t, x) * div_u_sp_t j (t, x)) =
      2 * μ * (∫ x in boxSet a b, Δθ x * div_v x) := by
    have hdiv_v_diff : Differentiable ℝ div_v := hdiv_v_c1.differentiable one_ne_zero
    have hdiv_v_i_c0 : ∀ i : Fin d, ContDiff ℝ 0 (coordDeriv div_v i) := fun i ↦
      ((hdiv_v_c1.fderiv_right (m := 0) le_rfl).clm_apply contDiff_const)
    have hutt_i_c1 : ∀ i : Fin d, ContDiff ℝ 1 (fun y ↦ u_tt_s y i) := fun i ↦
      contDiff_euclid_apply hu_tt_s_c1 i
    have hutt_i_j_c0 : ∀ i j : Fin d, ContDiff ℝ 0 (coordDeriv (fun y ↦ u_tt_s y i) j) := fun i j ↦
      (((hutt_i_c1 i).fderiv_right (m := 0) le_rfl).clm_apply contDiff_const)
    have hibp_utt : ∀ i : Fin d,
        (∫ x in boxSet a b, div_v x * coordDeriv (fun y ↦ u_tt_s y i) i x) =
          -(∫ x in boxSet a b, coordDeriv div_v i x * u_tt_s x i) := fun i ↦
      integral_box_mul_fderiv_eq_neg hab
        (f := div_v) (g := fun y ↦ u_tt_s y i)
        (fun x _ ↦ (hdiv_v_diff x).hasFDerivAt)
        (fun x _ ↦ ((hutt_i_c1 i).differentiable one_ne_zero x).hasFDerivAt)
        hdiv_v_c1.continuous.continuousOn (hutt_i_c1 i).continuous.continuousOn i
        (hdiv_v_i_c0 i).continuous.continuousOn (hutt_i_j_c0 i i).continuous.continuousOn
        hper_div_v (hper_utt i)
    have hibp_θi : ∀ i : Fin d,
        (∫ x in boxSet a b, θ_i i x * coordDeriv div_v i x) =
          -(∫ x in boxSet a b, θ_ij i i x * div_v x) := fun i ↦
      integral_box_mul_fderiv_eq_neg hab
        (f := θ_i i) (g := div_v)
        (fun x _ ↦ ((hθ_i_c2 i).differentiable (by decide) x).hasFDerivAt)
        (fun x _ ↦ (hdiv_v_diff x).hasFDerivAt)
        (hθ_i_c2 i).continuous.continuousOn hdiv_v_c1.continuous.continuousOn i
        (hθ_ij_c1 i i).continuous.continuousOn (hdiv_v_i_c0 i).continuous.continuousOn
        (hper_θ1 i) hper_div_v
    have hI2_rew : (∫ x in boxSet a b, 2 * div_ut (t, x) * div_ut_t (t, x)) =
        2 * ∑ i : Fin d, -(∫ x in boxSet a b, coordDeriv div_v i x * u_tt_s x i) := by
      have hcongr2 : EqOn (fun x ↦ 2 * div_ut (t, x) * div_ut_t (t, x))
          (fun x ↦ 2 * ∑ i : Fin d, div_v x * coordDeriv (fun y ↦ u_tt_s y i) i x)
          (boxSet a b) := fun x _ ↦ by
        dsimp only; rw [← hdiv_ut_eq t x, hdiv_ut_t_comm x, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      rw [setIntegral_congr_fun (isCompact_boxSet a b).measurableSet hcongr2,
        integral_const_mul,
        integral_box_finset_sum (f := fun i x ↦ div_v x * coordDeriv (fun y ↦ u_tt_s y i) i x)
          Finset.univ (fun i _ ↦ ((hdiv_v_c1.continuous.mul
            (hutt_i_j_c0 i i).continuous).continuousOn).integrableOn_compact
            (isCompact_boxSet a b))]
      congr 1; exact Finset.sum_congr rfl fun i _ ↦ hibp_utt i
    have hI3_rew := integral_div_u_sp_deriv_eq hab t hu3 hper_u2
      div_u_sp div_u_sp_t hdiv_u_sp_eq div_v hdiv_v_c1 hper_div_v hdiv_u_sp_t_comm
    rw [hI2_rew, hI3_rew, ← mul_add, ← Finset.sum_add_distrib]
    have hwave_i : ∀ i : Fin d,
        (-(∫ x in boxSet a b, coordDeriv div_v i x * u_tt_s x i) +
          (∫ x in boxSet a b, coordDeriv div_v i x * spatialLaplacian (fun z ↦ u t z i) x)) =
        μ * (∫ x in boxSet a b, θ_ij i i x * div_v x) := by
      intro i
      have hlap_i_cont : Continuous (fun x ↦ spatialLaplacian (fun z ↦ u t z i) x) :=
        (ContDiff.sum fun j _ ↦
          (((contDiff_euclid_apply hu3 i).comp (contDiff_const.prodMk contDiff_id)).fderiv_right
            (m := 1) (by decide)).clm_apply contDiff_const |>.fderiv_right
            (m := 0) le_rfl |>.clm_apply contDiff_const).continuous
      have hi_a : IntegrableOn (fun x ↦ coordDeriv div_v i x * u_tt_s x i) (boxSet a b) volume :=
        ((hdiv_v_i_c0 i).continuous.mul (hutt_i_c1 i).continuous).continuousOn.integrableOn_compact
          (isCompact_boxSet a b)
      have hi_b : IntegrableOn (fun x ↦ coordDeriv div_v i x * spatialLaplacian (fun z ↦ u t z i) x)
          (boxSet a b) volume :=
        ((hdiv_v_i_c0 i).continuous.mul hlap_i_cont).continuousOn.integrableOn_compact
          (isCompact_boxSet a b)
      have hsub_i : -(∫ x in boxSet a b, coordDeriv div_v i x * u_tt_s x i) +
          (∫ x in boxSet a b, coordDeriv div_v i x * spatialLaplacian (fun z ↦ u t z i) x) =
          -(∫ x in boxSet a b, coordDeriv div_v i x *
            (u_tt_s x i - spatialLaplacian (fun z ↦ u t z i) x)) := by
        have hneg_a : -(∫ x in boxSet a b, coordDeriv div_v i x * u_tt_s x i) =
            ∫ x in boxSet a b, (-fun y ↦ coordDeriv div_v i y * u_tt_s y i) x :=
          (integral_neg (f := fun y ↦ coordDeriv div_v i y * u_tt_s y i)).symm
        rw [hneg_a, ← integral_add hi_a.neg hi_b, ← integral_neg]
        refine setIntegral_congr_fun (isCompact_boxSet a b).measurableSet fun x _ ↦ by
          dsimp only [Pi.neg_apply]; ring
      have hmom_i : EqOn (fun x ↦ coordDeriv div_v i x *
            (u_tt_s x i - spatialLaplacian (fun z ↦ u t z i) x))
          (fun x ↦ μ * (θ_i i x * coordDeriv div_v i x)) (boxSet a b) := by
        intro x hx; have hm := hmom t ht x hx i; rw [hu_tt_s_eq x i] at hm
        change u_tt_s x i - spatialLaplacian (fun z ↦ u t z i) x = μ * θ_i i x at hm
        dsimp only; rw [hm]; ring
      rw [hsub_i, setIntegral_congr_fun (isCompact_boxSet a b).measurableSet hmom_i,
        integral_const_mul, hibp_θi i]; ring
    simp_rw [hwave_i]
    rw [← Finset.mul_sum, ← integral_box_finset_sum (f := fun i x ↦ θ_ij i i x * div_v x)
      Finset.univ (fun i _ ↦ ((hθ_ij_c1 i i).continuous.mul hdiv_v_c1.continuous).continuousOn
        |>.integrableOn_compact (isCompact_boxSet a b))]
    have hlap_congr : EqOn (fun x ↦ ∑ i : Fin d, θ_ij i i x * div_v x)
        (fun x ↦ Δθ x * div_v x) (boxSet a b) := fun x _ ↦ by
      rw [hΔθ_eq]; dsimp only; rw [Finset.sum_mul]
    rw [setIntegral_congr_fun (isCompact_boxSet a b).measurableSet hlap_congr]; ring
  refine ((hI1.add hI2).add hI3).congr_deriv ?_
  change ((∫ x in boxSet a b, G₁' (t, x)) +
      (∫ x in boxSet a b, 2 * div_ut (t, x) * div_ut_t (t, x))) +
      (∫ x in boxSet a b, ∑ j : Fin d, 2 * div_u_sp j (t, x) * div_u_sp_t j (t, x)) =
    2 * (-(∫ x in boxSet a b, θ_s x * ∑ i : Fin d, ∑ j : Fin d,
        coordDeriv (coordDeriv (fun y ↦ Real.log (θ_s y)) i) j x ^ 2) +
      (μ / 2 : ℝ) * (∫ x in boxSet a b, ((∑ i : Fin d, θ_i i x ^ 2) / θ_s x) * div_v x))
  rw [hI1_val, add_assoc, hI23_val, mul_add]
  have hsc2 : μ * (∫ x in boxSet a b, ((∑ i : Fin d, θ_i i x ^ 2) / θ_s x) * div_v x) =
      2 * ((μ / 2 : ℝ) * (∫ x in boxSet a b, ((∑ i : Fin d, θ_i i x ^ 2) / θ_s x) * div_v x)) := by
    ring
  rw [hsc2]; abel

end Papers.arxiv_2303_12522
