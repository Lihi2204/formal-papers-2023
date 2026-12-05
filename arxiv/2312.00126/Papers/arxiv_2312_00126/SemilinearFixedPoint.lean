module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucian Beznea, Alexandra Teodor, "Positive
   solutions to semilinear Dirichlet problems with general boundary data", arXiv:2312.00126,
   https://arxiv.org/abs/2312.00126. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.BrownianPotential.FeynmanKacBoundary
public import Mathlib.Topology.MetricSpace.Contracting
public import Papers.arxiv_2312_00126.LinearSchrodinger

/-!
# Admissible Function Slice and Nonlinear Feynman–Kac Contraction Operator

This module formalizes the functional-analytic and probabilistic fixed-point setup of Section 3 of
Lucian Beznea and Alexandra Teodor, *Positive solutions to semilinear Dirichlet problems with
general boundary data* (`arXiv:2312.00126`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2312_00126.boundaryInfOn`, `Papers.arxiv_2312_00126.greenTightBeta`,
  `Papers.arxiv_2312_00126.sliceLowerBound`, `Papers.arxiv_2312_00126.sliceUpperBound`:
  the boundary infimum $\gamma_0 = \inf_{x \in \partial D} \phi(x)$, the Green-tight gauge exponent
  $\beta = c_d \|U\|_D$, and the slice bounds $m = \mathrm{e}^{-\beta}\gamma_0$ and
  $\widetilde{m} = \|\phi\|_\infty$.
* `Papers.arxiv_2312_00126.AdmissibleSlice`: the complete metric space
  $\Lambda = \{u \in b\mathcal{B}(D) : m \le u \le \widetilde{m} \text{ on } D\}$ endowed with
  the uniform metric on $D$.
* `Papers.arxiv_2312_00126.slopeFun`, `Papers.arxiv_2312_00126.semilinearPotential`,
  `Papers.arxiv_2312_00126.stoppedFeynmanKacFunctional`,
  `Papers.arxiv_2312_00126.semilinearFixedPointOp`,
  `Papers.arxiv_2312_00126.semilinearSliceOp`: the slope function $H_x(y) = F(x, y) / y$,
  nonlinear potential $q_u(x) = -F(x, u(x)) / u(x)$, stopped Feynman–Kac multiplicative
  functional $e_w(t)$, and contraction operator $(T u)(x) = \mathbb{E}^x[e_{q_u}(\tau_D)
  \phi(X(\tau_D))]$ mapping $\Lambda$ into $\Lambda$.
* `Papers.arxiv_2312_00126.semilinearSliceOp_contractingWith`: strict contraction of $T$ on
  $\Lambda$ with Lipschitz constant $\widetilde{C} = \|\phi\|_{\infty, \partial D} C R^2 / d < 1$.

## Source correspondence

* `main.tex`:
  - Section 3 setup (`main.tex:589-618`, Eq. `(3.1)` `\label{lambda}`):
    `boundaryInfOn`, `greenTightBeta`, `sliceLowerBound`, `sliceUpperBound`,
    `AdmissibleSlice`, `slopeFun`.
  - Theorem 3.1 fixed-point contraction (`main.tex:619-646, 650-779`, Eqs. `(3.2)`–`(3.6)`):
    `stoppedFeynmanKacFunctional`, `semilinearPotential`, `semilinearFixedPointOp`,
    `semilinearSliceOp`, `semilinearSliceOp_contractingWith`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2312_00126

open Bornology Filter InnerProductSpace MeasureTheory Metric ProbabilityTheory Set
  TopologicalSpace
open scoped ENNReal NNReal Topology

/-! ### 1. Section 3 Constants, Admissible Slice $\Lambda$, and Complete Metric Structure -/

/-- Boundary infimum $\gamma_0 := \inf \{\phi(x) : x \in \partial D\}$ on the frontier of $D$. -/
noncomputable def boundaryInfOn {d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d)))
    (ϕ : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  sInf (ϕ '' frontier D)

/-- Explicit definitional unfolding of `boundaryInfOn`. -/
theorem boundaryInfOn_def {d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d)))
    (ϕ : EuclideanSpace ℝ (Fin d) → ℝ) :
    boundaryInfOn D ϕ = sInf (ϕ '' frontier D) := rfl

/-- Pointwise lower bound $\gamma_0 \le \phi(y)$ for $y \in \partial D$ when $\phi(\partial D)$ is
bounded below. -/
theorem boundaryInfOn_le {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))}
    {ϕ : EuclideanSpace ℝ (Fin d) → ℝ} (hbdd : BddBelow (ϕ '' frontier D))
    {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ frontier D) :
    boundaryInfOn D ϕ ≤ ϕ y :=
  csInf_le hbdd (mem_image_of_mem _ hy)

/-- Green-tight gauge constant $\beta := c_d \|U\|_D$ for a weight $U$ on
$D \subseteq \mathbb{R}^d$. -/
noncomputable def greenTightBeta (d : ℕ) (D : Set (EuclideanSpace ℝ (Fin d)))
    (U : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ProbabilityTheory.brownianNewtonianConst d * greenTightNormOn D U

/-- Explicit definitional unfolding of `greenTightBeta`. -/
theorem greenTightBeta_def (d : ℕ) (D : Set (EuclideanSpace ℝ (Fin d)))
    (U : EuclideanSpace ℝ (Fin d) → ℝ) :
    greenTightBeta d D U =
      ProbabilityTheory.brownianNewtonianConst d * greenTightNormOn D U := rfl

/-- Lower slice bound $m := \mathrm{e}^{-\beta} \gamma_0$ defining the admissible space
$\Lambda$. -/
noncomputable def sliceLowerBound (d : ℕ) (D : Set (EuclideanSpace ℝ (Fin d)))
    (U ϕ : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  Real.exp (-(greenTightBeta d D U)) * boundaryInfOn D ϕ

/-- Explicit definitional unfolding of `sliceLowerBound`. -/
theorem sliceLowerBound_def (d : ℕ) (D : Set (EuclideanSpace ℝ (Fin d)))
    (U ϕ : EuclideanSpace ℝ (Fin d) → ℝ) :
    sliceLowerBound d D U ϕ =
      Real.exp (-(greenTightBeta d D U)) * boundaryInfOn D ϕ := rfl

/-- Strict positivity $0 < m$ whenever $0 < \gamma_0$. -/
theorem sliceLowerBound_pos (d : ℕ) (D : Set (EuclideanSpace ℝ (Fin d)))
    (U ϕ : EuclideanSpace ℝ (Fin d) → ℝ) (hγ : 0 < boundaryInfOn D ϕ) :
    0 < sliceLowerBound d D U ϕ :=
  mul_pos (Real.exp_pos _) hγ

/-- Upper slice bound $\widetilde{m} := \|\phi\|_{\infty, \partial D}$ defining the admissible
space $\Lambda$. -/
noncomputable def sliceUpperBound {d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d)))
    (ϕ : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  supNormOn (frontier D) ϕ

/-- Explicit definitional unfolding of `sliceUpperBound`. -/
theorem sliceUpperBound_def {d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d)))
    (ϕ : EuclideanSpace ℝ (Fin d) → ℝ) :
    sliceUpperBound D ϕ = supNormOn (frontier D) ϕ := rfl

/-- Admissible function slice
$\Lambda := \{u \in b\mathcal{B}(D) : m \le u \le \widetilde{m} \text{ on } D\}$, represented
canonically by Borel measurable functions on $\mathbb{R}^d$ supported in $D$ and taking values in
$[m, \widetilde{m}]$ on $D$. -/
structure AdmissibleSlice {d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d))) (m mUpper : ℝ) where
  /-- Underlying Borel measurable function on $\mathbb{R}^d$ supported in $D$. -/
  toFun : EuclideanSpace ℝ (Fin d) → ℝ
  /-- Borel measurability of `toFun`. -/
  measurable' : Measurable toFun
  /-- Zero outside $D$, identifying functions by their restriction to $D$. -/
  support_subset' : ∀ x ∉ D, toFun x = 0
  /-- Lower slice bound $m \le u(x)$ for $x \in D$. -/
  lower_bound' : ∀ x ∈ D, m ≤ toFun x
  /-- Upper slice bound $u(x) \le \widetilde{m}$ for $x \in D$. -/
  upper_bound' : ∀ x ∈ D, toFun x ≤ mUpper

namespace AdmissibleSlice

instance {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))} {m mUpper : ℝ} :
    CoeFun (AdmissibleSlice D m mUpper) (fun _ ↦ EuclideanSpace ℝ (Fin d) → ℝ) where
  coe u := u.toFun

/-- Extensionality on $D$: two elements of `AdmissibleSlice D m mUpper` coincide if and only if they
agree pointwise on $D$. -/
@[ext]
theorem ext {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))} {m mUpper : ℝ}
    {u v : AdmissibleSlice D m mUpper} (h : ∀ x ∈ D, u x = v x) : u = v := by
  cases u with
  | mk f hf hsupp₁ hlo₁ hhi₁ =>
    cases v with
    | mk g hg hsupp₂ hlo₂ hhi₂ =>
      have hfg : f = g := by
        ext x
        by_cases hx : x ∈ D
        · exact h x hx
        · rw [hsupp₁ x hx, hsupp₂ x hx]
      subst hfg
      rfl

/-- Uniform bound on $|u(x) - v(x)|$ over $x \in D$ for $u, v \in \Lambda$. -/
theorem bddAbove_abs_sub {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))} {m mUpper : ℝ}
    (u v : AdmissibleSlice D m mUpper) :
    BddAbove ((fun x ↦ |u x - v x|) '' D) := by
  refine ⟨max (mUpper - m) 0, forall_mem_image.mpr fun x hx ↦ ?_⟩
  have h1 : u x - v x ≤ mUpper - m := sub_le_sub (u.upper_bound' x hx) (v.lower_bound' x hx)
  have h2 : -(mUpper - m) ≤ u x - v x := by
    linarith [v.upper_bound' x hx, u.lower_bound' x hx]
  exact (abs_le.mpr ⟨h2, h1⟩).trans (le_max_left _ 0)

noncomputable instance instMetricSpace {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))} {m mUpper : ℝ} :
    MetricSpace (AdmissibleSlice D m mUpper) where
  dist u v := supNormOn D (fun x ↦ u x - v x)
  dist_self u := by
    refine le_antisymm (supNormOn_le le_rfl fun x _ ↦ by simp) (supNormOn_nonneg _ _)
  dist_comm u v := by
    refine le_antisymm
      (supNormOn_le (supNormOn_nonneg _ _) fun x hx ↦ by
        rw [abs_sub_comm]
        exact abs_le_supNormOn (bddAbove_abs_sub v u) hx)
      (supNormOn_le (supNormOn_nonneg _ _) fun x hx ↦ by
        rw [abs_sub_comm]
        exact abs_le_supNormOn (bddAbove_abs_sub u v) hx)
  dist_triangle u v w := by
    refine supNormOn_le (add_nonneg (supNormOn_nonneg _ _) (supNormOn_nonneg _ _)) fun x hx ↦ ?_
    exact (abs_sub_le (u x) (v x) (w x)).trans
      (add_le_add (abs_le_supNormOn (bddAbove_abs_sub u v) hx)
        (abs_le_supNormOn (bddAbove_abs_sub v w) hx))
  eq_of_dist_eq_zero {u v} h := by
    change supNormOn D (fun x ↦ u x - v x) = 0 at h
    ext x hx
    have hle : |u x - v x| ≤ 0 := h ▸ abs_le_supNormOn (bddAbove_abs_sub u v) hx
    exact sub_eq_zero.mp (abs_nonpos_iff.mp hle)

theorem dist_def {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))} {m mUpper : ℝ}
    (u v : AdmissibleSlice D m mUpper) :
    dist u v = supNormOn D (fun x ↦ u x - v x) := rfl

theorem abs_sub_le_dist {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))} {m mUpper : ℝ}
    (u v : AdmissibleSlice D m mUpper) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ D) :
    |u x - v x| ≤ dist u v := by
  rw [dist_def]
  exact abs_le_supNormOn (bddAbove_abs_sub u v) hx

/-- Completeness of $\Lambda$ endowed with the supremum metric on $D$. -/
theorem completeSpace {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))}
    (hD : MeasurableSet D) {m mUpper : ℝ} :
    CompleteSpace (AdmissibleSlice D m mUpper) := by
  classical
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  by_cases hD_empty : D = ∅
  · subst hD_empty
    refine ⟨⟨0, measurable_zero, fun _ _ ↦ rfl, fun _ hx ↦ by simp at hx,
      fun _ hx ↦ by simp at hx⟩, tendsto_atTop_nhds.mpr fun U hU h0U ↦ ⟨0, fun n _ ↦ ?_⟩⟩
    have heq : u n = ⟨0, measurable_zero, fun _ _ ↦ rfl, fun _ hx ↦ by simp at hx,
        fun _ hx ↦ by simp at hx⟩ := by
      ext x hx; simp at hx
    rwa [heq]
  · have hpt_cauchy : ∀ x ∈ D, CauchySeq (fun n ↦ u n x) := by
      intro x hx
      rw [Metric.cauchySeq_iff] at hu ⊢
      intro ε hε
      obtain ⟨N, hN⟩ := hu ε hε
      refine ⟨N, fun k hk l hl ↦ ?_⟩
      rw [Real.dist_eq]
      exact (abs_sub_le_dist (u k) (u l) hx).trans_lt (hN k hk l hl)
    choose f_lim hf_lim using fun x : D ↦ cauchySeq_tendsto_of_complete (hpt_cauchy x.1 x.2)
    let g : EuclideanSpace ℝ (Fin d) → ℝ :=
      fun x ↦ if hx : x ∈ D then f_lim ⟨x, hx⟩ else 0
    have hg_tendsto_all : ∀ x, Tendsto (fun n ↦ (u n).toFun x) atTop (𝓝 (g x)) := by
      intro x
      by_cases hx : x ∈ D
      · simp only [g, dite_eq_left hx]
        exact hf_lim ⟨x, hx⟩
      · simp only [g, dite_eq_right hx, (u _).support_subset' x hx]
        exact tendsto_const_nhds
    have hg_tendsto : ∀ x ∈ D, Tendsto (fun n ↦ u n x) atTop (𝓝 (g x)) := fun x _ ↦
      hg_tendsto_all x
    have hg_meas : Measurable g :=
      measurable_of_tendsto_metrizable (fun n ↦ (u n).measurable')
        (tendsto_pi_nhds.mpr hg_tendsto_all)
    have hg_supp : ∀ x ∉ D, g x = 0 := fun x hx ↦ dite_eq_right hx
    have hg_lo : ∀ x ∈ D, m ≤ g x := fun x hx ↦
      ge_of_tendsto' (hg_tendsto x hx) fun n ↦ (u n).lower_bound' x hx
    have hg_hi : ∀ x ∈ D, g x ≤ mUpper := fun x hx ↦
      le_of_tendsto' (hg_tendsto x hx) fun n ↦ (u n).upper_bound' x hx
    let u_lim : AdmissibleSlice D m mUpper := ⟨g, hg_meas, hg_supp, hg_lo, hg_hi⟩
    refine ⟨u_lim, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
    rw [Metric.cauchySeq_iff] at hu
    obtain ⟨N, hN⟩ := hu (ε / 2) (half_pos hε)
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [dist_comm, dist_def]
    have hpt_le : ∀ x ∈ D, |u_lim x - u n x| ≤ ε / 2 := by
      intro x hx
      have hlim_sub : Tendsto (fun k ↦ |u k x - u n x|) atTop (𝓝 |u_lim x - u n x|) :=
        ((hg_tendsto x hx).sub tendsto_const_nhds).abs
      refine le_of_tendsto hlim_sub (eventually_atTop.mpr ⟨N, fun k hk ↦ ?_⟩)
      exact ((abs_sub_le_dist (u k) (u n) hx).trans_lt (hN k hk n hn)).le
    exact (supNormOn_le (half_pos hε).le hpt_le).trans_lt (half_lt_self hε)

end AdmissibleSlice

/-! ### 2. Slope Function $H_x$, Nonlinear Potential $q_u$, and Contraction Operator $T$ -/

/-- Slope function $H_x(y) := F(x, y) / y$ associated with the semilinear reaction term $F$. -/
noncomputable def slopeFun {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (y : ℝ) : ℝ :=
  F x y / y

/-- Explicit definitional unfolding of `slopeFun`. -/
theorem slopeFun_def {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (y : ℝ) :
    slopeFun F x y = F x y / y := rfl

/-- Nonlinear potential $q_u(x) := -F(x, u(x)) / u(x)$ for $u \in \Lambda$. -/
noncomputable def semilinearPotential {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  -F x (u x) / u x

/-- Explicit definitional unfolding of `semilinearPotential`. -/
theorem semilinearPotential_def {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    semilinearPotential F u x = -F x (u x) / u x := rfl

/-- Stopped Feynman–Kac multiplicative functional
$e_w(t) = \exp\bigl(\int_0^{t \wedge \tau_D} w(X(s))\,\mathrm{d}s\bigr)$. -/
noncomputable def stoppedFeynmanKacFunctional (d : ℕ) (D : Set (EuclideanSpace ℝ (Fin d)))
    (w : EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ≥0∞)
    (path : ProbabilityTheory.StablePathSpace d) : ℝ :=
  ProbabilityTheory.brownianStoppedFeynmanKacExp d D w t path

/-- Explicit definitional unfolding of `stoppedFeynmanKacFunctional`. -/
theorem stoppedFeynmanKacFunctional_def (d : ℕ) (D : Set (EuclideanSpace ℝ (Fin d)))
    (w : EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ≥0∞)
    (path : ProbabilityTheory.StablePathSpace d) :
    stoppedFeynmanKacFunctional d D w t path =
      ProbabilityTheory.brownianStoppedFeynmanKacExp d D w t path := rfl

/-- Fixed-point operator $(T u)(x) := \mathbb{E}^x[e_{q_u}(\tau_D)\,\phi(X(\tau_D))]$ on
$D \subseteq \mathbb{R}^d$. -/
noncomputable def semilinearFixedPointOp (d : ℕ) (D : Set (EuclideanSpace ℝ (Fin d)))
    (F : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (ϕ : EuclideanSpace ℝ (Fin d) → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ProbabilityTheory.brownianFeynmanKacBoundaryOp d D (semilinearPotential F u) ϕ x

/-- Explicit definitional unfolding of `semilinearFixedPointOp`. -/
theorem semilinearFixedPointOp_def (d : ℕ) (D : Set (EuclideanSpace ℝ (Fin d)))
    (F : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (ϕ : EuclideanSpace ℝ (Fin d) → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    semilinearFixedPointOp d D F ϕ u x =
      ProbabilityTheory.brownianFeynmanKacBoundaryOp d D (semilinearPotential F u) ϕ x := rfl

/-- Pointwise dominance $-U(x) \le q_u(x) \le 0$ and Green-tightness of $q_u$ on $D$ for
$u \in \Lambda$. -/
theorem semilinearPotential_bounds_and_greenTight {d : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    {U : EuclideanSpace ℝ (Fin d) → ℝ} (hU : IsGreenTightOn D U)
    (hU_nn : ∀ x ∈ D, 0 ≤ U x)
    {b : ℝ≥0∞} {F : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hF_meas : Measurable (Function.uncurry F))
    (hF_nn : ∀ x ∈ D, ∀ y : ℝ, 0 < y → ENNReal.ofReal y < b → 0 ≤ F x y)
    (hF_le : ∀ x ∈ D, ∀ y : ℝ, 0 < y → ENNReal.ofReal y < b → F x y ≤ U x * y)
    {m mUpper : ℝ} (hm_pos : 0 < m) (hmUpper_lt : ENNReal.ofReal mUpper < b)
    (u : AdmissibleSlice D m mUpper) :
    (∀ x ∈ D, -U x ≤ semilinearPotential F u x) ∧
      (∀ x ∈ D, semilinearPotential F u x ≤ 0) ∧
      (∀ x ∈ D, |semilinearPotential F u x| ≤ U x) ∧
      greenTightNormOn D (semilinearPotential F u) ≤ greenTightNormOn D U ∧
      IsGreenTightOn D (semilinearPotential F u) := by
  have hq_meas : Measurable (semilinearPotential F u) :=
    ((hF_meas.comp (measurable_id.prodMk u.measurable')).neg).div u.measurable'
  have hlo : ∀ x ∈ D, -U x ≤ semilinearPotential F u x := by
    intro x hx
    have hux_pos : 0 < u x := hm_pos.trans_le (u.lower_bound' x hx)
    have hux_lt : ENNReal.ofReal (u x) < b :=
      (ENNReal.ofReal_le_ofReal (u.upper_bound' x hx)).trans_lt hmUpper_lt
    rw [semilinearPotential_def, neg_div, neg_le_neg_iff, div_le_iff₀ hux_pos]
    exact hF_le x hx (u x) hux_pos hux_lt
  have hhi : ∀ x ∈ D, semilinearPotential F u x ≤ 0 := by
    intro x hx
    have hux_pos : 0 < u x := hm_pos.trans_le (u.lower_bound' x hx)
    have hux_lt : ENNReal.ofReal (u x) < b :=
      (ENNReal.ofReal_le_ofReal (u.upper_bound' x hx)).trans_lt hmUpper_lt
    rw [semilinearPotential_def, neg_div, neg_nonpos]
    exact div_nonneg (hF_nn x hx (u x) hux_pos hux_lt) hux_pos.le
  have habs : ∀ x ∈ D, |semilinearPotential F u x| ≤ U x := fun x hx ↦
    abs_le.mpr ⟨hlo x hx, (hhi x hx).trans (hU_nn x hx)⟩
  obtain ⟨hgt, hnorm⟩ := hU.mono_abs hD.measurableSet hq_meas zero_le_one fun x hx ↦ by
    rw [one_mul, abs_of_nonneg (hU_nn x hx)]
    exact habs x hx
  refine ⟨hlo, hhi, habs, ?_, hgt⟩
  rw [greenTightNormOn_def, greenTightNormOn_def]
  simpa only [one_mul] using hnorm

/-- Slice invariance $T \Lambda \subseteq \Lambda$: for every $u \in \Lambda$ and $x \in D$,
$m = \mathrm{e}^{-\beta}\gamma_0 \le (T u)(x) \le \widetilde{m} = \|\phi\|_{\infty, \partial D}$. -/
theorem semilinearFixedPointOp_mem_slice {d : ℕ} (hd : 3 ≤ d)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D) (hbdd : Bornology.IsBounded D)
    {U ϕ : EuclideanSpace ℝ (Fin d) → ℝ} (hU : IsGreenTightOn D U)
    (hU_nn : ∀ x ∈ D, 0 ≤ U x) (hϕ : IsBddNonnegBorelOn (frontier D) ϕ)
    (hγ_pos : 0 < boundaryInfOn D ϕ)
    {b : ℝ≥0∞} {F : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hF_meas : Measurable (Function.uncurry F))
    (hF_nn : ∀ x ∈ D, ∀ y : ℝ, 0 < y → ENNReal.ofReal y < b → 0 ≤ F x y)
    (hF_le : ∀ x ∈ D, ∀ y : ℝ, 0 < y → ENNReal.ofReal y < b → F x y ≤ U x * y)
    (hmUpper_lt : ENNReal.ofReal (sliceUpperBound D ϕ) < b)
    (u : AdmissibleSlice D (sliceLowerBound d D U ϕ) (sliceUpperBound D ϕ))
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ D) :
    sliceLowerBound d D U ϕ ≤ semilinearFixedPointOp d D F ϕ u x ∧
      semilinearFixedPointOp d D F ϕ u x ≤ sliceUpperBound D ϕ := by
  have hm_pos : 0 < sliceLowerBound d D U ϕ := sliceLowerBound_pos d D U ϕ hγ_pos
  obtain ⟨hlo, hhi, -, -, -⟩ := semilinearPotential_bounds_and_greenTight hD hU hU_nn
    hF_meas hF_nn hF_le hm_pos hmUpper_lt u
  have hq_meas : Measurable (semilinearPotential F u) :=
    ((hF_meas.comp (measurable_id.prodMk u.measurable')).neg).div u.measurable'
  have hϕ_bddBelow : BddBelow (ϕ '' frontier D) :=
    ⟨0, forall_mem_image.mpr fun z hz ↦ hϕ.nonneg hz⟩
  obtain ⟨h1, h2, h3, h4⟩ := ProbabilityTheory.brownianFeynmanKacBoundaryOp_sandwich
    hd hD hbdd hU hU_nn hq_meas hlo hhi hϕ.measurable hγ_pos.le
    (fun z hz ↦ boundaryInfOn_le hϕ_bddBelow hz)
    (fun z hz ↦ hϕ.le_supNormOn hz) hx
  exact ⟨h1.trans h2, h3.trans h4⟩

/-- Induced self-map $T \colon \Lambda \to \Lambda$ sending $u \in \Lambda$ to the zero-extended
bounded Borel function $\mathbf{1}_D \cdot (T u)$ on $D$. -/
noncomputable def semilinearSliceOp {d : ℕ} (hd : 3 ≤ d)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D) (hbdd : Bornology.IsBounded D)
    {U ϕ : EuclideanSpace ℝ (Fin d) → ℝ} (hU : IsGreenTightOn D U)
    (hU_nn : ∀ x ∈ D, 0 ≤ U x) (hϕ : IsBddNonnegBorelOn (frontier D) ϕ)
    (hγ_pos : 0 < boundaryInfOn D ϕ)
    {b : ℝ≥0∞} {F : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hF_meas : Measurable (Function.uncurry F))
    (hF_nn : ∀ x ∈ D, ∀ y : ℝ, 0 < y → ENNReal.ofReal y < b → 0 ≤ F x y)
    (hF_le : ∀ x ∈ D, ∀ y : ℝ, 0 < y → ENNReal.ofReal y < b → F x y ≤ U x * y)
    (hmUpper_lt : ENNReal.ofReal (sliceUpperBound D ϕ) < b)
    (u : AdmissibleSlice D (sliceLowerBound d D U ϕ) (sliceUpperBound D ϕ)) :
    AdmissibleSlice D (sliceLowerBound d D U ϕ) (sliceUpperBound D ϕ) where
  toFun := D.indicator (semilinearFixedPointOp d D F ϕ u)
  measurable' := by
    have hm_pos : 0 < sliceLowerBound d D U ϕ := sliceLowerBound_pos d D U ϕ hγ_pos
    obtain ⟨-, hhi, -, -, -⟩ := semilinearPotential_bounds_and_greenTight hD hU hU_nn
      hF_meas hF_nn hF_le hm_pos hmUpper_lt u
    have hq_meas : Measurable (semilinearPotential F u) :=
      ((hF_meas.comp (measurable_id.prodMk u.measurable')).neg).div u.measurable'
    let qD := D.indicator (semilinearPotential F u)
    let ϕF := (frontier D).indicator ϕ
    have hqD_le : ∀ z, qD z ≤ 0 := fun z ↦ by
      by_cases hz : z ∈ D
      · simp [qD, hz, hhi z hz]
      · simp [qD, hz]
    have hϕF_bdd : ∀ z, |ϕF z| ≤ sliceUpperBound D ϕ := fun z ↦ by
      dsimp only [ϕF]
      by_cases hz : z ∈ frontier D
      · rw [Set.indicator_of_mem hz]
        exact hϕ.abs_le_supNormOn hz
      · rw [Set.indicator_of_notMem hz, abs_zero]
        exact supNormOn_nonneg _ _
    have hm_ind : Measurable
        (ProbabilityTheory.brownianFeynmanKacBoundaryOp d D qD ϕF) :=
      ProbabilityTheory.measurable_brownianFeynmanKacBoundaryOp_of_nonpos_bdd D
        (hq_meas.indicator hD.measurableSet) hqD_le
        (hϕ.measurable.indicator isClosed_frontier.measurableSet) hϕF_bdd
    have hcongr : D.indicator (semilinearFixedPointOp d D F ϕ u) =
        D.indicator (ProbabilityTheory.brownianFeynmanKacBoundaryOp d D qD ϕF) := by
      ext x
      by_cases hx : x ∈ D
      · simp only [Set.indicator_of_mem hx, semilinearFixedPointOp_def]
        exact (ProbabilityTheory.brownianFeynmanKacBoundaryOp_congr_indicator hD
          (semilinearPotential F u) ϕ hx).symm
      · simp [hx]
    rw [hcongr]
    exact hm_ind.indicator hD.measurableSet
  support_subset' x hx := Set.indicator_of_notMem hx _
  lower_bound' x hx := by
    rw [Set.indicator_of_mem hx]
    exact (semilinearFixedPointOp_mem_slice hd hD hbdd hU hU_nn hϕ hγ_pos
      hF_meas hF_nn hF_le hmUpper_lt u hx).1
  upper_bound' x hx := by
    rw [Set.indicator_of_mem hx]
    exact (semilinearFixedPointOp_mem_slice hd hD hbdd hU hU_nn hϕ hγ_pos
      hF_meas hF_nn hF_le hmUpper_lt u hx).2

/-- On $D$, `semilinearSliceOp` agrees pointwise with `semilinearFixedPointOp`. -/
theorem semilinearSliceOp_apply_of_mem {d : ℕ} (hd : 3 ≤ d)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D) (hbdd : Bornology.IsBounded D)
    {U ϕ : EuclideanSpace ℝ (Fin d) → ℝ} (hU : IsGreenTightOn D U)
    (hU_nn : ∀ x ∈ D, 0 ≤ U x) (hϕ : IsBddNonnegBorelOn (frontier D) ϕ)
    (hγ_pos : 0 < boundaryInfOn D ϕ)
    {b : ℝ≥0∞} {F : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hF_meas : Measurable (Function.uncurry F))
    (hF_nn : ∀ x ∈ D, ∀ y : ℝ, 0 < y → ENNReal.ofReal y < b → 0 ≤ F x y)
    (hF_le : ∀ x ∈ D, ∀ y : ℝ, 0 < y → ENNReal.ofReal y < b → F x y ≤ U x * y)
    (hmUpper_lt : ENNReal.ofReal (sliceUpperBound D ϕ) < b)
    (u : AdmissibleSlice D (sliceLowerBound d D U ϕ) (sliceUpperBound D ϕ))
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ D) :
    semilinearSliceOp hd hD hbdd hU hU_nn hϕ hγ_pos hF_meas hF_nn hF_le hmUpper_lt u x =
      semilinearFixedPointOp d D F ϕ u x :=
  Set.indicator_of_mem hx _

/-- Contraction property of $T$ on the complete metric space $\Lambda$: when $H_x$ is
$C$-Lipschitz on $[m, \widetilde{m}]$ uniformly in $x \in D$ and
$\|\phi\|_{\infty, \partial D} < \frac{d}{R^2 C}$ for $D \subseteq B(0, R)$, $T$ is a strict
contraction on $\Lambda$ with Lipschitz constant
$\widetilde{C} := \|\phi\|_{\infty, \partial D} C \frac{R^2}{d} < 1$. -/
theorem semilinearSliceOp_contractingWith {d : ℕ} (hd : 3 ≤ d)
    {R : ℝ} (hR : 0 < R) {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    (hsub : D ⊆ Metric.ball 0 R)
    {U ϕ : EuclideanSpace ℝ (Fin d) → ℝ} (hU : IsGreenTightOn D U)
    (hU_nn : ∀ x ∈ D, 0 ≤ U x) (hϕ : IsBddNonnegBorelOn (frontier D) ϕ)
    (hγ_pos : 0 < boundaryInfOn D ϕ)
    {b : ℝ≥0∞} {F : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hF_meas : Measurable (Function.uncurry F))
    (hF_nn : ∀ x ∈ D, ∀ y : ℝ, 0 < y → ENNReal.ofReal y < b → 0 ≤ F x y)
    (hF_le : ∀ x ∈ D, ∀ y : ℝ, 0 < y → ENNReal.ofReal y < b → F x y ≤ U x * y)
    (hmUpper_lt : ENNReal.ofReal (sliceUpperBound D ϕ) < b)
    {C : ℝ≥0}
    (hH_lip : ∀ x ∈ D, LipschitzOnWith C (slopeFun F x)
      (Icc (sliceLowerBound d D U ϕ) (sliceUpperBound D ϕ)))
    (hcond : sliceUpperBound D ϕ < (d : ℝ) / (R ^ 2 * (C : ℝ))) :
    ∃ K : ℝ≥0, (K : ℝ) = sliceUpperBound D ϕ * (C : ℝ) * (R ^ 2 / (d : ℝ)) ∧
      ContractingWith K
        (semilinearSliceOp hd hD (Metric.isBounded_ball.subset hsub)
          hU hU_nn hϕ hγ_pos hF_meas hF_nn hF_le hmUpper_lt) := by
  have hbdd : Bornology.IsBounded D := Metric.isBounded_ball.subset hsub
  have hm_pos : 0 < sliceLowerBound d D U ϕ := sliceLowerBound_pos d D U ϕ hγ_pos
  have hmUpper_nn : 0 ≤ sliceUpperBound D ϕ := supNormOn_nonneg _ _
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  let K : ℝ≥0 := ⟨sliceUpperBound D ϕ * (C : ℝ) * (R ^ 2 / (d : ℝ)), by positivity⟩
  have hK_lt : K < 1 := by
    rw [← NNReal.coe_lt_coe, NNReal.coe_one]
    change sliceUpperBound D ϕ * (C : ℝ) * (R ^ 2 / (d : ℝ)) < 1
    by_cases hC0 : (C : ℝ) = 0
    · simp [hC0]
    · have hC_pos : 0 < (C : ℝ) := lt_of_le_of_ne C.2 (Ne.symm hC0)
      have hRC_pos : 0 < R ^ 2 * (C : ℝ) := mul_pos (sq_pos_of_pos hR) hC_pos
      have hmul := (lt_div_iff₀ hRC_pos).mp hcond
      calc sliceUpperBound D ϕ * (C : ℝ) * (R ^ 2 / (d : ℝ))
          = (sliceUpperBound D ϕ * (R ^ 2 * (C : ℝ))) / (d : ℝ) := by ring
        _ < (d : ℝ) / (d : ℝ) := div_lt_div_of_pos_right hmul hd_pos
        _ = 1 := div_self hd_pos.ne'
  refine ⟨K, rfl, hK_lt, LipschitzWith.of_dist_le_mul fun u v ↦ ?_⟩
  rw [AdmissibleSlice.dist_def]
  refine supNormOn_le (mul_nonneg K.2 dist_nonneg) fun x hx ↦ ?_
  rw [semilinearSliceOp_apply_of_mem hd hD hbdd hU hU_nn hϕ hγ_pos
        hF_meas hF_nn hF_le hmUpper_lt u hx,
    semilinearSliceOp_apply_of_mem hd hD hbdd hU hU_nn hϕ hγ_pos
        hF_meas hF_nn hF_le hmUpper_lt v hx,
    semilinearFixedPointOp_def, semilinearFixedPointOp_def]
  obtain ⟨-, hqu_le, -, -, hqu_gt⟩ := semilinearPotential_bounds_and_greenTight hD hU hU_nn
    hF_meas hF_nn hF_le hm_pos hmUpper_lt u
  obtain ⟨-, hqv_le, -, -, hqv_gt⟩ := semilinearPotential_bounds_and_greenTight hD hU hU_nn
    hF_meas hF_nn hF_le hm_pos hmUpper_lt v
  have hdiff_op := ProbabilityTheory.abs_sub_brownianFeynmanKacBoundaryOp_le
    hd hD hbdd hqu_gt hqv_gt hqu_le hqv_le hϕ.measurable hmUpper_nn
    (fun z hz ↦ hϕ.abs_le_supNormOn hz) hx
  have hdiff_meas : Measurable
      (fun y ↦ |semilinearPotential F u y - semilinearPotential F v y|) :=
    continuous_abs.measurable.comp (hqu_gt.1.sub hqv_gt.1)
  have hdiff_int_G : IntegrableOn (fun y ↦ ProbabilityTheory.brownianGreenFunction d D x y *
      |semilinearPotential F u y - semilinearPotential F v y|) D volume := by
    have hdiff_gt : IsGreenTightOn D
        (fun y ↦ semilinearPotential F u y - semilinearPotential F v y) := by
      have heq : (fun y ↦ semilinearPotential F u y - semilinearPotential F v y) =
          fun y ↦ semilinearPotential F u y + (-1 : ℝ) * semilinearPotential F v y := by
        ext y; ring
      rw [heq]; exact (hqu_gt.add (hqv_gt.const_mul (-1))).1
    obtain ⟨hint_G, _, _⟩ :=
      ProbabilityTheory.abs_brownianGreenPotential_le_greenTightNorm hd hD hdiff_gt x
    refine IntegrableOn.congr_fun hint_G.norm (fun y _ ↦ ?_) hD.measurableSet
    rw [Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (ProbabilityTheory.brownianGreenFunction_nonneg d D x y)]
  obtain ⟨-, hω_int, -⟩ := ProbabilityTheory.integral_occupation_eq_brownianGreenPotential
    (by omega) hD hbdd x hdiff_meas hdiff_int_G
  have hω_le : (∫ path, (∫ s in Ioo 0 (ProbabilityTheory.stableExitTime d 2 D path).toReal,
        |semilinearPotential F u (ProbabilityTheory.stablePathEval d 2 s path) -
          semilinearPotential F v (ProbabilityTheory.stablePathEval d 2 s path)|)
      ∂(ProbabilityTheory.stablePathMeasure d 2 x)) ≤
      (C : ℝ) * dist u v * (R ^ 2 / (d : ℝ)) := by
    have hconst_int : Integrable (fun path ↦ ((C : ℝ) * dist u v) *
        (ProbabilityTheory.stableExitTime d 2 D path).toReal)
        (ProbabilityTheory.stablePathMeasure d 2 x) :=
      (ProbabilityTheory.integrable_stableExitTime_toReal_of_isBounded
        (by omega) hD hbdd x).const_mul _
    calc (∫ path, (∫ s in Ioo 0 (ProbabilityTheory.stableExitTime d 2 D path).toReal,
            |semilinearPotential F u (ProbabilityTheory.stablePathEval d 2 s path) -
              semilinearPotential F v (ProbabilityTheory.stablePathEval d 2 s path)|)
          ∂(ProbabilityTheory.stablePathMeasure d 2 x))
        ≤ ∫ path, ((C : ℝ) * dist u v) *
            (ProbabilityTheory.stableExitTime d 2 D path).toReal
            ∂(ProbabilityTheory.stablePathMeasure d 2 x) := by
          refine integral_mono_ae hω_int hconst_int ?_
          filter_upwards [ProbabilityTheory.stableExitTime_lt_top_ae
              (by omega) zero_lt_two le_rfl hD hbdd x,
            ProbabilityTheory.stableExitTime_ae_eq_trueExitTime
              zero_lt_two le_rfl hD x] with path hlt htr
          have hpw : ∀ s ∈ Ioo 0 (ProbabilityTheory.stableExitTime d 2 D path).toReal,
              |semilinearPotential F u (ProbabilityTheory.stablePathEval d 2 s path) -
                semilinearPotential F v (ProbabilityTheory.stablePathEval d 2 s path)| ≤
                (C : ℝ) * dist u v := by
            intro s hs
            have hlt_s : ENNReal.ofReal s < ProbabilityTheory.trueExitTime d 2 D path := by
              rw [← htr, ← ENNReal.ofReal_toReal hlt.ne]
              exact (ENNReal.ofReal_lt_ofReal_iff (lt_trans hs.1 hs.2)).mpr hs.2
            have hyD : ProbabilityTheory.stablePathEval d 2 s path ∈ D :=
              ProbabilityTheory.stablePathEval_mem_of_lt_trueExitTime hs.1.le hlt_s
            let y := ProbabilityTheory.stablePathEval d 2 s path
            have hdiff_eq : |semilinearPotential F u y - semilinearPotential F v y| =
                dist (slopeFun F y (u y)) (slopeFun F y (v y)) := by
              rw [Real.dist_eq, semilinearPotential_def, semilinearPotential_def, slopeFun_def,
                slopeFun_def, neg_div, neg_div, neg_sub_neg, abs_sub_comm]
            rw [hdiff_eq]
            have hlip_y := (hH_lip y hyD).dist_le_mul
              (u y) ⟨u.lower_bound' y hyD, u.upper_bound' y hyD⟩
              (v y) ⟨v.lower_bound' y hyD, v.upper_bound' y hyD⟩
            rw [Real.dist_eq] at hlip_y
            exact hlip_y.trans (mul_le_mul_of_nonneg_left
              (AdmissibleSlice.abs_sub_le_dist u v hyD) C.2)
          have hconst_on : IntegrableOn (fun _s : ℝ ↦ (C : ℝ) * dist u v)
              (Ioo 0 (ProbabilityTheory.stableExitTime d 2 D path).toReal) volume :=
            integrableOn_const (hs := measure_Ioo_lt_top.ne) (hC := by finiteness)
          calc (∫ s in Ioo 0 (ProbabilityTheory.stableExitTime d 2 D path).toReal,
                  |semilinearPotential F u (ProbabilityTheory.stablePathEval d 2 s path) -
                    semilinearPotential F v (ProbabilityTheory.stablePathEval d 2 s path)|)
              ≤ ∫ _s in Ioo 0 (ProbabilityTheory.stableExitTime d 2 D path).toReal,
                  ((C : ℝ) * dist u v) :=
                setIntegral_mono_on
                  (hconst_on.mono'
                    (hdiff_meas.comp ((ProbabilityTheory.measurable_uncurry_stablePathEval d 2).comp
                      (measurable_id.prodMk measurable_const))).aestronglyMeasurable
                    (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦ by
                      rw [Real.norm_eq_abs, abs_abs]
                      exact hpw s hs))
                  hconst_on
                  measurableSet_Ioo hpw
            _ = ((C : ℝ) * dist u v) *
                  (ProbabilityTheory.stableExitTime d 2 D path).toReal := by
                rw [setIntegral_const, Measure.real_def, Real.volume_Ioo, sub_zero,
                  ENNReal.toReal_ofReal ENNReal.toReal_nonneg, smul_eq_mul, mul_comm]
      _ = ((C : ℝ) * dist u v) *
            ∫ path, (ProbabilityTheory.stableExitTime d 2 D path).toReal
              ∂(ProbabilityTheory.stablePathMeasure d 2 x) :=
          integral_const_mul _ _
      _ ≤ ((C : ℝ) * dist u v) * (R ^ 2 / (d : ℝ)) :=
          mul_le_mul_of_nonneg_left
            (ProbabilityTheory.integral_stableExitTime_le_sq_div_dim
              (by omega) hR hD hsub x)
            (mul_nonneg C.2 dist_nonneg)
  calc |ProbabilityTheory.brownianFeynmanKacBoundaryOp d D (semilinearPotential F u) ϕ x -
          ProbabilityTheory.brownianFeynmanKacBoundaryOp d D (semilinearPotential F v) ϕ x|
      ≤ sliceUpperBound D ϕ *
          ∫ path, (∫ s in Ioo 0 (ProbabilityTheory.stableExitTime d 2 D path).toReal,
              |semilinearPotential F u (ProbabilityTheory.stablePathEval d 2 s path) -
                semilinearPotential F v (ProbabilityTheory.stablePathEval d 2 s path)|)
            ∂(ProbabilityTheory.stablePathMeasure d 2 x) := hdiff_op
    _ ≤ sliceUpperBound D ϕ * ((C : ℝ) * dist u v * (R ^ 2 / (d : ℝ))) :=
        mul_le_mul_of_nonneg_left hω_le hmUpper_nn
    _ = (K : ℝ) * dist u v := by
        change sliceUpperBound D ϕ * ((C : ℝ) * dist u v * (R ^ 2 / (d : ℝ))) =
          (sliceUpperBound D ϕ * (C : ℝ) * (R ^ 2 / (d : ℝ))) * dist u v
        ring

end Papers.arxiv_2312_00126
