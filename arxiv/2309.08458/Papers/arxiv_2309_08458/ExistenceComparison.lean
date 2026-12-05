module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shengda Zeng, Stanislaw Migorski, Domingo
   A. Tarzia, Lang Zou, Van Thien Nguyen, "A class of elliptic mixed boundary value problems
   with $(p,q)$-Laplacian: existence, comparison and optimal control", arXiv:2309.08458,
   https://arxiv.org/abs/2309.08458, DOI: https://doi.org/10.1007/s00033-022-01789-7. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_08458.Operators

/-!
# Stampacchia Truncations, Comparison Principles, and Robin Penalty Monotonicity

Positive-part Stampacchia truncation operators `(u - k)⁺` and `u⁺` on the mixed-Dirichlet Sobolev
space `mixedSpaceV` and homogeneous Dirichlet test subspace `dirichletSubmoduleK0`, truncation
monotonicity vanishing lemmas for `pqLaplaceOp`, upper-bound and subsolution comparison principles,
parameter monotonicity with respect to the Robin penalty coefficient `α > 0`, and the combined
seven-part existence, comparison, monotonicity, and asymptotic convergence theorem for
`arXiv:2309.08458v1` (*A class of elliptic mixed boundary value problems with $(p,q)$-Laplacian:
existence, comparison and optimal control*, Section 3).

## Main declarations

* **Stampacchia truncations `(u - k)⁺` and `u⁺` on `mixedSpaceV` and `dirichletSubmoduleK0`**:
  `posPartAboveV`, `posPartAboveV_coe`, `value_posPartAboveV_ae`, `gradient_posPartAboveV_ae`,
  `traceOnVL_posPartAboveV_ae`, `posPartAboveV_mem_dirichletSubmoduleK0_of_mem_dirichletSetK`,
  `posPartV`, `posPartV_coe`, `value_posPartV_ae`, `gradient_posPartV_ae`,
  `traceOnVL_posPartV_ae`, `posPartV_sub_mem_dirichletSubmoduleK0_of_trace_le`.
* **Truncation-monotonicity vanishing lemmas for `pqLaplaceOp`**:
  `gradNormV_posPartAboveV_rpow_le_pqLaplaceOp`,
  `ae_le_of_pqLaplaceOp_posPartAboveV_nonpos`,
  `ae_le_of_pqLaplaceOp_sub_posPartV_nonpos`.
* **Comparison principles, Robin penalty monotonicity, and combined seven-part main theorem**
  (`\label{theorem1}`, `main.tex:596–1040`):
  `weakSolutionProblem1_le_b_ae`, `weakSolutionProblem2_le_b_ae_and_trace`,
  `weakSolutionProblem2_le_weakSolutionProblem1_ae`, `weakSolutionProblem2_mono_alpha_ae`,
  `theorem8_existence_comparison_convergence`.

## Source correspondence

* `main.tex`, `\label{theorem1}`(iii) (lines 605–606, 755–788):
  `posPartAboveV_mem_dirichletSubmoduleK0_of_mem_dirichletSetK`,
  `ae_le_of_pqLaplaceOp_posPartAboveV_nonpos`, `weakSolutionProblem1_le_b_ae`.
* `main.tex`, `\label{theorem1}`(iv) (lines 607–608, 791–843):
  `weakSolutionProblem2_le_b_ae_and_trace`.
* `main.tex`, `\label{theorem1}`(v) (lines 609–610, 846–873):
  `posPartV_sub_mem_dirichletSubmoduleK0_of_trace_le`,
  `ae_le_of_pqLaplaceOp_sub_posPartV_nonpos`,
  `weakSolutionProblem2_le_weakSolutionProblem1_ae`.
* `main.tex`, `\label{theorem1}`(vi) (lines 611–613, 877–917):
  `weakSolutionProblem2_mono_alpha_ae`.
* `main.tex`, `\label{theorem1}` (lines 596–618, 620–1040):
  `theorem8_existence_comparison_convergence`.

## Formalization notes

Two standing-hypothesis omissions in Section 1 and `\label{theorem1}` of `arXiv:2309.08458v1` are
made explicit in `theorem8_existence_comparison_convergence` and paired with PDE counterexamples on
`B(0, 1) ⊂ ℝ²` in `Papers.«arxiv-2309.08458».BoundaryCounterexamples` (see
`README.md#formalization-notes`):
1. `1 < θ` for monotonicity and continuity of the signed-power reaction operator `reactionOp`.
2. `Disjoint (closure Γ₁) (closure Γ₃)` for nonemptiness of `dirichletSetK` and solvability of the
   inhomogeneous Dirichlet–Neumann problem when `b > 0`.
-/

public section

noncomputable section

namespace Papers.arxiv_2309_08458

open Filter Function MeasureTheory Metric Set TauCeti TauCeti.PDE TopologicalSpace Topology
open scoped ENNReal InnerProductSpace

/-! ### 1. Truncation Operators `(u - k)⁺` and `u⁺` on `mixedSpaceV` and `dirichletSubmoduleK0` -/

section TruncationOperators

variable {N : ℕ} (hd : 0 < N) {Ω : Opens (EuclideanSpace ℝ (Fin N))}
  (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
  {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (Γ₁ : Set (EuclideanSpace ℝ (Fin N)))

/-- Positive-part Stampacchia truncation `(u - k)⁺` (`0 ≤ k`) on `mixedSpaceV`. -/
def posPartAboveV {k : ℝ} (hk : 0 ≤ k) (u : mixedSpaceV hd hΩ p Γ₁) :
    mixedSpaceV hd hΩ p Γ₁ :=
  ⟨W1p.posPartAbove ENNReal.ofReal_ne_top hk (u : W1p volume Ω (ENNReal.ofReal p)),
    (mem_mixedSpaceV_iff hd hΩ p Γ₁ _).mpr <|
      (MeasureTheory.mem_mixedDirichletSubmoduleLp_iff hd hΩ ENNReal.ofReal_ne_top Γ₁ _).mp <|
        MeasureTheory.posPartAbove_mem_mixedDirichletSubmoduleLp hd hΩ ENNReal.ofReal_ne_top hk <|
          (MeasureTheory.mem_mixedDirichletSubmoduleLp_iff hd hΩ ENNReal.ofReal_ne_top Γ₁ _).mpr <|
            (mem_mixedSpaceV_iff hd hΩ p Γ₁ _).mp u.2⟩

@[simp]
theorem posPartAboveV_coe {k : ℝ} (hk : 0 ≤ k) (u : mixedSpaceV hd hΩ p Γ₁) :
    (posPartAboveV hd hΩ Γ₁ hk u : W1p volume Ω (ENNReal.ofReal p)) =
      W1p.posPartAbove ENNReal.ofReal_ne_top hk (u : W1p volume Ω (ENNReal.ofReal p)) := by
  rfl

/-- Almost-everywhere interior value formula `(posPartAboveV u)(x) = max (u(x) - k) 0` on `Ω`. -/
theorem value_posPartAboveV_ae {k : ℝ} (hk : 0 ≤ k) (u : mixedSpaceV hd hΩ p Γ₁) :
    W1p.value (posPartAboveV hd hΩ Γ₁ hk u : W1p volume Ω (ENNReal.ofReal p)) =ᵐ[
      volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))]
      fun x ↦ max (W1p.value (u : W1p volume Ω (ENNReal.ofReal p)) x - k) 0 := by
  rw [posPartAboveV_coe]
  exact W1p.value_posPartAbove_ae ENNReal.ofReal_ne_top hk (u : W1p volume Ω (ENNReal.ofReal p))

/-- Almost-everywhere weak gradient formula `∇(posPartAboveV u) = 1_{u > k} ∇u` on `Ω`. -/
theorem gradient_posPartAboveV_ae {k : ℝ} (hk : 0 ≤ k) (u : mixedSpaceV hd hΩ p Γ₁) :
    W1p.gradient (posPartAboveV hd hΩ Γ₁ hk u : W1p volume Ω (ENNReal.ofReal p)) =ᵐ[
      volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))]
      {x | k < W1p.value (u : W1p volume Ω (ENNReal.ofReal p)) x}.indicator
        (W1p.gradient (u : W1p volume Ω (ENNReal.ofReal p))) := by
  rw [posPartAboveV_coe]
  exact W1p.gradient_posPartAbove_ae ENNReal.ofReal_ne_top hk (u : W1p volume Ω (ENNReal.ofReal p))

/-- Almost-everywhere commutation of `traceOnVL` with `posPartAboveV` on any boundary set `Γ`. -/
theorem traceOnVL_posPartAboveV_ae (Γ : Set (EuclideanSpace ℝ (Fin N))) {k : ℝ} (hk : 0 ≤ k)
    (u : mixedSpaceV hd hΩ p Γ₁) :
    traceOnVL hd hΩ p Γ₁ Γ (posPartAboveV hd hΩ Γ₁ hk u) =ᵐ[
      (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))).restrict Γ]
      fun x ↦ max (traceOnVL hd hΩ p Γ₁ Γ u x - k) 0 := by
  simp only [traceOnVL_apply, posPartAboveV_coe]
  exact MeasureTheory.partialBoundaryTraceLp_posPartAbove_ae hd hΩ ENNReal.ofReal_ne_top Γ hk
    (u : W1p volume Ω (ENNReal.ofReal p))

/-- For `0 ≤ b` and `u ∈ dirichletSetK`, `(u - b)⁺` belongs to the homogeneous test space `K₀`. -/
theorem posPartAboveV_mem_dirichletSubmoduleK0_of_mem_dirichletSetK
    {Γ₃ : Set (EuclideanSpace ℝ (Fin N))} {b : ℝ} (hb : 0 ≤ b) {u : mixedSpaceV hd hΩ p Γ₁}
    (hu : u ∈ dirichletSetK hd hΩ p Γ₁ Γ₃ b) :
    posPartAboveV hd hΩ Γ₁ hb u ∈ dirichletSubmoduleK0 hd hΩ p Γ₁ Γ₃ := by
  rw [mem_dirichletSubmoduleK0_iff, Lp.eq_zero_iff_ae_eq_zero]
  filter_upwards [traceOnVL_posPartAboveV_ae hd hΩ Γ₁ Γ₃ hb u,
    (mem_dirichletSetK_iff hd hΩ p Γ₁ Γ₃ b u).mp hu] with x htr hux
  rw [htr, hux, sub_self, max_self, Pi.zero_apply]

/-- Positive-part Stampacchia truncation `u⁺` on `mixedSpaceV`. -/
def posPartV (u : mixedSpaceV hd hΩ p Γ₁) : mixedSpaceV hd hΩ p Γ₁ :=
  ⟨W1p.posPart ENNReal.ofReal_ne_top (u : W1p volume Ω (ENNReal.ofReal p)),
    (mem_mixedSpaceV_iff hd hΩ p Γ₁ _).mpr <|
      (MeasureTheory.mem_mixedDirichletSubmoduleLp_iff hd hΩ ENNReal.ofReal_ne_top Γ₁ _).mp <|
        MeasureTheory.posPart_mem_mixedDirichletSubmoduleLp hd hΩ ENNReal.ofReal_ne_top <|
          (MeasureTheory.mem_mixedDirichletSubmoduleLp_iff hd hΩ ENNReal.ofReal_ne_top Γ₁ _).mpr <|
            (mem_mixedSpaceV_iff hd hΩ p Γ₁ _).mp u.2⟩

@[simp]
theorem posPartV_coe (u : mixedSpaceV hd hΩ p Γ₁) :
    (posPartV hd hΩ Γ₁ u : W1p volume Ω (ENNReal.ofReal p)) =
      W1p.posPart ENNReal.ofReal_ne_top (u : W1p volume Ω (ENNReal.ofReal p)) := by
  rfl

private lemma posPartAboveV_zero (u : mixedSpaceV hd hΩ p Γ₁) :
    posPartAboveV hd hΩ Γ₁ (le_refl (0 : ℝ)) u = posPartV hd hΩ Γ₁ u := by
  apply Subtype.ext
  rw [posPartAboveV_coe, posPartV_coe, W1p.posPartAbove_zero]

/-- Almost-everywhere interior value formula `(posPartV u)(x) = max (u(x)) 0` on `Ω`. -/
theorem value_posPartV_ae (u : mixedSpaceV hd hΩ p Γ₁) :
    W1p.value (posPartV hd hΩ Γ₁ u : W1p volume Ω (ENNReal.ofReal p)) =ᵐ[
      volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))]
      fun x ↦ max (W1p.value (u : W1p volume Ω (ENNReal.ofReal p)) x) 0 := by
  rw [← posPartAboveV_zero]
  simpa only [sub_zero] using value_posPartAboveV_ae hd hΩ Γ₁ (le_refl (0 : ℝ)) u

/-- Almost-everywhere weak gradient formula `∇(posPartV u) = 1_{u > 0} ∇u` on `Ω`. -/
theorem gradient_posPartV_ae (u : mixedSpaceV hd hΩ p Γ₁) :
    W1p.gradient (posPartV hd hΩ Γ₁ u : W1p volume Ω (ENNReal.ofReal p)) =ᵐ[
      volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))]
      {x | 0 < W1p.value (u : W1p volume Ω (ENNReal.ofReal p)) x}.indicator
        (W1p.gradient (u : W1p volume Ω (ENNReal.ofReal p))) := by
  rw [posPartV_coe]
  exact W1p.gradient_posPart_ae ENNReal.ofReal_ne_top (u : W1p volume Ω (ENNReal.ofReal p))

/-- Almost-everywhere commutation of `traceOnVL` with `posPartV` on any boundary set `Γ`. -/
theorem traceOnVL_posPartV_ae (Γ : Set (EuclideanSpace ℝ (Fin N)))
    (u : mixedSpaceV hd hΩ p Γ₁) :
    traceOnVL hd hΩ p Γ₁ Γ (posPartV hd hΩ Γ₁ u) =ᵐ[
      (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))).restrict Γ]
      fun x ↦ max (traceOnVL hd hΩ p Γ₁ Γ u x) 0 := by
  simp only [traceOnVL_apply, posPartV_coe]
  exact MeasureTheory.partialBoundaryTraceLp_posPart_ae hd hΩ ENNReal.ofReal_ne_top Γ
    (u : W1p volume Ω (ENNReal.ofReal p))

/-- If `u_inf ∈ dirichletSetK` (`γ_{Γ₃} u_inf = b` a.e.) and `γ_{Γ₃} u_α ≤ b` a.e. on `Γ₃`, then
`(u_α - u_inf)⁺` belongs to the homogeneous Dirichlet test space `dirichletSubmoduleK0`. -/
theorem posPartV_sub_mem_dirichletSubmoduleK0_of_trace_le
    {Γ₃ : Set (EuclideanSpace ℝ (Fin N))} {b : ℝ} {u_α u_inf : mixedSpaceV hd hΩ p Γ₁}
    (hu_inf : u_inf ∈ dirichletSetK hd hΩ p Γ₁ Γ₃ b)
    (hu_α : ∀ᵐ x ∂(euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))).restrict Γ₃,
      traceOnVL hd hΩ p Γ₁ Γ₃ u_α x ≤ b) :
    posPartV hd hΩ Γ₁ (u_α - u_inf) ∈ dirichletSubmoduleK0 hd hΩ p Γ₁ Γ₃ := by
  rw [mem_dirichletSubmoduleK0_iff, Lp.eq_zero_iff_ae_eq_zero]
  have hmap := congrArg (fun F : Lp ℝ (ENNReal.ofReal p) _ ↦ (F : _ → _))
    ((traceOnVL hd hΩ p Γ₁ Γ₃).map_sub u_α u_inf)
  filter_upwards [traceOnVL_posPartV_ae hd hΩ Γ₁ Γ₃ (u_α - u_inf),
    Lp.coeFn_sub (traceOnVL hd hΩ p Γ₁ Γ₃ u_α) (traceOnVL hd hΩ p Γ₁ Γ₃ u_inf),
    (mem_dirichletSetK_iff hd hΩ p Γ₁ Γ₃ b u_inf).mp hu_inf, hu_α] with x htr hsub hinf hle
  rw [htr, congrFun hmap x, hsub, Pi.sub_apply, hinf, max_eq_right (sub_nonpos.mpr hle),
    Pi.zero_apply]

end TruncationOperators

/-! ### 2. Stampacchia Truncation-Monotonicity Vanishing Lemmas for `pqLaplaceOp` -/

section StampacchiaVanishing

variable {N : ℕ} (hd : 0 < N) {Ω : Opens (EuclideanSpace ℝ (Fin N))}
  (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))

/-- Lower energy bound `gradNormV ((u - k)⁺) ^ p ≤ ⟨A u, (u - k)⁺⟩` for `1 < q ≤ p`, `0 ≤ μ_param`,
and `0 ≤ k`. -/
theorem gradNormV_posPartAboveV_rpow_le_pqLaplaceOp {p q : ℝ} (hp : 1 < p) (hq : 1 < q)
    (hqp : q ≤ p) [Fact (1 ≤ ENNReal.ofReal p)] (Γ₁ : Set (EuclideanSpace ℝ (Fin N)))
    {μ_param : ℝ} (hμ : 0 ≤ μ_param) {k : ℝ} (hk : 0 ≤ k) (u : mixedSpaceV hd hΩ p Γ₁) :
    gradNormV (posPartAboveV hd hΩ Γ₁ hk u) ^ p ≤
      pqLaplaceOp hd hΩ hp hq hqp Γ₁ μ_param u (posPartAboveV hd hΩ Γ₁ hk u) := by
  let w := posPartAboveV hd hΩ Γ₁ hk u
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp_eq : gradNormV w ^ p =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
        ⟪TauCeti.PDE.pLaplaceVec p (W1p.gradient (u : W1p volume Ω (ENNReal.ofReal p)) x),
          W1p.gradient (w : W1p volume Ω (ENNReal.ofReal p)) x⟫_ℝ := by
    rw [gradNormV_rpow_eq_integral hp.le w]
    refine integral_congr_ae ?_
    filter_upwards [gradient_posPartAboveV_ae hd hΩ Γ₁ hk u] with x hx
    by_cases hkx : k < W1p.value (u : W1p volume Ω (ENNReal.ofReal p)) x
    · have hgw : W1p.gradient (w : W1p volume Ω (ENNReal.ofReal p)) x =
          W1p.gradient (u : W1p volume Ω (ENNReal.ofReal p)) x :=
        hx.trans (indicator_of_mem hkx _)
      rw [hgw, TauCeti.PDE.inner_pLaplaceVec_self hp]
    · have hgw : W1p.gradient (w : W1p volume Ω (ENNReal.ofReal p)) x = 0 :=
        hx.trans (indicator_of_notMem hkx _)
      rw [hgw, norm_zero, Real.zero_rpow hp0.ne', inner_zero_right]
  have hq_nn : 0 ≤ ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
      ⟪TauCeti.PDE.pLaplaceVec q (W1p.gradient (u : W1p volume Ω (ENNReal.ofReal p)) x),
        W1p.gradient (w : W1p volume Ω (ENNReal.ofReal p)) x⟫_ℝ := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [gradient_posPartAboveV_ae hd hΩ Γ₁ hk u] with x hx
    by_cases hkx : k < W1p.value (u : W1p volume Ω (ENNReal.ofReal p)) x
    · have hgw : W1p.gradient (w : W1p volume Ω (ENNReal.ofReal p)) x =
          W1p.gradient (u : W1p volume Ω (ENNReal.ofReal p)) x :=
        hx.trans (indicator_of_mem hkx _)
      rw [hgw, TauCeti.PDE.inner_pLaplaceVec_self hq]
      exact Real.rpow_nonneg (norm_nonneg _) _
    · have hgw : W1p.gradient (w : W1p volume Ω (ENNReal.ofReal p)) x = 0 :=
        hx.trans (indicator_of_notMem hkx _)
      exact ((congrArg
        (⟪TauCeti.PDE.pLaplaceVec q (W1p.gradient (u : W1p volume Ω (ENNReal.ofReal p)) x), ·⟫_ℝ)
        hgw).trans (inner_zero_right _)).ge
  rw [pqLaplaceOp_apply_split, ← hp_eq]
  exact le_add_of_nonneg_right (mul_nonneg hμ hq_nn)

private lemma eq_zero_of_gradNormV_eq_zero
    (hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] {Γ₁ : Set (EuclideanSpace ℝ (Fin N))}
    (hΓ₁ : 0 < euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))) Γ₁)
    {w : mixedSpaceV hd hΩ p Γ₁} (hw : gradNormV w = 0) : w = 0 := by
  obtain ⟨C, hCpos, hC⟩ := exists_poincare_mixedSpaceV hd hΩ hconn p hΓ₁
  by_contra hne
  have hCw : C * ‖w‖ ≤ 0 := (hC w).trans_eq hw
  linarith [hCw, mul_pos hCpos (norm_pos_iff.mpr hne)]

/-- If `⟨A u, (u - k)⁺⟩ ≤ 0` on a preconnected domain with `0 < σ_∂(Γ₁)` and `0 ≤ μ_param`, then
`(u - k)⁺ = 0` in `mixedSpaceV` and `u ≤ k` almost everywhere on `Ω`. -/
theorem ae_le_of_pqLaplaceOp_posPartAboveV_nonpos
    (hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin N)))) {p q : ℝ} (hp : 1 < p)
    (hq : 1 < q) (hqp : q ≤ p) [Fact (1 ≤ ENNReal.ofReal p)]
    {Γ₁ : Set (EuclideanSpace ℝ (Fin N))}
    (hΓ₁ : 0 < euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))) Γ₁)
    {μ_param : ℝ} (hμ : 0 ≤ μ_param) {k : ℝ} (hk : 0 ≤ k) {u : mixedSpaceV hd hΩ p Γ₁}
    (hle : pqLaplaceOp hd hΩ hp hq hqp Γ₁ μ_param u (posPartAboveV hd hΩ Γ₁ hk u) ≤ 0) :
    posPartAboveV hd hΩ Γ₁ hk u = 0 ∧
      ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))),
        W1p.value (u : W1p volume Ω (ENNReal.ofReal p)) x ≤ k := by
  let w := posPartAboveV hd hΩ Γ₁ hk u
  have hrpow0 : gradNormV w ^ p = 0 := le_antisymm
    ((gradNormV_posPartAboveV_rpow_le_pqLaplaceOp hd hΩ hp hq hqp Γ₁ hμ hk u).trans hle)
    (Real.rpow_nonneg (gradNormV_nonneg w) p)
  have hw0 : w = 0 := eq_zero_of_gradNormV_eq_zero hd hΩ hconn hΓ₁ <| by
    by_contra hne
    exact (Real.rpow_pos_of_pos (lt_of_le_of_ne (gradNormV_nonneg w) (Ne.symm hne)) p).ne' hrpow0
  refine ⟨hw0, ?_⟩
  have hval0 : W1p.value (w : W1p volume Ω (ENNReal.ofReal p)) = 0 :=
    (valueOnVL_apply hd hΩ p Γ₁ w).symm.trans
      ((congrArg (valueOnVL hd hΩ p Γ₁) hw0).trans (map_zero _))
  have hae0 : (W1p.value (w : W1p volume Ω (ENNReal.ofReal p)) : _ → ℝ) =ᵐ[
      volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))] 0 :=
    (EventuallyEq.of_eq (congrArg (fun f : Lp _ _ _ ↦ (f : _ → _)) hval0)).trans
      (Lp.coeFn_zero ℝ (ENNReal.ofReal p)
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))))
  filter_upwards [value_posPartAboveV_ae hd hΩ Γ₁ hk u, hae0] with x hval hzero
  have hmax0 : max (W1p.value (u : W1p volume Ω (ENNReal.ofReal p)) x - k) 0 = 0 :=
    hval.symm.trans hzero
  linarith [le_max_left (W1p.value (u : W1p volume Ω (ENNReal.ofReal p)) x - k) 0]

private lemma strongDual_sub_nonpos {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {φ ψ : StrongDual ℝ Y} {y : Y} (h : φ y - ψ y ≤ 0) : (φ - ψ) y ≤ 0 :=
  h

private lemma sub_add_smul_strongDual_apply {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (φ₁ φ₂ ψ₁ ψ₂ : StrongDual ℝ Y) (c : ℝ) (y : Y) :
    ((φ₁ + c • ψ₁) - (φ₂ + c • ψ₂)) y = (φ₁ - φ₂) y + c * (ψ₁ - ψ₂) y := by
  change (φ₁ y + c * ψ₁ y) - (φ₂ y + c * ψ₂ y) = (φ₁ y - φ₂ y) + c * (ψ₁ y - ψ₂ y)
  ring

private lemma lpInnerPairingPullbackL_pLaplaceFluxLp_sub_apply
    {Y α E : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [MeasurableSpace α] {ν : Measure α}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {r : ℝ} (hr : 1 < r)
    [Fact (1 ≤ ENNReal.ofReal r)] [Fact (1 ≤ ENNReal.ofReal (Real.conjExponent r))]
    (T : Y →L[ℝ] Lp E (ENNReal.ofReal r) ν) (u₁ u₂ w : Y) :
    (lpInnerPairingPullbackL hr T (pLaplaceFluxLp hr (T u₁)) -
        lpInnerPairingPullbackL hr T (pLaplaceFluxLp hr (T u₂))) w =
      ∫ x, ⟪pLaplaceFluxLp hr (T u₁) x - pLaplaceFluxLp hr (T u₂) x, T w x⟫_ℝ ∂ν := by
  have hint₁ := integrable_inner_pLaplaceFluxLp hr (T u₁) (T w)
  have hint₂ := integrable_inner_pLaplaceFluxLp hr (T u₂) (T w)
  change lpInnerPairingPullbackL hr T (pLaplaceFluxLp hr (T u₁)) w -
    lpInnerPairingPullbackL hr T (pLaplaceFluxLp hr (T u₂)) w = _
  rw [lpInnerPairingPullbackL_apply, lpInnerPairingPullbackL_apply, ← integral_sub hint₁ hint₂]
  exact integral_congr_ae (Eventually.of_forall fun x ↦ (inner_sub_left _ _ _).symm)

private lemma pLaplaceFluxLp_sub_indicator_nonneg_and_eq_zero
    {α E : Type*} [MeasurableSpace α] {ν : Measure α}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {r : ℝ} (hr : 1 < r)
    {F₁ F₂ G : Lp E (ENNReal.ofReal r) ν} {s : Set α}
    (hG : (G : α → E) =ᵐ[ν] s.indicator fun x ↦ F₁ x - F₂ x) :
    (0 ≤ ∫ x, ⟪pLaplaceFluxLp hr F₁ x - pLaplaceFluxLp hr F₂ x, G x⟫_ℝ ∂ν) ∧
      ((∫ x, ⟪pLaplaceFluxLp hr F₁ x - pLaplaceFluxLp hr F₂ x, G x⟫_ℝ ∂ν = 0) →
        G = 0) := by
  have hint : Integrable
      (fun x ↦ ⟪pLaplaceFluxLp hr F₁ x - pLaplaceFluxLp hr F₂ x, G x⟫_ℝ) ν := by
    have heq (x : α) : ⟪pLaplaceFluxLp hr F₁ x - pLaplaceFluxLp hr F₂ x, G x⟫_ℝ =
        ⟪pLaplaceFluxLp hr F₁ x, G x⟫_ℝ - ⟪pLaplaceFluxLp hr F₂ x, G x⟫_ℝ :=
      inner_sub_left _ _ _
    simp_rw [heq]
    exact (integrable_inner_pLaplaceFluxLp hr F₁ G).sub (integrable_inner_pLaplaceFluxLp hr F₂ G)
  have hnn : 0 ≤ᵐ[ν] fun x ↦ ⟪pLaplaceFluxLp hr F₁ x - pLaplaceFluxLp hr F₂ x, G x⟫_ℝ := by
    filter_upwards [pLaplaceFluxLp_ae_eq hr F₁, pLaplaceFluxLp_ae_eq hr F₂, hG] with
      x h1 h2 hGx
    change (0 : ℝ) ≤ _
    by_cases hx : x ∈ s
    · have hGx' : G x = F₁ x - F₂ x := hGx.trans (indicator_of_mem hx _)
      have heq : ⟪pLaplaceFluxLp hr F₁ x - pLaplaceFluxLp hr F₂ x, G x⟫_ℝ =
          ⟪TauCeti.PDE.pLaplaceVec r (F₁ x) - TauCeti.PDE.pLaplaceVec r (F₂ x),
            F₁ x - F₂ x⟫_ℝ :=
        congrArg₂ (fun a b ↦ ⟪a, b⟫_ℝ) (congrArg₂ (· - ·) h1 h2) hGx'
      exact (TauCeti.PDE.inner_pLaplaceVec_sub_nonneg hr (F₁ x) (F₂ x)).trans_eq heq.symm
    · have hGx' : G x = 0 := hGx.trans (indicator_of_notMem hx _)
      have heq : ⟪pLaplaceFluxLp hr F₁ x - pLaplaceFluxLp hr F₂ x, G x⟫_ℝ = 0 :=
        (congrArg (⟪pLaplaceFluxLp hr F₁ x - pLaplaceFluxLp hr F₂ x, ·⟫_ℝ) hGx').trans
          (inner_zero_right _)
      exact le_rfl.trans_eq heq.symm
  refine ⟨integral_nonneg_of_ae hnn, fun hint0 ↦ ?_⟩
  rw [Lp.eq_zero_iff_ae_eq_zero]
  filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hnn hint).mp hint0,
    pLaplaceFluxLp_ae_eq hr F₁, pLaplaceFluxLp_ae_eq hr F₂, hG] with x h0 h1 h2 hGx
  change G x = 0
  have h0' : ⟪pLaplaceFluxLp hr F₁ x - pLaplaceFluxLp hr F₂ x, G x⟫_ℝ = 0 := h0
  by_cases hx : x ∈ s
  · have hGx' : G x = F₁ x - F₂ x := hGx.trans (indicator_of_mem hx _)
    have heq : ⟪TauCeti.PDE.pLaplaceVec r (F₁ x) - TauCeti.PDE.pLaplaceVec r (F₂ x),
        F₁ x - F₂ x⟫_ℝ = 0 :=
      (congrArg₂ (fun a b ↦ ⟪a, b⟫_ℝ) (congrArg₂ (· - ·) h1 h2) hGx').symm.trans h0'
    exact hGx'.trans (sub_eq_zero.mpr ((TauCeti.PDE.inner_pLaplaceVec_sub_eq_zero_iff hr).mp heq))
  · exact hGx.trans (indicator_of_notMem hx _)

private lemma value_sub_mixedSpaceV_ae {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    (Γ₁ : Set (EuclideanSpace ℝ (Fin N))) (u₁ u₂ : mixedSpaceV hd hΩ p Γ₁) :
    W1p.value ((u₁ - u₂ : mixedSpaceV hd hΩ p Γ₁) : W1p volume Ω (ENNReal.ofReal p)) =ᵐ[
      volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))] fun x ↦
      W1p.value (u₁ : W1p volume Ω (ENNReal.ofReal p)) x -
        W1p.value (u₂ : W1p volume Ω (ENNReal.ofReal p)) x := by
  have hm : W1p.value ((u₁ - u₂ : mixedSpaceV hd hΩ p Γ₁) : W1p volume Ω (ENNReal.ofReal p)) =
      W1p.value (u₁ : W1p volume Ω (ENNReal.ofReal p)) -
        W1p.value (u₂ : W1p volume Ω (ENNReal.ofReal p)) :=
    (valueOnVL_apply hd hΩ p Γ₁ (u₁ - u₂)).symm.trans <|
      ((valueOnVL hd hΩ p Γ₁).map_sub u₁ u₂).trans <|
        congrArg₂ (· - ·) (valueOnVL_apply hd hΩ p Γ₁ u₁) (valueOnVL_apply hd hΩ p Γ₁ u₂)
  exact (EventuallyEq.of_eq (congrArg (fun f : Lp _ _ _ ↦ (f : _ → _)) hm)).trans
    (Lp.coeFn_sub _ _)

private lemma gradient_sub_mixedSpaceV_ae {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    (Γ₁ : Set (EuclideanSpace ℝ (Fin N))) (u₁ u₂ : mixedSpaceV hd hΩ p Γ₁) :
    W1p.gradient ((u₁ - u₂ : mixedSpaceV hd hΩ p Γ₁) : W1p volume Ω (ENNReal.ofReal p)) =ᵐ[
      volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))] fun x ↦
      W1p.gradient (u₁ : W1p volume Ω (ENNReal.ofReal p)) x -
        W1p.gradient (u₂ : W1p volume Ω (ENNReal.ofReal p)) x := by
  have hm : W1p.gradient ((u₁ - u₂ : mixedSpaceV hd hΩ p Γ₁) : W1p volume Ω (ENNReal.ofReal p)) =
      W1p.gradient (u₁ : W1p volume Ω (ENNReal.ofReal p)) -
        W1p.gradient (u₂ : W1p volume Ω (ENNReal.ofReal p)) :=
    (gradientOnVL_apply hd hΩ p Γ₁ (u₁ - u₂)).symm.trans <|
      ((gradientOnVL hd hΩ p Γ₁).map_sub u₁ u₂).trans <|
        congrArg₂ (· - ·) (gradientOnVL_apply hd hΩ p Γ₁ u₁) (gradientOnVL_apply hd hΩ p Γ₁ u₂)
  exact (EventuallyEq.of_eq (congrArg (fun f : Lp _ _ _ ↦ (f : _ → _)) hm)).trans
    (Lp.coeFn_sub _ _)

/-- If `⟨A u₁ - A u₂, (u₁ - u₂)⁺⟩ ≤ 0` on a preconnected domain with `0 < σ_∂(Γ₁)` and
`0 ≤ μ_param`, then `(u₁ - u₂)⁺ = 0` in `mixedSpaceV` and `u₁ ≤ u₂` almost everywhere on `Ω`. -/
theorem ae_le_of_pqLaplaceOp_sub_posPartV_nonpos
    (hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin N)))) {p q : ℝ} (hp : 1 < p)
    (hq : 1 < q) (hqp : q ≤ p) [Fact (1 ≤ ENNReal.ofReal p)]
    {Γ₁ : Set (EuclideanSpace ℝ (Fin N))}
    (hΓ₁ : 0 < euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))) Γ₁)
    {μ_param : ℝ} (hμ : 0 ≤ μ_param) {u₁ u₂ : mixedSpaceV hd hΩ p Γ₁}
    (hle : (pqLaplaceOp hd hΩ hp hq hqp Γ₁ μ_param u₁ -
        pqLaplaceOp hd hΩ hp hq hqp Γ₁ μ_param u₂) (posPartV hd hΩ Γ₁ (u₁ - u₂)) ≤ 0) :
    posPartV hd hΩ Γ₁ (u₁ - u₂) = 0 ∧
      ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))),
        W1p.value (u₁ : W1p volume Ω (ENNReal.ofReal p)) x ≤
          W1p.value (u₂ : W1p volume Ω (ENNReal.ofReal p)) x := by
  have := fact_one_le_ofReal hq.le
  have := fact_one_le_ofReal (Real.HolderConjugate.conjExponent hp).symm.lt.le
  have := fact_one_le_ofReal (Real.HolderConjugate.conjExponent hq).symm.lt.le
  let ν := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))
  let s : Set (EuclideanSpace ℝ (Fin N)) :=
    {x | 0 < W1p.value ((u₁ - u₂ : mixedSpaceV hd hΩ p Γ₁) : W1p volume Ω (ENNReal.ofReal p)) x}
  have heq_p := lpInnerPairingPullbackL_pLaplaceFluxLp_sub_apply hp (gradientOnVL hd hΩ p Γ₁)
    u₁ u₂ (posPartV hd hΩ Γ₁ (u₁ - u₂))
  have heq_q := lpInnerPairingPullbackL_pLaplaceFluxLp_sub_apply hq (gradientLqOnVL hd hΩ hqp Γ₁)
    u₁ u₂ (posPartV hd hΩ Γ₁ (u₁ - u₂))
  have hsplit : (pqLaplaceOp hd hΩ hp hq hqp Γ₁ μ_param u₁ -
      pqLaplaceOp hd hΩ hp hq hqp Γ₁ μ_param u₂) (posPartV hd hΩ Γ₁ (u₁ - u₂)) =
      (∫ x, ⟪pLaplaceFluxLp hp (gradientOnVL hd hΩ p Γ₁ u₁) x -
          pLaplaceFluxLp hp (gradientOnVL hd hΩ p Γ₁ u₂) x,
          gradientOnVL hd hΩ p Γ₁ (posPartV hd hΩ Γ₁ (u₁ - u₂)) x⟫_ℝ ∂ν) +
        μ_param *
          ∫ x, ⟪pLaplaceFluxLp hq (gradientLqOnVL hd hΩ hqp Γ₁ u₁) x -
              pLaplaceFluxLp hq (gradientLqOnVL hd hΩ hqp Γ₁ u₂) x,
              gradientLqOnVL hd hΩ hqp Γ₁ (posPartV hd hΩ Γ₁ (u₁ - u₂)) x⟫_ℝ ∂ν :=
    (congrArg (fun φ : StrongDual ℝ (mixedSpaceV hd hΩ p Γ₁) ↦ φ (posPartV hd hΩ Γ₁ (u₁ - u₂)))
      (congrArg₂ (· - ·) (pqLaplaceOp_eq_comp_gradient hd hΩ hp hq hqp Γ₁ μ_param u₁)
        (pqLaplaceOp_eq_comp_gradient hd hΩ hp hq hqp Γ₁ μ_param u₂))).trans <|
      (sub_add_smul_strongDual_apply _ _ _ _ μ_param (posPartV hd hΩ Γ₁ (u₁ - u₂))).trans <|
        congrArg₂ (· + μ_param * ·) heq_p heq_q
  have hGp_app (v : mixedSpaceV hd hΩ p Γ₁) (x : EuclideanSpace ℝ (Fin N)) :
      gradientOnVL hd hΩ p Γ₁ v x = W1p.gradient (v : W1p volume Ω (ENNReal.ofReal p)) x :=
    congrArg (fun F : Lp _ _ _ ↦ (F : _ → _) x) (gradientOnVL_apply hd hΩ p Γ₁ v)
  let fp := fun y ↦ gradientOnVL hd hΩ p Γ₁ u₁ y - gradientOnVL hd hΩ p Γ₁ u₂ y
  have hGp_ind : (gradientOnVL hd hΩ p Γ₁ (posPartV hd hΩ Γ₁ (u₁ - u₂)) : _ → _) =ᵐ[ν]
      s.indicator fp := by
    filter_upwards [gradient_posPartV_ae hd hΩ Γ₁ (u₁ - u₂),
      gradient_sub_mixedSpaceV_ae hd hΩ Γ₁ u₁ u₂] with x hgw hgs
    by_cases hx : x ∈ s
    · exact (hGp_app _ x).trans <| hgw.trans <| (indicator_of_mem hx _).trans <|
        (hgs.trans (congrArg₂ (· - ·) (hGp_app u₁ x).symm (hGp_app u₂ x).symm)).trans
          (indicator_of_mem hx fp).symm
    · exact (hGp_app _ x).trans <| hgw.trans <|
        (indicator_of_notMem hx _).trans (indicator_of_notMem hx fp).symm
  let fq := fun y ↦ gradientLqOnVL hd hΩ hqp Γ₁ u₁ y - gradientLqOnVL hd hΩ hqp Γ₁ u₂ y
  have hGq_ind : (gradientLqOnVL hd hΩ hqp Γ₁ (posPartV hd hΩ Γ₁ (u₁ - u₂)) : _ → _) =ᵐ[ν]
      s.indicator fq := by
    filter_upwards [gradientLqOnVL_ae_eq hd hΩ hqp Γ₁ u₁,
      gradientLqOnVL_ae_eq hd hΩ hqp Γ₁ u₂,
      gradientLqOnVL_ae_eq hd hΩ hqp Γ₁ (posPartV hd hΩ Γ₁ (u₁ - u₂)),
      gradient_posPartV_ae hd hΩ Γ₁ (u₁ - u₂),
      gradient_sub_mixedSpaceV_ae hd hΩ Γ₁ u₁ u₂] with x hq₁ hq₂ hqw hgw hgs
    by_cases hx : x ∈ s
    · exact hqw.trans <| hgw.trans <| (indicator_of_mem hx _).trans <|
        (hgs.trans (congrArg₂ (· - ·) hq₁.symm hq₂.symm)).trans (indicator_of_mem hx fq).symm
    · exact hqw.trans <| hgw.trans <|
        (indicator_of_notMem hx _).trans (indicator_of_notMem hx fq).symm
  obtain ⟨hp_nn, hp_zero⟩ := pLaplaceFluxLp_sub_indicator_nonneg_and_eq_zero hp hGp_ind
  have hq_nn := (pLaplaceFluxLp_sub_indicator_nonneg_and_eq_zero hq hGq_ind).1
  have hGw0 : gradientOnVL hd hΩ p Γ₁ (posPartV hd hΩ Γ₁ (u₁ - u₂)) = 0 :=
    hp_zero (le_antisymm (by linarith [hsplit, mul_nonneg hμ hq_nn]) hp_nn)
  have hw0 : posPartV hd hΩ Γ₁ (u₁ - u₂) = 0 := eq_zero_of_gradNormV_eq_zero hd hΩ hconn hΓ₁ <| by
    rw [gradNormV_eq_norm_gradientOnVL, hGw0, norm_zero]
  refine ⟨hw0, ?_⟩
  have hval0 : W1p.value (posPartV hd hΩ Γ₁ (u₁ - u₂) : W1p volume Ω (ENNReal.ofReal p)) = 0 :=
    (valueOnVL_apply hd hΩ p Γ₁ (posPartV hd hΩ Γ₁ (u₁ - u₂))).symm.trans
      ((congrArg (valueOnVL hd hΩ p Γ₁) hw0).trans (map_zero _))
  have hae0 : (W1p.value (posPartV hd hΩ Γ₁ (u₁ - u₂) :
      W1p volume Ω (ENNReal.ofReal p)) : _ → ℝ) =ᵐ[ν] 0 :=
    (EventuallyEq.of_eq (congrArg (fun f : Lp _ _ _ ↦ (f : _ → _)) hval0)).trans
      (Lp.coeFn_zero ℝ (ENNReal.ofReal p) ν)
  filter_upwards [value_posPartV_ae hd hΩ Γ₁ (u₁ - u₂),
    value_sub_mixedSpaceV_ae hd hΩ Γ₁ u₁ u₂, hae0] with x hval hsub hzero
  have hmax0 : max (W1p.value (u₁ : W1p volume Ω (ENNReal.ofReal p)) x -
      W1p.value (u₂ : W1p volume Ω (ENNReal.ofReal p)) x) 0 = 0 :=
    (congrArg (max · 0) hsub.symm).trans (hval.symm.trans hzero)
  linarith [le_max_left (W1p.value (u₁ : W1p volume Ω (ENNReal.ofReal p)) x -
    W1p.value (u₂ : W1p volume Ω (ENNReal.ofReal p)) x) 0]

end StampacchiaVanishing

/-! ### 3. Comparison Principles, Robin Penalty Monotonicity, and Combined Main Theorem -/

section PureLpComparisonHelpers

private lemma signedPowerLp_sub_mul_nonneg_of_max {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {θ : ℝ} (hθ1 : 1 < θ) {w₁ w₂ z : Lp ℝ (ENNReal.ofReal θ) ν} {s₁ s₂ : α → ℝ}
    (hw₁ : w₁ =ᵐ[ν] s₁) (hw₂ : w₂ =ᵐ[ν] s₂)
    (hz : z =ᵐ[ν] fun x ↦ max (s₁ x - s₂ x) 0) :
    0 ≤ (∫ x, signedPowerLp hθ1 w₁ x * z x ∂ν) - ∫ x, signedPowerLp hθ1 w₂ x * z x ∂ν := by
  rw [← integral_sub (integrable_signedPowerLp_mul hθ1 w₁ z)
    (integrable_signedPowerLp_mul hθ1 w₂ z), signedPowerLp_def, signedPowerLp_def]
  refine integral_nonneg_of_ae ?_
  filter_upwards [pLaplaceFluxLp_ae_eq hθ1 w₁, pLaplaceFluxLp_ae_eq hθ1 w₂, hw₁, hw₂, hz] with
    x hS₁ hS₂ hu₁ hu₂ hzx
  change (0 : ℝ) ≤ _
  have h1 : pLaplaceFluxLp hθ1 w₁ x = TauCeti.PDE.pLaplaceVec (E := ℝ) θ (s₁ x) :=
    hS₁.trans (congrArg (TauCeti.PDE.pLaplaceVec (E := ℝ) θ) hu₁)
  have h2 : pLaplaceFluxLp hθ1 w₂ x = TauCeti.PDE.pLaplaceVec (E := ℝ) θ (s₂ x) :=
    hS₂.trans (congrArg (TauCeti.PDE.pLaplaceVec (E := ℝ) θ) hu₂)
  have heq : pLaplaceFluxLp hθ1 w₁ x * z x - pLaplaceFluxLp hθ1 w₂ x * z x =
      (TauCeti.PDE.pLaplaceVec (E := ℝ) θ (s₁ x) -
        TauCeti.PDE.pLaplaceVec (E := ℝ) θ (s₂ x)) * max (s₁ x - s₂ x) 0 :=
    (sub_mul _ _ _).symm.trans (congrArg₂ (· * ·) (congrArg₂ (· - ·) h1 h2) hzx)
  suffices h : 0 ≤ (TauCeti.PDE.pLaplaceVec (E := ℝ) θ (s₁ x) -
      TauCeti.PDE.pLaplaceVec (E := ℝ) θ (s₂ x)) * max (s₁ x - s₂ x) 0 from h.trans_eq heq.symm
  rcases le_or_gt (s₁ x) (s₂ x) with hle | hgt
  · rw [max_eq_right (sub_nonpos.mpr hle), mul_zero]
  · rw [max_eq_left (sub_pos.mpr hgt).le]
    have hinner := TauCeti.PDE.inner_pLaplaceVec_sub_nonneg (E := ℝ) hθ1 (s₁ x) (s₂ x)
    rw [RCLike.inner_apply, conj_trivial, mul_comm] at hinner
    exact hinner

private lemma robinNemytskiiLp_alpha_diff_nonpos {α : Type*} [MeasurableSpace α] {ν : Measure α}
    [IsFiniteMeasure ν] {p b α₁ α₂ : ℝ} (hp : 1 < p) (hα₁ : 0 < α₁) (hα₁₂ : α₁ ≤ α₂)
    {l : α → ℝ → ℝ} (hl : IsRobinBoundaryKernel ν p b l)
    {w₁ w₂ z : Lp ℝ (ENNReal.ofReal p) ν}
    (hb₁ : ∀ᵐ x ∂ν, w₁ x ≤ b) (hb₂ : ∀ᵐ x ∂ν, w₂ x ≤ b)
    (hz : z =ᵐ[ν] fun x ↦ max (w₁ x - w₂ x) 0) :
    α₂ * (∫ x, robinNemytskiiLp hp hl w₂ x * z x ∂ν) -
      α₁ * (∫ x, robinNemytskiiLp hp hl w₁ x * z x ∂ν) ≤ 0 := by
  have hα₂ : 0 < α₂ := hα₁.trans_le hα₁₂
  rw [← integral_const_mul α₂, ← integral_const_mul α₁,
    ← integral_sub ((integrable_robinNemytskiiLp_mul hp hl w₂ z).const_mul α₂)
      ((integrable_robinNemytskiiLp_mul hp hl w₁ z).const_mul α₁),
    ← neg_nonneg, ← integral_neg]
  refine integral_nonneg_of_ae ?_
  filter_upwards [robinNemytskiiLp_ae_eq hp hl w₁, robinNemytskiiLp_ae_eq hp hl w₂,
    hb₁, hb₂, hz, (isRobinBoundaryKernel_iff.mp hl).2.2.2.1,
    robinBoundaryKernel_apply_eq_zero hl] with x hN₁ hN₂ h1b h2b hzx hmono hlb
  change (0 : ℝ) ≤ _
  refine neg_nonneg.mpr ?_
  have heq : α₂ * (robinNemytskiiLp hp hl w₂ x * z x) -
      α₁ * (robinNemytskiiLp hp hl w₁ x * z x) =
      (α₂ * l x (w₂ x) - α₁ * l x (w₁ x)) * max (w₁ x - w₂ x) 0 := by
    rw [hN₁, hN₂, hzx]
    ring
  suffices h : (α₂ * l x (w₂ x) - α₁ * l x (w₁ x)) * max (w₁ x - w₂ x) 0 ≤ 0 from
    heq.le.trans h
  rcases le_or_gt (w₁ x) (w₂ x) with hle | hgt
  · rw [max_eq_right (sub_nonpos.mpr hle), mul_zero]
  · have hl₁_le0 : l x (w₁ x) ≤ 0 := (hmono h1b).trans_eq hlb
    have hl₂_le_l₁ : l x (w₂ x) ≤ l x (w₁ x) := hmono hgt.le
    have hα_mul : α₂ * l x (w₁ x) ≤ α₁ * l x (w₁ x) := mul_le_mul_of_nonpos_right hα₁₂ hl₁_le0
    have hα₂_mono : α₂ * l x (w₂ x) ≤ α₂ * l x (w₁ x) := mul_le_mul_of_nonneg_left hl₂_le_l₁ hα₂.le
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (le_max_right _ 0)

end PureLpComparisonHelpers

section ComparisonAndMonotonicity

variable {N : ℕ} (hd : 0 < N) {Ω : Opens (EuclideanSpace ℝ (Fin N))}
  (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))

private lemma sourceFunctional_posPartAboveV_nonpos {p b : ℝ} (hp : 1 < p)
    [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal (Real.conjExponent p))]
    (Γ₁ Γ₂ : Set (EuclideanSpace ℝ (Fin N)))
    {g : Lp ℝ (ENNReal.ofReal (Real.conjExponent p))
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))}
    {r : Lp ℝ (ENNReal.ofReal (Real.conjExponent p))
      ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))).restrict Γ₂)}
    (h0 : IsComparisonSignCondition (Ω : Set (EuclideanSpace ℝ (Fin N))) Γ₂ g r b)
    {k : ℝ} (hk : 0 ≤ k) (u : mixedSpaceV hd hΩ p Γ₁) :
    sourceFunctional hd hΩ hp Γ₁ Γ₂ g r (posPartAboveV hd hΩ Γ₁ hk u) ≤ 0 := by
  rw [sourceFunctional_apply]
  have hg_int : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
      g x * W1p.value (posPartAboveV hd hΩ Γ₁ hk u :
        W1p volume Ω (ENNReal.ofReal p)) x ≤ 0 := by
    rw [← neg_nonneg, ← integral_neg]
    refine integral_nonneg_of_ae ?_
    filter_upwards [h0.g_nonpos, value_posPartAboveV_ae hd hΩ Γ₁ hk u] with x hgx hwx
    change (0 : ℝ) ≤ _
    refine neg_nonneg.mpr ?_
    have heq : g x * W1p.value (posPartAboveV hd hΩ Γ₁ hk u :
        W1p volume Ω (ENNReal.ofReal p)) x =
        g x * max (W1p.value (u : W1p volume Ω (ENNReal.ofReal p)) x - k) 0 :=
      congrArg (g x * ·) hwx
    exact heq.le.trans (mul_nonpos_of_nonpos_of_nonneg hgx (le_max_right _ 0))
  have hr_int : 0 ≤ ∫ x, r x * traceOnVL hd hΩ p Γ₁ Γ₂ (posPartAboveV hd hΩ Γ₁ hk u) x
      ∂(euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))).restrict Γ₂ := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [h0.r_nonneg, traceOnVL_posPartAboveV_ae hd hΩ Γ₁ Γ₂ hk u] with x hrx hwx
    change (0 : ℝ) ≤ _
    have heq : r x * traceOnVL hd hΩ p Γ₁ Γ₂ (posPartAboveV hd hΩ Γ₁ hk u) x =
        r x * max (traceOnVL hd hΩ p Γ₁ Γ₂ u x - k) 0 :=
      congrArg (r x * ·) hwx
    exact (mul_nonneg hrx (le_max_right _ 0)).trans_eq heq.symm
  linarith

private lemma reactionOp_posPartAboveV_nonneg {p : ℝ} (hp : 1 < p)
    [Fact (1 ≤ ENNReal.ofReal p)] (Γ₁ : Set (EuclideanSpace ℝ (Fin N))) {θ : ℝ} (hθ1 : 1 < θ)
    [Fact (1 ≤ ENNReal.ofReal θ)] (hθ_sub : ENNReal.ofReal θ < sobolevCriticalExp N p)
    {β : ℝ} (hβ : 0 ≤ β) {k : ℝ} (hk : 0 ≤ k) (u : mixedSpaceV hd hΩ p Γ₁) :
    0 ≤ reactionOp hd hΩ hp Γ₁ hθ1 hθ_sub β u (posPartAboveV hd hΩ Γ₁ hk u) := by
  rw [reactionOp_apply]
  refine integral_nonneg_of_ae ?_
  filter_upwards [value_posPartAboveV_ae hd hΩ Γ₁ hk u] with x hwx
  change (0 : ℝ) ≤ _
  let s := W1p.value (u : W1p volume Ω (ENNReal.ofReal p)) x
  have heq : β * (|s| ^ (θ - 2) * s) *
      W1p.value (posPartAboveV hd hΩ Γ₁ hk u : W1p volume Ω (ENNReal.ofReal p)) x =
      β * (|s| ^ (θ - 2) * s) * max (s - k) 0 :=
    congrArg (β * (|s| ^ (θ - 2) * s) * ·) hwx
  suffices h : 0 ≤ β * (|s| ^ (θ - 2) * s) * max (s - k) 0 from h.trans_eq heq.symm
  rcases le_or_gt s k with hle | hgt
  · rw [max_eq_right (sub_nonpos.mpr hle), mul_zero]
  · exact mul_nonneg
      (mul_nonneg hβ (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (hk.trans hgt.le)))
      (le_max_right _ 0)

private lemma reactionOp_sub_apply_nonneg_of_ae_max {p : ℝ} (hp : 1 < p)
    [Fact (1 ≤ ENNReal.ofReal p)] (Γ₁ : Set (EuclideanSpace ℝ (Fin N))) {θ : ℝ} (hθ1 : 1 < θ)
    [Fact (1 ≤ ENNReal.ofReal θ)] (hθ_sub : ENNReal.ofReal θ < sobolevCriticalExp N p)
    {β : ℝ} (hβ : 0 ≤ β) (u₁ u₂ w : mixedSpaceV hd hΩ p Γ₁)
    (hw : W1p.value (w : W1p volume Ω (ENNReal.ofReal p))
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))] fun x ↦
      max (W1p.value (u₁ : W1p volume Ω (ENNReal.ofReal p)) x -
        W1p.value (u₂ : W1p volume Ω (ENNReal.ofReal p)) x) 0) :
    0 ≤ reactionOp hd hΩ hp Γ₁ hθ1 hθ_sub β u₁ w -
      reactionOp hd hΩ hp Γ₁ hθ1 hθ_sub β u₂ w := by
  have hval : reactionOp hd hΩ hp Γ₁ hθ1 hθ_sub β u₁ w -
      reactionOp hd hΩ hp Γ₁ hθ1 hθ_sub β u₂ w =
      β * ((∫ x, signedPowerLp hθ1 (sobolevEmbedThetaL hd hΩ hp Γ₁ hθ1 hθ_sub u₁) x *
            sobolevEmbedThetaL hd hΩ hp Γ₁ hθ1 hθ_sub w x
          ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) -
        ∫ x, signedPowerLp hθ1 (sobolevEmbedThetaL hd hΩ hp Γ₁ hθ1 hθ_sub u₂) x *
            sobolevEmbedThetaL hd hΩ hp Γ₁ hθ1 hθ_sub w x
          ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) :=
    (congrArg₂ (· - ·)
      (reactionOp_apply_signedPowerLp hd hΩ hp Γ₁ hθ1 hθ_sub β u₁ w)
      (reactionOp_apply_signedPowerLp hd hΩ hp Γ₁ hθ1 hθ_sub β u₂ w)).trans
      (mul_sub β _ _).symm
  refine (mul_nonneg hβ (signedPowerLp_sub_mul_nonneg_of_max hθ1
    (sobolevEmbedThetaL_ae_eq hd hΩ hp Γ₁ hθ1 hθ_sub u₁)
    (sobolevEmbedThetaL_ae_eq hd hΩ hp Γ₁ hθ1 hθ_sub u₂) ?_)).trans_eq hval.symm
  filter_upwards [sobolevEmbedThetaL_ae_eq hd hΩ hp Γ₁ hθ1 hθ_sub w, hw] with x hsw hvw
  exact hsw.trans hvw

private lemma reactionOp_sub_posPartV_nonneg {p : ℝ} (hp : 1 < p)
    [Fact (1 ≤ ENNReal.ofReal p)] (Γ₁ : Set (EuclideanSpace ℝ (Fin N))) {θ : ℝ} (hθ1 : 1 < θ)
    [Fact (1 ≤ ENNReal.ofReal θ)] (hθ_sub : ENNReal.ofReal θ < sobolevCriticalExp N p)
    {β : ℝ} (hβ : 0 ≤ β) (u₁ u₂ : mixedSpaceV hd hΩ p Γ₁) :
    0 ≤ reactionOp hd hΩ hp Γ₁ hθ1 hθ_sub β u₁ (posPartV hd hΩ Γ₁ (u₁ - u₂)) -
      reactionOp hd hΩ hp Γ₁ hθ1 hθ_sub β u₂ (posPartV hd hΩ Γ₁ (u₁ - u₂)) := by
  refine reactionOp_sub_apply_nonneg_of_ae_max hd hΩ hp Γ₁ hθ1 hθ_sub hβ u₁ u₂
    (posPartV hd hΩ Γ₁ (u₁ - u₂)) ?_
  filter_upwards [value_posPartV_ae hd hΩ Γ₁ (u₁ - u₂),
    value_sub_mixedSpaceV_ae hd hΩ Γ₁ u₁ u₂] with x hv hsub
  exact hv.trans (congrArg (max · 0) hsub)

private lemma robinBoundaryOp_posPartAboveV_nonneg {p b : ℝ} (hp : 1 < p)
    [Fact (1 ≤ ENNReal.ofReal p)] (Γ₁ Γ₃ : Set (EuclideanSpace ℝ (Fin N)))
    {l : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    (hl : IsRobinBoundaryKernel
      ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))).restrict Γ₃) p b l)
    (hb : 0 ≤ b) (u : mixedSpaceV hd hΩ p Γ₁) :
    0 ≤ robinBoundaryOp hd hΩ hp Γ₁ Γ₃ hl u (posPartAboveV hd hΩ Γ₁ hb u) := by
  rw [robinBoundaryOp_apply]
  refine integral_nonneg_of_ae ?_
  filter_upwards [traceOnVL_posPartAboveV_ae hd hΩ Γ₁ Γ₃ hb u,
    robinBoundaryKernel_pos_of_gt hl] with x hwx hlpos
  change (0 : ℝ) ≤ _
  let s := traceOnVL hd hΩ p Γ₁ Γ₃ u x
  have heq : l x s * traceOnVL hd hΩ p Γ₁ Γ₃ (posPartAboveV hd hΩ Γ₁ hb u) x =
      l x s * max (s - b) 0 :=
    congrArg (l x s * ·) hwx
  suffices h : 0 ≤ l x s * max (s - b) 0 from h.trans_eq heq.symm
  rcases le_or_gt s b with hle | hgt
  · rw [max_eq_right (sub_nonpos.mpr hle), mul_zero]
  · exact mul_nonneg (hlpos s hgt).le (le_max_right _ 0)

private lemma robinBoundaryOp_eq_zero_of_mem_dirichletSubmoduleK0 {p b : ℝ} (hp : 1 < p)
    [Fact (1 ≤ ENNReal.ofReal p)] (Γ₁ Γ₃ : Set (EuclideanSpace ℝ (Fin N)))
    {l : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    (hl : IsRobinBoundaryKernel
      ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))).restrict Γ₃) p b l)
    (u : mixedSpaceV hd hΩ p Γ₁) {w : mixedSpaceV hd hΩ p Γ₁}
    (hw : w ∈ dirichletSubmoduleK0 hd hΩ p Γ₁ Γ₃) :
    robinBoundaryOp hd hΩ hp Γ₁ Γ₃ hl u w = 0 := by
  rw [robinBoundaryOp_apply]
  have htr0 : traceOnVL hd hΩ p Γ₁ Γ₃ w = 0 :=
    (mem_dirichletSubmoduleK0_iff hd hΩ p Γ₁ Γ₃ w).mp hw
  have hae0 : (traceOnVL hd hΩ p Γ₁ Γ₃ w : _ → ℝ)
      =ᵐ[(euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))).restrict Γ₃] 0 :=
    (EventuallyEq.of_eq (congrArg (fun F : Lp _ _ _ ↦ (F : _ → _)) htr0)).trans
      (Lp.coeFn_zero ℝ (ENNReal.ofReal p)
        ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))).restrict Γ₃))
  have hae : (fun x ↦ l x (traceOnVL hd hΩ p Γ₁ Γ₃ u x) *
      traceOnVL hd hΩ p Γ₁ Γ₃ w x)
      =ᵐ[(euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))).restrict Γ₃]
      fun _ ↦ (0 : ℝ) := by
    filter_upwards [hae0] with x hx
    exact (congrArg (l x (traceOnVL hd hΩ p Γ₁ Γ₃ u x) * ·) hx).trans (mul_zero _)
  exact (integral_congr_ae hae).trans (integral_zero _ ℝ)

private lemma robinBoundaryOp_alpha_diff_nonpos_of_ae_max {p b α₁ α₂ : ℝ} (hp : 1 < p)
    [Fact (1 ≤ ENNReal.ofReal p)] (Γ₁ Γ₃ : Set (EuclideanSpace ℝ (Fin N)))
    (hα₁ : 0 < α₁) (hα₁₂ : α₁ ≤ α₂) {l : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    (hl : IsRobinBoundaryKernel
      ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))).restrict Γ₃) p b l)
    {u₁ u₂ w : mixedSpaceV hd hΩ p Γ₁}
    (hb₁ : ∀ᵐ x ∂(euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))).restrict Γ₃,
      traceOnVL hd hΩ p Γ₁ Γ₃ u₁ x ≤ b)
    (hb₂ : ∀ᵐ x ∂(euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))).restrict Γ₃,
      traceOnVL hd hΩ p Γ₁ Γ₃ u₂ x ≤ b)
    (hw : traceOnVL hd hΩ p Γ₁ Γ₃ w
      =ᵐ[(euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))).restrict Γ₃] fun x ↦
      max (traceOnVL hd hΩ p Γ₁ Γ₃ u₁ x - traceOnVL hd hΩ p Γ₁ Γ₃ u₂ x) 0) :
    α₂ * robinBoundaryOp hd hΩ hp Γ₁ Γ₃ hl u₂ w -
      α₁ * robinBoundaryOp hd hΩ hp Γ₁ Γ₃ hl u₁ w ≤ 0 := by
  have := isFiniteMeasure_surfaceRestrict hΩ Γ₃
  have hval : α₂ * robinBoundaryOp hd hΩ hp Γ₁ Γ₃ hl u₂ w -
      α₁ * robinBoundaryOp hd hΩ hp Γ₁ Γ₃ hl u₁ w =
      α₂ * (∫ x, robinNemytskiiLp hp hl (traceOnVL hd hΩ p Γ₁ Γ₃ u₂) x *
          traceOnVL hd hΩ p Γ₁ Γ₃ w x
        ∂(euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))).restrict Γ₃) -
        α₁ * ∫ x, robinNemytskiiLp hp hl (traceOnVL hd hΩ p Γ₁ Γ₃ u₁) x *
            traceOnVL hd hΩ p Γ₁ Γ₃ w x
          ∂(euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))).restrict Γ₃ :=
    congrArg₂ (fun a c ↦ α₂ * a - α₁ * c)
      (robinBoundaryOp_apply_robinNemytskiiLp hd hΩ hp Γ₁ Γ₃ hl u₂ w)
      (robinBoundaryOp_apply_robinNemytskiiLp hd hΩ hp Γ₁ Γ₃ hl u₁ w)
  exact hval.le.trans (robinNemytskiiLp_alpha_diff_nonpos hp hα₁ hα₁₂ hl hb₁ hb₂ hw)

/-- Upper bound `u_inf ≤ b` almost everywhere on `Ω` for any weak solution of the inhomogeneous
Dirichlet–Neumann `(p, q)`-Laplace problem under sign condition `H(0)`. -/
theorem weakSolutionProblem1_le_b_ae
    (hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin N)))) {p q b : ℝ} (hp : 1 < p)
    (hq : 1 < q) (hqp : q ≤ p) [Fact (1 ≤ ENNReal.ofReal p)]
    {Γ₁ : Set (EuclideanSpace ℝ (Fin N))} (Γ₂ Γ₃ : Set (EuclideanSpace ℝ (Fin N)))
    (hΓ₁ : 0 < euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))) Γ₁) {θ : ℝ}
    (hθ1 : 1 < θ) (hθ_sub : ENNReal.ofReal θ < sobolevCriticalExp N p)
    {μ_param β : ℝ} (hμ : 0 ≤ μ_param) (hβ : 0 ≤ β)
    {g : Lp ℝ (ENNReal.ofReal (Real.conjExponent p))
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))}
    {r : Lp ℝ (ENNReal.ofReal (Real.conjExponent p))
      ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))).restrict Γ₂)}
    (h0 : IsComparisonSignCondition (Ω : Set (EuclideanSpace ℝ (Fin N))) Γ₂ g r b)
    {u_inf : mixedSpaceV hd hΩ p Γ₁}
    (hu_inf : IsWeakSolutionProblem1 hd hΩ Γ₁ Γ₂ Γ₃ p q μ_param β θ b g r
      (u_inf : W1p volume Ω (ENNReal.ofReal p))) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))),
      W1p.value (u_inf : W1p volume Ω (ENNReal.ofReal p)) x ≤ b := by
  have := fact_one_le_ofReal (Real.HolderConjugate.conjExponent hp).symm.lt.le
  have := fact_one_le_ofReal hθ1.le
  obtain ⟨hu_K, hu_var⟩ := (isWeakSolutionProblem1_iff_variational_eq hd hΩ hp hq hqp Γ₁ Γ₂ Γ₃
    hθ1 hθ_sub μ_param β b g r u_inf).mp hu_inf
  have hw_K0 : posPartAboveV hd hΩ Γ₁ h0.b_pos.le u_inf ∈ dirichletSubmoduleK0 hd hΩ p Γ₁ Γ₃ :=
    posPartAboveV_mem_dirichletSubmoduleK0_of_mem_dirichletSetK hd hΩ Γ₁ h0.b_pos.le hu_K
  have heq := hu_var (posPartAboveV hd hΩ Γ₁ h0.b_pos.le u_inf) hw_K0
  have hB := reactionOp_posPartAboveV_nonneg hd hΩ hp Γ₁ hθ1 hθ_sub hβ h0.b_pos.le u_inf
  have hf := sourceFunctional_posPartAboveV_nonpos hd hΩ hp Γ₁ Γ₂ h0 h0.b_pos.le u_inf
  exact (ae_le_of_pqLaplaceOp_posPartAboveV_nonpos hd hΩ hconn hp hq hqp hΓ₁ hμ h0.b_pos.le
    (by linarith)).2

/-- Upper bounds `u_α ≤ b` almost everywhere on `Ω` and `γ_{Γ₃} u_α ≤ b` almost everywhere on `Γ₃`
for any weak solution of the nonlinear Robin–Dirichlet–Neumann `(p, q)`-Laplace problem with
`0 < α` under hypotheses `H(l)` and `H(0)`. -/
theorem weakSolutionProblem2_le_b_ae_and_trace
    (hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin N)))) {p q b : ℝ} (hp : 1 < p)
    (hq : 1 < q) (hqp : q ≤ p) [Fact (1 ≤ ENNReal.ofReal p)]
    {Γ₁ : Set (EuclideanSpace ℝ (Fin N))} (Γ₂ Γ₃ : Set (EuclideanSpace ℝ (Fin N)))
    (hΓ₁ : 0 < euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))) Γ₁) {θ : ℝ}
    (hθ1 : 1 < θ) (hθ_sub : ENNReal.ofReal θ < sobolevCriticalExp N p)
    {μ_param β α : ℝ} (hμ : 0 ≤ μ_param) (hβ : 0 ≤ β) (hα : 0 < α)
    {l : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    (hl : IsRobinBoundaryKernel
      ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))).restrict Γ₃) p b l)
    {g : Lp ℝ (ENNReal.ofReal (Real.conjExponent p))
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))}
    {r : Lp ℝ (ENNReal.ofReal (Real.conjExponent p))
      ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))).restrict Γ₂)}
    (h0 : IsComparisonSignCondition (Ω : Set (EuclideanSpace ℝ (Fin N))) Γ₂ g r b)
    {u_α : mixedSpaceV hd hΩ p Γ₁}
    (hu_α : IsWeakSolutionProblem2 hd hΩ Γ₁ Γ₂ Γ₃ p q μ_param β θ α l g r
      (u_α : W1p volume Ω (ENNReal.ofReal p))) :
    (∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))),
        W1p.value (u_α : W1p volume Ω (ENNReal.ofReal p)) x ≤ b) ∧
      (∀ᵐ x ∂(euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))).restrict Γ₃,
        traceOnVL hd hΩ p Γ₁ Γ₃ u_α x ≤ b) := by
  have := fact_one_le_ofReal (Real.HolderConjugate.conjExponent hp).symm.lt.le
  have := fact_one_le_ofReal hθ1.le
  have heq := (isWeakSolutionProblem2_iff_forall_pairing (b := b) hd hΩ hp hq hqp Γ₁ Γ₂ Γ₃ hθ1
    hθ_sub μ_param β α hl g r u_α).mp hu_α (posPartAboveV hd hΩ Γ₁ h0.b_pos.le u_α)
  have hB := reactionOp_posPartAboveV_nonneg hd hΩ hp Γ₁ hθ1 hθ_sub hβ h0.b_pos.le u_α
  have hL : 0 ≤ α * robinBoundaryOp hd hΩ hp Γ₁ Γ₃ hl u_α
      (posPartAboveV hd hΩ Γ₁ h0.b_pos.le u_α) :=
    mul_nonneg hα.le (robinBoundaryOp_posPartAboveV_nonneg hd hΩ hp Γ₁ Γ₃ hl h0.b_pos.le u_α)
  have hf := sourceFunctional_posPartAboveV_nonpos hd hΩ hp Γ₁ Γ₂ h0 h0.b_pos.le u_α
  obtain ⟨hw0, hdom⟩ := ae_le_of_pqLaplaceOp_posPartAboveV_nonpos hd hΩ hconn hp hq hqp hΓ₁ hμ
    h0.b_pos.le (u := u_α) (by linarith)
  refine ⟨hdom, ?_⟩
  have htr0 : traceOnVL hd hΩ p Γ₁ Γ₃ (posPartAboveV hd hΩ Γ₁ h0.b_pos.le u_α) = 0 :=
    (congrArg (traceOnVL hd hΩ p Γ₁ Γ₃) hw0).trans (map_zero _)
  have hae0 : (traceOnVL hd hΩ p Γ₁ Γ₃ (posPartAboveV hd hΩ Γ₁ h0.b_pos.le u_α) : _ → ℝ) =ᵐ[
      (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))).restrict Γ₃] 0 :=
    (EventuallyEq.of_eq (congrArg (fun F : Lp _ _ _ ↦ (F : _ → _)) htr0)).trans
      (Lp.coeFn_zero ℝ (ENNReal.ofReal p)
        ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))).restrict Γ₃))
  filter_upwards [traceOnVL_posPartAboveV_ae hd hΩ Γ₁ Γ₃ h0.b_pos.le u_α, hae0] with x htr hzero
  have hmax0 : max (traceOnVL hd hΩ p Γ₁ Γ₃ u_α x - b) 0 = 0 := htr.symm.trans hzero
  linarith [le_max_left (traceOnVL hd hΩ p Γ₁ Γ₃ u_α x - b) 0]

/-- Subsolution comparison `u_α ≤ u_inf` almost everywhere on `Ω` between any weak solution `u_α`
of the Robin–Dirichlet–Neumann problem (`0 < α`) and any weak solution `u_inf` of the
Dirichlet–Neumann problem under hypotheses `H(l)` and `H(0)`. -/
theorem weakSolutionProblem2_le_weakSolutionProblem1_ae
    (hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin N)))) {p q b : ℝ} (hp : 1 < p)
    (hq : 1 < q) (hqp : q ≤ p) [Fact (1 ≤ ENNReal.ofReal p)]
    {Γ₁ : Set (EuclideanSpace ℝ (Fin N))} (Γ₂ Γ₃ : Set (EuclideanSpace ℝ (Fin N)))
    (hΓ₁ : 0 < euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))) Γ₁) {θ : ℝ}
    (hθ1 : 1 < θ) (hθ_sub : ENNReal.ofReal θ < sobolevCriticalExp N p)
    {μ_param β α : ℝ} (hμ : 0 ≤ μ_param) (hβ : 0 ≤ β) (hα : 0 < α)
    {l : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    (hl : IsRobinBoundaryKernel
      ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))).restrict Γ₃) p b l)
    {g : Lp ℝ (ENNReal.ofReal (Real.conjExponent p))
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))}
    {r : Lp ℝ (ENNReal.ofReal (Real.conjExponent p))
      ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))).restrict Γ₂)}
    (h0 : IsComparisonSignCondition (Ω : Set (EuclideanSpace ℝ (Fin N))) Γ₂ g r b)
    {u_α u_inf : mixedSpaceV hd hΩ p Γ₁}
    (hu_α : IsWeakSolutionProblem2 hd hΩ Γ₁ Γ₂ Γ₃ p q μ_param β θ α l g r
      (u_α : W1p volume Ω (ENNReal.ofReal p)))
    (hu_inf : IsWeakSolutionProblem1 hd hΩ Γ₁ Γ₂ Γ₃ p q μ_param β θ b g r
      (u_inf : W1p volume Ω (ENNReal.ofReal p))) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))),
      W1p.value (u_α : W1p volume Ω (ENNReal.ofReal p)) x ≤
        W1p.value (u_inf : W1p volume Ω (ENNReal.ofReal p)) x := by
  have := fact_one_le_ofReal (Real.HolderConjugate.conjExponent hp).symm.lt.le
  have := fact_one_le_ofReal hθ1.le
  have hu_α_tr := (weakSolutionProblem2_le_b_ae_and_trace hd hΩ hconn hp hq hqp Γ₂ Γ₃ hΓ₁ hθ1
    hθ_sub hμ hβ hα hl h0 hu_α).2
  obtain ⟨hu_inf_K, hu_inf_var⟩ := (isWeakSolutionProblem1_iff_variational_eq hd hΩ hp hq hqp
    Γ₁ Γ₂ Γ₃ hθ1 hθ_sub μ_param β b g r u_inf).mp hu_inf
  have hw_K0 : posPartV hd hΩ Γ₁ (u_α - u_inf) ∈ dirichletSubmoduleK0 hd hΩ p Γ₁ Γ₃ :=
    posPartV_sub_mem_dirichletSubmoduleK0_of_trace_le hd hΩ Γ₁ hu_inf_K hu_α_tr
  have hLw : α * robinBoundaryOp hd hΩ hp Γ₁ Γ₃ hl u_α (posPartV hd hΩ Γ₁ (u_α - u_inf)) = 0 :=
    mul_eq_zero_of_right α
      (robinBoundaryOp_eq_zero_of_mem_dirichletSubmoduleK0 hd hΩ hp Γ₁ Γ₃ hl u_α hw_K0)
  have heq₁ := hu_inf_var (posPartV hd hΩ Γ₁ (u_α - u_inf)) hw_K0
  have heq₂ := (isWeakSolutionProblem2_iff_forall_pairing (b := b) hd hΩ hp hq hqp Γ₁ Γ₂ Γ₃ hθ1
    hθ_sub μ_param β α hl g r u_α).mp hu_α (posPartV hd hΩ Γ₁ (u_α - u_inf))
  have hB := reactionOp_sub_posPartV_nonneg hd hΩ hp Γ₁ hθ1 hθ_sub hβ u_α u_inf
  have hA_le : (pqLaplaceOp hd hΩ hp hq hqp Γ₁ μ_param u_α -
      pqLaplaceOp hd hΩ hp hq hqp Γ₁ μ_param u_inf) (posPartV hd hΩ Γ₁ (u_α - u_inf)) ≤ 0 :=
    strongDual_sub_nonpos (by linarith)
  exact (ae_le_of_pqLaplaceOp_sub_posPartV_nonpos hd hΩ hconn hp hq hqp hΓ₁ hμ hA_le).2

/-- Monotonicity `u₁ ≤ u₂` almost everywhere on `Ω` of weak solutions to the nonlinear
Robin–Dirichlet–Neumann `(p, q)`-Laplace problem with respect to `0 < α₁ ≤ α₂` under hypotheses
`H(l)` and `H(0)`. -/
theorem weakSolutionProblem2_mono_alpha_ae
    (hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin N)))) {p q b : ℝ} (hp : 1 < p)
    (hq : 1 < q) (hqp : q ≤ p) [Fact (1 ≤ ENNReal.ofReal p)]
    {Γ₁ : Set (EuclideanSpace ℝ (Fin N))} (Γ₂ Γ₃ : Set (EuclideanSpace ℝ (Fin N)))
    (hΓ₁ : 0 < euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))) Γ₁) {θ : ℝ}
    (hθ1 : 1 < θ) (hθ_sub : ENNReal.ofReal θ < sobolevCriticalExp N p)
    {μ_param β α₁ α₂ : ℝ} (hμ : 0 ≤ μ_param) (hβ : 0 ≤ β) (hα₁ : 0 < α₁) (hα₁₂ : α₁ ≤ α₂)
    {l : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    (hl : IsRobinBoundaryKernel
      ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))).restrict Γ₃) p b l)
    {g : Lp ℝ (ENNReal.ofReal (Real.conjExponent p))
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))}
    {r : Lp ℝ (ENNReal.ofReal (Real.conjExponent p))
      ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))).restrict Γ₂)}
    (h0 : IsComparisonSignCondition (Ω : Set (EuclideanSpace ℝ (Fin N))) Γ₂ g r b)
    {u₁ u₂ : mixedSpaceV hd hΩ p Γ₁}
    (hu₁ : IsWeakSolutionProblem2 hd hΩ Γ₁ Γ₂ Γ₃ p q μ_param β θ α₁ l g r
      (u₁ : W1p volume Ω (ENNReal.ofReal p)))
    (hu₂ : IsWeakSolutionProblem2 hd hΩ Γ₁ Γ₂ Γ₃ p q μ_param β θ α₂ l g r
      (u₂ : W1p volume Ω (ENNReal.ofReal p))) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))),
      W1p.value (u₁ : W1p volume Ω (ENNReal.ofReal p)) x ≤
        W1p.value (u₂ : W1p volume Ω (ENNReal.ofReal p)) x := by
  have := fact_one_le_ofReal (Real.HolderConjugate.conjExponent hp).symm.lt.le
  have := fact_one_le_ofReal hθ1.le
  have hα₂ : 0 < α₂ := hα₁.trans_le hα₁₂
  have hu₁_tr := (weakSolutionProblem2_le_b_ae_and_trace hd hΩ hconn hp hq hqp Γ₂ Γ₃ hΓ₁ hθ1
    hθ_sub hμ hβ hα₁ hl h0 hu₁).2
  have hu₂_tr := (weakSolutionProblem2_le_b_ae_and_trace hd hΩ hconn hp hq hqp Γ₂ Γ₃ hΓ₁ hθ1
    hθ_sub hμ hβ hα₂ hl h0 hu₂).2
  have heq₁ := (isWeakSolutionProblem2_iff_forall_pairing (b := b) hd hΩ hp hq hqp Γ₁ Γ₂ Γ₃ hθ1
    hθ_sub μ_param β α₁ hl g r u₁).mp hu₁ (posPartV hd hΩ Γ₁ (u₁ - u₂))
  have heq₂ := (isWeakSolutionProblem2_iff_forall_pairing (b := b) hd hΩ hp hq hqp Γ₁ Γ₂ Γ₃ hθ1
    hθ_sub μ_param β α₂ hl g r u₂).mp hu₂ (posPartV hd hΩ Γ₁ (u₁ - u₂))
  have hL_diff : α₂ * robinBoundaryOp hd hΩ hp Γ₁ Γ₃ hl u₂ (posPartV hd hΩ Γ₁ (u₁ - u₂)) -
      α₁ * robinBoundaryOp hd hΩ hp Γ₁ Γ₃ hl u₁ (posPartV hd hΩ Γ₁ (u₁ - u₂)) ≤ 0 := by
    refine robinBoundaryOp_alpha_diff_nonpos_of_ae_max hd hΩ hp Γ₁ Γ₃ hα₁ hα₁₂ hl
      hu₁_tr hu₂_tr ?_
    have hmap := congrArg (fun F : Lp _ _ _ ↦ (F : _ → _))
      ((traceOnVL hd hΩ p Γ₁ Γ₃).map_sub u₁ u₂)
    filter_upwards [traceOnVL_posPartV_ae hd hΩ Γ₁ Γ₃ (u₁ - u₂),
      Lp.coeFn_sub (traceOnVL hd hΩ p Γ₁ Γ₃ u₁) (traceOnVL hd hΩ p Γ₁ Γ₃ u₂)] with x htw hsub
    exact htw.trans (congrArg (max · 0) ((congrFun hmap x).trans hsub))
  have hB := reactionOp_sub_posPartV_nonneg hd hΩ hp Γ₁ hθ1 hθ_sub hβ u₁ u₂
  have hA_le : (pqLaplaceOp hd hΩ hp hq hqp Γ₁ μ_param u₁ -
      pqLaplaceOp hd hΩ hp hq hqp Γ₁ μ_param u₂) (posPartV hd hΩ Γ₁ (u₁ - u₂)) ≤ 0 :=
    strongDual_sub_nonpos (by linarith)
  exact (ae_le_of_pqLaplaceOp_sub_posPartV_nonpos hd hΩ hconn hp hq hqp hΓ₁ hμ hA_le).2

/-- Complete seven-part existence, uniqueness, upper-bound comparison, subsolution comparison,
Robin parameter monotonicity, and asymptotic `α_n → +∞` convergence theorem for the mixed
Dirichlet–Neumann and nonlinear Robin–Dirichlet–Neumann `(p, q)`-Laplace boundary value problems
under the standing geometric/exponent assumptions, `Disjoint (closure Γ₁) (closure Γ₃)`, `1 < θ`,
`H(l)`, and `H(0)`. -/
theorem theorem8_existence_comparison_convergence {N : ℕ} (hN : 2 ≤ N)
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {Γ₁ Γ₂ Γ₃ : Set (EuclideanSpace ℝ (Fin N))}
    (hpart : IsMixedBoundaryPartition (Ω : Set (EuclideanSpace ℝ (Fin N))) Γ₁ Γ₂ Γ₃)
    (hsep : Disjoint (closure Γ₁) (closure Γ₃))
    {p q : ℝ} (hq : 1 < q) (hqlt : q < p) [Fact (1 ≤ ENNReal.ofReal p)]
    {μ_param β : ℝ} (hμ : 0 < μ_param) (hβ : 0 < β)
    {θ : ℝ} (hθ1 : 1 < θ) (hθ_sub : ENNReal.ofReal θ < sobolevCriticalExp N p)
    {b : ℝ} {l : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    (hl : IsRobinBoundaryKernel
      ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))).restrict Γ₃) p b l)
    {g : Lp ℝ (ENNReal.ofReal (Real.conjExponent p))
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))}
    {r : Lp ℝ (ENNReal.ofReal (Real.conjExponent p))
      ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))).restrict Γ₂)}
    (h0 : IsComparisonSignCondition (Ω : Set (EuclideanSpace ℝ (Fin N))) Γ₂ g r b) :
    (∃! u_inf : mixedSpaceV (zero_lt_two.trans_le hN) hΩ p Γ₁,
        u_inf ∈ dirichletSetK (zero_lt_two.trans_le hN) hΩ p Γ₁ Γ₃ b ∧
          IsWeakSolutionProblem1 (zero_lt_two.trans_le hN) hΩ Γ₁ Γ₂ Γ₃ p q μ_param β θ b g r
            (u_inf : W1p volume Ω (ENNReal.ofReal p))) ∧
      (∀ α : ℝ, 0 < α →
        ∃! u_α : mixedSpaceV (zero_lt_two.trans_le hN) hΩ p Γ₁,
          IsWeakSolutionProblem2 (zero_lt_two.trans_le hN) hΩ Γ₁ Γ₂ Γ₃ p q μ_param β θ α l g r
            (u_α : W1p volume Ω (ENNReal.ofReal p))) ∧
      (∀ u_inf : mixedSpaceV (zero_lt_two.trans_le hN) hΩ p Γ₁,
        IsWeakSolutionProblem1 (zero_lt_two.trans_le hN) hΩ Γ₁ Γ₂ Γ₃ p q μ_param β θ b g r
          (u_inf : W1p volume Ω (ENNReal.ofReal p)) →
        ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))),
          W1p.value (u_inf : W1p volume Ω (ENNReal.ofReal p)) x ≤ b) ∧
      (∀ α : ℝ, 0 < α → ∀ u_α : mixedSpaceV (zero_lt_two.trans_le hN) hΩ p Γ₁,
        IsWeakSolutionProblem2 (zero_lt_two.trans_le hN) hΩ Γ₁ Γ₂ Γ₃ p q μ_param β θ α l g r
          (u_α : W1p volume Ω (ENNReal.ofReal p)) →
        (∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))),
            W1p.value (u_α : W1p volume Ω (ENNReal.ofReal p)) x ≤ b) ∧
          (∀ᵐ x ∂(euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))).restrict Γ₃,
            traceOnVL (zero_lt_two.trans_le hN) hΩ p Γ₁ Γ₃ u_α x ≤ b)) ∧
      (∀ α : ℝ, 0 < α → ∀ u_α u_inf : mixedSpaceV (zero_lt_two.trans_le hN) hΩ p Γ₁,
        IsWeakSolutionProblem2 (zero_lt_two.trans_le hN) hΩ Γ₁ Γ₂ Γ₃ p q μ_param β θ α l g r
          (u_α : W1p volume Ω (ENNReal.ofReal p)) →
        IsWeakSolutionProblem1 (zero_lt_two.trans_le hN) hΩ Γ₁ Γ₂ Γ₃ p q μ_param β θ b g r
          (u_inf : W1p volume Ω (ENNReal.ofReal p)) →
        ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))),
          W1p.value (u_α : W1p volume Ω (ENNReal.ofReal p)) x ≤
            W1p.value (u_inf : W1p volume Ω (ENNReal.ofReal p)) x) ∧
      (∀ α₁ α₂ : ℝ, 0 < α₁ → α₁ ≤ α₂ →
        ∀ u₁ u₂ : mixedSpaceV (zero_lt_two.trans_le hN) hΩ p Γ₁,
          IsWeakSolutionProblem2 (zero_lt_two.trans_le hN) hΩ Γ₁ Γ₂ Γ₃ p q μ_param β θ α₁ l g r
            (u₁ : W1p volume Ω (ENNReal.ofReal p)) →
          IsWeakSolutionProblem2 (zero_lt_two.trans_le hN) hΩ Γ₁ Γ₂ Γ₃ p q μ_param β θ α₂ l g r
            (u₂ : W1p volume Ω (ENNReal.ofReal p)) →
          ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))),
            W1p.value (u₁ : W1p volume Ω (ENNReal.ofReal p)) x ≤
              W1p.value (u₂ : W1p volume Ω (ENNReal.ofReal p)) x) ∧
      (∀ u_inf : mixedSpaceV (zero_lt_two.trans_le hN) hΩ p Γ₁,
        IsWeakSolutionProblem1 (zero_lt_two.trans_le hN) hΩ Γ₁ Γ₂ Γ₃ p q μ_param β θ b g r
          (u_inf : W1p volume Ω (ENNReal.ofReal p)) →
        ∀ α_seq : ℕ → ℝ, (∀ n : ℕ, 0 < α_seq n) → Tendsto α_seq atTop atTop →
          ∀ u_seq : ℕ → mixedSpaceV (zero_lt_two.trans_le hN) hΩ p Γ₁,
            (∀ n : ℕ, IsWeakSolutionProblem2 (zero_lt_two.trans_le hN) hΩ Γ₁ Γ₂ Γ₃ p q μ_param β θ
              (α_seq n) l g r (u_seq n : W1p volume Ω (ENNReal.ofReal p))) →
            Tendsto u_seq atTop (𝓝 u_inf)) := by
  let hd : 0 < N := zero_lt_two.trans_le hN
  have hp : 1 < p := hq.trans hqlt
  have := fact_one_le_ofReal (Real.HolderConjugate.conjExponent hp).symm.lt.le
  have := fact_one_le_ofReal hθ1.le
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨u_inf, hu_inf, huniq⟩ := existsUnique_weakSolutionProblem1_V hd hΩ hconn.isPreconnected
      hp hq hqlt.le Γ₂ hpart.measure_pos₁ hsep hθ1 hθ_sub hμ.le hβ.le g r
    have hu_K : u_inf ∈ dirichletSetK hd hΩ p Γ₁ Γ₃ b :=
      ((isWeakSolutionProblem1_iff_variational_eq hd hΩ hp hq hqlt.le Γ₁ Γ₂ Γ₃ hθ1 hθ_sub
        μ_param β b g r u_inf).mp hu_inf).1
    exact ⟨u_inf, ⟨hu_K, hu_inf⟩, fun v hv ↦ huniq v hv.2⟩
  · intro α hα
    exact existsUnique_weakSolutionProblem2_V (b := b) hd hΩ hconn.isPreconnected hp hq hqlt.le
      Γ₁ Γ₂ Γ₃ hpart.measure_pos₁ hθ1 hθ_sub hμ.le hβ.le hα.le hl g r
  · intro u_inf hu_inf
    exact weakSolutionProblem1_le_b_ae hd hΩ hconn.isPreconnected hp hq hqlt.le Γ₂ Γ₃
      hpart.measure_pos₁ hθ1 hθ_sub hμ.le hβ.le h0 hu_inf
  · intro α hα u_α hu_α
    exact weakSolutionProblem2_le_b_ae_and_trace hd hΩ hconn.isPreconnected hp hq hqlt.le Γ₂ Γ₃
      hpart.measure_pos₁ hθ1 hθ_sub hμ.le hβ.le hα hl h0 hu_α
  · intro α hα u_α u_inf hu_α hu_inf
    exact weakSolutionProblem2_le_weakSolutionProblem1_ae hd hΩ hconn.isPreconnected hp hq hqlt.le
      Γ₂ Γ₃ hpart.measure_pos₁ hθ1 hθ_sub hμ.le hβ.le hα hl h0 hu_α hu_inf
  · intro α₁ α₂ hα₁ hα₁₂ u₁ u₂ hu₁ hu₂
    exact weakSolutionProblem2_mono_alpha_ae hd hΩ hconn.isPreconnected hp hq hqlt.le Γ₂ Γ₃
      hpart.measure_pos₁ hθ1 hθ_sub hμ.le hβ.le hα₁ hα₁₂ hl h0 hu₁ hu₂
  · intro u_inf hu_inf α_seq hα_pos hα_top u_seq hu_seq
    exact tendsto_weakSolutionProblem2_atTop (b := b) hd hΩ hconn.isPreconnected hp hq hqlt.le
      Γ₁ Γ₂ Γ₃ hpart.measure_pos₁ hθ1 hθ_sub hμ.le hβ.le hl g r hu_inf hα_pos hα_top hu_seq

end ComparisonAndMonotonicity

end Papers.arxiv_2309_08458

end
