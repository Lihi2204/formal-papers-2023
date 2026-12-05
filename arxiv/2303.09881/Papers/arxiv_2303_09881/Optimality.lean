module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timo Kreimeier, Sebastian Pokutta, Andrea
   Walther, Zev Woodstock, "On a Frank-Wolfe Approach for Abs-smooth Functions",
   arXiv:2303.09881, https://arxiv.org/abs/2303.09881. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_09881.Defs

/-!
# First-Order Optimality Conditions for Abs-Smooth Frank-Wolfe (`arXiv:2303.09881v2`)

Formalizes the local directional-derivative characterization of abs-linearization, the smooth
specialization of the generalized Frank-Wolfe gap, first-order minimality (d-stationarity) when
the generalized Frank-Wolfe gap vanishes, sufficient optimality for convex abs-smooth objectives,
and sign properties of the piecewise linear subproblem from Sections 1.2, 2.2, and 2.3 of
Kreimeier, Pokutta, Walther, and Woodstock, *On a Frank-Wolfe Approach for Abs-smooth Functions*
(`arXiv:2303.09881v2`).

## Main declarations

- `Papers.arxiv_2303_09881.exists_local_absLinearize_eq_rightDirectionalDeriv`:
  Proposition 1.6, existence of the right-hand Bouligand directional derivative and local agreement
  plus positive homogeneity of `R.absLinearize xBar`.
- `Papers.arxiv_2303_09881.genFrankWolfeGap_ofContDiff`:
  smooth specialization of the supremum generalized Frank-Wolfe gap (Section 2.2).
- `Papers.arxiv_2303_09881.isFirstOrderMinimal_of_forall_genFrankWolfeGapAt_nonpos`,
  `Papers.arxiv_2303_09881.isFirstOrderMinimal_of_genFrankWolfeGap_eq_zero`,
  `Papers.arxiv_2303_09881.isFirstOrderMinimal_of_compact_genFrankWolfeGap_eq_zero`,
  `Papers.arxiv_2303_09881.isFirstOrderMinimal_of_forall_absLinearize_nonneg`,
  `Papers.arxiv_2303_09881.isFirstOrderMinimal_of_compact_sInf_absLinearize_eq_zero`:
  Theorem 2.1, first-order minimality from vanishing generalized Frank-Wolfe gap.
- `Papers.arxiv_2303_09881.isMinOn_of_convexOn_of_tendsto_rightDirectionalDeriv`,
  `Papers.arxiv_2303_09881.isMinOn_eval_of_convexOn_isFirstOrderMinimal`,
  `Papers.arxiv_2303_09881.isMinOn_of_convexOn_sInf_absLinearize_eq_zero`,
  `Papers.arxiv_2303_09881.isMinOn_of_convexOn_isASFWSubproblemSol_eq_zero`:
  Corollary 2.2, global optimality for convex abs-smooth objectives.
- `Papers.arxiv_2303_09881.absLinearize_nonpos_of_le_zero`,
  `Papers.arxiv_2303_09881.absLinearize_nonpos_of_isASFWSubproblemSol`,
  `Papers.arxiv_2303_09881.genFrankWolfeGapAt_nonneg_of_isASFWSubproblemSol`:
  Corollary 2.3, nonpositivity of `Δf(x; α (v_* - x))` and nonnegativity of the generalized
  Frank-Wolfe gap at subproblem solutions.

## Source correspondence

Corresponds to `arXiv:2303.09881v2`:
- Proposition 1.6 (Section 1.2): `exists_local_absLinearize_eq_rightDirectionalDeriv`.
- Smooth reduction of the generalized Frank-Wolfe gap (Section 2.2): `genFrankWolfeGap_ofContDiff`.
- Theorem 2.1 (Section 2.2):
  `isFirstOrderMinimal_of_forall_genFrankWolfeGapAt_nonpos`,
  `isFirstOrderMinimal_of_genFrankWolfeGap_eq_zero`,
  `isFirstOrderMinimal_of_compact_genFrankWolfeGap_eq_zero`,
  `isFirstOrderMinimal_of_forall_absLinearize_nonneg`,
  `isFirstOrderMinimal_of_compact_sInf_absLinearize_eq_zero`.
- Corollary 2.2 (Section 2.2):
  `isMinOn_of_convexOn_of_tendsto_rightDirectionalDeriv`,
  `isMinOn_eval_of_convexOn_isFirstOrderMinimal`,
  `isMinOn_of_convexOn_sInf_absLinearize_eq_zero`,
  `isMinOn_of_convexOn_isASFWSubproblemSol_eq_zero`.
- Corollary 2.3 (Section 2.3):
  `absLinearize_nonpos_of_le_zero`, `absLinearize_nonpos_of_isASFWSubproblemSol`,
  `genFrankWolfeGapAt_nonneg_of_isASFWSubproblemSol`.
-/

public section

open Filter Metric Set Topology
open scoped NNReal

namespace Papers.arxiv_2303_09881

open PaperLib.Optimization PaperLib.Optimization.AbsSmoothForm

/-! ### Proposition 1.6: Local equivalence of abs-linearization and Bouligand derivative -/

section DirectionalDerivative

variable {d n s : ℕ}

/-- **Proposition 1.6** (Section 1.2): for `1 ≤ d`, an abs-smooth form
`R : AbsSmoothForm d n s`, and a base point `xBar`, there exists `ρ > 0` such that for every
direction `dir`:
1. the difference quotient `(R.eval (xBar + τ • dir) - R.eval xBar) / τ` converges to the
   right-hand Bouligand directional derivative `rightDirectionalDeriv R.eval xBar dir`
   as `τ → 0⁺`;
2. if `‖dir‖ ≤ ρ`, then `R.absLinearize xBar dir = rightDirectionalDeriv R.eval xBar dir`;
3. if `‖dir‖ ≤ ρ` and `α ∈ [0, 1]`, then
   `R.absLinearize xBar (α • dir) = α * R.absLinearize xBar dir`. -/
theorem exists_local_absLinearize_eq_rightDirectionalDeriv (hd : 1 ≤ d)
    (R : AbsSmoothForm d n s) (xBar : EuclideanSpace ℝ (Fin n)) :
    ∃ ρ > 0, ∀ dir : EuclideanSpace ℝ (Fin n),
      Filter.Tendsto (fun τ : ℝ ↦ (R.eval (xBar + τ • dir) - R.eval xBar) / τ)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (rightDirectionalDeriv R.eval xBar dir)) ∧
      (‖dir‖ ≤ ρ → R.absLinearize xBar dir = rightDirectionalDeriv R.eval xBar dir) ∧
      (‖dir‖ ≤ ρ → ∀ α ∈ Set.Icc (0 : ℝ) 1,
        R.absLinearize xBar (α • dir) = α * R.absLinearize xBar dir) := by
  obtain ⟨ρ, hρ, hloc⟩ := R.exists_local_eq_absLinearize hd xBar
  refine ⟨ρ, hρ, fun dir ↦ ⟨R.tendsto_rightDirectionalDeriv_eval hd xBar dir, ?_, ?_⟩⟩
  · intro hdir
    exact (hloc dir hdir).1
  · intro hdir α hα
    exact (hloc dir hdir).2 α hα

end DirectionalDerivative

/-! ### Smooth specialization of the generalized Frank-Wolfe gap -/

section SmoothGap

variable {d n : ℕ}

/-- For a $C^d$ smooth function (`1 ≤ d`) and `α ≠ 0`, the supremum generalized Frank-Wolfe gap
reduces to the classical linear Frank-Wolfe gap (Section 2.2). -/
theorem genFrankWolfeGap_ofContDiff (hd : 1 ≤ d) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ d f) (C : Set (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) {α : ℝ} (hα : α ≠ 0) :
    genFrankWolfeGap (ofContDiff hf) C x α =
      sSup ((fun v ↦ -(fderiv ℝ f x (v - x))) '' C) := by
  rw [genFrankWolfeGap_def]
  congr 1
  ext y
  simp only [Set.mem_image]
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact ⟨v, hv, (genFrankWolfeGapAt_ofContDiff hd hf x v hα).symm⟩
  · rintro ⟨v, hv, rfl⟩
    exact ⟨v, hv, genFrankWolfeGapAt_ofContDiff hd hf x v hα⟩

end SmoothGap

/-! ### Theorem 2.1: First-order minimality from vanishing generalized Frank-Wolfe gap -/

section FirstOrderMinimality

variable {d n s : ℕ}

/-- Continuity of the pointwise generalized Frank-Wolfe gap `v ↦ genFrankWolfeGapAt R xBar v α`
for any abs-smooth form `R`. -/
theorem continuous_genFrankWolfeGapAt (R : AbsSmoothForm d n s)
    (xBar : EuclideanSpace ℝ (Fin n)) (α : ℝ) :
    Continuous (fun v ↦ genFrankWolfeGapAt R xBar v α) := by
  have heq : (fun v ↦ genFrankWolfeGapAt R xBar v α) =
      fun v ↦ -(R.absLinearize xBar (α • (v - xBar))) / α := by
    funext v
    exact genFrankWolfeGapAt_def R xBar v α
  rw [heq]
  have hlin : Continuous (fun v : EuclideanSpace ℝ (Fin n) ↦ α • (v - xBar)) :=
    (continuous_id.sub continuous_const).const_smul α
  exact ((R.continuous_absLinearize xBar).comp hlin).neg.div_const α

/-- Over a compact set `C`, the image of `C` under `v ↦ genFrankWolfeGapAt R xBar v α` is
bounded above. -/
theorem bddAbove_image_genFrankWolfeGapAt_of_isCompact (R : AbsSmoothForm d n s)
    {C : Set (EuclideanSpace ℝ (Fin n))} (hC : IsCompact C)
    (xBar : EuclideanSpace ℝ (Fin n)) (α : ℝ) :
    BddAbove ((fun v ↦ genFrankWolfeGapAt R xBar v α) '' C) :=
  hC.bddAbove_image (continuous_genFrankWolfeGapAt R xBar α).continuousOn

/-- **Theorem 2.1** (pointwise nonpositivity form): if `C` is convex, `xBar ∈ C`, `0 < α`, and
`genFrankWolfeGapAt R xBar v α ≤ 0` for every `v ∈ C`, then `xBar` is first-order minimal for
`R.eval` over `C` (without requiring compactness of `C`). Proof follows the paper's contradiction
argument via Proposition 1.6 along the convex combination `w = τ v + (1 - τ) xBar`. -/
theorem isFirstOrderMinimal_of_forall_genFrankWolfeGapAt_nonpos (hd : 1 ≤ d)
    (R : AbsSmoothForm d n s) {C : Set (EuclideanSpace ℝ (Fin n))} (hC : Convex ℝ C)
    {xBar : EuclideanSpace ℝ (Fin n)} (hxBar : xBar ∈ C) {α : ℝ} (hα0 : 0 < α)
    (hgap : ∀ v ∈ C, genFrankWolfeGapAt R xBar v α ≤ 0) :
    IsFirstOrderMinimal R.eval C xBar := by
  rw [isFirstOrderMinimal_def]
  by_contra hnot
  push Not at hnot
  obtain ⟨v, hv, hdesc⟩ := hnot
  obtain ⟨ρ, hρ, hloc⟩ := exists_local_absLinearize_eq_rightDirectionalDeriv hd R xBar
  let M : ℝ := α * ‖v - xBar‖ + 1
  have hM : 0 < M := by positivity
  let τ : ℝ := min (1 / 2 : ℝ) (ρ / M)
  have hτ0 : 0 < τ := lt_min (by norm_num) (div_pos hρ hM)
  have hτ1 : τ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hατ0 : 0 < α * τ := mul_pos hα0 hτ0
  let w : EuclideanSpace ℝ (Fin n) := τ • v + (1 - τ) • xBar
  have hwC : w ∈ C :=
    hC hv hxBar hτ0.le (sub_nonneg.mpr hτ1.le) (add_sub_cancel τ 1)
  have hw_sub : w - xBar = τ • (v - xBar) := by
    simp only [w, sub_smul, one_smul, smul_sub]
    abel
  have hdir_eq : α • (w - xBar) = (α * τ) • (v - xBar) := by
    rw [hw_sub, smul_smul]
  have hnorm_le : ‖(α * τ) • (v - xBar)‖ ≤ ρ := by
    rw [norm_smul, Real.norm_of_nonneg hατ0.le]
    have hτM : τ ≤ ρ / M := min_le_right _ _
    have hstep1 : α * τ * ‖v - xBar‖ = τ * (α * ‖v - xBar‖) := by ring
    have hstep2 : τ * (α * ‖v - xBar‖) ≤ (ρ / M) * M := by
      refine mul_le_mul hτM ?_ (mul_nonneg hα0.le (norm_nonneg _)) (div_nonneg hρ.le hM.le)
      dsimp [M]
      linarith
    have hstep3 : (ρ / M) * M = ρ := div_mul_cancel₀ ρ hM.ne'
    linarith
  have hlin_eq : R.absLinearize xBar ((α * τ) • (v - xBar)) =
      (α * τ) * rightDirectionalDeriv R.eval xBar (v - xBar) := by
    rw [(hloc ((α * τ) • (v - xBar))).2.1 hnorm_le,
      R.rightDirectionalDeriv_smul_of_nonneg hd xBar (v - xBar) hατ0.le]
  have hgap_pos : 0 < genFrankWolfeGapAt R xBar w α := by
    rw [genFrankWolfeGapAt_def, hdir_eq, hlin_eq]
    have heq : -((α * τ) * rightDirectionalDeriv R.eval xBar (v - xBar)) / α =
        -(τ * rightDirectionalDeriv R.eval xBar (v - xBar)) := by
      field_simp [hα0.ne']
    rw [heq]
    nlinarith
  exact not_lt_of_ge (hgap w hwC) hgap_pos

/-- **Theorem 2.1** (supremum form): if `C` is convex, `xBar ∈ C`, `0 < α`, the gap image over
`C` is bounded above, and `genFrankWolfeGap R C xBar α = 0`, then `xBar` is first-order minimal for
`R.eval` over `C`. -/
theorem isFirstOrderMinimal_of_genFrankWolfeGap_eq_zero (hd : 1 ≤ d)
    (R : AbsSmoothForm d n s) {C : Set (EuclideanSpace ℝ (Fin n))} (hC : Convex ℝ C)
    {xBar : EuclideanSpace ℝ (Fin n)} (hxBar : xBar ∈ C) {α : ℝ} (hα0 : 0 < α)
    (hbdd : BddAbove ((fun v ↦ genFrankWolfeGapAt R xBar v α) '' C))
    (hgap : genFrankWolfeGap R C xBar α = 0) :
    IsFirstOrderMinimal R.eval C xBar := by
  refine isFirstOrderMinimal_of_forall_genFrankWolfeGapAt_nonpos hd R hC hxBar hα0 ?_
  intro v hv
  calc
    genFrankWolfeGapAt R xBar v α ≤ genFrankWolfeGap R C xBar α := by
      rw [genFrankWolfeGap_def]
      exact le_csSup hbdd ⟨v, hv, rfl⟩
    _ = 0 := hgap

/-- **Theorem 2.1** on compact convex sets: if `C` is compact and convex, `xBar ∈ C`, `0 < α`, and
`genFrankWolfeGap R C xBar α = 0`, then `xBar` is first-order minimal for `R.eval` over `C`. -/
theorem isFirstOrderMinimal_of_compact_genFrankWolfeGap_eq_zero (hd : 1 ≤ d)
    (R : AbsSmoothForm d n s) {C : Set (EuclideanSpace ℝ (Fin n))} (hC_cpt : IsCompact C)
    (hC_conv : Convex ℝ C) {xBar : EuclideanSpace ℝ (Fin n)} (hxBar : xBar ∈ C)
    {α : ℝ} (hα0 : 0 < α) (hgap : genFrankWolfeGap R C xBar α = 0) :
    IsFirstOrderMinimal R.eval C xBar :=
  isFirstOrderMinimal_of_genFrankWolfeGap_eq_zero hd R hC_conv hxBar hα0
    (bddAbove_image_genFrankWolfeGapAt_of_isCompact R hC_cpt xBar α) hgap

/-- **Theorem 2.1** specialization (`α = 1`): if `C` is convex, `xBar ∈ C`, and
`0 ≤ R.absLinearize xBar (v - xBar)` for every `v ∈ C`, then `xBar` is first-order minimal for
`R.eval` over `C`. -/
theorem isFirstOrderMinimal_of_forall_absLinearize_nonneg (hd : 1 ≤ d)
    (R : AbsSmoothForm d n s) {C : Set (EuclideanSpace ℝ (Fin n))} (hC : Convex ℝ C)
    {xBar : EuclideanSpace ℝ (Fin n)} (hxBar : xBar ∈ C)
    (hlin : ∀ v ∈ C, 0 ≤ R.absLinearize xBar (v - xBar)) :
    IsFirstOrderMinimal R.eval C xBar := by
  refine isFirstOrderMinimal_of_forall_genFrankWolfeGapAt_nonpos hd R hC hxBar zero_lt_one ?_
  intro v hv
  rw [genFrankWolfeGapAt_def, one_smul, div_one]
  exact neg_nonpos.mpr (hlin v hv)

/-- **Theorem 2.1** specialization (`min_{v ∈ C} Δf(xBar; v - xBar) = 0`): if `C` is compact and
convex, `xBar ∈ C`, and `sInf ((fun v ↦ R.absLinearize xBar (v - xBar)) '' C) = 0`, then `xBar`
is first-order minimal for `R.eval` over `C`. -/
theorem isFirstOrderMinimal_of_compact_sInf_absLinearize_eq_zero (hd : 1 ≤ d)
    (R : AbsSmoothForm d n s) {C : Set (EuclideanSpace ℝ (Fin n))} (hC_cpt : IsCompact C)
    (hC_conv : Convex ℝ C) {xBar : EuclideanSpace ℝ (Fin n)} (hxBar : xBar ∈ C)
    (hsInf : sInf ((fun v ↦ R.absLinearize xBar (v - xBar)) '' C) = 0) :
    IsFirstOrderMinimal R.eval C xBar := by
  have hcont : Continuous (fun v : EuclideanSpace ℝ (Fin n) ↦ R.absLinearize xBar (v - xBar)) :=
    (R.continuous_absLinearize xBar).comp (continuous_id.sub continuous_const)
  have hbdd : BddBelow ((fun v ↦ R.absLinearize xBar (v - xBar)) '' C) :=
    hC_cpt.bddBelow_image hcont.continuousOn
  refine isFirstOrderMinimal_of_forall_absLinearize_nonneg hd R hC_conv hxBar ?_
  intro v hv
  calc
    0 = sInf ((fun w ↦ R.absLinearize xBar (w - xBar)) '' C) := hsInf.symm
    _ ≤ R.absLinearize xBar (v - xBar) := csInf_le hbdd ⟨v, hv, rfl⟩

end FirstOrderMinimality

/-! ### Corollary 2.2: Global optimality for convex abs-smooth objectives -/

section ConvexOptimality

variable {d n s : ℕ}

/-- Sufficient optimality condition for convex functions: if `f` is
convex on `C`, `xBar ∈ C` is first-order minimal for `f` over `C`, and the right-hand directional
difference quotients along `x - xBar` converge to
`rightDirectionalDeriv f xBar (x - xBar)` for every `x ∈ C`, then `xBar` is a global
minimizer of `f` over `C`. -/
theorem isMinOn_of_convexOn_of_tendsto_rightDirectionalDeriv
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {C : Set (EuclideanSpace ℝ (Fin n))}
    (hf : ConvexOn ℝ C f) {xBar : EuclideanSpace ℝ (Fin n)}
    (hxBar : xBar ∈ C) (hfom : IsFirstOrderMinimal f C xBar)
    (htend : ∀ x ∈ C,
      Filter.Tendsto (fun τ : ℝ ↦ (f (xBar + τ • (x - xBar)) - f xBar) / τ)
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds (rightDirectionalDeriv f xBar (x - xBar)))) :
    IsMinOn f C xBar := by
  rw [isMinOn_iff]
  intro x hx
  have hev : ∀ᶠ τ : ℝ in nhdsWithin 0 (Set.Ioi 0),
      (f (xBar + τ • (x - xBar)) - f xBar) / τ ≤ f x - f xBar := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with τ hτ
    have hcomb : xBar + τ • (x - xBar) = (1 - τ) • xBar + τ • x := by
      simp only [sub_smul, one_smul, smul_sub]
      abel
    have hconv_ineq : f (xBar + τ • (x - xBar)) ≤ (1 - τ) * f xBar + τ * f x := by
      rw [hcomb]
      simpa [smul_eq_mul] using
        hf.2 hxBar hx (sub_nonneg.mpr hτ.2.le) hτ.1.le (sub_add_cancel 1 τ)
    rw [div_le_iff₀ hτ.1]
    linarith
  have hlim_le : rightDirectionalDeriv f xBar (x - xBar) ≤ f x - f xBar :=
    le_of_tendsto (htend x hx) hev
  have hfom_x : 0 ≤ rightDirectionalDeriv f xBar (x - xBar) :=
    (isFirstOrderMinimal_def f C xBar).mp hfom x hx
  linarith

/-- For a convex abs-smooth objective (`1 ≤ d`), first-order minimality at `xBar ∈ C` implies
global minimality `IsMinOn R.eval C xBar`. -/
theorem isMinOn_eval_of_convexOn_isFirstOrderMinimal (hd : 1 ≤ d)
    (R : AbsSmoothForm d n s) {C : Set (EuclideanSpace ℝ (Fin n))}
    (hf : ConvexOn ℝ C R.eval) {xBar : EuclideanSpace ℝ (Fin n)} (hxBar : xBar ∈ C)
    (hfom : IsFirstOrderMinimal R.eval C xBar) :
    IsMinOn R.eval C xBar :=
  isMinOn_of_convexOn_of_tendsto_rightDirectionalDeriv hf hxBar hfom
    fun x _ ↦ R.tendsto_rightDirectionalDeriv_eval hd xBar (x - xBar)

/-- **Corollary 2.2**: let `C` be compact and convex, `xBar ∈ C`, and `R.eval` be convex on `C`
(`1 ≤ d`). If `sInf ((fun v ↦ R.absLinearize xBar (v - xBar)) '' C) = 0`, then `xBar` is a global
minimizer of `R.eval` over `C`. -/
theorem isMinOn_of_convexOn_sInf_absLinearize_eq_zero (hd : 1 ≤ d)
    (R : AbsSmoothForm d n s) {C : Set (EuclideanSpace ℝ (Fin n))} (hC_cpt : IsCompact C)
    (hC_conv : Convex ℝ C) (hf : ConvexOn ℝ C R.eval) {xBar : EuclideanSpace ℝ (Fin n)}
    (hxBar : xBar ∈ C)
    (hsInf : sInf ((fun v ↦ R.absLinearize xBar (v - xBar)) '' C) = 0) :
    IsMinOn R.eval C xBar :=
  isMinOn_eval_of_convexOn_isFirstOrderMinimal hd R hf hxBar
    (isFirstOrderMinimal_of_compact_sInf_absLinearize_eq_zero hd R hC_cpt hC_conv hxBar hsInf)

/-- **Corollary 2.2** subproblem form: if `C` is convex, `R.eval` is convex on `C` (`1 ≤ d`),
`xBar ∈ C`, `0 < α`, and `vStar` solves the ASFW subproblem with optimal value
`R.absLinearize xBar (α • (vStar - xBar)) = 0`, then `xBar` is a global minimizer of `R.eval`
over `C`. -/
theorem isMinOn_of_convexOn_isASFWSubproblemSol_eq_zero (hd : 1 ≤ d)
    (R : AbsSmoothForm d n s) {C : Set (EuclideanSpace ℝ (Fin n))} (hC : Convex ℝ C)
    (hf : ConvexOn ℝ C R.eval) {xBar vStar : EuclideanSpace ℝ (Fin n)} (hxBar : xBar ∈ C)
    {α : ℝ} (hα0 : 0 < α)
    (hsol : IsASFWSubproblemSol R C xBar α vStar)
    (hval : R.absLinearize xBar (α • (vStar - xBar)) = 0) :
    IsMinOn R.eval C xBar := by
  refine isMinOn_eval_of_convexOn_isFirstOrderMinimal hd R hf hxBar ?_
  refine isFirstOrderMinimal_of_forall_genFrankWolfeGapAt_nonpos hd R hC hxBar hα0 ?_
  intro v hv
  rw [genFrankWolfeGapAt_def]
  have hle : R.absLinearize xBar (α • (vStar - xBar)) ≤ R.absLinearize xBar (α • (v - xBar)) :=
    ((isASFWSubproblemSol_def R C xBar α vStar).mp hsol).2 v hv
  rw [hval] at hle
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hle) hα0.le

end ConvexOptimality

/-! ### Corollary 2.3: Sign of `Δf(x; α (v_* - x))` -/

section SubproblemSign

variable {d n s : ℕ}

/-- **Corollary 2.3(i)**: if `R.absLinearize x (α • (vStar - x)) ≤ R.absLinearize x 0`, then
`R.absLinearize x (α • (vStar - x)) ≤ 0`. -/
theorem absLinearize_nonpos_of_le_zero (R : AbsSmoothForm d n s)
    (x vStar : EuclideanSpace ℝ (Fin n)) (α : ℝ)
    (h : R.absLinearize x (α • (vStar - x)) ≤ R.absLinearize x 0) :
    R.absLinearize x (α • (vStar - x)) ≤ 0 := by
  rwa [R.absLinearize_zero x] at h

/-- **Corollary 2.3(ii)**: if `x ∈ C` and `vStar` solves the ASFW subproblem
(`IsASFWSubproblemSol R C x α vStar`), then `R.absLinearize x (α • (vStar - x)) ≤ 0`. -/
theorem absLinearize_nonpos_of_isASFWSubproblemSol (R : AbsSmoothForm d n s)
    {C : Set (EuclideanSpace ℝ (Fin n))} {x vStar : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ C) (α : ℝ) (hsol : IsASFWSubproblemSol R C x α vStar) :
    R.absLinearize x (α • (vStar - x)) ≤ 0 := by
  have h1 : R.absLinearize x (α • (vStar - x)) ≤ R.absLinearize x (α • (x - x)) :=
    ((isASFWSubproblemSol_def R C x α vStar).mp hsol).2 x hx
  simp only [sub_self, smul_zero] at h1
  exact absLinearize_nonpos_of_le_zero R x vStar α h1

/-- Nonnegativity of the pointwise generalized Frank-Wolfe gap `genFrankWolfeGapAt R x vStar α`
whenever `x ∈ C`, `0 < α`, and `vStar` solves the ASFW subproblem (`Corollary 2.3(ii)`). -/
theorem genFrankWolfeGapAt_nonneg_of_isASFWSubproblemSol (R : AbsSmoothForm d n s)
    {C : Set (EuclideanSpace ℝ (Fin n))} {x vStar : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ C) {α : ℝ} (hα : 0 < α) (hsol : IsASFWSubproblemSol R C x α vStar) :
    0 ≤ genFrankWolfeGapAt R x vStar α := by
  rw [genFrankWolfeGapAt_def]
  exact div_nonneg (neg_nonneg.mpr (absLinearize_nonpos_of_isASFWSubproblemSol R hx α hsol)) hα.le

end SubproblemSign

end Papers.arxiv_2303_09881
