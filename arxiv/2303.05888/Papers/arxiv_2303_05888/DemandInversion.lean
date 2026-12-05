module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Müller, Emerson Melo, Ruben
   Schlotter, "A Distributionally Robust Random Utility Model", arXiv:2303.05888 (v1),
   https://arxiv.org/abs/2303.05888. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.LegendreDuality
public import Papers.arxiv_2303_05888.Defs
public import Papers.arxiv_2303_05888.Duality
public import Papers.arxiv_2303_05888.RobustWDZ
public import Papers.arxiv_2303_05888.RumAndDivergence
public import TauCeti.Analysis.Convex.Subdifferential

/-!
# Robust Demand Inversion for `arxiv-2303.05888`

This module formalizes Section 4.1 (`\label{s4:empirical_content}`) of *A Distributionally Robust
Random Utility Model* (`arXiv:2303.05888v1`) inside `Papers.«arxiv-2303.05888»`.

## Main declarations

* **Reduced DRO social surplus & Legendre–Fenchel conjugate**:
  `reducedDroSurplus`, `reducedDroConj`, `hasGradientAt_reducedDroSurplus`,
  `differentiable_reducedDroSurplus`, `gradient_reducedDroSurplus`.
* **Strict convexity of reduced DRO surplus (Lemma 4, `\label{strict_convexity_w_dro}`)**:
  `strictConvexOn_reducedDroSurplus`.
* **Domain, continuity, and $C^1$ smoothness of conjugate (Theorem 2,
  `\label{Robust_W_conjugate}`)**:
  `effectiveDomain_reducedDroConj_eq_reducedSimplex`, `continuousOn_reducedDroConj`,
  `contDiffOn_one_reducedDroConj_interior`.
* **Distributionally robust Fenchel equivalence & joint demand inversion program (Theorem 3,
  `\label{Robust_Fenchel}`, `\label{Fenchel1}`, `\label{Demand_Inversion_equivalence}`)**:
  `jointInversionObj`, `fenchel_gradient_inversion_iff`, `isMinOn_jointInversionObj_iff`,
  `existsUnique_minimizer_jointInversionObj`, `robust_fenchel_equivalence`.

## Source correspondence

Compiled source `Robust_RUM_March_2023_copy.tex`
(`arXiv:2303.05888v1`):
* Sec. 4.1 (`\label{s4:empirical_content}`): conjugate (`\label{con.conj}`),
  Lemma 4 (`\label{strict_convexity_w_dro}`), Theorem 2 (`\label{Robust_W_conjugate}`),
  Theorem 3 (`\label{Robust_Fenchel}`, `\label{Fenchel1}`, `\label{Demand_Inversion_equivalence}`).
-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Real Set
open scoped BigOperators ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2303_05888

/-! ### Section 1: Reduced DRO Social Surplus, Conjugate, and Differentiability -/

section ReducedSurplus

/-- The reduced distributionally robust social surplus `W^{DRO}(0, v)` on `ℝ^J` obtained by
normalizing the outside-option utility to zero via `embedU J`. -/
def reducedDroSurplus {J : ℕ} (φ : ℝ → EReal)
    (F : Measure (EuclideanSpace ℝ (Fin (J + 1)))) (ρ : ℝ)
    (v : EuclideanSpace ℝ (Fin J)) : ℝ :=
  (droSurplus φ F ρ (embedU J v)).toReal

/-- Definitional unfolding of `reducedDroSurplus`. -/
theorem reducedDroSurplus_def {J : ℕ} (φ : ℝ → EReal)
    (F : Measure (EuclideanSpace ℝ (Fin (J + 1)))) (ρ : ℝ) :
    reducedDroSurplus φ F ρ = fun v ↦ (droSurplus φ F ρ (embedU J v)).toReal := by rfl

/-- Pointwise evaluation of `reducedDroSurplus`. -/
@[simp]
theorem reducedDroSurplus_apply {J : ℕ} (φ : ℝ → EReal)
    (F : Measure (EuclideanSpace ℝ (Fin (J + 1)))) (ρ : ℝ)
    (v : EuclideanSpace ℝ (Fin J)) :
    reducedDroSurplus φ F ρ v = (droSurplus φ F ρ (embedU J v)).toReal := by rfl

/-- The Legendre–Fenchel conjugate `(W^{DRO})*(p) = sup_{v ∈ ℝ^J} {⟪v, p⟫ - W^{DRO}(0, v)}`
(`\label{con.conj}`) on `EuclideanSpace ℝ (Fin J)`. -/
def reducedDroConj {J : ℕ} (φ : ℝ → EReal)
    (F : Measure (EuclideanSpace ℝ (Fin (J + 1)))) (ρ : ℝ)
    (p : EuclideanSpace ℝ (Fin J)) : EReal :=
  TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin J)))
    (fun v ↦ (reducedDroSurplus φ F ρ v : EReal)) p

/-- Definitional unfolding of `reducedDroConj`. -/
theorem reducedDroConj_def {J : ℕ} (φ : ℝ → EReal)
    (F : Measure (EuclideanSpace ℝ (Fin (J + 1)))) (ρ : ℝ) :
    reducedDroConj φ F ρ =
      TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin J)))
        (fun v ↦ (reducedDroSurplus φ F ρ v : EReal)) := by rfl

/-- Pointwise evaluation of `reducedDroConj`. -/
@[simp]
theorem reducedDroConj_apply {J : ℕ} (φ : ℝ → EReal)
    (F : Measure (EuclideanSpace ℝ (Fin (J + 1)))) (ρ : ℝ)
    (p : EuclideanSpace ℝ (Fin J)) :
    reducedDroConj φ F ρ p =
      ⨆ v : EuclideanSpace ℝ (Fin J),
        ((⟪v, p⟫_ℝ : EReal) - (reducedDroSurplus φ F ρ v : EReal)) := by
  rw [reducedDroConj_def, TauCeti.fenchelConjugate_apply]
  rfl

private lemma droSurplus_ne_bot {J : ℕ} {φ : ℝ → EReal} (hφ : IsPhiDivGen φ)
    {F : Measure (EuclideanSpace ℝ (Fin (J + 1)))} (hF : IsRumNominal F) (ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin (J + 1))) :
    droSurplus φ F ρ u ≠ ⊥ :=
  ne_of_gt ((EReal.bot_lt_coe _).trans_le (rumSurplus_le_droSurplus hφ.map_one hF ρ u))

private lemma droSurplus_embedU_eq_coe {J : ℕ} {φ : ℝ → EReal} (hφ : IsPhiDivGen φ)
    {F : Measure (EuclideanSpace ℝ (Fin (J + 1)))} (hF : IsRumNominal F) (ρ : ℝ)
    {v : EuclideanSpace ℝ (Fin J)} (hfin : droSurplus φ F ρ (embedU J v) ≠ ⊤) :
    droSurplus φ F ρ (embedU J v) = (reducedDroSurplus φ F ρ v : EReal) := by
  rw [reducedDroSurplus_apply, EReal.coe_toReal hfin (droSurplus_ne_bot hφ hF ρ (embedU J v))]

private lemma droSurplus_embedU_ne_top_of_attain {J : ℕ} {φ : ℝ → EReal} {φStar : ℝ → ℝ}
    {F : Measure (EuclideanSpace ℝ (Fin (J + 1)))} {ρ lamStar muStar : ℝ}
    {v : EuclideanSpace ℝ (Fin J)}
    (hattain : droSurplus φ F ρ (embedU J v) =
      (realDualObj φStar F ρ (embedU J v) lamStar muStar : EReal)) :
    droSurplus φ F ρ (embedU J v) ≠ ⊤ := by
  rw [hattain]
  exact EReal.coe_ne_top _

private lemma isMinOn_realDualObj_of_attain {J : ℕ} {φ : ℝ → EReal} {φStar : ℝ → ℝ}
    {F : Measure (EuclideanSpace ℝ (Fin (J + 1)))} (hφ : IsPhiDivGen φ) (hF : IsRumNominal F)
    (hdual : IsSmoothDualPhiGen φ φStar) {ρ lam₀ lamStar muStar : ℝ} (hρ : 0 ≤ ρ)
    (hlam₀ : 0 ≤ lam₀) (u : EuclideanSpace ℝ (Fin (J + 1)))
    (hint : ∀ (l m : ℝ), lam₀ < l →
      Integrable (fun ε ↦ φStar ((surplusKernel u ε - m) / l)) F)
    (hattain : droSurplus φ F ρ u = (realDualObj φStar F ρ u lamStar muStar : EReal)) :
    IsMinOn (fun p : ℝ × ℝ ↦ realDualObj φStar F ρ u p.1 p.2)
      { p : ℝ × ℝ | lam₀ < p.1 } (lamStar, muStar) := by
  intro p hp
  have hp_pos : 0 < p.1 := lt_of_le_of_lt hlam₀ hp
  have hle : (realDualObj φStar F ρ u lamStar muStar : EReal) ≤
      (realDualObj φStar F ρ u p.1 p.2 : EReal) := by
    rw [← hattain]
    exact (droSurplus_le_dualObj hφ hF hρ u hp_pos.le p.2).trans_eq
      (dualObj_eq_coe_realDualObj hφ hF hdual.conj_eq ρ u hp_pos p.2 (hint p.1 p.2 hp))
  exact EReal.coe_le_coe_iff.mp hle

/-- Differentiability of `reducedDroSurplus φ F ρ` at `v` with gradient equal to the projected
robust choice probability vector `projU J (choiceProbVec G^\star (embedU J v))`. -/
theorem hasGradientAt_reducedDroSurplus {J : ℕ} {φ : ℝ → EReal} {φStar : ℝ → ℝ}
    {F : Measure (EuclideanSpace ℝ (Fin (J + 1)))} (hφ : IsPhiDivGen φ) (hF : IsRumNominal F)
    (hdual : IsSmoothDualPhiGen φ φStar) {ρ lam₀ lamStar muStar : ℝ} (hρ : 0 ≤ ρ)
    (hlam₀ : 0 ≤ lam₀) (hlam : lam₀ < lamStar) (v : EuclideanSpace ℝ (Fin J))
    (hint : ∀ (l m : ℝ), lam₀ < l →
      Integrable (fun ε ↦ φStar ((surplusKernel (embedU J v) ε - m) / l)) F)
    (hattain : droSurplus φ F ρ (embedU J v) =
      (realDualObj φStar F ρ (embedU J v) lamStar muStar : EReal)) :
    HasGradientAt (reducedDroSurplus φ F ρ)
      (projU J (choiceProbVec (robustLaw φStar F (embedU J v) lamStar muStar) (embedU J v))) v := by
  have hmin := isMinOn_realDualObj_of_attain hφ hF hdual hρ hlam₀ (embedU J v) hint hattain
  have hgrad_full :=
    hasGradientAt_droSurplus_toReal hφ hF hdual hρ hlam₀ hlam (embedU J v) hint hmin hattain
  rw [hasGradientAt_iff_hasFDerivAt] at hgrad_full ⊢
  have hcomp := hgrad_full.comp v ((embedU J).toContinuousLinearMap).hasFDerivAt
  refine hcomp.congr_fderiv (ContinuousLinearMap.ext fun h ↦ ?_)
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap, toDual_apply_apply]
  exact ((real_inner_comm _ _).trans (inner_embedU_eq_projU J h _)).trans (real_inner_comm _ _)

/-- Global differentiability of `reducedDroSurplus φ F ρ` on `EuclideanSpace ℝ (Fin J)`. -/
theorem differentiable_reducedDroSurplus {J : ℕ} {φ : ℝ → EReal} {φStar : ℝ → ℝ}
    {F : Measure (EuclideanSpace ℝ (Fin (J + 1)))} (hφ : IsPhiDivGen φ) (hF : IsRumNominal F)
    (hdual : IsSmoothDualPhiGen φ φStar) {ρ lam₀ : ℝ} (hρ : 0 ≤ ρ) (hlam₀ : 0 ≤ lam₀)
    (hattain : ∀ v : EuclideanSpace ℝ (Fin J), ∃ lamStar muStar : ℝ, lam₀ < lamStar ∧
      (∀ (l m : ℝ), lam₀ < l →
        Integrable (fun ε ↦ φStar ((surplusKernel (embedU J v) ε - m) / l)) F) ∧
      droSurplus φ F ρ (embedU J v) =
        (realDualObj φStar F ρ (embedU J v) lamStar muStar : EReal)) :
    Differentiable ℝ (reducedDroSurplus φ F ρ) := by
  intro v
  obtain ⟨lamStar, muStar, hlam, hint, hatt⟩ := hattain v
  exact (hasGradientAt_reducedDroSurplus hφ hF hdual hρ hlam₀ hlam v hint hatt).differentiableAt

/-- Explicit formula `∇ W^{DRO}(0, v) = projU J (p^\star(0, v))` for the gradient of the reduced
DRO social surplus. -/
theorem gradient_reducedDroSurplus {J : ℕ} {φ : ℝ → EReal} {φStar : ℝ → ℝ}
    {F : Measure (EuclideanSpace ℝ (Fin (J + 1)))} (hφ : IsPhiDivGen φ) (hF : IsRumNominal F)
    (hdual : IsSmoothDualPhiGen φ φStar) {ρ lam₀ lamStar muStar : ℝ} (hρ : 0 ≤ ρ)
    (hlam₀ : 0 ≤ lam₀) (hlam : lam₀ < lamStar) (v : EuclideanSpace ℝ (Fin J))
    (hint : ∀ (l m : ℝ), lam₀ < l →
      Integrable (fun ε ↦ φStar ((surplusKernel (embedU J v) ε - m) / l)) F)
    (hattain : droSurplus φ F ρ (embedU J v) =
      (realDualObj φStar F ρ (embedU J v) lamStar muStar : EReal)) :
    gradient (reducedDroSurplus φ F ρ) v =
      projU J (choiceProbVec (robustLaw φStar F (embedU J v) lamStar muStar) (embedU J v)) :=
  (hasGradientAt_reducedDroSurplus hφ hF hdual hρ hlam₀ hlam v hint hattain).gradient

end ReducedSurplus

/-! ### Section 2: Strict Convexity of Reduced DRO Surplus (Lemma 4) -/

section StrictConvexity

private lemma monotone_of_smoothDual {φ : ℝ → EReal} {φStar : ℝ → ℝ}
    (hdual : IsSmoothDualPhiGen φ φStar) : Monotone φStar := by
  intro a b hab
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  · have hsub := TauCeti.mem_subdifferential_of_hasFDerivAt
      (B := LinearMap.mul ℝ ℝ) (f := fun x : ℝ ↦ (φStar x : EReal)) (y := deriv φStar a)
      (f' := ContinuousLinearMap.toSpanSingleton ℝ (deriv φStar a))
      (fun ⟨x₁, y₁⟩ h₁ ⟨x₂, y₂⟩ h₂ c d hc hd hcd ↦ by
        simp only [Set.mem_ofPred_eq, EReal.coe_le_coe_iff, Prod.fst_add, Prod.smul_fst,
          Prod.snd_add, Prod.smul_snd, smul_eq_mul] at h₁ h₂ ⊢
        have hc2 := hdual.strictConvex.convexOn.2 (Set.mem_univ x₁) (Set.mem_univ x₂) hc hd hcd
        simp only [smul_eq_mul] at hc2
        nlinarith)
      (fun _ ↦ EReal.coe_ne_bot _) (EReal.coe_ne_top _)
      ((hdual.differentiable a).hasDerivAt.hasFDerivAt) (fun _ ↦ by simp)
    rw [TauCeti.mem_subdifferential_coe_iff] at hsub
    have h1 := hsub b
    simp only [LinearMap.mul_apply'] at h1
    nlinarith [hdual.deriv_nonneg a]

private lemma integrable_phiStar_surplus_of_shift {J : ℕ} {φ : ℝ → EReal} {φStar : ℝ → ℝ}
    {F : Measure (EuclideanSpace ℝ (Fin (J + 1)))} (hF : IsRumNominal F)
    (hdual : IsSmoothDualPhiGen φ φStar) {lam₀ lam : ℝ} (hlam₀ : 0 ≤ lam₀) (hlam : lam₀ < lam)
    (mu : ℝ) (u₀ u : EuclideanSpace ℝ (Fin (J + 1)))
    (hint : ∀ (l m : ℝ), lam₀ < l →
      Integrable (fun ε ↦ φStar ((surplusKernel u₀ ε - m) / l)) F) :
    Integrable (fun ε ↦ φStar ((surplusKernel u ε - mu) / lam)) F := by
  have : IsProbabilityMeasure F := hF.isProb
  have hlam_pos : 0 < lam := lt_of_le_of_lt hlam₀ hlam
  have hmono := monotone_of_smoothDual hdual
  let d : ℝ := ‖u - u₀‖
  refine ((hint lam (mu + d) hlam).abs.add (hint lam (mu - d) hlam).abs).mono'
    (hdual.differentiable.continuous.comp
      (((continuous_surplusKernel_right u).sub continuous_const).div_const
        lam)).measurable.aestronglyMeasurable
    (Filter.Eventually.of_forall fun ε ↦ ?_)
  have hdiff := abs_le.mp (abs_surplusKernel_sub_le u u₀ ε)
  have h1 : φStar ((surplusKernel u₀ ε - (mu + d)) / lam) ≤
      φStar ((surplusKernel u ε - mu) / lam) :=
    hmono (div_le_div_of_nonneg_right (by linarith [hdiff.1]) hlam_pos.le)
  have h2 : φStar ((surplusKernel u ε - mu) / lam) ≤
      φStar ((surplusKernel u₀ ε - (mu - d)) / lam) :=
    hmono (div_le_div_of_nonneg_right (by linarith [hdiff.2]) hlam_pos.le)
  dsimp
  rw [abs_le]
  exact ⟨by linarith [h1, neg_abs_le (φStar ((surplusKernel u₀ ε - (mu + d)) / lam)),
      abs_nonneg (φStar ((surplusKernel u₀ ε - (mu - d)) / lam))],
    by linarith [h2, le_abs_self (φStar ((surplusKernel u₀ ε - (mu - d)) / lam)),
      abs_nonneg (φStar ((surplusKernel u₀ ε - (mu + d)) / lam))]⟩

/-- **Lemma 4 (`\label{strict_convexity_w_dro}`)**: under Assumptions 1 and 2 and interior dual
attainment, `reducedDroSurplus φ F ρ` is strictly convex on `EuclideanSpace ℝ (Fin J)`. -/
theorem strictConvexOn_reducedDroSurplus {J : ℕ} {φ : ℝ → EReal} {φStar : ℝ → ℝ}
    {F : Measure (EuclideanSpace ℝ (Fin (J + 1)))} (hφ : IsPhiDivGen φ) (hF : IsRumNominal F)
    (hdual : IsSmoothDualPhiGen φ φStar) {ρ lam₀ : ℝ} (hρ : 0 ≤ ρ) (hlam₀ : 0 ≤ lam₀)
    (hattain : ∀ v : EuclideanSpace ℝ (Fin J), ∃ lamStar muStar : ℝ, lam₀ < lamStar ∧
      (∀ (l m : ℝ), lam₀ < l →
        Integrable (fun ε ↦ φStar ((surplusKernel (embedU J v) ε - m) / l)) F) ∧
      droSurplus φ F ρ (embedU J v) =
        (realDualObj φStar F ρ (embedU J v) lamStar muStar : EReal)) :
    StrictConvexOn ℝ Set.univ (reducedDroSurplus φ F ρ) := by
  classical
  have : IsProbabilityMeasure F := hF.isProb
  refine ⟨convex_univ, fun v₁ _ v₂ _ hv_ne a b ha hb hab ↦ ?_⟩
  let v := a • v₁ + b • v₂
  obtain ⟨lam₁, mu₁, hlam₁, hint₁, hatt₁⟩ := hattain v₁
  obtain ⟨lam₂, mu₂, hlam₂, hint₂, hatt₂⟩ := hattain v₂
  have hlam₁_pos : 0 < lam₁ := lt_of_le_of_lt hlam₀ hlam₁
  have hlam₂_pos : 0 < lam₂ := lt_of_le_of_lt hlam₀ hlam₂
  let lam := a * lam₁ + b * lam₂
  let mu := a * mu₁ + b * mu₂
  have hlam_gt : lam₀ < lam := by dsimp [lam]; nlinarith
  have hlam_pos : 0 < lam := lt_of_le_of_lt hlam₀ hlam_gt
  let θ₁ := a * lam₁ / lam
  let θ₂ := b * lam₂ / lam
  have hθ₁_pos : 0 < θ₁ := div_pos (mul_pos ha hlam₁_pos) hlam_pos
  have hθ₂_pos : 0 < θ₂ := div_pos (mul_pos hb hlam₂_pos) hlam_pos
  have hθ_sum : θ₁ + θ₂ = 1 := by
    dsimp [θ₁, θ₂, lam]
    field_simp [hlam_pos.ne']
  obtain ⟨i, hi_ne⟩ : ∃ i : Fin J, v₁ i ≠ v₂ i := by
    by_contra! h
    exact hv_ne (by ext i; exact h i)
  let U : Set (EuclideanSpace ℝ (Fin (J + 1))) :=
    { ε | ∀ j : Fin (J + 1), j ≠ i.succ →
      embedU J v₁ j + ε j < embedU J v₁ i.succ + ε i.succ ∧
      embedU J v₂ j + ε j < embedU J v₂ i.succ + ε i.succ }
  let U₀ : Set (EuclideanSpace ℝ (Fin (J + 1))) :=
    { ε | ∀ j : Fin (J + 1), j ≠ 0 →
      embedU J v₁ j + ε j < embedU J v₁ 0 + ε 0 ∧
      embedU J v₂ j + ε j < embedU J v₂ 0 + ε 0 }
  have hU_open : IsOpen U := by
    rw [show U = ⋂ j ∈ (Finset.univ.erase i.succ : Finset (Fin (J + 1))),
        ({ ε | embedU J v₁ j + ε j < embedU J v₁ i.succ + ε i.succ } ∩
          { ε | embedU J v₂ j + ε j < embedU J v₂ i.succ + ε i.succ }) from by
      ext ε; simp [U, Finset.mem_erase]]
    exact isOpen_biInter_finset fun j _ ↦
      (isOpen_lt (continuous_const.add (PiLp.continuous_apply 2 _ j))
        (continuous_const.add (PiLp.continuous_apply 2 _ i.succ))).inter
        (isOpen_lt (continuous_const.add (PiLp.continuous_apply 2 _ j))
          (continuous_const.add (PiLp.continuous_apply 2 _ i.succ)))
  have hU₀_open : IsOpen U₀ := by
    rw [show U₀ = ⋂ j ∈ (Finset.univ.erase 0 : Finset (Fin (J + 1))),
        ({ ε | embedU J v₁ j + ε j < embedU J v₁ 0 + ε 0 } ∩
          { ε | embedU J v₂ j + ε j < embedU J v₂ 0 + ε 0 }) from by
      ext ε; simp [U₀, Finset.mem_erase]]
    exact isOpen_biInter_finset fun j _ ↦
      (isOpen_lt (continuous_const.add (PiLp.continuous_apply 2 _ j))
        (continuous_const.add (PiLp.continuous_apply 2 _ 0))).inter
        (isOpen_lt (continuous_const.add (PiLp.continuous_apply 2 _ j))
          (continuous_const.add (PiLp.continuous_apply 2 _ 0)))
  let W : Set (EuclideanSpace ℝ (Fin (J + 1))) :=
    (U ∩ { ε | (v₁ i + ε i.succ - mu₁) / lam₁ ≠ (v₂ i + ε i.succ - mu₂) / lam₂ }) ∪
    (U₀ ∩ { ε | (ε 0 - mu₁) / lam₁ ≠ (ε 0 - mu₂) / lam₂ })
  have hW_open : IsOpen W := by
    refine (hU_open.inter (isOpen_ne_fun ?_ ?_)).union (hU₀_open.inter (isOpen_ne_fun ?_ ?_))
    · exact ((continuous_const.add (PiLp.continuous_apply 2 _ i.succ)).sub
        continuous_const).div_const _
    · exact ((continuous_const.add (PiLp.continuous_apply 2 _ i.succ)).sub
        continuous_const).div_const _
    · exact ((PiLp.continuous_apply 2 _ 0).sub continuous_const).div_const _
    · exact ((PiLp.continuous_apply 2 _ 0).sub continuous_const).div_const _
  let M : ℝ := ∑ k : Fin J, (|v₁ k| + |v₂ k|) + 1
  have hbd_all : ∀ j : Fin (J + 1), |embedU J v₁ j| ≤ M - 1 ∧ |embedU J v₂ j| ≤ M - 1 := fun j ↦ by
    refine Fin.cases ?_ (fun k ↦ ?_) j
    · rw [embedU_zero, embedU_zero, abs_zero]
      dsimp [M]
      have hs : 0 ≤ ∑ k : Fin J, (|v₁ k| + |v₂ k|) :=
        Finset.sum_nonneg fun k _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _)
      exact ⟨by linarith, by linarith⟩
    · rw [embedU_succ, embedU_succ]
      have hk := Finset.single_le_sum (f := fun k' : Fin J ↦ |v₁ k'| + |v₂ k'|)
        (fun k' _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ k)
      dsimp [M]
      exact ⟨by linarith [abs_nonneg (v₂ k)], by linarith [abs_nonneg (v₁ k)]⟩
  have hW_nonempty : W.Nonempty := by
    let ε₀ : EuclideanSpace ℝ (Fin (J + 1)) := WithLp.toLp 2 (Pi.single i.succ (2 * M))
    let ε₁ : EuclideanSpace ℝ (Fin (J + 1)) := WithLp.toLp 2 (Pi.single i.succ (2 * M + 1))
    let ε₂ : EuclideanSpace ℝ (Fin (J + 1)) := WithLp.toLp 2 (Pi.single 0 (2 * M))
    have hε₀_U : ε₀ ∈ U := fun j hj ↦ by
      have hεj : ε₀ j = 0 := by simp [ε₀, Pi.single_eq_of_ne hj]
      have hεi : ε₀ i.succ = 2 * M := by simp [ε₀, Pi.single_eq_same]
      rw [hεj, hεi, embedU_succ, embedU_succ]
      exact ⟨by linarith [(abs_le.mp (hbd_all j).1).2, (abs_le.mp (hbd_all i.succ).1).1,
          embedU_succ J v₁ i],
        by linarith [(abs_le.mp (hbd_all j).2).2, (abs_le.mp (hbd_all i.succ).2).1,
          embedU_succ J v₂ i]⟩
    have hε₁_U : ε₁ ∈ U := fun j hj ↦ by
      have hεj : ε₁ j = 0 := by simp [ε₁, Pi.single_eq_of_ne hj]
      have hεi : ε₁ i.succ = 2 * M + 1 := by simp [ε₁, Pi.single_eq_same]
      rw [hεj, hεi, embedU_succ, embedU_succ]
      exact ⟨by linarith [(abs_le.mp (hbd_all j).1).2, (abs_le.mp (hbd_all i.succ).1).1,
          embedU_succ J v₁ i],
        by linarith [(abs_le.mp (hbd_all j).2).2, (abs_le.mp (hbd_all i.succ).2).1,
          embedU_succ J v₂ i]⟩
    have hε₂_U₀ : ε₂ ∈ U₀ := fun j hj ↦ by
      have hεj : ε₂ j = 0 := by simp [ε₂, Pi.single_eq_of_ne hj]
      have hε0 : ε₂ 0 = 2 * M := by simp [ε₂, Pi.single_eq_same]
      have hM_pos : 0 < M := by
        dsimp [M]
        linarith [Finset.sum_nonneg (s := Finset.univ)
          (f := fun k : Fin J ↦ |v₁ k| + |v₂ k|)
          (fun k _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _))]
      rw [hεj, hε0, embedU_zero, embedU_zero]
      exact ⟨by linarith [(abs_le.mp (hbd_all j).1).2],
        by linarith [(abs_le.mp (hbd_all j).2).2]⟩
    by_contra! hW_empty
    have h0_eq : (v₁ i + 2 * M - mu₁) / lam₁ = (v₂ i + 2 * M - mu₂) / lam₂ := by
      by_contra hne
      have hmem : ε₀ ∈ W := Or.inl ⟨hε₀_U, by simpa [ε₀, Pi.single_eq_same] using hne⟩
      rw [hW_empty] at hmem; exact hmem
    have h1_eq : (v₁ i + (2 * M + 1) - mu₁) / lam₁ = (v₂ i + (2 * M + 1) - mu₂) / lam₂ := by
      by_contra hne
      have hmem : ε₁ ∈ W := Or.inl ⟨hε₁_U, by simpa [ε₁, Pi.single_eq_same] using hne⟩
      rw [hW_empty] at hmem; exact hmem
    have h2_eq : (2 * M - mu₁) / lam₁ = (2 * M - mu₂) / lam₂ := by
      by_contra hne
      have hmem : ε₂ ∈ W := Or.inr ⟨hε₂_U₀, by simpa [ε₂, Pi.single_eq_same] using hne⟩
      rw [hW_empty] at hmem; exact hmem
    have hinv_eq : lam₁⁻¹ = lam₂⁻¹ := by
      have hd1 : (v₁ i + (2 * M + 1) - mu₁) / lam₁ - (v₁ i + 2 * M - mu₁) / lam₁ = lam₁⁻¹ := by
        field_simp [hlam₁_pos.ne']; ring
      have hd2 : (v₂ i + (2 * M + 1) - mu₂) / lam₂ - (v₂ i + 2 * M - mu₂) / lam₂ = lam₂⁻¹ := by
        field_simp [hlam₂_pos.ne']; ring
      linarith
    have hlam_eq : lam₁ = lam₂ := inv_injective hinv_eq
    subst hlam_eq
    rw [div_left_inj₀ hlam₁_pos.ne'] at h0_eq h2_eq
    exact hi_ne (by linarith)
  have hpos_W : 0 < F W := by
    obtain ⟨εW, hεW⟩ := hW_nonempty
    by_contra! h0
    rw [nonpos_iff_eq_zero] at h0
    have hnot : εW ∉ F.support := by
      rw [Measure.mem_support_iff, Filter.not_frequently]
      refine Filter.eventually_smallSets.mpr ⟨W, hW_open.mem_nhds hεW, fun u hu ↦ ?_⟩
      simp [measure_mono_null hu h0]
    rw [hF.support_eq_univ] at hnot
    exact hnot trivial
  let s : EuclideanSpace ℝ (Fin (J + 1)) → ℝ :=
    fun ε ↦ (surplusKernel (embedU J v) ε - mu) / lam
  let s₁ : EuclideanSpace ℝ (Fin (J + 1)) → ℝ :=
    fun ε ↦ (surplusKernel (embedU J v₁) ε - mu₁) / lam₁
  let s₂ : EuclideanSpace ℝ (Fin (J + 1)) → ℝ :=
    fun ε ↦ (surplusKernel (embedU J v₂) ε - mu₂) / lam₂
  have hs_le : ∀ ε, s ε ≤ θ₁ * s₁ ε + θ₂ * s₂ ε := by
    intro ε
    have hv_eq : embedU J v = a • embedU J v₁ + b • embedU J v₂ := by
      dsimp [v]; rw [map_add, map_smul, map_smul]
    have hH := surplusKernel_convex_left (embedU J v₁) (embedU J v₂) ε ha.le hb.le hab
    rw [← hv_eq] at hH
    dsimp [s, s₁, s₂, θ₁, θ₂]
    rw [div_le_iff₀ hlam_pos]
    have hrhs : (a * lam₁ / lam * ((surplusKernel (embedU J v₁) ε - mu₁) / lam₁) +
        b * lam₂ / lam * ((surplusKernel (embedU J v₂) ε - mu₂) / lam₂)) * lam =
        a * surplusKernel (embedU J v₁) ε + b * surplusKernel (embedU J v₂) ε - mu := by
      dsimp [mu]
      field_simp [hlam_pos.ne', hlam₁_pos.ne', hlam₂_pos.ne']
      ring
    linarith
  have hmono := monotone_of_smoothDual hdual
  have hpt_le : ∀ ε, φStar (s ε) ≤ θ₁ * φStar (s₁ ε) + θ₂ * φStar (s₂ ε) := by
    intro ε
    have hconv := hdual.strictConvex.convexOn.2 (Set.mem_univ (s₁ ε)) (Set.mem_univ (s₂ ε))
      hθ₁_pos.le hθ₂_pos.le hθ_sum
    simp only [smul_eq_mul] at hconv
    exact (hmono (hs_le ε)).trans hconv
  have hpt_lt : ∀ ε ∈ W, φStar (s ε) < θ₁ * φStar (s₁ ε) + θ₂ * φStar (s₂ ε) := by
    intro ε hW
    have hs_ne : s₁ ε ≠ s₂ ε := by
      rcases hW with ⟨hU, hne⟩ | ⟨hU₀, hne⟩
      · have hH1 : surplusKernel (embedU J v₁) ε = v₁ i + ε i.succ := by
          apply le_antisymm
          · rw [surplusKernel_le_iff]
            intro j
            rcases eq_or_ne j i.succ with rfl | hj
            · rw [embedU_succ]
            · rw [← embedU_succ J v₁ i]; exact (hU j hj).1.le
          · simpa [embedU_succ] using le_surplusKernel (embedU J v₁) ε i.succ
        have hH2 : surplusKernel (embedU J v₂) ε = v₂ i + ε i.succ := by
          apply le_antisymm
          · rw [surplusKernel_le_iff]
            intro j
            rcases eq_or_ne j i.succ with rfl | hj
            · rw [embedU_succ]
            · rw [← embedU_succ J v₂ i]; exact (hU j hj).2.le
          · simpa [embedU_succ] using le_surplusKernel (embedU J v₂) ε i.succ
        dsimp [s₁, s₂]; rwa [hH1, hH2]
      · have hH1 : surplusKernel (embedU J v₁) ε = ε 0 := by
          apply le_antisymm
          · rw [surplusKernel_le_iff]
            intro j
            rcases eq_or_ne j 0 with rfl | hj
            · rw [embedU_zero, zero_add]
            · rw [← zero_add (ε 0), ← embedU_zero J v₁]; exact (hU₀ j hj).1.le
          · simpa [embedU_zero] using le_surplusKernel (embedU J v₁) ε 0
        have hH2 : surplusKernel (embedU J v₂) ε = ε 0 := by
          apply le_antisymm
          · rw [surplusKernel_le_iff]
            intro j
            rcases eq_or_ne j 0 with rfl | hj
            · rw [embedU_zero, zero_add]
            · rw [← zero_add (ε 0), ← embedU_zero J v₂]; exact (hU₀ j hj).2.le
          · simpa [embedU_zero] using le_surplusKernel (embedU J v₂) ε 0
        dsimp [s₁, s₂]; rwa [hH1, hH2]
    have hsc := hdual.strictConvex.2 (Set.mem_univ (s₁ ε)) (Set.mem_univ (s₂ ε)) hs_ne
      hθ₁_pos hθ₂_pos hθ_sum
    simp only [smul_eq_mul] at hsc
    exact (hmono (hs_le ε)).trans_lt hsc
  have hint_s1 : Integrable (fun ε ↦ φStar (s₁ ε)) F := hint₁ lam₁ mu₁ hlam₁
  have hint_s2 : Integrable (fun ε ↦ φStar (s₂ ε)) F := hint₂ lam₂ mu₂ hlam₂
  have hint_s : Integrable (fun ε ↦ φStar (s ε)) F :=
    integrable_phiStar_surplus_of_shift hF hdual hlam₀ hlam_gt mu (embedU J v₁) (embedU J v) hint₁
  let g : EuclideanSpace ℝ (Fin (J + 1)) → ℝ :=
    fun ε ↦ θ₁ * φStar (s₁ ε) + θ₂ * φStar (s₂ ε) - φStar (s ε)
  have hg_int : Integrable g F := ((hint_s1.const_mul θ₁).add (hint_s2.const_mul θ₂)).sub hint_s
  have hsupp_pos : 0 < F (Function.support g) :=
    hpos_W.trans_le (measure_mono fun ε hε ↦ ne_of_gt (sub_pos.mpr (hpt_lt ε hε)))
  have hg_pos : 0 < ∫ ε, g ε ∂F :=
    (integral_pos_iff_support_of_nonneg_ae
      (Filter.Eventually.of_forall fun ε ↦ sub_nonneg.mpr (hpt_le ε)) hg_int).2 hsupp_pos
  have hg_eq_int : ∫ ε, g ε ∂F =
      θ₁ * ∫ ε, φStar (s₁ ε) ∂F + θ₂ * ∫ ε, φStar (s₂ ε) ∂F - ∫ ε, φStar (s ε) ∂F := by
    have hadd_int : Integrable (fun ε ↦ θ₁ * φStar (s₁ ε) + θ₂ * φStar (s₂ ε)) F :=
      (hint_s1.const_mul θ₁).add (hint_s2.const_mul θ₂)
    change ∫ ε, (θ₁ * φStar (s₁ ε) + θ₂ * φStar (s₂ ε)) - φStar (s ε) ∂F = _
    rw [integral_sub hadd_int hint_s]
    have hadd_eq : ∫ ε, θ₁ * φStar (s₁ ε) + θ₂ * φStar (s₂ ε) ∂F =
        θ₁ * ∫ ε, φStar (s₁ ε) ∂F + θ₂ * ∫ ε, φStar (s₂ ε) ∂F := by
      rw [integral_add (hint_s1.const_mul θ₁) (hint_s2.const_mul θ₂),
        integral_const_mul, integral_const_mul]
    rw [hadd_eq]
  rw [hg_eq_int] at hg_pos
  have hdual_lt : realDualObj φStar F ρ (embedU J v) lam mu <
      a * realDualObj φStar F ρ (embedU J v₁) lam₁ mu₁ +
        b * realDualObj φStar F ρ (embedU J v₂) lam₂ mu₂ := by
    simp only [realDualObj_def]
    change lam * ρ + mu + lam * ∫ ε, φStar (s ε) ∂F <
      a * (lam₁ * ρ + mu₁ + lam₁ * ∫ ε, φStar (s₁ ε) ∂F) +
        b * (lam₂ * ρ + mu₂ + lam₂ * ∫ ε, φStar (s₂ ε) ∂F)
    have hmul_int : lam * (θ₁ * ∫ ε, φStar (s₁ ε) ∂F + θ₂ * ∫ ε, φStar (s₂ ε) ∂F) =
        a * (lam₁ * ∫ ε, φStar (s₁ ε) ∂F) + b * (lam₂ * ∫ ε, φStar (s₂ ε) ∂F) := by
      dsimp [θ₁, θ₂]
      field_simp [hlam_pos.ne']
    have hlin : lam * ρ + mu = a * (lam₁ * ρ + mu₁) + b * (lam₂ * ρ + mu₂) := by
      dsimp [lam, mu]; ring
    have hstrict := mul_lt_mul_of_pos_left (sub_pos.mp hg_pos) hlam_pos
    linarith
  have hv_le : reducedDroSurplus φ F ρ v ≤ realDualObj φStar F ρ (embedU J v) lam mu := by
    have hle : droSurplus φ F ρ (embedU J v) ≤
        (realDualObj φStar F ρ (embedU J v) lam mu : EReal) :=
      (droSurplus_le_dualObj hφ hF hρ (embedU J v) hlam_pos.le mu).trans_eq
        (dualObj_eq_coe_realDualObj hφ hF hdual.conj_eq ρ (embedU J v) hlam_pos mu hint_s)
    rw [droSurplus_embedU_eq_coe hφ hF ρ (ne_top_of_le_ne_top (EReal.coe_ne_top _) hle),
      EReal.coe_le_coe_iff] at hle
    exact hle
  have hv1_val : reducedDroSurplus φ F ρ v₁ =
      realDualObj φStar F ρ (embedU J v₁) lam₁ mu₁ := by
    rw [reducedDroSurplus_apply, hatt₁, EReal.toReal_coe]
  have hv2_val : reducedDroSurplus φ F ρ v₂ =
      realDualObj φStar F ρ (embedU J v₂) lam₂ mu₂ := by
    rw [reducedDroSurplus_apply, hatt₂, EReal.toReal_coe]
  simp only [smul_eq_mul]
  change reducedDroSurplus φ F ρ v <
    a * reducedDroSurplus φ F ρ v₁ + b * reducedDroSurplus φ F ρ v₂
  rw [hv1_val, hv2_val]
  exact hv_le.trans_lt hdual_lt

end StrictConvexity

/-! ### Section 3: Effective Domain, Continuity, and $C^1$ Smoothness of Conjugate (Theorem 2) -/

section ConjugateProperties

private lemma inner_le_rumSurplus_of_mem_reducedSimplex {J : ℕ}
    {F : Measure (EuclideanSpace ℝ (Fin (J + 1)))} (hF : IsRumNominal F)
    {p : EuclideanSpace ℝ (Fin J)} (hp : p ∈ reducedSimplex J)
    (v : EuclideanSpace ℝ (Fin J)) :
    ⟪v, p⟫_ℝ ≤
      rumSurplus F (embedU J v) - ∑ j : Fin (J + 1), reducedToFull J p j * ∫ ε, ε j ∂F := by
  have : IsProbabilityMeasure F := hF.isProb
  let q := reducedToFull J p
  have hq : q ∈ fullSimplex J := (reducedToFull_mem_fullSimplex_iff J p).2 hp
  rw [mem_fullSimplex_iff] at hq
  have hinner : ⟪v, p⟫_ℝ = ∑ j : Fin (J + 1), q j * embedU J v j := by
    rw [← projU_reducedToFull J p, ← inner_embedU_eq_projU, PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial]
    rfl
  have hpt : ∀ ε, ∑ j : Fin (J + 1), q j * embedU J v j ≤
      surplusKernel (embedU J v) ε - ∑ j : Fin (J + 1), q j * ε j := by
    intro ε
    have hsum_le : ∑ j : Fin (J + 1), q j * (embedU J v j + ε j) ≤
        ∑ j : Fin (J + 1), q j * surplusKernel (embedU J v) ε :=
      Finset.sum_le_sum fun j _ ↦
        mul_le_mul_of_nonneg_left (le_surplusKernel (embedU J v) ε j) (hq.1 j)
    rw [← Finset.sum_mul, hq.2, one_mul] at hsum_le
    simp only [mul_add, Finset.sum_add_distrib] at hsum_le
    linarith
  have hint_rhs : Integrable (fun ε ↦ ∑ j : Fin (J + 1), q j * ε j) F :=
    integrable_finsetSum Finset.univ fun j _ ↦ (hF.integrable_coord j).const_mul (q j)
  have hint_le := integral_mono (integrable_const (∑ j : Fin (J + 1), q j * embedU J v j))
    ((integrable_surplusKernel_of_isRumNominal hF (embedU J v)).sub hint_rhs) hpt
  simp only [Pi.sub_apply] at hint_le
  rw [integral_const,
    integral_sub (integrable_surplusKernel_of_isRumNominal hF (embedU J v)) hint_rhs,
    integral_finsetSum Finset.univ
      fun j _ ↦ (hF.integrable_coord j).const_mul (q j)] at hint_le
  simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul,
    integral_const_mul] at hint_le
  rw [rumSurplus_apply]
  linarith

private lemma reducedDroConj_bounds_on_reducedSimplex {J : ℕ} {φ : ℝ → EReal}
    {F : Measure (EuclideanSpace ℝ (Fin (J + 1)))} (hφ : IsPhiDivGen φ) (hF : IsRumNominal F)
    (ρ : ℝ) (hfin : ∀ v : EuclideanSpace ℝ (Fin J), droSurplus φ F ρ (embedU J v) ≠ ⊤)
    {p : EuclideanSpace ℝ (Fin J)} (hp : p ∈ reducedSimplex J) :
    ((-reducedDroSurplus φ F ρ 0 : ℝ) : EReal) ≤ reducedDroConj φ F ρ p ∧
      reducedDroConj φ F ρ p ≤ ((∑ j : Fin (J + 1), |∫ ε, ε j ∂F| : ℝ) : EReal) := by
  let M₀ : ℝ := ∑ j : Fin (J + 1), |∫ ε, ε j ∂F|
  refine ⟨?_, ?_⟩
  · rw [reducedDroConj_apply]
    refine le_iSup_of_le (0 : EuclideanSpace ℝ (Fin J)) ?_
    simp
  · rw [reducedDroConj_apply]
    refine iSup_le fun v ↦ ?_
    rw [← EReal.coe_sub, EReal.coe_le_coe_iff]
    have hrum := inner_le_rumSurplus_of_mem_reducedSimplex hF hp v
    have hdro_le : rumSurplus F (embedU J v) ≤ reducedDroSurplus φ F ρ v := by
      have h1 := rumSurplus_le_droSurplus hφ.map_one hF ρ (embedU J v)
      rwa [droSurplus_embedU_eq_coe hφ hF ρ (hfin v), EReal.coe_le_coe_iff] at h1
    have hq := (reducedToFull_mem_fullSimplex_iff J p).2 hp
    rw [mem_fullSimplex_iff] at hq
    have hsum_ge : -M₀ ≤ ∑ j : Fin (J + 1), reducedToFull J p j * ∫ ε, ε j ∂F := by
      have habs : |∑ j : Fin (J + 1), reducedToFull J p j * ∫ ε, ε j ∂F| ≤ M₀ := by
        calc |∑ j : Fin (J + 1), reducedToFull J p j * ∫ ε, ε j ∂F|
            ≤ ∑ j : Fin (J + 1), |reducedToFull J p j * ∫ ε, ε j ∂F| :=
                Finset.abs_sum_le_sum_abs _ _
          _ = ∑ j : Fin (J + 1), reducedToFull J p j * |∫ ε, ε j ∂F| :=
              Finset.sum_congr rfl fun j _ ↦ by rw [abs_mul, abs_of_nonneg (hq.1 j)]
          _ ≤ ∑ j : Fin (J + 1), 1 * |∫ ε, ε j ∂F| := by
              refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
              have hj := Finset.single_le_sum (f := fun k : Fin (J + 1) ↦ reducedToFull J p k)
                (fun k _ ↦ hq.1 k) (Finset.mem_univ j)
              linarith [hq.2]
          _ = M₀ := by simp [M₀]
      linarith [(abs_le.mp habs).1]
    dsimp [M₀] at hsum_ge ⊢
    linarith

/-- **Theorem 2 (effective domain, `\label{Robust_W_conjugate}`)**: the effective domain of
`reducedDroConj φ F ρ` coincides with the reduced probability simplex `reducedSimplex J`. -/
theorem effectiveDomain_reducedDroConj_eq_reducedSimplex {J : ℕ} {φ : ℝ → EReal}
    {F : Measure (EuclideanSpace ℝ (Fin (J + 1)))} (hφ : IsPhiDivGen φ) (hF : IsRumNominal F)
    (ρ : ℝ) (hfin : ∀ v : EuclideanSpace ℝ (Fin J), droSurplus φ F ρ (embedU J v) ≠ ⊤) :
    { p : EuclideanSpace ℝ (Fin J) | reducedDroConj φ F ρ p ≠ ⊤ } = reducedSimplex J := by
  ext p
  simp only [Set.mem_ofPred_eq, ne_eq]
  constructor
  · intro hne_top
    rw [mem_reducedSimplex_iff]
    refine ⟨fun i ↦ ?_, ?_⟩
    · by_contra! hpi
      let eᵢ : EuclideanSpace ℝ (Fin J) := WithLp.toLp 2 (Pi.single i (1 : ℝ))
      have h_le : ∀ t : ℝ, 0 < t →
          t * (-p i) - reducedDroSurplus φ F ρ 0 ≤
            (reducedDroConj φ F ρ p).toReal := by
        intro t ht
        let vt : EuclideanSpace ℝ (Fin J) := (-t) • eᵢ
        have hmono_dro : droSurplus φ F ρ (embedU J vt) ≤ droSurplus φ F ρ (embedU J 0) := by
          refine droSurplus_mono φ F ρ fun j ↦ ?_
          rw [map_zero]
          refine Fin.cases (by simp [embedU_zero]) (fun k ↦ ?_) j
          rw [embedU_succ]
          simp only [PiLp.zero_apply]
          by_cases hki : k = i
          · subst hki; simp [vt, eᵢ, PiLp.smul_apply]; linarith
          · simp [vt, eᵢ, PiLp.smul_apply, hki]
        rw [droSurplus_embedU_eq_coe hφ hF ρ (hfin vt),
          droSurplus_embedU_eq_coe hφ hF ρ (hfin 0), EReal.coe_le_coe_iff] at hmono_dro
        have hfy := TauCeti.sub_le_fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin J)))
          (fun v ↦ (reducedDroSurplus φ F ρ v : EReal)) vt p
        rw [← reducedDroConj_def, innerₗ_apply_apply, ← EReal.coe_sub] at hfy
        have hbot : reducedDroConj φ F ρ p ≠ ⊥ :=
          ne_of_gt ((EReal.bot_lt_coe _).trans_le hfy)
        rw [← EReal.coe_toReal hne_top hbot, EReal.coe_le_coe_iff] at hfy
        have hinner : ⟪vt, p⟫_ℝ = t * (-p i) := by
          dsimp [vt, eᵢ]
          rw [real_inner_smul_left, PiLp.inner_apply]
          simp only [RCLike.inner_apply, conj_trivial]
          rw [Finset.sum_eq_single i]
          · simp
          · intro k _ hki; simp [hki]
          · intro hnot; exact absurd (Finset.mem_univ i) hnot
        linarith
      let t₀ : ℝ :=
        max 1 (((reducedDroConj φ F ρ p).toReal + reducedDroSurplus φ F ρ 0 + 1) / (-p i))
      have ht₀_pos : 0 < t₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      have hge := h_le t₀ ht₀_pos
      have ht₀_ge :
          ((reducedDroConj φ F ρ p).toReal + reducedDroSurplus φ F ρ 0 + 1) / (-p i) ≤ t₀ :=
        le_max_right _ _
      have hmul := (div_le_iff₀ (neg_pos.mpr hpi)).mp ht₀_ge
      linarith
    · by_contra! hsum
      let onesJ : EuclideanSpace ℝ (Fin J) := WithLp.toLp 2 (fun _ : Fin J ↦ (1 : ℝ))
      have h_le : ∀ t : ℝ, 0 < t →
          t * (∑ i : Fin J, p i - 1) - reducedDroSurplus φ F ρ 0 ≤
            (reducedDroConj φ F ρ p).toReal := by
        intro t ht
        let vt : EuclideanSpace ℝ (Fin J) := t • onesJ
        have hmono_dro : droSurplus φ F ρ (embedU J vt) ≤
            droSurplus φ F ρ (embedU J 0 + t • onesVec J) := by
          refine droSurplus_mono φ F ρ fun j ↦ ?_
          rw [map_zero, zero_add]
          refine Fin.cases ?_ (fun k ↦ ?_) j
          · simp [embedU_zero, onesVec_apply, ht.le]
          · simp [vt, onesJ, embedU_succ, PiLp.smul_apply, smul_eq_mul, onesVec_apply]
        rw [droSurplus_add_smul_ones hφ hF ρ (embedU J 0) t,
          droSurplus_embedU_eq_coe hφ hF ρ (hfin vt),
          droSurplus_embedU_eq_coe hφ hF ρ (hfin 0), ← EReal.coe_add,
          EReal.coe_le_coe_iff] at hmono_dro
        have hfy := TauCeti.sub_le_fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin J)))
          (fun v ↦ (reducedDroSurplus φ F ρ v : EReal)) vt p
        rw [← reducedDroConj_def, innerₗ_apply_apply, ← EReal.coe_sub] at hfy
        have hbot : reducedDroConj φ F ρ p ≠ ⊥ :=
          ne_of_gt ((EReal.bot_lt_coe _).trans_le hfy)
        rw [← EReal.coe_toReal hne_top hbot, EReal.coe_le_coe_iff] at hfy
        have hinner : ⟪vt, p⟫_ℝ = t * ∑ i : Fin J, p i := by
          dsimp [vt, onesJ]
          rw [real_inner_smul_left, PiLp.inner_apply]
          simp [RCLike.inner_apply, conj_trivial]
        linarith
      let t₀ : ℝ := max 1 (((reducedDroConj φ F ρ p).toReal + reducedDroSurplus φ F ρ 0 + 1) /
        (∑ i : Fin J, p i - 1))
      have ht₀_pos : 0 < t₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      have hge := h_le t₀ ht₀_pos
      have ht₀_ge : ((reducedDroConj φ F ρ p).toReal + reducedDroSurplus φ F ρ 0 + 1) /
          (∑ i : Fin J, p i - 1) ≤ t₀ := le_max_right _ _
      have hmul := (div_le_iff₀ (sub_pos.mpr hsum)).mp ht₀_ge
      linarith
  · intro hp
    exact ne_top_of_le_ne_top (EReal.coe_ne_top _)
      (reducedDroConj_bounds_on_reducedSimplex hφ hF ρ hfin hp).2

private lemma convexOn_reducedDroConj_toReal {J : ℕ} {φ : ℝ → EReal}
    {F : Measure (EuclideanSpace ℝ (Fin (J + 1)))} (hφ : IsPhiDivGen φ) (hF : IsRumNominal F)
    (ρ : ℝ) (hfin : ∀ v : EuclideanSpace ℝ (Fin J), droSurplus φ F ρ (embedU J v) ≠ ⊤) :
    ConvexOn ℝ (reducedSimplex J) (fun p ↦ (reducedDroConj φ F ρ p).toReal) := by
  refine ⟨convex_reducedSimplex J, fun p₁ hp₁ p₂ hp₂ a b ha hb hab ↦ ?_⟩
  have hb1 := reducedDroConj_bounds_on_reducedSimplex hφ hF ρ hfin hp₁
  have hb2 := reducedDroConj_bounds_on_reducedSimplex hφ hF ρ hfin hp₂
  have hbc := reducedDroConj_bounds_on_reducedSimplex hφ hF ρ hfin
    (convex_reducedSimplex J hp₁ hp₂ ha hb hab)
  have hm1 : (p₁, (reducedDroConj φ F ρ p₁).toReal) ∈
      { q : EuclideanSpace ℝ (Fin J) × ℝ | reducedDroConj φ F ρ q.1 ≤ (q.2 : EReal) } := by
    simp only [Set.mem_ofPred_eq]
    exact (EReal.coe_toReal (ne_top_of_le_ne_top (EReal.coe_ne_top _) hb1.2)
      (ne_of_gt ((EReal.bot_lt_coe _).trans_le hb1.1))).symm.le
  have hm2 : (p₂, (reducedDroConj φ F ρ p₂).toReal) ∈
      { q : EuclideanSpace ℝ (Fin J) × ℝ | reducedDroConj φ F ρ q.1 ≤ (q.2 : EReal) } := by
    simp only [Set.mem_ofPred_eq]
    exact (EReal.coe_toReal (ne_top_of_le_ne_top (EReal.coe_ne_top _) hb2.2)
      (ne_of_gt ((EReal.bot_lt_coe _).trans_le hb2.1))).symm.le
  have hconv := (TauCeti.convex_epigraph_fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin J)))
    (fun v ↦ (reducedDroSurplus φ F ρ v : EReal))) hm1 hm2 ha hb hab
  simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
    smul_eq_mul, ← reducedDroConj_def] at hconv
  rw [← EReal.coe_toReal (ne_top_of_le_ne_top (EReal.coe_ne_top _) hbc.2)
    (ne_of_gt ((EReal.bot_lt_coe _).trans_le hbc.1)), EReal.coe_le_coe_iff] at hconv
  exact hconv

private lemma continuous_sum_finset {α M : Type*} [TopologicalSpace α] [TopologicalSpace M]
    [AddCommMonoid M] [ContinuousAdd M] {ι : Type*} (S : Finset ι) {g : ι → α → M}
    (hg : ∀ i ∈ S, Continuous (g i)) :
    Continuous (fun x ↦ ∑ i ∈ S, g i x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert a s ha ih =>
    have hfun : (fun x ↦ ∑ i ∈ insert a s, g i x) = fun x ↦ g a x + ∑ i ∈ s, g i x := by
      funext x; exact Finset.sum_insert ha
    rw [hfun]
    exact (hg a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

private lemma upperSemicontinuousOn_reducedDroConj_toReal {J : ℕ} {φ : ℝ → EReal}
    {F : Measure (EuclideanSpace ℝ (Fin (J + 1)))} (hφ : IsPhiDivGen φ) (hF : IsRumNominal F)
    (ρ : ℝ) (hfin : ∀ v : EuclideanSpace ℝ (Fin J), droSurplus φ F ρ (embedU J v) ≠ ⊤) :
    UpperSemicontinuousOn (fun p ↦ (reducedDroConj φ F ρ p).toReal) (reducedSimplex J) := by
  classical
  let f : EuclideanSpace ℝ (Fin J) → ℝ := fun p ↦ (reducedDroConj φ F ρ p).toReal
  have hconv := convexOn_reducedDroConj_toReal hφ hF ρ hfin
  let M₀ : ℝ := ∑ j : Fin (J + 1), |∫ ε, ε j ∂F|
  have hf_ub : ∀ p ∈ reducedSimplex J, f p ≤ M₀ := fun p hp ↦ by
    have hb := reducedDroConj_bounds_on_reducedSimplex hφ hF ρ hfin hp
    have hbot : reducedDroConj φ F ρ p ≠ ⊥ := ne_of_gt ((EReal.bot_lt_coe _).trans_le hb.1)
    have htop : reducedDroConj φ F ρ p ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) hb.2
    rw [← EReal.coe_le_coe_iff, EReal.coe_toReal htop hbot]
    exact hb.2
  intro p₀ hp₀ r hr
  have hp₀_mem := mem_reducedSimplex_iff.mp hp₀
  let M : ℝ := max (|f p₀| + 1) M₀
  have hf_le_M : ∀ p ∈ reducedSimplex J, f p ≤ M := fun p hp ↦ (hf_ub p hp).trans (le_max_right _ _)
  have hM_ge : f p₀ + 1 ≤ M := by
    dsimp [M]
    linarith [le_abs_self (f p₀), le_max_left (|f p₀| + 1) M₀]
  have hM_sub_pos : 0 < M - f p₀ := by linarith
  let eps : ℝ := min 1 (r - f p₀)
  have heps_pos : 0 < eps := lt_min zero_lt_one (sub_pos.mpr hr)
  let I₀ : Finset (Fin J) := Finset.univ.filter fun i ↦ p₀ i = 0
  let Ipos : Finset (Fin J) := Finset.univ.filter fun i ↦ 0 < p₀ i
  let s₀ : ℝ := 1 - ∑ i : Fin J, p₀ i
  have hs₀_nn : 0 ≤ s₀ := sub_nonneg.mpr hp₀_mem.2
  let e : Fin J → EuclideanSpace ℝ (Fin J) := fun i ↦ WithLp.toLp 2 (Pi.single i (1 : ℝ))
  have he_mem : ∀ i : Fin J, e i ∈ reducedSimplex J := fun i ↦ by
    rw [mem_reducedSimplex_iff]
    refine ⟨fun k ↦ ?_, ?_⟩
    · by_cases hki : k = i
      · subst hki; simp [e, Pi.single_eq_same]
      · simp [e, Pi.single_eq_of_ne hki]
    · simp [e]
  let w : EuclideanSpace ℝ (Fin J) → ℝ :=
    fun q ↦ (if s₀ = 0 then 1 - ∑ i : Fin J, q i else 0) + ∑ i ∈ I₀, q i
  have hw_cont : Continuous w := by
    refine Continuous.add ?_ (continuous_sum_finset I₀ fun i _ ↦ PiLp.continuous_apply 2 _ i)
    split_ifs
    · exact continuous_const.sub
        (continuous_sum_finset Finset.univ fun i _ ↦ PiLp.continuous_apply 2 _ i)
    · exact continuous_const
  have hw_p₀ : w p₀ = 0 := by
    dsimp [w]
    have hsum0 : ∑ i ∈ I₀, p₀ i = 0 := Finset.sum_eq_zero fun i hi ↦ (Finset.mem_filter.mp hi).2
    rw [hsum0, add_zero]
    split_ifs with hs
    · exact hs
    · rfl
  let rem : EuclideanSpace ℝ (Fin J) → EuclideanSpace ℝ (Fin J) :=
    fun q ↦ ∑ i ∈ Ipos, q i • e i
  have hrem_cont : Continuous rem :=
    continuous_sum_finset Ipos fun i _ ↦ (PiLp.continuous_apply 2 _ i).smul continuous_const
  have hrem_p₀ : rem p₀ = p₀ := by
    ext k
    dsimp [rem]
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    simp only [PiLp.smul_apply, smul_eq_mul, e]
    by_cases hk : 0 < p₀ k
    · rw [Finset.sum_eq_single k]
      · simp [Pi.single_eq_same]
      · intro i _ hik; simp [Pi.single_eq_of_ne hik.symm]
      · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩) hnot
    · have hpk0 : p₀ k = 0 := le_antisymm (not_lt.mp hk) (hp₀_mem.1 k)
      rw [Finset.sum_eq_zero, hpk0]
      intro i hi
      have hne : k ≠ i := fun h ↦ by subst h; exact hk (Finset.mem_filter.mp hi).2
      simp [Pi.single_eq_of_ne hne]
  let theta : ℝ := eps / (2 * (M - f p₀))
  have htheta_pos : 0 < theta := div_pos heps_pos (mul_pos (by norm_num) hM_sub_pos)
  have htheta_lt_one : theta < 1 := by
    rw [div_lt_one (mul_pos (by norm_num) hM_sub_pos)]
    have heps_le : eps ≤ 1 := min_le_left _ _
    linarith
  let eta_pos : ℝ := if hne : Ipos.Nonempty then Ipos.inf' hne (fun i ↦ p₀ i) else 1
  have heta_pos_gt : 0 < eta_pos := by
    dsimp [eta_pos]
    split_ifs with hne
    · rw [Finset.lt_inf'_iff]
      intro i hi
      exact (Finset.mem_filter.mp hi).2
    · exact zero_lt_one
  let eta_s : ℝ := if s₀ = 0 then 1 else s₀ / (J + 1)
  have heta_s_gt : 0 < eta_s := by
    dsimp [eta_s]
    split_ifs with hs
    · exact zero_lt_one
    · exact div_pos (lt_of_le_of_ne hs₀_nn (Ne.symm hs)) (by positivity)
  let eta : ℝ := min eta_pos eta_s
  have heta_gt : 0 < eta := lt_min heta_pos_gt heta_s_gt
  have h_z_bound : ∀ z : EuclideanSpace ℝ (Fin J), z ∈ reducedSimplex J →
      (∀ i ∈ I₀, z i = 0) → (s₀ = 0 → ∑ i : Fin J, z i = 1) →
      ‖z - p₀‖ < theta * eta → f z ≤ f p₀ + eps / 2 := by
    intro z hz hz_I₀ hz_sum hz_dist
    let y : EuclideanSpace ℝ (Fin J) := p₀ + theta⁻¹ • (z - p₀)
    have hy_mem : y ∈ reducedSimplex J := by
      rw [mem_reducedSimplex_iff]
      refine ⟨fun i ↦ ?_, ?_⟩
      · by_cases hi0 : p₀ i = 0
        · have hi_mem : i ∈ I₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi0⟩
          simp [y, PiLp.add_apply, PiLp.smul_apply, hi0, hz_I₀ i hi_mem]
        · have hi_pos : 0 < p₀ i := lt_of_le_of_ne (hp₀_mem.1 i) (Ne.symm hi0)
          have hi_mem : i ∈ Ipos := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi_pos⟩
          have heta_le : eta ≤ p₀ i := by
            refine (min_le_left _ _).trans ?_
            dsimp [eta_pos]
            rw [dite_eq_left ⟨i, hi_mem⟩]
            exact Finset.inf'_le (fun k ↦ p₀ k) hi_mem
          have hcoord : |z i - p₀ i| ≤ theta * eta := by
            have h1 := PiLp.norm_apply_le (z - p₀) i
            rw [Real.norm_eq_abs, PiLp.sub_apply] at h1
            exact h1.trans hz_dist.le
          have hsub : -(theta * p₀ i) ≤ z i - p₀ i := by
            have h1 := (abs_le.mp hcoord).1
            nlinarith
          simp only [y, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
          have hmul : -p₀ i ≤ theta⁻¹ * (z i - p₀ i) := by
            calc -p₀ i = theta⁻¹ * (-(theta * p₀ i)) := by field_simp [htheta_pos.ne']
              _ ≤ theta⁻¹ * (z i - p₀ i) :=
                  mul_le_mul_of_nonneg_left hsub (inv_nonneg.mpr htheta_pos.le)
          linarith
      · by_cases hs : s₀ = 0
        · have hsum_p₀ : ∑ i : Fin J, p₀ i = 1 := by dsimp [s₀] at hs; linarith
          simp only [y, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
            Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hsum_p₀,
            hz_sum hs]
          ring_nf
          exact le_rfl
        · have hs_pos : 0 < s₀ := lt_of_le_of_ne hs₀_nn (Ne.symm hs)
          have heta_le : eta ≤ s₀ / (J + 1) := by
            refine (min_le_right _ _).trans ?_
            dsimp [eta_s]; rw [ite_eq_right hs]
          have hsum_diff : ∑ i : Fin J, (z i - p₀ i) ≤ theta * s₀ := by
            calc ∑ i : Fin J, (z i - p₀ i)
                ≤ ∑ i : Fin J, |z i - p₀ i| := Finset.sum_le_sum fun i _ ↦ le_abs_self _
              _ ≤ ∑ _i : Fin J, theta * eta := by
                  refine Finset.sum_le_sum fun i _ ↦ ?_
                  have h1 := PiLp.norm_apply_le (z - p₀) i
                  rw [Real.norm_eq_abs, PiLp.sub_apply] at h1
                  exact h1.trans hz_dist.le
              _ = (J : ℝ) * (theta * eta) := by simp
              _ ≤ (J + 1 : ℝ) * (theta * (s₀ / (J + 1))) := by
                  have h1 : theta * eta ≤ theta * (s₀ / (J + 1)) :=
                    mul_le_mul_of_nonneg_left heta_le htheta_pos.le
                  have h2 : 0 ≤ theta * eta := mul_nonneg htheta_pos.le heta_gt.le
                  nlinarith
              _ = theta * s₀ := by
                  have hJ : (J : ℝ) + 1 ≠ 0 := by positivity
                  field_simp [hJ]
          simp only [y, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
            Finset.sum_add_distrib, ← Finset.mul_sum]
          have hsum_p₀ : ∑ i : Fin J, p₀ i = 1 - s₀ := by dsimp [s₀]; ring
          have hmul : theta⁻¹ * ∑ i : Fin J, (z i - p₀ i) ≤ s₀ := by
            calc theta⁻¹ * ∑ i : Fin J, (z i - p₀ i)
                ≤ theta⁻¹ * (theta * s₀) :=
                  mul_le_mul_of_nonneg_left hsum_diff (inv_nonneg.mpr htheta_pos.le)
              _ = s₀ := by field_simp [htheta_pos.ne']
          linarith
    have hz_eq : z = (1 - theta) • p₀ + theta • y := by
      dsimp [y]
      rw [smul_add, smul_smul, mul_inv_cancel₀ htheta_pos.ne', one_smul, sub_smul, one_smul]
      abel
    have hfc := hconv.2 hp₀ hy_mem (sub_nonneg.mpr htheta_lt_one.le) htheta_pos.le (by ring)
    rw [← hz_eq] at hfc
    simp only [smul_eq_mul] at hfc
    have hfy := hf_le_M y hy_mem
    have hth_prod : theta * (M - f p₀) = eps / 2 := by
      dsimp [theta]; field_simp [hM_sub_pos.ne']
    nlinarith
  have h_tendsto : Tendsto (fun q ↦ (1 - w q)⁻¹ • rem q) (𝓝 p₀) (𝓝 p₀) := by
    have h0 : Tendsto (fun q ↦ 1 - w q) (𝓝 p₀) (𝓝 (1 - 0)) := by
      simpa [hw_p₀] using tendsto_const_nhds.sub (hw_cont.tendsto p₀)
    have h1 : Tendsto (fun q ↦ (1 - w q)⁻¹) (𝓝 p₀) (𝓝 ((1 - 0)⁻¹)) := h0.inv₀ (by norm_num)
    have h2 := h1.smul (hrem_cont.tendsto p₀)
    simpa [hrem_p₀] using h2
  have hev_w1 : ∀ᶠ q in 𝓝 p₀, w q < 1 / 2 :=
    (hw_cont.tendsto p₀).eventually (Iio_mem_nhds (by rw [hw_p₀]; norm_num))
  have hev_w2 : ∀ᶠ q in 𝓝 p₀, w q * (M - f p₀) < eps / 2 :=
    ((hw_cont.tendsto p₀).mul tendsto_const_nhds).eventually
      (Iio_mem_nhds (by rw [hw_p₀, zero_mul]; exact half_pos heps_pos))
  have hev_z : ∀ᶠ q in 𝓝 p₀, dist ((1 - w q)⁻¹ • rem q) p₀ < theta * eta :=
    h_tendsto.eventually (Metric.ball_mem_nhds p₀ (mul_pos htheta_pos heta_gt))
  filter_upwards [nhdsWithin_le_nhds hev_w1, nhdsWithin_le_nhds hev_w2,
    nhdsWithin_le_nhds hev_z, self_mem_nhdsWithin] with q hq_w1 hq_w2 hq_z hq_mem
  rw [mem_reducedSimplex_iff] at hq_mem
  have hw_nn : 0 ≤ w q := by
    dsimp [w]
    refine add_nonneg ?_ (Finset.sum_nonneg fun i _ ↦ hq_mem.1 i)
    split_ifs
    · exact sub_nonneg.mpr hq_mem.2
    · exact le_rfl
  have h1w_pos : 0 < 1 - w q := by linarith
  let z := (1 - w q)⁻¹ • rem q
  have hz_I₀ : ∀ i ∈ I₀, z i = 0 := by
    intro i hi
    dsimp [z, rem]
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    have hsum0 : ∑ k ∈ Ipos, (q k • e k) i = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hne : i ≠ k := fun h ↦ by
        subst h
        have h0 := (Finset.mem_filter.mp hi).2
        have hp := (Finset.mem_filter.mp hk).2
        linarith
      simp [e, PiLp.smul_apply, hne]
    rw [hsum0, mul_zero]
  have hsum_rem : ∑ i : Fin J, rem q i = ∑ k ∈ Ipos, q k := by
    dsimp [rem]
    simp_rw [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul, e]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_eq_single k]
    · simp [Pi.single_eq_same]
    · intro i _ hik; simp [Pi.single_eq_of_ne hik]
    · intro hnot; exact absurd (Finset.mem_univ k) hnot
  have hsplit : ∑ i : Fin J, q i = ∑ i ∈ I₀, q i + ∑ i ∈ Ipos, q i := by
    have hdisj : Disjoint I₀ Ipos := Finset.disjoint_filter.mpr fun i _ h1 h2 ↦ by linarith
    have hunion : I₀ ∪ Ipos = Finset.univ := by
      ext i
      simp only [I₀, Ipos, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        iff_true]
      rcases eq_or_lt_of_le (hp₀_mem.1 i) with h0 | hp
      · exact Or.inl h0.symm
      · exact Or.inr hp
    rw [← hunion, Finset.sum_union hdisj]
  have hz_mem : z ∈ reducedSimplex J := by
    rw [mem_reducedSimplex_iff]
    refine ⟨fun i ↦ ?_, ?_⟩
    · dsimp [z, rem]
      rw [WithLp.ofLp_sum, Finset.sum_apply]
      refine mul_nonneg (inv_nonneg.mpr h1w_pos.le) (Finset.sum_nonneg fun k _ ↦ ?_)
      simp only [e, PiLp.smul_apply, smul_eq_mul]
      by_cases hik : i = k
      · subst hik; simp [Pi.single_eq_same, hq_mem.1 i]
      · simp [Pi.single_eq_of_ne hik]
    · have hrem_le : ∑ i : Fin J, rem q i ≤ 1 - w q := by
        dsimp [w]
        split_ifs
        · linarith [hq_mem.2]
        · linarith [hq_mem.2]
      dsimp [z]
      simp only [← Finset.mul_sum]
      rw [inv_mul_le_iff₀ h1w_pos]
      linarith
  have hz_sum : s₀ = 0 → ∑ i : Fin J, z i = 1 := by
    intro hs
    have hrem_eq : ∑ i : Fin J, rem q i = 1 - w q := by
      dsimp [w]; rw [ite_eq_left hs]; linarith
    dsimp [z]
    simp only [← Finset.mul_sum, hrem_eq]
    exact inv_mul_cancel₀ h1w_pos.ne'
  rw [dist_eq_norm] at hq_z
  have hfz := h_z_bound z hz_mem hz_I₀ hz_sum hq_z
  have hfq_le : f q ≤ (1 - w q) * f z + w q * M := by
    by_cases hw0 : w q = 0
    · have hqz : q = z := by
        dsimp [z]; rw [hw0, sub_zero, inv_one, one_smul]
        ext k
        dsimp [rem]
        rw [WithLp.ofLp_sum, Finset.sum_apply]
        simp only [PiLp.smul_apply, smul_eq_mul, e]
        by_cases hk : 0 < p₀ k
        · rw [Finset.sum_eq_single k]
          · simp [Pi.single_eq_same]
          · intro i _ hik; simp [Pi.single_eq_of_ne hik.symm]
          · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩) hnot
        · have hpk0 : p₀ k = 0 := le_antisymm (not_lt.mp hk) (hp₀_mem.1 k)
          have hk0 : k ∈ I₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hpk0⟩
          have hqk0 : q k = 0 := by
            have hle : q k ≤ ∑ i ∈ I₀, q i := Finset.single_le_sum (fun i _ ↦ hq_mem.1 i) hk0
            have hnonneg_if : 0 ≤ (if s₀ = 0 then 1 - ∑ i : Fin J, q i else 0) := by
              split_ifs; exacts [sub_nonneg.mpr hq_mem.2, le_rfl]
            dsimp [w] at hw0
            linarith [hq_mem.1 k]
          rw [Finset.sum_eq_zero, hqk0]
          intro i hi
          have hne : k ≠ i := fun h ↦ by subst h; exact hk (Finset.mem_filter.mp hi).2
          simp [Pi.single_eq_of_ne hne]
      rw [hw0, hqz]; ring_nf; exact le_rfl
    · have hw_pos : 0 < w q := lt_of_le_of_ne hw_nn (Ne.symm hw0)
      let b : EuclideanSpace ℝ (Fin J) :=
        (w q)⁻¹ • ((if s₀ = 0 then 1 - ∑ i : Fin J, q i else 0) • (0 : EuclideanSpace ℝ (Fin J)) +
          ∑ i ∈ I₀, q i • e i)
      have hb_mem : b ∈ reducedSimplex J := by
        rw [mem_reducedSimplex_iff]
        refine ⟨fun k ↦ ?_, ?_⟩
        · dsimp [b]
          rw [WithLp.ofLp_sum, Finset.sum_apply]
          refine mul_nonneg (inv_nonneg.mpr hw_pos.le) (add_nonneg ?_ ?_)
          · simp
          · refine Finset.sum_nonneg fun i _ ↦ ?_
            simp only [e, PiLp.smul_apply, smul_eq_mul]
            by_cases hki : k = i
            · subst hki; simp [Pi.single_eq_same, hq_mem.1 k]
            · simp [Pi.single_eq_of_ne hki]
        · have hsum_b : ∑ k : Fin J, b k = (w q)⁻¹ * ∑ i ∈ I₀, q i := by
            dsimp [b]
            simp only [mul_zero, zero_add, ← Finset.mul_sum, WithLp.ofLp_sum, Finset.sum_apply,
              PiLp.smul_apply, smul_eq_mul, e]
            congr 1
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.sum_eq_single i]
            · simp [Pi.single_eq_same]
            · intro k _ hki; simp [Pi.single_eq_of_ne hki]
            · intro hnot; exact absurd (Finset.mem_univ i) hnot
          rw [hsum_b, inv_mul_le_iff₀ hw_pos]
          dsimp [w]
          have hnonneg_if : 0 ≤ (if s₀ = 0 then 1 - ∑ i : Fin J, q i else 0) := by
            split_ifs; exacts [sub_nonneg.mpr hq_mem.2, le_rfl]
          linarith
      have hq_combo : q = (1 - w q) • z + w q • b := by
        dsimp [z, b]
        rw [smul_smul, mul_inv_cancel₀ h1w_pos.ne', one_smul,
          smul_smul, mul_inv_cancel₀ hw_pos.ne', one_smul]
        ext k
        dsimp [rem]
        simp only [PiLp.smul_apply, smul_eq_mul, mul_zero, zero_add, WithLp.ofLp_sum,
          Finset.sum_apply, e]
        have hdisj : Disjoint Ipos I₀ := Finset.disjoint_filter.mpr fun i _ h1 h2 ↦ by linarith
        have hunion : Ipos ∪ I₀ = Finset.univ := by
          ext i
          simp only [Ipos, I₀, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
            iff_true]
          rcases eq_or_lt_of_le (hp₀_mem.1 i) with h0 | hp
          · exact Or.inr h0.symm
          · exact Or.inl hp
        rw [← Finset.sum_union hdisj, hunion, Finset.sum_eq_single k]
        · simp [Pi.single_eq_same]
        · intro i _ hik; simp [Pi.single_eq_of_ne hik.symm]
        · intro hnot; exact absurd (Finset.mem_univ k) hnot
      have hfc := hconv.2 hz_mem hb_mem h1w_pos.le hw_pos.le (by ring)
      rw [← hq_combo] at hfc
      simp only [smul_eq_mul] at hfc
      nlinarith [hf_le_M b hb_mem]
  have heps_le_r : eps ≤ r - f p₀ := min_le_right _ _
  change f q < r
  nlinarith

private lemma lowerSemicontinuousOn_reducedDroConj_toReal {J : ℕ} {φ : ℝ → EReal}
    {F : Measure (EuclideanSpace ℝ (Fin (J + 1)))} (hφ : IsPhiDivGen φ) (hF : IsRumNominal F)
    (ρ : ℝ) (hfin : ∀ v : EuclideanSpace ℝ (Fin J), droSurplus φ F ρ (embedU J v) ≠ ⊤) :
    LowerSemicontinuousOn (fun p ↦ (reducedDroConj φ F ρ p).toReal) (reducedSimplex J) := by
  have hlsc : LowerSemicontinuous (reducedDroConj φ F ρ) := by
    rw [reducedDroConj_def]
    exact TauCeti.lowerSemicontinuous_fenchelConjugate_innerₗ _
  intro p₀ hp₀ r (hr : r < (reducedDroConj φ F ρ p₀).toReal)
  have hopen : IsOpen { q : EuclideanSpace ℝ (Fin J) | (r : EReal) < reducedDroConj φ F ρ q } :=
    lowerSemicontinuous_iff_isOpen_preimage.mp hlsc (r : EReal)
  have hmem₀ : (r : EReal) < reducedDroConj φ F ρ p₀ := by
    have hb := reducedDroConj_bounds_on_reducedSimplex hφ hF ρ hfin hp₀
    have hbot : reducedDroConj φ F ρ p₀ ≠ ⊥ := ne_of_gt ((EReal.bot_lt_coe _).trans_le hb.1)
    have htop : reducedDroConj φ F ρ p₀ ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) hb.2
    rw [← EReal.coe_lt_coe_iff, EReal.coe_toReal htop hbot] at hr
    exact hr
  refine Filter.mem_of_superset
    (Filter.inter_mem (nhdsWithin_le_nhds (hopen.mem_nhds hmem₀)) self_mem_nhdsWithin)
    fun q ⟨hq, hq_mem⟩ ↦ ?_
  have hbq := reducedDroConj_bounds_on_reducedSimplex hφ hF ρ hfin hq_mem
  have hbot_q : reducedDroConj φ F ρ q ≠ ⊥ := ne_of_gt ((EReal.bot_lt_coe _).trans_le hbq.1)
  have htop_q : reducedDroConj φ F ρ q ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) hbq.2
  change r < (reducedDroConj φ F ρ q).toReal
  rw [← EReal.coe_lt_coe_iff, EReal.coe_toReal htop_q hbot_q]
  exact hq

/-- **Theorem 2 (continuity on domain, `\label{Robust_W_conjugate}`)**: the real representative
`p ↦ ((reducedDroConj φ F ρ p).toReal)` is continuous on `reducedSimplex J`. -/
theorem continuousOn_reducedDroConj {J : ℕ} {φ : ℝ → EReal}
    {F : Measure (EuclideanSpace ℝ (Fin (J + 1)))} (hφ : IsPhiDivGen φ) (hF : IsRumNominal F)
    (ρ : ℝ) (hfin : ∀ v : EuclideanSpace ℝ (Fin J), droSurplus φ F ρ (embedU J v) ≠ ⊤) :
    ContinuousOn (fun p ↦ (reducedDroConj φ F ρ p).toReal) (reducedSimplex J) :=
  continuousOn_iff_lower_upperSemicontinuousOn.mpr
    ⟨lowerSemicontinuousOn_reducedDroConj_toReal hφ hF ρ hfin,
     upperSemicontinuousOn_reducedDroConj_toReal hφ hF ρ hfin⟩

/-- The gradient of `reducedDroSurplus φ F ρ` maps `EuclideanSpace ℝ (Fin J)` onto
`interior (reducedSimplex J)`. -/
theorem range_gradient_reducedDroSurplus_eq_interior {J : ℕ} {φ : ℝ → EReal} {φStar : ℝ → ℝ}
    {F : Measure (EuclideanSpace ℝ (Fin (J + 1)))} (hφ : IsPhiDivGen φ) (hF : IsRumNominal F)
    (hdual : IsSmoothDualPhiGen φ φStar) {ρ lam₀ : ℝ} (hρ : 0 ≤ ρ) (hlam₀ : 0 ≤ lam₀)
    (hattain : ∀ v : EuclideanSpace ℝ (Fin J), ∃ lamStar muStar : ℝ, lam₀ < lamStar ∧
      (∀ (l m : ℝ), lam₀ < l →
        Integrable (fun ε ↦ φStar ((surplusKernel (embedU J v) ε - m) / l)) F) ∧
      droSurplus φ F ρ (embedU J v) =
        (realDualObj φStar F ρ (embedU J v) lamStar muStar : EReal)) :
    Set.range (gradient (reducedDroSurplus φ F ρ)) = interior (reducedSimplex J) := by
  have hfin : ∀ v : EuclideanSpace ℝ (Fin J), droSurplus φ F ρ (embedU J v) ≠ ⊤ := fun v ↦ by
    obtain ⟨_, _, _, _, hatt⟩ := hattain v
    exact droSurplus_embedU_ne_top_of_attain hatt
  have hsc := strictConvexOn_reducedDroSurplus hφ hF hdual hρ hlam₀ hattain
  have hdiff := differentiable_reducedDroSurplus hφ hF hdual hρ hlam₀ hattain
  rw [hsc.range_gradient_eq_interior_effectiveDomain hdiff,
    ← reducedDroConj_def, effectiveDomain_reducedDroConj_eq_reducedSimplex hφ hF ρ hfin]

/-- **Theorem 2 ($C^1$ smoothness on interior, `\label{Robust_W_conjugate}`)**: the real
representative `p ↦ ((reducedDroConj φ F ρ p).toReal)` is continuously differentiable (`C^1`) on
`interior (reducedSimplex J)`. -/
theorem contDiffOn_one_reducedDroConj_interior {J : ℕ} {φ : ℝ → EReal} {φStar : ℝ → ℝ}
    {F : Measure (EuclideanSpace ℝ (Fin (J + 1)))} (hφ : IsPhiDivGen φ) (hF : IsRumNominal F)
    (hdual : IsSmoothDualPhiGen φ φStar) {ρ lam₀ : ℝ} (hρ : 0 ≤ ρ) (hlam₀ : 0 ≤ lam₀)
    (hattain : ∀ v : EuclideanSpace ℝ (Fin J), ∃ lamStar muStar : ℝ, lam₀ < lamStar ∧
      (∀ (l m : ℝ), lam₀ < l →
        Integrable (fun ε ↦ φStar ((surplusKernel (embedU J v) ε - m) / l)) F) ∧
      droSurplus φ F ρ (embedU J v) =
        (realDualObj φStar F ρ (embedU J v) lamStar muStar : EReal)) :
    ContDiffOn ℝ 1 (fun p ↦ (reducedDroConj φ F ρ p).toReal) (interior (reducedSimplex J)) := by
  have hsc := strictConvexOn_reducedDroSurplus hφ hF hdual hρ hlam₀ hattain
  have hdiff := differentiable_reducedDroSurplus hφ hF hdual hρ hlam₀ hattain
  rw [← range_gradient_reducedDroSurplus_eq_interior hφ hF hdual hρ hlam₀ hattain]
  exact hsc.contDiffOn_one_fenchelConjugate_toReal hdiff

end ConjugateProperties

/-! ### Section 4: Robust Fenchel Equivalence & Joint Demand Inversion Program (Theorem 3) -/

section RobustFenchel

/-- The joint convex optimization objective
`Ψ_{(0, v)}(λ, μ) - ⟪v, p⟫ = λ ρ + μ + λ E_F[φ*((H((0, v), ε) - μ)/λ)] - ⟪v, p⟫`
appearing in Theorem 3 (`\label{Demand_Inversion_equivalence}`). -/
def jointInversionObj {J : ℕ} (φStar : ℝ → ℝ)
    (F : Measure (EuclideanSpace ℝ (Fin (J + 1)))) (ρ : ℝ)
    (p v : EuclideanSpace ℝ (Fin J)) (lam mu : ℝ) : ℝ :=
  realDualObj φStar F ρ (embedU J v) lam mu - ⟪v, p⟫_ℝ

/-- Definitional unfolding of `jointInversionObj`. -/
theorem jointInversionObj_def {J : ℕ} (φStar : ℝ → ℝ)
    (F : Measure (EuclideanSpace ℝ (Fin (J + 1)))) (ρ : ℝ)
    (p v : EuclideanSpace ℝ (Fin J)) (lam mu : ℝ) :
    jointInversionObj φStar F ρ p v lam mu =
      realDualObj φStar F ρ (embedU J v) lam mu - ⟪v, p⟫_ℝ := by rfl

/-- Pointwise evaluation of `jointInversionObj`. -/
@[simp]
theorem jointInversionObj_apply {J : ℕ} (φStar : ℝ → ℝ)
    (F : Measure (EuclideanSpace ℝ (Fin (J + 1)))) (ρ : ℝ)
    (p v : EuclideanSpace ℝ (Fin J)) (lam mu : ℝ) :
    jointInversionObj φStar F ρ p v lam mu =
      realDualObj φStar F ρ (embedU J v) lam mu - ⟪v, p⟫_ℝ := by rfl

/-- **Theorem 3 `(i) ↔ (ii)` (`\label{Robust_Fenchel}`, `\label{Fenchel1}`)**: for any interior
choice probability vector `p ∈ interior (reducedSimplex J)`, the gradient optimality conditions
`∇ W^{DRO}(0, v) = p` and `∇ (W^{DRO})*(p) = v` are equivalent. -/
theorem fenchel_gradient_inversion_iff {J : ℕ} {φ : ℝ → EReal} {φStar : ℝ → ℝ}
    {F : Measure (EuclideanSpace ℝ (Fin (J + 1)))} (hφ : IsPhiDivGen φ) (hF : IsRumNominal F)
    (hdual : IsSmoothDualPhiGen φ φStar) {ρ lam₀ : ℝ} (hρ : 0 ≤ ρ) (hlam₀ : 0 ≤ lam₀)
    (hattain : ∀ v : EuclideanSpace ℝ (Fin J), ∃ lamStar muStar : ℝ, lam₀ < lamStar ∧
      (∀ (l m : ℝ), lam₀ < l →
        Integrable (fun ε ↦ φStar ((surplusKernel (embedU J v) ε - m) / l)) F) ∧
      droSurplus φ F ρ (embedU J v) =
        (realDualObj φStar F ρ (embedU J v) lamStar muStar : EReal))
    {p : EuclideanSpace ℝ (Fin J)} (hp : p ∈ interior (reducedSimplex J))
    (v : EuclideanSpace ℝ (Fin J)) :
    gradient (reducedDroSurplus φ F ρ) v = p ↔
      gradient (fun q ↦ (reducedDroConj φ F ρ q).toReal) p = v := by
  have hsc := strictConvexOn_reducedDroSurplus hφ hF hdual hρ hlam₀ hattain
  have hdiff := differentiable_reducedDroSurplus hφ hF hdual hρ hlam₀ hattain
  have hp_range : p ∈ Set.range (gradient (reducedDroSurplus φ F ρ)) := by
    rwa [range_gradient_reducedDroSurplus_eq_interior hφ hF hdual hρ hlam₀ hattain]
  constructor
  · rintro rfl
    exact hsc.gradient_fenchelConjugate_gradient hdiff v
  · intro hv
    rw [← hv]
    exact hsc.gradient_gradient_fenchelConjugate hdiff hp_range

private lemma neg_reducedDroConj_le_jointInversionObj {J : ℕ} {φ : ℝ → EReal} {φStar : ℝ → ℝ}
    {F : Measure (EuclideanSpace ℝ (Fin (J + 1)))} (hφ : IsPhiDivGen φ) (hF : IsRumNominal F)
    (hdual : IsSmoothDualPhiGen φ φStar) {ρ lam₀ : ℝ} (hρ : 0 ≤ ρ) (hlam₀ : 0 ≤ lam₀)
    (hfin : ∀ v : EuclideanSpace ℝ (Fin J), droSurplus φ F ρ (embedU J v) ≠ ⊤)
    (hint : ∀ (v : EuclideanSpace ℝ (Fin J)) (l m : ℝ), lam₀ < l →
      Integrable (fun ε ↦ φStar ((surplusKernel (embedU J v) ε - m) / l)) F)
    {p : EuclideanSpace ℝ (Fin J)} (hp : p ∈ reducedSimplex J)
    (v : EuclideanSpace ℝ (Fin J)) {lam : ℝ} (hlam : lam₀ < lam) (mu : ℝ) :
    -(reducedDroConj φ F ρ p).toReal ≤ jointInversionObj φStar F ρ p v lam mu := by
  have hlam_pos : 0 < lam := lt_of_le_of_lt hlam₀ hlam
  have hb := reducedDroConj_bounds_on_reducedSimplex hφ hF ρ hfin hp
  have hbot : reducedDroConj φ F ρ p ≠ ⊥ := ne_of_gt ((EReal.bot_lt_coe _).trans_le hb.1)
  have htop : reducedDroConj φ F ρ p ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) hb.2
  have hfy := TauCeti.sub_le_fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin J)))
    (fun w ↦ (reducedDroSurplus φ F ρ w : EReal)) v p
  rw [← reducedDroConj_def, innerₗ_apply_apply, ← EReal.coe_sub,
    ← EReal.coe_toReal htop hbot, EReal.coe_le_coe_iff] at hfy
  have hweak : reducedDroSurplus φ F ρ v ≤ realDualObj φStar F ρ (embedU J v) lam mu := by
    have h1 := (droSurplus_le_dualObj hφ hF hρ (embedU J v) hlam_pos.le mu).trans_eq
      (dualObj_eq_coe_realDualObj hφ hF hdual.conj_eq ρ (embedU J v) hlam_pos mu
        (hint v lam mu hlam))
    rwa [droSurplus_embedU_eq_coe hφ hF ρ (hfin v), EReal.coe_le_coe_iff] at h1
  rw [jointInversionObj_apply]
  linarith

/-- Characterization of minimizers of the joint demand-inversion objective
`jointInversionObj φStar F ρ p` on `Set.univ ×ˢ {lam | lam₀ < lam} ×ˢ Set.univ`: a triple
`(v, lam, mu)` minimizes `jointInversionObj φStar F ρ p` if and only if
`∇ W^{DRO}(0, v) = p` and `(lam, mu)` minimizes `realDualObj φStar F ρ (embedU J v)` on
`{lam | lam₀ < lam} ×ˢ Set.univ`, in which case the objective equals `-(W^{DRO})*(p)`. -/
theorem isMinOn_jointInversionObj_iff {J : ℕ} {φ : ℝ → EReal} {φStar : ℝ → ℝ}
    {F : Measure (EuclideanSpace ℝ (Fin (J + 1)))} (hφ : IsPhiDivGen φ) (hF : IsRumNominal F)
    (hdual : IsSmoothDualPhiGen φ φStar) {ρ lam₀ : ℝ} (hρ : 0 ≤ ρ) (hlam₀ : 0 ≤ lam₀)
    (hattain : ∀ v : EuclideanSpace ℝ (Fin J), ∃ lamStar muStar : ℝ, lam₀ < lamStar ∧
      (∀ (l m : ℝ), lam₀ < l →
        Integrable (fun ε ↦ φStar ((surplusKernel (embedU J v) ε - m) / l)) F) ∧
      droSurplus φ F ρ (embedU J v) =
        (realDualObj φStar F ρ (embedU J v) lamStar muStar : EReal))
    {p : EuclideanSpace ℝ (Fin J)} (hp : p ∈ interior (reducedSimplex J))
    {v : EuclideanSpace ℝ (Fin J)} {lam mu : ℝ} (hlam : lam₀ < lam) :
    IsMinOn
        (fun x : EuclideanSpace ℝ (Fin J) × ℝ × ℝ ↦
          jointInversionObj φStar F ρ p x.1 x.2.1 x.2.2)
        ((Set.univ : Set (EuclideanSpace ℝ (Fin J))) ×ˢ
          ({ l : ℝ | lam₀ < l } ×ˢ (Set.univ : Set ℝ)))
        (v, lam, mu) ↔
      gradient (reducedDroSurplus φ F ρ) v = p ∧
        IsMinOn (fun q : ℝ × ℝ ↦ realDualObj φStar F ρ (embedU J v) q.1 q.2)
          { q : ℝ × ℝ | lam₀ < q.1 } (lam, mu) := by
  let Ω : Set (EuclideanSpace ℝ (Fin J) × ℝ × ℝ) :=
    Set.univ ×ˢ ({ l : ℝ | lam₀ < l } ×ˢ Set.univ)
  have hfin : ∀ w : EuclideanSpace ℝ (Fin J), droSurplus φ F ρ (embedU J w) ≠ ⊤ := fun w ↦ by
    obtain ⟨_, _, _, _, hatt⟩ := hattain w
    exact droSurplus_embedU_ne_top_of_attain hatt
  have hint_all : ∀ (w : EuclideanSpace ℝ (Fin J)) (l m : ℝ), lam₀ < l →
      Integrable (fun ε ↦ φStar ((surplusKernel (embedU J w) ε - m) / l)) F := fun w l m hl ↦ by
    obtain ⟨_, _, _, hw_int, _⟩ := hattain w
    exact hw_int l m hl
  have hsc := strictConvexOn_reducedDroSurplus hφ hF hdual hρ hlam₀ hattain
  have hdiff := differentiable_reducedDroSurplus hφ hF hdual hρ hlam₀ hattain
  have hp_simp : p ∈ reducedSimplex J := interior_subset hp
  have hb := reducedDroConj_bounds_on_reducedSimplex hφ hF ρ hfin hp_simp
  have hbot : reducedDroConj φ F ρ p ≠ ⊥ := ne_of_gt ((EReal.bot_lt_coe _).trans_le hb.1)
  have htop : reducedDroConj φ F ρ p ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) hb.2
  have hp_range : p ∈ Set.range (gradient (reducedDroSurplus φ F ρ)) := by
    rwa [range_gradient_reducedDroSurplus_eq_interior hφ hF hdual hρ hlam₀ hattain]
  obtain ⟨v₀, hv₀⟩ := hp_range
  obtain ⟨lam₀Star, mu₀Star, hlam₀Star, _, hatt₀⟩ := hattain v₀
  have hmem₀ : (v₀, lam₀Star, mu₀Star) ∈ Ω := ⟨trivial, hlam₀Star, trivial⟩
  have hval₀ : jointInversionObj φStar F ρ p v₀ lam₀Star mu₀Star =
      -(reducedDroConj φ F ρ p).toReal := by
    have hfy0 : reducedDroConj φ F ρ p = ((⟪v₀, p⟫_ℝ - reducedDroSurplus φ F ρ v₀ : ℝ) : EReal) :=
      (hsc.fenchelConjugate_eq_iff_gradient_eq (hdiff v₀)).2 hv₀
    have hconj_real : (reducedDroConj φ F ρ p).toReal = ⟪v₀, p⟫_ℝ - reducedDroSurplus φ F ρ v₀ := by
      rw [hfy0, EReal.toReal_coe]
    have hdual0 : realDualObj φStar F ρ (embedU J v₀) lam₀Star mu₀Star =
        reducedDroSurplus φ F ρ v₀ := by
      rw [reducedDroSurplus_apply, hatt₀, EReal.toReal_coe]
    rw [jointInversionObj_apply, hdual0, hconj_real]
    ring
  constructor
  · intro hmin
    have hle0 := hmin hmem₀
    have hge0 := neg_reducedDroConj_le_jointInversionObj hφ hF hdual hρ hlam₀ hfin hint_all
      hp_simp v hlam mu
    have heq_neg : jointInversionObj φStar F ρ p v lam mu = -(reducedDroConj φ F ρ p).toReal :=
      le_antisymm (hle0.trans_eq hval₀) hge0
    have hlam_pos : 0 < lam := lt_of_le_of_lt hlam₀ hlam
    have hweak : reducedDroSurplus φ F ρ v ≤ realDualObj φStar F ρ (embedU J v) lam mu := by
      have h1 := (droSurplus_le_dualObj hφ hF hρ (embedU J v) hlam_pos.le mu).trans_eq
        (dualObj_eq_coe_realDualObj hφ hF hdual.conj_eq ρ (embedU J v) hlam_pos mu
          (hint_all v lam mu hlam))
      rwa [droSurplus_embedU_eq_coe hφ hF ρ (hfin v), EReal.coe_le_coe_iff] at h1
    have hfy := TauCeti.sub_le_fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin J)))
      (fun w ↦ (reducedDroSurplus φ F ρ w : EReal)) v p
    rw [← reducedDroConj_def, innerₗ_apply_apply, ← EReal.coe_sub,
      ← EReal.coe_toReal htop hbot, EReal.coe_le_coe_iff] at hfy
    rw [jointInversionObj_apply] at heq_neg
    have hdual_eq : realDualObj φStar F ρ (embedU J v) lam mu = reducedDroSurplus φ F ρ v := by
      linarith
    have hfy_eq : reducedDroConj φ F ρ p =
        ((⟪v, p⟫_ℝ - reducedDroSurplus φ F ρ v : ℝ) : EReal) := by
      rw [← EReal.coe_toReal htop hbot, EReal.coe_eq_coe_iff]
      linarith
    have hgrad_v : gradient (reducedDroSurplus φ F ρ) v = p :=
      (hsc.fenchelConjugate_eq_iff_gradient_eq (hdiff v)).1 hfy_eq
    have hmin_dual : IsMinOn (fun q : ℝ × ℝ ↦ realDualObj φStar F ρ (embedU J v) q.1 q.2)
        { q : ℝ × ℝ | lam₀ < q.1 } (lam, mu) := by
      have hatt_v : droSurplus φ F ρ (embedU J v) =
          (realDualObj φStar F ρ (embedU J v) lam mu : EReal) := by
        rw [droSurplus_embedU_eq_coe hφ hF ρ (hfin v), hdual_eq]
      exact isMinOn_realDualObj_of_attain hφ hF hdual hρ hlam₀ (embedU J v) (hint_all v) hatt_v
    exact ⟨hgrad_v, hmin_dual⟩
  · rintro ⟨hgrad_v, hmin_dual⟩
    obtain ⟨lam_v, mu_v, hlam_v, _, hatt_v⟩ := hattain v
    have hmin_v := isMinOn_realDualObj_of_attain hφ hF hdual hρ hlam₀ (embedU J v)
      (hint_all v) hatt_v
    have hdual_eq : realDualObj φStar F ρ (embedU J v) lam mu = reducedDroSurplus φ F ρ v := by
      rw [isMinOn_iff] at hmin_dual hmin_v
      have h1 : realDualObj φStar F ρ (embedU J v) lam mu ≤
          realDualObj φStar F ρ (embedU J v) lam_v mu_v :=
        hmin_dual (lam_v, mu_v) hlam_v
      have h2 : realDualObj φStar F ρ (embedU J v) lam_v mu_v ≤
          realDualObj φStar F ρ (embedU J v) lam mu :=
        hmin_v (lam, mu) hlam
      have hval_v : realDualObj φStar F ρ (embedU J v) lam_v mu_v = reducedDroSurplus φ F ρ v := by
        rw [reducedDroSurplus_apply, hatt_v, EReal.toReal_coe]
      linarith
    have hfy : reducedDroConj φ F ρ p = ((⟪v, p⟫_ℝ - reducedDroSurplus φ F ρ v : ℝ) : EReal) :=
      (hsc.fenchelConjugate_eq_iff_gradient_eq (hdiff v)).2 hgrad_v
    have hconj_real : (reducedDroConj φ F ρ p).toReal = ⟪v, p⟫_ℝ - reducedDroSurplus φ F ρ v := by
      rw [hfy, EReal.toReal_coe]
    have hval_here : jointInversionObj φStar F ρ p v lam mu =
        -(reducedDroConj φ F ρ p).toReal := by
      rw [jointInversionObj_apply, hdual_eq, hconj_real]
      ring
    rintro ⟨w, l, m⟩ ⟨_, hl, _⟩
    change jointInversionObj φStar F ρ p v lam mu ≤ jointInversionObj φStar F ρ p w l m
    rw [hval_here]
    exact neg_reducedDroConj_le_jointInversionObj hφ hF hdual hρ hlam₀ hfin hint_all
      hp_simp w hl m

/-- **Theorem 3 (`(iii)` existence, uniqueness, and optimal value,
`\label{Demand_Inversion_equivalence}`)**: for any `p ∈ interior (reducedSimplex J)`, there
exists a unique minimizer `(vStar, lamStar, muStar)` of `jointInversionObj φStar F ρ p` on
`Set.univ ×ˢ {lam | lam₀ < lam} ×ˢ Set.univ`, attaining `-(reducedDroConj φ F ρ p).toReal`. -/
theorem existsUnique_minimizer_jointInversionObj {J : ℕ} {φ : ℝ → EReal} {φStar : ℝ → ℝ}
    {F : Measure (EuclideanSpace ℝ (Fin (J + 1)))} (hφ : IsPhiDivGen φ) (hF : IsRumNominal F)
    (hdual : IsSmoothDualPhiGen φ φStar) {ρ lam₀ : ℝ} (hρ : 0 ≤ ρ) (hlam₀ : 0 ≤ lam₀)
    (hattain : ∀ v : EuclideanSpace ℝ (Fin J), ∃ lamStar muStar : ℝ, lam₀ < lamStar ∧
      (∀ (l m : ℝ), lam₀ < l →
        Integrable (fun ε ↦ φStar ((surplusKernel (embedU J v) ε - m) / l)) F) ∧
      droSurplus φ F ρ (embedU J v) =
        (realDualObj φStar F ρ (embedU J v) lamStar muStar : EReal))
    {p : EuclideanSpace ℝ (Fin J)} (hp : p ∈ interior (reducedSimplex J)) :
    ∃! x : EuclideanSpace ℝ (Fin J) × ℝ × ℝ,
      x ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin J))) ×ˢ
        ({ l : ℝ | lam₀ < l } ×ˢ (Set.univ : Set ℝ)) ∧
      IsMinOn
        (fun y : EuclideanSpace ℝ (Fin J) × ℝ × ℝ ↦
          jointInversionObj φStar F ρ p y.1 y.2.1 y.2.2)
        ((Set.univ : Set (EuclideanSpace ℝ (Fin J))) ×ˢ
          ({ l : ℝ | lam₀ < l } ×ˢ (Set.univ : Set ℝ))) x ∧
      jointInversionObj φStar F ρ p x.1 x.2.1 x.2.2 = -(reducedDroConj φ F ρ p).toReal := by
  let Ω : Set (EuclideanSpace ℝ (Fin J) × ℝ × ℝ) :=
    Set.univ ×ˢ ({ l : ℝ | lam₀ < l } ×ˢ Set.univ)
  have hfin : ∀ w : EuclideanSpace ℝ (Fin J), droSurplus φ F ρ (embedU J w) ≠ ⊤ := fun w ↦ by
    obtain ⟨_, _, _, _, hatt⟩ := hattain w
    exact droSurplus_embedU_ne_top_of_attain hatt
  have hsc := strictConvexOn_reducedDroSurplus hφ hF hdual hρ hlam₀ hattain
  have hdiff := differentiable_reducedDroSurplus hφ hF hdual hρ hlam₀ hattain
  have hp_range : p ∈ Set.range (gradient (reducedDroSurplus φ F ρ)) := by
    rwa [range_gradient_reducedDroSurplus_eq_interior hφ hF hdual hρ hlam₀ hattain]
  obtain ⟨vStar, hvStar⟩ := hp_range
  obtain ⟨lamStar, muStar, hlamStar, hintStar, hattStar⟩ := hattain vStar
  have hmin_dual := isMinOn_realDualObj_of_attain hφ hF hdual hρ hlam₀ (embedU J vStar)
    hintStar hattStar
  have hmin_joint : IsMinOn
      (fun y : EuclideanSpace ℝ (Fin J) × ℝ × ℝ ↦
        jointInversionObj φStar F ρ p y.1 y.2.1 y.2.2)
      Ω (vStar, lamStar, muStar) :=
    (isMinOn_jointInversionObj_iff hφ hF hdual hρ hlam₀ hattain hp hlamStar).2
      ⟨hvStar, hmin_dual⟩
  have hval : jointInversionObj φStar F ρ p vStar lamStar muStar =
      -(reducedDroConj φ F ρ p).toReal := by
    have hfy : reducedDroConj φ F ρ p =
        ((⟪vStar, p⟫_ℝ - reducedDroSurplus φ F ρ vStar : ℝ) : EReal) :=
      (hsc.fenchelConjugate_eq_iff_gradient_eq (hdiff vStar)).2 hvStar
    have hconj_real : (reducedDroConj φ F ρ p).toReal =
        ⟪vStar, p⟫_ℝ - reducedDroSurplus φ F ρ vStar := by
      rw [hfy, EReal.toReal_coe]
    have hdual_val : realDualObj φStar F ρ (embedU J vStar) lamStar muStar =
        reducedDroSurplus φ F ρ vStar := by
      rw [reducedDroSurplus_apply, hattStar, EReal.toReal_coe]
    rw [jointInversionObj_apply, hdual_val, hconj_real]
    ring
  refine ⟨(vStar, lamStar, muStar), ⟨⟨trivial, hlamStar, trivial⟩, hmin_joint, hval⟩, ?_⟩
  rintro ⟨v', lam', mu'⟩ ⟨⟨_, hlam', _⟩, hmin', _⟩
  obtain ⟨hv', hmin_dual'⟩ :=
    (isMinOn_jointInversionObj_iff hφ hF hdual hρ hlam₀ hattain hp hlam').1 hmin'
  have hv_eq : v' = vStar := hsc.injective_gradient hdiff (hv'.trans hvStar.symm)
  subst hv_eq
  have hlm_eq : (lam', mu') = (lamStar, muStar) :=
    unique_minimizer_realDualObj hF hdual ρ (embedU J v') hlam₀ hintStar hlam' hlamStar
      hmin_dual' hmin_dual
  cases hlm_eq
  rfl

/-- **Theorem 3 (`\label{Robust_Fenchel}`, `\label{Fenchel1}`,
`\label{Demand_Inversion_equivalence}`)**: complete three-way equivalence for nonparametric
demand inversion at an interior choice probability vector `p ∈ interior (reducedSimplex J)`:
1. `(i) ↔ (ii)`: `gradient (reducedDroSurplus φ F ρ) v = p` if and only if
   `gradient (fun q ↦ (reducedDroConj φ F ρ q).toReal) p = v`.
2. `(iii)`: there exists a unique minimizer `(vStar, lamStar, muStar)` of
   `jointInversionObj φStar F ρ p` on `Set.univ ×ˢ {lam | lam₀ < lam} ×ˢ Set.univ`, attaining
   `-(reducedDroConj φ F ρ p).toReal`, with
   `vStar = gradient (fun q ↦ (reducedDroConj φ F ρ q).toReal) p` and
   `gradient (reducedDroSurplus φ F ρ) vStar = p`. -/
theorem robust_fenchel_equivalence {J : ℕ} {φ : ℝ → EReal} {φStar : ℝ → ℝ}
    {F : Measure (EuclideanSpace ℝ (Fin (J + 1)))} (hφ : IsPhiDivGen φ) (hF : IsRumNominal F)
    (hdual : IsSmoothDualPhiGen φ φStar) {ρ lam₀ : ℝ} (hρ : 0 ≤ ρ) (hlam₀ : 0 ≤ lam₀)
    (hattain : ∀ v : EuclideanSpace ℝ (Fin J), ∃ lamStar muStar : ℝ, lam₀ < lamStar ∧
      (∀ (l m : ℝ), lam₀ < l →
        Integrable (fun ε ↦ φStar ((surplusKernel (embedU J v) ε - m) / l)) F) ∧
      droSurplus φ F ρ (embedU J v) =
        (realDualObj φStar F ρ (embedU J v) lamStar muStar : EReal))
    {p : EuclideanSpace ℝ (Fin J)} (hp : p ∈ interior (reducedSimplex J)) :
    (∀ v : EuclideanSpace ℝ (Fin J),
      gradient (reducedDroSurplus φ F ρ) v = p ↔
        gradient (fun q ↦ (reducedDroConj φ F ρ q).toReal) p = v) ∧
    (∃! x : EuclideanSpace ℝ (Fin J) × ℝ × ℝ,
      x ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin J))) ×ˢ
        ({ l : ℝ | lam₀ < l } ×ˢ (Set.univ : Set ℝ)) ∧
      IsMinOn
        (fun y : EuclideanSpace ℝ (Fin J) × ℝ × ℝ ↦
          jointInversionObj φStar F ρ p y.1 y.2.1 y.2.2)
        ((Set.univ : Set (EuclideanSpace ℝ (Fin J))) ×ˢ
          ({ l : ℝ | lam₀ < l } ×ˢ (Set.univ : Set ℝ))) x ∧
      jointInversionObj φStar F ρ p x.1 x.2.1 x.2.2 = -(reducedDroConj φ F ρ p).toReal ∧
      gradient (reducedDroSurplus φ F ρ) x.1 = p ∧
      gradient (fun q ↦ (reducedDroConj φ F ρ q).toReal) p = x.1) := by
  refine ⟨fun v ↦ fenchel_gradient_inversion_iff hφ hF hdual hρ hlam₀ hattain hp v, ?_⟩
  obtain ⟨x, ⟨hx_mem, hx_min, hx_val⟩, hx_uniq⟩ :=
    existsUnique_minimizer_jointInversionObj hφ hF hdual hρ hlam₀ hattain hp
  have hx_grad :=
    ((isMinOn_jointInversionObj_iff hφ hF hdual hρ hlam₀ hattain hp hx_mem.2.1).1 hx_min).1
  have hx_inv :=
    (fenchel_gradient_inversion_iff hφ hF hdual hρ hlam₀ hattain hp x.1).1 hx_grad
  refine ⟨x, ⟨hx_mem, hx_min, hx_val, hx_grad, hx_inv⟩, ?_⟩
  rintro y ⟨hy_mem, hy_min, hy_val, _, _⟩
  exact hx_uniq y ⟨hy_mem, hy_min, hy_val⟩

end RobustFenchel

end Papers.arxiv_2303_05888

end

end
