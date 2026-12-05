module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianjiao Li, Guanghui Lan, "A simple
   uniformly optimal method without line search for convex optimization", arXiv:2310.10082,
   https://arxiv.org/abs/2310.10082, DOI: https://doi.org/10.1007/s10107-025-02250-z. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.VariationalAnalysis.InfimalConvolution

import PaperLib.Optimization.VariationalAnalysis.ProximalCalculus

/-!
# Foundations for the Auto-Conditioned Fast Gradient Method (AC-FGM)

Core mathematical objects, proximal subproblem analysis, trajectory predicate and unique existence,
averaged output iterates, local smoothness estimator, and Hilbert-space identities for AC-FGM
(`arXiv:2310.10082`, source `arxiv_20240816.tex`).

## Main declarations

- **Composite objective & subgradient oracle**: `acfgmCompositeObj`,
  `convexOn_acfgmCompositeObj`, `IsSubgradOn`,
  `isSubgradOn_iff_mem_subdifferential_add_charIndicator`,
  `isSubgradOn_univ_iff_mem_subdifferential`.
- **Composite proximal subproblem**: `acfgmProxObj`, `isMinOn_acfgmProxObj_iff`,
  `eq_of_isMinOn_acfgmProxObj`, `existsUnique_isMinOn_acfgmProxObj`, `acfgmProxStep`,
  `acfgmProxStep_univ_zero`.
- **Trajectory predicate, existence & averaged iterate**: `IsACFGMSeq`,
  `existsUnique_isACFGMSeq`, `IsACFGMSeq.y_mem`, `IsACFGMSeq.x_mem`,
  `IsACFGMSeq.isBounded_y_and_x_of_isBounded_z`, `acfgmAvgIterate`,
  `acfgmAvgWeight_sum`, `acfgmAvgIterate_mem`, `acfgmAvgIterate_jensen`.
- **Local smoothness & Hilbert identities**: `smoothLocalLip`, `two_mul_inner_sub_sub`,
  `norm_affineComb_sq`, `norm_z_sub_sq_eq_y`, `acfgm_step_ineq`,
  `acfgm_step_ineq_ge_three`, `acfgm_step_ineq_two`, `acfgm_convex_h_step`.

## Source correspondence

Read against `arxiv_20240816.tex` (`arXiv:2310.10082`):
- `\eqref{main_prob}`: `acfgmCompositeObj`, `convexOn_acfgmCompositeObj`, `IsSubgradOn`,
  `isSubgradOn_iff_mem_subdifferential_add_charIndicator`,
  `isSubgradOn_univ_iff_mem_subdifferential`.
- `\eqref{prox-mapping}`, `\eqref{eq1}`: `acfgmProxObj`, `isMinOn_acfgmProxObj_iff`,
  `eq_of_isMinOn_acfgmProxObj`, `existsUnique_isMinOn_acfgmProxObj`, `acfgmProxStep`,
  `acfgmProxStep_univ_zero`.
- Algorithm 1 (`\label{alg1}`, `\eqref{prox-mapping}`–`\eqref{output_series_2}`): `IsACFGMSeq`,
  `existsUnique_isACFGMSeq`.
- `\eqref{def_bar_x_k}`: `acfgmAvgIterate`, `acfgmAvgWeight_sum`, `acfgmAvgIterate_mem`,
  `acfgmAvgIterate_jensen`.
- `\eqref{def_L_1}`, `\eqref{def_L_t}`: `smoothLocalLip`,
  `norm_grad_sub_le_smoothLocalLip_one`, `smoothLocalLip_le_of_cocoercive`.
- `\eqref{eq5}`, `\eqref{eq6}`, `\eqref{eq6_prime}`, `\eqref{eq9_2}`, `\eqref{label_convex_h}`:
  `two_mul_inner_sub_sub`, `norm_affineComb_sq`, `norm_z_sub_sq_eq_y`, `acfgm_step_ineq`,
  `acfgm_step_ineq_ge_three`, `acfgm_step_ineq_two`, `acfgm_convex_h_step`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace

namespace Papers.arxiv_2310_10082

/-! ### Composite objective and first-order subgradient oracle -/

section CompositeObj

variable {H : Type*}

/-- The composite objective function $\Psi(x) := f(x) + h(x)$ of a convex composite optimization
problem. -/
def acfgmCompositeObj (f h : H → ℝ) (x : H) : ℝ := f x + h x
/-- Definitional unfolding of `acfgmCompositeObj`. -/
theorem acfgmCompositeObj_def (f h : H → ℝ) : acfgmCompositeObj f h = fun x ↦ f x + h x := rfl
@[simp, grind =]
theorem acfgmCompositeObj_apply (f h : H → ℝ) (x : H) : acfgmCompositeObj f h x = f x + h x := rfl
/-- If `f` and `h` are convex on `X`, then `acfgmCompositeObj f h` is convex on `X`. -/
theorem convexOn_acfgmCompositeObj [AddCommMonoid H] [Module ℝ H] {X : Set H} {f h : H → ℝ}
    (hf : ConvexOn ℝ X f) (hh : ConvexOn ℝ X h) : ConvexOn ℝ X (acfgmCompositeObj f h) :=
  hf.add hh
end CompositeObj

section SubgradOracle
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
/-- First-order subgradient oracle predicate on `X : Set H`: for every `x, y ∈ X`, the vector
`g x` satisfies `f x + ⟪g x, y - x⟫_ℝ ≤ f y`. -/
def IsSubgradOn (f : H → ℝ) (g : H → H) (X : Set H) : Prop :=
  ∀ x ∈ X, ∀ y ∈ X, f x + ⟪g x, y - x⟫_ℝ ≤ f y
/-- Definitional unfolding of `IsSubgradOn`. -/
theorem isSubgradOn_def (f : H → ℝ) (g : H → H) (X : Set H) :
    IsSubgradOn f g X = ∀ x ∈ X, ∀ y ∈ X, f x + ⟪g x, y - x⟫_ℝ ≤ f y := rfl
@[simp, grind =]
theorem isSubgradOn_iff {f : H → ℝ} {g : H → H} {X : Set H} :
    IsSubgradOn f g X ↔ ∀ x ∈ X, ∀ y ∈ X, f x + ⟪g x, y - x⟫_ℝ ≤ f y := Iff.rfl
/-- Applying the subgradient inequality at a pair of points `x, y ∈ X`. -/
theorem IsSubgradOn.apply_le {f : H → ℝ} {g : H → H} {X : Set H}
    (hg : IsSubgradOn f g X) {x y : H} (hx : x ∈ X) (hy : y ∈ X) :
    f x + ⟪g x, y - x⟫_ℝ ≤ f y := hg x hx y hy
/-- Nonnegativity of the first-order Bregman residual `f y - f x - ⟪g x, y - x⟫_ℝ` on `X`. -/
theorem IsSubgradOn.bregmanRes_nonneg {f : H → ℝ} {g : H → H} {X : Set H}
    (hg : IsSubgradOn f g X) {x y : H} (hx : x ∈ X) (hy : y ∈ X) :
    0 ≤ f y - f x - ⟪g x, y - x⟫_ℝ := by linarith [hg.apply_le hx hy]
/-- When `g x = g y` at two points `x, y ∈ X` of a subgradient oracle, the Bregman residual
`f y - f x - ⟪g x, y - x⟫_ℝ` vanishes. -/
theorem IsSubgradOn.bregmanRes_eq_zero_of_grad_eq {f : H → ℝ} {g : H → H} {X : Set H}
    (hg : IsSubgradOn f g X) {x y : H} (hx : x ∈ X) (hy : y ∈ X) (hEq : g x = g y) :
    f y - f x - ⟪g x, y - x⟫_ℝ = 0 := by
  have h1 := hg.apply_le hx hy; have h2 := hg.apply_le hy hx
  rw [← hEq, show x - y = -(y - x) by abel, inner_neg_right] at h2; linarith
/-- Any function on a convex set `X` admitting a subgradient oracle on `X` is convex on `X`. -/
theorem IsSubgradOn.convexOn {f : H → ℝ} {g : H → H} {X : Set H}
    (hg : IsSubgradOn f g X) (hX : Convex ℝ X) : ConvexOn ℝ X f := by
  refine ⟨hX, fun x hx y hy a b ha hb hab ↦ ?_⟩
  set w : H := a • x + b • y; have hw : w ∈ X := hX hx hy ha hb hab
  have hlin : a * ⟪g w, x - w⟫_ℝ + b * ⟪g w, y - w⟫_ℝ = 0 := by
    rw [← real_inner_smul_right, ← real_inner_smul_right, ← inner_add_right,
      show a • (x - w) + b • (y - w) = 0 by
        calc a • (x - w) + b • (y - w) = (a • x + b • y) - (a + b) • w := by
              rw [smul_sub, smul_sub, add_smul]; abel
          _ = 0 := by rw [hab, one_smul, sub_self],
      inner_zero_right]
  have hcomb := add_le_add (mul_le_mul_of_nonneg_left (hg.apply_le hw hx) ha)
    (mul_le_mul_of_nonneg_left (hg.apply_le hw hy) hb)
  have hlhs : a * (f w + ⟪g w, x - w⟫_ℝ) + b * (f w + ⟪g w, y - w⟫_ℝ) = f w := by
    linear_combination f w * hab + hlin
  simpa only [smul_eq_mul] using hlhs ▸ hcomb
/-- Exact equivalence between `IsSubgradOn f g X` and membership of `g x` in `TauCeti`'s
subdifferential of `(f · : EReal) + δ_X` for all `x ∈ X`. -/
theorem isSubgradOn_iff_mem_subdifferential_add_charIndicator
    {f : H → ℝ} {g : H → H} {X : Set H} :
    IsSubgradOn f g X ↔
      ∀ x ∈ X, g x ∈ TauCeti.subdifferential (innerₗ H)
        (fun z ↦ (f z : EReal) + VariationalAnalysis.charIndicator X z) x := by
  constructor
  · intro hg x hx; rw [TauCeti.mem_subdifferential_iff]
    refine ⟨by simp [VariationalAnalysis.charIndicator_of_mem hx],
      by simp [VariationalAnalysis.charIndicator_of_mem hx], fun z ↦ ?_⟩
    by_cases hz : z ∈ X
    · simp only [VariationalAnalysis.charIndicator_of_mem hx,
        VariationalAnalysis.charIndicator_of_mem hz, add_zero, innerₗ_apply_apply,
        ← EReal.coe_add, EReal.coe_le_coe_iff]
      rw [real_inner_comm]; exact hg.apply_le hx hz
    · simp [VariationalAnalysis.charIndicator_of_notMem hz,
        EReal.add_top_of_ne_bot (EReal.coe_ne_bot (f z))]
  · intro h x hx y hy
    have hy' := (TauCeti.mem_subdifferential_iff (innerₗ H)).mp (h x hx) |>.2.2 y
    simp only [VariationalAnalysis.charIndicator_of_mem hx,
      VariationalAnalysis.charIndicator_of_mem hy, add_zero, innerₗ_apply_apply,
      ← EReal.coe_add, EReal.coe_le_coe_iff] at hy'
    rwa [real_inner_comm] at hy'
/-- On `Set.univ`, `IsSubgradOn f g Set.univ` is equivalent to `g x ∈ ∂f(x)` for all `x : H`. -/
theorem isSubgradOn_univ_iff_mem_subdifferential {f : H → ℝ} {g : H → H} :
    IsSubgradOn f g Set.univ ↔
      ∀ x : H, g x ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (f z : EReal)) x := by
  rw [isSubgradOn_iff_mem_subdifferential_add_charIndicator]
  simp [VariationalAnalysis.charIndicator_of_mem]
end SubgradOracle

/-! ### Composite Euclidean proximal subproblem and operator -/

section ProximalSubproblem
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
/-- The objective function `z ↦ η * (⟪g, z⟫_ℝ + h z) + ‖y - z‖ ^ 2 / 2` of the composite
Euclidean proximal subproblem. -/
def acfgmProxObj (h : H → ℝ) (g : H) (η : ℝ) (y z : H) : ℝ :=
  η * (⟪g, z⟫_ℝ + h z) + ‖y - z‖ ^ 2 / 2
/-- Definitional unfolding of `acfgmProxObj`. -/
theorem acfgmProxObj_def (h : H → ℝ) (g : H) (η : ℝ) (y : H) :
    acfgmProxObj h g η y = fun z ↦ η * (⟪g, z⟫_ℝ + h z) + ‖y - z‖ ^ 2 / 2 := rfl
@[simp, grind =]
theorem acfgmProxObj_apply (h : H → ℝ) (g : H) (η : ℝ) (y z : H) :
    acfgmProxObj h g η y z = η * (⟪g, z⟫_ℝ + h z) + ‖y - z‖ ^ 2 / 2 := rfl

/-- First-order variational optimality characterization of minimizers of the composite Euclidean
proximal subproblem `acfgmProxObj h g η y` over a convex set `X`, without assuming
differentiability of `h`. -/
theorem isMinOn_acfgmProxObj_iff {X : Set H} {h : H → ℝ} {g y zStar : H} {η : ℝ}
    (hh : ConvexOn ℝ X h) (hη : 0 ≤ η) (hzStar : zStar ∈ X) :
    IsMinOn (acfgmProxObj h g η y) X zStar ↔
      ∀ z ∈ X, η * (h zStar - h z) ≤ ⟪η • g + zStar - y, z - zStar⟫_ℝ := by
  have hquad (u : H) :
      ‖y - u‖ ^ 2 - ‖y - zStar‖ ^ 2 = 2 * ⟪zStar - y, u - zStar⟫_ℝ + ‖u - zStar‖ ^ 2 := by
    rw [show y - u = (y - zStar) - (u - zStar) by abel, norm_sub_sq_real,
      show ⟪y - zStar, u - zStar⟫_ℝ = -⟪zStar - y, u - zStar⟫_ℝ by
        rw [← inner_neg_left, neg_sub]]
    linarith
  have hinner_split (u : H) :
      ⟪η • g + zStar - y, u - zStar⟫_ℝ = η * ⟪g, u - zStar⟫_ℝ + ⟪zStar - y, u - zStar⟫_ℝ := by
    rw [show η • g + zStar - y = η • g + (zStar - y) by abel, inner_add_left, real_inner_smul_left]
  constructor
  · intro hmin z hz
    have hstep (t : ℝ) (ht0 : 0 < t) (ht1 : t ≤ 1) :
        η * (h zStar - h z) ≤ ⟪η • g + zStar - y, z - zStar⟫_ℝ + (t / 2) * ‖z - zStar‖ ^ 2 := by
      set u : H := (1 - t) • zStar + t • z
      have hu_sub : u - zStar = t • (z - zStar) := by
        simp only [u, sub_smul, one_smul, smul_sub]; abel
      have hle : acfgmProxObj h g η y zStar ≤ acfgmProxObj h g η y u :=
        hmin (hh.1 hzStar hz (by linarith) ht0.le (by ring))
      simp only [acfgmProxObj_apply] at hle
      have hconv : h u ≤ (1 - t) * h zStar + t * h z := by
        simpa only [u, smul_eq_mul] using hh.2 hzStar hz (by linarith) ht0.le (by ring)
      have hq := hquad u
      rw [hu_sub, real_inner_smul_right, norm_smul, Real.norm_of_nonneg ht0.le, mul_pow] at hq
      have hgz : ⟪g, u⟫_ℝ - ⟪g, zStar⟫_ℝ = t * ⟪g, z - zStar⟫_ℝ := by
        rw [← inner_sub_right, hu_sub, real_inner_smul_right]
      have hcomb : 0 ≤ t * (η * (⟪g, z - zStar⟫_ℝ + (h z - h zStar)) +
          ⟪zStar - y, z - zStar⟫_ℝ + (t / 2) * ‖z - zStar‖ ^ 2) := by
        nlinarith [hle, hq, hgz,
          mul_le_mul_of_nonneg_left (show h u - h zStar ≤ t * (h z - h zStar) by linarith) hη]
      have hdiv := nonneg_of_mul_nonneg_right hcomb ht0
      rw [hinner_split z]; linarith
    by_contra hlt; push Not at hlt
    set δ : ℝ := η * (h zStar - h z) - ⟪η • g + zStar - y, z - zStar⟫_ℝ
    have hδ : 0 < δ := sub_pos.mpr hlt
    set t : ℝ := min 1 (δ / (‖z - zStar‖ ^ 2 + 1))
    have hbound := hstep t (lt_min zero_lt_one (div_pos hδ (by positivity))) (min_le_left _ _)
    have h1 : t * (‖z - zStar‖ ^ 2 + 1) ≤ δ := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    nlinarith [sq_nonneg ‖z - zStar‖]
  · intro hopt z hz
    simp only [Set.mem_ofPred_eq, acfgmProxObj_apply]
    have h1 := hopt z hz; rw [hinner_split z, inner_sub_right] at h1
    linarith [hquad z, sq_nonneg ‖z - zStar‖]

/-- Uniqueness of the minimizer of `acfgmProxObj h g η y` over `X` when `h` is convex on `X`
and `0 ≤ η`. -/
theorem eq_of_isMinOn_acfgmProxObj {X : Set H} {h : H → ℝ} {g y z₁ z₂ : H} {η : ℝ}
    (hh : ConvexOn ℝ X h) (hη : 0 ≤ η) (hz₁ : z₁ ∈ X) (hz₂ : z₂ ∈ X)
    (hmin₁ : IsMinOn (acfgmProxObj h g η y) X z₁)
    (hmin₂ : IsMinOn (acfgmProxObj h g η y) X z₂) : z₁ = z₂ := by
  have h1 := (isMinOn_acfgmProxObj_iff hh hη hz₁).mp hmin₁ z₂ hz₂
  have h2 := (isMinOn_acfgmProxObj_iff hh hη hz₂).mp hmin₂ z₁ hz₁
  have hsub : ⟪η • g + z₁ - y, z₂ - z₁⟫_ℝ + ⟪η • g + z₂ - y, z₁ - z₂⟫_ℝ = -‖z₁ - z₂‖ ^ 2 := by
    rw [show z₁ - z₂ = -(z₂ - z₁) by abel, inner_neg_right, ← sub_eq_add_neg, ← inner_sub_left,
      show (η • g + z₁ - y) - (η • g + z₂ - y) = -(z₂ - z₁) by abel, inner_neg_left,
      real_inner_self_eq_norm_sq, norm_neg, norm_sub_rev]
  have hnorm_eq : ‖z₁ - z₂‖ = 0 := by nlinarith [sq_nonneg ‖z₁ - z₂‖, norm_nonneg (z₁ - z₂)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm_eq)

/-- Existence and uniqueness of the minimizer of the composite Euclidean proximal subproblem
`acfgmProxObj h g η y` over a nonempty closed convex subset `X` of a Hilbert space, for any
convex function `h` that is lower semicontinuous on `X` and `0 ≤ η`. -/
theorem existsUnique_isMinOn_acfgmProxObj [CompleteSpace H]
    {X : Set H} {h : H → ℝ} {g y : H} {η : ℝ}
    (hX_closed : IsClosed X) (hX_ne : X.Nonempty) (hX_conv : Convex ℝ X)
    (hh_conv : ConvexOn ℝ X h) (hh_lsc : LowerSemicontinuousOn h X) (hη : 0 ≤ η) :
    ∃! zStar, zStar ∈ X ∧ IsMinOn (acfgmProxObj h g η y) X zStar := by
  let ψ : H → ℝ := fun z ↦ η * (⟪g, z⟫_ℝ + h z)
  let φ : H → EReal := fun z ↦ (ψ z : EReal) + VariationalAnalysis.charIndicator X z
  have hφ_proper : VariationalAnalysis.IsProperPotential φ :=
    ⟨fun z ↦ EReal.add_ne_bot_iff.mpr
      ⟨EReal.coe_ne_bot _, VariationalAnalysis.charIndicator_ne_bot X z⟩,
      let ⟨x₀, hx₀⟩ := hX_ne; ⟨x₀, by simp [φ, VariationalAnalysis.charIndicator_of_mem hx₀]⟩⟩
  have hφ_conv : Convex ℝ {q : H × ℝ | φ q.1 ≤ (q.2 : EReal)} := by
    rintro ⟨x₁, t₁⟩ h₁ ⟨x₂, t₂⟩ h₂ a b ha hb hab
    simp only [Set.mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at h₁ h₂ ⊢
    have hmem {z : H} {t : ℝ} (hz : φ z ≤ (t : EReal)) : z ∈ X ∧ ψ z ≤ t := by
      by_cases hzx : z ∈ X
      · simpa [φ, hzx, EReal.coe_le_coe_iff] using hz
      · simp only [φ, VariationalAnalysis.charIndicator_of_notMem hzx,
          EReal.add_top_of_ne_bot (EReal.coe_ne_bot _), top_le_iff] at hz
        exact (EReal.coe_ne_top t hz).elim
    obtain ⟨hx₁, ht₁⟩ := hmem h₁; obtain ⟨hx₂, ht₂⟩ := hmem h₂
    simp only [φ, VariationalAnalysis.charIndicator_of_mem (hX_conv hx₁ hx₂ ha hb hab),
      add_zero, EReal.coe_le_coe_iff]
    have hψ_le : ψ (a • x₁ + b • x₂) ≤ a * ψ x₁ + b * ψ x₂ := by
      simp only [ψ, inner_add_right, real_inner_smul_right]
      have hh_comb : h (a • x₁ + b • x₂) ≤ a * h x₁ + b * h x₂ := by
        simpa only [smul_eq_mul] using hh_conv.2 hx₁ hx₂ ha hb hab
      nlinarith [mul_le_mul_of_nonneg_left hh_comb hη]
    nlinarith [mul_le_mul_of_nonneg_left ht₁ ha, mul_le_mul_of_nonneg_left ht₂ hb]
  have hψ_lsc : LowerSemicontinuousOn ψ X :=
    (continuous_const.mul continuous_id).comp_lowerSemicontinuousOn
      (((continuous_const.inner continuous_id).continuousOn.lowerSemicontinuousOn).add hh_lsc)
      (fun _ _ hab ↦ mul_le_mul_of_nonneg_left hab hη)
  have hφ_lsc : LowerSemicontinuous φ := by
    rw [lowerSemicontinuous_iff_isClosed_preimage]; intro a
    rcases eq_or_ne a ⊤ with rfl | htop; · convert isClosed_univ using 1; ext z; simp
    rcases eq_or_ne a ⊥ with rfl | hbot
    · convert isClosed_empty using 1; ext z
      simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_empty_iff_false, iff_false, not_le]
      exact bot_lt_iff_ne_bot.mpr (hφ_proper.ne_bot z)
    · set r : ℝ := a.toReal; have ha : a = (r : EReal) := (EReal.coe_toReal htop hbot).symm
      have hpre : φ ⁻¹' Set.Iic a = X ∩ (ψ ⁻¹' Set.Iic r) := by
        ext z; simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_inter_iff, ha]
        by_cases hz : z ∈ X
        · simp [φ, hz, EReal.coe_le_coe_iff]
        · simp [φ, hz, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]
      obtain ⟨v, hv_closed, hv_eq⟩ := lowerSemicontinuousOn_iff_preimage_Iic.mp hψ_lsc r
      rw [hpre, hv_eq]; exact hX_closed.inter hv_closed
  obtain ⟨zStar, hzStar_res, _⟩ :=
    VariationalAnalysis.existsUnique_mem_moreauYosidaResolvent
      hφ_proper hφ_conv hφ_lsc zero_lt_one y
  have hzStar_mem : zStar ∈ X := by
    by_contra hnot; obtain ⟨x₀, hx₀⟩ := hX_ne
    have hle := TauCeti.apply_add_le_apply_add_of_mem_moreauYosidaResolvent
      zero_lt_one hzStar_res x₀
    simp only [φ, VariationalAnalysis.charIndicator_of_notMem hnot,
      VariationalAnalysis.charIndicator_of_mem hx₀, add_zero,
      EReal.add_top_of_ne_bot (EReal.coe_ne_bot _),
      EReal.top_add_of_ne_bot (EReal.coe_ne_bot _), top_le_iff] at hle
    rw [← EReal.coe_add] at hle; exact EReal.coe_ne_top _ hle
  have hzStar_min : IsMinOn (acfgmProxObj h g η y) X zStar := fun z hz ↦ by
    have hle := TauCeti.apply_add_le_apply_add_of_mem_moreauYosidaResolvent
      zero_lt_one hzStar_res z
    simp only [φ, ψ, VariationalAnalysis.charIndicator_of_mem hzStar_mem,
      VariationalAnalysis.charIndicator_of_mem hz, add_zero, NNReal.coe_one, mul_one,
      dist_eq_norm, ← EReal.coe_add, EReal.coe_le_coe_iff] at hle
    simpa only [Set.mem_ofPred_eq, acfgmProxObj_apply] using hle
  exact ⟨zStar, ⟨hzStar_mem, hzStar_min⟩, fun w ⟨hw_mem, hw_min⟩ ↦
    eq_of_isMinOn_acfgmProxObj hh_conv hη hw_mem hzStar_mem hw_min hzStar_min⟩

/-- Choice-based proximal step operator returning a minimizer of `acfgmProxObj h g η y` over `X`
when one exists, and returning `y` otherwise. -/
def acfgmProxStep (X : Set H) (h : H → ℝ) (g : H) (η : ℝ) (y : H) : H := by
  classical
  exact if hex : ∃ z ∈ X, IsMinOn (acfgmProxObj h g η y) X z then Classical.choose hex else y
/-- Definitional unfolding of `acfgmProxStep`. -/
theorem acfgmProxStep_def (X : Set H) (h : H → ℝ) (g : H) (η : ℝ) (y : H) :
    acfgmProxStep X h g η y =
      (by classical
        exact if hex : ∃ z ∈ X, IsMinOn (acfgmProxObj h g η y) X z then
          Classical.choose hex else y) := rfl
/-- When the proximal subproblem admits a minimizer on `X`, `acfgmProxStep` lies in `X`. -/
theorem acfgmProxStep_mem_of_exists {X : Set H} {h : H → ℝ} {g y : H} {η : ℝ}
    (hex : ∃ z ∈ X, IsMinOn (acfgmProxObj h g η y) X z) : acfgmProxStep X h g η y ∈ X := by
  classical
  rw [acfgmProxStep_def]; simp only [hex, ↓reduceDIte]; exact (Classical.choose_spec hex).1
/-- When the proximal subproblem admits a minimizer on `X`, `acfgmProxStep` minimizes
`acfgmProxObj h g η y` on `X`. -/
theorem isMinOn_acfgmProxStep_of_exists {X : Set H} {h : H → ℝ} {g y : H} {η : ℝ}
    (hex : ∃ z ∈ X, IsMinOn (acfgmProxObj h g η y) X z) :
    IsMinOn (acfgmProxObj h g η y) X (acfgmProxStep X h g η y) := by
  classical
  rw [acfgmProxStep_def]; simp only [hex, ↓reduceDIte]; exact (Classical.choose_spec hex).2
/-- On a Hilbert space with `X` nonempty, closed, convex, and `h` convex and lower semicontinuous
on `X`, `acfgmProxStep X h g η y` belongs to `X`. -/
theorem acfgmProxStep_mem [CompleteSpace H] {X : Set H} {h : H → ℝ} {g y : H} {η : ℝ}
    (hX_closed : IsClosed X) (hX_ne : X.Nonempty) (hX_conv : Convex ℝ X)
    (hh_conv : ConvexOn ℝ X h) (hh_lsc : LowerSemicontinuousOn h X) (hη : 0 ≤ η) :
    acfgmProxStep X h g η y ∈ X :=
  let ⟨z, hz, _⟩ := existsUnique_isMinOn_acfgmProxObj hX_closed hX_ne hX_conv hh_conv hh_lsc hη
  acfgmProxStep_mem_of_exists ⟨z, hz⟩
/-- On a Hilbert space with `X` nonempty, closed, convex, and `h` convex and lower semicontinuous
on `X`, `acfgmProxStep X h g η y` minimizes `acfgmProxObj h g η y` on `X`. -/
theorem isMinOn_acfgmProxStep [CompleteSpace H] {X : Set H} {h : H → ℝ} {g y : H} {η : ℝ}
    (hX_closed : IsClosed X) (hX_ne : X.Nonempty) (hX_conv : Convex ℝ X)
    (hh_conv : ConvexOn ℝ X h) (hh_lsc : LowerSemicontinuousOn h X) (hη : 0 ≤ η) :
    IsMinOn (acfgmProxObj h g η y) X (acfgmProxStep X h g η y) :=
  let ⟨z, hz, _⟩ := existsUnique_isMinOn_acfgmProxObj hX_closed hX_ne hX_conv hh_conv hh_lsc hη
  isMinOn_acfgmProxStep_of_exists ⟨z, hz⟩
/-- If `zStar ∈ X` minimizes `acfgmProxObj h g η y` on `X` with `h` convex on `X` and `0 ≤ η`,
then `acfgmProxStep X h g η y = zStar`. -/
theorem acfgmProxStep_eq_of_isMinOn {X : Set H} {h : H → ℝ} {g y zStar : H} {η : ℝ}
    (hh : ConvexOn ℝ X h) (hη : 0 ≤ η) (hzStar : zStar ∈ X)
    (hmin : IsMinOn (acfgmProxObj h g η y) X zStar) :
    acfgmProxStep X h g η y = zStar :=
  eq_of_isMinOn_acfgmProxObj hh hη (acfgmProxStep_mem_of_exists ⟨zStar, hzStar, hmin⟩) hzStar
    (isMinOn_acfgmProxStep_of_exists ⟨zStar, hzStar, hmin⟩) hmin
/-- In the unconstrained smooth case (`X = Set.univ`, `h = 0`), the proximal step reduces to the
gradient step `y - η • g`. -/
theorem acfgmProxStep_univ_zero (g y : H) (η : ℝ) :
    acfgmProxStep Set.univ (fun _ ↦ (0 : ℝ)) g η y = y - η • g := by
  have hdiff (z : H) :
      acfgmProxObj (fun _ ↦ (0 : ℝ)) g η y z -
          acfgmProxObj (fun _ ↦ (0 : ℝ)) g η y (y - η • g) = ‖y - η • g - z‖ ^ 2 / 2 := by
    simp only [acfgmProxObj_apply, add_zero]
    rw [show y - (y - η • g) = η • g by abel, show y - z = η • g + (y - η • g - z) by abel,
      norm_add_sq_real, real_inner_smul_left, inner_sub_right, inner_sub_right]
    ring
  have hmin : IsMinOn (acfgmProxObj (fun _ ↦ (0 : ℝ)) g η y) Set.univ (y - η • g) := fun z _ ↦ by
    simp only [Set.mem_ofPred_eq]; linarith [hdiff z, sq_nonneg ‖y - η • g - z‖]
  have huniq : ∀ z₁, IsMinOn (acfgmProxObj (fun _ ↦ (0 : ℝ)) g η y) Set.univ z₁ →
      z₁ = y - η • g := fun z₁ hz₁ ↦ by
    have hle : acfgmProxObj (fun _ ↦ (0 : ℝ)) g η y z₁ ≤
        acfgmProxObj (fun _ ↦ (0 : ℝ)) g η y (y - η • g) := hz₁ (Set.mem_univ _)
    have hzero : ‖y - η • g - z₁‖ = 0 := by
      nlinarith [hdiff z₁, sq_nonneg ‖y - η • g - z₁‖, norm_nonneg (y - η • g - z₁)]
    exact (sub_eq_zero.mp (norm_eq_zero.mp hzero)).symm
  exact huniq _ (isMinOn_acfgmProxStep_of_exists ⟨y - η • g, Set.mem_univ _, hmin⟩)

end ProximalSubproblem

/-! ### AC-FGM trajectory predicate (`IsACFGMSeq`) -/

section ACFGMSeq
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
/-- Trajectory predicate for the Auto-Conditioned Fast Gradient Method (AC-FGM): starting from
`z 0 ∈ X`, `y 0 = z 0`, `x 0 = z 0`, for each `t ≥ 1` the iterates satisfy the proximal update for
`z t`, `y t = (1 - β t) • y (t - 1) + β t • z t`, and
`x t = (1 + τ t)⁻¹ • (z t + τ t • x (t - 1))`. -/
def IsACFGMSeq (X : Set H) (h : H → ℝ) (g : H → H) (β η τ : ℕ → ℝ) (x y z : ℕ → H) : Prop :=
  z 0 ∈ X ∧ y 0 = z 0 ∧ x 0 = z 0 ∧
    (∀ t, 1 ≤ t → z t ∈ X ∧ IsMinOn (acfgmProxObj h (g (x (t - 1))) (η t) (y (t - 1))) X (z t)) ∧
    (∀ t, 1 ≤ t → y t = (1 - β t) • y (t - 1) + β t • z t) ∧
    (∀ t, 1 ≤ t → x t = (1 + τ t)⁻¹ • (z t + τ t • x (t - 1)))
/-- Definitional unfolding of `IsACFGMSeq`. -/
theorem isACFGMSeq_def (X : Set H) (h : H → ℝ) (g : H → H) (β η τ : ℕ → ℝ) (x y z : ℕ → H) :
    IsACFGMSeq X h g β η τ x y z =
      (z 0 ∈ X ∧ y 0 = z 0 ∧ x 0 = z 0 ∧
        (∀ t, 1 ≤ t → z t ∈ X ∧
          IsMinOn (acfgmProxObj h (g (x (t - 1))) (η t) (y (t - 1))) X (z t)) ∧
        (∀ t, 1 ≤ t → y t = (1 - β t) • y (t - 1) + β t • z t) ∧
        (∀ t, 1 ≤ t → x t = (1 + τ t)⁻¹ • (z t + τ t • x (t - 1)))) := rfl
@[simp, grind =]
theorem isACFGMSeq_iff {X : Set H} {h : H → ℝ} {g : H → H} {β η τ : ℕ → ℝ} {x y z : ℕ → H} :
    IsACFGMSeq X h g β η τ x y z ↔
      z 0 ∈ X ∧ y 0 = z 0 ∧ x 0 = z 0 ∧
        (∀ t, 1 ≤ t → z t ∈ X ∧
          IsMinOn (acfgmProxObj h (g (x (t - 1))) (η t) (y (t - 1))) X (z t)) ∧
        (∀ t, 1 ≤ t → y t = (1 - β t) • y (t - 1) + β t • z t) ∧
        (∀ t, 1 ≤ t → x t = (1 + τ t)⁻¹ • (z t + τ t • x (t - 1))) := Iff.rfl
section
variable {X : Set H} {h : H → ℝ} {g : H → H} {β η τ : ℕ → ℝ} {x y z : ℕ → H}
/-- Initial feasibility `z 0 ∈ X` of an AC-FGM trajectory. -/
theorem IsACFGMSeq.z_zero_mem (hseq : IsACFGMSeq X h g β η τ x y z) : z 0 ∈ X := hseq.1
/-- Initial equality `y 0 = z 0` of an AC-FGM trajectory. -/
theorem IsACFGMSeq.y_zero (hseq : IsACFGMSeq X h g β η τ x y z) : y 0 = z 0 := hseq.2.1
/-- Initial equality `x 0 = z 0` of an AC-FGM trajectory. -/
theorem IsACFGMSeq.x_zero (hseq : IsACFGMSeq X h g β η τ x y z) : x 0 = z 0 := hseq.2.2.1
/-- Feasibility `z t ∈ X` for `1 ≤ t`. -/
theorem IsACFGMSeq.z_mem (hseq : IsACFGMSeq X h g β η τ x y z) {t : ℕ} (ht : 1 ≤ t) : z t ∈ X :=
  (hseq.2.2.2.1 t ht).1
/-- Proximal optimality of `z t` for `1 ≤ t`. -/
theorem IsACFGMSeq.z_isMinOn (hseq : IsACFGMSeq X h g β η τ x y z) {t : ℕ} (ht : 1 ≤ t) :
    IsMinOn (acfgmProxObj h (g (x (t - 1))) (η t) (y (t - 1))) X (z t) := (hseq.2.2.2.1 t ht).2
/-- Prox-center recursion `y t = (1 - β t) • y (t - 1) + β t • z t` for `1 ≤ t`. -/
theorem IsACFGMSeq.y_step (hseq : IsACFGMSeq X h g β η τ x y z) {t : ℕ} (ht : 1 ≤ t) :
    y t = (1 - β t) • y (t - 1) + β t • z t := hseq.2.2.2.2.1 t ht
/-- Output iterate recursion `x t = (1 + τ t)⁻¹ • (z t + τ t • x (t - 1))` for `1 ≤ t`. -/
theorem IsACFGMSeq.x_step (hseq : IsACFGMSeq X h g β η τ x y z) {t : ℕ} (ht : 1 ≤ t) :
    x t = (1 + τ t)⁻¹ • (z t + τ t • x (t - 1)) := hseq.2.2.2.2.2 t ht
/-- When `β 1 = 0`, the first prox-center satisfies `y 1 = z 0`. -/
theorem IsACFGMSeq.y_one_of_beta_one_zero (hseq : IsACFGMSeq X h g β η τ x y z) (hβ1 : β 1 = 0) :
    y 1 = z 0 := by rw [hseq.y_step le_rfl, hβ1]; simp [hseq.y_zero]
/-- When `τ 1 = 0`, the first output iterate satisfies `x 1 = z 1`. -/
theorem IsACFGMSeq.x_one_of_tau_one_zero (hseq : IsACFGMSeq X h g β η τ x y z) (hτ1 : τ 1 = 0) :
    x 1 = z 1 := by rw [hseq.x_step le_rfl, hτ1]; simp
/-- Feasibility `z t ∈ X` for all `t : ℕ`. -/
theorem IsACFGMSeq.z_mem_all (hseq : IsACFGMSeq X h g β η τ x y z) (t : ℕ) : z t ∈ X := by
  cases t with
  | zero => exact hseq.z_zero_mem
  | succ k => exact hseq.z_mem (Nat.succ_le_succ k.zero_le)
/-- Feasibility `y t ∈ X` for all `t : ℕ` when `X` is convex and `β t ∈ [0, 1]` for `t ≥ 1`. -/
theorem IsACFGMSeq.y_mem (hseq : IsACFGMSeq X h g β η τ x y z) (hX : Convex ℝ X)
    (hβ : ∀ t, 1 ≤ t → 0 ≤ β t ∧ β t ≤ 1) (t : ℕ) : y t ∈ X := by
  induction t with
  | zero => rw [hseq.y_zero]; exact hseq.z_zero_mem
  | succ k ih =>
    have hk : 1 ≤ k + 1 := Nat.succ_le_succ k.zero_le; rw [hseq.y_step hk, Nat.add_sub_cancel]
    have ⟨hβ0, hβ1⟩ := hβ (k + 1) hk
    exact hX ih (hseq.z_mem hk) (sub_nonneg.mpr hβ1) hβ0 (sub_add_cancel 1 (β (k + 1)))
/-- Feasibility `x t ∈ X` for all `t : ℕ` when `X` is convex and `0 ≤ τ t` for `t ≥ 1`. -/
theorem IsACFGMSeq.x_mem (hseq : IsACFGMSeq X h g β η τ x y z) (hX : Convex ℝ X)
    (hτ : ∀ t, 1 ≤ t → 0 ≤ τ t) (t : ℕ) : x t ∈ X := by
  induction t with
  | zero => rw [hseq.x_zero]; exact hseq.z_zero_mem
  | succ k ih =>
    have hk : 1 ≤ k + 1 := Nat.succ_le_succ k.zero_le
    rw [hseq.x_step hk, Nat.add_sub_cancel, smul_add, smul_smul]
    have hτ0 : 0 ≤ τ (k + 1) := hτ (k + 1) hk; have hden : 0 < 1 + τ (k + 1) := by linarith
    refine hX (hseq.z_mem hk) ih (inv_nonneg.mpr hden.le)
      (mul_nonneg (inv_nonneg.mpr hden.le) hτ0) (by field_simp [hden.ne'])
private lemma norm_comb_sub_le {p u v : H} {a b R : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) (hu : ‖u - p‖ ≤ R) (hv : ‖v - p‖ ≤ R) :
    ‖(a • u + b • v) - p‖ ≤ R := by
  have hsplit : (a • u + b • v) - p = a • (u - p) + b • (v - p) := by
    calc (a • u + b • v) - p = (a • u + b • v) - (a + b) • p := by rw [hab, one_smul]
      _ = a • (u - p) + b • (v - p) := by rw [add_smul, smul_sub, smul_sub]; abel
  calc ‖(a • u + b • v) - p‖
      ≤ ‖a • (u - p)‖ + ‖b • (v - p)‖ := by rw [hsplit]; exact norm_add_le _ _
    _ = a * ‖u - p‖ + b * ‖v - p‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    _ ≤ a * R + b * R :=
        add_le_add (mul_le_mul_of_nonneg_left hu ha) (mul_le_mul_of_nonneg_left hv hb)
    _ = R := by rw [← add_mul, hab, one_mul]
/-- If `‖z s - p‖ ≤ R` for all `s ≤ t` and `β s ∈ [0, 1]` for `1 ≤ s ≤ t`, then `‖y t - p‖ ≤ R`. -/
theorem IsACFGMSeq.norm_y_sub_le (hseq : IsACFGMSeq X h g β η τ x y z) {p : H} {R : ℝ}
    (hβ : ∀ t, 1 ≤ t → 0 ≤ β t ∧ β t ≤ 1) (t : ℕ)
    (hR : ∀ s ≤ t, ‖z s - p‖ ≤ R) : ‖y t - p‖ ≤ R := by
  induction t with
  | zero => rw [hseq.y_zero]; exact hR 0 le_rfl
  | succ k ih =>
    have hk : 1 ≤ k + 1 := Nat.succ_le_succ (Nat.zero_le k)
    have ⟨hβ0, hβ1⟩ := hβ (k + 1) hk; rw [hseq.y_step hk, Nat.add_sub_cancel]
    exact norm_comb_sub_le (sub_nonneg.mpr hβ1) hβ0 (sub_add_cancel 1 (β (k + 1)))
      (ih (fun s hs ↦ hR s (Nat.le_succ_of_le hs))) (hR (k + 1) le_rfl)
/-- If `‖z s - p‖ ≤ R` for all `s ≤ t` and `0 ≤ τ s` for `1 ≤ s ≤ t`, then `‖x t - p‖ ≤ R`. -/
theorem IsACFGMSeq.norm_x_sub_le (hseq : IsACFGMSeq X h g β η τ x y z) {p : H} {R : ℝ}
    (hτ : ∀ t, 1 ≤ t → 0 ≤ τ t) (t : ℕ) (hR : ∀ s ≤ t, ‖z s - p‖ ≤ R) : ‖x t - p‖ ≤ R := by
  induction t with
  | zero => rw [hseq.x_zero]; exact hR 0 le_rfl
  | succ k ih =>
    have hk : 1 ≤ k + 1 := Nat.succ_le_succ (Nat.zero_le k)
    have hτ0 : 0 ≤ τ (k + 1) := hτ (k + 1) hk; have hden : 0 < 1 + τ (k + 1) := by linarith
    rw [hseq.x_step hk, Nat.add_sub_cancel, smul_add, smul_smul]
    exact norm_comb_sub_le (inv_nonneg.mpr hden.le)
      (mul_nonneg (inv_nonneg.mpr hden.le) hτ0) (by field_simp [hden.ne'])
      (hR (k + 1) le_rfl) (ih (fun s hs ↦ hR s (Nat.le_succ_of_le hs)))
/-- If the primal sequence `{z t}` is bounded and `β t ∈ [0, 1]`, `0 ≤ τ t` for all `t ≥ 1`,
then both `{y t}` and `{x t}` are bounded. -/
theorem IsACFGMSeq.isBounded_y_and_x_of_isBounded_z (hseq : IsACFGMSeq X h g β η τ x y z)
    (hβ : ∀ t, 1 ≤ t → 0 ≤ β t ∧ β t ≤ 1) (hτ : ∀ t, 1 ≤ t → 0 ≤ τ t)
    (hz : Bornology.IsBounded (Set.range z)) :
    Bornology.IsBounded (Set.range y) ∧ Bornology.IsBounded (Set.range x) := by
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hz
  have hRz : ∀ s : ℕ, ‖z s - 0‖ ≤ R := fun s ↦ by simpa only [sub_zero] using hR (z s) ⟨s, rfl⟩
  refine ⟨isBounded_iff_forall_norm_le.mpr ⟨R, ?_⟩, isBounded_iff_forall_norm_le.mpr ⟨R, ?_⟩⟩
  · rintro _ ⟨t, rfl⟩; simpa only [sub_zero] using hseq.norm_y_sub_le hβ t (fun s _ ↦ hRz s)
  · rintro _ ⟨t, rfl⟩; simpa only [sub_zero] using hseq.norm_x_sub_le hτ t (fun s _ ↦ hRz s)
end

private def acfgmIterStep (X : Set H) (h : H → ℝ) (g : H → H) (β η τ : ℕ → ℝ) (z₀ : H) :
    ℕ → H × H × H
  | 0 => (z₀, z₀, z₀)
  | t + 1 =>
      let p := acfgmIterStep X h g β η τ z₀ t
      let zNew := acfgmProxStep X h (g p.1) (η (t + 1)) p.2.1
      ( (1 + τ (t + 1))⁻¹ • (zNew + τ (t + 1) • p.1),
        (1 - β (t + 1)) • p.2.1 + β (t + 1) • zNew,
        zNew )

/-- Existence and uniqueness of the AC-FGM trajectory starting at `z₀ ∈ X` for any given parameter
sequences `β, η, τ : ℕ → ℝ` with `0 ≤ η t` for `t ≥ 1` on a Hilbert space with `X` closed and
convex and `h` convex and lower semicontinuous on `X`. -/
theorem existsUnique_isACFGMSeq [CompleteSpace H] {X : Set H} {h : H → ℝ} {g : H → H}
    {β η τ : ℕ → ℝ} {z₀ : H} (hX_closed : IsClosed X) (hX_conv : Convex ℝ X)
    (hh_conv : ConvexOn ℝ X h) (hh_lsc : LowerSemicontinuousOn h X) (hz₀ : z₀ ∈ X)
    (hη : ∀ t, 1 ≤ t → 0 ≤ η t) :
    ∃! seq : (ℕ → H) × (ℕ → H) × (ℕ → H),
      seq.2.2 0 = z₀ ∧ IsACFGMSeq X h g β η τ seq.1 seq.2.1 seq.2.2 := by
  let p := acfgmIterStep X h g β η τ z₀
  refine ⟨(fun t ↦ (p t).1, fun t ↦ (p t).2.1, fun t ↦ (p t).2.2), ⟨rfl, ?_⟩, ?_⟩
  · refine ⟨hz₀, rfl, rfl, ?_, ?_, ?_⟩
    · intro t ht
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
      simp only [p, acfgmIterStep]
      exact ⟨acfgmProxStep_mem hX_closed ⟨z₀, hz₀⟩ hX_conv hh_conv hh_lsc (hη (k + 1) ht),
        isMinOn_acfgmProxStep hX_closed ⟨z₀, hz₀⟩ hX_conv hh_conv hh_lsc (hη (k + 1) ht)⟩
    · intro t ht
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
      simp [p, acfgmIterStep]
    · intro t ht
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
      simp [p, acfgmIterStep]
  · rintro ⟨x', y', z'⟩ ⟨hz'0, hseq'⟩
    simp only at hz'0 hseq'
    have hall : ∀ t, x' t = (p t).1 ∧ y' t = (p t).2.1 ∧ z' t = (p t).2.2 := by
      intro t
      induction t with
      | zero => exact ⟨hseq'.x_zero.trans hz'0, hseq'.y_zero.trans hz'0, hz'0⟩
      | succ k ih =>
        have hk : 1 ≤ k + 1 := Nat.succ_le_succ k.zero_le
        have hz_eq : z' (k + 1) = (p (k + 1)).2.2 := by
          simp only [p, acfgmIterStep]
          have hmin' := hseq'.z_isMinOn hk
          rw [Nat.add_sub_cancel, ih.1, ih.2.1] at hmin'
          exact (acfgmProxStep_eq_of_isMinOn hh_conv (hη (k + 1) hk)
            (hseq'.z_mem hk) hmin').symm
        have hy_eq : y' (k + 1) = (p (k + 1)).2.1 := by
          rw [hseq'.y_step hk, Nat.add_sub_cancel, ih.2.1, hz_eq]; rfl
        have hx_eq : x' (k + 1) = (p (k + 1)).1 := by
          rw [hseq'.x_step hk, Nat.add_sub_cancel, ih.1, hz_eq]; rfl
        exact ⟨hx_eq, hy_eq, hz_eq⟩
    ext t <;> [exact (hall t).1; exact (hall t).2.1; exact (hall t).2.2]
end ACFGMSeq

/-! ### Averaged output iterate (`acfgmAvgIterate`) -/

section AvgIterate

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Weighted average output iterate $\bar{x}_k$ of AC-FGM formed from $x_1, \dots, x_k$ with
telescoping weights $(\tau_t + 1)\eta_{t+1} - \tau_{t+1}\eta_{t+2}$ for $1 \le t \le k - 1$ and
$(\tau_k + 1)\eta_{k+1}$ for $t = k$, normalized by $\sum_{t=2}^{k+1} \eta_t$. -/
def acfgmAvgIterate (η τ : ℕ → ℝ) (x : ℕ → H) (k : ℕ) : H :=
  (∑ t ∈ Finset.Icc 2 (k + 1), η t)⁻¹ •
    ((∑ t ∈ Finset.Icc 1 (k - 1), ((τ t + 1) * η (t + 1) - τ (t + 1) * η (t + 2)) • x t) +
      ((τ k + 1) * η (k + 1)) • x k)
/-- Definitional unfolding of `acfgmAvgIterate`. -/
theorem acfgmAvgIterate_def (η τ : ℕ → ℝ) (x : ℕ → H) (k : ℕ) :
    acfgmAvgIterate η τ x k = (∑ t ∈ Finset.Icc 2 (k + 1), η t)⁻¹ •
      ((∑ t ∈ Finset.Icc 1 (k - 1), ((τ t + 1) * η (t + 1) - τ (t + 1) * η (t + 2)) • x t) +
        ((τ k + 1) * η (k + 1)) • x k) := rfl
/-- Telescoping sum identity for the weights of `acfgmAvgIterate`. -/
theorem acfgmAvgWeight_sum {η τ : ℕ → ℝ} (hτ1 : τ 1 = 0) {k : ℕ} (hk : 1 ≤ k) :
    (∑ t ∈ Finset.Icc 1 (k - 1), ((τ t + 1) * η (t + 1) - τ (t + 1) * η (t + 2))) +
        (τ k + 1) * η (k + 1) = ∑ t ∈ Finset.Icc 2 (k + 1), η t := by
  induction k, hk using Nat.le_induction with
  | base => simp [hτ1]
  | succ m hm ih =>
    have h1 : Finset.Icc 1 m = insert m (Finset.Icc 1 (m - 1)) := by
      ext t; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have h2 : Finset.Icc 2 (m + 2) = insert (m + 2) (Finset.Icc 2 (m + 1)) := by
      ext t; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [Nat.add_sub_cancel, h1, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega),
      h2, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]; linarith

private lemma acfgmAvgWeight_props {η τ : ℕ → ℝ} (hτ1 : τ 1 = 0) {k : ℕ} (hk : 1 ≤ k)
    (hw_mid : ∀ t ∈ Finset.Icc 1 (k - 1), 0 ≤ (τ t + 1) * η (t + 1) - τ (t + 1) * η (t + 2))
    (hw_last : 0 ≤ (τ k + 1) * η (k + 1)) (hsum_pos : 0 < ∑ t ∈ Finset.Icc 2 (k + 1), η t) :
    let S := ∑ t ∈ Finset.Icc 2 (k + 1), η t
    let w : ℕ → ℝ := fun t ↦ if t = k then S⁻¹ * ((τ k + 1) * η (k + 1))
      else S⁻¹ * ((τ t + 1) * η (t + 1) - τ (t + 1) * η (t + 2))
    (∀ t ∈ Finset.Icc 1 k, 0 ≤ w t) ∧ ∑ t ∈ Finset.Icc 1 k, w t = 1 ∧
      ∀ (x : ℕ → H), (Finset.Icc 1 k).centerMass w x = acfgmAvgIterate η τ x k := by
  intro S w
  have hsplit : Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) := by
    ext t; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnotmem : k ∉ Finset.Icc 1 (k - 1) := by simp only [Finset.mem_Icc]; omega
  have hw_nonneg : ∀ t ∈ Finset.Icc 1 k, 0 ≤ w t := fun t ht ↦ by
    rw [hsplit, Finset.mem_insert] at ht
    rcases ht with rfl | ht'
    · simp only [w, ↓reduceIte]; exact mul_nonneg (inv_nonneg.mpr hsum_pos.le) hw_last
    · simp only [w, show t ≠ k from fun h ↦ hnotmem (h ▸ ht'), ↓reduceIte]
      exact mul_nonneg (inv_nonneg.mpr hsum_pos.le) (hw_mid t ht')
  have hw_sum : ∑ t ∈ Finset.Icc 1 k, w t = 1 := by
    rw [hsplit, Finset.sum_insert hnotmem, show ∑ t ∈ Finset.Icc 1 (k - 1), w t = S⁻¹ *
        ∑ t ∈ Finset.Icc 1 (k - 1), ((τ t + 1) * η (t + 1) - τ (t + 1) * η (t + 2)) by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t ht ↦ ?_
      simp only [w, show t ≠ k from fun h ↦ hnotmem (h ▸ ht), ↓reduceIte]]
    simp only [w, ↓reduceIte]; rw [← mul_add, add_comm, acfgmAvgWeight_sum hτ1 hk]
    exact inv_mul_cancel₀ hsum_pos.ne'
  refine ⟨hw_nonneg, hw_sum, fun x ↦ ?_⟩
  rw [(Finset.Icc 1 k).centerMass_eq_of_sum_1 x hw_sum, hsplit, Finset.sum_insert hnotmem,
    show ∑ t ∈ Finset.Icc 1 (k - 1), w t • x t = S⁻¹ • ∑ t ∈ Finset.Icc 1 (k - 1),
        ((τ t + 1) * η (t + 1) - τ (t + 1) * η (t + 2)) • x t by
      rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun t ht ↦ ?_
      simp only [w, show t ≠ k from fun h ↦ hnotmem (h ▸ ht), ↓reduceIte, mul_smul]]
  simp only [w, ↓reduceIte]; rw [mul_smul, add_comm, ← smul_add, acfgmAvgIterate_def]
/-- Feasibility of the averaged iterate `acfgmAvgIterate η τ x k ∈ X`. -/
theorem acfgmAvgIterate_mem {X : Set H} {η τ : ℕ → ℝ} {x : ℕ → H}
    (hX : Convex ℝ X) (hτ1 : τ 1 = 0) {k : ℕ} (hk : 1 ≤ k)
    (hx : ∀ t ∈ Finset.Icc 1 k, x t ∈ X)
    (hw_mid : ∀ t ∈ Finset.Icc 1 (k - 1), 0 ≤ (τ t + 1) * η (t + 1) - τ (t + 1) * η (t + 2))
    (hw_last : 0 ≤ (τ k + 1) * η (k + 1)) (hsum_pos : 0 < ∑ t ∈ Finset.Icc 2 (k + 1), η t) :
    acfgmAvgIterate η τ x k ∈ X := by
  obtain ⟨hw_nonneg, _, hcenter⟩ :=
    acfgmAvgWeight_props (H := H) hτ1 hk hw_mid hw_last hsum_pos
  rw [← hcenter x]; exact hX.centerMass_mem hw_nonneg (by linarith) hx
/-- Jensen's inequality for a convex function `Ψ` evaluated at `acfgmAvgIterate η τ x k`. -/
theorem acfgmAvgIterate_jensen {X : Set H} {Ψ : H → ℝ} {η τ : ℕ → ℝ} {x : ℕ → H}
    (hΨ : ConvexOn ℝ X Ψ) (hτ1 : τ 1 = 0) {k : ℕ} (hk : 1 ≤ k)
    (hx : ∀ t ∈ Finset.Icc 1 k, x t ∈ X)
    (hw_mid : ∀ t ∈ Finset.Icc 1 (k - 1), 0 ≤ (τ t + 1) * η (t + 1) - τ (t + 1) * η (t + 2))
    (hw_last : 0 ≤ (τ k + 1) * η (k + 1)) (hsum_pos : 0 < ∑ t ∈ Finset.Icc 2 (k + 1), η t) :
    Ψ (acfgmAvgIterate η τ x k) ≤ (∑ t ∈ Finset.Icc 2 (k + 1), η t)⁻¹ *
      ((∑ t ∈ Finset.Icc 1 (k - 1), ((τ t + 1) * η (t + 1) - τ (t + 1) * η (t + 2)) * Ψ (x t)) +
        ((τ k + 1) * η (k + 1)) * Ψ (x k)) := by
  obtain ⟨hw_nonneg, hw_sum, hcenter⟩ :=
    acfgmAvgWeight_props (H := H) hτ1 hk hw_mid hw_last hsum_pos
  have hj := hΨ.map_centerMass_le hw_nonneg (by linarith) hx
  rw [hcenter x, (Finset.Icc 1 k).centerMass_eq_of_sum_1 (Ψ ∘ x) hw_sum] at hj
  have hsplit : Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) := by
    ext t; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnotmem : k ∉ Finset.Icc 1 (k - 1) := by simp only [Finset.mem_Icc]; omega
  rw [hsplit, Finset.sum_insert hnotmem, show ∑ t ∈ Finset.Icc 1 (k - 1),
      (if t = k then (∑ t ∈ Finset.Icc 2 (k + 1), η t)⁻¹ * ((τ k + 1) * η (k + 1))
        else (∑ t ∈ Finset.Icc 2 (k + 1), η t)⁻¹ *
          ((τ t + 1) * η (t + 1) - τ (t + 1) * η (t + 2))) • (Ψ ∘ x) t =
      (∑ t ∈ Finset.Icc 2 (k + 1), η t)⁻¹ * ∑ t ∈ Finset.Icc 1 (k - 1),
        ((τ t + 1) * η (t + 1) - τ (t + 1) * η (t + 2)) * Ψ (x t) by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t ht ↦ ?_
    simp only [show t ≠ k from fun h ↦ hnotmem (h ▸ ht), ↓reduceIte, Function.comp_apply,
      smul_eq_mul, mul_assoc]] at hj
  simp only [↓reduceIte, Function.comp_apply, smul_eq_mul] at hj
  rw [mul_assoc, ← mul_add] at hj
  simpa only [add_comm ((τ k + 1) * η (k + 1) * Ψ (x k))] using hj

end AvgIterate

/-! ### Local smoothness estimator (`smoothLocalLip`) and Hilbert-space identities -/

section LocalSmoothnessAndIdentities

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Local smoothness estimator $L_t$ for smooth AC-FGM: for $t = 1$,
$L_1 := \|g(x_1) - g(x_0)\| / \|x_1 - x_0\|$; for $t \neq 1$, $L_t := 0$ when the Bregman
residual $r_t := f(x_{t-1}) - f(x_t) - \langle g(x_t), x_{t-1} - x_t \rangle$ vanishes, and
otherwise $L_t := \|g(x_t) - g(x_{t-1})\|^2 / (2 r_t)$. -/
def smoothLocalLip (f : H → ℝ) (g : H → H) (x : ℕ → H) (t : ℕ) : ℝ :=
  if t = 1 then ‖g (x 1) - g (x 0)‖ / ‖x 1 - x 0‖
  else if f (x (t - 1)) - f (x t) - ⟪g (x t), x (t - 1) - x t⟫_ℝ = 0 then 0
  else ‖g (x t) - g (x (t - 1))‖ ^ 2 /
    (2 * (f (x (t - 1)) - f (x t) - ⟪g (x t), x (t - 1) - x t⟫_ℝ))
/-- Definitional unfolding of `smoothLocalLip`. -/
theorem smoothLocalLip_def (f : H → ℝ) (g : H → H) (x : ℕ → H) (t : ℕ) :
    smoothLocalLip f g x t =
      if t = 1 then ‖g (x 1) - g (x 0)‖ / ‖x 1 - x 0‖
      else if f (x (t - 1)) - f (x t) - ⟪g (x t), x (t - 1) - x t⟫_ℝ = 0 then 0
      else ‖g (x t) - g (x (t - 1))‖ ^ 2 /
        (2 * (f (x (t - 1)) - f (x t) - ⟪g (x t), x (t - 1) - x t⟫_ℝ)) := rfl
@[simp]
theorem smoothLocalLip_one (f : H → ℝ) (g : H → H) (x : ℕ → H) :
    smoothLocalLip f g x 1 = ‖g (x 1) - g (x 0)‖ / ‖x 1 - x 0‖ := by simp [smoothLocalLip_def]
/-- Evaluation formula for `smoothLocalLip f g x t` when `2 ≤ t`. -/
theorem smoothLocalLip_of_two_le (f : H → ℝ) (g : H → H) (x : ℕ → H) {t : ℕ} (ht : 2 ≤ t) :
    smoothLocalLip f g x t =
      if f (x (t - 1)) - f (x t) - ⟪g (x t), x (t - 1) - x t⟫_ℝ = 0 then 0
      else ‖g (x t) - g (x (t - 1))‖ ^ 2 /
        (2 * (f (x (t - 1)) - f (x t) - ⟪g (x t), x (t - 1) - x t⟫_ℝ)) := by
  simp [smoothLocalLip_def, show t ≠ 1 by omega]
/-- Nonnegativity of `smoothLocalLip f g x t` when `g` is a subgradient oracle on `X` containing
`x t` and `x (t - 1)`. -/
theorem smoothLocalLip_nonneg {X : Set H} {f : H → ℝ} {g : H → H} {x : ℕ → H}
    (hg : IsSubgradOn f g X) {t : ℕ} (hxt : x t ∈ X) (hxt1 : x (t - 1) ∈ X) :
    0 ≤ smoothLocalLip f g x t := by
  rw [smoothLocalLip_def]
  split_ifs with h1 h0
  · exact div_nonneg (norm_nonneg _) (norm_nonneg _)
  · exact le_rfl
  · exact div_nonneg (sq_nonneg _) (mul_nonneg zero_le_two (hg.bregmanRes_nonneg hxt hxt1))
/-- First-step Lipschitz inequality `‖g (x 1) - g (x 0)‖ ≤ smoothLocalLip f g x 1 * ‖x 1 - x 0‖`
whenever `x 1 ≠ x 0`. -/
theorem norm_grad_sub_le_smoothLocalLip_one {f : H → ℝ} {g : H → H} {x : ℕ → H}
    (hne : x 1 ≠ x 0) :
    ‖g (x 1) - g (x 0)‖ ≤ smoothLocalLip f g x 1 * ‖x 1 - x 0‖ := by
  rw [smoothLocalLip_one, div_mul_cancel₀ _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne))]
/-- Upper bound `smoothLocalLip f g x t ≤ L` when `t ≥ 2` and the cocoercive lower bound
`‖g (x t) - g (x (t - 1))‖ ^ 2 ≤ 2 * L * (f (x (t - 1)) - f (x t) - ⟪g (x t), x (t - 1) - x t⟫_ℝ)`
holds for some `0 ≤ L`. -/
theorem smoothLocalLip_le_of_cocoercive {f : H → ℝ} {g : H → H} {x : ℕ → H} {L : ℝ} {t : ℕ}
    (ht : 2 ≤ t) (hL : 0 ≤ L)
    (hres_nonneg : 0 ≤ f (x (t - 1)) - f (x t) - ⟪g (x t), x (t - 1) - x t⟫_ℝ)
    (hcoc : ‖g (x t) - g (x (t - 1))‖ ^ 2 ≤
      2 * L * (f (x (t - 1)) - f (x t) - ⟪g (x t), x (t - 1) - x t⟫_ℝ)) :
    smoothLocalLip f g x t ≤ L := by
  rw [smoothLocalLip_of_two_le f g x ht]
  split_ifs with h0
  · exact hL
  · have hpos : 0 < 2 * (f (x (t - 1)) - f (x t) - ⟪g (x t), x (t - 1) - x t⟫_ℝ) :=
      mul_pos zero_lt_two (lt_of_le_of_ne hres_nonneg (Ne.symm h0))
    rw [div_le_iff₀ hpos]; linarith
/-- Three-point inner product identity in a real inner product space:
`2 * ⟪a - b, c - a⟫_ℝ = ‖b - c‖ ^ 2 - ‖a - b‖ ^ 2 - ‖a - c‖ ^ 2`. -/
theorem two_mul_inner_sub_sub (a b c : H) :
    2 * ⟪a - b, c - a⟫_ℝ = ‖b - c‖ ^ 2 - ‖a - b‖ ^ 2 - ‖a - c‖ ^ 2 := by
  rw [show b - c = (a - c) - (a - b) by abel, norm_sub_sq_real]
  rw [show ⟪a - c, a - b⟫_ℝ = -⟪a - b, c - a⟫_ℝ by
    rw [real_inner_comm, ← inner_neg_right, neg_sub]]
  linarith
/-- Affine combination norm-squared identity in a real inner product space:
`‖α • a + (1 - α) • b‖ ^ 2 = α * ‖a‖ ^ 2 + (1 - α) * ‖b‖ ^ 2 - α * (1 - α) * ‖a - b‖ ^ 2`. -/
theorem norm_affineComb_sq (α : ℝ) (a b : H) :
    ‖α • a + (1 - α) • b‖ ^ 2 =
      α * ‖a‖ ^ 2 + (1 - α) * ‖b‖ ^ 2 - α * (1 - α) * ‖a - b‖ ^ 2 := by
  rw [norm_add_sq_real, norm_smul, norm_smul, norm_sub_sq_real, real_inner_smul_left,
    real_inner_smul_right, mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  ring
/-- Prox-center norm identity: if `yCurr = (1 - β) • yPrev + β • zCurr` with `β ≠ 0`, then
`‖zCurr - z‖ ^ 2` expands in terms of `‖yCurr - z‖ ^ 2`, `‖yPrev - z‖ ^ 2`, and
`‖zCurr - yPrev‖ ^ 2`. -/
theorem norm_z_sub_sq_eq_y {yPrev yCurr zCurr z : H} {β : ℝ} (hβ : β ≠ 0)
    (hy : yCurr = (1 - β) • yPrev + β • zCurr) :
    ‖zCurr - z‖ ^ 2 =
      β⁻¹ * ‖yCurr - z‖ ^ 2 - ((1 - β) / β) * ‖yPrev - z‖ ^ 2 +
        (1 - β) * ‖zCurr - yPrev‖ ^ 2 := by
  have h1 : zCurr - z = β⁻¹ • (yCurr - z) + (1 - β⁻¹) • (yPrev - z) := by
    have hy' : β • zCurr = yCurr - (1 - β) • yPrev := by rw [hy]; abel
    have hmul : β • (zCurr - z) = (yCurr - z) + (β - 1) • (yPrev - z) := by
      rw [smul_sub, hy', sub_smul, one_smul, smul_sub, sub_smul, one_smul, sub_smul, one_smul]
      abel
    have := congrArg (fun v : H ↦ β⁻¹ • v) hmul
    simp only [smul_smul, inv_mul_cancel₀ hβ, one_smul, smul_add] at this
    convert this using 2; congr 1; field_simp [hβ]
  have hdiff : (yCurr - z) - (yPrev - z) = β • (zCurr - yPrev) := by
    rw [hy, sub_smul, one_smul, smul_sub]; abel
  rw [h1, norm_affineComb_sq, hdiff, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  field_simp [hβ]; ring
section StepInequalities
variable {X : Set H} {h : H → ℝ} {g : H → H} {β η τ : ℕ → ℝ} {x y z : ℕ → H}
/-- Core one-step proximal-variational inequality of AC-FGM for `t ≥ 2`: combines the optimality
conditions of `z t` and `z (t - 1)` with the three-point identity and prox-center norm identity. -/
theorem acfgm_step_ineq (hseq : IsACFGMSeq X h g β η τ x y z) (hh : ConvexOn ℝ X h)
    {t : ℕ} (ht : 2 ≤ t) (hηt : 0 ≤ η t) (hηprev : 0 < η (t - 1))
    (hβprev : β (t - 1) < 1) (hβt : β t ≠ 0) {zStar : H} (hzStar : zStar ∈ X) :
    η t * ⟪g (x (t - 1)), z (t - 1) - zStar⟫_ℝ + η t * (h (z (t - 1)) - h zStar) +
        (2 * β t)⁻¹ * ‖y t - zStar‖ ^ 2 +
        (η t / (2 * η (t - 1) * (1 - β (t - 1)))) *
          (‖z (t - 1) - y (t - 1)‖ ^ 2 + ‖z t - z (t - 1)‖ ^ 2) ≤
      (2 * β t)⁻¹ * ‖y (t - 1) - zStar‖ ^ 2 +
        η t * ⟪g (x (t - 1)) - g (x (t - 2)), z (t - 1) - z t⟫_ℝ -
        (1 / 2 + (1 - β t) / 2 - η t / (2 * η (t - 1) * (1 - β (t - 1)))) *
          ‖z t - y (t - 1)‖ ^ 2 := by
  have ht1 : 1 ≤ t := by omega
  have htprev : 1 ≤ t - 1 := by omega
  have hsub2 : t - 1 - 1 = t - 2 := by omega
  have hopt1 := (isMinOn_acfgmProxObj_iff hh hηt (hseq.z_mem ht1)).mp
    (hseq.z_isMinOn ht1) zStar hzStar
  have hopt2 := (isMinOn_acfgmProxObj_iff hh hηprev.le (hseq.z_mem htprev)).mp
    (hseq.z_isMinOn htprev) (z t) (hseq.z_mem ht1)
  rw [hsub2] at hopt2
  have h1mβ : 0 < 1 - β (t - 1) := sub_pos.mpr hβprev
  have hyprev : z (t - 1) - y (t - 2) = (1 - β (t - 1))⁻¹ • (z (t - 1) - y (t - 1)) := by
    have hstep := hseq.y_step htprev; rw [hsub2] at hstep
    simpa only [smul_smul, inv_mul_cancel₀ h1mβ.ne', one_smul] using
      congrArg (fun v : H ↦ (1 - β (t - 1))⁻¹ • v)
        (show (1 - β (t - 1)) • (z (t - 1) - y (t - 2)) = z (t - 1) - y (t - 1) by
          rw [hstep, smul_sub, sub_smul, one_smul]; abel)
  have hopt1' : η t * (h (z t) - h zStar) ≤
      η t * ⟪g (x (t - 1)), zStar - z t⟫_ℝ + ⟪z t - y (t - 1), zStar - z t⟫_ℝ := by
    rwa [show η t • g (x (t - 1)) + z t - y (t - 1) = η t • g (x (t - 1)) + (z t - y (t - 1))
        by abel, inner_add_left, real_inner_smul_left] at hopt1
  have hopt2' : η t * (h (z (t - 1)) - h (z t)) ≤
      η t * ⟪g (x (t - 2)), z t - z (t - 1)⟫_ℝ +
        (η t / (η (t - 1) * (1 - β (t - 1)))) * ⟪z (t - 1) - y (t - 1), z t - z (t - 1)⟫_ℝ := by
    rw [show η (t - 1) • g (x (t - 2)) + z (t - 1) - y (t - 2) =
        η (t - 1) • g (x (t - 2)) + (z (t - 1) - y (t - 2)) by abel,
      inner_add_left, real_inner_smul_left, hyprev, real_inner_smul_left] at hopt2
    have hmul := mul_le_mul_of_nonneg_left hopt2 (div_nonneg hηt hηprev.le)
    rw [mul_add, show (η t / η (t - 1)) * (η (t - 1) * (h (z (t - 1)) - h (z t))) =
        η t * (h (z (t - 1)) - h (z t)) by field_simp [hηprev.ne'],
      show (η t / η (t - 1)) * (η (t - 1) * ⟪g (x (t - 2)), z t - z (t - 1)⟫_ℝ) =
        η t * ⟪g (x (t - 2)), z t - z (t - 1)⟫_ℝ by field_simp [hηprev.ne'],
      show (η t / η (t - 1)) * ((1 - β (t - 1))⁻¹ * ⟪z (t - 1) - y (t - 1), z t - z (t - 1)⟫_ℝ) =
        (η t / (η (t - 1) * (1 - β (t - 1)))) * ⟪z (t - 1) - y (t - 1), z t - z (t - 1)⟫_ℝ
        by field_simp [hηprev.ne', h1mβ.ne']] at hmul
    exact hmul
  have hg_split :
      ⟪g (x (t - 1)), zStar - z t⟫_ℝ + ⟪g (x (t - 2)), z t - z (t - 1)⟫_ℝ =
        -⟪g (x (t - 1)), z (t - 1) - zStar⟫_ℝ +
          ⟪g (x (t - 1)) - g (x (t - 2)), z (t - 1) - z t⟫_ℝ := by
    rw [inner_sub_left, show zStar - z t = -(z (t - 1) - zStar) + (z (t - 1) - z t) by abel,
      inner_add_right, inner_neg_right,
      show z t - z (t - 1) = -(z (t - 1) - z t) by abel, inner_neg_right]; ring
  have h3pt1 := two_mul_inner_sub_sub (z t) (y (t - 1)) zStar
  have h3pt2 := two_mul_inner_sub_sub (z (t - 1)) (y (t - 1)) (z t)
  rw [norm_sub_rev (y (t - 1)) (z t), norm_sub_rev (z (t - 1)) (z t)] at h3pt2
  have hnorm_y := norm_z_sub_sq_eq_y (z := zStar) hβt (hseq.y_step ht1)
  have hsum := add_le_add hopt1' hopt2'
  have hsum_inner :
      η t * ⟪g (x (t - 1)), zStar - z t⟫_ℝ + η t * ⟪g (x (t - 2)), z t - z (t - 1)⟫_ℝ =
        -η t * ⟪g (x (t - 1)), z (t - 1) - zStar⟫_ℝ +
          η t * ⟪g (x (t - 1)) - g (x (t - 2)), z (t - 1) - z t⟫_ℝ := by
    linear_combination η t * hg_split
  have hstep_y : (2 * β t)⁻¹ * ‖y (t - 1) - zStar‖ ^ 2 - (2 * β t)⁻¹ * ‖y t - zStar‖ ^ 2 =
      1 / 2 * ‖y (t - 1) - zStar‖ ^ 2 - 1 / 2 * ‖z t - zStar‖ ^ 2 +
        (1 - β t) / 2 * ‖z t - y (t - 1)‖ ^ 2 := by rw [hnorm_y]; field_simp [hβt]; ring
  have hterm2 :
      (η t / (η (t - 1) * (1 - β (t - 1)))) * ⟪z (t - 1) - y (t - 1), z t - z (t - 1)⟫_ℝ =
        (η t / (2 * η (t - 1) * (1 - β (t - 1)))) *
          (‖z t - y (t - 1)‖ ^ 2 - ‖z (t - 1) - y (t - 1)‖ ^ 2 - ‖z t - z (t - 1)‖ ^ 2) := by
    rw [show (η t / (η (t - 1) * (1 - β (t - 1)))) =
        2 * (η t / (2 * η (t - 1) * (1 - β (t - 1)))) by field_simp [hηprev.ne', h1mβ.ne']]
    linear_combination (η t / (2 * η (t - 1) * (1 - β (t - 1)))) * h3pt2
  linarith
/-- Refined one-step inequality for `t ≥ 3` under `β (t - 1) = β t = β` and
`η t ≤ 2 * (1 - β) ^ 2 * η (t - 1)`, absorbing the quadratic remainder via
`‖z (t - 1) - y (t - 1)‖ ^ 2 + ‖z t - z (t - 1)‖ ^ 2 ≥ ‖z t - y (t - 1)‖ ^ 2 / 2`. -/
theorem acfgm_step_ineq_ge_three (hseq : IsACFGMSeq X h g β η τ x y z) (hh : ConvexOn ℝ X h)
    {t : ℕ} (ht : 3 ≤ t) {βc : ℝ} (hβ_pos : 0 < βc) (hβ_lt : βc < 1)
    (hβt : β t = βc) (hβprev : β (t - 1) = βc) (hηt : 0 ≤ η t) (hηprev : 0 < η (t - 1))
    (hη_step : η t ≤ 2 * (1 - βc) ^ 2 * η (t - 1)) {zStar : H} (hzStar : zStar ∈ X) :
    η t * ⟪g (x (t - 1)), z (t - 1) - zStar⟫_ℝ + η t * (h (z (t - 1)) - h zStar) +
        (2 * βc)⁻¹ * ‖y t - zStar‖ ^ 2 ≤
      (2 * βc)⁻¹ * ‖y (t - 1) - zStar‖ ^ 2 +
        η t * ⟪g (x (t - 1)) - g (x (t - 2)), z (t - 1) - z t⟫_ℝ -
        1 / 2 * ‖z t - y (t - 1)‖ ^ 2 := by
  have hbase := acfgm_step_ineq hseq hh (by omega) hηt hηprev (hβprev ▸ hβ_lt)
    (hβt ▸ hβ_pos.ne') hzStar
  rw [hβt, hβprev] at hbase
  have h1mβ : 0 < 1 - βc := sub_pos.mpr hβ_lt
  have htri : ‖z t - y (t - 1)‖ ^ 2 / 2 ≤
      ‖z (t - 1) - y (t - 1)‖ ^ 2 + ‖z t - z (t - 1)‖ ^ 2 := by
    have hnorm : ‖z t - y (t - 1)‖ ≤ ‖z t - z (t - 1)‖ + ‖z (t - 1) - y (t - 1)‖ := by
      rw [show z t - y (t - 1) = (z t - z (t - 1)) + (z (t - 1) - y (t - 1)) by abel]
      exact norm_add_le _ _
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) hnorm 2,
      sq_nonneg (‖z t - z (t - 1)‖ - ‖z (t - 1) - y (t - 1)‖)]
  have habsorb := mul_le_mul_of_nonneg_left htri (div_nonneg hηt (by positivity) :
    0 ≤ η t / (2 * η (t - 1) * (1 - βc)))
  have hcoef_bound : η t / (4 * η (t - 1) * (1 - βc)) ≤ (1 - βc) / 2 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith [hη_step]
  have hhalf_eq : η t / (2 * η (t - 1) * (1 - βc)) * (‖z t - y (t - 1)‖ ^ 2 / 2) =
      η t / (4 * η (t - 1) * (1 - βc)) * ‖z t - y (t - 1)‖ ^ 2 := by
    field_simp [hηprev.ne', h1mβ.ne']; ring
  have hdiff_eq : (1 / 2 + (1 - βc) / 2 - η t / (2 * η (t - 1) * (1 - βc))) *
        ‖z t - y (t - 1)‖ ^ 2 + η t / (4 * η (t - 1) * (1 - βc)) * ‖z t - y (t - 1)‖ ^ 2 =
      (1 / 2 + ((1 - βc) / 2 - η t / (4 * η (t - 1) * (1 - βc)))) * ‖z t - y (t - 1)‖ ^ 2 := by
    field_simp [hηprev.ne', h1mβ.ne']; ring
  have hrem_nonneg := mul_nonneg (sub_nonneg.mpr hcoef_bound) (sq_nonneg ‖z t - y (t - 1)‖)
  linarith
/-- One-step inequality specialized to `t = 2` under `β 1 = 0`, `τ 1 = 0`, `β 2 = βc > 0`,
and `η 2 ≤ (1 - βc) * η 1`. -/
theorem acfgm_step_ineq_two (hseq : IsACFGMSeq X h g β η τ x y z) (hh : ConvexOn ℝ X h)
    {βc : ℝ} (hβ_pos : 0 < βc) (hβ1 : β 1 = 0) (hβ2 : β 2 = βc) (hτ1 : τ 1 = 0)
    (hη1 : 0 < η 1) (hη2 : 0 ≤ η 2) (hη_step : η 2 ≤ (1 - βc) * η 1)
    {zStar : H} (hzStar : zStar ∈ X) :
    η 2 * (⟪g (x 1), x 1 - zStar⟫_ℝ + (h (z 1) - h zStar)) +
        (η 2 / (2 * η 1)) * (‖z 1 - y 1‖ ^ 2 + ‖z 2 - z 1‖ ^ 2) ≤
      (2 * βc)⁻¹ * ‖y 1 - zStar‖ ^ 2 - (2 * βc)⁻¹ * ‖y 2 - zStar‖ ^ 2 +
        η 2 * ⟪g (x 1) - g (x 0), z 1 - z 2⟫_ℝ - 1 / 2 * ‖z 2 - y 1‖ ^ 2 := by
  have hbase := acfgm_step_ineq hseq hh le_rfl hη2 hη1 (by rw [hβ1]; norm_num)
    (hβ2 ▸ hβ_pos.ne') hzStar
  simp only [Nat.reduceSub, hβ1, hβ2, sub_zero, mul_one] at hbase
  have hcoef : η 2 / (2 * η 1) ≤ (1 - βc) / 2 := by rw [div_le_iff₀ (by positivity)]; linarith
  have hrem_nonneg := mul_nonneg (sub_nonneg.mpr hcoef) (sq_nonneg ‖z 2 - y 1‖)
  rw [hseq.x_one_of_tau_one_zero hτ1] at hbase ⊢; linarith
/-- Convexity step inequality for the composite term `h` along the AC-FGM output update. -/
theorem acfgm_convex_h_step (hseq : IsACFGMSeq X h g β η τ x y z) (hh : ConvexOn ℝ X h)
    {t : ℕ} (ht : 1 ≤ t) (hτt : 0 ≤ τ t) (hη : 0 ≤ η (t + 1))
    (hxprev : x (t - 1) ∈ X) (zStar : H) :
    η (t + 1) * (τ t + 1) * (h (x t) - h zStar) ≤
      η (t + 1) * τ t * (h (x (t - 1)) - h zStar) + η (t + 1) * (h (z t) - h zStar) := by
  have hden : 0 < 1 + τ t := by linarith
  have hconv : h (x t) ≤ (1 + τ t)⁻¹ * h (z t) + ((1 + τ t)⁻¹ * τ t) * h (x (t - 1)) := by
    rw [hseq.x_step ht, smul_add, smul_smul]
    simpa only [smul_eq_mul] using hh.2 (hseq.z_mem ht) hxprev (inv_nonneg.mpr hden.le)
      (mul_nonneg (inv_nonneg.mpr hden.le) hτt) (by field_simp [hden.ne'])
  have h1 := mul_le_mul_of_nonneg_left hconv hden.le
  rw [show (1 + τ t) * ((1 + τ t)⁻¹ * h (z t) + (1 + τ t)⁻¹ * τ t * h (x (t - 1))) =
      h (z t) + τ t * h (x (t - 1)) by field_simp [hden.ne']] at h1
  have hfinal := mul_le_mul_of_nonneg_left (show (τ t + 1) * (h (x t) - h zStar) ≤
      τ t * (h (x (t - 1)) - h zStar) + (h (z t) - h zStar) by linarith) hη
  linarith
end StepInequalities
end LocalSmoothnessAndIdentities

end Papers.arxiv_2310_10082
