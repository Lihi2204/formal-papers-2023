module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luke Marris, Ian Gemp, Georgios Piliouras,
   "Equilibrium-Invariant Embedding, Metric Space, and Fundamental Set of $2\times2$ Normal-Form
   Games", arXiv:2304.09978 (v1), https://arxiv.org/abs/2304.09978. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Papers.arxiv_2304_09978.Equilibria

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Convex.StdSimplex

/-!
# Better-Response Invariance, Per-Strategy-Scale Transform, and Two-Player Metric

Section 3.2 of `arXiv:2304.09978v1` (`main.tex`):

- Definitions 5–6 (lines 465–474, 1080): `IsBestResponseInvariant`, `IsBetterResponseInvariant`,
  `IsBetterResponseInvariant.isBestResponseInvariant`, `isBetterResponseInvariant_iff_lt_and_eq`.
- `\label{thm:per_strategy_scale_transform}`: `oppScaleProd`, `totalScaleProd`,
  `perStrategyScalePayoff`, `perStrategyScaleZ`, `perStrategyScaleZOther`,
  `perStrategyScaleMarginalZ`, `perStrategyScaleDist`, `perStrategyScaleMarginals`,
  `perStrategyScaleDist_productStdSimplex`, `isEpsCE_perStrategyScale_iff`,
  `isEpsNE_perStrategyScale_iff`, `isEpsWSCE_perStrategyScale_iff`,
  `isEpsWSCE_perStrategyScale_of_nonneg`, `isEpsWSNE_perStrategyScale_iff`,
  `isCorrelatedEquilibrium_perStrategyScale_iff`, `isMixedNashEquilibrium_perStrategyScale_iff`.
- `\label{thm:per_strategy_scale_transform_cce_counterexample}`: `scaledRPSPayoff`, `rpsPayoff`,
  `scaledRPSSigma`, `scaledRPSScale`, `isEpsCCE_zero_scaledRPS`,
  `perStrategyScalePayoff_scaledRPS_eq_rps`, `not_isEpsCCE_zero_perStrategyScale_scaledRPS`.
- `\label{def:two_player_better_response_invariant_embedding}`,
  `\label{def:two_player_better_response_invariant_distance_metric}`: `twoPlayerResEmbed₁`,
  `twoPlayerResEmbed₂`, `twoPlayerResDist`, `twoPlayerResDist_triangle`,
  `twoPlayerResDist_le_sqrt_card_mul_pi` (Equations (25b) and (26) print `G_p`/`G_1` for `G_2`; we
  formalize the intended player-2 row normalization and inner product).
-/

@[expose] public section

namespace Papers.arxiv_2304_09978

section InvariancePredicates
variable {ι : Type*} [DecidableEq ι] {A : ι → Type*}

/-- Unilateral best responses coincide for all players and strategy profiles. -/
def IsBestResponseInvariant (G G' : ι → (∀ j, A j) → ℝ) : Prop :=
  ∀ p a (y : A p), GameTheory.IsBestResponse G p a y ↔ GameTheory.IsBestResponse G' p a y
@[grind =] theorem isBestResponseInvariant_iff {G G' : ι → (∀ j, A j) → ℝ} :
    IsBestResponseInvariant G G' ↔
      ∀ p a (y : A p), GameTheory.IsBestResponse G p a y ↔ GameTheory.IsBestResponse G' p a y :=
  Iff.rfl
@[refl] theorem IsBestResponseInvariant.refl (G : ι → (∀ j, A j) → ℝ) :
    IsBestResponseInvariant G G := fun _ _ _ ↦ Iff.rfl
@[symm] theorem IsBestResponseInvariant.symm {G G' : ι → (∀ j, A j) → ℝ}
    (h : IsBestResponseInvariant G G') : IsBestResponseInvariant G' G := fun p a y ↦ (h p a y).symm
theorem IsBestResponseInvariant.trans {G G' G'' : ι → (∀ j, A j) → ℝ}
    (h₁ : IsBestResponseInvariant G G') (h₂ : IsBestResponseInvariant G' G'') :
    IsBestResponseInvariant G G'' := fun p a y ↦ (h₁ p a y).trans (h₂ p a y)
/-- Best-response-invariant games have identical pure Nash equilibria. -/
theorem IsBestResponseInvariant.isNashEquilibrium_iff {G G' : ι → (∀ j, A j) → ℝ}
    (h : IsBestResponseInvariant G G') (a : ∀ j, A j) :
    GameTheory.IsNashEquilibrium G a ↔ GameTheory.IsNashEquilibrium G' a := by
  simp only [GameTheory.isNashEquilibrium_iff_forall_isBestResponse]
  exact forall_congr' fun p ↦ h p a (a p)

/-- Weak unilateral preference orders over strategy updates coincide against opponent profiles. -/
def IsBetterResponseInvariant (G G' : ι → (∀ j, A j) → ℝ) : Prop :=
  ∀ p a (x y : A p), G p (Function.update a p x) ≤ G p (Function.update a p y) ↔
    G' p (Function.update a p x) ≤ G' p (Function.update a p y)
@[grind =] theorem isBetterResponseInvariant_iff {G G' : ι → (∀ j, A j) → ℝ} :
    IsBetterResponseInvariant G G' ↔ ∀ p a (x y : A p),
      G p (Function.update a p x) ≤ G p (Function.update a p y) ↔
        G' p (Function.update a p x) ≤ G' p (Function.update a p y) := Iff.rfl
@[refl] theorem IsBetterResponseInvariant.refl (G : ι → (∀ j, A j) → ℝ) :
    IsBetterResponseInvariant G G := fun _ _ _ _ ↦ Iff.rfl
@[symm] theorem IsBetterResponseInvariant.symm {G G' : ι → (∀ j, A j) → ℝ}
    (h : IsBetterResponseInvariant G G') : IsBetterResponseInvariant G' G :=
  fun p a x y ↦ (h p a x y).symm
theorem IsBetterResponseInvariant.trans {G G' G'' : ι → (∀ j, A j) → ℝ}
    (h₁ : IsBetterResponseInvariant G G') (h₂ : IsBetterResponseInvariant G' G'') :
    IsBetterResponseInvariant G G'' := fun p a x y ↦ (h₁ p a x y).trans (h₂ p a x y)
/-- Better-response invariance preserves strict preference (`<`) and indifference (`=`). -/
theorem isBetterResponseInvariant_iff_lt_and_eq {G G' : ι → (∀ j, A j) → ℝ} :
    IsBetterResponseInvariant G G' ↔ ∀ p a (x y : A p),
      (G p (Function.update a p x) < G p (Function.update a p y) ↔
        G' p (Function.update a p x) < G' p (Function.update a p y)) ∧
      (G p (Function.update a p x) = G p (Function.update a p y) ↔
        G' p (Function.update a p x) = G' p (Function.update a p y)) := by
  refine ⟨fun h p a x y ↦ ⟨by rw [← not_le, ← not_le, h p a y x],
      by rw [le_antisymm_iff, le_antisymm_iff, h p a x y, h p a y x]⟩, fun h p a x y ↦ ?_⟩
  rw [le_iff_lt_or_eq, le_iff_lt_or_eq, (h p a x y).1, (h p a x y).2]
/-- Better-response invariance implies best-response invariance. -/
theorem IsBetterResponseInvariant.isBestResponseInvariant {G G' : ι → (∀ j, A j) → ℝ}
    (h : IsBetterResponseInvariant G G') : IsBestResponseInvariant G G' :=
  fun p a y ↦ by simp only [GameTheory.isBestResponse_iff]; exact forall_congr' fun z ↦ h p a z y
end InvariancePredicates

section PerStrategyScale
/-- Normalization constant $Z_p = \sum_{x \in \alpha} \mu(x) / s_p(x)$ on $\Delta(\alpha)$. -/
noncomputable def perStrategyScaleMarginalZ {α : Type*} [Fintype α]
    (μ : Convexity.StdSimplex ℝ α) (sp : α → ℝ) : ℝ := ∑ x : α, μ.weights x / sp x
theorem perStrategyScaleMarginalZ_def {α : Type*} [Fintype α] (μ : Convexity.StdSimplex ℝ α)
    (sp : α → ℝ) : perStrategyScaleMarginalZ μ sp = ∑ x : α, μ.weights x / sp x := rfl
/-- Positivity of `perStrategyScaleMarginalZ` for positive strategy scales. -/
theorem perStrategyScaleMarginalZ_pos {α : Type*} [Fintype α] (μ : Convexity.StdSimplex ℝ α)
    {sp : α → ℝ} (hsp : ∀ x, 0 < sp x) : 0 < perStrategyScaleMarginalZ μ sp := by
  have ⟨x₀, hx₀⟩ : ∃ x : α, μ.weights x ≠ 0 := by
    by_contra hall; push Not at hall
    linarith [μ.total_of_fintype, Finset.sum_eq_zero (s := Finset.univ) fun x _ ↦ hall x]
  exact Finset.sum_pos' (fun x _ ↦ div_nonneg (μ.weights_nonneg x) (hsp x).le)
    ⟨x₀, Finset.mem_univ x₀, div_pos (lt_of_le_of_ne (μ.weights_nonneg x₀) (Ne.symm hx₀)) (hsp x₀)⟩
/-- Single-simplex reciprocally scaled distribution $\hat{\mu}(x) = \mu(x) / (Z_p\, s_p(x))$. -/
noncomputable def perStrategyScaleMarginal {α : Type*} [Fintype α] (μ : Convexity.StdSimplex ℝ α)
    (sp : α → ℝ) (hsp : ∀ x, 0 < sp x) : Convexity.StdSimplex ℝ α where
  weights := Finsupp.equivFunOnFinite.symm fun x ↦
    μ.weights x / (perStrategyScaleMarginalZ μ sp * sp x)
  nonneg x := by
    simpa using div_nonneg (μ.weights_nonneg x)
      (mul_pos (perStrategyScaleMarginalZ_pos μ hsp) (hsp x)).le
  total := by
    classical
    rw [Finsupp.sum_fintype _ _ (by simp)]; simp only [Finsupp.equivFunOnFinite_symm_apply_apply]
    have hterm (x : α) : μ.weights x / (perStrategyScaleMarginalZ μ sp * sp x) =
        (μ.weights x / sp x) / perStrategyScaleMarginalZ μ sp := by rw [div_div, mul_comm]
    simp_rw [hterm, ← Finset.sum_div, ← perStrategyScaleMarginalZ_def]
    exact div_self (perStrategyScaleMarginalZ_pos μ hsp).ne'
/-- Reciprocally scaled marginal profile $\hat{\mu}_p(x) = \mu_p(x) / (Z_p\, s_p(x))$. -/
noncomputable def perStrategyScaleMarginals {ι : Type*} {A : ι → Type*} [∀ i, Fintype (A i)]
    (μ : ∀ i, Convexity.StdSimplex ℝ (A i)) (s : ∀ p, A p → ℝ) (hs : ∀ p x, 0 < s p x) :
    ∀ i, Convexity.StdSimplex ℝ (A i) := fun p ↦ perStrategyScaleMarginal (μ p) (s p) (hs p)
@[simp, grind =] theorem weights_perStrategyScaleMarginals_apply {ι : Type*} {A : ι → Type*}
    [∀ i, Fintype (A i)] (μ : ∀ i, Convexity.StdSimplex ℝ (A i)) (s : ∀ p, A p → ℝ)
    (hs : ∀ p x, 0 < s p x) (p : ι) (x : A p) :
    (perStrategyScaleMarginals μ s hs p).weights x =
      (μ p).weights x / (perStrategyScaleMarginalZ (μ p) (s p) * s p x) := rfl
/-- Full product $\prod_{q \in \iota} s_q(a_q)$ of per-strategy scale factors at profile $a$. -/
def totalScaleProd {ι : Type*} [Fintype ι] {A : ι → Type*} (s : ∀ p, A p → ℝ) (a : ∀ j, A j) : ℝ :=
  ∏ q : ι, s q (a q)
@[simp, grind =] theorem totalScaleProd_apply {ι : Type*} [Fintype ι] {A : ι → Type*}
    (s : ∀ p, A p → ℝ) (a : ∀ j, A j) : totalScaleProd s a = ∏ q : ι, s q (a q) := rfl
theorem totalScaleProd_pos {ι : Type*} [Fintype ι] {A : ι → Type*} {s : ∀ p, A p → ℝ}
    (hs : ∀ p x, 0 < s p x) (a : ∀ j, A j) : 0 < totalScaleProd s a :=
  Finset.prod_pos fun q _ ↦ hs q (a q)

section PayoffAndDistributions
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}

/-- Product $\prod_{q \neq p} s_q(a_q)$ of opponent per-strategy scale factors at profile $a$. -/
def oppScaleProd (s : ∀ p, A p → ℝ) (p : ι) (a : ∀ j, A j) : ℝ :=
  ∏ q ∈ Finset.univ.erase p, s q (a q)
@[simp, grind =] theorem oppScaleProd_apply (s : ∀ p, A p → ℝ) (p : ι) (a : ∀ j, A j) :
    oppScaleProd s p a = ∏ q ∈ Finset.univ.erase p, s q (a q) := rfl
theorem oppScaleProd_update_self (s : ∀ p, A p → ℝ) (p : ι) (a : ∀ j, A j) (x : A p) :
    oppScaleProd s p (Function.update a p x) = oppScaleProd s p a :=
  Finset.prod_congr rfl fun _ hq ↦ by simp [Finset.ne_of_mem_erase hq]
theorem oppScaleProd_pos {s : ∀ p, A p → ℝ} (hs : ∀ p x, 0 < s p x) (p : ι) (a : ∀ j, A j) :
    0 < oppScaleProd s p a := Finset.prod_pos fun q _ ↦ hs q (a q)
/-- Decomposition $\prod_q s_q(a_q) = s_p(a_p) \cdot \prod_{q \neq p} s_q(a_q)$. -/
theorem totalScaleProd_eq_mul_oppScaleProd (s : ∀ p, A p → ℝ) (p : ι) (a : ∀ j, A j) :
    totalScaleProd s a = s p (a p) * oppScaleProd s p a :=
  (Finset.mul_prod_erase Finset.univ (fun q ↦ s q (a q)) (Finset.mem_univ p)).symm

/-- Per-strategy-scaled payoff $\hat{G}_p(a) = (\prod_{q \neq p} s_q(a_q))\, G_p(a)$. -/
def perStrategyScalePayoff (G : ι → (∀ j, A j) → ℝ) (s : ∀ p, A p → ℝ) : ι → (∀ j, A j) → ℝ :=
  fun p a ↦ oppScaleProd s p a * G p a
@[simp, grind =] theorem perStrategyScalePayoff_apply (G : ι → (∀ j, A j) → ℝ) (s : ∀ p, A p → ℝ)
    (p : ι) (a : ∀ j, A j) : perStrategyScalePayoff G s p a = oppScaleProd s p a * G p a := rfl
@[simp] theorem perStrategyScalePayoff_one (G : ι → (∀ j, A j) → ℝ) :
    perStrategyScalePayoff G (fun _ _ ↦ 1) = G := by ext; simp
/-- Positive per-strategy payoff scaling is better-response-invariant. -/
theorem isBetterResponseInvariant_perStrategyScalePayoff (G : ι → (∀ j, A j) → ℝ)
    {s : ∀ p, A p → ℝ} (hs : ∀ p x, 0 < s p x) :
    IsBetterResponseInvariant G (perStrategyScalePayoff G s) := fun p a _ _ ↦ by
  simp only [perStrategyScalePayoff_apply, oppScaleProd_update_self]
  exact (mul_le_mul_iff_right₀ (oppScaleProd_pos hs p a)).symm
/-- Positive per-strategy payoff scaling is best-response-invariant. -/
theorem isBestResponseInvariant_perStrategyScalePayoff (G : ι → (∀ j, A j) → ℝ)
    {s : ∀ p, A p → ℝ} (hs : ∀ p x, 0 < s p x) :
    IsBestResponseInvariant G (perStrategyScalePayoff G s) :=
  (isBetterResponseInvariant_perStrategyScalePayoff G hs).isBestResponseInvariant
theorem wsceGain_perStrategyScalePayoff (G : ι → (∀ j, A j) → ℝ) (s : ∀ p, A p → ℝ) (p : ι)
    (a' a'' : A p) (a : ∀ j, A j) : wsceGain (perStrategyScalePayoff G s) p a' a'' a =
      oppScaleProd s p a * wsceGain G p a' a'' a := by
  simp only [wsceGain_apply, perStrategyScalePayoff_apply, oppScaleProd_update_self, mul_sub]
@[simp] theorem ceGain_perStrategyScalePayoff [∀ i, DecidableEq (A i)] (G : ι → (∀ j, A j) → ℝ)
    (s : ∀ p, A p → ℝ) (p : ι) (a' a'' : A p) (a : ∀ j, A j) :
    ceGain (perStrategyScalePayoff G s) p a' a'' a = oppScaleProd s p a * ceGain G p a' a'' a := by
  simp only [ceGain_apply, perStrategyScalePayoff_apply, oppScaleProd_update_self]
  split_ifs <;> ring

section FiniteActions
variable [∀ i, Fintype (A i)]

/-- Normalization constant $Z = \sum_a \sigma(a) / \prod_q s_q(a_q)$ for $\sigma$. -/
noncomputable def perStrategyScaleZ (σ : Convexity.StdSimplex ℝ (∀ j, A j))
    (s : ∀ p, A p → ℝ) : ℝ := perStrategyScaleMarginalZ σ (totalScaleProd s)
theorem perStrategyScaleZ_def (σ : Convexity.StdSimplex ℝ (∀ j, A j)) (s : ∀ p, A p → ℝ) :
    perStrategyScaleZ σ s = ∑ a : ∀ j, A j, σ.weights a / totalScaleProd s a := rfl
theorem perStrategyScaleZ_pos (σ : Convexity.StdSimplex ℝ (∀ j, A j)) {s : ∀ p, A p → ℝ}
    (hs : ∀ p x, 0 < s p x) : 0 < perStrategyScaleZ σ s :=
  perStrategyScaleMarginalZ_pos σ (totalScaleProd_pos hs)
/-- Factorization of `perStrategyScaleZ` on `GameTheory.productStdSimplex μ`. -/
theorem perStrategyScaleZ_productStdSimplex (μ : ∀ i, Convexity.StdSimplex ℝ (A i))
    (s : ∀ p, A p → ℝ) : perStrategyScaleZ (GameTheory.productStdSimplex μ) s =
      ∏ q : ι, perStrategyScaleMarginalZ (μ q) (s q) := by
  simp only [perStrategyScaleZ_def, perStrategyScaleMarginalZ_def,
    GameTheory.weights_productStdSimplex_apply, totalScaleProd_apply, ← Finset.prod_div_distrib]
  exact (Fintype.prod_sum fun q x ↦ (μ q).weights x / s q x).symm

/-- Reciprocally per-strategy-scaled joint distribution $\hat{\sigma}(a) = \sigma(a) /
(Z \prod_q s_q(a_q))$ on `Convexity.StdSimplex ℝ (∀ j, A j)`. -/
noncomputable def perStrategyScaleDist (σ : Convexity.StdSimplex ℝ (∀ j, A j))
    (s : ∀ p, A p → ℝ) (hs : ∀ p x, 0 < s p x) : Convexity.StdSimplex ℝ (∀ j, A j) :=
  perStrategyScaleMarginal σ (totalScaleProd s) (totalScaleProd_pos hs)
@[simp, grind =] theorem weights_perStrategyScaleDist_apply (σ : Convexity.StdSimplex ℝ (∀ j, A j))
    (s : ∀ p, A p → ℝ) (hs : ∀ p x, 0 < s p x) (a : ∀ j, A j) :
    (perStrategyScaleDist σ s hs).weights a =
      σ.weights a / (perStrategyScaleZ σ s * totalScaleProd s a) := rfl
@[simp] theorem perStrategyScaleDist_one (σ : Convexity.StdSimplex ℝ (∀ j, A j))
    (hs : ∀ (p : ι) (_ : A p), (0 : ℝ) < 1) : perStrategyScaleDist σ (fun _ _ ↦ 1) hs = σ := by
  ext a; simp [perStrategyScaleZ_def, σ.total_of_fintype]
/-- Reciprocal per-strategy scaling preserves product-distribution factorization. -/
@[simp] theorem perStrategyScaleDist_productStdSimplex (μ : ∀ i, Convexity.StdSimplex ℝ (A i))
    (s : ∀ p, A p → ℝ) (hs : ∀ p x, 0 < s p x) :
    perStrategyScaleDist (GameTheory.productStdSimplex μ) s hs =
      GameTheory.productStdSimplex (perStrategyScaleMarginals μ s hs) := by
  ext a; simp only [weights_perStrategyScaleDist_apply, GameTheory.weights_productStdSimplex_apply,
    weights_perStrategyScaleMarginals_apply, perStrategyScaleZ_productStdSimplex,
    totalScaleProd_apply, Finset.prod_div_distrib, Finset.prod_mul_distrib]

section DecidableActions
variable [∀ i, DecidableEq (A i)]

/-- Conditional opponent-scaled sum $Z_{-p}(a''_p) = \sum_{a : a_p = a''_p} \sigma(a) /
\prod_{q \neq p} s_q(a_q)$. -/
noncomputable def perStrategyScaleZOther (σ : Convexity.StdSimplex ℝ (∀ j, A j))
    (s : ∀ p, A p → ℝ) (p : ι) (a'' : A p) : ℝ :=
  ∑ a : (∀ j, A j) with a p = a'', σ.weights a / oppScaleProd s p a
theorem perStrategyScaleZOther_def (σ : Convexity.StdSimplex ℝ (∀ j, A j)) (s : ∀ p, A p → ℝ)
    (p : ι) (a'' : A p) : perStrategyScaleZOther σ s p a'' =
      ∑ a : (∀ j, A j) with a p = a'', σ.weights a / oppScaleProd s p a := rfl
@[simp] theorem perStrategyScaleZOther_one (σ : Convexity.StdSimplex ℝ (∀ j, A j)) (p : ι)
    (a'' : A p) : perStrategyScaleZOther σ (fun _ _ ↦ 1) p a'' = marginalWeight σ p a'' := by
  simp [perStrategyScaleZOther_def, marginalWeight_def]
theorem perStrategyScaleZOther_nonneg (σ : Convexity.StdSimplex ℝ (∀ j, A j)) {s : ∀ p, A p → ℝ}
    (hs : ∀ p x, 0 < s p x) (p : ι) (a'' : A p) : 0 ≤ perStrategyScaleZOther σ s p a'' :=
  Finset.sum_nonneg fun a _ ↦ div_nonneg (σ.weights_nonneg a) (oppScaleProd_pos hs p a).le
private lemma perStrategyScaleZOther_eq_zero_iff (σ : Convexity.StdSimplex ℝ (∀ j, A j))
    {s : ∀ p, A p → ℝ} (hs : ∀ p x, 0 < s p x) (p : ι) (a'' : A p) :
    perStrategyScaleZOther σ s p a'' = 0 ↔ marginalWeight σ p a'' = 0 := by
  rw [perStrategyScaleZOther_def, marginalWeight_def,
    Finset.sum_eq_zero_iff_of_nonneg
      (fun a _ ↦ div_nonneg (σ.weights_nonneg a) (oppScaleProd_pos hs p a).le),
    Finset.sum_eq_zero_iff_of_nonneg (fun a _ ↦ σ.weights_nonneg a)]
  exact forall₂_congr fun a _ ↦ div_eq_zero_iff.trans (or_iff_left (oppScaleProd_pos hs p a).ne')
/-- Marginal weight of `perStrategyScaleDist σ s hs` in terms of `perStrategyScaleZOther`. -/
theorem marginalWeight_perStrategyScaleDist (σ : Convexity.StdSimplex ℝ (∀ j, A j))
    (s : ∀ p, A p → ℝ) (hs : ∀ p x, 0 < s p x) (p : ι) (a'' : A p) :
    marginalWeight (perStrategyScaleDist σ s hs) p a'' =
      perStrategyScaleZOther σ s p a'' / (perStrategyScaleZ σ s * s p a'') := by
  simp only [marginalWeight_apply, weights_perStrategyScaleDist_apply, perStrategyScaleZOther_def,
    Finset.sum_div]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  rw [totalScaleProd_eq_mul_oppScaleProd s p a, (Finset.mem_filter.mp ha).2, div_div]; ring
private lemma perStrategyScaleZOther_productStdSimplex (μ : ∀ i, Convexity.StdSimplex ℝ (A i))
    (s : ∀ p, A p → ℝ) (hs : ∀ p x, 0 < s p x) (p : ι) (a'' : A p) :
    perStrategyScaleZOther (GameTheory.productStdSimplex μ) s p a'' =
      (μ p).weights a'' * ∏ q ∈ Finset.univ.erase p, perStrategyScaleMarginalZ (μ q) (s q) := by
  have hmarg := marginalWeight_perStrategyScaleDist (GameTheory.productStdSimplex μ) s hs p a''
  rw [perStrategyScaleDist_productStdSimplex, marginalWeight_productStdSimplex,
    weights_perStrategyScaleMarginals_apply, perStrategyScaleZ_productStdSimplex,
    ← Finset.mul_prod_erase Finset.univ (fun q ↦ perStrategyScaleMarginalZ (μ q) (s q))
      (Finset.mem_univ p)] at hmarg
  have hZp := perStrategyScaleMarginalZ_pos (μ p) (hs p)
  have hZop : 0 < ∏ q ∈ Finset.univ.erase p, perStrategyScaleMarginalZ (μ q) (s q) :=
    Finset.prod_pos fun q _ ↦ perStrategyScaleMarginalZ_pos (μ q) (hs q)
  rw [div_eq_div_iff (mul_pos hZp (hs p a'')).ne' (mul_pos (mul_pos hZp hZop) (hs p a'')).ne']
    at hmarg
  nlinarith [hmarg, mul_pos hZp (hs p a'')]
private lemma sum_filter_perStrategyScaleDist_wsceGain (G : ι → (∀ j, A j) → ℝ)
    (σ : Convexity.StdSimplex ℝ (∀ j, A j)) (s : ∀ p, A p → ℝ) (hs : ∀ p x, 0 < s p x) (p : ι)
    (a' a'' : A p) :
    (∑ a : (∀ j, A j) with a p = a'', (perStrategyScaleDist σ s hs).weights a *
        wsceGain (perStrategyScalePayoff G s) p a' a'' a) =
      (∑ a : (∀ j, A j) with a p = a'', σ.weights a * wsceGain G p a' a'' a) /
        (perStrategyScaleZ σ s * s p a'') := by
  rw [Finset.sum_div]; refine Finset.sum_congr rfl fun a ha ↦ ?_
  have hop := (oppScaleProd_pos hs p a).ne'
  rw [weights_perStrategyScaleDist_apply, wsceGain_perStrategyScalePayoff,
    totalScaleProd_eq_mul_oppScaleProd s p a, (Finset.mem_filter.mp ha).2]; field_simp [hop]

/-- Exact $\varepsilon$-CE equivalence under positive per-strategy payoff scaling. -/
theorem isEpsCE_perStrategyScale_iff (G : ι → (∀ j, A j) → ℝ)
    (σ : Convexity.StdSimplex ℝ (∀ j, A j)) {s : ∀ p, A p → ℝ} (hs : ∀ p x, 0 < s p x)
    (ε : ∀ p, A p → ℝ) : IsEpsCE (perStrategyScalePayoff G s) (perStrategyScaleDist σ s hs)
        (fun p a'' ↦ ε p a'' / (perStrategyScaleZ σ s * s p a'')) ↔ IsEpsCE G σ ε := by
  simp only [isEpsCE_iff_filter, sum_filter_perStrategyScaleDist_wsceGain]
  exact forall₃_congr fun p _ a'' ↦ forall_congr' fun _ ↦
    div_le_div_iff_of_pos_right (mul_pos (perStrategyScaleZ_pos σ hs) (hs p a''))
/-- Exact $\varepsilon$-NE equivalence under positive per-strategy payoff scaling. -/
theorem isEpsNE_perStrategyScale_iff (G : ι → (∀ j, A j) → ℝ)
    (μ : ∀ i, Convexity.StdSimplex ℝ (A i)) {s : ∀ p, A p → ℝ} (hs : ∀ p x, 0 < s p x)
    (ε : ∀ p, A p → ℝ) : IsEpsNE (perStrategyScalePayoff G s) (perStrategyScaleMarginals μ s hs)
        (fun p a'' ↦ ε p a'' / (perStrategyScaleZ (GameTheory.productStdSimplex μ) s * s p a'')) ↔
      IsEpsNE G μ ε := by
  rw [isEpsNE_iff_isEpsCE, isEpsNE_iff_isEpsCE, ← perStrategyScaleDist_productStdSimplex]
  exact isEpsCE_perStrategyScale_iff G (GameTheory.productStdSimplex μ) hs ε
/-- Exact $\varepsilon$-WSCE equivalence under positive per-strategy scaling with marginal factor
$\sigma_p(a''_p) / Z_{-p}(a''_p)$. -/
theorem isEpsWSCE_perStrategyScale_iff (G : ι → (∀ j, A j) → ℝ)
    (σ : Convexity.StdSimplex ℝ (∀ j, A j)) {s : ∀ p, A p → ℝ} (hs : ∀ p x, 0 < s p x)
    (ε : ∀ p, A p → ℝ) : IsEpsWSCE (perStrategyScalePayoff G s) (perStrategyScaleDist σ s hs)
        (fun p a'' ↦ (marginalWeight σ p a'' / perStrategyScaleZOther σ s p a'') * ε p a'') ↔
      IsEpsWSCE G σ ε := by
  simp only [isEpsWSCE_iff, sum_filter_perStrategyScaleDist_wsceGain,
    marginalWeight_perStrategyScaleDist]
  refine forall₃_congr fun p _ a'' ↦ forall_congr' fun _ ↦ ?_
  have hden := mul_pos (perStrategyScaleZ_pos σ hs) (hs p a'')
  have hrhs : perStrategyScaleZOther σ s p a'' / (perStrategyScaleZ σ s * s p a'') *
      (marginalWeight σ p a'' / perStrategyScaleZOther σ s p a'' * ε p a'') =
      (marginalWeight σ p a'' * ε p a'') / (perStrategyScaleZ σ s * s p a'') := by
    by_cases hm : marginalWeight σ p a'' = 0
    · simp [hm, (perStrategyScaleZOther_eq_zero_iff σ hs p a'').mpr hm]
    · have hz := mt (perStrategyScaleZOther_eq_zero_iff σ hs p a'').mp hm
      field_simp [hz, hden.ne']
  rw [hrhs]; exact div_le_div_iff_of_pos_right hden
/-- Forward $\varepsilon$-WSCE bound under positive per-strategy scaling for $\varepsilon \ge 0$. -/
theorem isEpsWSCE_perStrategyScale_of_nonneg {G : ι → (∀ j, A j) → ℝ}
    {σ : Convexity.StdSimplex ℝ (∀ j, A j)} {s : ∀ p, A p → ℝ} (hs : ∀ p x, 0 < s p x)
    {ε : ∀ p, A p → ℝ} (hwsce : IsEpsWSCE G σ ε) (hε : ∀ p a'', 0 ≤ ε p a'') :
    IsEpsWSCE (perStrategyScalePayoff G s) (perStrategyScaleDist σ s hs)
      (fun p a'' ↦ ε p a'' / perStrategyScaleZOther σ s p a'') := by
  have hiff := (isEpsWSCE_perStrategyScale_iff G σ hs ε).mpr hwsce
  rw [isEpsWSCE_iff] at hiff ⊢; intro p a' a'' hne
  refine (hiff p a' a'' hne).trans (mul_le_mul_of_nonneg_left ?_
    (marginalWeight_nonneg (perStrategyScaleDist σ s hs) p a''))
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right
    (mul_le_of_le_one_left (hε p a'') (marginalWeight_le_one σ p a''))
    (perStrategyScaleZOther_nonneg σ hs p a'')
/-- Forward $\varepsilon$-WSNE bound under positive per-strategy scaling for $\varepsilon \ge 0$. -/
theorem isEpsWSNE_perStrategyScale_of_nonneg {G : ι → (∀ j, A j) → ℝ}
    {μ : ∀ i, Convexity.StdSimplex ℝ (A i)} {s : ∀ p, A p → ℝ} (hs : ∀ p x, 0 < s p x)
    {ε : ∀ p, A p → ℝ} (hwsne : IsEpsWSNE G μ ε) (hε : ∀ p a'', 0 ≤ ε p a'') :
    IsEpsWSNE (perStrategyScalePayoff G s) (perStrategyScaleMarginals μ s hs)
      (fun p a'' ↦ ε p a'' / perStrategyScaleZOther (GameTheory.productStdSimplex μ) s p a'') := by
  rw [isEpsWSNE_iff_isEpsWSCE, ← perStrategyScaleDist_productStdSimplex]
  exact isEpsWSCE_perStrategyScale_of_nonneg hs ((isEpsWSNE_iff_isEpsWSCE G μ ε).mp hwsne) hε
end DecidableActions

/-- Exact $\varepsilon$-WSNE equivalence under positive per-strategy scaling with opponent factor
$\prod_{q \neq p} Z_q$. -/
theorem isEpsWSNE_perStrategyScale_iff (G : ι → (∀ j, A j) → ℝ)
    (μ : ∀ i, Convexity.StdSimplex ℝ (A i)) {s : ∀ p, A p → ℝ} (hs : ∀ p x, 0 < s p x)
    (ε : ∀ p, A p → ℝ) : IsEpsWSNE (perStrategyScalePayoff G s) (perStrategyScaleMarginals μ s hs)
        (fun p a'' ↦ ε p a'' / ∏ q ∈ Finset.univ.erase p, perStrategyScaleMarginalZ (μ q) (s q)) ↔
      IsEpsWSNE G μ ε := by
  classical
  rw [isEpsWSNE_iff_isEpsWSCE, isEpsWSNE_iff_isEpsWSCE, ← perStrategyScaleDist_productStdSimplex,
    ← isEpsWSCE_perStrategyScale_iff G (GameTheory.productStdSimplex μ) hs ε]
  simp only [isEpsWSCE_iff, perStrategyScaleDist_productStdSimplex,
    marginalWeight_productStdSimplex, perStrategyScaleZOther_productStdSimplex μ s hs]
  refine forall₃_congr fun p _ a'' ↦ forall_congr' fun _ ↦ ?_
  by_cases hm : (μ p).weights a'' = 0
  · simp [hm]
  · have hZ : (∏ q ∈ Finset.univ.erase p, perStrategyScaleMarginalZ (μ q) (s q)) ≠ 0 :=
      (Finset.prod_pos fun q _ ↦ perStrategyScaleMarginalZ_pos (μ q) (hs q)).ne'
    rw [show (μ p).weights a'' / ((μ p).weights a'' *
        ∏ q ∈ Finset.univ.erase p, perStrategyScaleMarginalZ (μ q) (s q)) * ε p a'' =
        ε p a'' / ∏ q ∈ Finset.univ.erase p, perStrategyScaleMarginalZ (μ q) (s q) by
      field_simp [hm, hZ]]
/-- Exact correlated-equilibrium (`0`-CE) equivalence under positive per-strategy scaling. -/
theorem isCorrelatedEquilibrium_perStrategyScale_iff (G : ι → (∀ j, A j) → ℝ)
    (σ : Convexity.StdSimplex ℝ (∀ j, A j)) {s : ∀ p, A p → ℝ} (hs : ∀ p x, 0 < s p x) :
    GameTheory.IsCorrelatedEquilibrium (perStrategyScalePayoff G s)
        (perStrategyScaleDist σ s hs) ↔ GameTheory.IsCorrelatedEquilibrium G σ := by
  classical
  rw [← isEpsCE_zero_iff_isCorrelatedEquilibrium, ← isEpsCE_zero_iff_isCorrelatedEquilibrium]
  simpa only [zero_div] using isEpsCE_perStrategyScale_iff G σ hs (fun _ _ ↦ 0)
/-- Exact mixed-strategy Nash equilibrium (`0`-NE) equivalence under positive per-strategy scaling.
-/
theorem isMixedNashEquilibrium_perStrategyScale_iff (G : ι → (∀ j, A j) → ℝ)
    (μ : ∀ i, Convexity.StdSimplex ℝ (A i)) {s : ∀ p, A p → ℝ} (hs : ∀ p x, 0 < s p x) :
    GameTheory.IsMixedNashEquilibrium (perStrategyScalePayoff G s)
        (perStrategyScaleMarginals μ s hs) ↔ GameTheory.IsMixedNashEquilibrium G μ := by
  classical
  rw [← isEpsNE_zero_iff_isMixedNashEquilibrium, ← isEpsNE_zero_iff_isMixedNashEquilibrium]
  simpa only [zero_div] using isEpsNE_perStrategyScale_iff G μ hs (fun _ _ ↦ 0)
end FiniteActions
end PayoffAndDistributions
end PerStrategyScale

section Counterexamples
private lemma sum_fin2_pi {α : Type*} [Fintype α] (f : (Fin 2 → α) → ℝ) :
    (∑ a : Fin 2 → α, f a) = ∑ x : α, ∑ y : α, f ![x, y] := by
  rw [← (finTwoArrowEquiv α).symm.sum_comp, Fintype.sum_prod_type]; rfl

/-- Symmetric $2\times 2$ Coordination game $G_1 = G_2 = [[2, 0], [0, 2]]$. -/
def coordPayoff : Fin 2 → (Fin 2 → Fin 2) → ℝ := fun _ a ↦ if a 0 = a 1 then 2 else 0
/-- Diagonal distribution $\frac{1}{2}\delta_{(0,0)} + \frac{1}{2}\delta_{(1,1)}$. -/
noncomputable def coordCorrSigma : Convexity.StdSimplex ℝ (Fin 2 → Fin 2) where
  weights := Finsupp.equivFunOnFinite.symm fun a ↦ if a 0 = a 1 then 1 / 2 else 0
  nonneg a := by simpa using by split_ifs <;> norm_num
  total := by rw [Finsupp.sum_fintype _ _ (by simp), sum_fin2_pi]; simp
/-- Anti-diagonal distribution $\frac{1}{2}\delta_{(0,1)} + \frac{1}{2}\delta_{(1,0)}$. -/
noncomputable def antiCoordCorrSigma : Convexity.StdSimplex ℝ (Fin 2 → Fin 2) where
  weights := Finsupp.equivFunOnFinite.symm fun a ↦ if a 0 = a 1 then 0 else 1 / 2
  nonneg a := by simpa using by split_ifs <;> norm_num
  total := by rw [Finsupp.sum_fintype _ _ (by simp), sum_fin2_pi]; simp; norm_num
/-- Counterexample to the literal WSCE forward bound without $\sigma_p(a''_p)$ ($\varepsilon=-2$).
-/
theorem not_isEpsWSCE_perStrategyScale_literal_neg :
    IsEpsWSCE coordPayoff coordCorrSigma (fun _ _ ↦ -2) ∧
      ¬ IsEpsWSCE (perStrategyScalePayoff coordPayoff (fun _ _ ↦ 1))
          (perStrategyScaleDist coordCorrSigma (fun _ _ ↦ 1) (fun _ _ ↦ zero_lt_one))
          (fun p a'' ↦ (-2 : ℝ) / perStrategyScaleZOther coordCorrSigma (fun _ _ ↦ 1) p a'') := by
  simp only [perStrategyScalePayoff_one, perStrategyScaleDist_one, perStrategyScaleZOther_one]
  refine ⟨?_, fun hbad ↦ ?_⟩
  · rw [isEpsWSCE_iff]; intro p a' a'' hne
    rw [Finset.sum_filter, marginalWeight_apply, Finset.sum_filter, sum_fin2_pi, sum_fin2_pi]
    revert hne; fin_cases p <;> fin_cases a' <;> fin_cases a'' <;>
      simp [coordPayoff, coordCorrSigma, wsceGain_apply]
  · have h0 := hbad 0 1 0 (by decide)
    simp only [Finset.sum_filter, marginalWeight_apply, sum_fin2_pi] at h0
    simp [coordPayoff, coordCorrSigma, wsceGain_apply] at h0
/-- Counterexample to the converse of the literal WSCE equivalence at $\varepsilon = 1 > 0$. -/
theorem not_isEpsWSCE_of_perStrategyScale_literal_pos :
    IsEpsWSCE (perStrategyScalePayoff coordPayoff (fun _ _ ↦ 1))
      (perStrategyScaleDist antiCoordCorrSigma (fun _ _ ↦ 1) (fun _ _ ↦ zero_lt_one))
      (fun p a'' ↦ (1 : ℝ) / perStrategyScaleZOther antiCoordCorrSigma (fun _ _ ↦ 1) p a'') ∧
    ¬ IsEpsWSCE coordPayoff antiCoordCorrSigma (fun _ _ ↦ 1) := by
  simp only [perStrategyScalePayoff_one, perStrategyScaleDist_one, perStrategyScaleZOther_one]
  refine ⟨?_, fun hbad ↦ ?_⟩
  · rw [isEpsWSCE_iff]; intro p a' a'' hne
    rw [Finset.sum_filter, marginalWeight_apply, Finset.sum_filter, sum_fin2_pi, sum_fin2_pi]
    revert hne; fin_cases p <;> fin_cases a' <;> fin_cases a'' <;>
      simp [coordPayoff, antiCoordCorrSigma, wsceGain_apply]
  · have h0 := hbad 0 1 0 (by decide)
    simp only [Finset.sum_filter, marginalWeight_apply, sum_fin2_pi] at h0
    simp [coordPayoff, antiCoordCorrSigma, wsceGain_apply] at h0; norm_num at h0
/-- Payoff profile of the $3\times 3$ scaled-rock-paper-scissors game $(G_1, G_2)$. -/
def scaledRPSPayoff : Fin 2 → (Fin 2 → Fin 3) → ℝ
  | 0, a => match a 0, a 1 with
    | 0, 1 => 4 | 0, 2 => -1 | 1, 0 => -2 | 1, 2 => 1 | 2, 0 => 2 | 2, 1 => -4 | _, _ => 0
  | 1, a => match a 0, a 1 with
    | 0, 1 => -1 | 0, 2 => 1 | 1, 0 => 1 | 1, 2 => -1 | 2, 0 => -1 | 2, 1 => 1 | _, _ => 0
/-- Payoff profile of standard zero-sum Rock-Paper-Scissors $(\hat{G}_1, G_2)$. -/
def rpsPayoff : Fin 2 → (Fin 2 → Fin 3) → ℝ
  | 0, a => match a 0, a 1 with
    | 0, 1 => 1 | 0, 2 => -1 | 1, 0 => -1 | 1, 2 => 1 | 2, 0 => 1 | 2, 1 => -1 | _, _ => 0
  | 1, a => match a 0, a 1 with
    | 0, 1 => -1 | 0, 2 => 1 | 1, 0 => 1 | 1, 2 => -1 | 2, 0 => -1 | 2, 1 => 1 | _, _ => 0
/-- Weight matrix $[[0, 1/4, 1/12], [1/4, 0, 1/12], [0, 0, 1/3]]$ of `scaledRPSSigma`. -/
noncomputable def scaledRPSWeight : Fin 3 → Fin 3 → ℝ
  | 0, 1 => 1 / 4 | 0, 2 => 1 / 12 | 1, 0 => 1 / 4 | 1, 2 => 1 / 12 | 2, 2 => 1 / 3 | _, _ => 0
/-- Coarse correlated equilibrium distribution $\sigma$ of `scaledRPSPayoff`. -/
noncomputable def scaledRPSSigma : Convexity.StdSimplex ℝ (Fin 2 → Fin 3) where
  weights := Finsupp.equivFunOnFinite.symm fun a ↦ scaledRPSWeight (a 0) (a 1)
  nonneg a := by
    have h (x y : Fin 3) : 0 ≤ scaledRPSWeight x y := by
      fin_cases x <;> fin_cases y <;> norm_num [scaledRPSWeight]
    simpa using h (a 0) (a 1)
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp), sum_fin2_pi]
    simp [Fin.sum_univ_three, scaledRPSWeight]; norm_num
/-- Per-strategy scale profile $s_1 = [1, 1, 1]$, $s_2 = [1/2, 1/4, 1]$. -/
noncomputable def scaledRPSScale : Fin 2 → Fin 3 → ℝ
  | 0, _ => 1 | 1, 0 => 1 / 2 | 1, 1 => 1 / 4 | 1, 2 => 1
/-- All entries of `scaledRPSScale` are strictly positive. -/
theorem scaledRPSScale_pos (p : Fin 2) (x : Fin 3) : 0 < scaledRPSScale p x := by
  fin_cases p <;> fin_cases x <;> norm_num [scaledRPSScale]
/-- `scaledRPSSigma` is a $0$-CCE of `scaledRPSPayoff`. -/
theorem isEpsCCE_zero_scaledRPS : IsEpsCCE scaledRPSPayoff scaledRPSSigma (fun _ ↦ 0) := by
  intro p a'; rw [sum_fin2_pi]; fin_cases p <;> fin_cases a' <;>
    (simp [scaledRPSPayoff, scaledRPSSigma, scaledRPSWeight, cceGain_apply, Fin.sum_univ_three];
      norm_num)
/-- Scaling `scaledRPSPayoff` by `scaledRPSScale` recovers `rpsPayoff`. -/
theorem perStrategyScalePayoff_scaledRPS_eq_rps :
    perStrategyScalePayoff scaledRPSPayoff scaledRPSScale = rpsPayoff := by
  ext p a
  have h0 : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
  have h1 : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
  have haux (x y : Fin 3) :
      perStrategyScalePayoff scaledRPSPayoff scaledRPSScale 0 ![x, y] = rpsPayoff 0 ![x, y] ∧
      perStrategyScalePayoff scaledRPSPayoff scaledRPSScale 1 ![x, y] = rpsPayoff 1 ![x, y] := by
    rw [perStrategyScalePayoff_apply, perStrategyScalePayoff_apply, oppScaleProd_apply,
      oppScaleProd_apply, h0, h1, Finset.prod_singleton, Finset.prod_singleton]
    fin_cases x <;> fin_cases y <;> norm_num [scaledRPSPayoff, scaledRPSScale, rpsPayoff]
  rw [show a = ![a 0, a 1] from by ext i; fin_cases i <;> rfl]
  fin_cases p <;> [exact (haux (a 0) (a 1)).1; exact (haux (a 0) (a 1)).2]
/-- Reciprocal per-strategy scaling does not preserve coarse correlated equilibria ($0$-CCE). -/
theorem not_isEpsCCE_zero_perStrategyScale_scaledRPS :
    ¬ IsEpsCCE (perStrategyScalePayoff scaledRPSPayoff scaledRPSScale)
        (perStrategyScaleDist scaledRPSSigma scaledRPSScale scaledRPSScale_pos) (fun _ ↦ 0) := by
  intro hbad; have h12 := hbad 1 2
  rw [perStrategyScalePayoff_scaledRPS_eq_rps, sum_fin2_pi] at h12
  have hZ : perStrategyScaleZ scaledRPSSigma scaledRPSScale = 2 := by
    rw [perStrategyScaleZ_def, sum_fin2_pi]
    simp [scaledRPSSigma, scaledRPSWeight, scaledRPSScale, totalScaleProd_apply, Fin.prod_univ_two,
      Fin.sum_univ_three]; norm_num
  simp only [weights_perStrategyScaleDist_apply, hZ, totalScaleProd_apply, Fin.prod_univ_two] at h12
  simp [rpsPayoff, scaledRPSSigma, scaledRPSWeight, scaledRPSScale, cceGain_apply,
    Fin.sum_univ_three] at h12; norm_num at h12
end Counterexamples

section TwoPlayerEmbedding
section SliceHelpers
variable {α : Type*} [Fintype α]

/-- Zero-mean unit-$\ell^2$-norm normalization of $v : \alpha \to \mathbb{R}$ ($0$ on constants). -/
noncomputable def sliceResEmbed (v : α → ℝ) (x : α) : ℝ :=
  let c : α → ℝ := fun y ↦ v y - (∑ z : α, v z) / (Fintype.card α : ℝ)
  let n : ℝ := Real.sqrt (∑ y : α, (c y) ^ 2)
  if n = 0 then 0 else c x / n
private noncomputable def sliceEmbedVec (v : α → ℝ) : EuclideanSpace ℝ α :=
  NormedSpace.normalize (WithLp.toLp 2 fun y ↦ v y - (∑ z : α, v z) / (Fintype.card α : ℝ))
private lemma sliceEmbedVec_apply (v : α → ℝ) (x : α) :
    sliceEmbedVec v x = sliceResEmbed v x := by
  dsimp only [sliceEmbedVec, sliceResEmbed]
  have hn : ‖WithLp.toLp 2 fun y : α ↦ v y - (∑ z : α, v z) / (Fintype.card α : ℝ)‖ =
      Real.sqrt (∑ y : α, (v y - (∑ z : α, v z) / (Fintype.card α : ℝ)) ^ 2) := by
    rw [EuclideanSpace.norm_eq]; simp only [Real.norm_eq_abs, sq_abs]
  simp only [NormedSpace.normalize, PiLp.smul_apply, smul_eq_mul, hn]
  split_ifs with h0 <;> [simp [h0]; ring]
private lemma sliceEmbedVec_ne_zero_iff [Nonempty α] (v : α → ℝ) :
    sliceEmbedVec v ≠ 0 ↔ ∃ x y : α, v x ≠ v y := by
  rw [sliceEmbedVec, ne_eq, NormedSpace.normalize_eq_zero_iff, WithLp.toLp_eq_zero, funext_iff,
    ← not_iff_not, not_not]; push Not
  refine ⟨fun h x y ↦ by have hx := h x; have hy := h y; dsimp at hx hy; linarith, fun h y ↦ ?_⟩
  have hc : (∑ z : α, v z) = ∑ _z : α, v y := Finset.sum_congr rfl fun z _ ↦ h z y
  simp only [Pi.zero_apply, hc, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), sub_self]
private lemma norm_sliceEmbedVec {v : α → ℝ} (h : sliceEmbedVec v ≠ 0) : ‖sliceEmbedVec v‖ = 1 :=
  NormedSpace.norm_normalize (by rwa [sliceEmbedVec, ne_eq, NormedSpace.normalize_eq_zero_iff] at h)
private lemma sum_sliceResEmbed_eq_zero [Nonempty α] (v : α → ℝ) :
    ∑ x : α, sliceResEmbed v x = 0 := by
  dsimp only [sliceResEmbed]; split_ifs
  · simp
  · rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), sub_self, zero_div]
private lemma sum_sq_sliceResEmbed_eq_one [Nonempty α] {v : α → ℝ} (h : ∃ x y : α, v x ≠ v y) :
    ∑ x : α, (sliceResEmbed v x) ^ 2 = 1 := by
  have hn : ‖sliceEmbedVec v‖ ^ 2 = 1 := by
    rw [norm_sliceEmbedVec ((sliceEmbedVec_ne_zero_iff v).mpr h), one_pow]
  rw [EuclideanSpace.norm_sq_eq] at hn
  exact (Finset.sum_congr rfl fun x _ ↦ by simp [sliceEmbedVec_apply, sq_abs]).trans hn
private lemma sliceResEmbed_scale_add [Nonempty α] (v : α → ℝ) {s : ℝ} (hs : 0 < s) (b : ℝ) :
    sliceResEmbed (fun x ↦ s * v x + b) = sliceResEmbed v := by
  ext x; simp only [← sliceEmbedVec_apply]
  have hcard : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hc : (fun y : α ↦ s * v y + b - (∑ z : α, (s * v z + b)) / (Fintype.card α : ℝ)) =
      s • fun y : α ↦ v y - (∑ z : α, v z) / (Fintype.card α : ℝ) := by
    ext y; simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; field_simp [hcard]; ring
  simp only [sliceEmbedVec, hc, WithLp.toLp_smul, NormedSpace.normalize_smul_of_pos hs]
private lemma sliceResEmbed_neg (v : α → ℝ) : sliceResEmbed (-v) = -sliceResEmbed v := by
  ext x; simp only [Pi.neg_apply, ← sliceEmbedVec_apply]
  have hc : (fun y : α ↦ (-v) y - (∑ z : α, (-v) z) / (Fintype.card α : ℝ)) =
      -fun y : α ↦ v y - (∑ z : α, v z) / (Fintype.card α : ℝ) := by
    ext y; simp only [Pi.neg_apply, Finset.sum_neg_distrib, neg_div]; ring
  simp only [sliceEmbedVec, hc, WithLp.toLp_neg, NormedSpace.normalize_neg, PiLp.neg_apply]
private lemma arccos_slice_eq_angle (u v : α → ℝ) :
    Real.arccos (∑ x : α, sliceResEmbed u x * sliceResEmbed v x) =
      InnerProductGeometry.angle (sliceEmbedVec u) (sliceEmbedVec v) := by
  have hinner : (∑ x : α, sliceResEmbed u x * sliceResEmbed v x) =
      @inner ℝ _ _ (sliceEmbedVec u) (sliceEmbedVec v) := by
    rw [PiLp.inner_apply]
    exact Finset.sum_congr rfl fun x _ ↦ by simp [sliceEmbedVec_apply, mul_comm]
  rw [hinner]; by_cases hu : sliceEmbedVec u = 0
  · simp [hu]
  · by_cases hv : sliceEmbedVec v = 0
    · simp [hv]
    · rw [InnerProductGeometry.angle, norm_sliceEmbedVec hu, norm_sliceEmbedVec hv, mul_one,
        div_one]
private lemma angle_sliceEmbedVec_eq_zero_iff [Nonempty α] (u v : α → ℝ) :
    InnerProductGeometry.angle (sliceEmbedVec u) (sliceEmbedVec v) = 0 ↔
      (∃ x y : α, u x ≠ u y) ∧ sliceResEmbed u = sliceResEmbed v := by
  rw [InnerProductGeometry.angle_eq_zero_iff]; refine ⟨?_, fun ⟨hnc, heq⟩ ↦ ?_⟩
  · rintro ⟨hu, r, hr, hv_eq⟩
    have hnv := norm_sliceEmbedVec (hv_eq ▸ smul_ne_zero hr.ne' hu)
    rw [hv_eq, norm_smul, Real.norm_eq_abs, abs_of_pos hr, norm_sliceEmbedVec hu, mul_one] at hnv
    subst hnv; rw [one_smul] at hv_eq
    exact ⟨(sliceEmbedVec_ne_zero_iff u).mp hu,
      funext fun x ↦ by rw [← sliceEmbedVec_apply, ← sliceEmbedVec_apply, hv_eq]⟩
  · refine ⟨(sliceEmbedVec_ne_zero_iff u).mpr hnc, 1, zero_lt_one, ?_⟩
    rw [one_smul]; ext x; change sliceEmbedVec v x = sliceEmbedVec u x
    rw [sliceEmbedVec_apply, sliceEmbedVec_apply, congr_fun heq x]
private lemma arccos_slice_neg_eq_pi [Nonempty α] {v : α → ℝ} (hv : ∃ x y : α, v x ≠ v y) :
    Real.arccos (∑ x : α, sliceResEmbed v x * sliceResEmbed (-v) x) = Real.pi := by
  have hneg : sliceEmbedVec (-v) = -sliceEmbedVec v := by
    ext x; simp [sliceEmbedVec_apply, sliceResEmbed_neg]
  rw [arccos_slice_eq_angle, hneg]
  exact InnerProductGeometry.angle_self_neg_of_ne_zero ((sliceEmbedVec_ne_zero_iff v).mpr hv)
private lemma sum_arccos_sq_le (f : α → ℝ) :
    (∑ x : α, (Real.arccos (f x)) ^ 2) ≤ (Fintype.card α : ℝ) * Real.pi ^ 2 := by
  refine (Finset.sum_le_sum fun _ _ ↦
    pow_le_pow_left₀ (Real.arccos_nonneg _) (Real.arccos_le_pi _) 2).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
end SliceHelpers

variable {A₁ A₂ : Type*}
/-- Column $a_2$ of $G_1$ is nonconstant across player $1$'s actions. -/
def IsNonconstantCol (G₁ : A₁ → A₂ → ℝ) (a₂ : A₂) : Prop := ∃ x y : A₁, G₁ x a₂ ≠ G₁ y a₂
/-- Row $a_1$ of $G_2$ is nonconstant across player $2$'s actions. -/
def IsNonconstantRow (G₂ : A₁ → A₂ → ℝ) (a₁ : A₁) : Prop := ∃ x y : A₂, G₂ a₁ x ≠ G₂ a₁ y
/-- Player-$1$ column-normalized better-response-invariant embedding $G^{\mathrm{res}}_1$. -/
noncomputable def twoPlayerResEmbed₁ [Fintype A₁] (G₁ : A₁ → A₂ → ℝ) (a₁ : A₁) (a₂ : A₂) : ℝ :=
  sliceResEmbed (G₁ · a₂) a₁
theorem twoPlayerResEmbed₁_apply [Fintype A₁] (G₁ : A₁ → A₂ → ℝ) (a₁ : A₁) (a₂ : A₂) :
    twoPlayerResEmbed₁ G₁ a₁ a₂ = sliceResEmbed (G₁ · a₂) a₁ := rfl
/-- Player-$2$ row-normalized better-response-invariant embedding $G^{\mathrm{res}}_2$. -/
noncomputable def twoPlayerResEmbed₂ [Fintype A₂] (G₂ : A₁ → A₂ → ℝ) (a₁ : A₁) (a₂ : A₂) : ℝ :=
  sliceResEmbed (G₂ a₁) a₂
theorem twoPlayerResEmbed₂_apply [Fintype A₂] (G₂ : A₁ → A₂ → ℝ) (a₁ : A₁) (a₂ : A₂) :
    twoPlayerResEmbed₂ G₂ a₁ a₂ = sliceResEmbed (G₂ a₁) a₂ := rfl
/-- Every column of `twoPlayerResEmbed₁ G₁` has zero sum. -/
@[simp] theorem sum_twoPlayerResEmbed₁_eq_zero [Fintype A₁] [Nonempty A₁] (G₁ : A₁ → A₂ → ℝ)
    (a₂ : A₂) : ∑ a₁ : A₁, twoPlayerResEmbed₁ G₁ a₁ a₂ = 0 := sum_sliceResEmbed_eq_zero (G₁ · a₂)
/-- Every row of `twoPlayerResEmbed₂ G₂` has zero sum. -/
@[simp] theorem sum_twoPlayerResEmbed₂_eq_zero [Fintype A₂] [Nonempty A₂] (G₂ : A₁ → A₂ → ℝ)
    (a₁ : A₁) : ∑ a₂ : A₂, twoPlayerResEmbed₂ G₂ a₁ a₂ = 0 := sum_sliceResEmbed_eq_zero (G₂ a₁)
/-- Every nonconstant column of `twoPlayerResEmbed₁ G₁` has unit $\ell^2$ norm squared. -/
theorem sum_sq_twoPlayerResEmbed₁_eq_one [Fintype A₁] [Nonempty A₁] {G₁ : A₁ → A₂ → ℝ} {a₂ : A₂}
    (h : IsNonconstantCol G₁ a₂) : ∑ a₁ : A₁, (twoPlayerResEmbed₁ G₁ a₁ a₂) ^ 2 = 1 :=
  sum_sq_sliceResEmbed_eq_one h
/-- Every nonconstant row of `twoPlayerResEmbed₂ G₂` has unit $\ell^2$ norm squared. -/
theorem sum_sq_twoPlayerResEmbed₂_eq_one [Fintype A₂] [Nonempty A₂] {G₂ : A₁ → A₂ → ℝ} {a₁ : A₁}
    (h : IsNonconstantRow G₂ a₁) : ∑ a₂ : A₂, (twoPlayerResEmbed₂ G₂ a₁ a₂) ^ 2 = 1 :=
  sum_sq_sliceResEmbed_eq_one h
/-- Invariance of `twoPlayerResEmbed₁` under positive opponent-strategy scaling and offsets. -/
theorem twoPlayerResEmbed₁_scale_add [Fintype A₁] [Nonempty A₁] (G₁ : A₁ → A₂ → ℝ) {s₂ : A₂ → ℝ}
    (hs₂ : ∀ a₂, 0 < s₂ a₂) (b₁ : A₂ → ℝ) :
    twoPlayerResEmbed₁ (fun a₁ a₂ ↦ s₂ a₂ * G₁ a₁ a₂ + b₁ a₂) = twoPlayerResEmbed₁ G₁ := by
  ext a₁ a₂; exact congr_fun (sliceResEmbed_scale_add (G₁ · a₂) (hs₂ a₂) (b₁ a₂)) a₁
/-- Invariance of `twoPlayerResEmbed₂` under positive opponent-strategy scaling and offsets. -/
theorem twoPlayerResEmbed₂_scale_add [Fintype A₂] [Nonempty A₂] (G₂ : A₁ → A₂ → ℝ) {s₁ : A₁ → ℝ}
    (hs₁ : ∀ a₁, 0 < s₁ a₁) (b₂ : A₁ → ℝ) :
    twoPlayerResEmbed₂ (fun a₁ a₂ ↦ s₁ a₁ * G₂ a₁ a₂ + b₂ a₁) = twoPlayerResEmbed₂ G₂ := by
  ext a₁ a₂; exact congr_fun (sliceResEmbed_scale_add (G₂ a₁) (hs₁ a₁) (b₂ a₁)) a₂
@[simp] theorem twoPlayerResEmbed₁_neg [Fintype A₁] (G₁ : A₁ → A₂ → ℝ) :
    twoPlayerResEmbed₁ (-G₁) = -twoPlayerResEmbed₁ G₁ := by
  ext a₁ a₂; exact congr_fun (sliceResEmbed_neg (G₁ · a₂)) a₁
@[simp] theorem twoPlayerResEmbed₂_neg [Fintype A₂] (G₂ : A₁ → A₂ → ℝ) :
    twoPlayerResEmbed₂ (-G₂) = -twoPlayerResEmbed₂ G₂ := by
  ext a₁ a₂; exact congr_fun (sliceResEmbed_neg (G₂ a₁)) a₂

section DistanceMetric
variable [Fintype A₁] [Fintype A₂]

/-- Two-player better-response-invariant distance $d^{\mathrm{res}}(G^A, G^B)$ across all $|A_2|$
columns and $|A_1|$ rows. -/
noncomputable def twoPlayerResDist (G₁A G₂A G₁B G₂B : A₁ → A₂ → ℝ) : ℝ :=
  Real.sqrt ((∑ a₂ : A₂, (Real.arccos
      (∑ a₁ : A₁, twoPlayerResEmbed₁ G₁A a₁ a₂ * twoPlayerResEmbed₁ G₁B a₁ a₂)) ^ 2) +
    ∑ a₁ : A₁, (Real.arccos
      (∑ a₂ : A₂, twoPlayerResEmbed₂ G₂A a₁ a₂ * twoPlayerResEmbed₂ G₂B a₁ a₂)) ^ 2)
theorem twoPlayerResDist_def (G₁A G₂A G₁B G₂B : A₁ → A₂ → ℝ) :
    twoPlayerResDist G₁A G₂A G₁B G₂B = Real.sqrt ((∑ a₂ : A₂, (Real.arccos
        (∑ a₁ : A₁, twoPlayerResEmbed₁ G₁A a₁ a₂ * twoPlayerResEmbed₁ G₁B a₁ a₂)) ^ 2) +
      ∑ a₁ : A₁, (Real.arccos
        (∑ a₂ : A₂, twoPlayerResEmbed₂ G₂A a₁ a₂ * twoPlayerResEmbed₂ G₂B a₁ a₂)) ^ 2) := rfl
/-- Nonnegativity of `twoPlayerResDist`. -/
theorem twoPlayerResDist_nonneg (G₁A G₂A G₁B G₂B : A₁ → A₂ → ℝ) :
    0 ≤ twoPlayerResDist G₁A G₂A G₁B G₂B := Real.sqrt_nonneg _
/-- Symmetry of `twoPlayerResDist`. -/
theorem twoPlayerResDist_comm (G₁A G₂A G₁B G₂B : A₁ → A₂ → ℝ) :
    twoPlayerResDist G₁A G₂A G₁B G₂B = twoPlayerResDist G₁B G₂B G₁A G₂A := by
  simp only [twoPlayerResDist_def]
  congr 2 <;> refine Finset.sum_congr rfl fun _ _ ↦ ?_ <;> congr 2 <;>
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Triangle inequality for `twoPlayerResDist` on the oblique product of unit spheres. -/
theorem twoPlayerResDist_triangle (G₁A G₂A G₁B G₂B G₁C G₂C : A₁ → A₂ → ℝ) :
    twoPlayerResDist G₁A G₂A G₁C G₂C ≤
      twoPlayerResDist G₁A G₂A G₁B G₂B + twoPlayerResDist G₁B G₂B G₁C G₂C := by
  let vec (X₁ X₂ Y₁ Y₂ : A₁ → A₂ → ℝ) : EuclideanSpace ℝ (A₂ ⊕ A₁) := WithLp.toLp 2 (Sum.elim
    (fun a₂ ↦ InnerProductGeometry.angle (sliceEmbedVec (X₁ · a₂)) (sliceEmbedVec (Y₁ · a₂)))
    (fun a₁ ↦ InnerProductGeometry.angle (sliceEmbedVec (X₂ a₁)) (sliceEmbedVec (Y₂ a₁))))
  have hnorm (X₁ X₂ Y₁ Y₂ : A₁ → A₂ → ℝ) : twoPlayerResDist X₁ X₂ Y₁ Y₂ = ‖vec X₁ X₂ Y₁ Y₂‖ := by
    rw [twoPlayerResDist_def, EuclideanSpace.norm_eq, Fintype.sum_sum_type]; congr 1; congr 1
    · exact Finset.sum_congr rfl fun _ _ ↦ by
        simp [vec, twoPlayerResEmbed₁, arccos_slice_eq_angle, sq_abs]
    · exact Finset.sum_congr rfl fun _ _ ↦ by
        simp [vec, twoPlayerResEmbed₂, arccos_slice_eq_angle, sq_abs]
  rw [hnorm G₁A G₂A G₁C G₂C, hnorm G₁A G₂A G₁B G₂B, hnorm G₁B G₂B G₁C G₂C]
  refine le_trans ?_ (norm_add_le (vec G₁A G₂A G₁B G₂B) (vec G₁B G₂B G₁C G₂C))
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]; rcases i with a₂ | a₁
  · exact pow_le_pow_left₀ (InnerProductGeometry.angle_nonneg _ _)
      (InnerProductGeometry.angle_le_angle_add_angle _ (sliceEmbedVec (G₁B · a₂)) _) 2
  · exact pow_le_pow_left₀ (InnerProductGeometry.angle_nonneg _ _)
      (InnerProductGeometry.angle_le_angle_add_angle _ (sliceEmbedVec (G₂B a₁)) _) 2
/-- Zero-distance characterization for `twoPlayerResDist`. -/
theorem twoPlayerResDist_eq_zero_iff [Nonempty A₁] [Nonempty A₂]
    (G₁A G₂A G₁B G₂B : A₁ → A₂ → ℝ) : twoPlayerResDist G₁A G₂A G₁B G₂B = 0 ↔
      (∀ a₂, IsNonconstantCol G₁A a₂) ∧ (∀ a₁, IsNonconstantRow G₂A a₁) ∧
        twoPlayerResEmbed₁ G₁A = twoPlayerResEmbed₁ G₁B ∧
        twoPlayerResEmbed₂ G₂A = twoPlayerResEmbed₂ G₂B := by
  have hnn₁ : 0 ≤ ∑ a₂ : A₂, (Real.arccos
      (∑ a₁ : A₁, twoPlayerResEmbed₁ G₁A a₁ a₂ * twoPlayerResEmbed₁ G₁B a₁ a₂)) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hnn₂ : 0 ≤ ∑ a₁ : A₁, (Real.arccos
      (∑ a₂ : A₂, twoPlayerResEmbed₂ G₂A a₁ a₂ * twoPlayerResEmbed₂ G₂B a₁ a₂)) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [twoPlayerResDist_def, Real.sqrt_eq_zero (add_nonneg hnn₁ hnn₂),
    add_eq_zero_iff_of_nonneg hnn₁ hnn₂, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _,
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  simp only [Finset.mem_univ, forall_true_left, sq_eq_zero_iff, twoPlayerResEmbed₁,
    twoPlayerResEmbed₂, arccos_slice_eq_angle, angle_sliceEmbedVec_eq_zero_iff, IsNonconstantCol,
    IsNonconstantRow]
  exact ⟨fun ⟨h₁, h₂⟩ ↦ ⟨fun a₂ ↦ (h₁ a₂).1, fun a₁ ↦ (h₂ a₁).1,
      by ext a₁ a₂; exact congr_fun (h₁ a₂).2 a₁, by ext a₁ a₂; exact congr_fun (h₂ a₁).2 a₂⟩,
    fun ⟨hc₁, hc₂, he₁, he₂⟩ ↦
      ⟨fun a₂ ↦ ⟨hc₁ a₂, funext fun a₁ ↦ congr_fun (congr_fun he₁ a₁) a₂⟩,
       fun a₁ ↦ ⟨hc₂ a₁, funext fun a₂ ↦ congr_fun (congr_fun he₂ a₁) a₂⟩⟩⟩
/-- On games with nonconstant columns and rows, `twoPlayerResDist` vanishes iff embeddings match. -/
theorem twoPlayerResDist_eq_zero_iff_of_nonconstant [Nonempty A₁] [Nonempty A₂]
    {G₁A G₂A G₁B G₂B : A₁ → A₂ → ℝ} (h₁ : ∀ a₂, IsNonconstantCol G₁A a₂)
    (h₂ : ∀ a₁, IsNonconstantRow G₂A a₁) : twoPlayerResDist G₁A G₂A G₁B G₂B = 0 ↔
      twoPlayerResEmbed₁ G₁A = twoPlayerResEmbed₁ G₁B ∧
        twoPlayerResEmbed₂ G₂A = twoPlayerResEmbed₂ G₂B := by
  simp [twoPlayerResDist_eq_zero_iff, h₁, h₂]
/-- Self-distance vanishes whenever every column of $G_1$ and every row of $G_2$ is nonconstant. -/
theorem twoPlayerResDist_self_of_nonconstant [Nonempty A₁] [Nonempty A₂] {G₁ G₂ : A₁ → A₂ → ℝ}
    (h₁ : ∀ a₂, IsNonconstantCol G₁ a₂) (h₂ : ∀ a₁, IsNonconstantRow G₂ a₁) :
    twoPlayerResDist G₁ G₂ G₁ G₂ = 0 :=
  (twoPlayerResDist_eq_zero_iff_of_nonconstant h₁ h₂).mpr ⟨rfl, rfl⟩
/-- Invariance of `twoPlayerResDist` under positive per-strategy scaling and opponent offsets. -/
theorem twoPlayerResDist_scale_add_left [Nonempty A₁] [Nonempty A₂]
    (G₁A G₂A G₁B G₂B : A₁ → A₂ → ℝ) {s₁ : A₁ → ℝ} {s₂ : A₂ → ℝ}
    (hs₁ : ∀ a₁, 0 < s₁ a₁) (hs₂ : ∀ a₂, 0 < s₂ a₂) (b₁ : A₂ → ℝ) (b₂ : A₁ → ℝ) :
    twoPlayerResDist (fun a₁ a₂ ↦ s₂ a₂ * G₁A a₁ a₂ + b₁ a₂)
        (fun a₁ a₂ ↦ s₁ a₁ * G₂A a₁ a₂ + b₂ a₁) G₁B G₂B =
      twoPlayerResDist G₁A G₂A G₁B G₂B := by
  simp only [twoPlayerResDist_def, twoPlayerResEmbed₁_scale_add G₁A hs₂ b₁,
    twoPlayerResEmbed₂_scale_add G₂A hs₁ b₂]
/-- Maximum distance bound: `twoPlayerResDist` is at most $\sqrt{|A_1| + |A_2|}\,\pi$. -/
theorem twoPlayerResDist_le_sqrt_card_mul_pi (G₁A G₂A G₁B G₂B : A₁ → A₂ → ℝ) :
    twoPlayerResDist G₁A G₂A G₁B G₂B ≤
      Real.sqrt ((Fintype.card A₁ : ℝ) + Fintype.card A₂) * Real.pi := by
  rw [twoPlayerResDist_def, ← Real.sqrt_sq Real.pi_pos.le,
    ← Real.sqrt_mul (by positivity : 0 ≤ (Fintype.card A₁ : ℝ) + Fintype.card A₂)]
  refine Real.sqrt_le_sqrt ?_; linarith [sum_arccos_sq_le fun a₂ : A₂ ↦
      ∑ a₁ : A₁, twoPlayerResEmbed₁ G₁A a₁ a₂ * twoPlayerResEmbed₁ G₁B a₁ a₂,
    sum_arccos_sq_le fun a₁ : A₁ ↦
      ∑ a₂ : A₂, twoPlayerResEmbed₂ G₂A a₁ a₂ * twoPlayerResEmbed₂ G₂B a₁ a₂]
/-- Attainment of $\sqrt{|A_1| + |A_2|}\,\pi$ between $(G_1, G_2)$ and $(-G_1, -G_2)$. -/
theorem twoPlayerResDist_neg_right [Nonempty A₁] [Nonempty A₂] {G₁ G₂ : A₁ → A₂ → ℝ}
    (h₁ : ∀ a₂, IsNonconstantCol G₁ a₂) (h₂ : ∀ a₁, IsNonconstantRow G₂ a₁) :
    twoPlayerResDist G₁ G₂ (-G₁) (-G₂) =
      Real.sqrt ((Fintype.card A₁ : ℝ) + Fintype.card A₂) * Real.pi := by
  have hs₁ : (∑ a₂ : A₂, (Real.arccos
      (∑ a₁ : A₁, twoPlayerResEmbed₁ G₁ a₁ a₂ * twoPlayerResEmbed₁ (-G₁) a₁ a₂)) ^ 2) =
      ∑ _a₂ : A₂, Real.pi ^ 2 := Finset.sum_congr rfl fun a₂ _ ↦
    congr_arg (· ^ 2) (arccos_slice_neg_eq_pi (h₁ a₂))
  have hs₂ : (∑ a₁ : A₁, (Real.arccos
      (∑ a₂ : A₂, twoPlayerResEmbed₂ G₂ a₁ a₂ * twoPlayerResEmbed₂ (-G₂) a₁ a₂)) ^ 2) =
      ∑ _a₁ : A₁, Real.pi ^ 2 := Finset.sum_congr rfl fun a₁ _ ↦
    congr_arg (· ^ 2) (arccos_slice_neg_eq_pi (h₂ a₁))
  rw [twoPlayerResDist_def, hs₁, hs₂, Finset.sum_const, Finset.sum_const, Finset.card_univ,
    Finset.card_univ, nsmul_eq_mul, nsmul_eq_mul, ← add_mul, add_comm (Fintype.card A₂ : ℝ),
    Real.sqrt_mul (by positivity : 0 ≤ (Fintype.card A₁ : ℝ) + Fintype.card A₂),
    Real.sqrt_sq Real.pi_pos.le]
end DistanceMetric
end TwoPlayerEmbedding
end Papers.arxiv_2304_09978
end
