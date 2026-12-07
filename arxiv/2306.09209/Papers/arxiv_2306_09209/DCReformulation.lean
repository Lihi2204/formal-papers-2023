module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Basharat Rashid, Majed Haddad, Shahid
   Mehraj Shah, "Bayesian Game Formulation of Power Allocation in Multiple Access Wiretap
   Channel with Incomplete CSI", arXiv:2306.09209 (v2), https://arxiv.org/abs/2306.09209.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_09209.ScaleInequality

import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Difference-of-Convex Reformulation of Centralized Social Welfare Maximization

This module formalizes the Difference-of-Convex (DC) reformulation of centralized network secrecy
sum-rate maximization, its exact log-sum-exp convex minorizer, variational equivalence with the
centralized social optimum, non-degenerate two-state ($L = 2$) counterexamples for the printed
subscript and simultaneous-relaxation discrepancies, and the joint Section V efficiency and DC
non-vacuity theorem from Sections IV-A and V of Rashid, Haddad, and Shah (`arXiv:2306.09209v2`).

## Main declarations

- `dcTermBob`, `dcTermEve`, `dcObjective`, `dcTermBobLog2`, `dcTermEveLog2`, `dcObjectiveLog2`:
  natural-logarithm and base-2 DC components $\mathcal{F}_k(\tilde{\mathbf{P}})$ and
  $\mathcal{H}_k(\tilde{\mathbf{P}})$ and sum objectives.
- `convexOn_dcTermBob`, `convexOn_dcTermEve`, `convexOn_dcTermBobLog2`, `convexOn_dcTermEveLog2`:
  global convexity of $\mathcal{F}_k$ and $\mathcal{H}_k$ on $\mathbb{R}^{2 L^2}$.
- `neg_dcTermBob_sub_dcTermEve_at_expansion`, `neg_dcObjective_at_expansion`,
  `neg_dcObjectiveLog2_at_expansion`: exact agreement with ergodic social welfare at the self-
  consistent SINR expansion point $z_0 = z(\tilde{\mathbf{P}})$.
- `dcExactEveTotal`, `dcExactEveInterf`, `convexOn_dcExactEve_components`,
  `neg_dcTermBob_sub_dcExactEve_le`: exact log-sum-exp Eve splitting yielding a genuine global
  convex DC minorizer of degraded secrecy utility.
- `exists_strictlyPositive_max_approx`, `exists_dcReformulation_min_eq_neg_socialOptimumRate`:
  density of strictly positive dyadic profiles and variational identity
  $\inf_{\tilde{\mathbf{P}}} \mathrm{dcObjective} = -C_{\mathrm{sum}}^{\mathrm{OPT}}$.
- `literalSubscriptDcTermEve`, `secV_literalSubscript_dcTermEve_ne`, `not_dcObjective_minorizer`,
  `secV_dc_and_poa_nonvacuity`: $L = 2$ Section IV-A errata counterexamples and Section V joint
  efficiency/DC non-vacuity witness.

## Source correspondence

Anchored to `main.tex` (`arXiv:2306.09209v2`):
- `\label{eq:32}`–`\label{eq:34}` (Section IV-A, lines 335–352): `dcTermBob`, `dcTermEve`,
  `dcObjective`, `dcTermBobLog2`, `dcTermEveLog2`, `dcObjectiveLog2`, `convexOn_dcTermBob`,
  `convexOn_dcTermEve`, `convexOn_dcTermBobLog2`, `convexOn_dcTermEveLog2`,
  `neg_dcObjectiveLog2_at_expansion`, `dcExactEveTotal`, `dcExactEveInterf`,
  `neg_dcTermBob_sub_dcExactEve_le`, `exists_dcReformulation_min_eq_neg_socialOptimumRate`.
- Section V (`\label{fig:efficiency}`, lines 374–401): `secV_dc_and_poa_nonvacuity`.

## Formalization notes

- Equation `\label{eq:34}` (`main.tex` lines 347–350) prints Eve gains $(g_i, g_n)$ instead of
  $(g_j, g_m)$ (`secV_literalSubscript_dcTermEve_ne`), and applying the concave lower bound
  `\label{eq:30}` simultaneously to both $+\log(1 + z^b)$ and $-\log(1 + z^e)$ flips the inequality
  direction on $-\log(1 + z^e)$ away from $z_0$ (`not_dcObjective_minorizer`, proved on a
  non-degenerate $L = 2$ strictly degraded product channel with normalized state probabilities and
  feasible budgets). Splitting $-\log(1 + z^e)$ directly into convex log-sum-exp components gives a
  global minorizer (`neg_dcTermBob_sub_dcExactEve_le`), while self-consistent evaluation at
  $z_0 = z(\tilde{\mathbf{P}})$ recovers $-C_{\mathrm{sum}}^{\mathrm{OPT}}$
  (`exists_dcReformulation_min_eq_neg_socialOptimumRate`).
-/

public section

namespace Papers.arxiv_2306_09209

open Set

section DCComponents

private lemma convexOn_univ_comp_affine {E F : Type*} [AddCommMonoid E] [Module ℝ E]
    [AddCommMonoid F] [Module ℝ F] (f : F → ℝ) {φ : E → F} (hf : ConvexOn ℝ Set.univ f)
    (hφ : ∀ x y (a b : ℝ), a + b = 1 → φ (a • x + b • y) = a • φ x + b • φ y) :
    ConvexOn ℝ Set.univ (fun x ↦ f (φ x)) :=
  ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ by
    dsimp only; rw [hφ x y a b hab]; exact hf.2 (mem_univ _) (mem_univ _) ha hb hab⟩

private lemma convexOn_univ_const_mul {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {c : ℝ} (hc : 0 ≤ c) {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f) :
    ConvexOn ℝ Set.univ (fun x ↦ c * f x) := by simpa only [smul_eq_mul] using hf.smul hc

private lemma convexOn_univ_finset_sum {ι E : Type*} [AddCommMonoid E] [Module ℝ E]
    (s : Finset ι) {f : ι → E → ℝ} (hf : ∀ i ∈ s, ConvexOn ℝ Set.univ (f i)) :
    ConvexOn ℝ Set.univ (fun x ↦ ∑ i ∈ s, f i x) :=
  ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ by
    dsimp only [smul_eq_mul]; rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i hi ↦ (hf i hi).2 (mem_univ _) (mem_univ _) ha hb hab⟩

private lemma convexOn_univ_affine_eval {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (c₀ c₁ : ℝ) (f : E → ℝ) (hf : ∀ x y (u v : ℝ), f (u • x + v • y) = u * f x + v * f y) :
    ConvexOn ℝ Set.univ (fun x ↦ c₁ * f x + c₀) :=
  ⟨convex_univ, fun x _ y _ u v _ _ huv ↦ by
    dsimp only [smul_eq_mul]; rw [hf x y u v, eq_sub_of_add_eq' huv]; exact le_of_eq (by ring)⟩

private lemma convexOn_univ_of_eq {E : Type*} [AddCommMonoid E] [Module ℝ E] {f g : E → ℝ}
    (hg : ConvexOn ℝ Set.univ g) (h : ∀ x, f x = g x) : ConvexOn ℝ Set.univ f :=
  funext h ▸ hg

private lemma log_sinr_eq {sigmaSq c₁ c₂ u v : ℝ} (hsigma : 0 < sigmaSq) (hc₁ : 0 < c₁)
    (hc₂ : 0 ≤ c₂) : Real.log c₁ + Real.log 2 * u - Real.log (sigmaSq + c₂ * (2 : ℝ) ^ v) =
      Real.log (c₁ * (2 : ℝ) ^ u / (sigmaSq + c₂ * (2 : ℝ) ^ v)) := by
  have hD := add_pos_of_pos_of_nonneg hsigma
    (mul_nonneg hc₂ (Real.rpow_pos_of_pos zero_lt_two v).le)
  rw [Real.log_div (mul_pos hc₁ (Real.rpow_pos_of_pos zero_lt_two u)).ne' hD.ne',
    Real.log_mul hc₁.ne' (Real.rpow_pos_of_pos zero_lt_two u).ne',
    Real.log_rpow zero_lt_two, mul_comm u (Real.log 2)]

variable {L : Type*} [Fintype L]

private lemma sum4_congr {f₁ f₂ : L → L → L → L → ℝ} (h : ∀ m n j i, f₁ m n j i = f₂ m n j i) :
    (∑ m, ∑ n, ∑ j, ∑ i, f₁ m n j i) = ∑ m, ∑ n, ∑ j, ∑ i, f₂ m n j i :=
  Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦
    Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ h m n j i

private lemma convexOn_univ_sum4 {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {f : L → L → L → L → E → ℝ} (hf : ∀ m n j i, ConvexOn ℝ Set.univ (f m n j i)) :
    ConvexOn ℝ Set.univ (fun x ↦ ∑ m, ∑ n, ∑ j, ∑ i, f m n j i x) :=
  convexOn_univ_finset_sum _ fun m _ ↦ convexOn_univ_finset_sum _ fun n _ ↦
    convexOn_univ_finset_sum _ fun j _ ↦ convexOn_univ_finset_sum _ fun i _ ↦ hf m n j i

/-- Natural-logarithm Bob convex DC component $\mathcal{F}_k(\tilde{\mathbf{P}})$. -/
noncomputable def dcTermBob (sigmaSq : ℝ) (alpha beta h : L → ℝ)
    (zB₀ : L × L → L × L → ℝ) (k : Fin 2) (tP : Fin 2 → L × L → ℝ) : ℝ :=
  -∑ m, ∑ n, ∑ j, ∑ i, beta m * alpha n * beta j * alpha i * (scaleOmega (zB₀ (i, j) (n, m)) *
    (Real.log (h i) + Real.log 2 * tP k (i, j) -
      Real.log (sigmaSq + h n * (2 : ℝ) ^ (tP (oppPlayer k) (n, m)))) +
    scaleOffsetNat (zB₀ (i, j) (n, m)))

/-- Natural-logarithm Eve convex DC component $\mathcal{H}_k(\tilde{\mathbf{P}})$ with repaired
state subscripts $(g_j, g_m)$. -/
noncomputable def dcTermEve (sigmaSq : ℝ) (alpha beta g : L → ℝ)
    (zE₀ : L × L → L × L → ℝ) (k : Fin 2) (tP : Fin 2 → L × L → ℝ) : ℝ :=
  -∑ m, ∑ n, ∑ j, ∑ i, beta m * alpha n * beta j * alpha i * (scaleOmega (zE₀ (i, j) (n, m)) *
    (Real.log (g j) + Real.log 2 * tP k (i, j) -
      Real.log (sigmaSq + g m * (2 : ℝ) ^ (tP (oppPlayer k) (n, m)))) +
    scaleOffsetNat (zE₀ (i, j) (n, m)))

/-- Natural-logarithm two-user DC objective $\sum_{k=1}^2 (\mathcal{F}_k - \mathcal{H}_k)$. -/
noncomputable def dcObjective (sigmaSq : ℝ) (alpha beta h g : L → ℝ)
    (zB₀ zE₀ : Fin 2 → L × L → L × L → ℝ) (tP : Fin 2 → L × L → ℝ) : ℝ :=
  ∑ k : Fin 2, (dcTermBob sigmaSq alpha beta h (zB₀ k) k tP -
    dcTermEve sigmaSq alpha beta g (zE₀ k) k tP)

/-- Base-2 Bob convex DC component $\mathcal{F}_k(\tilde{\mathbf{P}})$ in bits/s/Hz. -/
noncomputable def dcTermBobLog2 (sigmaSq : ℝ) (alpha beta h : L → ℝ)
    (zB₀ : L × L → L × L → ℝ) (k : Fin 2) (tP : Fin 2 → L × L → ℝ) : ℝ :=
  -∑ m, ∑ n, ∑ j, ∑ i, beta m * alpha n * beta j * alpha i * (scaleOmega (zB₀ (i, j) (n, m)) *
    (Real.logb 2 (h i) + tP k (i, j) -
      Real.logb 2 (sigmaSq + h n * (2 : ℝ) ^ (tP (oppPlayer k) (n, m)))) +
    scaleOffsetLog2 (zB₀ (i, j) (n, m)))

/-- Base-2 Eve convex DC component $\mathcal{H}_k(\tilde{\mathbf{P}})$ in bits/s/Hz. -/
noncomputable def dcTermEveLog2 (sigmaSq : ℝ) (alpha beta g : L → ℝ)
    (zE₀ : L × L → L × L → ℝ) (k : Fin 2) (tP : Fin 2 → L × L → ℝ) : ℝ :=
  -∑ m, ∑ n, ∑ j, ∑ i, beta m * alpha n * beta j * alpha i * (scaleOmega (zE₀ (i, j) (n, m)) *
    (Real.logb 2 (g j) + tP k (i, j) -
      Real.logb 2 (sigmaSq + g m * (2 : ℝ) ^ (tP (oppPlayer k) (n, m)))) +
    scaleOffsetLog2 (zE₀ (i, j) (n, m)))

/-- Base-2 two-user DC objective $\sum_{k=1}^2 (\mathcal{F}_k - \mathcal{H}_k)$ in bits/s/Hz. -/
noncomputable def dcObjectiveLog2 (sigmaSq : ℝ) (alpha beta h g : L → ℝ)
    (zB₀ zE₀ : Fin 2 → L × L → L × L → ℝ) (tP : Fin 2 → L × L → ℝ) : ℝ :=
  ∑ k : Fin 2, (dcTermBobLog2 sigmaSq alpha beta h (zB₀ k) k tP -
    dcTermEveLog2 sigmaSq alpha beta g (zE₀ k) k tP)

private lemma scale_logb_term_eq_div (w z c₁ t D : ℝ) :
    w * (scaleOmega z * (Real.logb 2 c₁ + t - Real.logb 2 D) + scaleOffsetLog2 z) =
      w * (scaleOmega z * (Real.log c₁ + Real.log 2 * t - Real.log D) + scaleOffsetNat z) /
        Real.log 2 := by
  rw [Real.logb, Real.logb, scaleOffsetLog2_eq_div_log_two]
  field_simp [(Real.log_pos one_lt_two).ne']

/-- Base-2 Bob DC component equals `dcTermBob` divided by $\ln 2$. -/
theorem dcTermBobLog2_eq_div_log_two (sigmaSq : ℝ) (alpha beta h : L → ℝ)
    (zB₀ : L × L → L × L → ℝ) (k : Fin 2) (tP : Fin 2 → L × L → ℝ) :
    dcTermBobLog2 sigmaSq alpha beta h zB₀ k tP =
      dcTermBob sigmaSq alpha beta h zB₀ k tP / Real.log 2 := by
  dsimp only [dcTermBobLog2, dcTermBob]; rw [neg_div]; congr 1; simp only [Finset.sum_div]
  exact sum4_congr fun _ _ _ _ ↦ scale_logb_term_eq_div _ _ _ _ _

/-- Base-2 Eve DC component equals `dcTermEve` divided by $\ln 2$. -/
theorem dcTermEveLog2_eq_div_log_two (sigmaSq : ℝ) (alpha beta g : L → ℝ)
    (zE₀ : L × L → L × L → ℝ) (k : Fin 2) (tP : Fin 2 → L × L → ℝ) :
    dcTermEveLog2 sigmaSq alpha beta g zE₀ k tP =
      dcTermEve sigmaSq alpha beta g zE₀ k tP / Real.log 2 := by
  dsimp only [dcTermEveLog2, dcTermEve]; rw [neg_div]; congr 1; simp only [Finset.sum_div]
  exact sum4_congr fun _ _ _ _ ↦ scale_logb_term_eq_div _ _ _ _ _

/-- Base-2 DC objective equals `dcObjective` divided by $\ln 2$. -/
theorem dcObjectiveLog2_eq_div_log_two (sigmaSq : ℝ) (alpha beta h g : L → ℝ)
    (zB₀ zE₀ : Fin 2 → L × L → L × L → ℝ) (tP : Fin 2 → L × L → ℝ) :
    dcObjectiveLog2 sigmaSq alpha beta h g zB₀ zE₀ tP =
      dcObjective sigmaSq alpha beta h g zB₀ zE₀ tP / Real.log 2 := by
  simp only [dcObjectiveLog2, dcObjective, dcTermBobLog2_eq_div_log_two,
    dcTermEveLog2_eq_div_log_two, ← sub_div, ← Finset.sum_div]

private lemma convexOn_dcTerm_generic {sigmaSq : ℝ} {w gain₁ gain₂ : L → L → L → L → ℝ}
    {z₀ : L × L → L × L → ℝ} (hsigma : 0 < sigmaSq)
    (hw : ∀ m n j i, 0 ≤ w m n j i) (hgain₂ : ∀ m n j i, 0 ≤ gain₂ m n j i)
    (hz : ∀ p q, 0 ≤ z₀ p q) (k l : Fin 2) (idx₂ : L → L → L → L → L × L) :
    ConvexOn ℝ Set.univ (fun tP : Fin 2 → L × L → ℝ ↦
      -∑ m, ∑ n, ∑ j, ∑ i, w m n j i * (scaleOmega (z₀ (i, j) (n, m)) *
        (Real.log (gain₁ m n j i) + Real.log 2 * tP k (i, j) -
          Real.log (sigmaSq + gain₂ m n j i * (2 : ℝ) ^ (tP l (idx₂ m n j i)))) +
        scaleOffsetNat (z₀ (i, j) (n, m)))) :=
  convexOn_univ_of_eq (convexOn_univ_sum4 fun m n j i ↦
    (convexOn_univ_const_mul (mul_nonneg (hw m n j i) (scaleOmega_nonneg (hz (i, j) (n, m))))
      (convexOn_univ_comp_affine _ (φ := fun tP : Fin 2 → L × L → ℝ ↦ tP l (idx₂ m n j i))
        (convexOn_log_add_mul_two_rpow hsigma (hgain₂ m n j i))
        fun _ _ _ _ _ ↦ by simp [smul_eq_mul])).add
      (convexOn_univ_affine_eval
        (-(w m n j i * (scaleOmega (z₀ (i, j) (n, m)) * Real.log (gain₁ m n j i) +
          scaleOffsetNat (z₀ (i, j) (n, m)))))
        (-(w m n j i * scaleOmega (z₀ (i, j) (n, m)) * Real.log 2))
        (fun tP : Fin 2 → L × L → ℝ ↦ tP k (i, j)) fun _ _ _ _ ↦ by simp [smul_eq_mul]))
    fun _ ↦ by
      simp only [← Finset.sum_neg_distrib]
      exact sum4_congr fun _ _ _ _ ↦ by dsimp only [Pi.add_apply]; ring

/-- Global convexity of `dcTermBob` on `(Fin 2 → L × L → ℝ)`. -/
theorem convexOn_dcTermBob {sigmaSq : ℝ} {alpha beta h : L → ℝ} {zB₀ : L × L → L × L → ℝ}
    (hsigma : 0 < sigmaSq) (ha : ∀ i, 0 ≤ alpha i) (hb : ∀ j, 0 ≤ beta j)
    (hh : ∀ i, 0 ≤ h i) (hz : ∀ p q, 0 ≤ zB₀ p q) (k : Fin 2) :
    ConvexOn ℝ Set.univ (dcTermBob sigmaSq alpha beta h zB₀ k) :=
  convexOn_dcTerm_generic hsigma
    (fun m n j i ↦ mul_nonneg (mul_nonneg (mul_nonneg (hb m) (ha n)) (hb j)) (ha i))
    (fun _ n _ _ ↦ hh n) hz k (oppPlayer k) (fun m n _ _ ↦ (n, m))

/-- Global convexity of `dcTermEve` on `(Fin 2 → L × L → ℝ)`. -/
theorem convexOn_dcTermEve {sigmaSq : ℝ} {alpha beta g : L → ℝ} {zE₀ : L × L → L × L → ℝ}
    (hsigma : 0 < sigmaSq) (ha : ∀ i, 0 ≤ alpha i) (hb : ∀ j, 0 ≤ beta j)
    (hg : ∀ j, 0 ≤ g j) (hz : ∀ p q, 0 ≤ zE₀ p q) (k : Fin 2) :
    ConvexOn ℝ Set.univ (dcTermEve sigmaSq alpha beta g zE₀ k) :=
  convexOn_dcTerm_generic hsigma
    (fun m n j i ↦ mul_nonneg (mul_nonneg (mul_nonneg (hb m) (ha n)) (hb j)) (ha i))
    (fun m _ _ _ ↦ hg m) hz k (oppPlayer k) (fun m n _ _ ↦ (n, m))

/-- Global convexity of `dcTermBobLog2` on `(Fin 2 → L × L → ℝ)`. -/
theorem convexOn_dcTermBobLog2 {sigmaSq : ℝ} {alpha beta h : L → ℝ} {zB₀ : L × L → L × L → ℝ}
    (hsigma : 0 < sigmaSq) (ha : ∀ i, 0 ≤ alpha i) (hb : ∀ j, 0 ≤ beta j)
    (hh : ∀ i, 0 ≤ h i) (hz : ∀ p q, 0 ≤ zB₀ p q) (k : Fin 2) :
    ConvexOn ℝ Set.univ (dcTermBobLog2 sigmaSq alpha beta h zB₀ k) :=
  convexOn_univ_of_eq (convexOn_univ_const_mul (inv_nonneg.mpr (Real.log_pos one_lt_two).le)
    (convexOn_dcTermBob hsigma ha hb hh hz k)) fun _ ↦ by
    rw [dcTermBobLog2_eq_div_log_two, div_eq_inv_mul]

/-- Global convexity of `dcTermEveLog2` on `(Fin 2 → L × L → ℝ)`. -/
theorem convexOn_dcTermEveLog2 {sigmaSq : ℝ} {alpha beta g : L → ℝ} {zE₀ : L × L → L × L → ℝ}
    (hsigma : 0 < sigmaSq) (ha : ∀ i, 0 ≤ alpha i) (hb : ∀ j, 0 ≤ beta j)
    (hg : ∀ j, 0 ≤ g j) (hz : ∀ p q, 0 ≤ zE₀ p q) (k : Fin 2) :
    ConvexOn ℝ Set.univ (dcTermEveLog2 sigmaSq alpha beta g zE₀ k) :=
  convexOn_univ_of_eq (convexOn_univ_const_mul (inv_nonneg.mpr (Real.log_pos one_lt_two).le)
    (convexOn_dcTermEve hsigma ha hb hg hz k)) fun _ ↦ by
    rw [dcTermEveLog2_eq_div_log_two, div_eq_inv_mul]

/-- Negated single-user DC difference `- (dcTermBob - dcTermEve)` agrees with
`twoUserDegradedAvgUtility` at the self-consistent expansion point `tP₀`. -/
theorem neg_dcTermBob_sub_dcTermEve_at_expansion {sigmaSq : ℝ} {alpha beta h g : L → ℝ}
    (hsigma : 0 < sigmaSq) (hh : ∀ i, 0 < h i) (hg : ∀ j, 0 < g j)
    (k : Fin 2) (tP₀ : Fin 2 → L × L → ℝ) :
    -(dcTermBob sigmaSq alpha beta h (sinrBob sigmaSq h tP₀ k) k tP₀ -
        dcTermEve sigmaSq alpha beta g (sinrEve sigmaSq g tP₀ k) k tP₀) =
      twoUserDegradedAvgUtility sigmaSq (productJointProb alpha beta)
        (productBobGain h) (productEveGain g) k (fun l p ↦ (2 : ℝ) ^ (tP₀ l p)) := by
  rw [← productTwoUserAvgUtility_eq_twoUserDegradedAvgUtility, productTwoUserAvgUtility_def]
  dsimp only [dcTermBob, dcTermEve]; rw [neg_sub, sub_neg_eq_add, add_comm, ← sub_eq_add_neg]
  simp only [← Finset.sum_sub_distrib]; refine sum4_congr fun m n j i ↦ ?_
  have htb := (scaleOmega_mul_log_add_offset_eq_iff (sinrBob_pos hsigma hh tP₀ k (i, j) (n, m))
    (sinrBob_pos hsigma hh tP₀ k (i, j) (n, m))).mpr rfl
  have hte := (scaleOmega_mul_log_add_offset_eq_iff (sinrEve_pos hsigma hg tP₀ k (i, j) (n, m))
    (sinrEve_pos hsigma hg tP₀ k (i, j) (n, m))).mpr rfl
  rw [log_sinr_eq hsigma (hh i) (hh n).le, log_sinr_eq hsigma (hg j) (hg m).le,
    ← sinrBob_def sigmaSq h tP₀ k (i, j) (n, m), ← sinrEve_def sigmaSq g tP₀ k (i, j) (n, m),
    htb, hte]
  simp only [degradedStateSecrecy_def, effectiveGain_def, sinrBob_def, sinrEve_def,
    div_mul_eq_mul_div]; ring

/-- Nonpositivity of `dcTermBob - dcTermEve` at `tP = 0` under weak degradedness at unit power. -/
theorem dcTermBob_sub_dcTermEve_nonpos_at_zero {sigmaSq : ℝ} {alpha beta h g : L → ℝ}
    (hsigma : 0 < sigmaSq) (ha : ∀ i, 0 ≤ alpha i) (hb : ∀ j, 0 ≤ beta j)
    (hh : ∀ i, 0 < h i) (hg : ∀ j, 0 < g j)
    (hdeg : ∀ i j n m, effectiveGain (g j) sigmaSq (g m) 1 ≤ effectiveGain (h i) sigmaSq (h n) 1)
    (k : Fin 2) : dcTermBob sigmaSq alpha beta h (sinrBob sigmaSq h 0 k) k 0 -
      dcTermEve sigmaSq alpha beta g (sinrEve sigmaSq g 0 k) k 0 ≤ 0 := by
  rw [← neg_nonneg, neg_dcTermBob_sub_dcTermEve_at_expansion hsigma hh hg k 0,
    ← productTwoUserAvgUtility_eq_twoUserDegradedAvgUtility, productTwoUserAvgUtility_def]
  refine Finset.sum_nonneg fun m _ ↦ Finset.sum_nonneg fun n _ ↦ Finset.sum_nonneg fun j _ ↦
    Finset.sum_nonneg fun i _ ↦ mul_nonneg
      (mul_nonneg (mul_nonneg (mul_nonneg (hb m) (ha n)) (hb j)) (ha i)) ?_
  simp only [Pi.zero_apply, Real.rpow_zero]
  exact degradedStateSecrecy_nonneg (effectiveGain_nonneg (hg j).le hsigma (hg m).le zero_le_one)
    (hdeg i j n m) zero_le_one

/-- Negated natural-logarithm DC objective `-dcObjective` agrees with
`twoUserDegradedSocialWelfare` at the self-consistent expansion point `tP₀`. -/
theorem neg_dcObjective_at_expansion {sigmaSq : ℝ} {alpha beta h g : L → ℝ}
    (hsigma : 0 < sigmaSq) (hh : ∀ i, 0 < h i) (hg : ∀ j, 0 < g j) (tP₀ : Fin 2 → L × L → ℝ) :
    -(dcObjective sigmaSq alpha beta h g
        (fun k ↦ sinrBob sigmaSq h tP₀ k) (fun k ↦ sinrEve sigmaSq g tP₀ k) tP₀) =
      twoUserDegradedSocialWelfare sigmaSq (productJointProb alpha beta)
        (productBobGain h) (productEveGain g) (fun l p ↦ (2 : ℝ) ^ (tP₀ l p)) := by
  rw [dcObjective, Fin.sum_univ_two, neg_add, twoUserDegradedSocialWelfare_eq_add,
    neg_dcTermBob_sub_dcTermEve_at_expansion hsigma hh hg 0 tP₀,
    neg_dcTermBob_sub_dcTermEve_at_expansion hsigma hh hg 1 tP₀]

/-- Negated base-2 DC objective `-dcObjectiveLog2` agrees with `twoUserSocialWelfareLog2` at any
degraded expansion point `tP₀`. -/
theorem neg_dcObjectiveLog2_at_expansion {sigmaSq : ℝ} {alpha beta h g : L → ℝ}
    (hsigma : 0 < sigmaSq) (hh : ∀ i, 0 < h i) (hg : ∀ j, 0 < g j) {tP₀ : Fin 2 → L × L → ℝ}
    (hdeg : ∀ k (p q : L × L),
      effectiveGain (g p.2) sigmaSq (g q.2) ((2 : ℝ) ^ (tP₀ (oppPlayer k) q)) ≤
        effectiveGain (h p.1) sigmaSq (h q.1) ((2 : ℝ) ^ (tP₀ (oppPlayer k) q))) :
    -(dcObjectiveLog2 sigmaSq alpha beta h g
        (fun k ↦ sinrBob sigmaSq h tP₀ k) (fun k ↦ sinrEve sigmaSq g tP₀ k) tP₀) =
      twoUserSocialWelfareLog2 sigmaSq (productJointProb alpha beta)
        (productBobGain h) (productEveGain g) (fun l p ↦ (2 : ℝ) ^ (tP₀ l p)) := by
  rw [dcObjectiveLog2_eq_div_log_two, ← neg_div, neg_dcObjective_at_expansion hsigma hh hg tP₀,
    twoUserSocialWelfareLog2_eq_div_log_two,
    twoUserSocialWelfare_eq_twoUserDegradedSocialWelfare
      (fun k p q ↦ by
        simp only [productEveGain_apply]
        exact effectiveGain_nonneg (hg p.2).le hsigma (hg q.2).le
          (Real.rpow_pos_of_pos zero_lt_two _).le)
      (fun k p q ↦ by simpa only [productEveGain_apply, productBobGain_apply] using hdeg k p q)
      (fun _ _ ↦ (Real.rpow_pos_of_pos zero_lt_two _).le)]

/-- Exact-Eve total log-sum-exp convex component
$\sum_{m,n,j,i} \beta_m \alpha_n \beta_j \alpha_i \ln(\sigma^2 + g_m 2^{\tilde{P}_{nm}^l} +
g_j 2^{\tilde{P}_{ij}^k})$. -/
noncomputable def dcExactEveTotal (sigmaSq : ℝ) (alpha beta g : L → ℝ)
    (k : Fin 2) (tP : Fin 2 → L × L → ℝ) : ℝ :=
  ∑ m, ∑ n, ∑ j, ∑ i, beta m * alpha n * beta j * alpha i *
    Real.log (sigmaSq + g m * (2 : ℝ) ^ (tP (oppPlayer k) (n, m)) + g j * (2 : ℝ) ^ (tP k (i, j)))

/-- Exact-Eve opponent-interference log-sum-exp convex component
$\sum_{m,n,j,i} \beta_m \alpha_n \beta_j \alpha_i \ln(\sigma^2 + g_m 2^{\tilde{P}_{nm}^l})$. -/
noncomputable def dcExactEveInterf (sigmaSq : ℝ) (alpha beta g : L → ℝ)
    (k : Fin 2) (tP : Fin 2 → L × L → ℝ) : ℝ :=
  ∑ m, ∑ n, ∑ j, ∑ i, beta m * alpha n * beta j * alpha i *
    Real.log (sigmaSq + g m * (2 : ℝ) ^ (tP (oppPlayer k) (n, m)))

/-- Both `dcExactEveTotal` and `dcExactEveInterf` are globally convex on
`(Fin 2 → L × L → ℝ)`. -/
theorem convexOn_dcExactEve_components {sigmaSq : ℝ} {alpha beta g : L → ℝ}
    (hsigma : 0 < sigmaSq) (ha : ∀ i, 0 ≤ alpha i) (hb : ∀ j, 0 ≤ beta j)
    (hg : ∀ j, 0 < g j) (k : Fin 2) :
    ConvexOn ℝ Set.univ (dcExactEveTotal sigmaSq alpha beta g k) ∧
      ConvexOn ℝ Set.univ (dcExactEveInterf sigmaSq alpha beta g k) :=
  ⟨convexOn_univ_sum4 fun m n j i ↦
    convexOn_univ_const_mul (mul_nonneg (mul_nonneg (mul_nonneg (hb m) (ha n)) (hb j)) (ha i))
      (convexOn_univ_comp_affine _
        (φ := fun tP : Fin 2 → L × L → ℝ ↦ (tP (oppPlayer k) (n, m), tP k (i, j)))
        (convexOn_log_add_two_mul_two_rpow hsigma (hg m) (hg j)) fun _ _ _ _ _ ↦ rfl),
   convexOn_univ_sum4 fun m n j i ↦
    convexOn_univ_const_mul (mul_nonneg (mul_nonneg (mul_nonneg (hb m) (ha n)) (hb j)) (ha i))
      (convexOn_univ_comp_affine _ (φ := fun tP : Fin 2 → L × L → ℝ ↦ tP (oppPlayer k) (n, m))
        (convexOn_log_add_mul_two_rpow hsigma (hg m).le) fun _ _ _ _ _ ↦ rfl)⟩

/-- Combining `dcTermBob` with `dcExactEveTotal - dcExactEveInterf` yields a genuine global DC
lower bound on `twoUserDegradedAvgUtility` for every expansion point `zB₀ > 0`. -/
theorem neg_dcTermBob_sub_dcExactEve_le {sigmaSq : ℝ} {alpha beta h g : L → ℝ}
    {zB₀ : L × L → L × L → ℝ} (hsigma : 0 < sigmaSq) (ha : ∀ i, 0 ≤ alpha i)
    (hb : ∀ j, 0 ≤ beta j) (hh : ∀ i, 0 < h i) (hg : ∀ j, 0 ≤ g j) (hz : ∀ p q, 0 < zB₀ p q)
    (k : Fin 2) (tP : Fin 2 → L × L → ℝ) :
    -(dcTermBob sigmaSq alpha beta h zB₀ k tP +
        (dcExactEveTotal sigmaSq alpha beta g k tP - dcExactEveInterf sigmaSq alpha beta g k tP)) ≤
      twoUserDegradedAvgUtility sigmaSq (productJointProb alpha beta)
        (productBobGain h) (productEveGain g) k (fun l p ↦ (2 : ℝ) ^ (tP l p)) := by
  have heve : dcExactEveTotal sigmaSq alpha beta g k tP -
      dcExactEveInterf sigmaSq alpha beta g k tP = ∑ m, ∑ n, ∑ j, ∑ i,
      beta m * alpha n * beta j * alpha i * Real.log (1 + g j * (2 : ℝ) ^ (tP k (i, j)) /
        (sigmaSq + g m * (2 : ℝ) ^ (tP (oppPlayer k) (n, m)))) := by
    dsimp only [dcExactEveTotal, dcExactEveInterf]; simp only [← Finset.sum_sub_distrib]
    refine sum4_congr fun m n j i ↦ ?_
    have hD := add_pos_of_pos_of_nonneg hsigma
      (mul_nonneg (hg m) (Real.rpow_pos_of_pos zero_lt_two (tP (oppPlayer k) (n, m))).le)
    have hDN := add_pos_of_pos_of_nonneg hD
      (mul_nonneg (hg j) (Real.rpow_pos_of_pos zero_lt_two (tP k (i, j))).le)
    rw [← mul_sub, ← Real.log_div hDN.ne' hD.ne']; congr 2; rw [add_div, div_self hD.ne']
  rw [← productTwoUserAvgUtility_eq_twoUserDegradedAvgUtility, productTwoUserAvgUtility_def, heve]
  dsimp only [dcTermBob]; rw [neg_add, neg_neg, ← sub_eq_add_neg]
  simp only [← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun m _ ↦ Finset.sum_le_sum fun n _ ↦
    Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun i _ ↦ ?_
  have hw := mul_nonneg (mul_nonneg (mul_nonneg (hb m) (ha n)) (hb j)) (ha i)
  have hscale := scaleOmega_mul_log_add_offset_le
    (sinrBob_pos hsigma hh tP k (i, j) (n, m)) (hz (i, j) (n, m))
  rw [sinrBob_def, ← log_sinr_eq hsigma (hh i) (hh n).le] at hscale
  simp only [degradedStateSecrecy_def, effectiveGain_def, div_mul_eq_mul_div]
  linarith [mul_le_mul_of_nonneg_left hscale hw]

/-- Strictly positive dyadic-power profiles in `dcTransformedBudgetSet` approximate
`socialOptimumRate` to arbitrary precision `ε > 0`. -/
theorem exists_strictlyPositive_max_approx [Nonempty L] {sigmaSq : ℝ} {alpha beta h g : L → ℝ}
    {pBar : Fin 2 → ℝ} (hp : ∀ k, 0 < pBar k) (ha : ∀ i, 0 < alpha i) (hb : ∀ j, 0 < beta j)
    (hsigma : 0 < sigmaSq) (hh : ∀ i, 0 ≤ h i) (hg : ∀ j, 0 ≤ g j) {ε : ℝ} (hε : 0 < ε) :
    ∃ tP ∈ dcTransformedBudgetSet alpha beta pBar,
      socialOptimumRate sigmaSq (productJointProb alpha beta) (productBobGain h)
          (productEveGain g) pBar - ε <
        twoUserSocialWelfare sigmaSq (productJointProb alpha beta) (productBobGain h)
          (productEveGain g) (fun k p ↦ (2 : ℝ) ^ (tP k p)) := by
  let gamma := productJointProb alpha beta
  have hgamma : ∀ p, 0 < gamma p := productJointProb_pos ha hb
  have hH : ∀ k p, 0 ≤ productBobGain h k p := fun _ p ↦ by rw [productBobGain_apply]; exact hh p.1
  have hG : ∀ k p, 0 ≤ productEveGain g k p := fun _ p ↦ by rw [productEveGain_apply]; exact hg p.2
  obtain ⟨Popt, hPopt, _, hval⟩ :=
    exists_achieves_socialOptimumRate (fun k ↦ (hp k).le) hgamma hsigma hH hG
  have hS : 0 < ∑ p : L × L, gamma p := Finset.sum_pos (fun p _ ↦ hgamma p) Finset.univ_nonempty
  let Punif : Fin 2 → L × L → ℝ := fun k _ ↦ pBar k / ∑ p : L × L, gamma p
  have hPunif : Punif ∈ avgPowerProfileSet gamma pBar := mem_avgPowerProfileSet_iff.mpr fun k ↦
    ⟨fun _ ↦ (div_pos (hp k) hS).le,
      by simp only [Punif, ← Finset.sum_mul]; rw [mul_div_cancel₀ _ hS.ne']⟩
  let seg : ℝ → (Fin 2 → L × L → ℝ) := fun s ↦ (1 - s) • Popt + s • Punif
  have hseg_cont : Continuous seg := ((continuous_const.sub continuous_id').smul
    continuous_const).add (continuous_id'.smul continuous_const)
  have hseg_mem : ∀ s ∈ Icc (0 : ℝ) 1, seg s ∈ avgPowerProfileSet gamma pBar := fun s hs ↦
    convex_avgPowerProfileSet gamma pBar hPopt hPunif (sub_nonneg.mpr hs.2) hs.1
      (sub_add_cancel 1 s)
  obtain ⟨δ, hδ, hclose⟩ := Metric.continuousWithinAt_iff.mp
    (((continuousOn_twoUserSocialWelfare pBar hsigma hH hG).comp hseg_cont.continuousOn hseg_mem) 0
      ⟨le_rfl, zero_le_one⟩) ε hε
  let s := min (1 / 2 : ℝ) (δ / 2)
  have hs_pos : 0 < s := lt_min (by norm_num) (half_pos hδ)
  have hs_lt1 : s < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hcv := changeOfVarsValid_logb (P := seg s) fun k p ↦ add_pos_of_nonneg_of_pos
    (mul_nonneg (sub_pos.mpr hs_lt1).le ((mem_avgPowerProfileSet_iff.mp hPopt k).1 p))
    (mul_pos hs_pos (div_pos (hp k) hS))
  refine ⟨fun k p ↦ Real.logb 2 (seg s k p), (mem_dcTransformedBudgetSet_iff_avgPowerProfileSet
    hcv).mpr (hseg_mem s ⟨hs_pos.le, hs_lt1.le⟩), ?_⟩
  rw [show (fun k p ↦ (2 : ℝ) ^ Real.logb 2 (seg s k p)) = seg s from
    funext fun k ↦ funext fun p ↦ (changeOfVarsValid_iff.mp hcv k p).symm]
  have hd := hclose ⟨hs_pos.le, hs_lt1.le⟩ (by
    rw [Real.dist_eq, sub_zero, abs_of_pos hs_pos]
    exact (min_le_right _ _).trans_lt (half_lt_self hδ))
  have h0 : twoUserSocialWelfare sigmaSq gamma (productBobGain h) (productEveGain g) (seg 0) =
      socialOptimumRate sigmaSq gamma (productBobGain h) (productEveGain g) pBar := by
    simpa [seg] using hval
  rw [Real.dist_eq] at hd; dsimp only [Function.comp_apply, gamma] at hd h0
  linarith [abs_lt.mp hd, h0]

/-- Variational equivalence: the infimum of `dcObjective` at the self-consistent SINR expansion
over `dcTransformedBudgetSet` equals `-socialOptimumRate`. -/
theorem exists_dcReformulation_min_eq_neg_socialOptimumRate [Nonempty L] {sigmaSq : ℝ}
    {alpha beta h g : L → ℝ} {pBar : Fin 2 → ℝ} (hp : ∀ k, 0 < pBar k)
    (ha : ∀ i, 0 < alpha i) (hb : ∀ j, 0 < beta j) (hsigma : 0 < sigmaSq)
    (hh : ∀ i, 0 < h i) (hg : ∀ j, 0 < g j)
    (hdeg : ∀ P ∈ avgPowerProfileSet (productJointProb alpha beta) pBar, ∀ k (p q : L × L),
      effectiveGain (g p.2) sigmaSq (g q.2) (P (oppPlayer k) q) ≤
        effectiveGain (h p.1) sigmaSq (h q.1) (P (oppPlayer k) q)) :
    ∃ Popt ∈ avgPowerProfileSet (productJointProb alpha beta) pBar,
      twoUserSocialWelfare sigmaSq (productJointProb alpha beta) (productBobGain h)
          (productEveGain g) Popt =
        socialOptimumRate sigmaSq (productJointProb alpha beta) (productBobGain h)
          (productEveGain g) pBar ∧
      sInf ((fun tP ↦ dcObjective sigmaSq alpha beta h g
          (fun k ↦ sinrBob sigmaSq h tP k) (fun k ↦ sinrEve sigmaSq g tP k) tP) ''
        dcTransformedBudgetSet alpha beta pBar) =
        -socialOptimumRate sigmaSq (productJointProb alpha beta) (productBobGain h)
          (productEveGain g) pBar := by
  let gamma := productJointProb alpha beta
  have hgamma : ∀ p, 0 < gamma p := productJointProb_pos ha hb
  have hH : ∀ k p, 0 ≤ productBobGain h k p := fun _ p ↦ by
    rw [productBobGain_apply]; exact (hh p.1).le
  have hG : ∀ k p, 0 ≤ productEveGain g k p := fun _ p ↦ by
    rw [productEveGain_apply]; exact (hg p.2).le
  obtain ⟨Popt, hPopt, _, hval⟩ :=
    exists_achieves_socialOptimumRate (fun k ↦ (hp k).le) hgamma hsigma hH hG
  refine ⟨Popt, hPopt, hval, ?_⟩
  let obj := fun tP : Fin 2 → L × L → ℝ ↦ dcObjective sigmaSq alpha beta h g
    (fun k ↦ sinrBob sigmaSq h tP k) (fun k ↦ sinrEve sigmaSq g tP k) tP
  let cOpt := socialOptimumRate sigmaSq gamma (productBobGain h) (productEveGain g) pBar
  have hmass : 0 < ∑ i : L, ∑ j : L, beta j * alpha i := Finset.sum_pos
    (fun i _ ↦ Finset.sum_pos (fun j _ ↦ mul_pos (hb j) (ha i)) Finset.univ_nonempty)
    Finset.univ_nonempty
  have hpt : ∀ tP ∈ dcTransformedBudgetSet alpha beta pBar,
      obj tP = -twoUserSocialWelfare sigmaSq gamma (productBobGain h) (productEveGain g)
        (fun k p ↦ (2 : ℝ) ^ (tP k p)) ∧ -cOpt ≤ obj tP := fun tP htP ↦ by
    have hPmem := (mem_dcTransformedBudgetSet_iff_avgPowerProfileSet
      (P := fun k p ↦ (2 : ℝ) ^ (tP k p)) (tP := tP)
      (changeOfVarsValid_iff.mpr fun _ _ ↦ rfl)).mp htP
    have heqW : obj tP = -twoUserSocialWelfare sigmaSq gamma (productBobGain h) (productEveGain g)
        (fun k p ↦ (2 : ℝ) ^ (tP k p)) := by
      rw [← neg_inj, neg_neg]; exact (neg_dcObjective_at_expansion hsigma hh hg tP).trans
        (twoUserSocialWelfare_eq_twoUserDegradedSocialWelfare
          (fun k p q ↦ by
            simp only [productEveGain_apply]
            exact effectiveGain_nonneg (hg p.2).le hsigma (hg q.2).le
              (Real.rpow_pos_of_pos zero_lt_two _).le)
          (fun k p q ↦ by
            simpa only [productEveGain_apply, productBobGain_apply] using hdeg _ hPmem k p q)
          (fun _ _ ↦ (Real.rpow_pos_of_pos zero_lt_two _).le)).symm
    exact ⟨heqW,
      heqW ▸ neg_le_neg (le_socialOptimumRate (fun k ↦ (hp k).le) hgamma hsigma hH hG hPmem)⟩
  refine le_antisymm (le_of_forall_pos_lt_add fun ε hε ↦ ?_)
    (le_csInf ((nonempty_dcTransformedBudgetSet hmass hp).image obj)
      fun _ ⟨tP, htP, hy⟩ ↦ hy ▸ (hpt tP htP).2)
  obtain ⟨tP, htP, happrox⟩ := exists_strictlyPositive_max_approx hp ha hb hsigma
    (fun i ↦ (hh i).le) (fun j ↦ (hg j).le) hε
  have hle : sInf (obj '' dcTransformedBudgetSet alpha beta pBar) ≤ obj tP :=
    csInf_le ⟨-cOpt, fun _ ⟨tP', htP', hy⟩ ↦ hy ▸ (hpt tP' htP').2⟩ ⟨tP, htP, rfl⟩
  linarith [(hpt tP htP).1, show cOpt - ε < _ from happrox]

/-- Literal Eve DC component printed with state subscripts $(g_i, g_n)$. -/
noncomputable def literalSubscriptDcTermEve (sigmaSq : ℝ) (alpha beta g : L → ℝ)
    (zE₀ : L × L → L × L → ℝ) (k : Fin 2) (tP : Fin 2 → L × L → ℝ) : ℝ :=
  -∑ m, ∑ n, ∑ j, ∑ i, beta m * alpha n * beta j * alpha i * (scaleOmega (zE₀ (i, j) (n, m)) *
    (Real.log (g i) + Real.log 2 * tP k (i, j) -
      Real.log (sigmaSq + g n * (2 : ℝ) ^ (tP (oppPlayer k) (n, m)))) +
    scaleOffsetNat (zE₀ (i, j) (n, m)))

end DCComponents

section ErrataAndWitnesses

/-- On the two-state ($L = 2$) channel `secVH`, `secVG`, `literalSubscriptDcTermEve` disagrees with
the repaired `dcTermEve`. -/
theorem secV_literalSubscript_dcTermEve_ne :
    literalSubscriptDcTermEve 1 secVAlpha secVBeta secVG (sinrEve 1 secVG 0 0) 0 0 ≠
      dcTermEve 1 secVAlpha secVBeta secVG (sinrEve 1 secVG 0 0) 0 0 := by
  refine ne_of_gt ?_; rw [← sub_pos]; dsimp only [literalSubscriptDcTermEve, dcTermEve]
  simp only [Fin.sum_univ_two, secVAlpha_zero, secVAlpha_one, secVBeta_zero, secVBeta_one,
    secVG_zero, secVG_one, sinrEve_def, scaleOmega_def, scaleOffsetNat_def, Pi.zero_apply,
    Real.rpow_zero, mul_zero, add_zero, mul_one]; norm_num only
  have h1 : Real.log (1 / 5 : ℝ) < Real.log (3 / 10) := Real.log_lt_log (by norm_num) (by norm_num)
  have h2 : Real.log (6 / 5 : ℝ) < Real.log (13 / 10) := Real.log_lt_log (by norm_num) (by norm_num)
  linarith

/-- Non-degenerate two-state ($L = 2$) counterexample with normalized probabilities
$\alpha = \beta = [1/2, 1/2]$, distinct strictly degraded gains $h = [20, 21]$, $g = [1/5, 1/4]$ on
`avgPowerProfileSet`, and feasible log-power profiles $\tilde{\mathbf{P}}_0 \equiv -2$,
$\tilde{\mathbf{P}} \equiv -1$ in `dcTransformedBudgetSet`, showing that `-dcObjective` strictly
exceeds `twoUserSocialWelfare` away from the expansion point $\tilde{\mathbf{P}}_0$. -/
theorem not_dcObjective_minorizer :
    let h : Fin 2 → ℝ := ![20, 21]
    let g : Fin 2 → ℝ := ![1 / 5, 1 / 4]
    let pBar : Fin 2 → ℝ := fun _ ↦ 1 / 2
    let tP₀ : Fin 2 → Fin 2 × Fin 2 → ℝ := fun _ _ ↦ -2
    let tP : Fin 2 → Fin 2 × Fin 2 → ℝ := fun _ _ ↦ -1
    (∑ i : Fin 2, secVAlpha i = 1) ∧ (∑ j : Fin 2, secVBeta j = 1) ∧
    (∀ P ∈ avgPowerProfileSet (productJointProb secVAlpha secVBeta) pBar,
      ∀ k (p q : Fin 2 × Fin 2),
        effectiveGain (productEveGain g k p) 1 (productEveGain g (oppPlayer k) q)
          (P (oppPlayer k) q) <
        effectiveGain (productBobGain h k p) 1 (productBobGain h (oppPlayer k) q)
          (P (oppPlayer k) q)) ∧
    tP₀ ∈ dcTransformedBudgetSet secVAlpha secVBeta pBar ∧
    tP ∈ dcTransformedBudgetSet secVAlpha secVBeta pBar ∧
    twoUserSocialWelfare 1 (productJointProb secVAlpha secVBeta)
        (productBobGain h) (productEveGain g) (fun k p ↦ (2 : ℝ) ^ (tP k p)) <
      -(dcObjective 1 secVAlpha secVBeta h g
        (fun k ↦ sinrBob 1 h tP₀ k) (fun k ↦ sinrEve 1 g tP₀ k) tP) := by
  intro h g pBar tP₀ tP
  have hh_pos : ∀ i, 0 < h i := fun i ↦ by fin_cases i <;> simp [h]
  have hg_pos : ∀ j, 0 < g j := fun j ↦ by fin_cases j <;> simp [g]
  have hdeg : ∀ P ∈ avgPowerProfileSet (productJointProb secVAlpha secVBeta) pBar,
      ∀ k (p q : Fin 2 × Fin 2),
        effectiveGain (productEveGain g k p) 1 (productEveGain g (oppPlayer k) q)
          (P (oppPlayer k) q) <
        effectiveGain (productBobGain h k p) 1 (productBobGain h (oppPlayer k) q)
          (P (oppPlayer k) q) := by
    intro P hP k p q
    have hPopp := (mem_avgPowerProfileSet_iff.mp hP) (oppPlayer k)
    have hnn : 0 ≤ P (oppPlayer k) q := hPopp.1 q
    have hwt : productJointProb secVAlpha secVBeta q = 1 / 4 := by
      rcases q with ⟨n, m⟩; rw [productJointProb_apply]
      fin_cases n <;> fin_cases m <;> simp <;> norm_num
    have hle2 : P (oppPlayer k) q ≤ 2 := by
      have h1 := (Finset.single_le_sum (fun r _ ↦ mul_nonneg
        (productJointProb_pos secVAlpha_pos secVBeta_pos r).le (hPopp.1 r))
        (Finset.mem_univ q)).trans hPopp.2
      rw [hwt] at h1; dsimp [pBar] at h1; linarith
    simp only [productEveGain_apply, productBobGain_apply, effectiveGain_def]
    have hg_ub : g p.2 / (1 + g q.2 * P (oppPlayer k) q) ≤ 1 / 4 := by
      have hgp : g p.2 ≤ 1 / 4 := by rcases p with ⟨i, j⟩; fin_cases j <;> simp [g]; norm_num
      exact (div_le_self (hg_pos p.2).le (le_add_of_nonneg_right
        (mul_nonneg (hg_pos q.2).le hnn))).trans hgp
    have hh_lb : 20 / 43 ≤ h p.1 / (1 + h q.1 * P (oppPlayer k) q) := by
      have hhp : 20 ≤ h p.1 := by rcases p with ⟨i, j⟩; fin_cases i <;> simp [h]; norm_num
      have hhq : h q.1 ≤ 21 := by rcases q with ⟨n, m⟩; fin_cases n <;> simp [h]; norm_num
      have hden_ub : 1 + h q.1 * P (oppPlayer k) q ≤ 43 := by
        have := mul_le_mul hhq hle2 hnn (by norm_num); linarith
      have hden_pos : 0 < 1 + h q.1 * P (oppPlayer k) q :=
        add_pos_of_pos_of_nonneg one_pos (mul_nonneg (hh_pos q.1).le hnn)
      calc (20 / 43 : ℝ) ≤ h p.1 / 43 := div_le_div_of_nonneg_right hhp (by norm_num)
        _ ≤ h p.1 / (1 + h q.1 * P (oppPlayer k) q) :=
            div_le_div_of_nonneg_left (hh_pos p.1).le hden_pos hden_ub
    linarith
  have htP₀_mem : tP₀ ∈ dcTransformedBudgetSet secVAlpha secVBeta pBar := by
    rw [mem_dcTransformedBudgetSet_iff]; intro _
    rw [mem_expAvgPowerSet_iff]; simp [Fin.sum_univ_two, tP₀, pBar]; norm_num
  have htP_mem : tP ∈ dcTransformedBudgetSet secVAlpha secVBeta pBar := by
    rw [mem_dcTransformedBudgetSet_iff]; intro _
    rw [mem_expAvgPowerSet_iff]; simp [Fin.sum_univ_two, tP, pBar]; norm_num
  refine ⟨by simp [Fin.sum_univ_two]; norm_num, by simp [Fin.sum_univ_two]; norm_num,
    hdeg, htP₀_mem, htP_mem, ?_⟩
  have hP_mem := (mem_dcTransformedBudgetSet_iff_avgPowerProfileSet
    (P := fun k p ↦ (2 : ℝ) ^ (tP k p)) (tP := tP)
    (changeOfVarsValid_iff.mpr fun _ _ ↦ rfl)).mp htP_mem
  rw [twoUserSocialWelfare_eq_log_sinr (changeOfVarsValid_iff.mpr fun _ _ ↦ rfl)
    (fun k p q ↦ effectiveGain_nonneg (hg_pos p.2).le one_pos (hg_pos q.2).le
      (Real.rpow_pos_of_pos zero_lt_two _).le)
    (fun k p q ↦ by
      simpa only [productEveGain_apply, productBobGain_apply] using (hdeg _ hP_mem k p q).le)]
  have hdc : -(dcObjective 1 secVAlpha secVBeta h g
      (fun k ↦ sinrBob 1 h tP₀ k) (fun k ↦ sinrEve 1 g tP₀ k) tP) =
      ∑ k : Fin 2, ∑ m : Fin 2, ∑ n : Fin 2, ∑ j : Fin 2, ∑ i : Fin 2,
        secVBeta m * secVAlpha n * secVBeta j * secVAlpha i *
          ((scaleOmega (sinrBob 1 h tP₀ k (i, j) (n, m)) *
              Real.log (sinrBob 1 h tP k (i, j) (n, m)) +
              scaleOffsetNat (sinrBob 1 h tP₀ k (i, j) (n, m))) -
            (scaleOmega (sinrEve 1 g tP₀ k (i, j) (n, m)) *
              Real.log (sinrEve 1 g tP k (i, j) (n, m)) +
              scaleOffsetNat (sinrEve 1 g tP₀ k (i, j) (n, m)))) := by
    rw [dcObjective, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [dcTermBob, dcTermEve]
    rw [neg_sub, sub_neg_eq_add, add_comm, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [log_sinr_eq one_pos (hh_pos i) (hh_pos n).le, log_sinr_eq one_pos (hg_pos j) (hg_pos m).le]
    simp only [sinrBob_def, sinrEve_def]; ring
  rw [hdc]
  refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun k _ ↦
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun m _ ↦
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun n _ ↦
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ ↦
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ ?_
  have hw_pos : 0 < secVBeta m * secVAlpha n * secVBeta j * secVAlpha i :=
    mul_pos (mul_pos (mul_pos (secVBeta_pos m) (secVAlpha_pos n)) (secVBeta_pos j))
      (secVAlpha_pos i)
  refine mul_lt_mul_of_pos_left ?_ hw_pos
  have hbob_ub : Real.log (1 + sinrBob 1 h tP k (i, j) (n, m)) -
      (scaleOmega (sinrBob 1 h tP₀ k (i, j) (n, m)) * Real.log (sinrBob 1 h tP k (i, j) (n, m)) +
        scaleOffsetNat (sinrBob 1 h tP₀ k (i, j) (n, m))) < 1 / 250 := by
    refine (scale_gap_le_sq (sinrBob_pos one_pos hh_pos tP k (i, j) (n, m))
      (sinrBob_pos one_pos hh_pos tP₀ k (i, j) (n, m))).trans_lt ?_
    fin_cases i <;> fin_cases n <;> simp only [sinrBob_def, h, tP, tP₀] <;> norm_num
  have heve_lb : 1 / 250 < Real.log (1 + sinrEve 1 g tP k (i, j) (n, m)) -
      (scaleOmega (sinrEve 1 g tP₀ k (i, j) (n, m)) * Real.log (sinrEve 1 g tP k (i, j) (n, m)) +
        scaleOffsetNat (sinrEve 1 g tP₀ k (i, j) (n, m))) := by
    have hle_z : sinrEve 1 g tP₀ k (i, j) (n, m) ≤ sinrEve 1 g tP k (i, j) (n, m) := by
      fin_cases j <;> fin_cases m <;> simp only [sinrEve_def, g, tP, tP₀] <;> norm_num
    refine lt_of_lt_of_le ?_ (scale_gap_ge_pade (sinrEve_pos one_pos hg_pos tP₀ k (i, j) (n, m))
      hle_z)
    fin_cases j <;> fin_cases m <;> simp only [sinrEve_def, g, tP, tP₀] <;> norm_num
  linarith

/-- Joint efficiency and DC non-vacuity witness on the two-state ($L = 2$) channel `secVH`, `secVG`
for $0 < \overline{P} \le 1/4$. -/
theorem secV_dc_and_poa_nonvacuity {pBar : ℝ} (hpBar : 0 < pBar) (hpLe : pBar ≤ 1 / 4) :
    let gamma := productJointProb secVAlpha secVBeta
    let hGain := productBobGain secVH
    let gGain := productEveGain secVG
    let tP₀ : Fin 2 → Fin 2 × Fin 2 → ℝ := fun _ _ ↦ Real.logb 2 pBar
    0 < socialOptimumRate 1 gamma hGain gGain (fun _ ↦ pBar) ∧
    0 < bePriceOfAnarchy 1 gamma hGain gGain (fun _ ↦ pBar) ∧
    bePriceOfAnarchy 1 gamma hGain gGain (fun _ ↦ pBar) ≤ 1 ∧
    (ConvexOn ℝ Set.univ (dcTermBobLog2 1 secVAlpha secVBeta secVH (sinrBob 1 secVH tP₀ 0) 0) ∧
     ConvexOn ℝ Set.univ (dcTermEveLog2 1 secVAlpha secVBeta secVG (sinrEve 1 secVG tP₀ 0) 0)) ∧
    ((dcTransformedBudgetSet secVAlpha secVBeta (fun _ ↦ pBar)).Nonempty ∧
     Convex ℝ (dcTransformedBudgetSet secVAlpha secVBeta (fun _ ↦ pBar)) ∧
     expAvgPowerNonnegSet secVAlpha secVBeta pBar = ∅) ∧
    sInf ((fun tP ↦ dcObjective 1 secVAlpha secVBeta secVH secVG
        (fun k ↦ sinrBob 1 secVH tP k) (fun k ↦ sinrEve 1 secVG tP k) tP) ''
      dcTransformedBudgetSet secVAlpha secVBeta (fun _ ↦ pBar)) =
      -socialOptimumRate 1 gamma hGain gGain (fun _ ↦ pBar) := by
  intro gamma hGain gGain tP₀
  have hgamma_pos : ∀ p, 0 < gamma p := productJointProb_pos secVAlpha_pos secVBeta_pos
  have hH_nn : ∀ k p, 0 ≤ hGain k p := fun _ p ↦ by
    dsimp only [hGain]; rw [productBobGain_apply]; exact (secVH_pos p.1).le
  have hG_nn : ∀ k p, 0 ≤ gGain k p := fun _ p ↦ by
    dsimp only [gGain]; rw [productEveGain_apply]; exact (secVG_pos p.2).le
  have hdeg_strict : ∀ P ∈ avgPowerProfileSet gamma (fun _ ↦ pBar), ∀ k (p q : Fin 2 × Fin 2),
      effectiveGain (gGain k p) 1 (gGain (oppPlayer k) q) (P (oppPlayer k) q) <
        effectiveGain (hGain k p) 1 (hGain (oppPlayer k) q) (P (oppPlayer k) q) :=
    fun P hP k p q ↦ by
      simpa only [gGain, hGain, productEveGain_apply, productBobGain_apply] using
        secV_strictDegraded_of_pBar_le hpLe ((mem_avgPowerProfileSet_iff.mp hP) (oppPlayer k))
          p.1 p.2 q.1 q.2
  have hcOpt_pos := socialOptimumRate_pos (fun _ ↦ hpBar.le) (Or.inl hpBar) hgamma_pos one_pos
    hH_nn hG_nn fun _ p ↦ by
      simp only [gGain, hGain, productEveGain_apply, productBobGain_apply]
      rcases p with ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp <;> norm_num
  have hsum1 : ∑ i : Fin 2, ∑ j : Fin 2, secVBeta j * secVAlpha i = 1 := by
    simp only [Fin.sum_univ_two, secVAlpha_zero, secVAlpha_one, secVBeta_zero, secVBeta_one]
    norm_num
  obtain ⟨_, _, _, hsInf⟩ := exists_dcReformulation_min_eq_neg_socialOptimumRate
    (fun _ ↦ hpBar) secVAlpha_pos secVBeta_pos one_pos secVH_pos secVG_pos fun P hP k p q ↦ by
      simpa only [gGain, hGain, productEveGain_apply, productBobGain_apply] using
        (hdeg_strict P hP k p q).le
  exact ⟨hcOpt_pos,
    bePriceOfAnarchy_pos (fun _ ↦ hpBar.le) (Or.inl hpBar) hgamma_pos one_pos hH_nn hG_nn
      hdeg_strict,
    bePriceOfAnarchy_le_one (fun _ ↦ hpBar.le) hgamma_pos one_pos hH_nn hG_nn hcOpt_pos,
    ⟨convexOn_dcTermBobLog2 one_pos (fun i ↦ (secVAlpha_pos i).le) (fun j ↦ (secVBeta_pos j).le)
      (fun i ↦ (secVH_pos i).le) (fun p q ↦ (sinrBob_pos one_pos secVH_pos tP₀ 0 p q).le) 0,
     convexOn_dcTermEveLog2 one_pos (fun i ↦ (secVAlpha_pos i).le) (fun j ↦ (secVBeta_pos j).le)
      (fun j ↦ (secVG_pos j).le) (fun p q ↦ (sinrEve_pos one_pos secVG_pos tP₀ 0 p q).le) 0⟩,
    ⟨nonempty_dcTransformedBudgetSet (by linarith [hsum1]) (fun _ ↦ hpBar),
     convex_dcTransformedBudgetSet (fun i ↦ (secVAlpha_pos i).le) (fun j ↦ (secVBeta_pos j).le) _,
     empty_expAvgPowerNonnegSet_of_lt (fun i ↦ (secVAlpha_pos i).le)
       (fun j ↦ (secVBeta_pos j).le) hsum1 (by linarith)⟩, hsInf⟩

end ErrataAndWitnesses

end Papers.arxiv_2306_09209

end
