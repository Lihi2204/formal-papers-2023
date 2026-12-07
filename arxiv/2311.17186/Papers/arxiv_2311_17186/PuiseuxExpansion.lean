module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sören von der Gracht, Eddie Nijholt, Bob
   Rink, "Higher order interactions lead to "reluctant" synchrony breaking", arXiv:2311.17186,
   https://arxiv.org/abs/2311.17186, DOI: https://doi.org/10.1098/rspa.2023.0945. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Leading-Power Asymptotics and Real-Exponent Grid Expansions

Develops leading-power asymptotics $X(\lambda) \sim \lambda^p$ as $\lambda \to 0^+$, finite
real-exponent grids $\Upsilon \subseteq (0, \bar{p}]$, additive monoid closure, grid-series
expansions with unique coefficients, polynomial substitution closure, and series truncations
$[w(\lambda)]_{\le q}$ and $[w(\lambda)]_{< q}$ for Section 4 of Sören von der Gracht, Eddie
Nijholt, and Bob Rink, *Higher order interactions lead to "reluctant" synchrony breaking*
(`arXiv:2311.17186v3`).

## Main declarations

- **Leading-power asymptotics (`HasAsymptoticPower`)**: `Hypernetwork.HasAsymptoticPower`,
  `Hypernetwork.hasAsymptoticPower_iff_tendsto_div`, `Hypernetwork.HasAsymptoticPower.exp_unique`,
  `Hypernetwork.HasAsymptoticPower.coeff_unique`, `Hypernetwork.HasAsymptoticPower.const_mul`,
  `Hypernetwork.HasAsymptoticPower.neg`, `Hypernetwork.HasAsymptoticPower.mul`,
  `Hypernetwork.HasAsymptoticPower.finset_prod`,
  `Hypernetwork.HasAsymptoticPower.congr_add_isLittleO`,
  `Hypernetwork.HasAsymptoticPower.congr_eventuallyEq`, `Hypernetwork.HasAsymptoticPower.isBigO`,
  `Hypernetwork.HasAsymptoticPower.tendsto_zero`,
  `Hypernetwork.not_hasAsymptoticPower_of_isBigO_gt`.
- **Exponent grids, monoid closure, expansions, and truncations**: `Hypernetwork.IsExponentGrid`,
  `Hypernetwork.IsClosedExponentGrid`, `Hypernetwork.exists_closedExponentGrid_superset`,
  `Hypernetwork.exists_gap_of_isClosedExponentGrid`, `Hypernetwork.HasGridExpansion`,
  `Hypernetwork.gridCoeff_unique`, `Hypernetwork.gridCoeff`, `Hypernetwork.gridSupport`,
  `Hypernetwork.truncLe`, `Hypernetwork.truncLt`, `Hypernetwork.nextGridExp`,
  `Hypernetwork.HasGridExpansion.mvPolynomial_zero_const`,
  `Hypernetwork.HasGridExpansion.hasAsymptoticPower_of_nonempty_supp`.

## Source correspondence

Corresponds to Section 4 (lines 453–482 and 588–628) of `main.tex`:
- `\label{differ4nces}`: `Hypernetwork.HasAsymptoticPower`.
- `\label{eq:formalpowerseries}` and `\label{ex:suminvofupsilon}`:
  `Hypernetwork.IsExponentGrid`, `Hypernetwork.IsClosedExponentGrid`,
  `Hypernetwork.exists_closedExponentGrid_superset`,
  `Hypernetwork.exists_gap_of_isClosedExponentGrid`,
  `Hypernetwork.HasGridExpansion`, `Hypernetwork.gridCoeff`, `Hypernetwork.truncLe`,
  `Hypernetwork.truncLt`, `Hypernetwork.nextGridExp`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset Asymptotics
open scoped Topology BigOperators

namespace Papers.arxiv_2311_17186.Hypernetwork

/-! ### Leading-Power Asymptotics as $\lambda \to 0^+$ -/

section AsymptoticPower

private lemma tendsto_rpow_nhdsGT_zero {r : ℝ} (hr : 0 < r) :
    Tendsto (fun lam : ℝ ↦ lam ^ r) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  simpa [Real.zero_rpow hr.ne'] using
    (Real.continuousAt_rpow_const 0 r (Or.inr hr.le)).tendsto.mono_left nhdsWithin_le_nhds

private lemma eventually_pos_nhdsGT_zero : ∀ᶠ lam : ℝ in 𝓝[>] (0 : ℝ), 0 < lam :=
  eventually_mem_nhdsWithin

private lemma eventually_rpow_ne_zero (p : ℝ) : ∀ᶠ lam : ℝ in 𝓝[>] (0 : ℝ), lam ^ p ≠ 0 :=
  eventually_pos_nhdsGT_zero.mono fun _ hlam ↦ (Real.rpow_pos_of_pos hlam p).ne'

private lemma isLittleO_rpow_of_lt {p q : ℝ} (hpq : p < q) :
    (fun lam : ℝ ↦ lam ^ q) =o[𝓝[>] (0 : ℝ)] (fun lam : ℝ ↦ lam ^ p) :=
  isLittleO_of_tendsto' ((eventually_rpow_ne_zero p).mono fun _ hne h0 ↦ absurd h0 hne)
    ((tendsto_rpow_nhdsGT_zero (sub_pos.mpr hpq)).congr' <|
      eventually_pos_nhdsGT_zero.mono fun _ hlam ↦ Real.rpow_sub hlam q p)

private lemma isBigO_rpow_of_le {p q : ℝ} (hpq : p ≤ q) :
    (fun lam : ℝ ↦ lam ^ q) =O[𝓝[>] (0 : ℝ)] (fun lam : ℝ ↦ lam ^ p) :=
  hpq.eq_or_lt.elim (fun h ↦ h ▸ isBigO_refl _ _) fun hlt ↦ (isLittleO_rpow_of_lt hlt).isBigO

/-- Leading-power asymptotic $X(\lambda) \sim \lambda^p$ ($X - A\lambda^p = o(\lambda^p)$). -/
def HasAsymptoticPower (X : ℝ → ℝ) (p : ℝ) : Prop :=
  ∃ A : ℝ, A ≠ 0 ∧ (fun lam : ℝ ↦ X lam - A * lam ^ p) =o[𝓝[>] (0 : ℝ)] (fun lam : ℝ ↦ lam ^ p)
lemma hasAsymptoticPower_def (X : ℝ → ℝ) (p : ℝ) :
    HasAsymptoticPower X p = ∃ A : ℝ, A ≠ 0 ∧
      (fun lam : ℝ ↦ X lam - A * lam ^ p) =o[𝓝[>] (0 : ℝ)] (fun lam : ℝ ↦ lam ^ p) := rfl
@[simp, grind =] lemma hasAsymptoticPower_iff {X : ℝ → ℝ} {p : ℝ} :
    HasAsymptoticPower X p ↔ ∃ A : ℝ, A ≠ 0 ∧
      (fun lam : ℝ ↦ X lam - A * lam ^ p) =o[𝓝[>] (0 : ℝ)] (fun lam : ℝ ↦ lam ^ p) := Iff.rfl

/-- Limit characterization of `HasAsymptoticPower X p` via $X(\lambda) / \lambda^p \to A \ne 0$. -/
theorem hasAsymptoticPower_iff_tendsto_div {X : ℝ → ℝ} {p : ℝ} :
    HasAsymptoticPower X p ↔
      ∃ A : ℝ, A ≠ 0 ∧ Tendsto (fun lam : ℝ ↦ X lam / lam ^ p) (𝓝[>] (0 : ℝ)) (𝓝 A) := by
  rw [hasAsymptoticPower_iff]; refine exists_congr fun A ↦ and_congr_right fun _ ↦ ?_
  rw [isLittleO_iff_tendsto' ((eventually_rpow_ne_zero p).mono fun _ hne h0 ↦ absurd h0 hne)]
  have heq : (fun lam : ℝ ↦ (X lam - A * lam ^ p) / lam ^ p) =ᶠ[𝓝[>] (0 : ℝ)]
      (fun lam : ℝ ↦ X lam / lam ^ p - A) := (eventually_rpow_ne_zero p).mono fun _ hne ↦ by
    dsimp only; rw [sub_div, mul_div_cancel_right₀ A hne]
  rw [tendsto_congr' heq, tendsto_sub_nhds_zero_iff]

/-- Any function with asymptotic power $p$ satisfies $X(\lambda) = O(\lambda^p)$. -/
theorem HasAsymptoticPower.isBigO {X : ℝ → ℝ} {p : ℝ} (h : HasAsymptoticPower X p) :
    X =O[𝓝[>] (0 : ℝ)] (fun lam : ℝ ↦ lam ^ p) :=
  let ⟨A, _, hA⟩ := h
  (hA.isBigO.add ((isBigO_refl (fun lam : ℝ ↦ lam ^ p) _).const_mul_left A)).congr_left
    fun lam ↦ sub_add_cancel (X lam) (A * lam ^ p)

/-- If $X(\lambda) = O(\lambda^q)$ with $p < q$, then `¬ HasAsymptoticPower X p`. -/
theorem not_hasAsymptoticPower_of_isBigO_gt {X : ℝ → ℝ} {p q : ℝ}
    (hO : X =O[𝓝[>] (0 : ℝ)] (fun lam : ℝ ↦ lam ^ q)) (hpq : p < q) : ¬ HasAsymptoticPower X p := by
  intro h; obtain ⟨A, hA, ht⟩ := hasAsymptoticPower_iff_tendsto_div.mp h
  exact hA (tendsto_nhds_unique ht
    (hO.trans_isLittleO (isLittleO_rpow_of_lt hpq)).tendsto_div_nhds_zero)

/-- Uniqueness of the leading exponent in `HasAsymptoticPower`. -/
theorem HasAsymptoticPower.exp_unique {X : ℝ → ℝ} {p₁ p₂ : ℝ}
    (h₁ : HasAsymptoticPower X p₁) (h₂ : HasAsymptoticPower X p₂) : p₁ = p₂ := by
  rcases lt_trichotomy p₁ p₂ with hlt | rfl | hgt
  · exact absurd h₁ (not_hasAsymptoticPower_of_isBigO_gt h₂.isBigO hlt)
  · rfl
  · exact absurd h₂ (not_hasAsymptoticPower_of_isBigO_gt h₁.isBigO hgt)

/-- Uniqueness of the leading asymptotic coefficient at exponent $p$ along $\mathcal{N}_{>0}(0)$. -/
theorem HasAsymptoticPower.coeff_unique {X : ℝ → ℝ} {p A₁ A₂ : ℝ}
    (h₁ : (fun lam : ℝ ↦ X lam - A₁ * lam ^ p) =o[𝓝[>] (0 : ℝ)] (fun lam : ℝ ↦ lam ^ p))
    (h₂ : (fun lam : ℝ ↦ X lam - A₂ * lam ^ p) =o[𝓝[>] (0 : ℝ)] (fun lam : ℝ ↦ lam ^ p)) :
    A₁ = A₂ := by
  have hdiff : (fun lam : ℝ ↦ (A₂ - A₁) * lam ^ p) =o[𝓝[>] (0 : ℝ)] (fun lam : ℝ ↦ lam ^ p) :=
    (h₁.sub h₂).congr_left fun _ ↦ by ring
  have hconst : Tendsto (fun _ : ℝ ↦ A₂ - A₁) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    hdiff.tendsto_div_nhds_zero.congr' ((eventually_rpow_ne_zero p).mono fun _ hne ↦
      mul_div_cancel_right₀ (A₂ - A₁) hne)
  exact (sub_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds hconst)).symm

/-- Nonzero scalar multiple of an asymptotic power preserves the exponent $p$. -/
theorem HasAsymptoticPower.const_mul {X : ℝ → ℝ} {p c : ℝ}
    (h : HasAsymptoticPower X p) (hc : c ≠ 0) : HasAsymptoticPower (fun lam : ℝ ↦ c * X lam) p :=
  let ⟨A, hA, ho⟩ := h
  ⟨c * A, mul_ne_zero hc hA, (ho.const_mul_left c).congr_left fun _ ↦ by ring⟩

/-- Negation preserves `HasAsymptoticPower` with the same exponent $p$. -/
theorem HasAsymptoticPower.neg {X : ℝ → ℝ} {p : ℝ} (h : HasAsymptoticPower X p) :
    HasAsymptoticPower (fun lam : ℝ ↦ -X lam) p := by
  simpa only [neg_one_mul] using h.const_mul (neg_ne_zero.mpr one_ne_zero)

/-- Product of functions with asymptotic powers $p_1$ and $p_2$ has asymptotic power $p_1 + p_2$. -/
theorem HasAsymptoticPower.mul {X₁ X₂ : ℝ → ℝ} {p₁ p₂ : ℝ}
    (h₁ : HasAsymptoticPower X₁ p₁) (h₂ : HasAsymptoticPower X₂ p₂) :
    HasAsymptoticPower (fun lam : ℝ ↦ X₁ lam * X₂ lam) (p₁ + p₂) := by
  obtain ⟨A₁, hA₁, ht₁⟩ := hasAsymptoticPower_iff_tendsto_div.mp h₁
  obtain ⟨A₂, hA₂, ht₂⟩ := hasAsymptoticPower_iff_tendsto_div.mp h₂
  refine hasAsymptoticPower_iff_tendsto_div.mpr ⟨A₁ * A₂, mul_ne_zero hA₁ hA₂, ?_⟩
  refine (ht₁.mul ht₂).congr' (eventually_pos_nhdsGT_zero.mono fun lam hlam ↦ ?_)
  dsimp only; rw [Real.rpow_add hlam p₁ p₂, mul_div_mul_comm]

/-- A pure power term $A \lambda^p$ with $A \ne 0$ has asymptotic power $p$. -/
theorem hasAsymptoticPower_const_mul_rpow {A : ℝ} (hA : A ≠ 0) (p : ℝ) :
    HasAsymptoticPower (fun lam : ℝ ↦ A * lam ^ p) p :=
  ⟨A, hA, by simpa only [sub_self] using isLittleO_zero (fun lam : ℝ ↦ lam ^ p) (𝓝[>] (0 : ℝ))⟩

/-- Finite product of functions with asymptotic powers $p_i$ has asymptotic power $\sum_i p_i$. -/
theorem HasAsymptoticPower.finset_prod {ι : Type*} (s : Finset ι) {X : ι → ℝ → ℝ} {p : ι → ℝ}
    (h : ∀ i ∈ s, HasAsymptoticPower (X i) (p i)) :
    HasAsymptoticPower (fun lam : ℝ ↦ ∏ i ∈ s, X i lam) (∑ i ∈ s, p i) := by
  induction s using Finset.cons_induction with
  | empty => simpa only [prod_empty, sum_empty, Real.rpow_zero, one_mul] using
      hasAsymptoticPower_const_mul_rpow one_ne_zero 0
  | cons a s _ ih => simp only [prod_cons, sum_cons]
                     exact (h a (mem_cons_self a s)).mul (ih fun i hi ↦ h i (mem_cons_of_mem hi))

/-- Adding an $o(\lambda^p)$ perturbation preserves `HasAsymptoticPower` at exponent $p$. -/
theorem HasAsymptoticPower.congr_add_isLittleO {X Y : ℝ → ℝ} {p : ℝ}
    (hY : Y =o[𝓝[>] (0 : ℝ)] (fun lam : ℝ ↦ lam ^ p)) :
    HasAsymptoticPower (fun lam : ℝ ↦ X lam + Y lam) p ↔ HasAsymptoticPower X p :=
  ⟨fun ⟨A, hA, ho⟩ ↦ ⟨A, hA, (ho.sub hY).congr_left fun _ ↦ by ring⟩,
   fun ⟨A, hA, ho⟩ ↦ ⟨A, hA, (ho.add hY).congr_left fun _ ↦ by ring⟩⟩

/-- Eventual equality along $\mathcal{N}_{>0}(0)$ transfers `HasAsymptoticPower`. -/
theorem HasAsymptoticPower.congr_eventuallyEq {X₁ X₂ : ℝ → ℝ} {p : ℝ}
    (h : HasAsymptoticPower X₁ p) (heq : X₁ =ᶠ[𝓝[>] (0 : ℝ)] X₂) : HasAsymptoticPower X₂ p :=
  let ⟨A, hA, ho⟩ := h
  ⟨A, hA, ho.congr' (heq.mono fun _ hlam ↦ by dsimp only; rw [hlam]) EventuallyEq.rfl⟩

/-- Eventual equality along $\mathcal{N}_{>0}(0)$ gives an equivalence on `HasAsymptoticPower`. -/
theorem hasAsymptoticPower_congr_eventuallyEq {X₁ X₂ : ℝ → ℝ} {p : ℝ}
    (heq : X₁ =ᶠ[𝓝[>] (0 : ℝ)] X₂) : HasAsymptoticPower X₁ p ↔ HasAsymptoticPower X₂ p :=
  ⟨fun h ↦ h.congr_eventuallyEq heq, fun h ↦ h.congr_eventuallyEq heq.symm⟩

/-- A function with strictly positive asymptotic power $p > 0$ tends to $0$ as $\lambda \to 0^+$. -/
theorem HasAsymptoticPower.tendsto_zero {X : ℝ → ℝ} {p : ℝ}
    (h : HasAsymptoticPower X p) (hp : 0 < p) : Tendsto X (𝓝[>] (0 : ℝ)) (𝓝 0) :=
  h.isBigO.trans_tendsto (tendsto_rpow_nhdsGT_zero hp)

end AsymptoticPower

/-! ### Finite Real-Exponent Grids, Monoid Closure, Expansions, and Truncations -/

section ExponentGridDefs

/-- Finite positive exponent grid $\Upsilon \subseteq (0, \bar{p}]$. -/
def IsExponentGrid (Υ : Finset ℝ) (pBar : ℝ) : Prop := ∀ p ∈ Υ, 0 < p ∧ p ≤ pBar
lemma isExponentGrid_def (Υ : Finset ℝ) (pBar : ℝ) :
    IsExponentGrid Υ pBar = (∀ p ∈ Υ, 0 < p ∧ p ≤ pBar) := rfl
@[simp, grind =] lemma isExponentGrid_iff {Υ : Finset ℝ} {pBar : ℝ} :
    IsExponentGrid Υ pBar ↔ ∀ p ∈ Υ, 0 < p ∧ p ≤ pBar := Iff.rfl

/-- Additive monoid-closed exponent grid $\Upsilon \subseteq (0, \bar{p}]$. -/
def IsClosedExponentGrid (Υ : Finset ℝ) (pBar : ℝ) : Prop :=
  IsExponentGrid Υ pBar ∧
    (∀ p ∈ Υ, ∀ q ∈ Υ, p + q ≤ pBar → p + q ∈ Υ) ∧ (1 ≤ pBar → (1 : ℝ) ∈ Υ)
lemma isClosedExponentGrid_def (Υ : Finset ℝ) (pBar : ℝ) :
    IsClosedExponentGrid Υ pBar = (IsExponentGrid Υ pBar ∧
      (∀ p ∈ Υ, ∀ q ∈ Υ, p + q ≤ pBar → p + q ∈ Υ) ∧ (1 ≤ pBar → (1 : ℝ) ∈ Υ)) := rfl
@[simp, grind =] lemma isClosedExponentGrid_iff {Υ : Finset ℝ} {pBar : ℝ} :
    IsClosedExponentGrid Υ pBar ↔ IsExponentGrid Υ pBar ∧
      (∀ p ∈ Υ, ∀ q ∈ Υ, p + q ≤ pBar → p + q ∈ Υ) ∧ (1 ≤ pBar → (1 : ℝ) ∈ Υ) := Iff.rfl

private noncomputable def gridSumLayer (Υ₁ : Finset ℝ) (pBar : ℝ) : ℕ → Finset ℝ
  | 0 => {0}
  | k + 1 => (((gridSumLayer Υ₁ pBar k) ×ˢ Υ₁).image fun pq ↦ pq.1 + pq.2).filter (· ≤ pBar)

private lemma gridSumLayer_bounds {Υ₁ : Finset ℝ} {pBar pMin : ℝ}
    (hpBar : 0 ≤ pBar) (hpMin : ∀ p ∈ Υ₁, pMin ≤ p) :
    ∀ (k : ℕ) (x : ℝ), x ∈ gridSumLayer Υ₁ pBar k → (k : ℝ) * pMin ≤ x ∧ x ≤ pBar
  | 0, x, hx => by rw [Finset.mem_singleton.mp hx]; exact ⟨by simp, hpBar⟩
  | k + 1, x, hx => by
    rcases Finset.mem_filter.mp hx with ⟨himg, hxle⟩
    rcases Finset.mem_image.mp himg with ⟨⟨a, b⟩, hab, rfl⟩
    rcases Finset.mem_product.mp hab with ⟨ha, hb⟩
    refine ⟨?_, hxle⟩; push_cast
    linarith [(gridSumLayer_bounds hpBar hpMin k a ha).1, hpMin b hb]

private lemma gridSumLayer_add {Υ₁ : Finset ℝ} {pBar : ℝ} (hpos : ∀ p ∈ Υ₁, 0 < p) :
    ∀ (m : ℕ) {y : ℝ}, y ∈ gridSumLayer Υ₁ pBar m →
      ∀ {k : ℕ} {x : ℝ}, x ∈ gridSumLayer Υ₁ pBar k →
        x + y ≤ pBar → x + y ∈ gridSumLayer Υ₁ pBar (k + m)
  | 0, y, hy, _, _, hx, _ => by rw [Finset.mem_singleton.mp hy]; simpa using hx
  | m + 1, y, hy, k, x, hx, hxy => by
    rcases Finset.mem_filter.mp hy with ⟨himg, _⟩
    rcases Finset.mem_image.mp himg with ⟨⟨a, b⟩, hab, rfl⟩
    rcases Finset.mem_product.mp hab with ⟨ha, hb⟩
    have hxa : x + a ∈ gridSumLayer Υ₁ pBar (k + m) :=
      gridSumLayer_add hpos m ha hx (by linarith [hpos b hb])
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_image.mpr ⟨(x + a, b), Finset.mem_product.mpr ⟨hxa, hb⟩, by ring⟩, by linarith⟩

/-- Every finite exponent grid $\Upsilon_0 \subseteq (0, \bar{p}]$ ($\bar{p} > 0$) embeds into a
finite closed exponent grid $\Upsilon \subseteq (0, \bar{p}]$. -/
theorem exists_closedExponentGrid_superset {Υ₀ : Finset ℝ} {pBar : ℝ}
    (hΥ₀ : IsExponentGrid Υ₀ pBar) (hpBar : 0 < pBar) :
    ∃ Υ : Finset ℝ, Υ₀ ⊆ Υ ∧ IsClosedExponentGrid Υ pBar := by
  let Υ₁ : Finset ℝ := if 1 ≤ pBar then insert 1 Υ₀ else Υ₀
  have hsub₁ : Υ₀ ⊆ Υ₁ := fun p hp ↦ by dsimp only [Υ₁]; split_ifs <;> simp [hp]
  have hΥ₁ : IsExponentGrid Υ₁ pBar := by
    intro p hp; dsimp only [Υ₁] at hp; split_ifs at hp with h1
    · exact (Finset.mem_insert.mp hp).elim (fun h ↦ h ▸ ⟨zero_lt_one, h1⟩) (hΥ₀ p)
    · exact hΥ₀ p hp
  by_cases hne : Υ₁.Nonempty
  · let pMin : ℝ := Υ₁.min' hne
    have hpMin_pos : 0 < pMin := (hΥ₁ pMin (Finset.min'_mem Υ₁ hne)).1
    have hpMin_le : ∀ p ∈ Υ₁, pMin ≤ p := fun p hp ↦ Finset.min'_le Υ₁ p hp
    obtain ⟨M₀, hM₀⟩ := exists_nat_gt (pBar / pMin)
    let M : ℕ := M₀ + 1
    have hM_gt : pBar < (M : ℝ) * pMin := (div_lt_iff₀ hpMin_pos).mp (by push_cast [M]; linarith)
    let Υ : Finset ℝ := (Finset.Icc 1 M).biUnion (gridSumLayer Υ₁ pBar)
    have hlayer_le_M : ∀ {k : ℕ} {x : ℝ}, x ∈ gridSumLayer Υ₁ pBar k → k ≤ M := by
      intro k x hx; by_contra hgt
      have hbd := gridSumLayer_bounds hpBar.le hpMin_le k x hx
      have hMk : (M : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Nat.le_of_lt (Nat.lt_of_not_ge hgt))
      linarith [mul_le_mul_of_nonneg_right hMk hpMin_pos.le, hbd.1, hbd.2]
    have hsub_Υ₁ : Υ₁ ⊆ Υ := fun p hp ↦ Finset.mem_biUnion.mpr
      ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, Finset.mem_filter.mpr
        ⟨Finset.mem_image.mpr ⟨(0, p), Finset.mem_product.mpr ⟨Finset.mem_singleton_self 0, hp⟩,
          zero_add p⟩, (hΥ₁ p hp).2⟩⟩
    refine ⟨Υ, hsub₁.trans hsub_Υ₁, ?_, ?_, fun h1 ↦ hsub_Υ₁ (by simp [Υ₁, h1])⟩
    · intro x hx; rcases Finset.mem_biUnion.mp hx with ⟨k, hkIcc, hxk⟩
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hkIcc).1
      have hbd := gridSumLayer_bounds hpBar.le hpMin_le k x hxk
      exact ⟨by linarith [mul_le_mul_of_nonneg_right hk1 hpMin_pos.le], hbd.2⟩
    · intro x hx y hy hxy
      rcases Finset.mem_biUnion.mp hx with ⟨k, hkIcc, hxk⟩
      rcases Finset.mem_biUnion.mp hy with ⟨m, hmIcc, hym⟩
      have hsum_mem := gridSumLayer_add (fun p hp ↦ (hΥ₁ p hp).1) m hym hxk hxy
      have hk1 := (Finset.mem_Icc.mp hkIcc).1; have hm1 := (Finset.mem_Icc.mp hmIcc).1
      exact Finset.mem_biUnion.mpr
        ⟨k + m, Finset.mem_Icc.mpr ⟨by omega, hlayer_le_M hsum_mem⟩, hsum_mem⟩
  · have h1not : ¬ 1 ≤ pBar := fun h1 ↦ hne ⟨1, by simp [Υ₁, h1]⟩
    have hΥ₀_empty := Finset.subset_empty.mp (Finset.not_nonempty_iff_eq_empty.mp hne ▸ hsub₁)
    exact ⟨∅, by simp [hΥ₀_empty], by simp [IsExponentGrid], by simp, fun h1 ↦ absurd h1 h1not⟩

/-- Uniform spectral gap above $\bar{p}$ for a closed exponent grid with $\bar{p} > 0$. -/
theorem exists_gap_of_isClosedExponentGrid {Υ : Finset ℝ} {pBar : ℝ}
    (hΥ : IsClosedExponentGrid Υ pBar) (hpBar : 0 < pBar) :
    ∃ δ : ℝ, 0 < δ ∧ (∀ p ∈ Υ, ∀ q ∈ Υ, pBar < p + q → pBar + δ ≤ p + q) ∧
      (pBar < 1 → pBar + δ ≤ 1) := by
  let S₁ : Finset ℝ := ((Υ ×ˢ Υ).image fun pq ↦ pq.1 + pq.2).filter (pBar < ·)
  let S : Finset ℝ := if pBar < 1 then insert 1 S₁ else S₁
  have hS_gt : ∀ s ∈ S, pBar < s := by
    intro s hs; dsimp only [S] at hs; split_ifs at hs with h1
    · exact (Finset.mem_insert.mp hs).elim (fun h ↦ h ▸ h1) fun hs₁ ↦ (Finset.mem_filter.mp hs₁).2
    · exact (Finset.mem_filter.mp hs).2
  by_cases hSne : S.Nonempty
  · let s₀ : ℝ := S.min' hSne
    refine ⟨s₀ - pBar, sub_pos.mpr (hS_gt s₀ (Finset.min'_mem S hSne)), ?_,
      fun h1 ↦ by linarith [Finset.min'_le S 1 (by simp [S, h1])]⟩
    intro p hp q hq hpq
    have hmem₁ : p + q ∈ S₁ := Finset.mem_filter.mpr
      ⟨Finset.mem_image.mpr ⟨(p, q), Finset.mem_product.mpr ⟨hp, hq⟩, rfl⟩, hpq⟩
    have hmem : p + q ∈ S := by dsimp only [S]; split_ifs <;> simp [hmem₁]
    linarith [Finset.min'_le S (p + q) hmem]
  · have h1le : 1 ≤ pBar := le_of_not_gt fun hlt ↦ hSne ⟨1, by simp [S, hlt]⟩
    refine ⟨pBar + 1, add_pos hpBar (hΥ.1 1 (hΥ.2.2 h1le)).1, ?_,
      fun h ↦ absurd h (not_lt_of_ge h1le)⟩
    intro p hp q hq hpq
    exact False.elim <| hSne ⟨p + q, by
      simp only [S, ite_eq_right (not_lt_of_ge h1le)]
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_image.mpr ⟨(p, q), Finset.mem_product.mpr ⟨hp, hq⟩, rfl⟩, hpq⟩⟩

/-- Nonempty finite sums $\le \bar{p}$ of elements in a closed exponent grid lie in $\Upsilon$. -/
theorem IsClosedExponentGrid.nonempty_sum_mem {ι : Type*} {Υ : Finset ℝ} {pBar : ℝ}
    (hΥ : IsClosedExponentGrid Υ pBar) {s : Finset ι} (hs : s.Nonempty) {f : ι → ℝ}
    (hf : ∀ i ∈ s, f i ∈ Υ) (hsum : ∑ i ∈ s, f i ≤ pBar) : ∑ i ∈ s, f i ∈ Υ := by
  induction s using Finset.cons_induction with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | cons a t _ ih =>
    rcases t.eq_empty_or_nonempty with rfl | htne
    · simpa using hf a (Finset.mem_cons_self a ∅)
    · rw [Finset.sum_cons] at hsum ⊢
      have ha_mem : f a ∈ Υ := hf a (Finset.mem_cons_self a t)
      have ht_mem : ∑ i ∈ t, f i ∈ Υ := ih htne
        (fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)) (by linarith [(hΥ.1 (f a) ha_mem).1])
      exact hΥ.2.1 (f a) ha_mem (∑ i ∈ t, f i) ht_mem hsum

/-- Finite real-exponent expansion $w(\lambda) = \sum_{p \in \Upsilon} A_p \lambda^p +
O(\lambda^{\bar{p} + \varepsilon})$ along $\mathcal{N}_{>0}(0)$. -/
def HasGridExpansion (Υ : Finset ℝ) (pBar : ℝ) (w : ℝ → ℝ) : Prop :=
  IsExponentGrid Υ pBar ∧ ∃ (A : ℝ → ℝ) (ε : ℝ), 0 < ε ∧
    (fun lam : ℝ ↦ w lam - ∑ p ∈ Υ, A p * lam ^ p) =O[𝓝[>] (0 : ℝ)] (fun lam ↦ lam ^ (pBar + ε))
lemma hasGridExpansion_def (Υ : Finset ℝ) (pBar : ℝ) (w : ℝ → ℝ) :
    HasGridExpansion Υ pBar w = (IsExponentGrid Υ pBar ∧ ∃ (A : ℝ → ℝ) (ε : ℝ), 0 < ε ∧
      (fun lam : ℝ ↦ w lam - ∑ p ∈ Υ, A p * lam ^ p) =O[𝓝[>] (0 : ℝ)]
        (fun lam ↦ lam ^ (pBar + ε))) := rfl
@[simp, grind =] lemma hasGridExpansion_iff {Υ : Finset ℝ} {pBar : ℝ} {w : ℝ → ℝ} :
    HasGridExpansion Υ pBar w ↔ IsExponentGrid Υ pBar ∧ ∃ (A : ℝ → ℝ) (ε : ℝ), 0 < ε ∧
      (fun lam : ℝ ↦ w lam - ∑ p ∈ Υ, A p * lam ^ p) =O[𝓝[>] (0 : ℝ)]
        (fun lam ↦ lam ^ (pBar + ε)) := Iff.rfl

private lemma isLittleO_sum_sub_min {Υ : Finset ℝ} {B : ℝ → ℝ}
    (hS : (Υ.filter fun p ↦ B p ≠ 0).Nonempty) :
    let p₀ := (Υ.filter fun p ↦ B p ≠ 0).min' hS
    (fun lam : ℝ ↦ (∑ p ∈ Υ, B p * lam ^ p) - B p₀ * lam ^ p₀) =o[𝓝[>] (0 : ℝ)]
      (fun lam : ℝ ↦ lam ^ p₀) := by
  intro p₀; let S := Υ.filter fun p ↦ B p ≠ 0
  have heq_sum : ∀ lam : ℝ, ∑ p ∈ Υ, B p * lam ^ p = ∑ p ∈ S, B p * lam ^ p := fun lam ↦
    (Finset.sum_subset (Finset.filter_subset _ Υ) fun p hp hnot ↦ by
      have hz : B p = 0 := not_not.mp fun hne ↦ hnot (Finset.mem_filter.mpr ⟨hp, hne⟩)
      simp [hz]).symm
  have htail : (fun lam : ℝ ↦ ∑ p ∈ S.erase p₀, B p * lam ^ p) =o[𝓝[>] (0 : ℝ)]
      (fun lam : ℝ ↦ lam ^ p₀) :=
    IsLittleO.fun_sum fun p hp ↦ by
      rcases Finset.mem_erase.mp hp with ⟨hpne, hpS⟩
      have hlt : p₀ < p := lt_of_le_of_ne (Finset.min'_le S p hpS) hpne.symm
      exact (isLittleO_rpow_of_lt hlt).const_mul_left _
  refine htail.congr_left fun lam ↦ ?_
  rw [heq_sum lam, ← Finset.add_sum_erase S (fun p ↦ B p * lam ^ p) (Finset.min'_mem S hS)]; ring

/-- Uniqueness of grid expansion coefficients over $\Upsilon \subseteq (0, \bar{p}]$. -/
theorem gridCoeff_unique {Υ : Finset ℝ} {pBar : ℝ} (hΥ : IsExponentGrid Υ pBar)
    {w A₁ A₂ : ℝ → ℝ} {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂)
    (h₁ : (fun lam : ℝ ↦ w lam - ∑ p ∈ Υ, A₁ p * lam ^ p) =O[𝓝[>] (0 : ℝ)]
      (fun lam ↦ lam ^ (pBar + ε₁)))
    (h₂ : (fun lam : ℝ ↦ w lam - ∑ p ∈ Υ, A₂ p * lam ^ p) =O[𝓝[>] (0 : ℝ)]
      (fun lam ↦ lam ^ (pBar + ε₂))) : ∀ p ∈ Υ, A₁ p = A₂ p := by
  let ε : ℝ := min ε₁ ε₂; have hε : 0 < ε := lt_min hε₁ hε₂
  have hO₁ := h₁.trans (isBigO_rpow_of_le (p := pBar + ε) (by linarith [min_le_left ε₁ ε₂]))
  have hO₂ := h₂.trans (isBigO_rpow_of_le (p := pBar + ε) (by linarith [min_le_right ε₁ ε₂]))
  let B : ℝ → ℝ := fun p ↦ A₂ p - A₁ p
  have hdiff : (fun lam : ℝ ↦ ∑ p ∈ Υ, B p * lam ^ p) =O[𝓝[>] (0 : ℝ)]
      (fun lam ↦ lam ^ (pBar + ε)) := (hO₁.sub hO₂).congr_left fun lam ↦ by
    have hsub : w lam - ∑ p ∈ Υ, A₁ p * lam ^ p - (w lam - ∑ p ∈ Υ, A₂ p * lam ^ p) =
        ∑ p ∈ Υ, A₂ p * lam ^ p - ∑ p ∈ Υ, A₁ p * lam ^ p := by ring
    rw [hsub, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun p _ ↦ (sub_mul (A₂ p) (A₁ p) (lam ^ p)).symm
  by_cases hS : (Υ.filter fun p ↦ B p ≠ 0).Nonempty
  · let p₀ : ℝ := (Υ.filter fun p ↦ B p ≠ 0).min' hS
    rcases Finset.mem_filter.mp (Finset.min'_mem _ hS) with ⟨hp₀Υ, hp₀ne⟩
    exact False.elim <| not_hasAsymptoticPower_of_isBigO_gt hdiff
      (by linarith [(hΥ p₀ hp₀Υ).2]) ⟨B p₀, hp₀ne, isLittleO_sum_sub_min hS⟩
  · intro p hp
    exact (sub_eq_zero.mp (not_not.mp fun hne ↦ hS ⟨p, Finset.mem_filter.mpr ⟨hp, hne⟩⟩)).symm

/-- Canonical expansion coefficient $A_p$ of $w$ over $(\Upsilon, \bar{p})$ ($0$ off $\Upsilon$). -/
noncomputable def gridCoeff (Υ : Finset ℝ) (pBar : ℝ) (w : ℝ → ℝ) (p : ℝ) : ℝ := by
  classical
  exact if p ∈ Υ then if hw : HasGridExpansion Υ pBar w then Classical.choose hw.2 p else 0 else 0
lemma gridCoeff_def (Υ : Finset ℝ) (pBar : ℝ) (w : ℝ → ℝ) (p : ℝ)
    [Decidable (HasGridExpansion Υ pBar w)] :
    gridCoeff Υ pBar w p = if p ∈ Υ then
      if hw : HasGridExpansion Υ pBar w then Classical.choose hw.2 p else 0 else 0 := by
  rw [gridCoeff]; split_ifs with hp <;> congr
@[simp] lemma gridCoeff_of_notMem {Υ : Finset ℝ} {pBar : ℝ} {w : ℝ → ℝ} {p : ℝ} (hp : p ∉ Υ) :
    gridCoeff Υ pBar w p = 0 := by classical rw [gridCoeff_def, ite_eq_right hp]

/-- Support $\{p \in \Upsilon \mid \mathrm{gridCoeff}\,\Upsilon\,\bar{p}\,w\,p \ne 0\}$. -/
noncomputable def gridSupport (Υ : Finset ℝ) (pBar : ℝ) (w : ℝ → ℝ) : Finset ℝ :=
  Υ.filter fun p ↦ gridCoeff Υ pBar w p ≠ 0
lemma gridSupport_def (Υ : Finset ℝ) (pBar : ℝ) (w : ℝ → ℝ) :
    gridSupport Υ pBar w = Υ.filter fun p ↦ gridCoeff Υ pBar w p ≠ 0 := rfl
@[simp, grind =] lemma mem_gridSupport_iff {Υ : Finset ℝ} {pBar : ℝ} {w : ℝ → ℝ} {p : ℝ} :
    p ∈ gridSupport Υ pBar w ↔ p ∈ Υ ∧ gridCoeff Υ pBar w p ≠ 0 := Finset.mem_filter

/-- Weakly truncated series $[w]_{\le q} = \sum_{p \in \Upsilon,\, p \le q} A_p \lambda^p$. -/
noncomputable def truncLe (Υ : Finset ℝ) (pBar : ℝ) (w : ℝ → ℝ) (q lam : ℝ) : ℝ :=
  ∑ p ∈ Υ.filter (· ≤ q), gridCoeff Υ pBar w p * lam ^ p
lemma truncLe_def (Υ : Finset ℝ) (pBar : ℝ) (w : ℝ → ℝ) (q lam : ℝ) :
    truncLe Υ pBar w q lam = ∑ p ∈ Υ.filter (· ≤ q), gridCoeff Υ pBar w p * lam ^ p := rfl

/-- Strictly truncated series $[w]_{< q} = \sum_{p \in \Upsilon,\, p < q} A_p \lambda^p$. -/
noncomputable def truncLt (Υ : Finset ℝ) (pBar : ℝ) (w : ℝ → ℝ) (q lam : ℝ) : ℝ :=
  ∑ p ∈ Υ.filter (· < q), gridCoeff Υ pBar w p * lam ^ p
lemma truncLt_def (Υ : Finset ℝ) (pBar : ℝ) (w : ℝ → ℝ) (q lam : ℝ) :
    truncLt Υ pBar w q lam = ∑ p ∈ Υ.filter (· < q), gridCoeff Υ pBar w p * lam ^ p := rfl

/-- Next grid exponent $q^+ = \min \{p \in \Upsilon \mid q < p\}$ (or $\bar{p}$ if empty). -/
noncomputable def nextGridExp (Υ : Finset ℝ) (pBar q : ℝ) : ℝ :=
  if h : (Υ.filter (q < ·)).Nonempty then (Υ.filter (q < ·)).min' h else pBar
lemma nextGridExp_def (Υ : Finset ℝ) (pBar q : ℝ) :
    nextGridExp Υ pBar q =
      if h : (Υ.filter (q < ·)).Nonempty then (Υ.filter (q < ·)).min' h else pBar := rfl

end ExponentGridDefs

section GridCalculus

variable {Υ : Finset ℝ} {pBar : ℝ}

/-- Any valid expansion coefficient family $A$ agrees on $\Upsilon$ with `gridCoeff Υ pBar w`. -/
theorem HasGridExpansion.gridCoeff_eq {w A : ℝ → ℝ} {ε : ℝ} (hw : HasGridExpansion Υ pBar w)
    (hε : 0 < ε) (hO : (fun lam : ℝ ↦ w lam - ∑ p ∈ Υ, A p * lam ^ p) =O[𝓝[>] (0 : ℝ)]
      (fun lam ↦ lam ^ (pBar + ε))) {p : ℝ} (hp : p ∈ Υ) :
    gridCoeff Υ pBar w p = A p := by
  classical rw [gridCoeff_def, ite_eq_left hp, dite_eq_left hw]
  obtain ⟨ε₀, hε₀, hO₀⟩ := Classical.choose_spec hw.2
  exact gridCoeff_unique hw.1 hε₀ hε hO₀ hO p hp

/-- Canonical remainder estimate for `HasGridExpansion` using `gridCoeff Υ pBar w`. -/
theorem HasGridExpansion.exists_isBigO_gridCoeff {w : ℝ → ℝ} (hw : HasGridExpansion Υ pBar w) :
    ∃ ε : ℝ, 0 < ε ∧ (fun lam : ℝ ↦ w lam - ∑ p ∈ Υ, gridCoeff Υ pBar w p * lam ^ p) =O[𝓝[>] 0]
      (fun lam ↦ lam ^ (pBar + ε)) := by
  obtain ⟨A, ε, hε, hO⟩ := hw.2
  exact ⟨ε, hε, hO.congr_left fun lam ↦
    congrArg (w lam - ·) (Finset.sum_congr rfl fun p hp ↦ by rw [hw.gridCoeff_eq hε hO hp])⟩

private lemma hasGridExpansion_of_isBigO (hΥ : IsExponentGrid Υ pBar) {w : ℝ → ℝ} {ε : ℝ}
    (hε : 0 < ε) (hO : w =O[𝓝[>] (0 : ℝ)] (fun lam ↦ lam ^ (pBar + ε))) :
    HasGridExpansion Υ pBar w := ⟨hΥ, fun _ ↦ 0, ε, hε, hO.congr_left fun _ ↦ by simp⟩

/-- The zero function admits a grid expansion over any exponent grid $\Upsilon$. -/
theorem HasGridExpansion.zero (hΥ : IsExponentGrid Υ pBar) : HasGridExpansion Υ pBar 0 :=
  hasGridExpansion_of_isBigO hΥ zero_lt_one (isBigO_zero _ _)

/-- Pointwise addition of functions admitting grid expansions over $(\Upsilon, \bar{p})$. -/
theorem HasGridExpansion.add {w₁ w₂ : ℝ → ℝ}
    (h₁ : HasGridExpansion Υ pBar w₁) (h₂ : HasGridExpansion Υ pBar w₂) :
    HasGridExpansion Υ pBar (fun lam ↦ w₁ lam + w₂ lam) := by
  obtain ⟨A₁, ε₁, hε₁, hO₁⟩ := h₁.2; obtain ⟨A₂, ε₂, hε₂, hO₂⟩ := h₂.2
  let ε : ℝ := min ε₁ ε₂
  have hO₁' := hO₁.trans (isBigO_rpow_of_le (p := pBar + ε) (by linarith [min_le_left ε₁ ε₂]))
  have hO₂' := hO₂.trans (isBigO_rpow_of_le (p := pBar + ε) (by linarith [min_le_right ε₁ ε₂]))
  refine ⟨h₁.1, fun p ↦ A₁ p + A₂ p, ε, lt_min hε₁ hε₂, (hO₁'.add hO₂').congr_left fun _ ↦ ?_⟩
  simp only [add_mul, Finset.sum_add_distrib]; ring

/-- Pointwise scalar multiplication preserves `HasGridExpansion`. -/
theorem HasGridExpansion.const_mul {w : ℝ → ℝ} (h : HasGridExpansion Υ pBar w) (c : ℝ) :
    HasGridExpansion Υ pBar (fun lam ↦ c * w lam) := by
  obtain ⟨A, ε, hε, hO⟩ := h.2
  refine ⟨h.1, fun p ↦ c * A p, ε, hε, (hO.const_mul_left c).congr_left fun lam ↦ ?_⟩
  rw [mul_sub, Finset.mul_sum]
  exact congrArg (c * w lam - ·) (Finset.sum_congr rfl fun _ _ ↦ by ring)

/-- Pointwise negation preserves `HasGridExpansion`. -/
theorem HasGridExpansion.neg {w : ℝ → ℝ} (h : HasGridExpansion Υ pBar w) :
    HasGridExpansion Υ pBar (fun lam ↦ -w lam) := by
  simpa only [neg_one_mul] using h.const_mul (-1)

/-- Pointwise subtraction of functions admitting grid expansions over $(\Upsilon, \bar{p})$. -/
theorem HasGridExpansion.sub {w₁ w₂ : ℝ → ℝ}
    (h₁ : HasGridExpansion Υ pBar w₁) (h₂ : HasGridExpansion Υ pBar w₂) :
    HasGridExpansion Υ pBar (fun lam ↦ w₁ lam - w₂ lam) := by
  simpa only [sub_eq_add_neg] using h₁.add h₂.neg

/-- Eventual equality along $\mathcal{N}_{>0}(0)$ transfers `HasGridExpansion`. -/
theorem HasGridExpansion.congr_eventuallyEq {w₁ w₂ : ℝ → ℝ}
    (h : HasGridExpansion Υ pBar w₁) (heq : w₁ =ᶠ[𝓝[>] (0 : ℝ)] w₂) : HasGridExpansion Υ pBar w₂ :=
  let ⟨A, ε, hε, hO⟩ := h.2
  ⟨h.1, A, ε, hε, hO.congr' (heq.mono fun _ hlam ↦ by dsimp only; rw [hlam]) EventuallyEq.rfl⟩

/-- Grid enlargement preserves `HasGridExpansion` when bounded by $\bar{p}$. -/
theorem HasGridExpansion.mono_grid {Υ₂ : Finset ℝ} {w : ℝ → ℝ}
    (h : HasGridExpansion Υ pBar w) (hsub : Υ ⊆ Υ₂) (hΥ₂ : IsExponentGrid Υ₂ pBar) :
    HasGridExpansion Υ₂ pBar w := by
  obtain ⟨A, ε, hε, hO⟩ := h.2
  refine ⟨hΥ₂, fun p ↦ if p ∈ Υ then A p else 0, ε, hε, hO.congr_left fun lam ↦ ?_⟩
  congr 1; rw [← Finset.sum_subset hsub fun p _ hpnot ↦ by simp [hpnot]]
  exact Finset.sum_congr rfl fun p hp ↦ by simp [hp]

private lemma hasGridExpansion_finset_sum {ι : Type*} (hΥ : IsExponentGrid Υ pBar)
    (s : Finset ι) {f : ι → ℝ → ℝ} (hf : ∀ i ∈ s, HasGridExpansion Υ pBar (f i)) :
    HasGridExpansion Υ pBar (fun lam ↦ ∑ i ∈ s, f i lam) := by
  induction s using Finset.cons_induction with
  | empty => simpa using HasGridExpansion.zero hΥ
  | cons a t _ ih => simp only [Finset.sum_cons]
                     exact (hf a (Finset.mem_cons_self a t)).add
                       (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

private lemma hasGridExpansion_rpow_of_mem (hΥ : IsExponentGrid Υ pBar) {q : ℝ} (hq : q ∈ Υ) :
    HasGridExpansion Υ pBar (fun lam ↦ lam ^ q) :=
  ⟨hΥ, fun p ↦ if p = q then 1 else 0, 1, zero_lt_one,
    (isBigO_zero (fun lam : ℝ ↦ lam ^ (pBar + 1)) (𝓝[>] 0)).congr_left fun lam ↦ by
      have hs : ∑ p ∈ Υ, (if p = q then (1 : ℝ) else 0) * lam ^ p = lam ^ q := by simp [hq]
      linarith⟩

/-- Over a closed exponent grid, $\lambda \mapsto \lambda$ admits a grid expansion. -/
theorem HasGridExpansion.id_lam (hΥ : IsClosedExponentGrid Υ pBar) :
    HasGridExpansion Υ pBar (fun lam : ℝ ↦ lam) := by
  have heq : (fun lam : ℝ ↦ lam ^ (1 : ℝ)) =ᶠ[𝓝[>] (0 : ℝ)] (fun lam : ℝ ↦ lam) :=
    eventually_pos_nhdsGT_zero.mono fun lam _ ↦ Real.rpow_one lam
  rcases le_or_gt 1 pBar with h1 | hlt
  · exact (hasGridExpansion_rpow_of_mem hΥ.1 (hΥ.2.2 h1)).congr_eventuallyEq heq
  · exact (hasGridExpansion_of_isBigO hΥ.1 (sub_pos.mpr hlt)
      (isBigO_rpow_of_le (p := pBar + (1 - pBar)) (by linarith))).congr_eventuallyEq heq

private lemma isBigO_gridSum_one (hΥ : IsExponentGrid Υ pBar) (A : ℝ → ℝ) :
    (fun lam : ℝ ↦ ∑ p ∈ Υ, A p * lam ^ p) =O[𝓝[>] (0 : ℝ)] (fun _ ↦ (1 : ℝ)) :=
  IsBigO.fun_sum fun p hp ↦
    ((isBigO_rpow_of_le (hΥ p hp).1.le).const_mul_left (A p)).congr_right fun lam ↦
      Real.rpow_zero lam

/-- Pointwise multiplication preserves `HasGridExpansion` over a closed grid with $\bar{p} > 0$. -/
theorem HasGridExpansion.mul {w₁ w₂ : ℝ → ℝ}
    (h₁ : HasGridExpansion Υ pBar w₁) (h₂ : HasGridExpansion Υ pBar w₂)
    (hΥ : IsClosedExponentGrid Υ pBar) (hpBar : 0 < pBar) :
    HasGridExpansion Υ pBar (fun lam ↦ w₁ lam * w₂ lam) := by
  obtain ⟨A₁, ε₁, hε₁, hO₁⟩ := h₁.2; obtain ⟨A₂, ε₂, hε₂, hO₂⟩ := h₂.2
  let S₁ : ℝ → ℝ := fun lam ↦ ∑ p ∈ Υ, A₁ p * lam ^ p
  let S₂ : ℝ → ℝ := fun lam ↦ ∑ q ∈ Υ, A₂ q * lam ^ q
  let R₁ : ℝ → ℝ := fun lam ↦ w₁ lam - S₁ lam; let R₂ : ℝ → ℝ := fun lam ↦ w₂ lam - S₂ lam
  have hSS : HasGridExpansion Υ pBar (fun lam ↦ S₁ lam * S₂ lam) := by
    have hprod : HasGridExpansion Υ pBar
        (fun lam ↦ ∑ p ∈ Υ, ∑ q ∈ Υ, (A₁ p * A₂ q) * lam ^ (p + q)) :=
      hasGridExpansion_finset_sum hΥ.1 Υ fun p hp ↦
        hasGridExpansion_finset_sum hΥ.1 Υ fun q hq ↦ by
          rcases le_or_gt (p + q) pBar with hle | hgt
          · exact (hasGridExpansion_rpow_of_mem hΥ.1 (hΥ.2.1 p hp q hq hle)).const_mul _
          · exact (hasGridExpansion_of_isBigO hΥ.1 (sub_pos.mpr hgt)
              (isBigO_rpow_of_le (p := pBar + (p + q - pBar)) (by linarith))).const_mul _
    refine hprod.congr_eventuallyEq (eventually_pos_nhdsGT_zero.mono fun lam hlam ↦ ?_)
    dsimp only [S₁, S₂]; rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by
      rw [Real.rpow_add hlam p q]; ring
  have hSR : HasGridExpansion Υ pBar (fun lam ↦ S₁ lam * R₂ lam) :=
    hasGridExpansion_of_isBigO hΥ.1 hε₂
      (((isBigO_gridSum_one hΥ.1 A₁).mul hO₂).congr_right fun _ ↦ one_mul _)
  have hRS : HasGridExpansion Υ pBar (fun lam ↦ R₁ lam * S₂ lam) :=
    hasGridExpansion_of_isBigO hΥ.1 hε₁
      ((hO₁.mul (isBigO_gridSum_one hΥ.1 A₂)).congr_right fun _ ↦ mul_one _)
  have hRR : HasGridExpansion Υ pBar (fun lam ↦ R₁ lam * R₂ lam) := by
    have heq : (fun lam : ℝ ↦ lam ^ (pBar + ε₁) * lam ^ (pBar + ε₂)) =ᶠ[𝓝[>] (0 : ℝ)]
        (fun lam : ℝ ↦ lam ^ ((pBar + ε₁) + (pBar + ε₂))) :=
      eventually_pos_nhdsGT_zero.mono fun lam hlam ↦ (Real.rpow_add hlam _ _).symm
    exact hasGridExpansion_of_isBigO hΥ.1 hpBar
      (((hO₁.mul hO₂).trans (EventuallyEq.isBigO heq)).trans
        (isBigO_rpow_of_le (p := pBar + pBar) (by linarith)))
  exact (((hSS.add hSR).add hRS).add hRR).congr_eventuallyEq
    (Eventually.of_forall fun _ ↦ by dsimp only [R₁, R₂]; ring)

/-- Multiplying by $\lambda$ preserves `HasGridExpansion` over a closed grid with $\bar{p} > 0$. -/
theorem HasGridExpansion.mul_lam {w : ℝ → ℝ} (h : HasGridExpansion Υ pBar w)
    (hΥ : IsClosedExponentGrid Υ pBar) (hpBar : 0 < pBar) :
    HasGridExpansion Υ pBar (fun lam ↦ lam * w lam) := (HasGridExpansion.id_lam hΥ).mul h hΥ hpBar

/-- Positive integer powers $w(\lambda)^\ell$ ($\ell \ge 1$) preserve `HasGridExpansion` over a
closed grid with $\bar{p} > 0$. -/
theorem HasGridExpansion.pow_succ {w : ℝ → ℝ} (h : HasGridExpansion Υ pBar w)
    (hΥ : IsClosedExponentGrid Υ pBar) (hpBar : 0 < pBar) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    HasGridExpansion Υ pBar (fun lam ↦ w lam ^ ℓ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hℓ
  induction m with
  | zero => simpa using h
  | succ m ih =>
    refine ((ih (by omega)).mul h hΥ hpBar).congr_eventuallyEq (Eventually.of_forall fun _ ↦ ?_)
    dsimp only; rw [show 1 + (m + 1) = (1 + m) + 1 by omega, _root_.pow_succ]

private lemma hasGridExpansion_nonempty_finset_prod {ι : Type*}
    (hΥ : IsClosedExponentGrid Υ pBar) (hpBar : 0 < pBar) {s : Finset ι} (hs : s.Nonempty)
    {f : ι → ℝ → ℝ} (hf : ∀ i ∈ s, HasGridExpansion Υ pBar (f i)) :
    HasGridExpansion Υ pBar (fun lam ↦ ∏ i ∈ s, f i lam) := by
  induction s using Finset.cons_induction with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | cons a t _ ih =>
    rcases t.eq_empty_or_nonempty with rfl | htne
    · simpa using hf a (Finset.mem_cons_self a ∅)
    · simp only [Finset.prod_cons]
      exact (hf a (Finset.mem_cons_self a t)).mul
        (ih htne fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)) hΥ hpBar

/-- Multivariate polynomials with zero constant term preserve `HasGridExpansion` over a closed
grid with $\bar{p} > 0$. -/
theorem HasGridExpansion.mvPolynomial_zero_const {ι : Type*}
    (hΥ : IsClosedExponentGrid Υ pBar) (hpBar : 0 < pBar)
    {P : MvPolynomial ι ℝ} (hP : MvPolynomial.constantCoeff P = 0)
    {v : ι → ℝ → ℝ} (hv : ∀ i : ι, HasGridExpansion Υ pBar (v i)) :
    HasGridExpansion Υ pBar (fun lam ↦ MvPolynomial.eval (fun i ↦ v i lam) P) := by
  classical
  refine (hasGridExpansion_finset_sum hΥ.1 P.support fun d _ ↦ ?_).congr_eventuallyEq
    (Eventually.of_forall fun _ ↦ (MvPolynomial.eval_eq _ P).symm)
  by_cases hd0 : d = 0
  · subst hd0; have hc0 : P.coeff 0 = 0 := by rwa [← MvPolynomial.constantCoeff_eq]
    simpa [hc0] using HasGridExpansion.zero hΥ.1
  · refine (hasGridExpansion_nonempty_finset_prod hΥ hpBar
      (Finsupp.support_nonempty_iff.mpr hd0) fun i hi ↦ ?_).const_mul (P.coeff d)
    exact (hv i).pow_succ hΥ hpBar (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi))

end GridCalculus

section GridTruncationAPI

@[simp] theorem gridCoeff_zero (Υ : Finset ℝ) (pBar p : ℝ) : gridCoeff Υ pBar 0 p = 0 := by
  classical
  by_cases hp : p ∈ Υ
  · by_cases hw : HasGridExpansion Υ pBar 0
    · have hO : (fun lam : ℝ ↦ (0 : ℝ → ℝ) lam - ∑ r ∈ Υ, (0 : ℝ) * lam ^ r) =O[𝓝[>] (0 : ℝ)]
          (fun lam ↦ lam ^ (pBar + 1)) := by
        simpa using isBigO_zero (fun lam : ℝ ↦ lam ^ (pBar + 1)) (𝓝[>] (0 : ℝ))
      exact hw.gridCoeff_eq zero_lt_one hO hp
    · rw [gridCoeff_def, ite_eq_left hp, dite_eq_right hw]
  · exact gridCoeff_of_notMem hp

@[simp] theorem gridCoeff_const_mul (Υ : Finset ℝ) (pBar c : ℝ) (w : ℝ → ℝ) (p : ℝ) :
    gridCoeff Υ pBar (fun lam ↦ c * w lam) p = c * gridCoeff Υ pBar w p := by
  classical
  by_cases hc : c = 0
  · subst hc; have h0 : (fun lam : ℝ ↦ (0 : ℝ) * w lam) = (0 : ℝ → ℝ) := by ext; simp
    rw [h0, gridCoeff_zero, zero_mul]
  · by_cases hp : p ∈ Υ
    · by_cases hw : HasGridExpansion Υ pBar w
      · obtain ⟨ε, hε, hO⟩ := hw.exists_isBigO_gridCoeff
        have hOc : (fun lam : ℝ ↦ c * w lam -
            ∑ r ∈ Υ, (c * gridCoeff Υ pBar w r) * lam ^ r) =O[𝓝[>] 0]
            (fun lam ↦ lam ^ (pBar + ε)) :=
          (hO.const_mul_left c).congr_left fun lam ↦ by
            rw [mul_sub, Finset.mul_sum]
            exact congrArg (c * w lam - ·) (Finset.sum_congr rfl fun _ _ ↦ by ring)
        exact (hw.const_mul c).gridCoeff_eq hε hOc hp
      · have hwc : ¬ HasGridExpansion Υ pBar (fun lam ↦ c * w lam) := fun hcw ↦ hw <|
          (hcw.const_mul c⁻¹).congr_eventuallyEq
            (Eventually.of_forall fun lam ↦ inv_mul_cancel_left₀ hc (w lam))
        rw [gridCoeff_def, ite_eq_left hp, dite_eq_right hwc, gridCoeff_def, ite_eq_left hp,
          dite_eq_right hw, mul_zero]
    · simp [hp]

@[simp] theorem gridCoeff_neg (Υ : Finset ℝ) (pBar : ℝ) (w : ℝ → ℝ) (p : ℝ) :
    gridCoeff Υ pBar (fun lam ↦ -w lam) p = -gridCoeff Υ pBar w p := by
  simpa only [neg_one_mul] using gridCoeff_const_mul Υ pBar (-1) w p
@[simp] theorem truncLe_zero (Υ : Finset ℝ) (pBar q lam : ℝ) : truncLe Υ pBar 0 q lam = 0 := by
  simp [truncLe]
@[simp] theorem truncLt_zero (Υ : Finset ℝ) (pBar q lam : ℝ) : truncLt Υ pBar 0 q lam = 0 := by
  simp [truncLt]
@[simp] theorem truncLe_const_mul (Υ : Finset ℝ) (pBar c : ℝ) (w : ℝ → ℝ) (q lam : ℝ) :
    truncLe Υ pBar (fun t ↦ c * w t) q lam = c * truncLe Υ pBar w q lam := by
  simp only [truncLe, gridCoeff_const_mul, Finset.mul_sum, mul_assoc]
@[simp] theorem truncLt_const_mul (Υ : Finset ℝ) (pBar c : ℝ) (w : ℝ → ℝ) (q lam : ℝ) :
    truncLt Υ pBar (fun t ↦ c * w t) q lam = c * truncLt Υ pBar w q lam := by
  simp only [truncLt, gridCoeff_const_mul, Finset.mul_sum, mul_assoc]
@[simp] theorem truncLe_neg (Υ : Finset ℝ) (pBar : ℝ) (w : ℝ → ℝ) (q lam : ℝ) :
    truncLe Υ pBar (fun t ↦ -w t) q lam = -truncLe Υ pBar w q lam := by
  simp only [truncLe, gridCoeff_neg, neg_mul, Finset.sum_neg_distrib]
@[simp] theorem truncLt_neg (Υ : Finset ℝ) (pBar : ℝ) (w : ℝ → ℝ) (q lam : ℝ) :
    truncLt Υ pBar (fun t ↦ -w t) q lam = -truncLt Υ pBar w q lam := by
  simp only [truncLt, gridCoeff_neg, neg_mul, Finset.sum_neg_distrib]

/-- Decomposition $[w(\lambda)]_{\le q} = [w(\lambda)]_{< q} + A_q \lambda^q$. -/
theorem truncLe_eq_truncLt_add (Υ : Finset ℝ) (pBar : ℝ) (w : ℝ → ℝ) (q lam : ℝ) :
    truncLe Υ pBar w q lam = truncLt Υ pBar w q lam + gridCoeff Υ pBar w q * lam ^ q := by
  rw [truncLe_def, truncLt_def]
  by_cases hq : q ∈ Υ
  · have hfilter : Υ.filter (· ≤ q) = insert q (Υ.filter (· < q)) := by
      ext p; simp only [Finset.mem_filter, Finset.mem_insert]
      exact ⟨fun ⟨hpΥ, hpq⟩ ↦ hpq.eq_or_lt.elim Or.inl fun hlt ↦ Or.inr ⟨hpΥ, hlt⟩,
        fun h ↦ h.elim (fun heq ↦ ⟨heq ▸ hq, heq.le⟩) fun ⟨hpΥ, hlt⟩ ↦ ⟨hpΥ, hlt.le⟩⟩
    rw [hfilter, Finset.sum_insert (by simp), add_comm]
  · have hfilter : Υ.filter (· ≤ q) = Υ.filter (· < q) := by
      ext p; simp only [Finset.mem_filter]
      exact ⟨fun ⟨hpΥ, hpq⟩ ↦ ⟨hpΥ, lt_of_le_of_ne hpq fun heq ↦ hq (heq ▸ hpΥ)⟩,
        fun ⟨hpΥ, hlt⟩ ↦ ⟨hpΥ, hlt.le⟩⟩
    rw [hfilter, gridCoeff_of_notMem hq, zero_mul, add_zero]

/-- Whenever $q < \bar{p}$, the next grid exponent satisfies $q < q^+$. -/
theorem lt_nextGridExp (Υ : Finset ℝ) (pBar : ℝ) {q : ℝ} (hq : q < pBar) :
    q < nextGridExp Υ pBar q := by
  rw [nextGridExp_def]; split_ifs with h
  · exact (Finset.mem_filter.mp (Finset.min'_mem _ h)).2
  · exact hq

variable {Υ : Finset ℝ} {pBar : ℝ}

/-- Additivity of `gridCoeff` on functions admitting expansions over `(Υ, pBar)`. -/
theorem gridCoeff_add {w₁ w₂ : ℝ → ℝ}
    (hw₁ : HasGridExpansion Υ pBar w₁) (hw₂ : HasGridExpansion Υ pBar w₂) (p : ℝ) :
    gridCoeff Υ pBar (fun lam ↦ w₁ lam + w₂ lam) p =
      gridCoeff Υ pBar w₁ p + gridCoeff Υ pBar w₂ p := by
  by_cases hp : p ∈ Υ
  · obtain ⟨ε₁, hε₁, hO₁⟩ := hw₁.exists_isBigO_gridCoeff
    obtain ⟨ε₂, hε₂, hO₂⟩ := hw₂.exists_isBigO_gridCoeff
    let ε : ℝ := min ε₁ ε₂
    have hO₁' := hO₁.trans (isBigO_rpow_of_le (p := pBar + ε) (by linarith [min_le_left ε₁ ε₂]))
    have hO₂' := hO₂.trans (isBigO_rpow_of_le (p := pBar + ε) (by linarith [min_le_right ε₁ ε₂]))
    refine (hw₁.add hw₂).gridCoeff_eq (A := fun r ↦ gridCoeff Υ pBar w₁ r + gridCoeff Υ pBar w₂ r)
      (lt_min hε₁ hε₂) ((hO₁'.add hO₂').congr_left fun _ ↦ ?_) hp
    simp only [add_mul, Finset.sum_add_distrib]; ring
  · simp [hp]

/-- Subtraction formula for `gridCoeff` on functions admitting expansions over `(Υ, pBar)`. -/
theorem gridCoeff_sub {w₁ w₂ : ℝ → ℝ}
    (hw₁ : HasGridExpansion Υ pBar w₁) (hw₂ : HasGridExpansion Υ pBar w₂) (p : ℝ) :
    gridCoeff Υ pBar (fun lam ↦ w₁ lam - w₂ lam) p =
      gridCoeff Υ pBar w₁ p - gridCoeff Υ pBar w₂ p := by
  have heq : (fun lam ↦ w₁ lam - w₂ lam) = (fun lam ↦ w₁ lam + (-w₂ lam)) :=
    funext fun lam ↦ sub_eq_add_neg (w₁ lam) (w₂ lam)
  rw [heq, gridCoeff_add hw₁ hw₂.neg, gridCoeff_neg, sub_eq_add_neg]

/-- Eventual equality along $\mathcal{N}_{>0}(0)$ preserves `gridCoeff`. -/
theorem gridCoeff_congr_eventuallyEq {w₁ w₂ : ℝ → ℝ} (heq : w₁ =ᶠ[𝓝[>] (0 : ℝ)] w₂) (p : ℝ) :
    gridCoeff Υ pBar w₁ p = gridCoeff Υ pBar w₂ p := by
  classical
  by_cases hp : p ∈ Υ
  · by_cases hw₁ : HasGridExpansion Υ pBar w₁
    · obtain ⟨ε, hε, hO₁⟩ := hw₁.exists_isBigO_gridCoeff
      have hO₂ : (fun lam : ℝ ↦ w₂ lam - ∑ r ∈ Υ, gridCoeff Υ pBar w₁ r * lam ^ r) =O[𝓝[>] 0]
          (fun lam ↦ lam ^ (pBar + ε)) :=
        hO₁.congr' (heq.mono fun _ hlam ↦ by dsimp only; rw [hlam]) EventuallyEq.rfl
      exact ((hw₁.congr_eventuallyEq heq).gridCoeff_eq hε hO₂ hp).symm
    · have hw₂ : ¬ HasGridExpansion Υ pBar w₂ := fun h ↦ hw₁ (h.congr_eventuallyEq heq.symm)
      rw [gridCoeff_def, ite_eq_left hp, dite_eq_right hw₁, gridCoeff_def, ite_eq_left hp,
        dite_eq_right hw₂]
  · simp [hp]

/-- Leading-term extraction $w - A_{p_0} \lambda^{p_0} = o(\lambda^{p_0})$ at
$p_0 = \min \mathrm{gridSupport}$. -/
theorem HasGridExpansion.isLittleO_sub_leading_of_nonempty_supp {w : ℝ → ℝ}
    (hw : HasGridExpansion Υ pBar w) (hsupp : (gridSupport Υ pBar w).Nonempty) :
    let p₀ := (gridSupport Υ pBar w).min' hsupp
    (fun lam : ℝ ↦ w lam - gridCoeff Υ pBar w p₀ * lam ^ p₀) =o[𝓝[>] (0 : ℝ)]
      (fun lam : ℝ ↦ lam ^ p₀) := by
  intro p₀; obtain ⟨ε, hε, hO⟩ := hw.exists_isBigO_gridCoeff
  have hp₀Υ : p₀ ∈ Υ := (mem_gridSupport_iff.mp (Finset.min'_mem _ hsupp)).1
  have hlt : p₀ < pBar + ε := by linarith [(hw.1 p₀ hp₀Υ).2]
  have hrem_o := hO.trans_isLittleO (isLittleO_rpow_of_lt hlt)
  refine (hrem_o.add (isLittleO_sum_sub_min (Υ := Υ) (B := gridCoeff Υ pBar w) hsupp)).congr_left
    fun _ ↦ ?_
  dsimp only [p₀, gridSupport]; ring

/-- When `gridSupport Υ pBar w` is nonempty with minimum $p_0$, $w$ has asymptotic power $p_0$. -/
theorem HasGridExpansion.hasAsymptoticPower_of_nonempty_supp {w : ℝ → ℝ}
    (hw : HasGridExpansion Υ pBar w) (hsupp : (gridSupport Υ pBar w).Nonempty) :
    HasAsymptoticPower w ((gridSupport Υ pBar w).min' hsupp) :=
  ⟨gridCoeff Υ pBar w ((gridSupport Υ pBar w).min' hsupp),
    (mem_gridSupport_iff.mp (Finset.min'_mem _ hsupp)).2,
    hw.isLittleO_sub_leading_of_nonempty_supp hsupp⟩

/-- When `gridSupport Υ pBar w = ∅`, $w(\lambda) = O(\lambda^{\bar{p} + \varepsilon})$ for some
$\varepsilon > 0$. -/
theorem HasGridExpansion.isBigO_of_gridSupport_eq_empty {w : ℝ → ℝ}
    (hw : HasGridExpansion Υ pBar w) (hempty : gridSupport Υ pBar w = ∅) :
    ∃ ε : ℝ, 0 < ε ∧ w =O[𝓝[>] (0 : ℝ)] (fun lam ↦ lam ^ (pBar + ε)) := by
  obtain ⟨ε, hε, hO⟩ := hw.exists_isBigO_gridCoeff
  refine ⟨ε, hε, hO.congr_left fun lam ↦ ?_⟩
  have hsum0 : ∑ p ∈ Υ, gridCoeff Υ pBar w p * lam ^ p = 0 :=
    Finset.sum_eq_zero fun p hp ↦ by
      have hc : gridCoeff Υ pBar w p = 0 := by
        by_contra hne; exact Finset.notMem_empty p (hempty ▸ mem_gridSupport_iff.mpr ⟨hp, hne⟩)
      simp [hc]
  rw [hsum0, sub_zero]

/-- Additivity of `truncLe` on functions admitting expansions over `(Υ, pBar)`. -/
theorem truncLe_add {w₁ w₂ : ℝ → ℝ} (hw₁ : HasGridExpansion Υ pBar w₁)
    (hw₂ : HasGridExpansion Υ pBar w₂) (q lam : ℝ) :
    truncLe Υ pBar (fun t ↦ w₁ t + w₂ t) q lam =
      truncLe Υ pBar w₁ q lam + truncLe Υ pBar w₂ q lam := by
  simp only [truncLe, gridCoeff_add hw₁ hw₂, add_mul, Finset.sum_add_distrib]
/-- Additivity of `truncLt` on functions admitting expansions over `(Υ, pBar)`. -/
theorem truncLt_add {w₁ w₂ : ℝ → ℝ} (hw₁ : HasGridExpansion Υ pBar w₁)
    (hw₂ : HasGridExpansion Υ pBar w₂) (q lam : ℝ) :
    truncLt Υ pBar (fun t ↦ w₁ t + w₂ t) q lam =
      truncLt Υ pBar w₁ q lam + truncLt Υ pBar w₂ q lam := by
  simp only [truncLt, gridCoeff_add hw₁ hw₂, add_mul, Finset.sum_add_distrib]
/-- Subtraction formula for `truncLe` on functions admitting expansions over `(Υ, pBar)`. -/
theorem truncLe_sub {w₁ w₂ : ℝ → ℝ} (hw₁ : HasGridExpansion Υ pBar w₁)
    (hw₂ : HasGridExpansion Υ pBar w₂) (q lam : ℝ) :
    truncLe Υ pBar (fun t ↦ w₁ t - w₂ t) q lam =
      truncLe Υ pBar w₁ q lam - truncLe Υ pBar w₂ q lam := by
  simp only [truncLe, gridCoeff_sub hw₁ hw₂, sub_mul, Finset.sum_sub_distrib]
/-- Subtraction formula for `truncLt` on functions admitting expansions over `(Υ, pBar)`. -/
theorem truncLt_sub {w₁ w₂ : ℝ → ℝ} (hw₁ : HasGridExpansion Υ pBar w₁)
    (hw₂ : HasGridExpansion Υ pBar w₂) (q lam : ℝ) :
    truncLt Υ pBar (fun t ↦ w₁ t - w₂ t) q lam =
      truncLt Υ pBar w₁ q lam - truncLt Υ pBar w₂ q lam := by
  simp only [truncLt, gridCoeff_sub hw₁ hw₂, sub_mul, Finset.sum_sub_distrib]

/-- If $q \le p$ for every $p \in \Upsilon$, then $[w(\lambda)]_{< q} = 0$. -/
theorem truncLt_eq_zero_of_forall_le (pBar : ℝ) (w : ℝ → ℝ) {q : ℝ} (hq : ∀ p ∈ Υ, q ≤ p)
    (lam : ℝ) : truncLt Υ pBar w q lam = 0 :=
  Finset.sum_eq_zero fun p hp ↦
    absurd (Finset.mem_filter.mp hp).2 (not_lt_of_ge (hq p (Finset.mem_filter.mp hp).1))

/-- Truncating at $\bar{p}$ over $\Upsilon \subseteq (0, \bar{p}]$ recovers the full grid sum. -/
theorem truncLe_pBar_eq_sum (hΥ : IsExponentGrid Υ pBar) (w : ℝ → ℝ) (lam : ℝ) :
    truncLe Υ pBar w pBar lam = ∑ p ∈ Υ, gridCoeff Υ pBar w p * lam ^ p := by
  rw [truncLe_def, Finset.filter_eq_self.mpr fun p hp ↦ (hΥ p hp).2]

/-- Over an exponent grid $\Upsilon \subseteq (0, \bar{p}]$, `nextGridExp Υ pBar q ≤ pBar`. -/
theorem nextGridExp_le {q : ℝ} (hΥ : IsExponentGrid Υ pBar) : nextGridExp Υ pBar q ≤ pBar := by
  rw [nextGridExp_def]; split_ifs with h
  · exact (hΥ _ (Finset.mem_filter.mp (Finset.min'_mem _ h)).1).2
  · exact le_rfl

/-- If $\bar{p} \in \Upsilon$ and $q < \bar{p}$, then $q^+ \in \Upsilon$. -/
theorem nextGridExp_mem_of_pBar_mem {q : ℝ} (hpBar : pBar ∈ Υ) (hq : q < pBar) :
    nextGridExp Υ pBar q ∈ Υ := by
  have hne : (Υ.filter (q < ·)).Nonempty := ⟨pBar, Finset.mem_filter.mpr ⟨hpBar, hq⟩⟩
  rw [nextGridExp_def, dite_eq_left hne]; exact (Finset.mem_filter.mp (Finset.min'_mem _ hne)).1

/-- Remainder bound $w - [w]_{\le q} = O(\lambda^r)$ when $r \le \bar{p}$ and $r \le p$ for all
$p \in \Upsilon$ with $q < p$. -/
theorem HasGridExpansion.isBigO_sub_truncLe_of_forall_gt {w : ℝ → ℝ}
    (hw : HasGridExpansion Υ pBar w) {q r : ℝ} (hr_pBar : r ≤ pBar)
    (hr_gt : ∀ p ∈ Υ, q < p → r ≤ p) :
    (fun lam ↦ w lam - truncLe Υ pBar w q lam) =O[𝓝[>] (0 : ℝ)] (fun lam ↦ lam ^ r) := by
  obtain ⟨ε, hε, hO⟩ := hw.exists_isBigO_gridCoeff
  have hrem := hO.trans (isBigO_rpow_of_le (p := r) (by linarith))
  have htail : (fun lam ↦ ∑ p ∈ Υ.filter (¬ · ≤ q), gridCoeff Υ pBar w p * lam ^ p) =O[𝓝[>] 0]
      (fun lam ↦ lam ^ r) :=
    IsBigO.fun_sum fun p hp ↦ by
      rcases Finset.mem_filter.mp hp with ⟨hpΥ, hnotle⟩
      exact (isBigO_rpow_of_le (hr_gt p hpΥ (lt_of_not_ge hnotle))).const_mul_left _
  refine (hrem.add htail).congr_left fun lam ↦ ?_
  rw [truncLe_def, ← Finset.sum_filter_add_sum_filter_not Υ (· ≤ q)]; ring

/-- Next-exponent remainder bound $w(\lambda) - [w(\lambda)]_{\le q} = O(\lambda^{q^+})$. -/
theorem HasGridExpansion.isBigO_sub_truncLe_nextGridExp {w : ℝ → ℝ}
    (hw : HasGridExpansion Υ pBar w) (q : ℝ) :
    (fun lam ↦ w lam - truncLe Υ pBar w q lam) =O[𝓝[>] (0 : ℝ)]
      (fun lam ↦ lam ^ nextGridExp Υ pBar q) := by
  refine hw.isBigO_sub_truncLe_of_forall_gt (nextGridExp_le hw.1) fun p hp hqp ↦ ?_
  have hmem : p ∈ Υ.filter (q < ·) := Finset.mem_filter.mpr ⟨hp, hqp⟩
  rw [nextGridExp_def, dite_eq_left ⟨p, hmem⟩]; exact Finset.min'_le _ p hmem

/-- Little-$o$ truncation remainder $w - [w]_{\le q} = o(\lambda^q)$ for $q < \bar{p}$. -/
theorem HasGridExpansion.isLittleO_sub_truncLe {w : ℝ → ℝ}
    (hw : HasGridExpansion Υ pBar w) {q : ℝ} (hq : q < pBar) :
    (fun lam ↦ w lam - truncLe Υ pBar w q lam) =o[𝓝[>] (0 : ℝ)] (fun lam ↦ lam ^ q) :=
  (hw.isBigO_sub_truncLe_nextGridExp q).trans_isLittleO
    (isLittleO_rpow_of_lt (lt_nextGridExp Υ pBar hq))

/-- Big-$O$ strict truncation remainder $w - [w]_{< q} = O(\lambda^q)$ for $q \le \bar{p}$. -/
theorem HasGridExpansion.isBigO_sub_truncLt {w : ℝ → ℝ}
    (hw : HasGridExpansion Υ pBar w) {q : ℝ} (hq : q ≤ pBar) :
    (fun lam ↦ w lam - truncLt Υ pBar w q lam) =O[𝓝[>] (0 : ℝ)] (fun lam ↦ lam ^ q) := by
  have hrem : (fun lam ↦ w lam - truncLe Υ pBar w q lam) =O[𝓝[>] (0 : ℝ)] (fun lam ↦ lam ^ q) := by
    rcases hq.eq_or_lt with rfl | hlt
    · obtain ⟨ε, hε, hO⟩ := hw.exists_isBigO_gridCoeff
      exact (hO.trans (isBigO_rpow_of_le (p := q) (by linarith))).congr_left fun lam ↦ by
        rw [truncLe_pBar_eq_sum hw.1]
    · exact (hw.isLittleO_sub_truncLe hlt).isBigO
  refine (hrem.add ((isBigO_refl (fun lam : ℝ ↦ lam ^ q) _).const_mul_left
    (gridCoeff Υ pBar w q))).congr_left fun lam ↦ ?_
  rw [truncLe_eq_truncLt_add]; ring

/-- If $[w_1]_{\le q} - [w_2]_{\le q} = O(\lambda^r)$ with $q < r$, their coefficients up to $q$
and `[·]_{≤ q}` truncations coincide. -/
theorem truncLe_eq_of_sub_isBigO_gt {w₁ w₂ : ℝ → ℝ} {q r : ℝ} (hqr : q < r)
    (hO : (fun lam ↦ truncLe Υ pBar w₁ q lam - truncLe Υ pBar w₂ q lam) =O[𝓝[>] (0 : ℝ)]
      (fun lam ↦ lam ^ r)) :
    (∀ p ∈ Υ, p ≤ q → gridCoeff Υ pBar w₁ p = gridCoeff Υ pBar w₂ p) ∧
      truncLe Υ pBar w₁ q = truncLe Υ pBar w₂ q := by
  let Υq : Finset ℝ := Υ.filter (· ≤ q)
  let B : ℝ → ℝ := fun p ↦ gridCoeff Υ pBar w₁ p - gridCoeff Υ pBar w₂ p
  have hO' : (fun lam ↦ ∑ p ∈ Υq, B p * lam ^ p) =O[𝓝[>] (0 : ℝ)] (fun lam ↦ lam ^ r) :=
    hO.congr_left fun _ ↦ by simp only [truncLe_def, ← Finset.sum_sub_distrib, sub_mul, Υq, B]
  have hcoeff : ∀ p ∈ Υ, p ≤ q → gridCoeff Υ pBar w₁ p = gridCoeff Υ pBar w₂ p := by
    by_cases hS : (Υq.filter fun p ↦ B p ≠ 0).Nonempty
    · let p₀ : ℝ := (Υq.filter fun p ↦ B p ≠ 0).min' hS
      rcases Finset.mem_filter.mp (Finset.min'_mem _ hS) with ⟨hp₀Υq, hp₀ne⟩
      exact False.elim <| not_hasAsymptoticPower_of_isBigO_gt hO'
        ((Finset.mem_filter.mp hp₀Υq).2.trans_lt hqr) ⟨B p₀, hp₀ne, isLittleO_sum_sub_min hS⟩
    · intro p hp hpq
      have hnot : ¬ B p ≠ 0 :=
        fun hne ↦ hS ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hp, hpq⟩, hne⟩⟩
      exact sub_eq_zero.mp (not_not.mp hnot)
  refine ⟨hcoeff, funext fun _ ↦ Finset.sum_congr rfl fun p hp ↦ ?_⟩
  rcases Finset.mem_filter.mp hp with ⟨hpΥ, hpq⟩; rw [hcoeff p hpΥ hpq]

end GridTruncationAPI
end Papers.arxiv_2311_17186.Hypernetwork
