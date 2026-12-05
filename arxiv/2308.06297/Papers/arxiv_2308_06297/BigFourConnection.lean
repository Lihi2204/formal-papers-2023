module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohsen Soltanifar, "A Classification of
   Elements of Function Space $F(\mathbb{R},\mathbb{R})$", arXiv:2308.06297 (v1),
   https://arxiv.org/abs/2308.06297, DOI: https://doi.org/10.3390/math11173715. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_06297.Defs
public import Papers.arxiv_2308_06297.SpecialFunctions

import PaperLib.Analysis.SpecialFunctions.ThomaeFunction
import PaperLib.Analysis.SpecialFunctions.WeierstrassFunction
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.Real.Irrational
import Papers.arxiv_2308_06297.Partition
import Papers.arxiv_2308_06297.Preliminaries
import TauCeti.Analysis.SpecialFunctions.CantorFunction

/-!
# Connectedness Structure of $F(\mathbb{R}, \mathbb{R})$ and the Big Four

This module formalizes Section 3.2 (Remark 3.11, Figure 1, and Theorem 3.12) of
`arXiv:2308.06297v1` under standard Lean axioms, together with formal disproofs of two erroneous
items in the proof and statement of Theorem 3.12:

1. **Remark 3.11**: Restricting the multiplier $g$ in Definition 3.10 to
   $g = 1$ recovers the partition equivalence relation `fun f₁ f₂ ↦ f₁ ∈ funcBlockOf f₂`
   (`equivalence_funcBlockOf`), while restricting $g$ to everywhere-differentiable strictly
   positive functions yields a finer equivalence relation `SmoothPosConnectedTo`
   (`equivalence_smoothPosConnectedTo`).
2. **Figure 1 sink node**: Taking $g \equiv 0$ connects every function
   $f \in F(\mathbb{R}, \mathbb{R})$ to the identity function (`connectedTo_id`), placing $[f_{28}]
   = D(\mathbb{R}, \mathbb{R})$ as the universal sink of the connectedness graph.
3. **Theorem 3.12(i)–(iv)**: Directed connections among the Big Four
   special functions: $W \overset{\mathrm{conn}}{\sim} T$ (`connectedTo_weierstrassFun_thomaeFun`),
   $W \overset{\mathrm{conn}}{\sim} C$ (`connectedTo_weierstrassFun_cantorFun`),
   $W \overset{\mathrm{conn}}{\sim} D$ (`connectedTo_weierstrassFun_dirichletFun`), and
   $T \overset{\mathrm{conn}}{\sim} D$ (`connectedTo_thomaeFun_dirichletFun`).
4. **Source discrepancies in Theorem 3.12**:
   - In Theorem 3.12(i), the paper's multiplier
     $g(x) = x + \sum_{n=1}^{\infty} \pi^n \mathbf{1}_{\{\pi^n\}}(x)$ (`paperThm312iWitness`)
     satisfies $W(x) g(x) = x W(x)$ on $(-1, 1)$, so $(W g)'(0) = W(0) = 3/2$ exists
     (`differentiableAt_weierstrass_mul_paperThm312iWitness_zero`) and $D_{W g} \neq \emptyset$.
     Replacing the leading $x$ by $1$ (with unit jumps at positive integers) yields a valid
     witness with $C_{W g} = P^c$ and $D_{W g} = \emptyset$.
   - Theorem 3.12(v) claims $C \overset{\mathrm{conn}}{\sim} D$, which is false: for every
     $g : \mathbb{R} \to \mathbb{R}$, $C(x) g(x) = 0$ for all $x \le 0$, so
     $(-\infty, 0) \subseteq C_{C g}$ is uncountable and $C g \notin [D]$
     (`not_connectedTo_cantorFun_dirichletFun`).

## Main declarations

* `Papers.arxiv_2308_06297.funcBlockOf_one_iff`,
  `Papers.arxiv_2308_06297.equivalence_funcBlockOf`,
  `Papers.arxiv_2308_06297.SmoothPosConnectedTo`,
  `Papers.arxiv_2308_06297.equivalence_smoothPosConnectedTo`: Remark 3.11.
* `Papers.arxiv_2308_06297.connectedTo_id`: Figure 1 universal sink property.
* `Papers.arxiv_2308_06297.abs_weierstrassFun_le_three_halves`,
  `Papers.arxiv_2308_06297.weierstrassFun_le_three_halves`,
  `Papers.arxiv_2308_06297.weierstrassFun_zero`,
  `Papers.arxiv_2308_06297.weierstrassFun_int`: uniform bounds and integer evaluations of $W$.
* `Papers.arxiv_2308_06297.connectedTo_weierstrassFun_thomaeFun`,
  `Papers.arxiv_2308_06297.paperThm312iWitness`,
  `Papers.arxiv_2308_06297.differentiableAt_weierstrass_mul_paperThm312iWitness_zero`,
  `Papers.arxiv_2308_06297.connectedTo_weierstrassFun_cantorFun`,
  `Papers.arxiv_2308_06297.connectedTo_weierstrassFun_dirichletFun`,
  `Papers.arxiv_2308_06297.connectedTo_thomaeFun_dirichletFun`,
  `Papers.arxiv_2308_06297.not_connectedTo_cantorFun_dirichletFun`: Theorem 3.12 and errata.

## Source correspondence

* `main.tex` (`arXiv:2308.06297v1`):
  - `\label{rema.conn}` (lines 342–344): `funcBlockOf_one_iff`, `equivalence_funcBlockOf`,
    `SmoothPosConnectedTo`, `equivalence_smoothPosConnectedTo`.
  - `\label{FIG1}` (lines 346–358): `connectedTo_id`.
  - `\label{thmgraph}` (lines 362–368): `connectedTo_weierstrassFun_thomaeFun`,
    `connectedTo_weierstrassFun_cantorFun`, `connectedTo_weierstrassFun_dirichletFun`,
    `connectedTo_thomaeFun_dirichletFun`, `not_connectedTo_cantorFun_dirichletFun`.

## Formalization Notes

See `README.md#formalization-notes` for full documentation of the Theorem 3.12(i) witness
repair (`paperThm312iWitness`) and the disproof of Theorem 3.12(v)
(`not_connectedTo_cantorFun_dirichletFun`).
-/

public section

open Filter Set Topology
open scoped Cardinal

namespace Papers.arxiv_2308_06297

/-! ### Remark 3.11: Restricted Multipliers and Equivalence Relations -/

/-- Remark 3.11: setting `g = 1` in Definition 3.10 reduces the connectedness
condition `(fun x ↦ f₁ x * 1) ∈ funcBlockOf f₂` to partition-block equivalence
`f₁ ∈ funcBlockOf f₂`. -/
theorem funcBlockOf_one_iff (f₁ f₂ : ℝ → ℝ) :
    (fun x ↦ f₁ x * 1) ∈ funcBlockOf f₂ ↔ f₁ ∈ funcBlockOf f₂ := by
  simp only [mul_one]

/-- Remark 3.11: the partition relation `fun f₁ f₂ ↦ f₁ ∈ funcBlockOf f₂`
is an equivalence relation on `ℝ → ℝ`. -/
theorem equivalence_funcBlockOf :
    Equivalence (fun f₁ f₂ : ℝ → ℝ ↦ f₁ ∈ funcBlockOf f₂) := by
  refine ⟨fun f ↦ ?_, fun h ↦ ?_, fun h₁₂ h₂₃ ↦ ?_⟩
  · simp only [mem_funcBlockOf_iff, and_self]
  · simp only [mem_funcBlockOf_iff] at h ⊢
    exact ⟨h.1.symm, h.2.1.symm, h.2.2.1.symm, h.2.2.2.symm⟩
  · simp only [mem_funcBlockOf_iff] at h₁₂ h₂₃ ⊢
    exact ⟨h₁₂.1.trans h₂₃.1, h₁₂.2.1.trans h₂₃.2.1, h₁₂.2.2.1.trans h₂₃.2.2.1,
      h₁₂.2.2.2.trans h₂₃.2.2.2⟩

/-- Remark 3.11: restricted connectedness where the multiplier `g` is
everywhere differentiable and strictly positive on `ℝ`. -/
def SmoothPosConnectedTo (f₁ f₂ : ℝ → ℝ) : Prop :=
  ∃ g : ℝ → ℝ, Differentiable ℝ g ∧ (∀ x, 0 < g x) ∧
    (fun x ↦ f₁ x * g x) ∈ funcBlockOf f₂

/-- Definitional characterization of `SmoothPosConnectedTo`. -/
theorem smoothPosConnectedTo_def (f₁ f₂ : ℝ → ℝ) :
    SmoothPosConnectedTo f₁ f₂ ↔
      ∃ g : ℝ → ℝ, Differentiable ℝ g ∧ (∀ x, 0 < g x) ∧
        (fun x ↦ f₁ x * g x) ∈ funcBlockOf f₂ :=
  Iff.rfl

private lemma continuitySet_mul_of_differentiable_pos {h g : ℝ → ℝ}
    (hg : Differentiable ℝ g) (hgpos : ∀ x, 0 < g x) :
    continuitySet (fun x ↦ h x * g x) = continuitySet h := by
  ext x
  simp only [mem_continuitySet_iff]
  refine ⟨fun hmul ↦ ?_, fun hh ↦ hh.mul (hg x).continuousAt⟩
  have hdiv : ContinuousAt (fun t ↦ (h t * g t) / g t) x :=
    hmul.div (hg x).continuousAt (hgpos x).ne'
  have heq : (fun t ↦ (h t * g t) / g t) = h := by
    ext t
    exact mul_div_cancel_right₀ (h t) (hgpos t).ne'
  rwa [heq] at hdiv

private lemma differentiabilitySet_mul_of_differentiable_pos {h g : ℝ → ℝ}
    (hg : Differentiable ℝ g) (hgpos : ∀ x, 0 < g x) :
    differentiabilitySet (fun x ↦ h x * g x) = differentiabilitySet h := by
  ext x
  simp only [mem_differentiabilitySet_iff]
  refine ⟨fun hmul ↦ ?_, fun hh ↦ hh.mul (hg x)⟩
  have hdiv : DifferentiableAt ℝ (fun t ↦ (h t * g t) / g t) x :=
    hmul.div (hg x) (hgpos x).ne'
  have heq : (fun t ↦ (h t * g t) / g t) = h := by
    ext t
    exact mul_div_cancel_right₀ (h t) (hgpos t).ne'
  rwa [heq] at hdiv

private lemma mul_mem_funcBlockOf_of_differentiable_pos {h g : ℝ → ℝ}
    (hg : Differentiable ℝ g) (hgpos : ∀ x, 0 < g x) :
    (fun x ↦ h x * g x) ∈ funcBlockOf h := by
  rw [mem_funcBlockOf_iff, continuitySet_mul_of_differentiable_pos hg hgpos,
    differentiabilitySet_mul_of_differentiable_pos hg hgpos]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Remark 3.11: `SmoothPosConnectedTo` is an equivalence relation on
`ℝ → ℝ`. -/
theorem equivalence_smoothPosConnectedTo : Equivalence SmoothPosConnectedTo := by
  constructor
  · intro f
    refine ⟨fun _ ↦ 1, differentiable_const 1, fun _ ↦ zero_lt_one, ?_⟩
    rw [funcBlockOf_one_iff]
    exact equivalence_funcBlockOf.refl f
  · intro f₁ f₂ h₁₂
    obtain ⟨g, hg, hgpos, hmem⟩ := h₁₂
    refine ⟨fun x ↦ (g x)⁻¹, fun x ↦ (hg x).inv (hgpos x).ne',
      fun x ↦ inv_pos.mpr (hgpos x), ?_⟩
    have hinv_block : (fun x ↦ f₂ x * (g x)⁻¹) ∈ funcBlockOf f₂ :=
      mul_mem_funcBlockOf_of_differentiable_pos
        (fun x ↦ (hg x).inv (hgpos x).ne') (fun x ↦ inv_pos.mpr (hgpos x))
    have hf₂_f₁ : f₂ ∈ funcBlockOf f₁ :=
      equivalence_funcBlockOf.trans (equivalence_funcBlockOf.symm hmem)
        (mul_mem_funcBlockOf_of_differentiable_pos hg hgpos)
    exact equivalence_funcBlockOf.trans hinv_block hf₂_f₁
  · intro f₁ f₂ f₃ h₁₂ h₂₃
    obtain ⟨g₁, hg₁, hg₁pos, hmem₁⟩ := h₁₂
    obtain ⟨g₂, hg₂, hg₂pos, hmem₂⟩ := h₂₃
    refine ⟨fun x ↦ g₁ x * g₂ x, fun x ↦ (hg₁ x).mul (hg₂ x),
      fun x ↦ mul_pos (hg₁pos x) (hg₂pos x), ?_⟩
    have hassoc : (fun x ↦ f₁ x * (g₁ x * g₂ x)) = fun x ↦ (f₁ x * g₁ x) * g₂ x := by
      ext x
      ring
    rw [hassoc]
    have hstep1 : (fun x ↦ (f₁ x * g₁ x) * g₂ x) ∈ funcBlockOf (fun x ↦ f₁ x * g₁ x) :=
      mul_mem_funcBlockOf_of_differentiable_pos hg₂ hg₂pos
    have hf₂_f₃ : f₂ ∈ funcBlockOf f₃ :=
      equivalence_funcBlockOf.trans
        (equivalence_funcBlockOf.symm (mul_mem_funcBlockOf_of_differentiable_pos hg₂ hg₂pos))
        hmem₂
    exact equivalence_funcBlockOf.trans (equivalence_funcBlockOf.trans hstep1 hmem₁) hf₂_f₃

/-! ### Global Bounds and Integer Evaluations of Weierstrass's Function -/

/-- Uniform magnitude bound $|W(x)| \le 3/2$ for all $x \in \mathbb{R}$. -/
theorem abs_weierstrassFun_le_three_halves (x : ℝ) : |weierstrassFun x| ≤ 3 / 2 := by
  rw [weierstrassFun_apply]
  have h := Real.abs_weierstrassCosineSeries_le (a := 1 / 3) 21 (by norm_num) (by norm_num) x
  norm_num at h
  exact h

/-- Upper bound $W(x) \le 3/2$ for all $x \in \mathbb{R}$. -/
theorem weierstrassFun_le_three_halves (x : ℝ) : weierstrassFun x ≤ 3 / 2 :=
  (abs_le.mp (abs_weierstrassFun_le_three_halves x)).2

/-- Lower bound $-3/2 \le W(x)$ for all $x \in \mathbb{R}$. -/
theorem neg_three_halves_le_weierstrassFun (x : ℝ) : -(3 / 2 : ℝ) ≤ weierstrassFun x :=
  (abs_le.mp (abs_weierstrassFun_le_three_halves x)).1

/-- Exact value $W(0) = 3/2$. -/
theorem weierstrassFun_zero : weierstrassFun 0 = 3 / 2 := by
  rw [weierstrassFun_apply, Real.weierstrassCosineSeries_zero 21 (by norm_num)]
  norm_num

/-- Exact value $W(k) = (-1)^k (3/2)$ at every integer $k \in \mathbb{Z}$. -/
theorem weierstrassFun_int (k : ℤ) : weierstrassFun k = (-1 : ℝ) ^ k * (3 / 2) := by
  have h21 : (21 : ℝ) = ((21 : ℕ) : ℝ) := by norm_num
  rw [weierstrassFun_apply, h21,
    Real.weierstrassCosineSeries_int (a := 1 / 3) (by norm_num) (by decide) k]
  norm_num

/-- `weierstrassFun` is nonzero at every integer $k \in \mathbb{Z}$. -/
theorem weierstrassFun_int_ne_zero (k : ℤ) : weierstrassFun k ≠ 0 := by
  rw [weierstrassFun_int]
  exact mul_ne_zero (zpow_ne_zero k (by norm_num)) (by norm_num)

/-! ### Cardinality Profile Helpers for the Big Four -/

private lemma not_countable_Ioi (a : ℝ) : ¬ (Set.Ioi a).Countable := by
  intro hc
  have hle : #(Set.Ioi a) ≤ Cardinal.aleph0 := Cardinal.le_aleph0_iff_set_countable.mpr hc
  rw [Cardinal.mk_Ioi_real] at hle
  exact not_le_of_gt Cardinal.aleph0_lt_continuum hle

private lemma not_countable_Iio (a : ℝ) : ¬ (Set.Iio a).Countable := by
  intro hc
  have hle : #(Set.Iio a) ≤ Cardinal.aleph0 := Cardinal.le_aleph0_iff_set_countable.mpr hc
  rw [Cardinal.mk_Iio_real] at hle
  exact not_le_of_gt Cardinal.aleph0_lt_continuum hle

private lemma cardClass_Icc_eq_uncountable {a b : ℝ} (hab : a < b) :
    cardClass (Set.Icc a b) = .uncountable := by
  rw [cardClass_eq_uncountable_iff]
  intro hc
  have hle : #(Set.Icc a b) ≤ Cardinal.aleph0 := Cardinal.le_aleph0_iff_set_countable.mpr hc
  rw [Cardinal.mk_Icc_real hab] at hle
  exact not_le_of_gt Cardinal.aleph0_lt_continuum hle

private lemma continuitySet_thomaeFun_compl_eq_range :
    (continuitySet thomaeFun)ᶜ = Set.range ((↑) : ℚ → ℝ) := by
  ext x
  simp only [continuitySet_thomaeFun, Set.mem_compl_iff, Set.mem_ofPred_eq, Irrational,
    not_not, Set.mem_range]

private lemma cardClass_continuitySet_thomaeFun :
    cardClass (continuitySet thomaeFun) = .uncountable ∧
      cardClass (continuitySet thomaeFun)ᶜ = .denumerable := by
  have hcompl : cardClass (continuitySet thomaeFun)ᶜ = .denumerable := by
    rw [continuitySet_thomaeFun_compl_eq_range, cardClass_eq_denumerable_iff]
    exact ⟨Set.countable_range _, Set.infinite_range_of_injective Rat.cast_injective⟩
  refine ⟨?_, hcompl⟩
  rcases cardClass_or_compl_uncountable (continuitySet thomaeFun) with h | hc
  · exact h
  · rw [hcompl] at hc
    cases hc

private lemma cardClass_differentiabilitySet_thomaeFun :
    cardClass (differentiabilitySet thomaeFun) = .empty ∧
      cardClass (differentiabilitySet thomaeFun)ᶜ = .uncountable := by
  rw [differentiabilitySet_thomaeFun, Set.compl_empty]
  exact ⟨(cardClass_eq_empty_iff _).mpr rfl,
    (cardClass_eq_uncountable_iff _).mpr Set.not_countable_univ⟩

private lemma cardClass_differentiabilitySet_cantorFun :
    cardClass (differentiabilitySet cantorFun) = .uncountable ∧
      cardClass (differentiabilitySet cantorFun)ᶜ = .uncountable := by
  rw [differentiabilitySet_cantorFun, compl_compl]
  have hcantor : cardClass cantorSet = .uncountable := by
    rw [cardClass_eq_uncountable_iff]
    intro hc
    have hle : #cantorSet ≤ Cardinal.aleph0 := Cardinal.le_aleph0_iff_set_countable.mpr hc
    rw [card_cantorSet] at hle
    exact not_le_of_gt Cardinal.aleph0_lt_continuum hle
  have hcompl : cardClass cantorSetᶜ = .uncountable := by
    rw [cardClass_eq_uncountable_iff]
    intro hc
    have hsub : Set.Ioi (1 : ℝ) ⊆ cantorSetᶜ := fun x hx hmem ↦ by
      linarith [(cantorSet_subset_unitInterval hmem).2, Set.mem_Ioi.mp hx]
    exact not_countable_Ioi 1 (Set.Countable.mono hsub hc)
  exact ⟨hcompl, hcantor⟩

/-! ### Figure 1: Universal Sink Property of $[f_{28}] = D(\mathbb{R}, \mathbb{R})$ -/

private lemma exists_mul_mem_funcBlockOf_of_differentiable {f h : ℝ → ℝ}
    (hh : Differentiable ℝ h) :
    ∃ g : ℝ → ℝ, (fun x ↦ f x * g x) ∈ funcBlockOf h := by
  refine ⟨fun _ ↦ 0, ?_⟩
  have h0 : (fun x ↦ f x * (0 : ℝ)) ∈ funcBlock ⟨27, by omega⟩ := by
    rw [funcBlock_27_eq_diffFuncSpace, mem_diffFuncSpace_iff]
    simpa only [mul_zero] using differentiable_const (0 : ℝ)
  have hh27 : h ∈ funcBlock ⟨27, by omega⟩ := by
    rw [funcBlock_27_eq_diffFuncSpace, mem_diffFuncSpace_iff]
    exact hh
  rwa [funcBlock_eq_funcBlockOf hh27] at h0

/-- Every function `f : ℝ → ℝ` is connected to any everywhere-differentiable function `h`
via the zero multiplier `g ≡ 0`. -/
theorem connectedTo_of_differentiable {f h : ℝ → ℝ} (hh : Differentiable ℝ h) :
    f ~ᶜᵒⁿⁿ h :=
  (connectedTo_iff f h).mpr (exists_mul_mem_funcBlockOf_of_differentiable hh)

/-- Figure 1: every function `f : ℝ → ℝ` is connected to the identity function
`fun x : ℝ ↦ x`, making `[f₂₈]` the universal sink node of the connectedness graph. -/
theorem connectedTo_id (f : ℝ → ℝ) : f ~ᶜᵒⁿⁿ (fun x : ℝ ↦ x) :=
  connectedTo_of_differentiable differentiable_id

/-! ### Theorem 3.12(i): $W \overset{\mathrm{conn}}{\sim} T$ and Erratum Witness at $0$ -/

private def posNatRealSet : Set ℝ :=
  Set.range (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ))

private lemma posNatRealSet_eq_int_inter :
    posNatRealSet = Set.range (Int.cast : ℤ → ℝ) ∩ Set.Ici (1 : ℝ) := by
  ext x
  simp only [posNatRealSet, Set.mem_range, Set.mem_inter_iff, Set.mem_Ici]
  constructor
  · rintro ⟨n, rfl⟩
    refine ⟨⟨((n + 1 : ℕ) : ℤ), by push_cast; ring⟩, ?_⟩
    exact_mod_cast (Nat.succ_pos n)
  · rintro ⟨⟨k, rfl⟩, hk1⟩
    have hk : (1 : ℤ) ≤ k := by exact_mod_cast hk1
    refine ⟨(k - 1).toNat, ?_⟩
    have hkeq : (((k - 1).toNat + 1 : ℕ) : ℤ) = k := by omega
    exact_mod_cast hkeq

private lemma isClosed_posNatRealSet : IsClosed posNatRealSet := by
  rw [posNatRealSet_eq_int_inter]
  exact Int.isClosedEmbedding_coe_real.isClosed_range.inter isClosed_Ici

private lemma cardClass_posNatRealSet :
    cardClass posNatRealSet = .denumerable ∧
      cardClass posNatRealSetᶜ = .uncountable := by
  have hinj : Function.Injective (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)) :=
    Nat.cast_injective.comp (add_left_injective 1)
  have hden : cardClass posNatRealSet = .denumerable := by
    rw [posNatRealSet, cardClass_eq_denumerable_iff]
    exact ⟨Set.countable_range _, Set.infinite_range_of_injective hinj⟩
  refine ⟨hden, ?_⟩
  rcases cardClass_or_compl_uncountable posNatRealSet with h | hc
  · rw [hden] at h
    cases h
  · exact hc

private noncomputable def weierstrassToThomaeMultiplier (x : ℝ) : ℝ :=
  1 + Set.indicator posNatRealSet 1 x

private lemma weierstrass_mul_thomaeMult_eventuallyEq_of_notMem {x : ℝ}
    (hx : x ∉ posNatRealSet) :
    (fun y ↦ weierstrassFun y * weierstrassToThomaeMultiplier y) =ᶠ[𝓝 x] weierstrassFun := by
  have hopen : IsOpen posNatRealSetᶜ := isOpen_compl_iff.mpr isClosed_posNatRealSet
  filter_upwards [hopen.mem_nhds hx] with y hy
  simp only [weierstrassToThomaeMultiplier, Set.indicator_of_notMem hy, add_zero, mul_one]

private lemma exists_mul_mem_funcBlockOf_weierstrassFun_thomaeFun :
    ∃ g : ℝ → ℝ, (fun x ↦ weierstrassFun x * g x) ∈ funcBlockOf thomaeFun := by
  refine ⟨weierstrassToThomaeMultiplier, ?_⟩
  let h : ℝ → ℝ := fun x ↦ weierstrassFun x * weierstrassToThomaeMultiplier x
  have hcont : continuitySet h = posNatRealSetᶜ := by
    ext x
    simp only [mem_continuitySet_iff, Set.mem_compl_iff]
    refine ⟨fun hc hxP ↦ ?_, fun hxP ↦ ?_⟩
    · rcases hxP with ⟨m, rfl⟩
      set xm : ℝ := ((m + 1 : ℕ) : ℝ)
      have hxm_mem : xm ∈ posNatRealSet := ⟨m, rfl⟩
      have hxval : h xm = weierstrassFun xm * 2 := by
        simp only [h, weierstrassToThomaeMultiplier, Set.indicator_of_mem hxm_mem, Pi.one_apply]
        ring
      have hdisj : Disjoint (Set.Ioo xm (xm + 1)) posNatRealSet := by
        rw [Set.disjoint_left]
        rintro y ⟨hy1, hy2⟩ ⟨k, rfl⟩
        have hy1' : ((m + 1 : ℕ) : ℝ) < ((k + 1 : ℕ) : ℝ) := hy1
        have hy2' : ((k + 1 : ℕ) : ℝ) < ((m + 2 : ℕ) : ℝ) := by
          have : xm + 1 = ((m + 2 : ℕ) : ℝ) := by simp only [xm]; push_cast; ring
          rwa [← this]
        have hlt1 : m + 1 < k + 1 := by exact_mod_cast hy1'
        have hlt2 : k + 1 < m + 2 := by exact_mod_cast hy2'
        omega
      have hev : h =ᶠ[𝓝[>] xm] weierstrassFun := by
        filter_upwards [Ioo_mem_nhdsGT (lt_add_one xm)] with y hy
        have hyP : y ∉ posNatRealSet := Set.disjoint_left.mp hdisj hy
        simp only [h, weierstrassToThomaeMultiplier, Set.indicator_of_notMem hyP, add_zero, mul_one]
      have hw_cont : ContinuousAt weierstrassFun xm := by
        rw [← mem_continuitySet_iff, continuitySet_weierstrassFun]
        exact Set.mem_univ xm
      have hlim1 : Tendsto h (𝓝[>] xm) (𝓝 (weierstrassFun xm)) :=
        hw_cont.continuousWithinAt.tendsto.congr' hev.symm
      have hlim2 : Tendsto h (𝓝[>] xm) (𝓝 (weierstrassFun xm * 2)) :=
        hxval ▸ hc.continuousWithinAt.tendsto
      have heq := tendsto_nhds_unique hlim1 hlim2
      have hne : weierstrassFun xm ≠ 0 := by
        have hcast : xm = (((m + 1 : ℕ) : ℤ) : ℝ) := by simp only [xm]; push_cast; ring
        rw [hcast]
        exact weierstrassFun_int_ne_zero ((m + 1 : ℕ) : ℤ)
      exact hne (by linarith)
    · have hw_cont : ContinuousAt weierstrassFun x := by
        rw [← mem_continuitySet_iff, continuitySet_weierstrassFun]
        exact Set.mem_univ x
      exact hw_cont.congr_of_eventuallyEq
        (weierstrass_mul_thomaeMult_eventuallyEq_of_notMem hxP)
  have hdiff : differentiabilitySet h = ∅ := by
    ext x
    simp only [mem_differentiabilitySet_iff, Set.mem_empty_iff_false, iff_false]
    intro hd
    by_cases hxP : x ∈ posNatRealSet
    · have hc : x ∈ continuitySet h :=
        differentiabilitySet_subset_continuitySet h ((mem_differentiabilitySet_iff).mpr hd)
      rw [hcont] at hc
      exact hc hxP
    · have hw_diff : DifferentiableAt ℝ weierstrassFun x :=
        hd.congr_of_eventuallyEq
          (weierstrass_mul_thomaeMult_eventuallyEq_of_notMem hxP).symm
      have hmem : x ∈ differentiabilitySet weierstrassFun :=
        (mem_differentiabilitySet_iff).mpr hw_diff
      rw [differentiabilitySet_weierstrassFun] at hmem
      exact hmem
  rw [mem_funcBlockOf_iff, hcont, hdiff, compl_compl, Set.compl_empty]
  obtain ⟨hP_den, hPc_unc⟩ := cardClass_posNatRealSet
  obtain ⟨hT_c, hT_cc⟩ := cardClass_continuitySet_thomaeFun
  obtain ⟨hT_d, hT_dc⟩ := cardClass_differentiabilitySet_thomaeFun
  exact ⟨hPc_unc.trans hT_c.symm, hP_den.trans hT_cc.symm,
    ((cardClass_eq_empty_iff _).mpr rfl).trans hT_d.symm,
    ((cardClass_eq_uncountable_iff _).mpr Set.not_countable_univ).trans hT_dc.symm⟩

/-- Theorem 3.12(i): Weierstrass's function is connected to Thomae's
function ($W \overset{\mathrm{conn}}{\sim} T$). -/
theorem connectedTo_weierstrassFun_thomaeFun : weierstrassFun ~ᶜᵒⁿⁿ thomaeFun :=
  (connectedTo_iff weierstrassFun thomaeFun).mpr
    exists_mul_mem_funcBlockOf_weierstrassFun_thomaeFun

/-- The paper's published witness in the proof of Theorem 3.12(i):
$g(x) = x + \sum_{n=1}^{\infty} \pi^n \mathbf{1}_{\{\pi^n\}}(x)$. -/
noncomputable def paperThm312iWitness (x : ℝ) : ℝ :=
  x + ∑' n : ℕ, (Real.pi : ℝ) ^ (n + 1) * Set.indicator {(Real.pi : ℝ) ^ (n + 1)} 1 x

private lemma paperThm312iWitness_eq_id_of_abs_lt_one {x : ℝ} (hx : |x| < 1) :
    paperThm312iWitness x = x := by
  have hpi1 : (1 : ℝ) ≤ Real.pi := le_trans (by norm_num) Real.pi_gt_three.le
  have hterm : ∀ n : ℕ,
      (Real.pi : ℝ) ^ (n + 1) * Set.indicator {(Real.pi : ℝ) ^ (n + 1)} 1 x = 0 := by
    intro n
    have hpow : (1 : ℝ) ≤ (Real.pi : ℝ) ^ (n + 1) := one_le_pow₀ hpi1
    have hne : x ≠ (Real.pi : ℝ) ^ (n + 1) := by linarith [(abs_lt.mp hx).2]
    rw [Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hne), mul_zero]
  simp only [paperThm312iWitness, hterm, tsum_zero, add_zero]

/-- Erratum counterexample for Theorem 3.12(i): for the paper's witness `paperThm312iWitness`,
the product `x ↦ weierstrassFun x * paperThm312iWitness x` is differentiable at `0` (with
derivative `W(0) = 3/2`), so its differentiability locus is nonempty and `W * g ∉ [T]`. -/
theorem differentiableAt_weierstrass_mul_paperThm312iWitness_zero :
    DifferentiableAt ℝ (fun x ↦ weierstrassFun x * paperThm312iWitness x) 0 := by
  have hderiv : HasDerivAt (fun x ↦ weierstrassFun x * x) (weierstrassFun 0) 0 := by
    rw [hasDerivAt_iff_tendsto_slope]
    have hw0 : ContinuousAt weierstrassFun 0 := by
      rw [← mem_continuitySet_iff, continuitySet_weierstrassFun]
      exact Set.mem_univ 0
    refine hw0.continuousWithinAt.tendsto.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x (hx : x ≠ 0)
    simp [slope_def_field, mul_div_cancel_right₀ _ hx]
  refine hderiv.differentiableAt.congr_of_eventuallyEq ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with x hx
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hx
  rw [paperThm312iWitness_eq_id_of_abs_lt_one hx]

/-! ### Theorem 3.12(ii): $W \overset{\mathrm{conn}}{\sim} C$ -/

private noncomputable def weierstrassToCantorMultiplier (x : ℝ) : ℝ :=
  x * (x - 1) * Set.indicator (Set.Icc (0 : ℝ) 1) 1 x

private lemma weierstrassToCantorMultiplier_of_mem {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    weierstrassToCantorMultiplier x = x * (x - 1) := by
  simp only [weierstrassToCantorMultiplier, Set.indicator_of_mem hx, Pi.one_apply, mul_one]

private lemma weierstrassToCantorMultiplier_of_notMem {x : ℝ} (hx : x ∉ Set.Icc (0 : ℝ) 1) :
    weierstrassToCantorMultiplier x = 0 := by
  simp only [weierstrassToCantorMultiplier, Set.indicator_of_notMem hx, mul_zero]

private lemma continuous_weierstrassToCantorMultiplier :
    Continuous weierstrassToCantorMultiplier := by
  rw [continuous_iff_continuousAt]
  intro x
  rcases lt_trichotomy x 0 with hx0 | rfl | hx0
  · refine (continuousAt_const (y := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hx0] with y hy
    exact weierstrassToCantorMultiplier_of_notMem (fun h ↦ not_le_of_gt hy h.1)
  · rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨min 1 (ε / 2), lt_min zero_lt_one (half_pos hε), fun y hy ↦ ?_⟩
    rw [Real.dist_eq] at hy ⊢
    simp only [sub_zero] at hy ⊢
    have h0 : weierstrassToCantorMultiplier 0 = 0 := by
      rw [weierstrassToCantorMultiplier_of_mem (Set.left_mem_Icc.mpr zero_le_one)]
      ring
    rw [h0, sub_zero]
    by_cases hyIcc : y ∈ Set.Icc (0 : ℝ) 1
    · rw [weierstrassToCantorMultiplier_of_mem hyIcc, abs_mul]
      have hy1 : |y - 1| ≤ 1 := by
        rw [abs_le]
        constructor <;> linarith [hyIcc.1, hyIcc.2]
      calc |y| * |y - 1| ≤ |y| * 1 := mul_le_mul_of_nonneg_left hy1 (abs_nonneg y)
        _ = |y| := mul_one _
        _ < ε / 2 := (lt_min_iff.mp hy).2
        _ < ε := half_lt_self hε
    · rw [weierstrassToCantorMultiplier_of_notMem hyIcc, abs_zero]
      exact hε
  · rcases lt_trichotomy x 1 with hx1 | rfl | hx1
    · refine (show ContinuousAt (fun t : ℝ ↦ t * (t - 1)) x by fun_prop).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hx0 hx1] with y hy
      exact weierstrassToCantorMultiplier_of_mem ⟨hy.1.le, hy.2.le⟩
    · rw [Metric.continuousAt_iff]
      intro ε hε
      refine ⟨min 1 (ε / 2), lt_min zero_lt_one (half_pos hε), fun y hy ↦ ?_⟩
      rw [Real.dist_eq] at hy ⊢
      have h1 : weierstrassToCantorMultiplier 1 = 0 := by
        rw [weierstrassToCantorMultiplier_of_mem (Set.right_mem_Icc.mpr zero_le_one)]
        ring
      rw [h1, sub_zero]
      by_cases hyIcc : y ∈ Set.Icc (0 : ℝ) 1
      · rw [weierstrassToCantorMultiplier_of_mem hyIcc, abs_mul]
        have hy0 : |y| ≤ 1 := by
          rw [abs_le]
          constructor <;> linarith [hyIcc.1, hyIcc.2]
        calc |y| * |y - 1| ≤ 1 * |y - 1| := mul_le_mul_of_nonneg_right hy0 (abs_nonneg _)
          _ = |y - 1| := one_mul _
          _ < ε / 2 := (lt_min_iff.mp hy).2
          _ < ε := half_lt_self hε
      · rw [weierstrassToCantorMultiplier_of_notMem hyIcc, abs_zero]
        exact hε
    · refine (continuousAt_const (y := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hx1] with y hy
      exact weierstrassToCantorMultiplier_of_notMem (fun h ↦ not_le_of_gt hy h.2)

private lemma not_differentiableAt_weierstrass_mul_cantorMult_zero :
    ¬ DifferentiableAt ℝ (fun x ↦ weierstrassFun x * weierstrassToCantorMultiplier x) 0 := by
  let h : ℝ → ℝ := fun x ↦ weierstrassFun x * weierstrassToCantorMultiplier x
  have hh0 : h 0 = 0 := by
    simp [h, weierstrassToCantorMultiplier_of_mem (Set.left_mem_Icc.mpr zero_le_one)]
  have hw0 : ContinuousAt weierstrassFun 0 := by
    rw [← mem_continuitySet_iff, continuitySet_weierstrassFun]
    exact Set.mem_univ 0
  have hleft : Tendsto (slope h 0) (𝓝[<] 0) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y (hy : y < 0)
    have hny : y ∉ Set.Icc (0 : ℝ) 1 := fun hm ↦ not_le_of_gt hy hm.1
    rw [slope_def_field, hh0, sub_zero]
    simp [h, weierstrassToCantorMultiplier_of_notMem hny]
  have hright : Tendsto (slope h 0) (𝓝[>] 0) (𝓝 (-(3 / 2))) := by
    have hlim0 : Tendsto (fun y : ℝ ↦ weierstrassFun y * (y - 1)) (𝓝[>] 0)
        (𝓝 (weierstrassFun 0 * (0 - 1))) :=
      hw0.continuousWithinAt.tendsto.mul
        ((continuous_id.sub continuous_const).continuousWithinAt.tendsto)
    have hlim : Tendsto (fun y : ℝ ↦ weierstrassFun y * (y - 1)) (𝓝[>] 0) (𝓝 (-(3 / 2))) := by
      have hval : weierstrassFun 0 * (0 - 1) = -(3 / 2) := by
        rw [weierstrassFun_zero]; norm_num
      rwa [hval] at hlim0
    refine hlim.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with y hy
    have hmem : y ∈ Set.Icc (0 : ℝ) 1 := ⟨hy.1.le, hy.2.le⟩
    rw [slope_def_field, hh0, sub_zero, sub_zero]
    simp only [h, weierstrassToCantorMultiplier_of_mem hmem]
    field_simp [hy.1.ne']
  exact not_differentiableAt_of_slope_ne hleft hright (by norm_num)

private lemma not_differentiableAt_weierstrass_mul_cantorMult_one :
    ¬ DifferentiableAt ℝ (fun x ↦ weierstrassFun x * weierstrassToCantorMultiplier x) 1 := by
  let h : ℝ → ℝ := fun x ↦ weierstrassFun x * weierstrassToCantorMultiplier x
  have hh1 : h 1 = 0 := by
    simp [h, weierstrassToCantorMultiplier_of_mem (Set.right_mem_Icc.mpr zero_le_one)]
  have hw1 : ContinuousAt weierstrassFun 1 := by
    rw [← mem_continuitySet_iff, continuitySet_weierstrassFun]
    exact Set.mem_univ 1
  have hleft : Tendsto (slope h 1) (𝓝[<] 1) (𝓝 (-(3 / 2))) := by
    have hlim0 : Tendsto (fun y : ℝ ↦ weierstrassFun y * y) (𝓝[<] 1)
        (𝓝 (weierstrassFun 1 * 1)) :=
      hw1.continuousWithinAt.tendsto.mul continuous_id.continuousWithinAt.tendsto
    have hlim : Tendsto (fun y : ℝ ↦ weierstrassFun y * y) (𝓝[<] 1) (𝓝 (-(3 / 2))) := by
      have hval : weierstrassFun 1 * 1 = -(3 / 2) := by
        have h1 : weierstrassFun ((1 : ℤ) : ℝ) = (-1 : ℝ) ^ (1 : ℤ) * (3 / 2) :=
          weierstrassFun_int 1
        rw [Int.cast_one] at h1
        rw [h1]
        norm_num
      rwa [hval] at hlim0
    refine hlim.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with y hy
    have hmem : y ∈ Set.Icc (0 : ℝ) 1 := ⟨hy.1.le, hy.2.le⟩
    have hne : y - 1 ≠ 0 := sub_ne_zero.mpr hy.2.ne
    rw [slope_def_field, hh1, sub_zero]
    simp only [h, weierstrassToCantorMultiplier_of_mem hmem]
    field_simp [hne]
  have hright : Tendsto (slope h 1) (𝓝[>] 1) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y (hy : 1 < y)
    have hny : y ∉ Set.Icc (0 : ℝ) 1 := fun hm ↦ not_le_of_gt hy hm.2
    rw [slope_def_field, hh1, sub_zero]
    simp [h, weierstrassToCantorMultiplier_of_notMem hny]
  exact not_differentiableAt_of_slope_ne hleft hright (by norm_num)

private lemma exists_mul_mem_funcBlockOf_weierstrassFun_cantorFun :
    ∃ g : ℝ → ℝ, (fun x ↦ weierstrassFun x * g x) ∈ funcBlockOf cantorFun := by
  refine ⟨weierstrassToCantorMultiplier, ?_⟩
  let h : ℝ → ℝ := fun x ↦ weierstrassFun x * weierstrassToCantorMultiplier x
  have hw_cont : Continuous weierstrassFun := by
    rw [continuous_iff_continuousAt]
    intro x
    rw [← mem_continuitySet_iff, continuitySet_weierstrassFun]
    exact Set.mem_univ x
  have hcont : continuitySet h = Set.univ := by
    ext x
    simp only [mem_continuitySet_iff, Set.mem_univ, iff_true]
    exact (hw_cont.mul continuous_weierstrassToCantorMultiplier).continuousAt
  have hdiff : differentiabilitySet h = (Set.Icc (0 : ℝ) 1)ᶜ := by
    ext x
    simp only [mem_differentiabilitySet_iff, Set.mem_compl_iff]
    refine ⟨fun hd hxIcc ↦ ?_, fun hxIcc ↦ ?_⟩
    · rcases eq_or_lt_of_le hxIcc.1 with rfl | hx0
      · exact not_differentiableAt_weierstrass_mul_cantorMult_zero hd
      · rcases eq_or_lt_of_le hxIcc.2 with rfl | hx1
        · exact not_differentiableAt_weierstrass_mul_cantorMult_one hd
        · have hev : (fun t ↦ weierstrassFun t * (t * (t - 1))) =ᶠ[𝓝 x] h := by
            filter_upwards [Ioo_mem_nhds hx0 hx1] with y hy
            simp only [h, weierstrassToCantorMultiplier_of_mem ⟨hy.1.le, hy.2.le⟩]
          have hd_prod : DifferentiableAt ℝ (fun t ↦ weierstrassFun t * (t * (t - 1))) x :=
            hd.congr_of_eventuallyEq hev
          have hpoly_ne : x * (x - 1) ≠ 0 :=
            mul_ne_zero hx0.ne' (sub_ne_zero.mpr hx1.ne)
          have hd_div : DifferentiableAt ℝ
              (fun t ↦ (weierstrassFun t * (t * (t - 1))) / (t * (t - 1))) x :=
            hd_prod.div (by fun_prop) hpoly_ne
          have hev_w : weierstrassFun =ᶠ[𝓝 x]
              (fun t ↦ (weierstrassFun t * (t * (t - 1))) / (t * (t - 1))) := by
            filter_upwards [Ioo_mem_nhds hx0 hx1] with y hy
            have hy_ne : y * (y - 1) ≠ 0 :=
              mul_ne_zero hy.1.ne' (sub_ne_zero.mpr hy.2.ne)
            exact (mul_div_cancel_right₀ _ hy_ne).symm
          have hw_diff : DifferentiableAt ℝ weierstrassFun x :=
            hd_div.congr_of_eventuallyEq hev_w
          have hmem : x ∈ differentiabilitySet weierstrassFun :=
            (mem_differentiabilitySet_iff).mpr hw_diff
          rw [differentiabilitySet_weierstrassFun] at hmem
          exact hmem
    · rw [Set.mem_Icc, not_and_or, not_le, not_le] at hxIcc
      rcases hxIcc with hx0 | hx1
      · refine (differentiableAt_const (0 : ℝ)).congr_of_eventuallyEq ?_
        filter_upwards [Iio_mem_nhds hx0] with y hy
        simp [h, weierstrassToCantorMultiplier_of_notMem (fun hm ↦ not_le_of_gt hy hm.1)]
      · refine (differentiableAt_const (0 : ℝ)).congr_of_eventuallyEq ?_
        filter_upwards [Ioi_mem_nhds hx1] with y hy
        simp [h, weierstrassToCantorMultiplier_of_notMem (fun hm ↦ not_le_of_gt hy hm.2)]
  have hcomp_unc : cardClass (Set.Icc (0 : ℝ) 1)ᶜ = .uncountable := by
    rw [cardClass_eq_uncountable_iff]
    intro hc
    have hsub : Set.Ioi (1 : ℝ) ⊆ (Set.Icc (0 : ℝ) 1)ᶜ := fun x hx hm ↦ by
      linarith [hm.2, Set.mem_Ioi.mp hx]
    exact not_countable_Ioi 1 (Set.Countable.mono hsub hc)
  rw [mem_funcBlockOf_iff, hcont, hdiff, compl_compl, continuitySet_cantorFun]
  obtain ⟨hC_d, hC_dc⟩ := cardClass_differentiabilitySet_cantorFun
  exact ⟨rfl, rfl, hcomp_unc.trans hC_d.symm,
    (cardClass_Icc_eq_uncountable zero_lt_one).trans hC_dc.symm⟩

/-- Theorem 3.12(ii): Weierstrass's function is connected to the Cantor
function ($W \overset{\mathrm{conn}}{\sim} C$) via $g(x) = x(x - 1)\mathbf{1}_{[0,1]}(x)$. -/
theorem connectedTo_weierstrassFun_cantorFun : weierstrassFun ~ᶜᵒⁿⁿ cantorFun :=
  (connectedTo_iff weierstrassFun cantorFun).mpr
    exists_mul_mem_funcBlockOf_weierstrassFun_cantorFun

/-! ### Theorem 3.12(iii): $W \overset{\mathrm{conn}}{\sim} D$ -/

private lemma exists_mul_mem_funcBlockOf_weierstrassFun_dirichletFun :
    ∃ g : ℝ → ℝ, (fun x ↦ weierstrassFun x * g x) ∈ funcBlockOf dirichletFun := by
  refine ⟨fun x ↦ dirichletFun x / weierstrassFun x, ?_⟩
  let h : ℝ → ℝ := fun x ↦ weierstrassFun x * (dirichletFun x / weierstrassFun x)
  have hw_cont : Continuous weierstrassFun := by
    rw [continuous_iff_continuousAt]
    intro x
    rw [← mem_continuitySet_iff, continuitySet_weierstrassFun]
    exact Set.mem_univ x
  have hcont : continuitySet h = ∅ := by
    ext x
    simp only [mem_continuitySet_iff, Set.mem_empty_iff_false, iff_false]
    intro hc
    by_cases hwx : weierstrassFun x = 0
    · have hhx : h x = 0 := by simp only [h, hwx, zero_mul]
      obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hc (1 / 2) (by norm_num)
      have hnot_zero : ∃ y ∈ Metric.ball x δ, weierstrassFun y ≠ 0 := by
        by_contra! hall
        have hev : weierstrassFun =ᶠ[𝓝 x] (fun _ ↦ (0 : ℝ)) := by
          filter_upwards [Metric.ball_mem_nhds x hδ] with y hy
          exact hall y hy
        have hw_diff : DifferentiableAt ℝ weierstrassFun x :=
          (differentiableAt_const (0 : ℝ)).congr_of_eventuallyEq hev
        have hmem : x ∈ differentiabilitySet weierstrassFun :=
          (mem_differentiabilitySet_iff).mpr hw_diff
        rw [differentiabilitySet_weierstrassFun] at hmem
        exact hmem
      obtain ⟨y, hy_ball, hwy⟩ := hnot_zero
      have hopen : IsOpen (Metric.ball x δ ∩ {z | weierstrassFun z ≠ 0}) :=
        Metric.isOpen_ball.inter (isOpen_ne.preimage hw_cont)
      obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.mp hopen y ⟨hy_ball, hwy⟩
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (sub_lt_self y hε)
      have hq_sub : (q : ℝ) ∈ Metric.ball y ε := by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hq2), neg_sub]
        linarith
      obtain ⟨hq_ball, hqw⟩ := hsub hq_sub
      have hhq : h (q : ℝ) = 1 := by
        simp only [h, mul_div_cancel₀ _ hqw, dirichletFun_rat]
      have hlt := hball hq_ball
      rw [Real.dist_eq, hhq, hhx, sub_zero, abs_of_pos zero_lt_one] at hlt
      linarith
    · have hopen : IsOpen {z | weierstrassFun z ≠ 0} := isOpen_ne.preimage hw_cont
      have hev : dirichletFun =ᶠ[𝓝 x] h := by
        filter_upwards [hopen.mem_nhds hwx] with y hy
        simp only [h, mul_div_cancel₀ _ hy]
      have hd_cont : ContinuousAt dirichletFun x := hc.congr_of_eventuallyEq hev
      have hmem : x ∈ continuitySet dirichletFun :=
        (mem_continuitySet_iff).mpr hd_cont
      rw [continuitySet_dirichletFun] at hmem
      exact hmem
  have hdiff : differentiabilitySet h = ∅ :=
    Set.eq_empty_of_subset_empty
      (hcont ▸ differentiabilitySet_subset_continuitySet h)
  rw [mem_funcBlockOf_iff, hcont, hdiff, continuitySet_dirichletFun,
    differentiabilitySet_dirichletFun]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Theorem 3.12(iii): Weierstrass's function is connected to the
Dirichlet function ($W \overset{\mathrm{conn}}{\sim} D$). -/
theorem connectedTo_weierstrassFun_dirichletFun : weierstrassFun ~ᶜᵒⁿⁿ dirichletFun :=
  (connectedTo_iff weierstrassFun dirichletFun).mpr
    exists_mul_mem_funcBlockOf_weierstrassFun_dirichletFun

/-! ### Theorem 3.12(iv): $T \overset{\mathrm{conn}}{\sim} D$ -/

private noncomputable def thomaeToDirichletMultiplier (x : ℝ) : ℝ :=
  @dite ℝ (∃ q : ℚ, (q : ℝ) = x) (Classical.propDecidable _)
    (fun h ↦ ((Classical.choose h).den : ℝ)) (fun _ ↦ 0)

private lemma exists_mul_mem_funcBlockOf_thomaeFun_dirichletFun :
    ∃ g : ℝ → ℝ, (fun x ↦ thomaeFun x * g x) ∈ funcBlockOf dirichletFun := by
  refine ⟨thomaeToDirichletMultiplier, ?_⟩
  have heq : (fun x ↦ thomaeFun x * thomaeToDirichletMultiplier x) = dirichletFun := by
    ext x
    by_cases hrat : ∃ q : ℚ, (q : ℝ) = x
    · rcases hrat with ⟨q, rfl⟩
      rw [thomaeFun_apply, Real.thomaeFunction_rat, dirichletFun_rat]
      simp only [thomaeToDirichletMultiplier]
      split_ifs with hex
      · have hchoose : Classical.choose hex = q :=
          Rat.cast_injective (Classical.choose_spec hex)
        rw [hchoose]
        have hden : (q.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_pos.ne'
        exact one_div_mul_cancel hden
      · exact absurd ⟨q, rfl⟩ hex
    · have hx : Irrational x := fun ⟨q, hq⟩ ↦ hrat ⟨q, hq⟩
      rw [thomaeFun_apply, Real.thomaeFunction_irrational hx, dirichletFun_irrational hx,
        zero_mul]
  rw [heq]
  exact equivalence_funcBlockOf.refl dirichletFun

/-- Theorem 3.12(iv): Thomae's function is connected to the Dirichlet
function ($T \overset{\mathrm{conn}}{\sim} D$). -/
theorem connectedTo_thomaeFun_dirichletFun : thomaeFun ~ᶜᵒⁿⁿ dirichletFun :=
  (connectedTo_iff thomaeFun dirichletFun).mpr
    exists_mul_mem_funcBlockOf_thomaeFun_dirichletFun

/-! ### Theorem 3.12(v) Disproof: $\neg (C \overset{\mathrm{conn}}{\sim} D)$ -/

private lemma not_exists_mul_mem_funcBlockOf_cantorFun_dirichletFun :
    ¬ ∃ g : ℝ → ℝ, (fun x ↦ cantorFun x * g x) ∈ funcBlockOf dirichletFun := by
  rintro ⟨g, hg⟩
  let h : ℝ → ℝ := fun x ↦ cantorFun x * g x
  have hsub : Set.Iio (0 : ℝ) ⊆ continuitySet h := by
    intro x hx
    rw [mem_continuitySet_iff]
    refine (continuousAt_const (y := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hx] with y hy
    simp only [h, cantorFun_apply, TauCeti.cantorFunction_of_nonpos hy.le, zero_mul]
  have hunc : cardClass (continuitySet h) = .uncountable := by
    rw [cardClass_eq_uncountable_iff]
    intro hc
    exact not_countable_Iio 0 (hc.mono hsub)
  rw [mem_funcBlockOf_iff, continuitySet_dirichletFun,
    (cardClass_eq_empty_iff _).mpr rfl] at hg
  change cardClass (continuitySet h) = .empty ∧ _ at hg
  rw [hunc] at hg
  cases hg.1

/-- Disproof of Theorem 3.12(v) (`\label{thmgraph}`, Erratum item 5): the Cantor function is not
connected to the Dirichlet function ($\neg (C \overset{\mathrm{conn}}{\sim} D)$), because
$C(x) g(x) = 0$ on $(-\infty, 0]$ makes $C g$ continuous on the uncountable interval $(-\infty, 0)$,
so $C g \notin [D]$. -/
theorem not_connectedTo_cantorFun_dirichletFun : ¬ (cantorFun ~ᶜᵒⁿⁿ dirichletFun) := by
  rw [connectedTo_iff]
  exact not_exists_mul_mem_funcBlockOf_cantorFun_dirichletFun

end Papers.arxiv_2308_06297
