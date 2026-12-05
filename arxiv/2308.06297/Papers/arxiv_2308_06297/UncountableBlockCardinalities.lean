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

public import Mathlib.SetTheory.Cardinal.Continuum
public import Papers.arxiv_2308_06297.Defs

import PaperLib.Analysis.SpecialFunctions.ThomaeFunction
import PaperLib.Analysis.SpecialFunctions.WeierstrassFunction
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Pi.Irrational
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Instances.RatLemmas
import Papers.arxiv_2308_06297.CantorDirichlet
import Papers.arxiv_2308_06297.Partition
import Papers.arxiv_2308_06297.Preliminaries
import Papers.arxiv_2308_06297.SpecialFunctions
import TauCeti.Analysis.SpecialFunctions.CantorFunction

/-!
# Cardinalities of the 10 Uncountably Discontinuous Blocks (Theorem 3.8, Rows 1–10)

This module proves that each of the first 10 partition blocks $[f_1], \dots, [f_{10}]$
(`i.val < 10`) of $F(\mathbb{R}, \mathbb{R})$ has cardinality $2^{\mathfrak{c}}$, forming the
uncountably discontinuous half of Theorem 3.8 of `arXiv:2308.06297v1`
under standard Lean axioms:

1. **Blocks $i = 0, \dots, 5$ (`card_funcBlock_of_le_five`)**: Injecting
   $\{x \in \mathbb{R} \mid \mathrm{Irrational}(x)\} \to (-\infty, 0]$ into $[f_1]$ via
   rationally-1 branches and into $[f_2], \dots, [f_6]$ via smooth zero masks times
   $2 + \arctan \circ \mathrm{irrBranchFun}$ yields $\# [f_i] = 2^{\mathfrak{c}}$.
2. **Blocks $i = 6, \dots, 9$ (`card_funcBlock_of_six_to_nine`)**: Injecting continuum-size
   subsets $A \subseteq C$ of the ternary Cantor set (`card_uncountable_subsets_cantorSet`) into
   $[f_7], \dots, [f_{10}]$ by embedding $(A + 9)/4 \subset [2, 3]$ against the Weierstrass
   background on $[2, 3]$ and the repaired Cantor–Dirichlet / piecewise-Weierstrass bases outside
   $[2, 3]$ yields $\# [f_i] = 2^{\mathfrak{c}}$.

## Main declarations

* `Papers.arxiv_2308_06297.card_funcBlock_of_lt_ten`: `#(funcBlock i) = (2 : Cardinal) ^ 𝔠`
  for all `i : Fin 28` with `i.val < 10`.

## Source correspondence

* `main.tex` (`arXiv:2308.06297v1`):
  - `\label{thm.blockcard}` (lines 314–329, cases $1 \le i \le 10$): `card_funcBlock_of_lt_ten`.

## Formalization Notes

None in Theorem 3.8; cases $7 \le i \le 10$ (`i = 6..9`) use the repaired periodic-complement
Cantor–Dirichlet functions `cantorTentDirichletFun` and `cantorCosDirichletFun` (see
`README.md#formalization-notes`).
-/

public section

open Cardinal Filter Set Topology
open scoped Cardinal

namespace Papers.arxiv_2308_06297

private lemma cardClass_uncountable_of_superset {A B : Set ℝ} (hsub : A ⊆ B)
    (hA : cardClass A = .uncountable) : cardClass B = .uncountable := by
  rw [cardClass_eq_uncountable_iff] at hA ⊢; exact fun hB ↦ hA (hB.mono hsub)

private lemma cardClass_compl_of_countable {A : Set ℝ} (hA : A.Countable) :
    cardClass Aᶜ = .uncountable := by
  rw [cardClass_eq_uncountable_iff]; intro hAc
  have huniv : (A ∪ Aᶜ).Countable := hA.union hAc
  rw [Set.union_compl_self] at huniv; exact Set.not_countable_univ huniv

private lemma cardClass_uncountable_of_Ioo {a b : ℝ} (hab : a < b) {S : Set ℝ}
    (hsub : Set.Ioo a b ⊆ S) : cardClass S = .uncountable := by
  rw [cardClass_eq_uncountable_iff]; intro hcnt
  have hle : #S ≤ ℵ₀ := Cardinal.le_aleph0_iff_set_countable.mpr hcnt
  have hlt : 𝔠 ≤ #S := Cardinal.mk_Ioo_real hab ▸ Cardinal.mk_le_mk_of_subset hsub
  exact not_le_of_gt Cardinal.aleph0_lt_continuum (hlt.trans hle)

private lemma cardClass_empty : cardClass (∅ : Set ℝ) = .empty :=
  (cardClass_eq_empty_iff _).mpr rfl

private lemma cardClass_univ : cardClass (Set.univ : Set ℝ) = .uncountable :=
  (cardClass_eq_uncountable_iff _).mpr Set.not_countable_univ

private lemma cardClass_singleton (a : ℝ) : cardClass ({a} : Set ℝ) = .nonemptyFinite :=
  (cardClass_eq_nonemptyFinite_iff _).mpr ⟨Set.singleton_nonempty a, Set.finite_singleton a⟩

private lemma cardClass_singleton_compl (a : ℝ) : cardClass ({a} : Set ℝ)ᶜ = .uncountable :=
  cardClass_compl_of_countable (Set.finite_singleton a).countable

private lemma cardClass_range_int : cardClass (Set.range (Int.cast : ℤ → ℝ)) = .denumerable :=
  (cardClass_eq_denumerable_iff _).mpr
    ⟨Set.countable_range _, Set.infinite_range_of_injective Int.cast_injective⟩

private lemma cardClass_range_int_compl :
    cardClass (Set.range (Int.cast : ℤ → ℝ))ᶜ = .uncountable :=
  cardClass_compl_of_countable (Set.countable_range _)


private lemma hasDerivAt_zero_mul_of_bdd {f g : ℝ → ℝ} {x : ℝ}
    (hf : HasDerivAt f 0 x) (hf0 : f x = 0)
    (hbdd : ∃ M : ℝ, 0 < M ∧ ∀ᶠ y in 𝓝 x, |g y| ≤ M) :
    DifferentiableAt ℝ (fun y ↦ f y * g y) x := by
  obtain ⟨M, hM, hgb⟩ := hbdd
  have hsl := hasDerivAt_iff_tendsto_slope.mp hf
  suffices HasDerivAt (fun y ↦ f y * g y) 0 x from this.differentiableAt
  rw [hasDerivAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]; intro ε hε
  obtain ⟨δ₁, hδ₁, hb₁⟩ := Metric.tendsto_nhdsWithin_nhds.mp hsl (ε / M) (div_pos hε hM)
  obtain ⟨δ₂, hδ₂, hb₂⟩ := Metric.eventually_nhds_iff.mp hgb
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun y hyne hy ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, slope_def_field, hf0, zero_mul, sub_zero, abs_div, abs_mul]
  have h1 : |f y| / |y - x| < ε / M := by
    simpa [Real.dist_eq, slope_def_field, hf0, abs_div] using
      hb₁ hyne (lt_of_lt_of_le hy (min_le_left _ _))
  calc |f y| * |g y| / |y - x| = (|f y| / |y - x|) * |g y| := by ring
    _ ≤ (|f y| / |y - x|) * M :=
        mul_le_mul_of_nonneg_left (hb₂ (lt_of_lt_of_le hy (min_le_right _ _))) (by positivity)
    _ < (ε / M) * M := mul_lt_mul_of_pos_right h1 hM
    _ = ε := div_mul_cancel₀ ε hM.ne'

private lemma abs_weierstrassFun_le (x : ℝ) : |weierstrassFun x| ≤ 3 / 2 := by
  have h := Real.abs_weierstrassCosineSeries_le (a := 1 / 3) (b := 21) (by norm_num) (by norm_num) x
  norm_num at h; simpa [weierstrassFun_apply] using h

private lemma weierstrassFun_zero_eq : weierstrassFun 0 = 3 / 2 := by
  have h := Real.weierstrassCosineSeries_zero (a := 1 / 3) 21 (by norm_num)
  norm_num at h; simpa [weierstrassFun_apply] using h

private lemma sin_pi_mul_eq_zero_iff (x : ℝ) :
    Real.sin (Real.pi * x) = 0 ↔ x ∈ Set.range (Int.cast : ℤ → ℝ) := by
  rw [Real.sin_eq_zero_iff]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, mul_left_cancel₀ Real.pi_pos.ne' (by linarith)⟩,
    fun ⟨k, hk⟩ ↦ ⟨k, hk ▸ mul_comm _ _⟩⟩

private lemma deriv_sin_pi_mul_int_ne_zero (k : ℤ) :
    deriv (fun y ↦ Real.sin (Real.pi * y)) (k : ℝ) ≠ 0 := by
  have hd : HasDerivAt (fun y ↦ Real.sin (Real.pi * y))
      (Real.cos (Real.pi * (k : ℝ)) * (Real.pi * 1)) (k : ℝ) :=
    (Real.hasDerivAt_sin (Real.pi * (k : ℝ))).comp (k : ℝ)
      ((hasDerivAt_id (k : ℝ)).const_mul Real.pi)
  rw [hd.deriv, mul_one, mul_comm Real.pi _, Real.cos_int_mul_pi]
  exact mul_ne_zero (zpow_ne_zero k (by norm_num)) Real.pi_pos.ne'


/-! ### Uncountable Discontinuous Blocks `i = 0..5` -/

private lemma continuitySet_eq_empty_of_rat_irr {f : ℝ → ℝ} {a b : ℝ} (hab : b < a)
    (hrat : ∀ q : ℚ, f q = a) (hirr : ∀ {x : ℝ}, Irrational x → f x ≤ b) :
    continuitySet f = ∅ := by
  ext x; simp only [mem_continuitySet_iff, Set.mem_empty_iff_false, iff_false]; intro hc
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hc ((a - b) / 2) (by linarith)
  by_cases hq : ∃ q : ℚ, (q : ℝ) = x
  · rcases hq with ⟨q, rfl⟩
    obtain ⟨y, hy_irr, _, hyx⟩ := exists_irrational_btwn (sub_lt_self (q : ℝ) hδ)
    have hlt := hball (show dist y (q : ℝ) < δ by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hyx), neg_sub]; linarith)
    rw [Real.dist_eq, hrat, abs_of_neg (by linarith [hirr hy_irr]), neg_sub] at hlt
    linarith [hirr hy_irr]
  · have hx_irr : Irrational x := fun ⟨q, hq'⟩ ↦ hq ⟨q, hq'⟩
    obtain ⟨q, _, hqx⟩ := exists_rat_btwn (sub_lt_self x hδ)
    have hlt := hball (show dist (q : ℝ) x < δ by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hqx), neg_sub]; linarith)
    rw [Real.dist_eq, hrat, abs_of_pos (by linarith [hirr hx_irr])] at hlt
    linarith [hirr hx_irr]

private def IrrSet : Set ℝ := {x : ℝ | Irrational x}

private lemma card_irrSet : #IrrSet = 𝔠 := by
  have hcompl : IrrSet = (Set.range ((↑) : ℚ → ℝ))ᶜ := by ext x; simp [IrrSet, Irrational]
  have hrat_le : #(Set.range ((↑) : ℚ → ℝ)) ≤ ℵ₀ :=
    Cardinal.le_aleph0_iff_set_countable.mpr (Set.countable_range _)
  have hsum : #(Set.range ((↑) : ℚ → ℝ)) + #IrrSet = 𝔠 := by
    rw [hcompl, ← Cardinal.mk_real]; exact Cardinal.mk_sum_compl (Set.range ((↑) : ℚ → ℝ))
  refine le_antisymm (Cardinal.mk_real ▸ Cardinal.mk_set_le IrrSet) ?_
  by_contra hlt; push Not at hlt
  exact not_lt_of_ge hsum.ge (Cardinal.add_lt_of_lt Cardinal.aleph0_le_continuum
    (lt_of_le_of_lt hrat_le Cardinal.aleph0_lt_continuum) hlt)

private lemma card_Iic_zero : #(Set.Iic (0 : ℝ)) = 𝔠 := by
  refine le_antisymm (Cardinal.mk_real ▸ Cardinal.mk_set_le _) ?_
  rw [← Cardinal.mk_Ioo_real (by norm_num : (-1 : ℝ) < 0)]
  exact Cardinal.mk_le_mk_of_subset fun _ hx ↦ hx.2.le

private lemma card_irrBranchType : #(IrrSet → Set.Iic (0 : ℝ)) = 2 ^ 𝔠 := by
  simp [card_irrSet, card_Iic_zero, Cardinal.power_self_eq Cardinal.aleph0_le_continuum]

private noncomputable def irrBranchFun (h : IrrSet → Set.Iic (0 : ℝ)) (x : ℝ) : ℝ := by
  classical
  exact if hx : Irrational x then (h ⟨x, hx⟩).1 else 1

private lemma irrBranchFun_rat (h : IrrSet → Set.Iic (0 : ℝ)) (q : ℚ) :
    irrBranchFun h (q : ℝ) = 1 := by
  classical
  have hnot : ¬ Irrational (q : ℝ) := fun hq ↦ hq ⟨q, rfl⟩
  simp [irrBranchFun, hnot]

private lemma irrBranchFun_irrational (h : IrrSet → Set.Iic (0 : ℝ)) {x : ℝ} (hx : Irrational x) :
    irrBranchFun h x = (h ⟨x, hx⟩).1 := by
  classical
  simp [irrBranchFun, hx]

private lemma irrBranchFun_irrational_nonpos (h : IrrSet → Set.Iic (0 : ℝ)) {x : ℝ}
    (hx : Irrational x) : irrBranchFun h x ≤ 0 := by
  rw [irrBranchFun_irrational h hx]; exact (h ⟨x, hx⟩).2

private lemma irrBranchFun_injective : Function.Injective irrBranchFun := fun h₁ h₂ heq ↦ by
  ext ⟨x, hx⟩; rw [← irrBranchFun_irrational h₁ hx, ← irrBranchFun_irrational h₂ hx, heq]

private lemma continuitySet_irrBranchFun (h : IrrSet → Set.Iic (0 : ℝ)) :
    continuitySet (irrBranchFun h) = ∅ :=
  continuitySet_eq_empty_of_rat_irr zero_lt_one (irrBranchFun_rat h)
    (irrBranchFun_irrational_nonpos h)

private lemma irrBranchFun_mem_funcBlock_zero (h : IrrSet → Set.Iic (0 : ℝ)) :
    irrBranchFun h ∈ funcBlock ⟨0, by omega⟩ := by
  have hd : differentiabilitySet (irrBranchFun h) = ∅ :=
    Set.eq_empty_of_subset_empty
      (continuitySet_irrBranchFun h ▸ differentiabilitySet_subset_continuitySet _)
  rw [mem_funcBlock_iff, continuitySet_irrBranchFun, hd, Set.compl_empty]
  exact ⟨cardClass_empty, cardClass_univ, cardClass_empty, cardClass_univ⟩

private noncomputable def irrStepFun (h : IrrSet → Set.Iic (0 : ℝ)) (x : ℝ) : ℝ :=
  2 + Real.arctan (irrBranchFun h x)

private lemma irrStepFun_injective : Function.Injective irrStepFun := fun h₁ h₂ heq ↦ by
  apply irrBranchFun_injective; ext x
  exact Real.arctan_strictMono.injective (add_left_cancel (congr_fun heq x))

private lemma irrStepFun_pos (h : IrrSet → Set.Iic (0 : ℝ)) (x : ℝ) : 0 < irrStepFun h x := by
  have := Real.neg_pi_div_two_lt_arctan (irrBranchFun h x); have := Real.pi_lt_four
  dsimp only [irrStepFun]; linarith

private lemma abs_irrStepFun_le_four (h : IrrSet → Set.Iic (0 : ℝ)) (x : ℝ) :
    |irrStepFun h x| ≤ 4 := by
  rw [abs_of_pos (irrStepFun_pos h x)]
  have := Real.arctan_lt_pi_div_two (irrBranchFun h x); have := Real.pi_lt_four
  dsimp only [irrStepFun]; linarith

private lemma irrStepFun_rat (h : IrrSet → Set.Iic (0 : ℝ)) (q : ℚ) :
    irrStepFun h (q : ℝ) = 2 + Real.arctan 1 := by simp [irrStepFun, irrBranchFun_rat]

private lemma irrStepFun_irrational_le_two (h : IrrSet → Set.Iic (0 : ℝ)) {x : ℝ}
    (hx : Irrational x) : irrStepFun h x ≤ 2 := by
  dsimp only [irrStepFun]
  have hle : Real.arctan (irrBranchFun h x) ≤ 0 :=
    Real.arctan_zero ▸ Real.arctan_mono (irrBranchFun_irrational_nonpos h hx)
  linarith

private lemma continuitySet_irrStepFun (h : IrrSet → Set.Iic (0 : ℝ)) :
    continuitySet (irrStepFun h) = ∅ :=
  continuitySet_eq_empty_of_rat_irr (by linarith [Real.arctan_pos.mpr zero_lt_one])
    (irrStepFun_rat h) (irrStepFun_irrational_le_two h)

private lemma continuitySet_mul_irrStepFun {g : ℝ → ℝ} {Z : Set ℝ}
    (hg : Differentiable ℝ g) (hZ : ∀ x, g x = 0 ↔ x ∈ Z) (h : IrrSet → Set.Iic (0 : ℝ)) :
    continuitySet (fun x ↦ g x * irrStepFun h x) = Z := by
  ext x; simp only [mem_continuitySet_iff]
  by_cases hx : x ∈ Z
  · simp only [hx, iff_true]
    rw [Metric.continuousAt_iff]; intro ε hε
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp (hg x).continuousAt (ε / 4) (by positivity)
    refine ⟨δ, hδ, fun y hy ↦ ?_⟩
    have hg0 : g x = 0 := (hZ x).mpr hx
    rw [Real.dist_eq, hg0, zero_mul, sub_zero, abs_mul]
    have h1 : |g y| < ε / 4 := by simpa [Real.dist_eq, hg0] using hball hy
    calc |g y| * |irrStepFun h y| ≤ |g y| * 4 :=
          mul_le_mul_of_nonneg_left (abs_irrStepFun_le_four h y) (abs_nonneg _)
      _ < (ε / 4) * 4 := mul_lt_mul_of_pos_right h1 (by norm_num)
      _ = ε := by ring
  · simp only [hx, iff_false]; intro hmul
    have hg0 : g x ≠ 0 := mt (hZ x).mp hx
    have hev : (fun t ↦ (g t * irrStepFun h t) / g t) =ᶠ[𝓝 x] irrStepFun h :=
      ((hg x).continuousAt.eventually_ne hg0).mono fun y hy ↦ mul_div_cancel_left₀ _ hy
    have hmem : x ∈ continuitySet (irrStepFun h) :=
      mem_continuitySet_iff.mpr ((hmul.div (hg x).continuousAt hg0).congr_of_eventuallyEq hev.symm)
    rw [continuitySet_irrStepFun] at hmem; exact hmem

private lemma differentiabilitySet_mul_irrStepFun {g : ℝ → ℝ} {Z : Set ℝ}
    (hg : Differentiable ℝ g) (hZ : ∀ x, g x = 0 ↔ x ∈ Z) (h : IrrSet → Set.Iic (0 : ℝ)) :
    differentiabilitySet (fun x ↦ g x * irrStepFun h x) = {x ∈ Z | deriv g x = 0} := by
  ext x; simp only [mem_differentiabilitySet_iff, Set.mem_ofPred_eq]
  by_cases hx : x ∈ Z
  · simp only [hx, true_and]
    have hg0 : g x = 0 := (hZ x).mpr hx
    by_cases hder : deriv g x = 0
    · simp only [hder, iff_true]
      exact hasDerivAt_zero_mul_of_bdd (hder ▸ (hg x).hasDerivAt) hg0
        ⟨4, by norm_num, Eventually.of_forall (abs_irrStepFun_le_four h)⟩
    · simp only [hder, iff_false]; intro hd
      have hsl := hasDerivAt_iff_tendsto_slope.mp hd.hasDerivAt
      have hg_sl := hasDerivAt_iff_tendsto_slope.mp (hg x).hasDerivAt
      have htend_inv : Tendsto (fun m : ℕ ↦ 1 / ((m : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (Filter.tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
      choose q hq1 hq2 using fun m : ℕ ↦
        exists_rat_btwn (lt_add_of_pos_right x (by positivity : (0 : ℝ) < 1 / ((m : ℝ) + 1)))
      choose w hw_irr hw1 hw2 using fun m : ℕ ↦
        exists_irrational_btwn (lt_add_of_pos_right x (by positivity : (0 : ℝ) < 1 / ((m : ℝ) + 1)))
      have hqtend : Tendsto (fun m : ℕ ↦ (q m : ℝ)) atTop (𝓝[≠] x) :=
        tendsto_nhdsWithin_iff.mpr ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le
          (g := fun _ ↦ x) (h := fun m : ℕ ↦ x + 1 / ((m : ℝ) + 1)) tendsto_const_nhds
          (by simpa using tendsto_const_nhds.add htend_inv)
          (fun m ↦ (hq1 m).le) (fun m ↦ (hq2 m).le), Eventually.of_forall fun m ↦ (hq1 m).ne'⟩
      have hwtend : Tendsto w atTop (𝓝[≠] x) :=
        tendsto_nhdsWithin_iff.mpr ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le
          (g := fun _ ↦ x) (h := fun m : ℕ ↦ x + 1 / ((m : ℝ) + 1)) tendsto_const_nhds
          (by simpa using tendsto_const_nhds.add htend_inv)
          (fun m ↦ (hw1 m).le) (fun m ↦ (hw2 m).le), Eventually.of_forall fun m ↦ (hw1 m).ne'⟩
      have hLq : deriv (fun y ↦ g y * irrStepFun h y) x = deriv g x * (2 + Real.arctan 1) := by
        have hcomp : Tendsto (fun m : ℕ ↦ slope g x (q m : ℝ) * (2 + Real.arctan 1))
            atTop (𝓝 (deriv g x * (2 + Real.arctan 1))) := (hg_sl.comp hqtend).mul_const _
        have heq : (fun m : ℕ ↦ slope (fun y ↦ g y * irrStepFun h y) x (q m : ℝ)) =
            fun m : ℕ ↦ slope g x (q m : ℝ) * (2 + Real.arctan 1) := by
          ext m; simp [slope_def_field, hg0, irrStepFun_rat, div_mul_eq_mul_div]
        rw [← heq] at hcomp; exact tendsto_nhds_unique (hsl.comp hqtend) hcomp
      have hLw := hsl.comp hwtend
      have hg_w := hg_sl.comp hwtend
      have harctan_pos : 0 < Real.arctan 1 := Real.arctan_pos.mpr zero_lt_one
      have hslope_w : ∀ m : ℕ, slope (fun y ↦ g y * irrStepFun h y) x (w m) =
          slope g x (w m) * irrStepFun h (w m) := fun m ↦ by
        simp [slope_def_field, hg0, div_mul_eq_mul_div]
      rcases lt_or_gt_of_ne hder with hneg | hpos
      · have hlim_ge : deriv g x * 2 ≤ deriv (fun y ↦ g y * irrStepFun h y) x :=
          le_of_tendsto_of_tendsto (hg_w.mul_const 2) hLw (by
            filter_upwards [hg_w.eventually (gt_mem_nhds hneg)] with m hm
            dsimp only [Function.comp_def]; rw [hslope_w]
            exact mul_le_mul_of_nonpos_left (irrStepFun_irrational_le_two h (hw_irr m)) hm.le)
        nlinarith
      · have hlim_le : deriv (fun y ↦ g y * irrStepFun h y) x ≤ deriv g x * 2 :=
          le_of_tendsto_of_tendsto hLw (hg_w.mul_const 2) (by
            filter_upwards [hg_w.eventually (lt_mem_nhds hpos)] with m hm
            dsimp only [Function.comp_def]; rw [hslope_w]
            exact mul_le_mul_of_nonneg_left (irrStepFun_irrational_le_two h (hw_irr m)) hm.le)
        nlinarith
  · simp only [hx, false_and, iff_false]; intro hd
    have hmem : x ∈ continuitySet (fun y ↦ g y * irrStepFun h y) :=
      mem_continuitySet_iff.mpr hd.continuousAt
    rw [continuitySet_mul_irrStepFun hg hZ h] at hmem; exact hx hmem

private noncomputable def smoothZeroMask (n : ℕ) (x : ℝ) : ℝ :=
  match n with
  | 1 => x - 1
  | 2 => (x - 1) ^ 2
  | 3 => Real.sin (Real.pi * x)
  | 4 => Real.sin (Real.pi * x) * (x - 1)
  | _ => Real.sin (Real.pi * x) ^ 2

private lemma differentiable_smoothZeroMask (n : ℕ) : Differentiable ℝ (smoothZeroMask n) := by
  rcases eq_or_ne n 1 with rfl | _
  · have heq : smoothZeroMask 1 = fun x : ℝ ↦ x - 1 := rfl
    rw [heq]; fun_prop
  · rcases eq_or_ne n 2 with rfl | _
    · have heq : smoothZeroMask 2 = fun x : ℝ ↦ (x - 1) ^ 2 := rfl
      rw [heq]; fun_prop
    · rcases eq_or_ne n 3 with rfl | _
      · have heq : smoothZeroMask 3 = fun x : ℝ ↦ Real.sin (Real.pi * x) := rfl
        rw [heq]; fun_prop
      · rcases eq_or_ne n 4 with rfl | _
        · have heq : smoothZeroMask 4 = fun x : ℝ ↦ Real.sin (Real.pi * x) * (x - 1) := rfl
          rw [heq]; fun_prop
        · have heq : smoothZeroMask n = fun x ↦ Real.sin (Real.pi * x) ^ 2 := by
            ext x; simp [smoothZeroMask]
          rw [heq]; fun_prop

private lemma smoothZeroMask_ne_zero_of_irrational (n : ℕ) {x : ℝ} (hx : Irrational x) :
    smoothZeroMask n x ≠ 0 := by
  have hne1 : x - 1 ≠ 0 := sub_ne_zero.mpr fun h ↦ hx ⟨1, by simpa using h.symm⟩
  have hsin : Real.sin (Real.pi * x) ≠ 0 :=
    mt (sin_pi_mul_eq_zero_iff x).mp fun ⟨k, hk⟩ ↦ hx ⟨(k : ℚ), by simpa using hk⟩
  rcases eq_or_ne n 1 with rfl | _
  · simp [smoothZeroMask, hne1]
  · rcases eq_or_ne n 2 with rfl | _
    · simp [smoothZeroMask, hne1]
    · rcases eq_or_ne n 3 with rfl | _
      · simp [smoothZeroMask, hsin]
      · rcases eq_or_ne n 4 with rfl | _
        · simp [smoothZeroMask, hsin, hne1]
        · simp [smoothZeroMask, hsin]

private lemma smoothZeroMask_mul_irrStepFun_mem_funcBlock {i : Fin 28}
    (hi1 : 1 ≤ i.val) (hi5 : i.val ≤ 5) (h : IrrSet → Set.Iic (0 : ℝ)) :
    (fun x ↦ smoothZeroMask i.val x * irrStepFun h x) ∈ funcBlock i := by
  have hdiff := differentiable_smoothZeroMask i.val
  rcases i with ⟨iv, hiv⟩
  interval_cases iv
  · have hZ : ∀ x, smoothZeroMask 1 x = 0 ↔ x ∈ ({(1 : ℝ)} : Set ℝ) := fun x ↦ by
      simp [smoothZeroMask, sub_eq_zero]
    have hD : {x ∈ ({(1 : ℝ)} : Set ℝ) | deriv (smoothZeroMask 1) x = 0} = ∅ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
      rintro ⟨rfl, hder⟩
      have hd : HasDerivAt (fun y : ℝ ↦ y - 1) 1 1 := (hasDerivAt_id (1 : ℝ)).sub_const 1
      change deriv (fun y : ℝ ↦ y - 1) 1 = 0 at hder; rw [hd.deriv] at hder; norm_num at hder
    rw [mem_funcBlock_iff, continuitySet_mul_irrStepFun hdiff hZ,
      differentiabilitySet_mul_irrStepFun hdiff hZ, hD, Set.compl_empty]
    exact ⟨cardClass_singleton 1, cardClass_singleton_compl 1, cardClass_empty, cardClass_univ⟩
  · have hZ : ∀ x, smoothZeroMask 2 x = 0 ↔ x ∈ ({(1 : ℝ)} : Set ℝ) := fun x ↦ by
      simp [smoothZeroMask, sub_eq_zero]
    have hD : {x ∈ ({(1 : ℝ)} : Set ℝ) | deriv (smoothZeroMask 2) x = 0} = {(1 : ℝ)} := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, and_iff_left_iff_imp]
      rintro rfl
      have hd : HasDerivAt (fun y : ℝ ↦ (y - 1) ^ 2) 0 1 := by
        have hd0 := ((hasDerivAt_id (1 : ℝ)).sub_const 1).pow 2
        rw [show (2 : ℕ) * (id (1 : ℝ) - 1) ^ (2 - 1) * 1 = 0 by norm_num] at hd0
        exact hd0
      change deriv (fun y : ℝ ↦ (y - 1) ^ 2) 1 = 0; exact hd.deriv
    rw [mem_funcBlock_iff, continuitySet_mul_irrStepFun hdiff hZ,
      differentiabilitySet_mul_irrStepFun hdiff hZ, hD]
    exact ⟨cardClass_singleton 1, cardClass_singleton_compl 1,
      cardClass_singleton 1, cardClass_singleton_compl 1⟩
  · have hZ : ∀ x, smoothZeroMask 3 x = 0 ↔ x ∈ Set.range (Int.cast : ℤ → ℝ) :=
      sin_pi_mul_eq_zero_iff
    have hD : {x ∈ Set.range (Int.cast : ℤ → ℝ) | deriv (smoothZeroMask 3) x = 0} = ∅ := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_range, Set.mem_empty_iff_false, iff_false]
      rintro ⟨⟨k, rfl⟩, hder⟩; exact deriv_sin_pi_mul_int_ne_zero k hder
    rw [mem_funcBlock_iff, continuitySet_mul_irrStepFun hdiff hZ,
      differentiabilitySet_mul_irrStepFun hdiff hZ, hD, Set.compl_empty]
    exact ⟨cardClass_range_int, cardClass_range_int_compl, cardClass_empty, cardClass_univ⟩
  · have hZ : ∀ x, smoothZeroMask 4 x = 0 ↔ x ∈ Set.range (Int.cast : ℤ → ℝ) := fun x ↦ by
      simp only [smoothZeroMask, mul_eq_zero, sin_pi_mul_eq_zero_iff, Set.mem_range, sub_eq_zero]
      exact ⟨fun h ↦ h.elim id fun h1 ↦ ⟨1, by simpa using h1.symm⟩, Or.inl⟩
    have hD : {x ∈ Set.range (Int.cast : ℤ → ℝ) | deriv (smoothZeroMask 4) x = 0} =
        {(1 : ℝ)} := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_range, Set.mem_singleton_iff]
      have hderiv_at : ∀ z : ℝ, deriv (smoothZeroMask 4) z =
          deriv (fun y ↦ Real.sin (Real.pi * y)) z * (z - 1) + Real.sin (Real.pi * z) * 1 :=
        fun z ↦ (((Real.differentiable_sin.comp (differentiable_id.const_mul Real.pi))
          z).hasDerivAt.mul ((hasDerivAt_id z).sub_const 1)).deriv
      constructor
      · rintro ⟨⟨k, rfl⟩, hder⟩
        rw [hderiv_at, (sin_pi_mul_eq_zero_iff (k : ℝ)).mpr ⟨k, rfl⟩,
          zero_mul, add_zero, mul_eq_zero] at hder
        rcases hder with hs | hk1
        · exact absurd hs (deriv_sin_pi_mul_int_ne_zero k)
        · exact sub_eq_zero.mp hk1
      · rintro rfl; refine ⟨⟨1, by simp⟩, ?_⟩; rw [hderiv_at]; simp
    rw [mem_funcBlock_iff, continuitySet_mul_irrStepFun hdiff hZ,
      differentiabilitySet_mul_irrStepFun hdiff hZ, hD]
    exact ⟨cardClass_range_int, cardClass_range_int_compl,
      cardClass_singleton 1, cardClass_singleton_compl 1⟩
  · have hZ : ∀ x, smoothZeroMask 5 x = 0 ↔ x ∈ Set.range (Int.cast : ℤ → ℝ) := fun x ↦ by
      simp [smoothZeroMask, sin_pi_mul_eq_zero_iff]
    have hD : {x ∈ Set.range (Int.cast : ℤ → ℝ) | deriv (smoothZeroMask 5) x = 0} =
        Set.range (Int.cast : ℤ → ℝ) := by
      ext x; simp only [Set.mem_ofPred_eq, and_iff_left_iff_imp]; intro hx
      have hd : HasDerivAt (fun y ↦ Real.sin (Real.pi * y) ^ 2)
          (2 * Real.sin (Real.pi * x) ^ 1 * deriv (fun y ↦ Real.sin (Real.pi * y)) x) x :=
        ((Real.differentiable_sin.comp (differentiable_id.const_mul Real.pi)) x).hasDerivAt.pow 2
      change deriv (fun y ↦ Real.sin (Real.pi * y) ^ 2) x = 0
      rw [hd.deriv, (sin_pi_mul_eq_zero_iff x).mpr hx]; ring
    rw [mem_funcBlock_iff, continuitySet_mul_irrStepFun hdiff hZ,
      differentiabilitySet_mul_irrStepFun hdiff hZ, hD]
    exact ⟨cardClass_range_int, cardClass_range_int_compl,
      cardClass_range_int, cardClass_range_int_compl⟩

private lemma card_funcBlock_of_le_five {i : Fin 28} (hi : i.val ≤ 5) :
    #(funcBlock i) = 2 ^ 𝔠 := by
  refine le_antisymm (card_realFuncSpace ▸ Cardinal.mk_set_le (funcBlock i)) ?_
  rw [← card_irrBranchType]
  by_cases hi0 : i.val = 0
  · have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi0
    exact Cardinal.mk_le_of_injective
      (f := fun h : IrrSet → Set.Iic (0 : ℝ) ↦
        (⟨irrBranchFun h, hi_eq ▸ irrBranchFun_mem_funcBlock_zero h⟩ : funcBlock i))
      fun h₁ h₂ heq ↦ irrBranchFun_injective (congrArg Subtype.val heq)
  · refine Cardinal.mk_le_of_injective
      (f := fun h : IrrSet → Set.Iic (0 : ℝ) ↦
        (⟨fun x ↦ smoothZeroMask i.val x * irrStepFun h x,
          smoothZeroMask_mul_irrStepFun_mem_funcBlock (by omega) hi h⟩ : funcBlock i)) ?_
    intro h₁ h₂ heq
    apply irrStepFun_injective; ext x
    by_cases hrat : ∃ q : ℚ, (q : ℝ) = x
    · rcases hrat with ⟨q, rfl⟩; simp [irrStepFun_rat]
    · have hx : Irrational x := fun ⟨q, hq⟩ ↦ hrat ⟨q, hq⟩
      exact mul_left_cancel₀ (smoothZeroMask_ne_zero_of_irrational i.val hx)
        (congr_fun (congrArg Subtype.val heq) x)

/-! ### Uncountable Continuous & Discontinuous Blocks `i = 6..9` -/

private abbrev CantorUncSub := {A : Set ℝ // A ⊆ cantorSet ∧ #A = 𝔠}

private noncomputable def midCantorSet (A : CantorUncSub) : Set ℝ :=
  (fun t : ℝ ↦ (t + 9) / 4) '' A.1

private lemma midCantorSet_subset_Icc (A : CantorUncSub) :
    midCantorSet A ⊆ Set.Icc (9 / 4 : ℝ) (5 / 2) := by
  rintro _ ⟨c, hc, rfl⟩
  obtain ⟨h0, h1⟩ := cantorSet_subset_unitInterval (A.2.1 hc)
  exact ⟨by linarith, by linarith⟩

private lemma midCantorSet_subset_Ioo (A : CantorUncSub) :
    midCantorSet A ⊆ Set.Ioo (2 : ℝ) 3 := fun _ hx ↦ by
  obtain ⟨h1, h2⟩ := midCantorSet_subset_Icc A hx; exact ⟨by linarith, by linarith⟩

private lemma cardClass_midCantorSet (A : CantorUncSub) :
    cardClass (midCantorSet A) = .uncountable := by
  rw [cardClass_eq_uncountable_iff]; intro hcnt
  have hinj : Set.InjOn (fun t : ℝ ↦ (t + 9) / 4) A.1 := fun _ _ _ _ hxy ↦ by
    dsimp only at hxy; linarith
  have hle : #(midCantorSet A) ≤ ℵ₀ := Cardinal.le_aleph0_iff_set_countable.mpr hcnt
  rw [midCantorSet, Cardinal.mk_image_eq_of_injOn _ _ hinj, A.2.2] at hle
  exact not_le_of_gt Cardinal.aleph0_lt_continuum hle

private lemma cardClass_cantorSet_inter_Ioo :
    cardClass (cantorSet ∩ Set.Ioo (0 : ℝ) 1) = .uncountable := by
  rw [cardClass_eq_uncountable_iff]; intro hcnt
  have hsub : cantorSet ⊆ (cantorSet ∩ Set.Ioo (0 : ℝ) 1) ∪ {(0 : ℝ), 1} := fun x hx ↦ by
    obtain ⟨h0, h1⟩ := cantorSet_subset_unitInterval hx
    rcases eq_or_lt_of_le h0 with rfl | h0'
    · exact Or.inr (Or.inl rfl)
    · rcases eq_or_lt_of_le h1 with rfl | h1'
      · exact Or.inr (Or.inr rfl)
      · exact Or.inl ⟨hx, h0', h1'⟩
  have hfin : ({(0 : ℝ), 1} : Set ℝ).Finite := Set.Finite.insert 0 (Set.finite_singleton 1)
  have hle : #cantorSet ≤ ℵ₀ :=
    Cardinal.le_aleph0_iff_set_countable.mpr ((hcnt.union hfin.countable).mono hsub)
  rw [card_cantorSet] at hle
  exact not_le_of_gt Cardinal.aleph0_lt_continuum hle

private lemma weierstrassFun_int_sub (k : ℤ) (t : ℝ) :
    weierstrassFun ((k : ℝ) - t) = weierstrassFun ((k : ℝ) + t) := by
  simp only [weierstrassFun_apply, Real.weierstrassCosineSeries_def]
  congr 1 with n; congr 1
  have harg1 : (21 : ℝ) ^ n * Real.pi * ((k : ℝ) - t) =
      (((21 : ℤ) ^ n * k : ℤ) : ℝ) * Real.pi - (21 : ℝ) ^ n * Real.pi * t := by push_cast; ring
  have harg2 : (21 : ℝ) ^ n * Real.pi * ((k : ℝ) + t) =
      (((21 : ℤ) ^ n * k : ℤ) : ℝ) * Real.pi + (21 : ℝ) ^ n * Real.pi * t := by push_cast; ring
  rw [harg1, harg2, Real.cos_sub, Real.cos_add, Real.sin_int_mul_pi]; ring

private lemma abs_slope_weierstrassFun_pow21_ge (k : ℤ) (m : ℕ) :
    2 * (7 : ℝ) ^ m ≤ |slope weierstrassFun (k : ℝ) ((k : ℝ) + (1 / 21 : ℝ) ^ m)| := by
  let t : ℝ := (1 / 21 : ℝ) ^ m
  have ht_pos : 0 < t := by positivity
  let s : ℝ := (-1 : ℝ) ^ k
  have hs_sq : s * s = 1 := by
    dsimp only [s]; rw [← zpow_add₀ (by norm_num), show k + k = 2 * k by ring, zpow_mul]; norm_num
  have hgeom : Summable (fun n : ℕ ↦ (1 / 3 : ℝ) ^ n) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hsum : ∀ x : ℝ, Summable (fun n : ℕ ↦ (1 / 3 : ℝ) ^ n * Real.cos (21 ^ n * Real.pi * x)) :=
    fun x ↦ hgeom.of_norm_bounded fun n ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 3)]
      exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
  have hodd : ∀ n : ℕ, (-1 : ℝ) ^ ((21 : ℤ) ^ n * k) = s := fun n ↦ by
    dsimp only [s]; rw [zpow_mul]; congr 1
    induction n with
    | zero => norm_num
    | succ m ih =>
      rw [pow_succ, zpow_mul, ih, show (21 : ℤ) = 2 * 10 + 1 by norm_num, zpow_add₀ (by norm_num),
        zpow_mul]; norm_num
  have hdiff : s * (weierstrassFun ((k : ℝ) + t) - weierstrassFun (k : ℝ)) =
      ∑' n : ℕ, (1 / 3 : ℝ) ^ n * (Real.cos (21 ^ n * Real.pi * t) - 1) := by
    rw [weierstrassFun_apply, weierstrassFun_apply, Real.weierstrassCosineSeries_def,
      Real.weierstrassCosineSeries_def, ← (hsum _).tsum_sub (hsum _), ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    have ha1 : (21 : ℝ) ^ n * Real.pi * ((k : ℝ) + t) =
        (((21 : ℤ) ^ n * k : ℤ) : ℝ) * Real.pi + (21 : ℝ) ^ n * Real.pi * t := by push_cast; ring
    have ha2 : (21 : ℝ) ^ n * Real.pi * (k : ℝ) =
        (((21 : ℤ) ^ n * k : ℤ) : ℝ) * Real.pi := by push_cast; ring
    rw [ha1, ha2, Real.cos_add, Real.cos_int_mul_pi, Real.sin_int_mul_pi, hodd n]
    calc s * ((1 / 3 : ℝ) ^ n * (s * Real.cos (21 ^ n * Real.pi * t) - 0 * Real.sin _) -
          (1 / 3 : ℝ) ^ n * s)
      _ = (1 / 3 : ℝ) ^ n * (s * s * Real.cos (21 ^ n * Real.pi * t) - s * s) := by ring
      _ = (1 / 3 : ℝ) ^ n * (Real.cos (21 ^ n * Real.pi * t) - 1) := by rw [hs_sq]; ring
  let g : ℕ → ℝ := fun n ↦ (1 / 3 : ℝ) ^ n * (1 - Real.cos (21 ^ n * Real.pi * t))
  have hg_nonneg : ∀ n, 0 ≤ g n := fun n ↦
    mul_nonneg (by positivity) (sub_nonneg.mpr (Real.cos_le_one _))
  have hg_sum : Summable g :=
    (hgeom.mul_right 2).of_nonneg_of_le hg_nonneg fun n ↦
      mul_le_mul_of_nonneg_left (by linarith [Real.neg_one_le_cos (21 ^ n * Real.pi * t)])
        (by positivity)
  have hgm : g m = 2 * (1 / 3 : ℝ) ^ m := by
    dsimp only [g, t]
    have harg : (21 : ℝ) ^ m * Real.pi * (1 / 21 : ℝ) ^ m = Real.pi := by
      calc (21 : ℝ) ^ m * Real.pi * (1 / 21 : ℝ) ^ m
        _ = ((21 : ℝ) * (1 / 21 : ℝ)) ^ m * Real.pi := by rw [mul_pow]; ring
        _ = Real.pi := by norm_num
    rw [harg, Real.cos_pi]; ring
  have htsum_eq :
      ∑' n : ℕ, g n = -(s * (weierstrassFun ((k : ℝ) + t) - weierstrassFun (k : ℝ))) := by
    rw [hdiff, ← tsum_neg]; exact tsum_congr fun n ↦ by dsimp only [g]; ring
  have hle_abs : 2 * (1 / 3 : ℝ) ^ m ≤ |weierstrassFun ((k : ℝ) + t) - weierstrassFun (k : ℝ)| := by
    have h1 :
        2 * (1 / 3 : ℝ) ^ m ≤ -(s * (weierstrassFun ((k : ℝ) + t) - weierstrassFun (k : ℝ))) := by
      rw [← hgm, ← htsum_eq]; exact hg_sum.le_tsum m fun n _ ↦ hg_nonneg n
    have habs_s : |s| = 1 := by dsimp only [s]; rw [abs_zpow, abs_neg, abs_one, one_zpow]
    calc 2 * (1 / 3 : ℝ) ^ m
      _ ≤ |-(s * (weierstrassFun ((k : ℝ) + t) - weierstrassFun (k : ℝ)))| :=
          h1.trans (le_abs_self _)
      _ = |s| * |weierstrassFun ((k : ℝ) + t) - weierstrassFun (k : ℝ)| := by rw [abs_neg, abs_mul]
      _ = |weierstrassFun ((k : ℝ) + t) - weierstrassFun (k : ℝ)| := by rw [habs_s, one_mul]
  rw [slope_def_field, show (k : ℝ) + (1 / 21 : ℝ) ^ m - (k : ℝ) = t by dsimp only [t]; ring,
    abs_div, abs_of_pos ht_pos, le_div_iff₀ ht_pos]
  calc 2 * (7 : ℝ) ^ m * t
    _ = 2 * ((7 : ℝ) * (1 / 21 : ℝ)) ^ m := by dsimp only [t]; rw [mul_pow]; ring
    _ = 2 * (1 / 3 : ℝ) ^ m := by norm_num
    _ ≤ |weierstrassFun ((k : ℝ) + t) - weierstrassFun (k : ℝ)| := hle_abs

private lemma not_tendsto_slope_weierstrassFun_nhdsGT (k : ℤ) (L : ℝ) :
    ¬ Tendsto (slope weierstrassFun (k : ℝ)) (𝓝[>] (k : ℝ)) (𝓝 L) := by
  intro hR
  have hp : Tendsto (fun m : ℕ ↦ (1 / 21 : ℝ) ^ m) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have ht0 : Tendsto (fun m : ℕ ↦ (k : ℝ) + (1 / 21 : ℝ) ^ m) atTop (𝓝[>] (k : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa using tendsto_const_nhds.add hp,
      Eventually.of_forall fun m ↦ lt_add_of_pos_right _ (by positivity)⟩
  have hlim : Tendsto (fun m : ℕ ↦ |slope weierstrassFun (k : ℝ) ((k : ℝ) + (1 / 21 : ℝ) ^ m)|)
      atTop (𝓝 |L|) := (hR.comp ht0).abs
  have htop : Tendsto (fun m : ℕ ↦ |slope weierstrassFun (k : ℝ) ((k : ℝ) + (1 / 21 : ℝ) ^ m)|)
      atTop atTop :=
    tendsto_atTop_mono (abs_slope_weierstrassFun_pow21_ge k)
      (tendsto_const_nhds.pos_mul_atTop (by norm_num)
        (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)))
  exact not_tendsto_nhds_of_tendsto_atTop htop |L| hlim

private lemma not_tendsto_slope_weierstrassFun_nhdsLT (k : ℤ) (L : ℝ) :
    ¬ Tendsto (slope weierstrassFun (k : ℝ)) (𝓝[<] (k : ℝ)) (𝓝 L) := by
  intro hL
  have hp : Tendsto (fun m : ℕ ↦ (1 / 21 : ℝ) ^ m) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have ht0 : Tendsto (fun m : ℕ ↦ (k : ℝ) - (1 / 21 : ℝ) ^ m) atTop (𝓝[<] (k : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa using tendsto_const_nhds.sub hp,
      Eventually.of_forall fun m ↦ sub_lt_self _ (by positivity)⟩
  have hlim : Tendsto (fun m : ℕ ↦ |slope weierstrassFun (k : ℝ) ((k : ℝ) - (1 / 21 : ℝ) ^ m)|)
      atTop (𝓝 |L|) := (hL.comp ht0).abs
  have hge : ∀ m : ℕ, 2 * (7 : ℝ) ^ m ≤
      |slope weierstrassFun (k : ℝ) ((k : ℝ) - (1 / 21 : ℝ) ^ m)| := fun m ↦ by
    have h1 := abs_slope_weierstrassFun_pow21_ge k m
    rw [slope_def_field] at h1 ⊢
    rw [weierstrassFun_int_sub,
      show (k : ℝ) - (1 / 21 : ℝ) ^ m - (k : ℝ) = -((1 / 21 : ℝ) ^ m) by ring,
      div_neg, abs_neg]
    rw [show (k : ℝ) + (1 / 21 : ℝ) ^ m - (k : ℝ) = (1 / 21 : ℝ) ^ m by ring] at h1
    exact h1
  have htop : Tendsto (fun m : ℕ ↦ |slope weierstrassFun (k : ℝ) ((k : ℝ) - (1 / 21 : ℝ) ^ m)|)
      atTop atTop :=
    tendsto_atTop_mono hge
      (tendsto_const_nhds.pos_mul_atTop (by norm_num)
        (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)))
  exact not_tendsto_nhds_of_tendsto_atTop htop |L| hlim

private noncomputable def modCantorFun (base : ℝ → ℝ) (A : CantorUncSub) (x : ℝ) : ℝ := by
  classical
  exact if x ∈ Set.Icc (2 : ℝ) 3 then
    if x ∈ midCantorSet A then 10 else weierstrassFun x
  else base x

private lemma modCantorFun_injective (base : ℝ → ℝ) :
    Function.Injective (modCantorFun base) := by
  classical
  intro A B heq; ext x
  by_cases hxC : x ∈ cantorSet
  · obtain ⟨hx0, hx1⟩ := cantorSet_subset_unitInterval hxC
    let y : ℝ := (x + 9) / 4
    have hy_Icc : y ∈ Set.Icc (2 : ℝ) 3 := by dsimp only [y]; exact ⟨by linarith, by linarith⟩
    have hiff : ∀ S : CantorUncSub, x ∈ S.1 ↔ modCantorFun base S y = 10 := fun S ↦ by
      refine ⟨fun hxS ↦ by
        have hy_mid : y ∈ midCantorSet S := ⟨x, hxS, rfl⟩
        simp [modCantorFun, hy_Icc, hy_mid], ?_⟩
      intro h10; by_contra hxnot
      have hy_not : y ∉ midCantorSet S := by
        rintro ⟨c, hcS, hceq⟩; dsimp only [y] at hceq; exact hxnot ((by linarith : c = x) ▸ hcS)
      simp only [modCantorFun, hy_Icc, hy_not, ↓reduceIte] at h10
      linarith [(abs_le.mp (abs_weierstrassFun_le y)).2]
    rw [hiff A, hiff B, congr_fun heq y]
  · exact ⟨fun h ↦ absurd (A.2.1 h) hxC, fun h ↦ absurd (B.2.1 h) hxC⟩

private lemma not_continuousAt_modCantorFun_of_mem_closure (base : ℝ → ℝ) (A : CantorUncSub)
    {x : ℝ} (hx : x ∈ closure (midCantorSet A)) :
    ¬ ContinuousAt (modCantorFun base A) x := by
  classical
  intro hc
  have hx_bounds := (isClosed_Icc.closure_subset_iff.mpr (midCantorSet_subset_Icc A)) hx
  have hx_Icc : x ∈ Set.Icc (2 : ℝ) 3 := ⟨by linarith [hx_bounds.1], by linarith [hx_bounds.2]⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hc 1 zero_lt_one
  by_cases hx_mid : x ∈ midCantorSet A
  · rcases hx_mid with ⟨c, hcA, rfl⟩
    let r : ℝ := min (4 * δ) 1
    have hr : 0 < r := lt_min (by positivity) zero_lt_one
    have hnot_sub : ¬ Metric.ball c r ⊆ cantorSet := fun hsub ↦ by
      have hmem_int : c ∈ interior cantorSet :=
        mem_interior.mpr ⟨Metric.ball c r, hsub, Metric.isOpen_ball, Metric.mem_ball_self hr⟩
      rw [interior_cantorSet] at hmem_int; exact hmem_int
    obtain ⟨z, hz_ball, hz_notC⟩ := Set.not_subset.mp hnot_sub
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hz_ball
    let y : ℝ := (z + 9) / 4
    have hy_not_mid : y ∉ midCantorSet A := by
      rintro ⟨c', hc'A, hceq⟩; dsimp only [y] at hceq
      exact hz_notC ((by linarith : z = c') ▸ A.2.1 hc'A)
    have hy_Icc : y ∈ Set.Icc (2 : ℝ) 3 := by
      dsimp only [y]
      have : -1 < z - c ∧ z - c < 1 :=
        ⟨by linarith [hz_ball.1, min_le_right (4 * δ) 1],
         by linarith [hz_ball.2, min_le_right (4 * δ) 1]⟩
      exact ⟨by linarith [hx_bounds.1], by linarith [hx_bounds.2]⟩
    have hdist : dist y ((c + 9) / 4) < δ := by
      rw [Real.dist_eq, show y - (c + 9) / 4 = (z - c) / 4 by dsimp only [y]; ring, abs_div,
        abs_of_pos (by norm_num : (0 : ℝ) < 4), div_lt_iff₀ (by norm_num)]
      linarith [lt_of_lt_of_le (abs_lt.mpr hz_ball) (min_le_left (4 * δ) 1)]
    have hlt := hball hdist
    have hfx : modCantorFun base A ((c + 9) / 4) = 10 := by
      have hmem : (c + 9) / 4 ∈ midCantorSet A := ⟨c, hcA, rfl⟩
      simp [modCantorFun, hx_Icc, hmem]
    have hfy : modCantorFun base A y = weierstrassFun y := by
      simp [modCantorFun, hy_Icc, hy_not_mid]
    rw [Real.dist_eq, hfy, hfx, abs_of_neg (by linarith [(abs_le.mp (abs_weierstrassFun_le y)).2]),
      neg_sub] at hlt
    linarith [(abs_le.mp (abs_weierstrassFun_le y)).2]
  · obtain ⟨y, hy_mid, hy_ball⟩ := Metric.mem_closure_iff.mp hx δ hδ
    have hy_Ioo := midCantorSet_subset_Ioo A hy_mid
    have hy_Icc : y ∈ Set.Icc (2 : ℝ) 3 := ⟨hy_Ioo.1.le, hy_Ioo.2.le⟩
    have hlt := hball (by simpa [dist_comm] using hy_ball)
    have hfx : modCantorFun base A x = weierstrassFun x := by simp [modCantorFun, hx_Icc, hx_mid]
    have hfy : modCantorFun base A y = 10 := by simp [modCantorFun, hy_Icc, hy_mid]
    rw [Real.dist_eq, hfy, hfx,
      abs_of_pos (by linarith [(abs_le.mp (abs_weierstrassFun_le x)).2])] at hlt
    linarith [(abs_le.mp (abs_weierstrassFun_le x)).2]

private lemma differentiabilitySet_modCantorFun (base : ℝ → ℝ) (A : CantorUncSub) :
    differentiabilitySet (modCantorFun base A) =
      differentiabilitySet base \ Set.Icc (2 : ℝ) 3 := by
  classical
  ext x; simp only [mem_differentiabilitySet_iff, Set.mem_sdiff]
  by_cases hx_Icc : x ∈ Set.Icc (2 : ℝ) 3
  · simp only [hx_Icc, not_true_eq_false, and_false, iff_false]; intro hd
    by_cases hx_cl : x ∈ closure (midCantorSet A)
    · exact not_continuousAt_modCantorFun_of_mem_closure base A hx_cl hd.continuousAt
    · rcases eq_or_lt_of_le hx_Icc.1 with rfl | hx2
      · have hev : slope (modCantorFun base A) 2 =ᶠ[𝓝[>] 2] slope weierstrassFun 2 := by
          have hmem : (closure (midCantorSet A))ᶜ ∩ Set.Iio (3 : ℝ) ∈ 𝓝 (2 : ℝ) :=
            (isClosed_closure.isOpen_compl.inter isOpen_Iio).mem_nhds ⟨hx_cl, by norm_num⟩
          filter_upwards [nhdsWithin_le_nhds hmem, self_mem_nhdsWithin] with y hy (hy2 : 2 < y)
          have hy_Icc : y ∈ Set.Icc (2 : ℝ) 3 := ⟨hy2.le, hy.2.le⟩
          have hy_nm : y ∉ midCantorSet A := fun h ↦ hy.1 (subset_closure h)
          have h2_nm : (2 : ℝ) ∉ midCantorSet A := fun h ↦ hx_cl (subset_closure h)
          have h2_Icc : (2 : ℝ) ∈ Set.Icc (2 : ℝ) 3 := ⟨le_rfl, by norm_num⟩
          simp [slope_def_field, modCantorFun, hy_Icc, hy_nm, h2_Icc, h2_nm]
        exact not_tendsto_slope_weierstrassFun_nhdsGT 2 (deriv (modCantorFun base A) 2)
          (((hasDerivAt_iff_tendsto_slope.mp hd.hasDerivAt).mono_left
            (nhdsWithin_mono _ fun _ h ↦ ne_of_gt h)).congr' hev)
      · rcases eq_or_lt_of_le hx_Icc.2 with rfl | hx3
        · have hev : slope (modCantorFun base A) 3 =ᶠ[𝓝[<] 3] slope weierstrassFun 3 := by
            have hmem : (closure (midCantorSet A))ᶜ ∩ Set.Ioi (2 : ℝ) ∈ 𝓝 (3 : ℝ) :=
              (isClosed_closure.isOpen_compl.inter isOpen_Ioi).mem_nhds ⟨hx_cl, by norm_num⟩
            filter_upwards [nhdsWithin_le_nhds hmem, self_mem_nhdsWithin] with
              y hy (hy3 : y < 3)
            have hy_Icc : y ∈ Set.Icc (2 : ℝ) 3 := ⟨hy.2.le, hy3.le⟩
            have hy_nm : y ∉ midCantorSet A := fun h ↦ hy.1 (subset_closure h)
            have h3_nm : (3 : ℝ) ∉ midCantorSet A := fun h ↦ hx_cl (subset_closure h)
            have h3_Icc : (3 : ℝ) ∈ Set.Icc (2 : ℝ) 3 := ⟨by norm_num, le_rfl⟩
            simp [slope_def_field, modCantorFun, hy_Icc, hy_nm, h3_Icc, h3_nm]
          exact not_tendsto_slope_weierstrassFun_nhdsLT 3 (deriv (modCantorFun base A) 3)
            (((hasDerivAt_iff_tendsto_slope.mp hd.hasDerivAt).mono_left
              (nhdsWithin_mono _ fun _ h ↦ ne_of_lt h)).congr' hev)
        · have hopen : IsOpen ((closure (midCantorSet A))ᶜ ∩ Set.Ioo (2 : ℝ) 3) :=
            isClosed_closure.isOpen_compl.inter isOpen_Ioo
          have hev : modCantorFun base A =ᶠ[𝓝 x] weierstrassFun := by
            filter_upwards [hopen.mem_nhds ⟨hx_cl, hx2, hx3⟩] with y ⟨hy_cl, hy_Ioo⟩
            have hy_Icc : y ∈ Set.Icc (2 : ℝ) 3 := ⟨hy_Ioo.1.le, hy_Ioo.2.le⟩
            have hy_nm : y ∉ midCantorSet A := fun h ↦ hy_cl (subset_closure h)
            simp [modCantorFun, hy_Icc, hy_nm]
          have hdw : x ∈ differentiabilitySet weierstrassFun :=
            mem_differentiabilitySet_iff.mpr (hev.differentiableAt_iff.mp hd)
          rw [differentiabilitySet_weierstrassFun] at hdw; exact hdw
  · simp only [hx_Icc, not_false_eq_true, and_true]
    have hev : modCantorFun base A =ᶠ[𝓝 x] base := by
      filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hx_Icc] with y hy
      change (if y ∈ Set.Icc (2 : ℝ) 3 then _ else base y) = base y
      exact ite_eq_right_iff.mpr fun h ↦ absurd h hy
    exact hev.differentiableAt_iff

private def posInvNatSet : Set ℝ := {x : ℝ | ∃ n : ℕ, 1 ≤ n ∧ x = 1 / (n : ℝ)}

private lemma posInvNatSet_subset_Icc : posInvNatSet ⊆ Set.Icc (0 : ℝ) 1 := by
  rintro x ⟨n, hn, rfl⟩
  refine ⟨by positivity, ?_⟩
  rw [div_le_one (by positivity)]; exact_mod_cast hn

private lemma cardClass_posInvNatSet : cardClass posInvNatSet = .denumerable := by
  refine (cardClass_eq_denumerable_iff _).mpr ⟨?_, ?_⟩
  · refine (Set.countable_range (fun n : ℕ ↦ 1 / (n : ℝ))).mono ?_
    rintro x ⟨n, _, rfl⟩; exact ⟨n, rfl⟩
  · refine Set.infinite_of_injective_forall_mem
      (f := fun n : ℕ ↦ 1 / ((n + 1 : ℕ) : ℝ)) (fun m n h ↦ ?_) (fun n ↦ ⟨n + 1, by omega, by simp⟩)
    have hm : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hn : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have h1 : ((n + 1 : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) := by
      have := (div_eq_div_iff hm hn).mp h; linarith
    have h2 := Nat.cast_injective h1; omega

private lemma cardClass_posInvNatSet_compl : cardClass posInvNatSetᶜ = .uncountable :=
  cardClass_compl_of_countable ((cardClass_eq_denumerable_iff _).mp cardClass_posInvNatSet).1

private noncomputable def baseCantorBlockFun (n : ℕ) (x : ℝ) : ℝ :=
  match n with
  | 6 => cantorTentDirichletFun x
  | 7 => (x - 1 / 3) ^ 2 * cantorTentDirichletFun x
  | 8 => if x ≤ 0 then weierstrassFun x else Real.sin (Real.pi / x) ^ 2 * dirichletFun x
  | _ => cantorCosDirichletFun x

private lemma differentiabilitySet_baseCantorBlockFun
    {i : Fin 28} (hi6 : 6 ≤ i.val) (hi9 : i.val ≤ 9) :
    differentiabilitySet (baseCantorBlockFun i.val) =
      match i.val with
      | 6 => ∅
      | 7 => {(1 / 3 : ℝ)}
      | 8 => posInvNatSet
      | _ => periodicCantorSet := by
  rcases i with ⟨iv, hiv⟩
  dsimp only at hi6 hi9
  interval_cases iv
  · exact differentiabilitySet_cantorTentDirichletFun
  · ext x; simp only [mem_differentiabilitySet_iff, Set.mem_singleton_iff]
    by_cases hx : x = 1 / 3
    · subst x; simp only [iff_true]
      have h13_mem : (1 / 3 : ℝ) ∈ periodicCantorSet := by
        have h13 : (1 / 3 : ℝ) ^ 1 ∈ cantorSet := one_third_pow_mem_cantorSet 1
        rw [pow_one] at h13; exact cantorSet_subset_periodicCantorSet h13
      have hc13 : ContinuousAt cantorTentDirichletFun (1 / 3) :=
        mem_continuitySet_iff.mp (continuitySet_cantorTentDirichletFun ▸ h13_mem)
      have hder : HasDerivAt (fun y : ℝ ↦ (y - 1 / 3) ^ 2) 0 (1 / 3) := by
        have hd := ((hasDerivAt_id (1 / 3 : ℝ)).sub_const (1 / 3 : ℝ)).pow 2
        rw [show (2 : ℕ) * (id (1 / 3 : ℝ) - 1 / 3) ^ (2 - 1) * 1 = 0 by norm_num] at hd
        exact hd
      refine hasDerivAt_zero_mul_of_bdd hder (by norm_num)
        ⟨|cantorTentDirichletFun (1 / 3)| + 1, by positivity, ?_⟩
      obtain ⟨δ, hδ, hb⟩ := Metric.continuousAt_iff.mp hc13 1 zero_lt_one
      filter_upwards [Metric.ball_mem_nhds (1 / 3 : ℝ) hδ] with y hy
      have hd := hb hy; rw [Real.dist_eq] at hd
      have htri := abs_add_le (cantorTentDirichletFun y - cantorTentDirichletFun (1 / 3))
        (cantorTentDirichletFun (1 / 3))
      rw [sub_add_cancel] at htri; linarith
    · simp only [hx, iff_false]; intro hmul
      have hne : (x - 1 / 3) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hx)
      have hsq_diff : DifferentiableAt ℝ (fun y : ℝ ↦ (y - 1 / 3) ^ 2) x := by fun_prop
      have hev : cantorTentDirichletFun =ᶠ[𝓝 x]
          fun y ↦ ((y - 1 / 3) ^ 2 * cantorTentDirichletFun y) / (y - 1 / 3) ^ 2 :=
        (hsq_diff.continuousAt.eventually_ne hne).mono fun y hy ↦ (mul_div_cancel_left₀ _ hy).symm
      have hdt : x ∈ differentiabilitySet cantorTentDirichletFun :=
        mem_differentiabilitySet_iff.mpr (hev.differentiableAt_iff.mpr (hmul.div hsq_diff hne))
      rw [differentiabilitySet_cantorTentDirichletFun] at hdt; exact hdt
  · ext x; simp only [mem_differentiabilitySet_iff]
    change DifferentiableAt ℝ (fun y ↦ if y ≤ 0 then weierstrassFun y
      else Real.sin (Real.pi / y) ^ 2 * dirichletFun y) x ↔ x ∈ posInvNatSet
    rcases lt_trichotomy x 0 with hx0 | rfl | hx0
    · have hev : (fun y : ℝ ↦ if y ≤ 0 then weierstrassFun y
          else Real.sin (Real.pi / y) ^ 2 * dirichletFun y) =ᶠ[𝓝 x] weierstrassFun := by
        filter_upwards [Iio_mem_nhds hx0] with y hy
        exact ite_eq_left_iff.mpr fun h ↦ absurd hy.le h
      rw [hev.differentiableAt_iff]
      refine ⟨fun hw ↦ ?_, fun hmem ↦ False.elim ?_⟩
      · have hmem : x ∈ differentiabilitySet weierstrassFun := mem_differentiabilitySet_iff.mpr hw
        rw [differentiabilitySet_weierstrassFun] at hmem; exact False.elim hmem
      · rcases hmem with ⟨n, _, rfl⟩
        exact absurd hx0 (not_lt.mpr (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ)))
    · have hnot_inv : (0 : ℝ) ∉ posInvNatSet := by
        rintro ⟨n, _, h0⟩
        have hpos : (0 : ℝ) < 1 / (n : ℝ) := by positivity
        exact hpos.ne h0
      simp only [hnot_inv, iff_false]; intro hd0
      have hval0 : (if (0 : ℝ) ≤ 0 then weierstrassFun 0
          else Real.sin (Real.pi / 0) ^ 2 * dirichletFun 0) = 3 / 2 := by
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h), weierstrassFun_zero_eq]
      obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hd0.continuousAt (1 / 2) (by norm_num)
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
      let y : ℝ := 1 / ((N + 1 : ℕ) : ℝ)
      have hy_pos : 0 < y := by positivity
      have hy_lt : y < δ := by
        dsimp only [y]; rw [div_lt_iff₀ (by positivity)]
        have h1 : 1 < (N : ℝ) * δ := (div_lt_iff₀ hδ).mp hN
        have h2 : (N : ℝ) < ((N + 1 : ℕ) : ℝ) := by push_cast; linarith
        nlinarith
      have hvaly : (if y ≤ 0 then weierstrassFun y
          else Real.sin (Real.pi / y) ^ 2 * dirichletFun y) = 0 := by
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd hy_pos (not_lt.mpr h))]
        have hpiy : Real.pi / y = ((N + 1 : ℕ) : ℝ) * Real.pi := by dsimp only [y]; field_simp
        rw [hpiy, Real.sin_nat_mul_pi]; simp
      have hlt := hball (show dist y 0 < δ by
        rw [Real.dist_eq, sub_zero, abs_of_pos hy_pos]; exact hy_lt)
      rw [Real.dist_eq, hvaly, hval0, zero_sub, abs_neg,
        abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)] at hlt
      linarith
    · have hev : (fun y : ℝ ↦ if y ≤ 0 then weierstrassFun y
          else Real.sin (Real.pi / y) ^ 2 * dirichletFun y) =ᶠ[𝓝 x]
          fun y ↦ Real.sin (Real.pi / y) ^ 2 * dirichletFun y := by
        filter_upwards [Ioi_mem_nhds hx0] with y hy
        exact ite_eq_right_iff.mpr fun h ↦ absurd hy (not_lt.mpr h)
      rw [hev.differentiableAt_iff]
      by_cases hx_inv : x ∈ posInvNatSet
      · simp only [hx_inv, iff_true]; rcases hx_inv with ⟨n, hn, rfl⟩
        have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
        have hsin_diff : DifferentiableAt ℝ (fun y : ℝ ↦ Real.sin (Real.pi / y)) (1 / (n : ℝ)) :=
          (Real.differentiable_sin _).comp _
            ((differentiableAt_const Real.pi).div differentiableAt_id (by positivity))
        have hsin0 : Real.sin (Real.pi / (1 / (n : ℝ))) = 0 := by
          rw [show Real.pi / (1 / (n : ℝ)) = (n : ℝ) * Real.pi by field_simp, Real.sin_nat_mul_pi]
        have hsq_der : HasDerivAt (fun y : ℝ ↦ Real.sin (Real.pi / y) ^ 2) 0 (1 / (n : ℝ)) := by
          have hd2 := hsin_diff.hasDerivAt.pow 2
          rw [show (2 : ℕ) * Real.sin (Real.pi / (1 / (n : ℝ))) ^ (2 - 1) *
            deriv (fun y : ℝ ↦ Real.sin (Real.pi / y)) (1 / (n : ℝ)) = 0 by
            rw [hsin0]; ring] at hd2
          exact hd2
        refine hasDerivAt_zero_mul_of_bdd hsq_der (by rw [hsin0, zero_pow two_ne_zero])
          ⟨1, zero_lt_one, Eventually.of_forall fun y ↦ ?_⟩
        by_cases hq : ∃ q : ℚ, (q : ℝ) = y
        · rcases hq with ⟨q, rfl⟩; rw [dirichletFun_rat, abs_one]
        · have hy_irr : Irrational y := fun ⟨q, hq'⟩ ↦ hq ⟨q, hq'⟩
          rw [dirichletFun_irrational hy_irr, abs_zero]; exact zero_le_one
      · simp only [hx_inv, iff_false]; intro hmul
        have hsin_ne : Real.sin (Real.pi / x) ≠ 0 := by
          intro hsin0; rw [Real.sin_eq_zero_iff] at hsin0; rcases hsin0 with ⟨k, hk⟩
          have hkx : (k : ℝ) * x = 1 :=
            mul_right_cancel₀ Real.pi_pos.ne' (by
              calc ((k : ℝ) * x) * Real.pi = ((k : ℝ) * Real.pi) * x := by ring
                _ = (Real.pi / x) * x := by rw [hk]
                _ = 1 * Real.pi := by rw [div_mul_cancel₀ _ hx0.ne', one_mul])
          have hk_pos : (0 : ℤ) < k := by
            by_contra hle; push Not at hle
            have hkr : (k : ℝ) ≤ 0 := Int.cast_nonpos.mpr hle; nlinarith
          lift k to ℕ using hk_pos.le
          exact hx_inv ⟨k, by exact_mod_cast hk_pos, eq_one_div_of_mul_eq_one_right hkx⟩
        have hsq_ne : Real.sin (Real.pi / x) ^ 2 ≠ 0 := pow_ne_zero 2 hsin_ne
        have hsq_cont : ContinuousAt (fun y : ℝ ↦ Real.sin (Real.pi / y) ^ 2) x :=
          (Real.continuous_sin.continuousAt.comp
            (continuousAt_const.div continuousAt_id hx0.ne')).pow 2
        have hev_dir : (fun y ↦ (Real.sin (Real.pi / y) ^ 2 * dirichletFun y) /
            Real.sin (Real.pi / y) ^ 2) =ᶠ[𝓝 x] dirichletFun :=
          (hsq_cont.eventually_ne hsq_ne).mono fun y hy ↦ mul_div_cancel_left₀ _ hy
        have hmem : x ∈ continuitySet dirichletFun :=
          mem_continuitySet_iff.mpr
            ((hmul.continuousAt.div hsq_cont hsq_ne).congr_of_eventuallyEq hev_dir.symm)
        have hemp := continuitySet_eq_empty_of_rat_irr zero_lt_one dirichletFun_rat
          (fun hy ↦ by rw [dirichletFun_irrational hy])
        rw [hemp] at hmem; exact hmem
  · exact differentiabilitySet_cantorCosDirichletFun

private lemma modCantor_base_mem_funcBlock {i : Fin 28} (hi6 : 6 ≤ i.val) (hi9 : i.val ≤ 9)
    (A : CantorUncSub) :
    modCantorFun (baseCantorBlockFun i.val) A ∈ funcBlock i := by
  have hev_base : ∀ {x : ℝ}, x ∉ Set.Icc (2 : ℝ) 3 →
      modCantorFun (baseCantorBlockFun i.val) A =ᶠ[𝓝 x] baseCantorBlockFun i.val := by
    intro x hx
    filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hx] with y hy
    change (if y ∈ Set.Icc (2 : ℝ) 3 then _ else baseCantorBlockFun i.val y) =
      baseCantorBlockFun i.val y
    exact ite_eq_right_iff.mpr fun h ↦ absurd h hy
  have hC_unc : cardClass (continuitySet (modCantorFun (baseCantorBlockFun i.val) A)) =
      .uncountable := by
    by_cases hi8 : i.val = 8
    · refine cardClass_uncountable_of_superset (A := {x : ℝ | x < 0}) ?_
        (cardClass_uncountable_of_Ioo (S := {x : ℝ | x < 0}) (by norm_num : (-2 : ℝ) < -1)
          (fun _ (hx : _ ∈ Set.Ioo (-2) (-1)) ↦ lt_trans hx.2 (by norm_num : (-1 : ℝ) < 0)))
      intro x (hx0 : x < 0)
      have hev1 : modCantorFun (baseCantorBlockFun i.val) A =ᶠ[𝓝 x] baseCantorBlockFun i.val :=
        hev_base fun h ↦ by linarith [h.1]
      have hev2 : baseCantorBlockFun i.val =ᶠ[𝓝 x] weierstrassFun := by
        filter_upwards [Iio_mem_nhds hx0] with y hy
        simp only [baseCantorBlockFun, hi8, hy.le, ↓reduceIte]
      rw [mem_continuitySet_iff]
      have hw : ContinuousAt weierstrassFun x :=
        mem_continuitySet_iff.mp (continuitySet_weierstrassFun ▸ Set.mem_univ x)
      exact (hw.congr_of_eventuallyEq hev2).congr_of_eventuallyEq hev1
    · refine cardClass_uncountable_of_superset ?_ cardClass_cantorSet_inter_Ioo
      rintro x ⟨hxC, _, hx1⟩
      have hev1 : modCantorFun (baseCantorBlockFun i.val) A =ᶠ[𝓝 x] baseCantorBlockFun i.val :=
        hev_base fun h ↦ by linarith [h.1]
      rw [mem_continuitySet_iff]
      refine ContinuousAt.congr_of_eventuallyEq ?_ hev1
      have hx_per : x ∈ periodicCantorSet := cantorSet_subset_periodicCantorSet hxC
      rcases i with ⟨iv, hiv⟩
      dsimp only at hi6 hi9 hi8
      interval_cases iv
      · exact mem_continuitySet_iff.mp (continuitySet_cantorTentDirichletFun ▸ hx_per)
      · exact ((by fun_prop : ContinuousAt (fun y : ℝ ↦ (y - 1 / 3) ^ 2) x)).mul
          (mem_continuitySet_iff.mp (continuitySet_cantorTentDirichletFun ▸ hx_per))
      · exact absurd rfl hi8
      · exact mem_continuitySet_iff.mp (continuitySet_cantorCosDirichletFun ▸ hx_per)
  have hright_not_cont : midCantorSet A ⊆
      (continuitySet (modCantorFun (baseCantorBlockFun i.val) A))ᶜ :=
    fun _ hxA hc ↦ not_continuousAt_modCantorFun_of_mem_closure _ A (subset_closure hxA)
      (mem_continuitySet_iff.mp hc)
  have hCc_unc : cardClass (continuitySet (modCantorFun (baseCantorBlockFun i.val) A))ᶜ =
      .uncountable :=
    cardClass_uncountable_of_superset hright_not_cont (cardClass_midCantorSet A)
  have hD_eq := differentiabilitySet_modCantorFun (baseCantorBlockFun i.val) A
  rw [differentiabilitySet_baseCantorBlockFun hi6 hi9] at hD_eq
  rcases i with ⟨iv, hiv⟩
  dsimp only at hi6 hi9
  interval_cases iv
  · simp only at hD_eq; rw [Set.empty_sdiff] at hD_eq
    rw [mem_funcBlock_iff, hD_eq, Set.compl_empty]
    exact ⟨hC_unc, hCc_unc, cardClass_empty, cardClass_univ⟩
  · simp only at hD_eq
    have h13_diff : ({(1 / 3 : ℝ)} : Set ℝ) \ Set.Icc (2 : ℝ) 3 = {(1 / 3 : ℝ)} := by
      ext x; simp only [Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_Icc]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun hIcc ↦ by linarith [hIcc.1]⟩⟩
    rw [h13_diff] at hD_eq
    rw [mem_funcBlock_iff, hD_eq]
    exact ⟨hC_unc, hCc_unc, cardClass_singleton (1 / 3), cardClass_singleton_compl (1 / 3)⟩
  · simp only at hD_eq
    have hinv_diff : posInvNatSet \ Set.Icc (2 : ℝ) 3 = posInvNatSet := by
      ext x; simp only [Set.mem_sdiff, Set.mem_Icc]
      exact ⟨fun h ↦ h.1,
        fun h ↦ ⟨h, fun hIcc ↦ by linarith [(posInvNatSet_subset_Icc h).2, hIcc.1]⟩⟩
    rw [hinv_diff] at hD_eq
    rw [mem_funcBlock_iff, hD_eq]
    exact ⟨hC_unc, hCc_unc, cardClass_posInvNatSet, cardClass_posInvNatSet_compl⟩
  · simp only at hD_eq
    have hleft_diff : cantorSet ∩ Set.Ioo (0 : ℝ) 1 ⊆
        differentiabilitySet (modCantorFun (baseCantorBlockFun 9) A) := by
      rw [hD_eq]; rintro x ⟨hxC, _, hx1⟩
      exact ⟨cantorSet_subset_periodicCantorSet hxC, fun hIcc ↦ by linarith [hIcc.1]⟩
    have hright_not_diff : midCantorSet A ⊆
        (differentiabilitySet (modCantorFun (baseCantorBlockFun 9) A))ᶜ :=
      fun _ hxA hd ↦ hright_not_cont hxA
        (mem_continuitySet_iff.mpr (mem_differentiabilitySet_iff.mp hd).continuousAt)
    rw [mem_funcBlock_iff]
    exact ⟨hC_unc, hCc_unc,
      cardClass_uncountable_of_superset hleft_diff cardClass_cantorSet_inter_Ioo,
      cardClass_uncountable_of_superset hright_not_diff (cardClass_midCantorSet A)⟩

private lemma card_funcBlock_of_six_to_nine {i : Fin 28} (hi6 : 6 ≤ i.val) (hi9 : i.val ≤ 9) :
    #(funcBlock i) = 2 ^ 𝔠 := by
  refine le_antisymm (card_realFuncSpace ▸ Cardinal.mk_set_le (funcBlock i)) ?_
  rw [← card_uncountable_subsets_cantorSet]
  refine Cardinal.mk_le_of_injective
    (f := fun A : CantorUncSub ↦
      (⟨modCantorFun (baseCantorBlockFun i.val) A,
        modCantor_base_mem_funcBlock hi6 hi9 A⟩ : funcBlock i)) ?_
  intro A B heq
  exact modCantorFun_injective (baseCantorBlockFun i.val) (congrArg Subtype.val heq)


/-- Theorem 3.8 (`\label{thm.blockcard}`, cases $1 \le i \le 10$): each of the first 10
partition blocks $[f_1], \dots, [f_{10}]$ (`i.val < 10`) has cardinality $2^{\mathfrak{c}}$. -/
theorem card_funcBlock_of_lt_ten {i : Fin 28} (hi : i.val < 10) :
    #(funcBlock i) = (2 : Cardinal) ^ 𝔠 := by
  by_cases hi5 : i.val ≤ 5
  · exact card_funcBlock_of_le_five hi5
  · exact card_funcBlock_of_six_to_nine (by omega) (by omega)

end Papers.arxiv_2308_06297
