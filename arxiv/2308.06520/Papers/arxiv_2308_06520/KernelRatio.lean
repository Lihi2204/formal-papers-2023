module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: François Sellier, "Parameterized
   Matroid-Constrained Maximum Coverage", arXiv:2308.06520, https://arxiv.org/abs/2308.06520.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Matroid.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Papers.arxiv_2308_06520.Defs
public import Papers.arxiv_2308_06520.KernelConstruction

import CslibFrontier.Probability.PMF.Union
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.ENNReal.Inv
import Mathlib.Basic.ENNReal.Operations
import Mathlib.Basic.ENNReal.Real
import Mathlib.Combinatorics.Matroid.Closure
import Mathlib.Combinatorics.Matroid.Loop
import Mathlib.Combinatorics.Matroid.Minor.Contract
import Mathlib.Data.Set.Card
import Mathlib.Probability.ProbabilityMassFunction.Monad
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2308_06520.DensityBalanced
import Papers.arxiv_2308_06520.SwapRounding

/-!
# Approximation Ratio of the Kernel and Main Theorem

This module proves Lemma `lem:ratio-kernel` (`main.tex:413-525`), all five internal claims
(`claim:s-properties`, `claim_oOut_span_decomp`, `claim_x_greater`, `claim_ineg_k`,
`claim_replace_greater`), and the main theorem of François Sellier's
*Parameterized Matroid-Constrained Maximum Coverage* (`arXiv:2308.06520`):

- `prodUnionPMF` and its product subset-probability formula (`toOuterMeasure_prodUnionPMF_subset`),
- `claim_oOut_span_decomp`: `O^{out} = O^{out} ∩ span_M(⋃ X_i) = ⋃ O^{out}_i` (`main.tex:443-445`),
- `claim_x_greater`: `claim:x-greater` (`main.tex:451-453`),
- `claim_ineg_k`: `claim:ineg-k` (`main.tex:459-461`),
- `claim_replace_greater`: `claim:replace-greater` (`main.tex:471-473`),
- `algo1Kernel_contains_approx`: Lemma `lem:ratio-kernel` (`main.tex:413-525`),
- `maxWeightIndep_union_contains_approx`: **Theorem `thm:ratio-union`** (`main.tex:177-179`,
  `main.tex:566-570`): any maximum-weight independent set `V'` in `ρM` with respect to `f({v})`
  contains a `(1 - (μ - 1) / ρ)`-approximate solution of the matroid-constrained maximum coverage
  problem.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

open Function
open scoped ENNReal Matroid

namespace Papers.arxiv_2308_06520

section FinitePMFHelpers

variable {α β : Type*}

private lemma pmf_toOuterMeasure_univ (ν : PMF β) : ν.toOuterMeasure Set.univ = 1 := by
  rw [PMF.toOuterMeasure_apply]
  simp [ν.tsum_coe]

private lemma pmf_toOuterMeasure_ne_top (ν : PMF β) (E : Set β) : ν.toOuterMeasure E ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top
    ((ν.toOuterMeasure.mono (Set.subset_univ E)).trans_eq (pmf_toOuterMeasure_univ ν))

private lemma pmf_apply_ne_top (ν : PMF β) (x : β) : ν x ≠ ⊤ :=
  ν.apply_ne_top x

private lemma pmf_sum_eq_one {ν : PMF β} {Ω : Finset β}
    (hsupp : ∀ x ∈ ν.support, x ∈ Ω) :
    ∑ x ∈ Ω, ν x = 1 := by
  rw [← ν.tsum_coe]
  symm
  refine tsum_eq_sum fun x hx ↦ ?_
  by_contra h0
  exact hx (hsupp x ((PMF.mem_support_iff ν x).mpr h0))

private lemma pmf_sum_toReal_eq_one {ν : PMF β} {Ω : Finset β}
    (hsupp : ∀ x ∈ ν.support, x ∈ Ω) :
    ∑ x ∈ Ω, (ν x).toReal = 1 := by
  rw [← ENNReal.toReal_sum (fun x _ ↦ pmf_apply_ne_top ν x), pmf_sum_eq_one hsupp,
    ENNReal.toReal_one]

private lemma pmf_toOuterMeasure_eq_sum {ν : PMF β} {Ω : Finset β}
    (hsupp : ∀ x ∈ ν.support, x ∈ Ω) (P : β → Prop) [DecidablePred P] :
    ν.toOuterMeasure {x | P x} = ∑ x ∈ Ω, if P x then ν x else 0 := by
  rw [PMF.toOuterMeasure_apply]
  refine (tsum_eq_sum fun x hx ↦ ?_).trans (Finset.sum_congr rfl fun x _ ↦ ?_)
  · have h0 : ν x = 0 := by
      by_contra hne
      exact hx (hsupp x ((PMF.mem_support_iff ν x).mpr hne))
    simp [Set.indicator, h0]
  · by_cases hP : P x <;> simp [Set.indicator, hP]

private lemma pmf_toOuterMeasure_toReal_eq_sum {ν : PMF β} {Ω : Finset β}
    (hsupp : ∀ x ∈ ν.support, x ∈ Ω) (P : β → Prop) [DecidablePred P] :
    (ν.toOuterMeasure {x | P x}).toReal = ∑ x ∈ Ω, if P x then (ν x).toReal else 0 := by
  rw [pmf_toOuterMeasure_eq_sum hsupp P, ENNReal.toReal_sum]
  · refine Finset.sum_congr rfl fun x _ ↦ ?_
    split_ifs <;> simp
  · intro x _
    split_ifs
    · exact pmf_apply_ne_top ν x
    · exact ENNReal.zero_ne_top

private lemma pmf_exists_ge_expectation {ν : PMF β} {Ω : Finset β}
    (hsupp : ∀ x ∈ ν.support, x ∈ Ω) {g : β → ℝ} {c : ℝ}
    (hc : c ≤ ∑ x ∈ Ω, (ν x).toReal * g x) :
    ∃ x ∈ ν.support, c ≤ g x := by
  by_contra hnot
  push Not at hnot
  have h1 : ∑ x ∈ Ω, (ν x).toReal = 1 := pmf_sum_toReal_eq_one hsupp
  obtain ⟨x₀, hx₀Ω, hx₀pos⟩ : ∃ x₀ ∈ Ω, 0 < (ν x₀).toReal := by
    by_contra hall
    push Not at hall
    have hsum0 : ∑ x ∈ Ω, (ν x).toReal = 0 :=
      Finset.sum_eq_zero fun x hx ↦ le_antisymm (hall x hx) ENNReal.toReal_nonneg
    linarith
  have hx₀supp : x₀ ∈ ν.support := by
    rw [PMF.mem_support_iff]
    intro h0
    rw [h0, ENNReal.toReal_zero] at hx₀pos
    exact lt_irrefl 0 hx₀pos
  have hlt : ∑ x ∈ Ω, (ν x).toReal * g x < ∑ x ∈ Ω, (ν x).toReal * c := by
    refine Finset.sum_lt_sum (fun x _ ↦ ?_) ⟨x₀, hx₀Ω, ?_⟩
    · by_cases hx : x ∈ ν.support
      · exact mul_le_mul_of_nonneg_left (hnot x hx).le ENNReal.toReal_nonneg
      · have h0 : ν x = 0 := by simpa [PMF.mem_support_iff] using hx
        simp [h0]
    · exact mul_lt_mul_of_pos_left (hnot x₀ hx₀supp) hx₀pos
  rw [← Finset.sum_mul, h1, one_mul] at hlt
  linarith

/-- Independent union of `n` finite-set `PMF`s `μ : Fin n → PMF (Finset α)`. -/
noncomputable def prodUnionPMF [DecidableEq α] :
    (n : ℕ) → (Fin n → PMF (Finset α)) → PMF (Finset α)
  | 0, _ => PMF.pure ∅
  | n + 1, μ =>
    (prodUnionPMF n fun i ↦ μ i.castSucc).bind fun S₁ ↦
      (μ (Fin.last n)).map fun S₂ ↦ S₁ ∪ S₂

private lemma fin_biUnion_succ [DecidableEq α] {n : ℕ} (f : Fin (n + 1) → Finset α) :
    Finset.univ.biUnion f =
      (Finset.univ.biUnion fun j : Fin n ↦ f j.castSucc) ∪ f (Fin.last n) := by
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union]
  constructor
  · rintro ⟨i, hi⟩
    refine Fin.lastCases ?_ (fun j ↦ ?_) i hi
    · intro h; exact Or.inr h
    · intro h; exact Or.inl ⟨j, h⟩
  · rintro (⟨j, hj⟩ | hl)
    · exact ⟨j.castSucc, hj⟩
    · exact ⟨Fin.last n, hl⟩

private lemma prodUnionPMF_support_iff [DecidableEq α] :
    ∀ (n : ℕ) (μ : Fin n → PMF (Finset α)) (S : Finset α),
      S ∈ (prodUnionPMF n μ).support ↔
        ∃ f : Fin n → Finset α, (∀ i, f i ∈ (μ i).support) ∧ S = Finset.univ.biUnion f
  | 0, _, S => by
    simp only [prodUnionPMF, PMF.support_pure, Set.mem_singleton_iff]
    constructor
    · rintro rfl; exact ⟨Fin.elim0, fun i ↦ i.elim0, by simp⟩
    · rintro ⟨_, _, rfl⟩; simp
  | n + 1, μ, S => by
    simp only [prodUnionPMF, PMF.mem_support_bind_iff, PMF.mem_support_map_iff]
    constructor
    · rintro ⟨S₁, hS₁, S₂, hS₂, rfl⟩
      obtain ⟨f, hf, rfl⟩ := (prodUnionPMF_support_iff n (fun i ↦ μ i.castSucc) S₁).mp hS₁
      refine ⟨Fin.snoc f S₂, fun i ↦ ?_, ?_⟩
      · refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · simpa using hS₂
        · simpa using hf j
      · rw [fin_biUnion_succ]
        simp
    · rintro ⟨f, hf, rfl⟩
      refine ⟨Finset.univ.biUnion fun j : Fin n ↦ f j.castSucc,
        (prodUnionPMF_support_iff n (fun i ↦ μ i.castSucc) _).mpr
          ⟨fun j ↦ f j.castSucc, fun j ↦ hf j.castSucc, rfl⟩,
        f (Fin.last n), hf (Fin.last n), ?_⟩
      rw [fin_biUnion_succ]

private lemma toOuterMeasure_bind_map_union [DecidableEq α]
    (ν₁ ν₂ : PMF (Finset α)) {U₁ U₂ : Finset α} (hdisj : Disjoint U₁ U₂)
    (hsupp₁ : ∀ S ∈ ν₁.support, S ⊆ U₁) (hsupp₂ : ∀ S ∈ ν₂.support, S ⊆ U₂)
    {A : Finset α} (hA : A ⊆ U₁ ∪ U₂) :
    (ν₁.bind fun S₁ ↦ ν₂.map fun S₂ ↦ S₁ ∪ S₂).toOuterMeasure {S | A ⊆ S} =
      ν₁.toOuterMeasure {S₁ | A ∩ U₁ ⊆ S₁} * ν₂.toOuterMeasure {S₂ | A ∩ U₂ ⊆ S₂} := by
  have h1 : (ν₁.bind fun S₁ ↦ ν₂.map fun S₂ ↦ S₁ ∪ S₂).toOuterMeasure {S | A ⊆ S} =
      ∑' S₁, ν₁ S₁ * (ν₂.map fun S₂ ↦ S₁ ∪ S₂).toOuterMeasure {S | A ⊆ S} := by
    rw [PMF.toOuterMeasure_bind_apply]
  rw [h1]
  have hterm : ∀ S₁ : Finset α,
      ν₁ S₁ * (ν₂.map fun S₂ ↦ S₁ ∪ S₂).toOuterMeasure {S | A ⊆ S} =
        ({S₁ | A ∩ U₁ ⊆ S₁}.indicator ν₁ S₁) * ν₂.toOuterMeasure {S₂ | A ∩ U₂ ⊆ S₂} := by
    intro S₁
    by_cases hS₁ : S₁ ∈ ν₁.support
    · have hS₁U₁ : S₁ ⊆ U₁ := hsupp₁ S₁ hS₁
      have hmap : (ν₂.map fun S₂ ↦ S₁ ∪ S₂).toOuterMeasure {S | A ⊆ S} =
          ν₂.toOuterMeasure {S₂ | A ⊆ S₁ ∪ S₂} := by
        rw [PMF.toOuterMeasure_map_apply]
        rfl
      rw [hmap]
      by_cases hA₁ : A ∩ U₁ ⊆ S₁
      · simp only [Set.indicator, Set.mem_ofPred_eq, hA₁, ↓reduceIte]
        congr 1
        rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
        refine tsum_congr fun S₂ ↦ ?_
        by_cases hS₂ : S₂ ∈ ν₂.support
        · have hS₂U₂ : S₂ ⊆ U₂ := hsupp₂ S₂ hS₂
          have hiff : A ⊆ S₁ ∪ S₂ ↔ A ∩ U₂ ⊆ S₂ := by
            constructor
            · intro h x hx
              have hxU : x ∈ S₁ ∪ S₂ := h (Finset.mem_inter.mp hx).1
              rcases Finset.mem_union.mp hxU with hx₁ | hx₂
              · exact absurd (hS₁U₁ hx₁) (Finset.disjoint_right.mp hdisj (Finset.mem_inter.mp hx).2)
              · exact hx₂
            · intro h x hx
              rcases Finset.mem_union.mp (hA hx) with hx₁ | hx₂
              · exact Finset.mem_union_left _ (hA₁ (Finset.mem_inter.mpr ⟨hx, hx₁⟩))
              · exact Finset.mem_union_right _ (h (Finset.mem_inter.mpr ⟨hx, hx₂⟩))
          simp [Set.indicator, hiff]
        · have h0 : ν₂ S₂ = 0 := by simpa [PMF.mem_support_iff] using hS₂
          simp [Set.indicator, h0]
      · simp only [Set.indicator, Set.mem_ofPred_eq, hA₁, ↓reduceIte, zero_mul]
        have hzero : ν₂.toOuterMeasure {S₂ | A ⊆ S₁ ∪ S₂} = 0 := by
          rw [PMF.toOuterMeasure_apply]
          have h0 : ∀ S₂ : Finset α, {S₂ | A ⊆ S₁ ∪ S₂}.indicator ν₂ S₂ = 0 := by
            intro S₂
            by_cases hS₂ : S₂ ∈ ν₂.support
            · have hS₂U₂ : S₂ ⊆ U₂ := hsupp₂ S₂ hS₂
              have hnot : ¬ A ⊆ S₁ ∪ S₂ := by
                intro h
                apply hA₁
                intro x hx
                obtain ⟨hxA, hxU₁⟩ := Finset.mem_inter.mp hx
                rcases Finset.mem_union.mp (h hxA) with hx₁ | hx₂
                · exact hx₁
                · exact absurd (hS₂U₂ hx₂) (Finset.disjoint_left.mp hdisj hxU₁)
              simp [Set.indicator, hnot]
            · have h0' : ν₂ S₂ = 0 := by simpa [PMF.mem_support_iff] using hS₂
              simp [Set.indicator, h0']
          simp [h0]
        rw [hzero, mul_zero]
    · have h0 : ν₁ S₁ = 0 := by simpa [PMF.mem_support_iff] using hS₁
      simp [Set.indicator, h0]
  simp_rw [hterm]
  rw [ENNReal.tsum_mul_right, ← PMF.toOuterMeasure_apply]

/-- Product subset-probability formula for `prodUnionPMF` on pairwise disjoint blocks `X`. -/
theorem toOuterMeasure_prodUnionPMF_subset [DecidableEq α] :
    ∀ (n : ℕ) (X : Fin n → Finset α) (μ : Fin n → PMF (Finset α)),
      Pairwise (Disjoint on X) →
      (∀ i, ∀ S ∈ (μ i).support, S ⊆ X i) →
      ∀ A : Finset α, A ⊆ Finset.univ.biUnion X →
        (prodUnionPMF n μ).toOuterMeasure {S | A ⊆ S} =
          ∏ i : Fin n, (μ i).toOuterMeasure {S | A ∩ X i ⊆ S}
  | 0, X, μ, _, _, A, hA => by
    have hA0 : A = ∅ := Finset.subset_empty.mp (by simpa using hA)
    subst hA0
    simp [prodUnionPMF, PMF.toOuterMeasure_pure_apply]
  | n + 1, X, μ, hdisj, hsupp, A, hA => by
    let U₁ : Finset α := Finset.univ.biUnion fun j : Fin n ↦ X j.castSucc
    let U₂ : Finset α := X (Fin.last n)
    have hUeq : Finset.univ.biUnion X = U₁ ∪ U₂ := fin_biUnion_succ X
    have hdisj₁₂ : Disjoint U₁ U₂ := by
      rw [Finset.disjoint_biUnion_left]
      intro j _
      exact hdisj (Fin.castSucc_lt_last j).ne
    have hsupp₁ : ∀ S ∈ (prodUnionPMF n fun j ↦ μ j.castSucc).support, S ⊆ U₁ := by
      intro S hS
      obtain ⟨f, hf, rfl⟩ := (prodUnionPMF_support_iff n (fun j ↦ μ j.castSucc) S).mp hS
      exact Finset.biUnion_mono fun j _ ↦ hsupp j.castSucc (f j) (hf j)
    have hstep := toOuterMeasure_bind_map_union (prodUnionPMF n fun j ↦ μ j.castSucc)
      (μ (Fin.last n)) hdisj₁₂ hsupp₁ (hsupp (Fin.last n)) (hUeq ▸ hA)
    have hih := toOuterMeasure_prodUnionPMF_subset n (fun j ↦ X j.castSucc)
      (fun j ↦ μ j.castSucc) (fun i j hij ↦ hdisj (Fin.castSucc_injective n |>.ne hij))
      (fun j ↦ hsupp j.castSucc) (A ∩ U₁) Finset.inter_subset_right
    have hprod_eq : ∏ j : Fin n, (μ j.castSucc).toOuterMeasure {S | A ∩ U₁ ∩ X j.castSucc ⊆ S} =
        ∏ j : Fin n, (μ j.castSucc).toOuterMeasure {S | A ∩ X j.castSucc ⊆ S} := by
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      have hinter : A ∩ U₁ ∩ X j.castSucc = A ∩ X j.castSucc := by
        rw [Finset.inter_assoc, Finset.inter_eq_right.mpr
          (Finset.subset_biUnion_of_mem (fun k : Fin n ↦ X k.castSucc) (Finset.mem_univ j))]
      rw [hinter]
    rw [prodUnionPMF, hstep, hih, hprod_eq, Fin.prod_univ_castSucc]

end FinitePMFHelpers

section Lemma19Claims

variable {α U : Type*}

/-- The `i`-th slice `O^{out}_i = O^{out} ∩ (span_M(⋃_{j ≤ i} X_j) \ span_M(⋃_{j < i} X_j))`
of `O^{out}` (`main.tex:441`). -/
noncomputable def oOutSlice [DecidableEq α] (M : Matroid α) (blocks : List (Finset α))
    (Oout : Finset α) (i : Fin blocks.length) : Finset α := by
  classical
  exact Oout.filter fun v ↦
    v ∈ M.closure (blockPrefix blocks (i.1 + 1) : Set α) ∧
      v ∉ M.closure (blockPrefix blocks i.1 : Set α)

/-- **Unlabeled Claim (`main.tex:443-449`)**: for an independent set `O`, every element of
`O^{out} = O \ V'` lies in `span_M(⋃_{i=1}^r X_i)`, and the slices `O^{out}_i` partition
`O^{out}`. -/
theorem claim_oOut_span_decomp [DecidableEq α] {M : Matroid α} {ρ : ℕ} {w : α → ℝ}
    {vs : List α} {st : KernelState α} (hinv : KernelInv M ρ w vs st)
    {O : Finset α} (hO : M.Indep (O : Set α)) (hOvs : ∀ x ∈ O, x ∈ vs) :
    let Oout := O \ st.total
    ((Oout : Set α) ⊆ M.closure (st.kernel : Set α)) ∧
      Oout = Finset.univ.biUnion (oOutSlice M st.blocks Oout) ∧
      Pairwise (Disjoint on oOutSlice M st.blocks Oout) := by
  classical
  intro Oout
  have hspan : (Oout : Set α) ⊆ M.closure (st.kernel : Set α) := by
    intro v hv
    obtain ⟨hvO, hvnot⟩ := Finset.mem_sdiff.mp (Finset.mem_coe.mp hv)
    obtain ⟨m, hm, hmcl, _⟩ := hinv.dismissed v (hOvs v hvO) hvnot
    rw [st.kernel_eq_blockPrefix]
    exact M.closure_subset_closure (Finset.coe_subset.mpr (blockPrefix_mono st.blocks hm)) hmcl
  have hdisj : Pairwise (Disjoint on oOutSlice M st.blocks Oout) := by
    intro i j hij
    dsimp only [onFun]
    rw [Finset.disjoint_left]
    intro v hvi hvj
    simp only [oOutSlice, Finset.mem_filter] at hvi hvj
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · exact hvj.2.2 (M.closure_subset_closure
        (Finset.coe_subset.mpr (blockPrefix_mono st.blocks (by omega))) hvi.2.1)
    · exact hvi.2.2 (M.closure_subset_closure
        (Finset.coe_subset.mpr (blockPrefix_mono st.blocks (by omega))) hvj.2.1)
  have hcov : Oout = Finset.univ.biUnion (oOutSlice M st.blocks Oout) := by
    ext v
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, oOutSlice, Finset.mem_filter]
    constructor
    · intro hv
      have hvcl : v ∈ M.closure (blockPrefix st.blocks st.blocks.length : Set α) := by
        rw [← st.kernel_eq_blockPrefix]
        exact hspan (Finset.mem_coe.mpr hv)
      have hex : ∃ m : ℕ, m ≤ st.blocks.length ∧
          v ∈ M.closure (blockPrefix st.blocks m : Set α) := ⟨st.blocks.length, le_rfl, hvcl⟩
      let m₀ := Nat.find hex
      have hm₀_spec : m₀ ≤ st.blocks.length ∧
          v ∈ M.closure (blockPrefix st.blocks m₀ : Set α) := Nat.find_spec hex
      have hm₀_pos : 0 < m₀ := by
        by_contra h0
        have hm0 : m₀ = 0 := by omega
        have hvcl0 : v ∈ M.closure (∅ : Set α) := by
          simpa [hm0, blockPrefix_zero] using hm₀_spec.2
        have hvO : v ∈ O := (Finset.mem_sdiff.mp hv).1
        have hvnl : M.IsNonloop v := hO.isNonloop_of_mem hvO
        have hnotcl := (M.empty_indep.insert_indep_iff.mp
          (by simpa using hvnl.indep)).resolve_right (Set.notMem_empty v)
        exact hnotcl.2 hvcl0
      exact ⟨⟨m₀ - 1, by omega⟩, hv, by simpa [Nat.sub_add_cancel hm₀_pos] using hm₀_spec.2,
        fun hprev ↦ Nat.find_min hex (show m₀ - 1 < m₀ by omega) ⟨by omega, hprev⟩⟩
    · rintro ⟨_, hv, _, _⟩
      exact hv
  exact ⟨hspan, hcov, hdisj⟩

/-- **Claim (`claim:x-greater`, `main.tex:451-457`)**: for every `v ∈ O^{out}_i` and every
`v' ∈ X_j` with `j ≤ i`, `w v ≤ w v'`. -/
theorem claim_x_greater [DecidableEq α] {M : Matroid α} {ρ : ℕ} {w : α → ℝ}
    {vs : List α} {st : KernelState α} (hinv : KernelInv M ρ w vs st)
    {O : Finset α} (hOvs : ∀ x ∈ O, x ∈ vs)
    {i j : Fin st.blocks.length} (hji : j.1 ≤ i.1)
    {v v' : α} (hv : v ∈ oOutSlice M st.blocks (O \ st.total) i) (hv' : v' ∈ st.blocks[j.1]) :
    w v ≤ w v' := by
  classical
  simp only [oOutSlice, Finset.mem_filter, Finset.mem_sdiff] at hv
  obtain ⟨⟨hvO, hvnot⟩, _, hvnot_cl⟩ := hv
  obtain ⟨m, hm, hmcl, hmw⟩ := hinv.dismissed v (hOvs v hvO) hvnot
  have him : i.1 < m := by
    by_contra hle
    exact hvnot_cl (M.closure_subset_closure
      (Finset.coe_subset.mpr (blockPrefix_mono st.blocks (by omega))) hmcl)
  have hv'pref : v' ∈ blockPrefix st.blocks m :=
    (mem_blockPrefix_iff st.blocks m v').mpr ⟨j.1, by omega, hv'⟩
  exact hmw v' hv'pref

/-- **Claim (`claim:ineg-k`, `main.tex:459-465`)**: for every `i < r`,
`|⋃_{j ≤ i} O^{out}_j| ≤ ∑_{j ≤ i} rank_{M / (O^{in} ∪ ⋃_{l < j} X_l)}(X_j)`. -/
theorem claim_ineg_k [DecidableEq α] (M : Matroid α) [M.Finite]
    {st : KernelState α}
    {O : Finset α} (hO : M.Indep (O : Set α))
    (i : Fin st.blocks.length) :
    let Oin := O ∩ st.total
    let Oout := O \ st.total
    let k : Fin st.blocks.length → ℕ := fun j ↦
      (M ／ ((Oin : Set α) ∪ (blockPrefix st.blocks j.1 : Set α))).rk (st.blocks[j.1] : Set α)
    ((Finset.univ.filter fun j : Fin st.blocks.length ↦ j.1 ≤ i.1).biUnion
        (oOutSlice M st.blocks Oout)).card ≤
      ∑ j ∈ Finset.univ.filter fun j : Fin st.blocks.length ↦ j.1 ≤ i.1, k j := by
  classical
  intro Oin Oout k
  let idxSet : Finset (Fin st.blocks.length) := Finset.univ.filter fun j ↦ j.1 ≤ i.1
  let Uset : Finset α := idxSet.biUnion (oOutSlice M st.blocks Oout)
  have hOin_ind : M.Indep (Oin : Set α) :=
    hO.subset (Finset.coe_subset.mpr Finset.inter_subset_left)
  have hdisj : Disjoint (Uset : Set α) (Oin : Set α) := by
    rw [Finset.disjoint_coe, Finset.disjoint_left]
    intro v hvU hvOin
    obtain ⟨j, _, hvj⟩ := Finset.mem_biUnion.mp hvU
    simp only [oOutSlice, Finset.mem_filter] at hvj
    exact (Finset.mem_sdiff.mp hvj.1).2 (Finset.mem_inter.mp hvOin).2
  have hU_ind : (M ／ (Oin : Set α)).Indep (Uset : Set α) := by
    rw [hOin_ind.contract_indep_iff]
    refine ⟨hdisj, hO.subset ?_⟩
    rw [← Finset.coe_union]
    refine Finset.coe_subset.mpr (Finset.union_subset ?_ Finset.inter_subset_left)
    intro v hvU
    obtain ⟨j, _, hvj⟩ := Finset.mem_biUnion.mp hvU
    simp only [oOutSlice, Finset.mem_filter] at hvj
    exact (Finset.mem_sdiff.mp hvj.1).1
  have hU_cl : (Uset : Set α) ⊆
      (M ／ (Oin : Set α)).closure (blockPrefix st.blocks (i.1 + 1) : Set α) := by
    rw [Matroid.contract_closure_eq]
    intro v hv
    refine ⟨?_, Set.disjoint_left.mp hdisj hv⟩
    obtain ⟨j, hj, hvj⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp hv)
    have hji : j.1 ≤ i.1 := (Finset.mem_filter.mp hj).2
    simp only [oOutSlice, Finset.mem_filter] at hvj
    have hsub : (blockPrefix st.blocks (j.1 + 1) : Set α) ⊆
        (blockPrefix st.blocks (i.1 + 1) : Set α) ∪ (Oin : Set α) :=
      (Finset.coe_subset.mpr (blockPrefix_mono st.blocks (by omega))).trans Set.subset_union_left
    exact M.closure_subset_closure hsub hvj.2.1
  have : (M ／ (Oin : Set α)).Finite :=
    ⟨M.ground_finite.subset (M.contract_ground_subset_ground _)⟩
  have hcard_le : Uset.card ≤ (M ／ (Oin : Set α)).rk (blockPrefix st.blocks (i.1 + 1) : Set α) := by
    calc Uset.card = (Uset : Set α).ncard := (Set.ncard_coe_finset Uset).symm
      _ = (M ／ (Oin : Set α)).rk (Uset : Set α) := hU_ind.rk_eq_ncard.symm
      _ ≤ (M ／ (Oin : Set α)).rk ((M ／ (Oin : Set α)).closure
            (blockPrefix st.blocks (i.1 + 1) : Set α)) := (M ／ (Oin : Set α)).rk_mono hU_cl
      _ = (M ／ (Oin : Set α)).rk (blockPrefix st.blocks (i.1 + 1) : Set α) :=
          (M ／ (Oin : Set α)).rk_closure_eq _
  have htelescope : ∀ (m : ℕ) (hm : m ≤ st.blocks.length),
      (M ／ (Oin : Set α)).rk (blockPrefix st.blocks m : Set α) =
        ∑ j ∈ Finset.univ.filter fun j : Fin st.blocks.length ↦ j.1 < m, k j := by
    intro m
    induction m with
    | zero =>
      intro _
      simp [blockPrefix_zero]
    | succ m ih =>
      intro hm
      have hfilt : (Finset.univ.filter fun j : Fin st.blocks.length ↦ j.1 < m + 1) =
          insert ⟨m, hm⟩ (Finset.univ.filter fun j : Fin st.blocks.length ↦ j.1 < m) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        omega
      have hnotmem : (⟨m, hm⟩ : Fin st.blocks.length) ∉
          Finset.univ.filter fun j : Fin st.blocks.length ↦ j.1 < m := by simp
      rw [hfilt, Finset.sum_insert hnotmem, ← ih (by omega), add_comm]
      rw [show 1 + m = m + 1 by omega, blockPrefix_succ st.blocks hm, Finset.coe_union]
      have hadd := (M ／ (Oin : Set α)).contract_rk_add_rk_eq
        (blockPrefix st.blocks m : Set α) (st.blocks[m] : Set α)
      rw [Matroid.contract_contract] at hadd
      rw [Set.union_comm (st.blocks[m] : Set α) (blockPrefix st.blocks m : Set α)] at hadd
      simpa [k, add_comm] using hadd.symm
  have hfilt_eq : idxSet = Finset.univ.filter fun j : Fin st.blocks.length ↦ j.1 < i.1 + 1 := by
    ext j; simp only [idxSet, Finset.mem_filter, Finset.mem_univ, true_and]; omega
  change Uset.card ≤ ∑ j ∈ idxSet, k j
  rw [hfilt_eq, ← htelescope (i.1 + 1) i.2]
  exact hcard_le

private lemma list_map_finRange_sum {M : Type*} [AddCommMonoid M] {r : ℕ} (g : Fin r → M) :
    ((List.finRange r).map g).sum = ∑ i : Fin r, g i := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [List.finRange_succ_last, List.map_append, List.map_map, List.map_singleton,
      List.sum_append, List.sum_singleton, Fin.sum_univ_castSucc]
    exact congrArg (· + g (Fin.last r)) (ih fun j ↦ g j.castSucc)

private lemma getElem_flatMap_finRange {r : ℕ} (f : Fin r → List α)
    {idx : ℕ} (hidx : idx < ((List.finRange r).flatMap f).length) :
    ∃ (i : Fin r) (off : ℕ) (hoff : off < (f i).length),
      idx = (∑ j ∈ Finset.univ.filter fun j : Fin r ↦ j.1 < i.1, (f j).length) + off ∧
      ((List.finRange r).flatMap f)[idx] = (f i)[off] := by
  induction r generalizing idx with
  | zero => simp at hidx
  | succ r ih =>
    let L₁ := (List.finRange r).flatMap fun j ↦ f j.castSucc
    have hflat : (List.finRange (r + 1)).flatMap f = L₁ ++ f (Fin.last r) := by
      rw [List.finRange_succ_last, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.flatMap_map]
    have hget_eq : ∀ {A B : List α} (h : A = B) (k : ℕ) (hk : k < A.length),
        A[k] = B[k]'(h ▸ hk) := by
      rintro A _ rfl _ _; rfl
    have hlen_L₁ : L₁.length = ∑ j : Fin r, (f j.castSucc).length := by
      simp only [L₁, List.length_flatMap]
      exact list_map_finRange_sum fun j ↦ (f j.castSucc).length
    by_cases hlt : idx < L₁.length
    · obtain ⟨i, off, hoff, hidx_eq, hget⟩ := ih (fun j ↦ f j.castSucc) hlt
      refine ⟨i.castSucc, off, hoff, ?_, ?_⟩
      · have hfilt : (Finset.univ.filter fun j : Fin (r + 1) ↦ j.1 < i.castSucc.1) =
            (Finset.univ.filter fun j : Fin r ↦ j.1 < i.1).map
              ⟨Fin.castSucc, Fin.castSucc_injective r⟩ := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
            Function.Embedding.coeFn_mk]
          constructor
          · intro hj
            exact ⟨⟨j.1, by omega⟩, hj, by ext; rfl⟩
          · rintro ⟨k, hk, rfl⟩
            exact hk
        rw [hfilt, Finset.sum_map]
        simpa using hidx_eq
      · rw [hget_eq hflat idx hidx, List.getElem_append_left hlt]
        exact hget
    · have hge : L₁.length ≤ idx := Nat.le_of_not_lt hlt
      have hoff : idx - L₁.length < (f (Fin.last r)).length := by
        have hlen_tot : ((List.finRange (r + 1)).flatMap f).length =
            L₁.length + (f (Fin.last r)).length := by
          rw [hflat, List.length_append]
        omega
      refine ⟨Fin.last r, idx - L₁.length, hoff, ?_, ?_⟩
      · have hfilt : (Finset.univ.filter fun j : Fin (r + 1) ↦ j.1 < (Fin.last r).1) =
            (Finset.univ : Finset (Fin r)).map ⟨Fin.castSucc, Fin.castSucc_injective r⟩ := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
            Function.Embedding.coeFn_mk, Fin.val_last]
          constructor
          · intro hj
            exact ⟨⟨j.1, hj⟩, by ext; rfl⟩
          · rintro ⟨k, rfl⟩
            exact k.2
        rw [hfilt, Finset.sum_map]
        simp only [Function.Embedding.coeFn_mk]
        rw [← hlen_L₁]
        omega
      · rw [hget_eq hflat idx hidx, List.getElem_append_right hge]

/-- **Claim (`claim:replace-greater`, `main.tex:471-477`)**: given block-ordered lists of `O^{out}`
and `Stilde` satisfying the dominance condition (`claim:x-greater`) and prefix-cardinality bound
(`claim:ineg-k`), every `i`-th element `o_i` of `O^{out}` has weight at most the `i`-th element
`s_i` of `Stilde`. -/
theorem claim_replace_greater {r : ℕ} (w : α → ℝ)
    (oBlocks sBlocks : Fin r → Finset α)
    (hdom : ∀ (i j : Fin r), j.1 ≤ i.1 → ∀ v ∈ oBlocks i, ∀ v' ∈ sBlocks j, w v ≤ w v')
    (hpref : ∀ i : Fin r,
      (∑ j ∈ Finset.univ.filter fun j : Fin r ↦ j.1 ≤ i.1, (oBlocks j).card) ≤
        ∑ j ∈ Finset.univ.filter fun j : Fin r ↦ j.1 ≤ i.1, (sBlocks j).card) :
    let oList := (List.finRange r).flatMap fun i ↦ (oBlocks i).toList
    let sList := (List.finRange r).flatMap fun i ↦ (sBlocks i).toList
    oList.length ≤ sList.length ∧
      ∀ (idx : ℕ) (hidx : idx < oList.length),
        w oList[idx] ≤ w (sList[idx]'(lt_of_lt_of_le hidx (by
          simp only [oList, sList, List.length_flatMap, Finset.length_toList]
          rw [list_map_finRange_sum, list_map_finRange_sum]
          by_cases hr : r = 0
          · subst hr; simp
          · have hlast := hpref ⟨r - 1, by omega⟩
            have hall : (Finset.univ.filter fun j : Fin r ↦ j.1 ≤ r - 1) = Finset.univ := by
              ext j; simp; omega
            simpa [hall] using hlast))) := by
  intro oList sList
  have hlen : oList.length ≤ sList.length := by
    simp only [oList, sList, List.length_flatMap, Finset.length_toList]
    rw [list_map_finRange_sum, list_map_finRange_sum]
    by_cases hr : r = 0
    · subst hr; simp
    · have hlast := hpref ⟨r - 1, by omega⟩
      have hall : (Finset.univ.filter fun j : Fin r ↦ j.1 ≤ r - 1) = Finset.univ := by
        ext j; simp; omega
      simpa [hall] using hlast
  refine ⟨hlen, fun idx hidx ↦ ?_⟩
  obtain ⟨i, off_o, hoff_o, hidx_o, hget_o⟩ :=
    getElem_flatMap_finRange (fun j ↦ (oBlocks j).toList) hidx
  obtain ⟨j', off_s, hoff_s, hidx_s, hget_s⟩ :=
    getElem_flatMap_finRange (fun j ↦ (sBlocks j).toList) (lt_of_lt_of_le hidx hlen)
  have hji : j'.1 ≤ i.1 := by
    by_contra hlt
    have hij' : i.1 < j'.1 := by omega
    have h1 : idx < ∑ l ∈ Finset.univ.filter fun l : Fin r ↦ l.1 ≤ i.1, (oBlocks l).card := by
      have hsplit : (Finset.univ.filter fun l : Fin r ↦ l.1 ≤ i.1) =
          insert i (Finset.univ.filter fun l : Fin r ↦ l.1 < i.1) := by
        ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      simp only [Finset.length_toList] at hidx_o hoff_o
      omega
    have h2 : (∑ l ∈ Finset.univ.filter fun l : Fin r ↦ l.1 ≤ i.1, (sBlocks l).card) ≤
        ∑ l ∈ Finset.univ.filter fun l : Fin r ↦ l.1 < j'.1, (sBlocks l).card :=
      Finset.sum_le_sum_of_subset fun l hl ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢; omega
    have h3 := hpref i
    simp only [Finset.length_toList] at hidx_s
    omega
  rw [hget_o, hget_s]
  exact hdom i j' hji _ (Finset.mem_toList.mp (List.getElem_mem hoff_o))
    _ (Finset.mem_toList.mp (List.getElem_mem hoff_s))

private lemma sum_le_sum_of_replace_greater [DecidableEq α] {r : ℕ} {w : α → ℝ}
    (hw : ∀ v, 0 ≤ w v) (oBlocks sBlocks : Fin r → Finset α)
    (hdisj_o : Pairwise (Disjoint on oBlocks)) (hdisj_s : Pairwise (Disjoint on sBlocks))
    (hdom : ∀ (i j : Fin r), j.1 ≤ i.1 → ∀ v ∈ oBlocks i, ∀ v' ∈ sBlocks j, w v ≤ w v')
    (hpref : ∀ i : Fin r,
      (∑ j ∈ Finset.univ.filter fun j : Fin r ↦ j.1 ≤ i.1, (oBlocks j).card) ≤
        ∑ j ∈ Finset.univ.filter fun j : Fin r ↦ j.1 ≤ i.1, (sBlocks j).card) :
    ∑ v ∈ Finset.univ.biUnion oBlocks, w v ≤ ∑ v ∈ Finset.univ.biUnion sBlocks, w v := by
  obtain ⟨hlen, hle_elem⟩ := claim_replace_greater w oBlocks sBlocks hdom hpref
  let oList := (List.finRange r).flatMap fun i ↦ (oBlocks i).toList
  let sList := (List.finRange r).flatMap fun i ↦ (sBlocks i).toList
  have hsum_flat (B : Fin r → Finset α) (hB : Pairwise (Disjoint on B)) :
      ∑ v ∈ Finset.univ.biUnion B, w v =
        (((List.finRange r).flatMap fun i ↦ (B i).toList).map w).sum := by
    have hflat_sum : ∀ (l : List (Fin r)),
        ((l.flatMap fun i ↦ (B i).toList).map w).sum =
          (l.map fun i ↦ ((B i).toList.map w).sum).sum := by
      intro l
      induction l with
      | nil => simp
      | cons a t ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]
    rw [Finset.sum_biUnion (fun i _ j _ hij ↦ hB hij), hflat_sum]
    symm
    calc ((List.finRange r).map fun i ↦ ((B i).toList.map w).sum).sum
        = ∑ i : Fin r, ((B i).toList.map w).sum := list_map_finRange_sum _
      _ = ∑ i : Fin r, ∑ v ∈ B i, w v := Finset.sum_congr rfl fun i _ ↦ by simp
  rw [hsum_flat oBlocks hdisj_o, hsum_flat sBlocks hdisj_s]
  have htake : (oList.map w).sum ≤ ((sList.take oList.length).map w).sum := by
    have hlen_take : (sList.take oList.length).length = oList.length :=
      List.length_take_of_le hlen
    have hsum_idx (l : List α) : (l.map w).sum = ∑ k : Fin l.length, w l[k.1] := by
      rw [← List.sum_ofFn]
      congr 1
      refine List.ext_getElem (by simp) fun idx h1 h2 ↦ by simp
    rw [hsum_idx oList, hsum_idx (sList.take oList.length)]
    let e : Fin oList.length ≃ Fin (sList.take oList.length).length :=
      finCongr hlen_take.symm
    rw [← Equiv.sum_comp e]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    simpa [e, List.getElem_take] using hle_elem k.1 k.2
  have hdrop : 0 ≤ ((sList.drop oList.length).map w).sum :=
    List.sum_nonneg fun x hx ↦ by
      obtain ⟨v, _, rfl⟩ := List.mem_map.mp hx
      exact hw v
  have hsplit : (sList.map w).sum =
      ((sList.take oList.length).map w).sum + ((sList.drop oList.length).map w).sum := by
    rw [← List.sum_append, ← List.map_append, List.take_append_drop]
  linarith

end Lemma19Claims

section Lemma19AndMainTheorem

variable {α U : Type*}

/-- Pointwise double-counting lower bound (`main.tex:490-501`): for any finite vertex set `S` and
nonnegative weights `w`,
`f(S) ≥ ∑_{v ∈ S} deg_w(v) - ∑_{v ∈ S} ∑_{u ∈ cover v} 1_{|{v' ∈ S : u ∈ cover v'}| ≥ 2} · w(u)`.
-/
private lemma coverageVal_ge_sum_deg_sub_overlap [DecidableEq U]
    (cover : α → Finset U) {w : U → ℝ} (hw : ∀ u, 0 ≤ w u) (S : Finset α) :
    (∑ v ∈ S, weightedDegree cover w v) -
      (∑ v ∈ S, ∑ u ∈ cover v,
        if 2 ≤ (S.filter fun v' ↦ u ∈ cover v').card then w u else 0) ≤
      coverageVal cover w S := by
  classical
  have hdeg_swap : ∑ v ∈ S, weightedDegree cover w v =
      ∑ u ∈ S.biUnion cover, ((S.filter fun v ↦ u ∈ cover v).card : ℝ) * w u := by
    simp_rw [weightedDegree_eq_sum]
    have h1 : ∑ v ∈ S, ∑ u ∈ cover v, w u =
        ∑ v ∈ S, ∑ u ∈ S.biUnion cover, if u ∈ cover v then w u else 0 := by
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      rw [← Finset.sum_filter (p := fun u ↦ u ∈ cover v)]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext u
      simp only [Finset.mem_filter, Finset.mem_biUnion]
      exact ⟨fun hu ↦ ⟨⟨v, hv, hu⟩, hu⟩, fun h ↦ h.2⟩
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  have hpen_swap :
      (∑ v ∈ S, ∑ u ∈ cover v,
        if 2 ≤ (S.filter fun v' ↦ u ∈ cover v').card then w u else 0) =
      ∑ u ∈ S.biUnion cover,
        if 2 ≤ (S.filter fun v' ↦ u ∈ cover v').card then
          ((S.filter fun v ↦ u ∈ cover v).card : ℝ) * w u
        else 0 := by
    have h1 :
        (∑ v ∈ S, ∑ u ∈ cover v,
          if 2 ≤ (S.filter fun v' ↦ u ∈ cover v').card then w u else 0) =
        ∑ v ∈ S, ∑ u ∈ S.biUnion cover,
          if u ∈ cover v then
            (if 2 ≤ (S.filter fun v' ↦ u ∈ cover v').card then w u else 0)
          else 0 := by
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      rw [← Finset.sum_filter (p := fun u ↦ u ∈ cover v)]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext u
      simp only [Finset.mem_filter, Finset.mem_biUnion]
      exact ⟨fun hu ↦ ⟨⟨v, hv, hu⟩, hu⟩, fun h ↦ h.2⟩
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    by_cases h2 : 2 ≤ (S.filter fun v' ↦ u ∈ cover v').card
    · simp only [h2, ↓reduceIte, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
        nsmul_eq_mul]
    · simp [h2]
  rw [hdeg_swap, hpen_swap, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun u hu ↦ ?_
  have hpos : 1 ≤ (S.filter fun v ↦ u ∈ cover v).card := by
    obtain ⟨v, hvS, huv⟩ := Finset.mem_biUnion.mp hu
    exact Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨hvS, huv⟩⟩
  by_cases h2 : 2 ≤ (S.filter fun v' ↦ u ∈ cover v').card
  · simp only [h2, ↓reduceIte, sub_self]
    exact hw u
  · have h1 : (S.filter fun v ↦ u ∈ cover v).card = 1 := by omega
    simp [h1]

/-- **Lemma (`lem:ratio-kernel`, `main.tex:413-525`)**: let `V' = algo1Kernel M ρ vs` be the kernel
constructed by Algorithm 1 on a duplicate-free enumeration `vs` of `M.E` sorted in non-increasing
order of weighted degree `deg_w(v) = f({v})`, where `f` has frequency bounded by `μ` and
nonnegative weights `w`. Then for any independent set `O` of `M`, `V'` contains an independent set
`S ⊆ V'` with `(1 - (μ - 1) / ρ) * f(O) ≤ f(S)`. -/
theorem algo1Kernel_contains_approx [DecidableEq α] [DecidableEq U]
    (M : Matroid α) [M.Finite] (cover : α → Finset U) {w : U → ℝ} (hw : ∀ u, 0 ≤ w u)
    {μ ρ : ℕ} (hρ : 0 < ρ)
    (hfreq : HasBoundedFrequency M.ground_finite.toFinset cover μ)
    {vs : List α} (hvsE : {x | x ∈ vs} = M.E) (hnodup : vs.Nodup)
    (hsorted : vs.Pairwise fun a b ↦ weightedDegree cover w b ≤ weightedDegree cover w a)
    {O : Finset α} (hO : M.Indep (O : Set α)) :
    ∃ S ⊆ algo1Kernel M ρ vs,
      M.Indep (S : Set α) ∧
        (1 - ((μ : ℝ) - 1) / (ρ : ℝ)) * coverageVal cover w O ≤ coverageVal cover w S := by
  classical
  have hρposR : (0 : ℝ) < (ρ : ℝ) := Nat.cast_pos.mpr hρ
  -- Edge case: μ = 0 (all cover sets are empty, so f(O) = 0).
  by_cases hμ0 : μ = 0
  · refine ⟨∅, Finset.empty_subset _, by simp, ?_⟩
    have hOcov0 : coverageVal cover w O = 0 := by
      rw [coverageVal_eq_sum]
      refine Finset.sum_eq_zero fun u hu ↦ ?_
      obtain ⟨v, hvO, huv⟩ := Finset.mem_biUnion.mp hu
      have hvE : v ∈ M.ground_finite.toFinset :=
        M.ground_finite.mem_toFinset.mpr (hO.subset_ground (Finset.mem_coe.mpr hvO))
      have hcard := (hasBoundedFrequency_iff _ _ _).mp hfreq u
      rw [hμ0] at hcard
      have hpos : 0 < (M.ground_finite.toFinset.filter fun v ↦ u ∈ cover v).card :=
        Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨hvE, huv⟩⟩
      omega
    rw [hOcov0, mul_zero]
    exact coverageVal_nonneg cover hw ∅
  have hμ1 : 1 ≤ μ := Nat.pos_of_ne_zero hμ0
  -- Edge case: 1 - (μ - 1) / ρ ≤ 0 (the empty set trivially works since f(O) ≥ 0).
  by_cases hratio : 1 - ((μ : ℝ) - 1) / (ρ : ℝ) ≤ 0
  · refine ⟨∅, Finset.empty_subset _, by simp, ?_⟩
    have hO0 : 0 ≤ coverageVal cover w O := coverageVal_nonneg cover hw O
    have hle : (1 - ((μ : ℝ) - 1) / (ρ : ℝ)) * coverageVal cover w O ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hratio hO0
    exact hle.trans (coverageVal_nonneg cover hw ∅)
  push Not at hratio
  -- Main case: 1 ≤ μ and 0 < 1 - (μ - 1) / ρ.
  have hμ_cast : ((μ - 1 : ℕ) : ℝ) = (μ : ℝ) - 1 := by
    rw [Nat.cast_sub hμ1, Nat.cast_one]
  set st : KernelState α := kernelRun M ρ vs
  set V' : Finset α := st.total
  have hvsE' : ∀ x ∈ vs, x ∈ M.E := fun x hx ↦ by rw [← hvsE]; exact hx
  have hinv : KernelInv M ρ (weightedDegree cover w) vs st :=
    kernelRun_inv M hρ hvsE' hnodup hsorted
  set r : ℕ := st.blocks.length
  set Oin : Finset α := O ∩ V'
  set Oout : Finset α := O \ V'
  have hOvs : ∀ x ∈ O, x ∈ vs := fun x hx ↦ by
    have hxE : x ∈ M.E := hO.subset_ground (Finset.mem_coe.mpr hx)
    rw [← hvsE] at hxE
    exact hxE
  -- Step 1: For each block i < r, build contracted ρ-DBS X'_i and sampling PMF μ_i.
  let Aset : Fin r → Set α := fun i ↦ (Oin : Set α) ∪ (blockPrefix st.blocks i.1 : Set α)
  let k : Fin r → ℕ := fun i ↦ (M ／ Aset i).rk (st.blocks[i.1] : Set α)
  have hex_block : ∀ i : Fin r,
      ∃ (X' : Finset α) (μi : PMF (Finset α)),
        X' ⊆ st.blocks[i.1] ∧
        Disjoint (X' : Set α) (Aset i) ∧
        (∀ S ∈ μi.support, S ⊆ X' ∧ (M ／ Aset i).Indep (S : Set α) ∧ S.card = k i) ∧
        (∀ v ∈ X', (μi.toOuterMeasure {S | v ∈ S}).toReal = 1 / (ρ : ℝ)) ∧
        (∀ T : Finset α, T ⊆ X' →
          (μi.toOuterMeasure {S | T ⊆ S}).toReal ≤ (1 / (ρ : ℝ)) ^ T.card) := by
    intro i
    have hXi_dbs : IsDBS (M ／ (blockPrefix st.blocks i.1 : Set α)) ρ (st.blocks[i.1] : Set α) :=
      hinv.blocks_dbs i.1 i.2
    have : (M ／ (blockPrefix st.blocks i.1 : Set α)).Finite :=
      ⟨M.ground_finite.subset (M.contract_ground_subset_ground _)⟩
    have : (M ／ Aset i).Finite :=
      ⟨M.ground_finite.subset (M.contract_ground_subset_ground _)⟩
    have hcont_eq :
        (M ／ (blockPrefix st.blocks i.1 : Set α)) ／ (Oin : Set α) = M ／ Aset i := by
      rw [Matroid.contract_contract, Set.union_comm]
    by_cases hspan : (st.blocks[i.1] : Set α) ⊆
        (M ／ (blockPrefix st.blocks i.1 : Set α)).closure (Oin : Set α)
    · have hk0 : k i = 0 := by
        have hcl : (st.blocks[i.1] : Set α) ⊆ M.closure (Aset i) := by
          rw [Matroid.contract_closure_eq] at hspan
          intro x hx
          exact (hspan hx).1
        have hrk_le : (M ／ Aset i).rk (st.blocks[i.1] : Set α) = 0 := by
          have hadd := M.contract_rk_add_rk_eq (Aset i) (st.blocks[i.1] : Set α)
          have hsub : (st.blocks[i.1] : Set α) ∪ Aset i ⊆ M.closure (Aset i) :=
            Set.union_subset hcl (M.subset_closure_of_subset' Set.Subset.rfl (by
              refine Set.union_subset
                ((hO.subset (Finset.coe_subset.mpr Finset.inter_subset_left)).subset_ground) ?_
              intro x hx
              obtain ⟨j, hj, hxj⟩ := (mem_blockPrefix_iff st.blocks i.1 x).mp hx
              exact hvsE' x (hinv.blocks_sub _ (List.getElem_mem (by omega)) x hxj)))
          have hle : M.rk ((st.blocks[i.1] : Set α) ∪ Aset i) ≤ M.rk (Aset i) := by
            calc M.rk ((st.blocks[i.1] : Set α) ∪ Aset i)
                ≤ M.rk (M.closure (Aset i)) := M.rk_mono hsub
              _ = M.rk (Aset i) := M.rk_closure_eq _
          omega
        exact hrk_le
      refine ⟨∅, PMF.pure ∅, Finset.empty_subset _, by simp, ?_, by simp, ?_⟩
      · intro S hS
        rw [PMF.support_pure, Set.mem_singleton_iff] at hS
        subst hS
        exact ⟨Finset.Subset.refl ∅, by simp, by simp [hk0]⟩
      · intro T hT
        have hT0 : T = ∅ := Finset.subset_empty.mp hT
        subst hT0
        simp [PMF.toOuterMeasure_pure_apply]
    · obtain ⟨V'', hV''sub, hV''dbs, hV''rk⟩ :=
        exists_dbs_contract (M ／ (blockPrefix st.blocks i.1 : Set α)) hρ hXi_dbs hspan
      rw [hcont_eq] at hV''dbs hV''rk
      have hV''fin : V''.Finite := hV''dbs.finite
      let X' : Finset α := hV''fin.toFinset
      have hX'_coe : (X' : Set α) = V'' := hV''fin.coe_toFinset
      have hX'sub : X' ⊆ st.blocks[i.1] := by
        rw [← Finset.coe_subset, hX'_coe]
        exact hV''sub
      have hX'disj : Disjoint (X' : Set α) (Aset i) := by
        rw [hX'_coe]
        have hE := hV''dbs.subset_ground
        rw [Matroid.contract_ground] at hE
        exact Set.disjoint_left.mpr fun x hx ↦ (hE hx).2
      have hV''rk_eq : (M ／ Aset i).rk V'' = k i := by
        rw [hV''rk]
        have heq1 : (st.blocks[i.1] : Set α) \ (Oin : Set α) ∩ (M ／ Aset i).E =
            (st.blocks[i.1] : Set α) ∩ (M ／ Aset i).E := by
          ext x
          simp only [Set.mem_inter_iff, Set.mem_sdiff, Matroid.contract_ground, Aset,
            Set.mem_union, not_or]
          tauto
        rw [← (M ／ Aset i).rk_inter_ground ((st.blocks[i.1] : Set α) \ (Oin : Set α)),
          heq1, (M ／ Aset i).rk_inter_ground]
      obtain ⟨μi, hsupp_i, hmarg_i, hneg_i⟩ := exists_dbs_random_sampling (M ／ Aset i) hρ hV''dbs
      refine ⟨X', μi, hX'sub, hX'disj, ?_, ?_, ?_⟩
      · intro S hS
        obtain ⟨hSV'', hSind, hScard⟩ := hsupp_i S hS
        exact ⟨Finset.coe_subset.mp (hX'_coe.symm ▸ hSV''), hSind, hScard.trans hV''rk_eq⟩
      · intro v hv
        exact hmarg_i v (hX'_coe ▸ Finset.mem_coe.mpr hv)
      · intro T hT
        have hTV'' : (T : Set α) ⊆ V'' := hX'_coe ▸ Finset.coe_subset.mpr hT
        have ⟨h1, h2⟩ := hneg_i T hTV''
        exact h1.trans_eq h2
  choose X' μi hX'sub hX'disj hμ_supp hμ_marg hμ_neg using hex_block
  have hX'_disj_pair : Pairwise (Disjoint on X') := by
    intro i j hij
    have hblk_disj : Disjoint st.blocks[i.1] st.blocks[j.1] := by
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
      · exact (List.pairwise_iff_getElem.mp hinv.disj_blocks) i.1 j.1 i.2 j.2 hlt
      · exact ((List.pairwise_iff_getElem.mp hinv.disj_blocks) j.1 i.1 j.2 i.2 hgt).symm
    exact hblk_disj.mono (hX'sub i) (hX'sub j)
  let V'' : Finset α := Finset.univ.biUnion X'
  let ν : PMF (Finset α) := prodUnionPMF r μi
  have hV''_sub_V' : V'' ⊆ V' := by
    intro v hv
    obtain ⟨i, _, hvi⟩ := Finset.mem_biUnion.mp hv
    have hvblk : v ∈ st.blocks[i.1] := hX'sub i hvi
    have hvk : v ∈ st.kernel := by
      rw [st.kernel_eq_blockPrefix]
      exact (mem_blockPrefix_iff st.blocks st.blocks.length v).mpr ⟨i.1, by omega, hvblk⟩
    change v ∈ st.total
    rw [st.total_eq_union]
    exact Finset.mem_union_left _ hvk
  have hV''_disj_Oin : Disjoint V'' Oin := by
    rw [Finset.disjoint_left]
    intro v hvV'' hvOin
    obtain ⟨i, _, hvi⟩ := Finset.mem_biUnion.mp hvV''
    exact Set.disjoint_left.mp (hX'disj i) (Finset.mem_coe.mpr hvi) (Or.inl hvOin)
  -- Step 2: Claim `claim:s-properties`: support, independence, marginals, and pairwise bound.
  have hν_supp_sub : ∀ Stilde ∈ ν.support, Stilde ⊆ V'' := by
    intro Stilde hStilde
    obtain ⟨f, hf, rfl⟩ := (prodUnionPMF_support_iff r μi Stilde).mp hStilde
    exact Finset.biUnion_mono fun i _ ↦ (hμ_supp i (f i) (hf i)).1
  have hν_supp_indep : ∀ Stilde ∈ ν.support, M.Indep ((Oin ∪ Stilde : Finset α) : Set α) := by
    intro Stilde hStilde
    obtain ⟨f, hf, rfl⟩ := (prodUnionPMF_support_iff r μi Stilde).mp hStilde
    have hind_pref : ∀ (m : ℕ) (hm : m ≤ r),
        M.Indep ((Oin : Set α) ∪ ⋃ (j : Fin r) (_ : j.1 < m), (f j : Set α)) := by
      intro m
      induction m with
      | zero =>
        intro _
        simpa [Oin] using hO.subset (Finset.coe_subset.mpr (Finset.inter_subset_left (s₂ := V')))
      | succ m ih =>
        intro hm
        let Iprev : Set α := (Oin : Set α) ∪ ⋃ (j : Fin r) (_ : j.1 < m), (f j : Set α)
        have hIprev : M.Indep Iprev := ih (by omega)
        let jm : Fin r := ⟨m, hm⟩
        have hIprev_sub : Iprev ⊆ Aset jm := by
          refine Set.union_subset Set.subset_union_left ?_
          refine Set.iUnion₂_subset fun j hj ↦ ?_
          intro x hx
          have hxX' : x ∈ X' j := (hμ_supp j (f j) (hf j)).1 (Finset.mem_coe.mp hx)
          have hxblk : x ∈ st.blocks[j.1] := hX'sub j hxX'
          exact Or.inr ((mem_blockPrefix_iff st.blocks m x).mpr ⟨j.1, by omega, hxblk⟩)
        have hfm_cont : (M ／ Aset jm).Indep (f jm : Set α) := (hμ_supp jm (f jm) (hf jm)).2.1
        have hfm_Iprev : (M ／ Iprev).Indep (f jm : Set α) := by
          have hBA : Iprev ∪ (Aset jm \ Iprev) = Aset jm := Set.union_sdiff_cancel hIprev_sub
          have h1 : ((M ／ Iprev) ／ (Aset jm \ Iprev)).Indep (f jm : Set α) := by
            rwa [Matroid.contract_contract, hBA]
          exact h1.of_contract
        have hunion_ind : M.Indep ((f jm : Set α) ∪ Iprev) :=
          (hIprev.contract_indep_iff.mp hfm_Iprev).2
        have heq_set : (Oin : Set α) ∪ ⋃ (j : Fin r) (_ : j.1 < m + 1), (f j : Set α) =
            (f jm : Set α) ∪ Iprev := by
          ext x
          simp only [Iprev, Set.mem_union, Set.mem_iUnion, exists_prop]
          constructor
          · rintro (hxO | ⟨j, hj, hxj⟩)
            · exact Or.inr (Or.inl hxO)
            · by_cases hjeq : j.1 = m
              · have : j = jm := Fin.ext hjeq
                exact Or.inl (this ▸ hxj)
              · exact Or.inr (Or.inr ⟨j, by omega, hxj⟩)
          · rintro (hxm | (hxO | ⟨j, hj, hxj⟩))
            · exact Or.inr ⟨jm, by change m < m + 1; omega, hxm⟩
            · exact Or.inl hxO
            · exact Or.inr ⟨j, by omega, hxj⟩
        rwa [heq_set]
    have hfull := hind_pref r le_rfl
    have heq_full : ((Oin ∪ Finset.univ.biUnion f : Finset α) : Set α) =
        (Oin : Set α) ∪ ⋃ (j : Fin r) (_ : j.1 < r), (f j : Set α) := by
      ext x
      simp only [Finset.coe_union, Finset.coe_biUnion, Finset.coe_univ, Set.mem_union,
        Set.mem_iUnion, Set.mem_univ, true_and, exists_prop]
      exact ⟨fun h ↦ h.imp id fun ⟨j, hj⟩ ↦ ⟨j, j.2, hj⟩,
        fun h ↦ h.imp id fun ⟨j, _, hj⟩ ↦ ⟨j, hj⟩⟩
    rwa [heq_full]
  have hν_prob_subset : ∀ A : Finset α, A ⊆ V'' →
      (ν.toOuterMeasure {Stilde | A ⊆ Stilde}).toReal ≤ (1 / (ρ : ℝ)) ^ A.card := by
    intro A hA
    have hprod := toOuterMeasure_prodUnionPMF_subset r X' μi hX'_disj_pair
      (fun i S hS ↦ (hμ_supp i S hS).1) A hA
    rw [hprod, ENNReal.toReal_prod]
    have hcard_sum : A.card = ∑ i : Fin r, (A ∩ X' i).card := by
      have hA_eq : A = Finset.univ.biUnion fun i : Fin r ↦ A ∩ X' i := by
        ext x
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_inter]
        constructor
        · intro hx
          obtain ⟨i, _, hxi⟩ := Finset.mem_biUnion.mp (hA hx)
          exact ⟨i, hx, hxi⟩
        · rintro ⟨_, hx, _⟩; exact hx
      conv_lhs => rw [hA_eq]
      exact Finset.card_biUnion fun i _ j _ hij ↦
        (hX'_disj_pair hij).mono Finset.inter_subset_right Finset.inter_subset_right
    calc ∏ i : Fin r, ((μi i).toOuterMeasure {S | A ∩ X' i ⊆ S}).toReal
        ≤ ∏ i : Fin r, (1 / (ρ : ℝ)) ^ (A ∩ X' i).card := by
          gcongr with i _
          exact hμ_neg i (A ∩ X' i) Finset.inter_subset_right
      _ = (1 / (ρ : ℝ)) ^ (∑ i : Fin r, (A ∩ X' i).card) := by
          rw [Finset.prod_pow_eq_pow_sum]
      _ = (1 / (ρ : ℝ)) ^ A.card := by rw [← hcard_sum]
  have hν_marg : ∀ v ∈ V'', (ν.toOuterMeasure {Stilde | v ∈ Stilde}).toReal = 1 / (ρ : ℝ) := by
    intro v hv
    obtain ⟨i₀, _, hvi₀⟩ := Finset.mem_biUnion.mp hv
    have heq_set :
        {Stilde : Finset α | v ∈ Stilde} = {Stilde : Finset α | ({v} : Finset α) ⊆ Stilde} := by
      ext Stilde; simp
    rw [heq_set, toOuterMeasure_prodUnionPMF_subset r X' μi hX'_disj_pair
      (fun i S hS ↦ (hμ_supp i S hS).1) {v} (Finset.singleton_subset_iff.mpr hv),
      ENNReal.toReal_prod]
    rw [Finset.prod_eq_single i₀]
    · have hinter : ({v} : Finset α) ∩ X' i₀ = {v} := by simp [hvi₀]
      rw [hinter]
      simpa using hμ_marg i₀ v hvi₀
    · intro j _ hji
      have hvnot : v ∉ X' j := Finset.disjoint_left.mp (hX'_disj_pair hji.symm) hvi₀
      have hinter : ({v} : Finset α) ∩ X' j = ∅ := by simp [hvnot]
      have huniv : {S : Finset α | (∅ : Finset α) ⊆ S} = Set.univ := by ext S; simp
      rw [hinter, huniv, pmf_toOuterMeasure_univ, ENNReal.toReal_one]
    · intro h; exact absurd (Finset.mem_univ i₀) h
  have hν_pair : ∀ v ∈ V'', ∀ v' ∈ V'', v ≠ v' →
      (ν.toOuterMeasure {Stilde | v ∈ Stilde ∧ v' ∈ Stilde}).toReal ≤ 1 / (ρ : ℝ) ^ 2 := by
    intro v hv v' hv' hne
    have heq_set :
        {Stilde : Finset α | v ∈ Stilde ∧ v' ∈ Stilde} =
          {Stilde : Finset α | ({v, v'} : Finset α) ⊆ Stilde} := by
      ext Stilde; simp [Finset.insert_subset_iff]
    rw [heq_set]
    have hsub : ({v, v'} : Finset α) ⊆ V'' :=
      Finset.insert_subset hv (Finset.singleton_subset_iff.mpr hv')
    have hcard : ({v, v'} : Finset α).card = 2 := Finset.card_pair hne
    have hle := hν_prob_subset {v, v'} hsub
    rw [hcard] at hle
    simpa [one_div, inv_pow] using hle
  -- Step 3: Deterministic replacement bound for every Stilde ∈ ν.support (`claim:replace-greater`).
  let Ω : Finset (Finset α) := V''.powerset
  have hΩ_supp : ∀ Stilde ∈ ν.support, Stilde ∈ Ω := fun Stilde hStilde ↦
    Finset.mem_powerset.mpr (hν_supp_sub Stilde hStilde)
  have hOout_decomp := claim_oOut_span_decomp hinv hO hOvs
  have hdet_replace : ∀ Stilde ∈ ν.support,
      coverageVal cover w Oout ≤ ∑ v ∈ Stilde, weightedDegree cover w v := by
    intro Stilde hStilde
    obtain ⟨f, hf, rfl⟩ := (prodUnionPMF_support_iff r μi Stilde).mp hStilde
    have hf_disj : Pairwise (Disjoint on f) := fun i j hij ↦
      (hX'_disj_pair hij).mono (hμ_supp i (f i) (hf i)).1 (hμ_supp j (f j) (hf j)).1
    have hdom : ∀ (i j : Fin r), j.1 ≤ i.1 →
        ∀ v ∈ oOutSlice M st.blocks Oout i, ∀ v' ∈ f j,
          weightedDegree cover w v ≤ weightedDegree cover w v' := fun i j hji v hv v' hv' ↦
      claim_x_greater hinv hOvs hji hv (hX'sub j ((hμ_supp j (f j) (hf j)).1 hv'))
    have hpref : ∀ i : Fin r,
        (∑ j ∈ Finset.univ.filter fun j : Fin r ↦ j.1 ≤ i.1,
          (oOutSlice M st.blocks Oout j).card) ≤
        ∑ j ∈ Finset.univ.filter fun j : Fin r ↦ j.1 ≤ i.1, (f j).card := by
      intro i
      have hcard_eq :
          (∑ j ∈ Finset.univ.filter fun j : Fin r ↦ j.1 ≤ i.1,
            (oOutSlice M st.blocks Oout j).card) =
          ((Finset.univ.filter fun j : Fin r ↦ j.1 ≤ i.1).biUnion
            (oOutSlice M st.blocks Oout)).card :=
        (Finset.card_biUnion fun a _ b _ hab ↦ hOout_decomp.2.2 hab).symm
      rw [hcard_eq]
      have hfk : ∑ j ∈ Finset.univ.filter fun j : Fin r ↦ j.1 ≤ i.1, (f j).card =
          ∑ j ∈ Finset.univ.filter fun j : Fin r ↦ j.1 ≤ i.1, k j :=
        Finset.sum_congr rfl fun j _ ↦ (hμ_supp j (f j) (hf j)).2.2
      rw [hfk]
      exact claim_ineg_k M (st := st) hO i
    calc coverageVal cover w Oout
        ≤ ∑ v ∈ Oout, weightedDegree cover w v := coverageVal_le_sum_weightedDegree cover hw Oout
      _ = ∑ v ∈ Finset.univ.biUnion (oOutSlice M st.blocks Oout), weightedDegree cover w v := by
          rw [← hOout_decomp.2.1]
      _ ≤ ∑ v ∈ Finset.univ.biUnion f, weightedDegree cover w v :=
          sum_le_sum_of_replace_greater (weightedDegree_nonneg cover hw)
            (oOutSlice M st.blocks Oout) f hOout_decomp.2.2 hf_disj hdom hpref
  -- Step 4: Expectation bounds (lines 482-523 of main.tex).
  have hsum_one : ∑ Stilde ∈ Ω, (ν Stilde).toReal = 1 := pmf_sum_toReal_eq_one hΩ_supp
  -- 4a: E[∑_{v ∈ Stilde} deg_w(v)] = (1 / ρ) * ∑_{v ∈ V''} deg_w(v) and ≥ f(O^{out}).
  have hE_deg_eq :
      ∑ Stilde ∈ Ω, (ν Stilde).toReal * (∑ v ∈ Stilde, weightedDegree cover w v) =
        (1 / (ρ : ℝ)) * ∑ v ∈ V'', weightedDegree cover w v := by
    have hswap :
        ∑ Stilde ∈ Ω, (ν Stilde).toReal * (∑ v ∈ Stilde, weightedDegree cover w v) =
          ∑ v ∈ V'',
            weightedDegree cover w v * (ν.toOuterMeasure {Stilde | v ∈ Stilde}).toReal := by
      have h1 : ∀ Stilde ∈ Ω,
          (ν Stilde).toReal * (∑ v ∈ Stilde, weightedDegree cover w v) =
            ∑ v ∈ V'', if v ∈ Stilde then (ν Stilde).toReal * weightedDegree cover w v else 0 := by
        intro Stilde hStilde
        rw [Finset.mul_sum, ← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext v
        simp only [Finset.mem_filter]
        exact ⟨fun hv ↦ ⟨Finset.mem_powerset.mp hStilde hv, hv⟩, fun h ↦ h.2⟩
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [pmf_toOuterMeasure_toReal_eq_sum hΩ_supp (fun Stilde ↦ v ∈ Stilde), Finset.mul_sum]
      refine Finset.sum_congr rfl fun Stilde _ ↦ ?_
      split_ifs <;> ring
    rw [hswap, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    rw [hν_marg v hv, mul_comm]
  have hE_deg_ge :
      coverageVal cover w Oout ≤
        ∑ Stilde ∈ Ω, (ν Stilde).toReal * (∑ v ∈ Stilde, weightedDegree cover w v) := by
    calc coverageVal cover w Oout
        = ∑ Stilde ∈ Ω, (ν Stilde).toReal * coverageVal cover w Oout := by
          rw [← Finset.sum_mul, hsum_one, one_mul]
      _ ≤ ∑ Stilde ∈ Ω, (ν Stilde).toReal * (∑ v ∈ Stilde, weightedDegree cover w v) := by
          refine Finset.sum_le_sum fun Stilde _ ↦ ?_
          by_cases hStilde : Stilde ∈ ν.support
          · exact mul_le_mul_of_nonneg_left (hdet_replace Stilde hStilde) ENNReal.toReal_nonneg
          · have h0 : ν Stilde = 0 := by simpa [PMF.mem_support_iff] using hStilde
            simp [h0]
  -- 4b: Bound on E[w(E(O^{in}, Stilde))] ≤ ((μ - 1) / ρ) * f(O^{in}) (lines 482-488).
  have hE_cross :
      ∑ Stilde ∈ Ω, (ν Stilde).toReal * (∑ u ∈ Oin.biUnion cover ∩ Stilde.biUnion cover, w u) ≤
        (((μ : ℝ) - 1) / (ρ : ℝ)) * coverageVal cover w Oin := by
    have hswap :
        ∑ Stilde ∈ Ω, (ν Stilde).toReal * (∑ u ∈ Oin.biUnion cover ∩ Stilde.biUnion cover, w u) =
          ∑ u ∈ Oin.biUnion cover,
            w u * (ν.toOuterMeasure {Stilde | u ∈ Stilde.biUnion cover}).toReal := by
      have h1 : ∀ Stilde ∈ Ω,
          (ν Stilde).toReal * (∑ u ∈ Oin.biUnion cover ∩ Stilde.biUnion cover, w u) =
            ∑ u ∈ Oin.biUnion cover,
              if u ∈ Stilde.biUnion cover then (ν Stilde).toReal * w u else 0 := by
        intro Stilde _
        rw [Finset.mul_sum, ← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext u
        simp only [Finset.mem_inter, Finset.mem_filter]
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [pmf_toOuterMeasure_toReal_eq_sum hΩ_supp (fun Stilde ↦ u ∈ Stilde.biUnion cover),
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun Stilde _ ↦ ?_
      split_ifs <;> ring
    rw [hswap, coverageVal_eq_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun u hu ↦ ?_
    have hsub_ev : {Stilde : Finset α | u ∈ Stilde.biUnion cover} ∩ ν.support ⊆
        ⋃ v' ∈ V''.filter fun v' ↦ u ∈ cover v', {Stilde : Finset α | v' ∈ Stilde} := by
      intro Stilde ⟨huStilde, hStilde⟩
      obtain ⟨v', hv'Stilde, huv'⟩ := Finset.mem_biUnion.mp huStilde
      exact Set.mem_biUnion
        (Finset.mem_filter.mpr ⟨hν_supp_sub Stilde hStilde hv'Stilde, huv'⟩) hv'Stilde
    have hprob_le : (ν.toOuterMeasure {Stilde | u ∈ Stilde.biUnion cover}).toReal ≤
        (((μ : ℝ) - 1) / (ρ : ℝ)) := by
      have hmeas_eq : ν.toOuterMeasure {Stilde | u ∈ Stilde.biUnion cover} =
          ν.toOuterMeasure ({Stilde | u ∈ Stilde.biUnion cover} ∩ ν.support) := by
        rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
        refine tsum_congr fun Stilde ↦ ?_
        by_cases hStilde : Stilde ∈ ν.support
        · simp [Set.indicator, hStilde]
        · have h0 : ν Stilde = 0 := by simpa [PMF.mem_support_iff] using hStilde
          simp [Set.indicator, h0]
      have hle1 : (ν.toOuterMeasure {Stilde | u ∈ Stilde.biUnion cover}).toReal ≤
          (ν.toOuterMeasure (⋃ v' ∈ V''.filter fun v' ↦ u ∈ cover v',
            {Stilde : Finset α | v' ∈ Stilde})).toReal := by
        rw [hmeas_eq]
        exact ENNReal.toReal_mono (pmf_toOuterMeasure_ne_top ν _)
          (ν.toOuterMeasure.mono hsub_ev)
      have hle2 := Cslib.Probability.PMF.toOuterMeasure_toReal_biUnion_finset_le ν
        (V''.filter fun v' ↦ u ∈ cover v') (fun v' ↦ {Stilde : Finset α | v' ∈ Stilde})
      have hsum_v : ∑ v' ∈ V''.filter fun v' ↦ u ∈ cover v',
            (ν.toOuterMeasure {Stilde | v' ∈ Stilde}).toReal =
          ((V''.filter fun v' ↦ u ∈ cover v').card : ℝ) * (1 / (ρ : ℝ)) := by
        calc ∑ v' ∈ V''.filter fun v' ↦ u ∈ cover v',
              (ν.toOuterMeasure {Stilde | v' ∈ Stilde}).toReal
            = ∑ _ ∈ V''.filter fun v' ↦ u ∈ cover v', (1 / (ρ : ℝ)) :=
              Finset.sum_congr rfl fun v' hv' ↦ hν_marg v' (Finset.mem_filter.mp hv').1
          _ = ((V''.filter fun v' ↦ u ∈ cover v').card : ℝ) * (1 / (ρ : ℝ)) := by simp
      have hcard_le : (V''.filter fun v' ↦ u ∈ cover v').card ≤ μ - 1 := by
        obtain ⟨v₀, hv₀Oin, huv₀⟩ := Finset.mem_biUnion.mp hu
        have hv₀not : v₀ ∉ V''.filter fun v' ↦ u ∈ cover v' := fun h ↦
          Finset.disjoint_right.mp hV''_disj_Oin hv₀Oin (Finset.mem_filter.mp h).1
        have hsubE : insert v₀ (V''.filter fun v' ↦ u ∈ cover v') ⊆
            M.ground_finite.toFinset.filter fun v' ↦ u ∈ cover v' := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact Finset.mem_filter.mpr ⟨M.ground_finite.mem_toFinset.mpr
              (hO.subset_ground (Finset.mem_coe.mpr (Finset.mem_inter.mp hv₀Oin).1)), huv₀⟩
          · obtain ⟨hxV'', hux⟩ := Finset.mem_filter.mp hx'
            obtain ⟨j, _, hxj⟩ := Finset.mem_biUnion.mp hxV''
            have hxE : x ∈ M.E :=
              hvsE' x (hinv.blocks_sub _ (List.getElem_mem j.2) x (hX'sub j hxj))
            exact Finset.mem_filter.mpr ⟨M.ground_finite.mem_toFinset.mpr hxE, hux⟩
        have h1 := Finset.card_le_card hsubE
        rw [Finset.card_insert_of_notMem hv₀not] at h1
        have h2 := (hasBoundedFrequency_iff _ _ _).mp hfreq u
        omega
      calc (ν.toOuterMeasure {Stilde | u ∈ Stilde.biUnion cover}).toReal
          ≤ ((V''.filter fun v' ↦ u ∈ cover v').card : ℝ) * (1 / (ρ : ℝ)) :=
            hle1.trans (hle2.trans_eq hsum_v)
        _ ≤ ((μ - 1 : ℕ) : ℝ) * (1 / (ρ : ℝ)) :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard_le) (by positivity)
        _ = ((μ : ℝ) - 1) / (ρ : ℝ) := by rw [hμ_cast]; ring
    calc w u * (ν.toOuterMeasure {Stilde | u ∈ Stilde.biUnion cover}).toReal
        ≤ w u * (((μ : ℝ) - 1) / (ρ : ℝ)) := mul_le_mul_of_nonneg_left hprob_le (hw u)
      _ = (((μ : ℝ) - 1) / (ρ : ℝ)) * w u := mul_comm _ _
  -- 4c: Bound on overlap penalty (lines 499-510).
  have hE_tilde :
      (1 - ((μ : ℝ) - 1) / (ρ : ℝ)) *
        (∑ Stilde ∈ Ω, (ν Stilde).toReal * (∑ v ∈ Stilde, weightedDegree cover w v)) ≤
      ∑ Stilde ∈ Ω, (ν Stilde).toReal * coverageVal cover w Stilde := by
    let pen : Finset α → ℝ := fun Stilde ↦
      ∑ v ∈ Stilde, ∑ u ∈ cover v,
        if 2 ≤ (Stilde.filter fun v' ↦ u ∈ cover v').card then w u else 0
    have hE_pen_le :
        ∑ Stilde ∈ Ω, (ν Stilde).toReal * pen Stilde ≤
          (((μ : ℝ) - 1) / (ρ : ℝ)) *
            (∑ Stilde ∈ Ω, (ν Stilde).toReal * (∑ v ∈ Stilde, weightedDegree cover w v)) := by
      have hswap :
          ∑ Stilde ∈ Ω, (ν Stilde).toReal * pen Stilde =
            ∑ v ∈ V'', ∑ u ∈ cover v,
              w u * (ν.toOuterMeasure
                {Stilde | v ∈ Stilde ∧ 2 ≤ (Stilde.filter fun v' ↦ u ∈ cover v').card}).toReal := by
        have h1 : ∀ Stilde ∈ Ω,
            (ν Stilde).toReal * pen Stilde =
              ∑ v ∈ V'', ∑ u ∈ cover v,
                if v ∈ Stilde ∧ 2 ≤ (Stilde.filter fun v' ↦ u ∈ cover v').card then
                  (ν Stilde).toReal * w u
                else 0 := by
          intro Stilde hStilde
          simp only [pen, Finset.mul_sum]
          rw [← Finset.sum_subset (Finset.mem_powerset.mp hStilde) (fun v _ hv ↦ by simp [hv])]
          refine Finset.sum_congr rfl fun v hv ↦ ?_
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          by_cases h2 : 2 ≤ (Stilde.filter fun v' ↦ u ∈ cover v').card <;> simp [hv, h2]
        rw [Finset.sum_congr rfl h1, Finset.sum_comm]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [pmf_toOuterMeasure_toReal_eq_sum hΩ_supp
            (fun Stilde ↦ v ∈ Stilde ∧ 2 ≤ (Stilde.filter fun v' ↦ u ∈ cover v').card),
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun Stilde _ ↦ ?_
        split_ifs <;> ring
      rw [hswap, hE_deg_eq]
      calc ∑ v ∈ V'', ∑ u ∈ cover v,
            w u * (ν.toOuterMeasure
              {Stilde | v ∈ Stilde ∧ 2 ≤ (Stilde.filter fun v' ↦ u ∈ cover v').card}).toReal
          ≤ ∑ v ∈ V'', ∑ u ∈ cover v, w u * (((μ : ℝ) - 1) / (ρ : ℝ) ^ 2) := by
            refine Finset.sum_le_sum fun v hv ↦ Finset.sum_le_sum fun u huv ↦ ?_
            refine mul_le_mul_of_nonneg_left ?_ (hw u)
            let Nv : Finset α := (V''.filter fun v' ↦ u ∈ cover v').erase v
            have hsub_ev :
                {Stilde : Finset α |
                  v ∈ Stilde ∧ 2 ≤ (Stilde.filter fun v' ↦ u ∈ cover v').card} ∩ ν.support ⊆
                ⋃ v' ∈ Nv, {Stilde : Finset α | v ∈ Stilde ∧ v' ∈ Stilde} := by
              intro Stilde ⟨⟨hvStilde, hcard2⟩, hStilde⟩
              have hv_in : v ∈ Stilde.filter fun v' ↦ u ∈ cover v' :=
                Finset.mem_filter.mpr ⟨hvStilde, huv⟩
              have hne : ((Stilde.filter fun v' ↦ u ∈ cover v').erase v).Nonempty := by
                rw [← Finset.card_pos, Finset.card_erase_of_mem hv_in]
                omega
              obtain ⟨v', hv'⟩ := hne
              obtain ⟨hv'ne, hv'f⟩ := Finset.mem_erase.mp hv'
              obtain ⟨hv'Stilde, huv'⟩ := Finset.mem_filter.mp hv'f
              have hv'Nv : v' ∈ Nv :=
                Finset.mem_erase.mpr
                  ⟨hv'ne, Finset.mem_filter.mpr ⟨hν_supp_sub Stilde hStilde hv'Stilde, huv'⟩⟩
              exact Set.mem_biUnion hv'Nv ⟨hvStilde, hv'Stilde⟩
            have hmeas_eq :
                ν.toOuterMeasure
                  {Stilde | v ∈ Stilde ∧ 2 ≤ (Stilde.filter fun v' ↦ u ∈ cover v').card} =
                ν.toOuterMeasure
                  ({Stilde | v ∈ Stilde ∧ 2 ≤ (Stilde.filter fun v' ↦ u ∈ cover v').card} ∩
                    ν.support) := by
              rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
              refine tsum_congr fun Stilde ↦ ?_
              by_cases hStilde : Stilde ∈ ν.support
              · simp [Set.indicator, hStilde]
              · have h0 : ν Stilde = 0 := by simpa [PMF.mem_support_iff] using hStilde
                simp [Set.indicator, h0]
            have hle1 :
                (ν.toOuterMeasure
                  {Stilde | v ∈ Stilde ∧ 2 ≤ (Stilde.filter fun v' ↦ u ∈ cover v').card}).toReal ≤
                (ν.toOuterMeasure
                  (⋃ v' ∈ Nv, {Stilde : Finset α | v ∈ Stilde ∧ v' ∈ Stilde})).toReal := by
              rw [hmeas_eq]
              exact ENNReal.toReal_mono (pmf_toOuterMeasure_ne_top ν _)
                (ν.toOuterMeasure.mono hsub_ev)
            have hle2 := Cslib.Probability.PMF.toOuterMeasure_toReal_biUnion_finset_le ν
              Nv (fun v' ↦ {Stilde : Finset α | v ∈ Stilde ∧ v' ∈ Stilde})
            have hsum_v' :
                ∑ v' ∈ Nv, (ν.toOuterMeasure {Stilde | v ∈ Stilde ∧ v' ∈ Stilde}).toReal ≤
                  (Nv.card : ℝ) * (1 / (ρ : ℝ) ^ 2) := by
              calc ∑ v' ∈ Nv, (ν.toOuterMeasure {Stilde | v ∈ Stilde ∧ v' ∈ Stilde}).toReal
                  ≤ ∑ _ ∈ Nv, (1 / (ρ : ℝ) ^ 2) :=
                    Finset.sum_le_sum fun v' hv' ↦
                      hν_pair v hv v' (Finset.mem_filter.mp (Finset.mem_erase.mp hv').2).1
                        (Finset.mem_erase.mp hv').1.symm
                _ = (Nv.card : ℝ) * (1 / (ρ : ℝ) ^ 2) := by simp
            have hNv_card : Nv.card ≤ μ - 1 := by
              have hv_in : v ∈ V''.filter fun v' ↦ u ∈ cover v' :=
                Finset.mem_filter.mpr ⟨hv, huv⟩
              have hsubE : V''.filter (fun v' ↦ u ∈ cover v') ⊆
                  M.ground_finite.toFinset.filter fun v' ↦ u ∈ cover v' := by
                intro x hx
                obtain ⟨hxV'', hux⟩ := Finset.mem_filter.mp hx
                obtain ⟨j, _, hxj⟩ := Finset.mem_biUnion.mp hxV''
                have hxE : x ∈ M.E :=
                  hvsE' x (hinv.blocks_sub _ (List.getElem_mem j.2) x (hX'sub j hxj))
                exact Finset.mem_filter.mpr ⟨M.ground_finite.mem_toFinset.mpr hxE, hux⟩
              have h1 := Finset.card_le_card hsubE
              have h2 := (hasBoundedFrequency_iff _ _ _).mp hfreq u
              rw [Finset.card_erase_of_mem hv_in]
              omega
            calc (ν.toOuterMeasure
                  {Stilde | v ∈ Stilde ∧ 2 ≤ (Stilde.filter fun v' ↦ u ∈ cover v').card}).toReal
                ≤ (Nv.card : ℝ) * (1 / (ρ : ℝ) ^ 2) := hle1.trans (hle2.trans hsum_v')
              _ ≤ ((μ - 1 : ℕ) : ℝ) * (1 / (ρ : ℝ) ^ 2) :=
                  mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hNv_card) (by positivity)
              _ = ((μ : ℝ) - 1) / (ρ : ℝ) ^ 2 := by rw [hμ_cast]; ring
        _ = (((μ : ℝ) - 1) / (ρ : ℝ)) *
              ((1 / (ρ : ℝ)) * ∑ v ∈ V'', weightedDegree cover w v) := by
            simp_rw [← Finset.sum_mul, ← weightedDegree_eq_sum]
            ring
    have hpt :
        ∑ Stilde ∈ Ω, (ν Stilde).toReal * ((∑ v ∈ Stilde, weightedDegree cover w v) - pen Stilde) ≤
          ∑ Stilde ∈ Ω, (ν Stilde).toReal * coverageVal cover w Stilde :=
      Finset.sum_le_sum fun Stilde _ ↦
        mul_le_mul_of_nonneg_left (coverageVal_ge_sum_deg_sub_overlap cover hw Stilde)
          ENNReal.toReal_nonneg
    have hsplit :
        ∑ Stilde ∈ Ω, (ν Stilde).toReal * ((∑ v ∈ Stilde, weightedDegree cover w v) - pen Stilde) =
          (∑ Stilde ∈ Ω, (ν Stilde).toReal * (∑ v ∈ Stilde, weightedDegree cover w v)) -
            (∑ Stilde ∈ Ω, (ν Stilde).toReal * pen Stilde) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun Stilde _ ↦ by ring
    linarith
  -- Step 5: Combine all expectations and apply the averaging principle (lines 519-524).
  have hO_sub : coverageVal cover w O ≤ coverageVal cover w Oin + coverageVal cover w Oout := by
    have hOeq : O = Oin ∪ Oout := by
      ext x
      simp only [Oin, Oout, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
      tauto
    conv_lhs => rw [hOeq]
    rw [coverageVal_union_eq]
    have hnonneg : 0 ≤ ∑ u ∈ Oin.biUnion cover ∩ Oout.biUnion cover, w u :=
      Finset.sum_nonneg fun u _ ↦ hw u
    linarith
  have hE_total :
      (1 - ((μ : ℝ) - 1) / (ρ : ℝ)) * coverageVal cover w O ≤
        ∑ Stilde ∈ Ω, (ν Stilde).toReal * coverageVal cover w (Oin ∪ Stilde) := by
    have hE_split :
        ∑ Stilde ∈ Ω, (ν Stilde).toReal * coverageVal cover w (Oin ∪ Stilde) =
          coverageVal cover w Oin +
            (∑ Stilde ∈ Ω, (ν Stilde).toReal * coverageVal cover w Stilde) -
            (∑ Stilde ∈ Ω,
              (ν Stilde).toReal * (∑ u ∈ Oin.biUnion cover ∩ Stilde.biUnion cover, w u)) := by
      simp_rw [coverageVal_union_eq]
      have hconst :
          ∑ Stilde ∈ Ω, (ν Stilde).toReal * coverageVal cover w Oin = coverageVal cover w Oin := by
        rw [← Finset.sum_mul, hsum_one, one_mul]
      conv_rhs => rw [← hconst]
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun Stilde _ ↦ by ring
    rw [hE_split]
    have h1 : (1 - ((μ : ℝ) - 1) / (ρ : ℝ)) * coverageVal cover w Oout ≤
        ∑ Stilde ∈ Ω, (ν Stilde).toReal * coverageVal cover w Stilde :=
      (mul_le_mul_of_nonneg_left hE_deg_ge hratio.le).trans hE_tilde
    have h2 : (1 - ((μ : ℝ) - 1) / (ρ : ℝ)) * coverageVal cover w O ≤
        (1 - ((μ : ℝ) - 1) / (ρ : ℝ)) * (coverageVal cover w Oin + coverageVal cover w Oout) :=
      mul_le_mul_of_nonneg_left hO_sub hratio.le
    linarith
  obtain ⟨Stilde, hStildesupp, hStildege⟩ := pmf_exists_ge_expectation hΩ_supp hE_total
  refine ⟨Oin ∪ Stilde,
    by rw [algo1Kernel_eq_total]
       exact Finset.union_subset Finset.inter_subset_right
         ((hν_supp_sub Stilde hStildesupp).trans hV''_sub_V'),
    hν_supp_indep Stilde hStildesupp, hStildege⟩

/-- **Theorem (`thm:ratio-union`, `main.tex:177-179`, `main.tex:566-570`)**: let `M` be a finite
matroid, let `f` be a nonnegative weighted coverage function of frequency bounded by `μ` on `M.E`,
and let `V'` be any maximum-weight independent set in `ρM` (`ρ > 0`) with respect to the singleton
weights `f({v})`. Then `V'` contains a `(1 - (μ - 1) / ρ)`-approximate solution of the
matroid-constrained maximum coverage problem. -/
theorem maxWeightIndep_union_contains_approx [DecidableEq U]
    (M : Matroid α) [M.Finite] (cover : α → Finset U) {w : U → ℝ} (hw : ∀ u, 0 ≤ w u)
    {μ ρ : ℕ} (hρ : 0 < ρ)
    (hfreq : HasBoundedFrequency M.ground_finite.toFinset cover μ)
    {V' : Finset α}
    (hV' : IsMaxWeightIndep (matroidUnionPow M ρ) (weightedDegree cover w) V') :
    ∃ S ⊆ V', IsApproxCoverageSol M cover w (1 - ((μ : ℝ) - 1) / (ρ : ℝ)) S := by
  classical
  -- Step 1: Extend V' to a basis B of ρM; every added element has weighted degree 0.
  obtain ⟨hV'ind, hV'max⟩ := isMaxWeightIndep_iff.mp hV'
  obtain ⟨Bset, hBbase, hV'subB⟩ := hV'ind.exists_isBase_superset
  let B : Finset α := hBbase.finite.toFinset
  have hB_coe : (B : Set α) = Bset := hBbase.finite.coe_toFinset
  have hB_base : (matroidUnionPow M ρ).IsBase (B : Set α) := hB_coe ▸ hBbase
  have hV'sub : V' ⊆ B := Finset.coe_subset.mp (hB_coe ▸ hV'subB)
  have hB_sum_le : ∑ v ∈ B, weightedDegree cover w v ≤ ∑ v ∈ V', weightedDegree cover w v :=
    hV'max B hB_base.indep
  have hdiff_zero : ∀ v ∈ B \ V', weightedDegree cover w v = 0 := by
    have hsplit := Finset.sum_sdiff hV'sub (f := weightedDegree cover w)
    have hsum_diff : ∑ v ∈ B \ V', weightedDegree cover w v = 0 := by
      have hge0 : 0 ≤ ∑ v ∈ B \ V', weightedDegree cover w v :=
        Finset.sum_nonneg fun v _ ↦ weightedDegree_nonneg cover hw v
      linarith
    exact fun v hv ↦ (Finset.sum_eq_zero_iff_of_nonneg
      fun x _ ↦ weightedDegree_nonneg cover hw x).mp hsum_diff v hv
  have hB_max : ∀ I : Finset α, (matroidUnionPow M ρ).IsBase (I : Set α) →
      ∑ v ∈ I, weightedDegree cover w v ≤ ∑ v ∈ B, weightedDegree cover w v := fun I hI ↦
    (hV'max I hI.indep).trans (Finset.sum_le_sum_of_subset_of_nonneg hV'sub
      fun v _ _ ↦ weightedDegree_nonneg cover hw v)
  -- Step 2: Obtain a sorted enumeration vs of M.E such that Algorithm 1 builds B.
  obtain ⟨vs, hvsE, hnodup, hsorted, hgreedy_eq⟩ :=
    exists_sorted_list_greedySelect_eq_of_isBase (matroidUnionPow M ρ)
      (matroidUnionIndepBool_eq_true_iff M ρ) (weightedDegree cover w) hB_base hB_max
  rw [matroidUnionPow_ground] at hvsE
  have halgo1_eq : algo1Kernel M ρ vs = B := by
    rw [algo1Kernel_eq_algo2Kernel M hρ (fun x hx ↦ hvsE ▸ hx) hnodup,
      algo2Kernel_eq_greedySelect]
    exact hgreedy_eq
  -- Step 3: Pick an optimal independent set O_opt of M maximizing coverageVal cover w.
  let indepFinsets : Finset (Finset α) :=
    M.ground_finite.toFinset.powerset.filter fun I ↦ M.Indep (I : Set α)
  have hne : indepFinsets.Nonempty :=
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), by simp⟩⟩
  obtain ⟨Oopt, hOopt_mem, hOopt_max⟩ :=
    Finset.exists_max_image indepFinsets (coverageVal cover w) hne
  have hOopt_ind : M.Indep (Oopt : Set α) := (Finset.mem_filter.mp hOopt_mem).2
  -- Step 4: Apply Lemma 19 to B = algo1Kernel M ρ vs and Oopt.
  obtain ⟨S', hS'sub, hS'ind, hS'approx⟩ :=
    algo1Kernel_contains_approx M cover hw hρ hfreq hvsE hnodup hsorted hOopt_ind
  rw [halgo1_eq] at hS'sub
  -- Step 5: Drop zero-degree elements S' \ V' so S = S' ∩ V' ⊆ V' preserves coverage.
  let S : Finset α := S' ∩ V'
  have hS_cov : coverageVal cover w S = coverageVal cover w S' := by
    have hsub : S.biUnion cover ⊆ S'.biUnion cover :=
      Finset.biUnion_subset_biUnion_of_subset_left cover Finset.inter_subset_left
    have hdiff0 : ∑ u ∈ S'.biUnion cover \ S.biUnion cover, w u = 0 := by
      refine Finset.sum_eq_zero fun u hu ↦ ?_
      obtain ⟨huS', hunotS⟩ := Finset.mem_sdiff.mp hu
      obtain ⟨v, hvS', huv⟩ := Finset.mem_biUnion.mp huS'
      have hvnotV' : v ∉ V' := fun hvV' ↦
        hunotS (Finset.mem_biUnion.mpr ⟨v, Finset.mem_inter.mpr ⟨hvS', hvV'⟩, huv⟩)
      have hvdeg0 : weightedDegree cover w v = 0 :=
        hdiff_zero v (Finset.mem_sdiff.mpr ⟨hS'sub hvS', hvnotV'⟩)
      rw [weightedDegree_eq_sum] at hvdeg0
      exact (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦ hw x).mp hvdeg0 u huv
    have hadd := Finset.sum_sdiff hsub (f := w)
    rw [coverageVal_eq_sum, coverageVal_eq_sum]
    linarith
  refine ⟨S, Finset.inter_subset_right, isApproxCoverageSol_iff.mpr
    ⟨hS'ind.subset (Finset.coe_subset.mpr Finset.inter_subset_left), fun O hO ↦ ?_⟩⟩
  rw [hS_cov]
  have hO_mem : O ∈ indepFinsets := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr fun x hx ↦
      M.ground_finite.mem_toFinset.mpr (hO.subset_ground (Finset.mem_coe.mpr hx)), hO⟩
  have hO_le : coverageVal cover w O ≤ coverageVal cover w Oopt := hOopt_max O hO_mem
  by_cases hc : 1 - ((μ : ℝ) - 1) / (ρ : ℝ) ≤ 0
  · exact (mul_nonpos_of_nonpos_of_nonneg hc (coverageVal_nonneg cover hw O)).trans
      (coverageVal_nonneg cover hw S')
  · push Not at hc
    exact (mul_le_mul_of_nonneg_left hO_le hc.le).trans hS'approx

end Lemma19AndMainTheorem

end Papers.arxiv_2308_06520
