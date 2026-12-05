module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Batya Kenig, "Approximate Implication for
   Probabilistic Graphical Models", arXiv:2310.13942 (v1), https://arxiv.org/abs/2310.13942v1,
   DOI: https://doi.org/10.1613/jair.1.16467. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_13942.Defs

/-!
# Approximate Implication for Saturated CIs and Conditionals (`arXiv:2310.13942v1`, Sec. 4 & 7)

Formalization of the $\min\{|A|, |B|\}$-relaxation (and hence $\frac{n}{2}$-relaxation for disjoint
consequents) for exact implication from saturated conditional independence (CI) statements and
conditionals, together with the Geiger–Pearl / Beeri–Fagin–Howard / Gyssens–Niepert–Van Gucht
semi-graphoid completeness theorem for saturated CIs, under standard Lean axioms.

## Main declarations

- Reduction from conditionals to saturated CIs:
  `Papers.arxiv_2310_13942.condExpandCIs`, `Papers.arxiv_2310_13942.saturateCondSet`,
  `Papers.arxiv_2310_13942.ciEval_condExpand_eq_of_disjoint`,
  `Papers.arxiv_2310_13942.ciEval_condExpand_eq`,
  `Papers.arxiv_2310_13942.ciSetEval_condExpandCIs`,
  `Papers.arxiv_2310_13942.isSaturatedCI_of_mem_saturateCondSet`,
  `Papers.arxiv_2310_13942.ciSetEval_saturateCondSet_le`,
  `Papers.arxiv_2310_13942.ciSetEval_saturateCondSet_eq_zero_iff`,
  `Papers.arxiv_2310_13942.exactImplies_saturateCondSet_iff`.
- Singleton $1$-approximation over $\Gamma_n$ from exact implication over $\Delta_n$:
  `Papers.arxiv_2310_13942.singleton_saturated_exactImplies_iff_approxImpliesWith`.
- General $\min\{|A|, |B|\}$-relaxation over $\Delta_n$ and $\Gamma_n$:
  `Papers.arxiv_2310_13942.saturated_or_conditional_positive_exactImplies_iff`,
  `Papers.arxiv_2310_13942.saturated_or_conditional_exactImplies_iff`,
  `Papers.arxiv_2310_13942.saturated_or_conditional_exactImplies_positive_iff_polymatroid`,
  `Papers.arxiv_2310_13942.saturated_or_conditional_approxImpliesWith_half_card`,
  `Papers.arxiv_2310_13942.saturated_or_conditional_admitsRelaxation_half_card`.
- Semi-graphoid completeness for saturated CIs:
  `Papers.arxiv_2310_13942.exactImplies_positive_imp_semiGraphoidClosure_of_saturated`,
  `Papers.arxiv_2310_13942.exactImplies_polymatroid_iff_semiGraphoidClosure_of_saturated`,
  `Papers.arxiv_2310_13942.saturated_tfae_of_pairwiseDisjoint`.
- Non-vacuity and sharpness witness on `Fin 4`:
  `Papers.arxiv_2310_13942.exists_saturated_and_conditional_implication_witness`.

## Source correspondence

From Batya Kenig, *Approximate Implication for Probabilistic Graphical Models*
(`arXiv:2310.13942v1`):
- `Preliminaries.tex` (`\label{thm:saturatedPolymatroids}`, Section `\label{sec:MarkovNets}`):
  `exactImplies_positive_imp_semiGraphoidClosure_of_saturated`,
  `exactImplies_polymatroid_iff_semiGraphoidClosure_of_saturated`,
  `saturated_tfae_of_pairwiseDisjoint`.
- `FormalStatementOfResults.tex`:
  `saturated_or_conditional_exactImplies_iff`,
  `saturated_or_conditional_approxImpliesWith_half_card`,
  `saturated_or_conditional_admitsRelaxation_half_card`.
- `ApproximateImplicationSaturatedCIs.tex`:
  - `\label{eq:fromCondToSat}`: `condExpandCIs`, `saturateCondSet`,
    `ciEval_condExpand_eq_of_disjoint`, `ciEval_condExpand_eq`, `ciSetEval_condExpandCIs`,
    `isSaturatedCI_of_mem_saturateCondSet`, `ciSetEval_saturateCondSet_le`,
    `ciSetEval_saturateCondSet_eq_zero_iff`, `exactImplies_saturateCondSet_iff`.
  - `\label{lem:neqSaturated}`: `singleton_saturated_exactImplies_iff_approxImpliesWith`.
  - `\label{thm:newSaturated}`: `saturated_or_conditional_positive_exactImplies_iff`,
    `saturated_or_conditional_exactImplies_positive_iff_polymatroid`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators
open ProbabilityTheory

namespace Papers.arxiv_2310_13942

/-! ### Reduction from conditionals to saturated CIs -/

section CondReduction

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Expand a conditional CI triple `(Y, Y, X)` into two saturated CI triples
`(Y \ X, Finset.univ \ (Y ∪ X), X)` and `(Y \ X, Y \ X, Finset.univ \ (Y \ X))`, leaving
non-conditional triples unchanged as `{σ}`. -/
def condExpandCIs (σ : CITriple V) : Finset (CITriple V) :=
  if σ.1 = σ.2.1 then
    let Y' := σ.1 \ σ.2.2
    {(Y', Finset.univ \ (Y' ∪ σ.2.2), σ.2.2), (Y', Y', Finset.univ \ Y')}
  else {σ}

/-- Definitional unfolding of `condExpandCIs`. -/
lemma condExpandCIs_def (σ : CITriple V) :
    condExpandCIs σ =
      if σ.1 = σ.2.1 then
        let Y' := σ.1 \ σ.2.2
        {(Y', Finset.univ \ (Y' ∪ σ.2.2), σ.2.2), (Y', Y', Finset.univ \ Y')}
      else {σ} := rfl

/-- Evaluation of `condExpandCIs` on a conditional CI triple. -/
lemma condExpandCIs_of_isConditionalCI {σ : CITriple V} (hσ : IsConditionalCI σ) :
    condExpandCIs σ =
      let Y' := σ.1 \ σ.2.2
      {(Y', Finset.univ \ (Y' ∪ σ.2.2), σ.2.2), (Y', Y', Finset.univ \ Y')} := by
  rw [condExpandCIs_def]
  exact ite_eq_left_iff.mpr fun hne ↦ absurd hσ hne

/-- Evaluation of `condExpandCIs` on a conditional CI triple `(Y, Y, X)` with `Disjoint X Y`. -/
lemma condExpandCIs_of_isConditionalCI_of_disjoint {X Y : Finset V} (hXY : Disjoint X Y) :
    condExpandCIs (Y, Y, X) =
      {(Y, Finset.univ \ (Y ∪ X), X), (Y, Y, Finset.univ \ Y)} := by
  have hcond : IsConditionalCI (Y, Y, X) := rfl
  rw [condExpandCIs_of_isConditionalCI hcond]
  have hs : Y \ X = Y := Finset.sdiff_eq_self_iff_disjoint.mpr hXY.symm
  dsimp only
  rw [hs]

/-- Evaluation of `condExpandCIs` on a non-conditional CI triple. -/
lemma condExpandCIs_of_not_isConditionalCI {σ : CITriple V} (hσ : ¬ IsConditionalCI σ) :
    condExpandCIs σ = {σ} := by
  rw [condExpandCIs_def]
  exact ite_eq_right_iff.mpr fun heq ↦ absurd heq hσ

/-- Every triple in `condExpandCIs σ` is saturated whenever `σ` is saturated or conditional. -/
theorem isSaturatedCI_of_mem_condExpandCIs {σ τ : CITriple V}
    (hσ : IsSaturatedOrConditional σ) (hτ : τ ∈ condExpandCIs σ) :
    IsSaturatedCI τ := by
  by_cases hcond : IsConditionalCI σ
  · rw [condExpandCIs_of_isConditionalCI hcond, Finset.mem_insert, Finset.mem_singleton] at hτ
    rcases hτ with rfl | rfl
    · rw [isSaturatedCI_iff, ciVars_mk]
      ext x
      simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and, iff_true]
      tauto
    · rw [isSaturatedCI_iff, ciVars_mk]
      ext x
      simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and, iff_true]
      tauto
  · rw [condExpandCIs_of_not_isConditionalCI hcond, Finset.mem_singleton] at hτ
    subst hτ
    exact hσ.resolve_right hcond

/-- **Conditional-to-saturated identity for disjoint `(X, Y)`**: for any set function
`h : Finset V → ℝ` and disjoint `X, Y : Finset V`,
`I_h(Y; V \ (Y ∪ X) | X) + I_h(Y; Y | V \ Y) = I_h(Y; Y | X)`. -/
theorem ciEval_condExpand_eq_of_disjoint (h : Finset V → ℝ) {X Y : Finset V}
    (hXY : Disjoint X Y) :
    ciEval h (Y, Finset.univ \ (Y ∪ X), X) + ciEval h (Y, Y, Finset.univ \ Y) =
      ciEval h (Y, Y, X) := by
  have h1 : (Finset.univ \ (Y ∪ X)) ∪ X = Finset.univ \ Y := by
    ext v
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and]
    constructor
    · rintro (hvYX | hvX)
      · exact fun hvY ↦ hvYX (Or.inl hvY)
      · exact Finset.disjoint_left.mp hXY hvX
    · intro hvY
      by_cases hvX : v ∈ X
      · exact Or.inr hvX
      · exact Or.inl (fun h ↦ h.elim hvY hvX)
  have h2 : Y ∪ (Finset.univ \ (Y ∪ X)) ∪ X = Finset.univ := by
    ext v
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and, iff_true]
    tauto
  have h3 : Y ∪ (Finset.univ \ Y) = Finset.univ := by
    ext v
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and, iff_true]
    tauto
  rw [ciEval_apply, ciEval_apply, ciEval_apply]
  dsimp only
  rw [Finset.union_self, h1, h2, h3]
  ring

/-- **Unconditional conditional-to-saturated identity**: for any `h : Finset V → ℝ` and arbitrary
`X, Y : Finset V`, expanding along `Y \ X` yields
`I_h(Y \ X; V \ (Y ∪ X) | X) + I_h(Y \ X; Y \ X | V \ (Y \ X)) = I_h(Y; Y | X)`. -/
theorem ciEval_condExpand_eq (h : Finset V → ℝ) (X Y : Finset V) :
    ciEval h (Y \ X, Finset.univ \ (Y ∪ X), X) +
        ciEval h (Y \ X, Y \ X, Finset.univ \ (Y \ X)) =
      ciEval h (Y, Y, X) := by
  have hun : (Y \ X) ∪ X = Y ∪ X := Finset.sdiff_union_self_eq_union
  have hid := ciEval_condExpand_eq_of_disjoint h (Finset.sdiff_disjoint.symm : Disjoint X (Y \ X))
  rw [hun] at hid
  rw [hid, ciEval_sdiff_left, ciEval_sdiff_right]

/-- For every `h : Finset V → ℝ` and every CI triple `σ`, evaluating `h` on `condExpandCIs σ`
equals `ciEval h σ`. -/
theorem ciSetEval_condExpandCIs (h : Finset V → ℝ) (σ : CITriple V) :
    ciSetEval h (condExpandCIs σ) = ciEval h σ := by
  by_cases hcond : IsConditionalCI σ
  · rcases σ with ⟨Y, Y', X⟩
    change Y = Y' at hcond
    subst hcond
    have hc : IsConditionalCI (Y, Y, X) := rfl
    rw [condExpandCIs_of_isConditionalCI hc]
    dsimp only
    let t₁ : CITriple V := (Y \ X, Finset.univ \ ((Y \ X) ∪ X), X)
    let t₂ : CITriple V := (Y \ X, Y \ X, Finset.univ \ (Y \ X))
    have ht₁_eq : Finset.univ \ ((Y \ X) ∪ X) = Finset.univ \ (Y ∪ X) := by
      rw [Finset.sdiff_union_self_eq_union]
    by_cases heq : t₁ = t₂
    · have hYX : Y \ X = ∅ := by
        have hsnd : Finset.univ \ ((Y \ X) ∪ X) = Y \ X :=
          congrArg (fun t : CITriple V ↦ t.2.1) heq
        ext v
        simp only [Finset.notMem_empty, iff_false]
        intro hv
        have hmem := hsnd.symm.subset hv
        simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_univ, true_and] at hmem
        exact hmem (Or.inl (Finset.mem_sdiff.mp hv))
      have hp : ({t₁, t₂} : Finset (CITriple V)) = {t₁} := by
        rw [heq, Finset.pair_eq_singleton]
      rw [hp, ciSetEval_singleton]
      have hlhs : ciEval h t₁ = 0 := by
        dsimp only [t₁]; rw [hYX]; exact ciEval_empty_left h _ _
      have hrhs : ciEval h (Y, Y, X) = 0 := by
        rw [← ciEval_sdiff_left h Y Y X, hYX, ciEval_empty_left]
      exact hlhs.trans hrhs.symm
    · rw [ciSetEval_insert h (Finset.notMem_singleton.mpr heq), ciSetEval_singleton]
      dsimp only [t₁, t₂]
      rw [ht₁_eq]
      exact ciEval_condExpand_eq h X Y
  · rw [condExpandCIs_of_not_isConditionalCI hcond, ciSetEval_singleton]

/-- Saturated expansion of a finite set `S` of saturated or conditional CIs:
`saturateCondSet S = S.biUnion condExpandCIs`. -/
def saturateCondSet (S : Finset (CITriple V)) : Finset (CITriple V) :=
  S.biUnion condExpandCIs

/-- Definitional unfolding of `saturateCondSet`. -/
lemma saturateCondSet_def (S : Finset (CITriple V)) :
    saturateCondSet S = S.biUnion condExpandCIs := rfl

/-- Membership characterization for `saturateCondSet S`. -/
@[simp, grind =]
lemma mem_saturateCondSet_iff {S : Finset (CITriple V)} {τ : CITriple V} :
    τ ∈ saturateCondSet S ↔ ∃ σ ∈ S, τ ∈ condExpandCIs σ :=
  Finset.mem_biUnion

/-- Saturated expansion of the empty CI set is empty. -/
@[simp, grind =]
lemma saturateCondSet_empty :
    saturateCondSet (∅ : Finset (CITriple V)) = ∅ :=
  Finset.biUnion_empty

/-- Saturated expansion of a singleton CI set `{σ}` equals `condExpandCIs σ`. -/
@[simp, grind =]
lemma saturateCondSet_singleton (σ : CITriple V) :
    saturateCondSet {σ} = condExpandCIs σ :=
  Finset.singleton_biUnion

/-- Every triple in `saturateCondSet S` is saturated whenever every triple in `S` is saturated
or conditional. -/
theorem isSaturatedCI_of_mem_saturateCondSet {S : Finset (CITriple V)}
    (hS : ∀ σ ∈ S, IsSaturatedOrConditional σ) {τ : CITriple V}
    (hτ : τ ∈ saturateCondSet S) : IsSaturatedCI τ := by
  obtain ⟨σ, hσ, hτσ⟩ := mem_saturateCondSet_iff.mp hτ
  exact isSaturatedCI_of_mem_condExpandCIs (hS σ hσ) hτσ

/-- For any polymatroid `h ∈ polymatroidCone V`, `ciSetEval h (saturateCondSet S) ≤ ciSetEval h S`.
-/
theorem ciSetEval_saturateCondSet_le {h : Finset V → ℝ} (hh : h ∈ polymatroidCone V)
    (S : Finset (CITriple V)) :
    ciSetEval h (saturateCondSet S) ≤ ciSetEval h S := by
  classical
  have hsub : ciSetEval h (saturateCondSet S) ≤ ∑ σ ∈ S, ciSetEval h (condExpandCIs σ) := by
    rw [ciSetEval_def, saturateCondSet_def]
    induction S using Finset.induction_on with
    | empty => simp
    | @insert σ S' hσ ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert hσ]
      have hu : ∑ τ ∈ condExpandCIs σ ∪ S'.biUnion condExpandCIs, ciEval h τ ≤
          (∑ τ ∈ condExpandCIs σ, ciEval h τ) +
            ∑ τ ∈ S'.biUnion condExpandCIs, ciEval h τ := by
        rw [← Finset.sum_union_inter]
        have hnn : 0 ≤ ∑ τ ∈ condExpandCIs σ ∩ S'.biUnion condExpandCIs, ciEval h τ :=
          Finset.sum_nonneg fun τ _ ↦ ciEval_nonneg hh τ
        linarith
      have hσ_eq : ciSetEval h (condExpandCIs σ) = ∑ τ ∈ condExpandCIs σ, ciEval h τ := rfl
      rw [hσ_eq]
      linarith
  refine hsub.trans_eq ?_
  rw [ciSetEval_def]
  exact Finset.sum_congr rfl fun σ _ ↦ ciSetEval_condExpandCIs h σ

/-- For any polymatroid `h ∈ polymatroidCone V`, `ciSetEval h (saturateCondSet S) = 0` if and
only if `ciSetEval h S = 0`. -/
theorem ciSetEval_saturateCondSet_eq_zero_iff {h : Finset V → ℝ} (hh : h ∈ polymatroidCone V)
    (S : Finset (CITriple V)) :
    ciSetEval h (saturateCondSet S) = 0 ↔ ciSetEval h S = 0 := by
  constructor
  · intro hzero
    rw [ciSetEval_eq_zero_iff hh (saturateCondSet S)] at hzero
    rw [ciSetEval_eq_zero_iff hh S]
    intro σ hσ
    rw [← ciSetEval_condExpandCIs h σ, ciSetEval_eq_zero_iff hh (condExpandCIs σ)]
    intro τ hτ
    exact hzero τ (mem_saturateCondSet_iff.mpr ⟨σ, hσ, hτ⟩)
  · intro hzero
    exact le_antisymm ((ciSetEval_saturateCondSet_le hh S).trans_eq hzero)
      (ciSetEval_nonneg hh (saturateCondSet S))

/-- Over any subcone `K ⊆ polymatroidCone V`, exact implication from `saturateCondSet S` is
equivalent to exact implication from `S`. -/
theorem exactImplies_saturateCondSet_iff {K : Set (Finset V → ℝ)}
    (hK : K ⊆ polymatroidCone V) (S : Finset (CITriple V)) (τ : CITriple V) :
    ExactImplies K (saturateCondSet S) τ ↔ ExactImplies K S τ := by
  constructor <;> intro himp h hh hS
  · exact himp h hh ((ciSetEval_saturateCondSet_eq_zero_iff (hK hh) S).mpr hS)
  · exact himp h hh ((ciSetEval_saturateCondSet_eq_zero_iff (hK hh) S).mp hS)

end CondReduction

/-! ### Private Section 6 bridges and semi-graphoid helpers -/

section PrivateHelpers

variable {V : Type*}

private lemma exactImplies_positivePolymatroidCone_iff'
    [Fintype V] [DecidableEq V] (S : Finset (CITriple V)) (τ : CITriple V) :
    ExactImplies (positivePolymatroidCone V) S τ ↔ ciIMeasureSet τ ⊆ ciSetIMeasureSet S := by
  refine ⟨fun himp A hAτ ↦ ?_, fun hsub h hh hS ↦ ?_⟩
  · by_contra hAS
    let w : Finset V → ℝ := fun B ↦ if B = A then 1 else 0
    let h : Finset V → ℝ := InformationTheory.polymatroidOfAtoms w
    have hh : h ∈ positivePolymatroidCone V :=
      polymatroidOfAtoms_mem_positivePolymatroidCone fun _ _ ↦ by
        dsimp only [w]; split_ifs <;> norm_num
    have hS0 : ciSetEval h S = 0 := by
      rw [ciSetEval_eq_zero_iff_forall_mem_ciSetIMeasureSet hh S]
      intro B hBS
      have hBA : B ≠ A := fun heq ↦ hAS (heq ▸ hBS)
      rw [InformationTheory.iMeasureAtom_polymatroidOfAtoms w
        (nonempty_of_mem_ciSetIMeasureSet hBS)]
      dsimp only [w]
      exact ite_eq_right_iff.mpr fun heq ↦ absurd heq hBA
    have hτ1 : ciEval h τ = 1 := by
      rw [ciEval_polymatroidOfAtoms, Finset.sum_eq_single A]
      · dsimp only [w]; exact ite_eq_left_iff.mpr fun hne ↦ absurd rfl hne
      · intro B _ hBA; dsimp only [w]; exact ite_eq_right_iff.mpr fun heq ↦ absurd heq hBA
      · intro hnot; exact absurd hAτ hnot
    have hτ0 : ciEval h τ = 0 := himp h hh hS0
    linarith
  · rw [ciEval_eq_sum_iMeasureAtom hh.map_empty τ]
    have hzero := (ciSetEval_eq_zero_iff_forall_mem_ciSetIMeasureSet hh S).mp hS
    exact Finset.sum_eq_zero fun A hA ↦ hzero A (hsub hA)

private lemma exactImplies_erase_of_disjoint_ciIMeasureSet'
    [Fintype V] [DecidableEq V] {S : Finset (CITriple V)} {τ σ : CITriple V}
    (himp : ExactImplies (positivePolymatroidCone V) S τ)
    (hdisj : Disjoint (ciIMeasureSet σ) (ciIMeasureSet τ)) :
    ExactImplies (positivePolymatroidCone V) (S.erase σ) τ := by
  rw [exactImplies_positivePolymatroidCone_iff'] at himp ⊢
  intro A hAτ
  obtain ⟨ρ, hρS, hAρ⟩ := mem_ciSetIMeasureSet_iff.mp (himp hAτ)
  have hρσ : ρ ≠ σ := fun heq ↦ Finset.disjoint_left.mp hdisj (heq ▸ hAρ) hAτ
  exact mem_ciSetIMeasureSet_iff.mpr ⟨ρ, Finset.mem_erase.mpr ⟨hρσ, hρS⟩, hAρ⟩

private lemma exactImplies_erase_of_subset_cond'
    [Fintype V] [DecidableEq V] {S : Finset (CITriple V)} {τ σ : CITriple V}
    (himp : ExactImplies (positivePolymatroidCone V) S τ)
    (hsub : τ.1 ⊆ σ.2.2 ∨ τ.2.1 ⊆ σ.2.2 ∨ σ.1 ⊆ τ.2.2 ∨ σ.2.1 ⊆ τ.2.2) :
    ExactImplies (positivePolymatroidCone V) (S.erase σ) τ := by
  refine exactImplies_erase_of_disjoint_ciIMeasureSet' himp ?_
  rw [Finset.disjoint_left]
  intro A hAσ hAτ
  rw [mem_ciIMeasureSet_iff] at hAσ hAτ
  rcases hsub with h1 | h2 | h3 | h4
  · obtain ⟨x, hx⟩ := hAτ.1
    rw [Finset.mem_inter] at hx
    exact Finset.disjoint_left.mp hAσ.2.2 hx.1 (h1 hx.2)
  · obtain ⟨x, hx⟩ := hAτ.2.1
    rw [Finset.mem_inter] at hx
    exact Finset.disjoint_left.mp hAσ.2.2 hx.1 (h2 hx.2)
  · obtain ⟨x, hx⟩ := hAσ.1
    rw [Finset.mem_inter] at hx
    exact Finset.disjoint_left.mp hAτ.2.2 hx.1 (h3 hx.2)
  · obtain ⟨x, hx⟩ := hAσ.2.1
    rw [Finset.mem_inter] at hx
    exact Finset.disjoint_left.mp hAτ.2.2 hx.1 (h4 hx.2)

private lemma exists_mem_not_subset_cond_of_exactImplies'
    [Fintype V] [DecidableEq V] {S : Finset (CITriple V)} {τ : CITriple V}
    (himp : ExactImplies (positivePolymatroidCone V) S τ)
    (h1 : ¬ τ.1 ⊆ τ.2.2) (h2 : ¬ τ.2.1 ⊆ τ.2.2) :
    ∃ σ ∈ S, ¬ σ.1 ⊆ τ.2.2 ∧ ¬ σ.2.1 ⊆ τ.2.2 ∧ σ.2.2 ⊆ τ.2.2 := by
  rw [exactImplies_positivePolymatroidCone_iff'] at himp
  let t : Finset V := Finset.univ \ τ.2.2
  have ht_mem : t ∈ ciIMeasureSet τ := by
    rw [mem_ciIMeasureSet_iff]
    obtain ⟨a, ha1, haZ⟩ := Finset.not_subset.mp h1
    obtain ⟨b, hb2, hbZ⟩ := Finset.not_subset.mp h2
    refine ⟨⟨a, Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, haZ⟩, ha1⟩⟩,
      ⟨b, Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ b, hbZ⟩, hb2⟩⟩, ?_⟩
    exact Finset.sdiff_disjoint
  obtain ⟨σ, hσS, htσ⟩ := mem_ciSetIMeasureSet_iff.mp (himp ht_mem)
  rw [mem_ciIMeasureSet_iff] at htσ
  refine ⟨σ, hσS, ?_, ?_, ?_⟩
  · intro hsub1
    obtain ⟨x, hx⟩ := htσ.1
    rw [Finset.mem_inter] at hx
    exact (Finset.mem_sdiff.mp hx.1).2 (hsub1 hx.2)
  · intro hsub2
    obtain ⟨x, hx⟩ := htσ.2.1
    rw [Finset.mem_inter] at hx
    exact (Finset.mem_sdiff.mp hx.1).2 (hsub2 hx.2)
  · intro z hz
    by_contra hzZ
    have hzt : z ∈ t := Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, hzZ⟩
    exact Finset.disjoint_left.mp htσ.2.2 hzt hz

private lemma ciSetEval_insert_le [DecidableEq V] {h : Finset V → ℝ}
    (hh : h ∈ polymatroidCone V) (τ : CITriple V) (T : Finset (CITriple V)) :
    ciSetEval h (insert τ T) ≤ ciEval h τ + ciSetEval h T := by
  by_cases hτ : τ ∈ T
  · rw [Finset.insert_eq_of_mem hτ]
    linarith [ciEval_nonneg hh τ]
  · rw [ciSetEval_insert h hτ]

private lemma card_sdiff_lt_of_nonempty_disjoint_notMem [Fintype V] [DecidableEq V]
    {T C : Finset V} {a : V} (hTne : T.Nonempty) (hTC : Disjoint T C) (ha : a ∉ T ∪ C) :
    Fintype.card V - (T ∪ C).card < Fintype.card V - C.card := by
  have hss : C ⊂ T ∪ C := Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_union_right, fun h ↦ by
    obtain ⟨t, ht⟩ := hTne
    exact Finset.disjoint_left.mp hTC ht (h ▸ Finset.mem_union_left C ht)⟩
  have hlt1 : C.card < (T ∪ C).card := Finset.card_lt_card hss
  have hle : (insert a (T ∪ C)).card ≤ Fintype.card V := Finset.card_le_univ _
  rw [Finset.card_insert_of_notMem ha] at hle
  omega

private lemma ciIMeasureSet_swap [Fintype V] [DecidableEq V] (X Y Z : Finset V) :
    ciIMeasureSet (Y, X, Z) = ciIMeasureSet (X, Y, Z) := by
  ext A
  simp only [mem_ciIMeasureSet_iff]
  tauto

private lemma isSaturatedCI_swap [Fintype V] [DecidableEq V] {X Y Z : Finset V}
    (h : IsSaturatedCI (X, Y, Z)) : IsSaturatedCI (Y, X, Z) := by
  rw [isSaturatedCI_iff, ciVars_mk] at h ⊢
  rw [Finset.union_comm Y X]
  exact h

private lemma exactImplies_of_add_nonneg [DecidableEq V]
    {K : Set (Finset V → ℝ)} (hK : K ⊆ polymatroidCone V)
    {S : Finset (CITriple V)} {τ τ₁ τ₂ : CITriple V}
    (himp : ExactImplies K S τ)
    (heq : ∀ h ∈ K, ciEval h τ = ciEval h τ₁ + ciEval h τ₂) :
    ExactImplies K S τ₁ ∧ ExactImplies K S τ₂ := by
  refine ⟨fun h hh hS ↦ ?_, fun h hh hS ↦ ?_⟩
  · have hsum := (heq h hh).symm.trans (himp h hh hS)
    linarith [ciEval_nonneg (hK hh) τ₁, ciEval_nonneg (hK hh) τ₂]
  · have hsum := (heq h hh).symm.trans (himp h hh hS)
    linarith [ciEval_nonneg (hK hh) τ₁, ciEval_nonneg (hK hh) τ₂]

private lemma semiGraphoidClosure_of_saturated_subset [Fintype V] [DecidableEq V]
    {S : Finset (CITriple V)} {σ : CITriple V} (hσ : σ ∈ S) (hsat : IsSaturatedCI σ)
    {A B C : Finset V} (hA : A ⊆ σ.1) (hB : B ⊆ σ.2.1) (hZ : σ.2.2 ⊆ C) :
    SemiGraphoidClosure S (A, B, C) := by
  rcases σ with ⟨X, Y, Z⟩
  dsimp only at hA hB hZ
  rw [isSaturatedCI_iff, ciVars_mk] at hsat
  let D₁ : Finset V := (C \ Z) ∩ Y
  let D₂ : Finset V := (C \ Z) \ Y
  have hD₁ : B ∪ D₁ ⊆ Y := Finset.union_subset hB Finset.inter_subset_right
  have hD₂ : A ∪ D₂ ⊆ X := by
    refine Finset.union_subset hA fun x hx ↦ ?_
    simp only [D₂, Finset.mem_sdiff] at hx
    have hmem : x ∈ X ∪ Y ∪ Z := hsat.symm ▸ Finset.mem_univ x
    simp only [Finset.mem_union] at hmem
    rcases hmem with (hxX | hxY) | hxZ
    · exact hxX
    · exact absurd hxY hx.2
    · exact absurd hxZ hx.1.2
  have hC_eq : (Z ∪ D₁) ∪ D₂ = C := by
    ext x
    simp only [D₁, D₂, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
    constructor
    · rintro ((hxZ | ⟨⟨hxC, _⟩, _⟩) | ⟨⟨hxC, _⟩, _⟩)
      · exact hZ hxZ
      · exact hxC
      · exact hxC
    · intro hxC
      by_cases hxZ : x ∈ Z
      · exact Or.inl (Or.inl hxZ)
      · by_cases hxY : x ∈ Y
        · exact Or.inl (Or.inr ⟨⟨hxC, hxZ⟩, hxY⟩)
        · exact Or.inr ⟨⟨hxC, hxZ⟩, hxY⟩
  have h1 : SemiGraphoidClosure S (X, B, Z ∪ D₁) :=
    .weak_union (SemiGraphoidClosure.mono_right hD₁ (.mem hσ))
  have h2 : SemiGraphoidClosure S (B, A, (Z ∪ D₁) ∪ D₂) :=
    .weak_union (SemiGraphoidClosure.mono_right hD₂ (.symm h1))
  rw [hC_eq] at h2
  exact .symm h2

private lemma exactImplies_swap_insert [Fintype V] [DecidableEq V]
    {S : Finset (CITriple V)} {a : V} {B C X Y Z : Finset V}
    (himp : ExactImplies (positivePolymatroidCone V) S ({a}, B, C)) :
    ExactImplies (positivePolymatroidCone V) (insert (Y, X, Z) (S.erase (X, Y, Z)))
      ({a}, B, C) := by
  rw [exactImplies_positivePolymatroidCone_iff'] at himp ⊢
  intro A hA
  obtain ⟨ρ, hρS, hAρ⟩ := mem_ciSetIMeasureSet_iff.mp (himp hA)
  by_cases hρeq : ρ = (X, Y, Z)
  · subst hρeq
    rw [← ciIMeasureSet_swap] at hAρ
    exact mem_ciSetIMeasureSet_iff.mpr ⟨(Y, X, Z), Finset.mem_insert_self _ _, hAρ⟩
  · exact mem_ciSetIMeasureSet_iff.mpr
      ⟨ρ, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hρeq, hρS⟩), hAρ⟩

private lemma case1_S₂_isSaturatedCI [Fintype V] [DecidableEq V]
    {S : Finset (CITriple V)} (hS : ∀ σ ∈ S, IsSaturatedCI σ)
    {X Y Z B C : Finset V} (hsat : X ∪ Y ∪ Z = Finset.univ) :
    let Y_B := Y ∩ B
    let Y_C := Y ∩ C
    let Y' := Y \ (Y_C ∪ Y_B)
    ∀ ρ ∈ insert (X, Y', Y_B ∪ Y_C ∪ Z) (S.erase (X, Y, Z)), IsSaturatedCI ρ := by
  intro Y_B Y_C Y' ρ hρ
  rcases Finset.mem_insert.mp hρ with rfl | hρ'
  · rw [isSaturatedCI_iff, ciVars_mk]
    have hY_part : Y' ∪ (Y_C ∪ Y_B) = Y :=
      Finset.sdiff_union_of_subset (Finset.union_subset Finset.inter_subset_left
        Finset.inter_subset_left)
    have hun : Y' ∪ (Y_B ∪ Y_C ∪ Z) = Y ∪ Z := by
      have h1 : Y' ∪ (Y_B ∪ Y_C ∪ Z) = (Y' ∪ (Y_C ∪ Y_B)) ∪ Z := by
        ext x; simp only [Finset.mem_union]; tauto
      rw [h1, hY_part]
    rw [Finset.union_assoc X Y' _, hun, ← Finset.union_assoc X Y Z, hsat]
  · exact hS ρ (Finset.mem_of_mem_erase hρ')

private lemma case1_exactImplies_S₂ [Fintype V] [DecidableEq V]
    {S : Finset (CITriple V)} {a : V} {B C X Y Z : Finset V}
    (himp : ExactImplies (positivePolymatroidCone V) S ({a}, B, C)) :
    let Y_B := Y ∩ B
    let Y_C := Y ∩ C
    let Y' := Y \ (Y_C ∪ Y_B)
    ExactImplies (positivePolymatroidCone V)
      (insert (X, Y', Y_B ∪ Y_C ∪ Z) (S.erase (X, Y, Z))) ({a}, B \ Y_B, Y_B ∪ C) := by
  intro Y_B Y_C Y'
  have hB_eq : Y_B ∪ (B \ Y_B) = B := Finset.union_sdiff_of_subset Finset.inter_subset_right
  have himp_B₂ : ExactImplies (positivePolymatroidCone V) S ({a}, B \ Y_B, Y_B ∪ C) := by
    refine (exactImplies_of_add_nonneg (positivePolymatroidCone_subset_polymatroidCone V)
      himp (τ₁ := ({a}, Y_B, C)) (τ₂ := ({a}, B \ Y_B, Y_B ∪ C)) fun h hh ↦ ?_).2
    rw [← ciEval_union_right, hB_eq]
  rw [exactImplies_positivePolymatroidCone_iff'] at himp_B₂ ⊢
  intro A hA
  obtain ⟨ρ, hρS, hAρ⟩ := mem_ciSetIMeasureSet_iff.mp (himp_B₂ hA)
  by_cases hρeq : ρ = (X, Y, Z)
  · subst hρeq
    rw [mem_ciIMeasureSet_iff] at hA hAρ
    have hAYB : Disjoint A Y_B := hA.2.2.mono_right Finset.subset_union_left
    have hAC : Disjoint A C := hA.2.2.mono_right Finset.subset_union_right
    have hAYC : Disjoint A Y_C := hAC.mono_right Finset.inter_subset_right
    have hAY' : (A ∩ Y').Nonempty := by
      obtain ⟨y, hy⟩ := hAρ.2.1
      rw [Finset.mem_inter] at hy
      refine ⟨y, Finset.mem_inter.mpr ⟨hy.1, Finset.mem_sdiff.mpr ⟨hy.2, fun hyu ↦ ?_⟩⟩⟩
      rcases Finset.mem_union.mp hyu with hyc | hyb
      · exact Finset.disjoint_left.mp hAYC hy.1 hyc
      · exact Finset.disjoint_left.mp hAYB hy.1 hyb
    have hAd : Disjoint A (Y_B ∪ Y_C ∪ Z) :=
      Finset.disjoint_union_right.mpr
        ⟨Finset.disjoint_union_right.mpr ⟨hAYB, hAYC⟩, hAρ.2.2⟩
    exact mem_ciSetIMeasureSet_iff.mpr ⟨(X, Y', Y_B ∪ Y_C ∪ Z), Finset.mem_insert_self _ _,
      mem_ciIMeasureSet_iff.mpr ⟨hAρ.1, hAY', hAd⟩⟩
  · exact mem_ciSetIMeasureSet_iff.mpr
      ⟨ρ, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hρeq, hρS⟩), hAρ⟩

private lemma case2_exactImplies_erase [Fintype V] [DecidableEq V]
    {S : Finset (CITriple V)} {a : V} {B C X Y Z : Finset V}
    (hσS : (X, Y, Z) ∈ S) (hsat : X ∪ Y ∪ Z = Finset.univ) (hBX : B ⊆ X) (hZC : Z ⊆ C)
    (himp : ExactImplies (positivePolymatroidCone V) S ({a}, B, C)) :
    ExactImplies (positivePolymatroidCone V) (S.erase (X, Y, Z)) ({a}, B, (Y \ C) ∪ C) := by
  let Y_sdiff : Finset V := Y \ C
  have himp_τ' : ExactImplies (positivePolymatroidCone V) S (insert a Y_sdiff, B, C) := by
    intro h hh hS0
    have hτ0 := himp h hh hS0
    have hσ0 := exactImplies_of_mem (positivePolymatroidCone_subset_polymatroidCone V) hσS h hh hS0
    have hmid_le : ciEval h (B, Y_sdiff, insert a C) ≤ ciEval h (X, Y, Z) := by
      refine ciEval_le_of_subset hh.isPolymatroidRank hBX Finset.sdiff_subset
        (hZC.trans (Finset.subset_insert a C)) ?_
      rw [hsat]; exact Finset.subset_univ _
    have hmid0 : ciEval h (Y_sdiff, B, insert a C) = 0 := by
      rw [ciEval_comm]
      exact le_antisymm (hmid_le.trans_eq hσ0)
        (ciEval_nonneg hh.isPolymatroidRank (B, Y_sdiff, insert a C))
    rw [ciEval_insert_left, hτ0, hmid0, add_zero]
  have himp_τ₂ : ExactImplies (positivePolymatroidCone V) S ({a}, B, Y_sdiff ∪ C) := by
    refine (exactImplies_of_add_nonneg (positivePolymatroidCone_subset_polymatroidCone V)
      himp_τ' (τ₁ := (B, Y_sdiff, C)) (τ₂ := ({a}, B, Y_sdiff ∪ C)) fun h hh ↦ ?_).2
    rw [← Finset.singleton_union, Finset.union_comm {a} Y_sdiff, ciEval_comm,
      ciEval_union_right, ciEval_comm h B {a} (Y_sdiff ∪ C)]
  have hY_sub : Y ⊆ Y_sdiff ∪ C := fun y hy ↦ by
    by_cases hyC : y ∈ C
    · exact Finset.mem_union_right _ hyC
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hy, hyC⟩)
  exact exactImplies_erase_of_subset_cond' himp_τ₂ (Or.inr (Or.inr (Or.inr hY_sub)))

end PrivateHelpers

/-! ### Singleton $1$-approximation and $\min\{|A|, |B|\}$-relaxation -/

section SaturatedTheorems

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma singleton_saturated_exactImplies_case1
    {S : Finset (CITriple V)} (hS : ∀ σ ∈ S, IsSaturatedCI σ)
    {a : V} {B C : Finset V}
    (ih : ∀ m < Fintype.card V - C.card, ∀ {S' : Finset (CITriple V)},
      (∀ σ ∈ S', IsSaturatedCI σ) → ∀ (a' : V) (B' C' : Finset V),
      Fintype.card V - C'.card = m → a' ∉ C' → B'.Nonempty → Disjoint B' C' →
      ExactImplies (positivePolymatroidCone V) S' ({a'}, B', C') →
      ApproxImpliesWith (polymatroidCone V) 1 S' ({a'}, B', C'))
    (haC : a ∉ C) (hBC : Disjoint B C)
    (himp : ExactImplies (positivePolymatroidCone V) S ({a}, B, C))
    {X Y Z : Finset V} (hσS : (X, Y, Z) ∈ S) (hsat : X ∪ Y ∪ Z = Finset.univ)
    (hZC : Z ⊆ C) (haX : a ∈ X) (hYB : (Y ∩ B).Nonempty) :
    ApproxImpliesWith (polymatroidCone V) 1 S ({a}, B, C) := by
  let Y_B : Finset V := Y ∩ B
  let Y_C : Finset V := Y ∩ C
  let Y' : Finset V := Y \ (Y_C ∪ Y_B)
  by_cases hBYB : B ⊆ Y_B
  · have hBY : B ⊆ Y := hBYB.trans Finset.inter_subset_left
    intro h hh
    rw [one_mul]
    refine (ciEval_le_of_subset hh (Finset.singleton_subset_iff.mpr haX) hBY hZC ?_).trans
      (ciEval_le_ciSetEval_of_mem hh hσS)
    rw [hsat]; exact Finset.subset_univ _
  · let B₂ : Finset V := B \ Y_B
    have hB₂ne : B₂.Nonempty := Finset.sdiff_nonempty.mpr hBYB
    have hB_eq : Y_B ∪ B₂ = B := Finset.union_sdiff_of_subset Finset.inter_subset_right
    by_cases haYB : a ∈ Y_B
    · intro h hh
      rw [one_mul, ← hB_eq, ciEval_union_right,
        ciEval_of_subset_left hh (Finset.singleton_subset_iff.mpr (Finset.mem_union_left C haYB)),
        add_zero]
      refine (ciEval_le_of_subset hh (Finset.singleton_subset_iff.mpr haX)
        Finset.inter_subset_left hZC ?_).trans (ciEval_le_ciSetEval_of_mem hh hσS)
      rw [hsat]; exact Finset.subset_univ _
    · let σ₁ : CITriple V := (X, Y_B, Y_C ∪ Z)
      let σ₂ : CITriple V := (X, Y', Y_B ∪ Y_C ∪ Z)
      let S₂ : Finset (CITriple V) := insert σ₂ (S.erase (X, Y, Z))
      have hS₂_sat : ∀ ρ ∈ S₂, IsSaturatedCI ρ := case1_S₂_isSaturatedCI hS hsat
      have himp_S₂ : ExactImplies (positivePolymatroidCone V) S₂ ({a}, B₂, Y_B ∪ C) :=
        case1_exactImplies_S₂ himp
      have hdisj_B₂ : Disjoint B₂ (Y_B ∪ C) :=
        Finset.disjoint_union_right.mpr
          ⟨Finset.sdiff_disjoint, hBC.mono_left Finset.sdiff_subset⟩
      have ha_cond : a ∉ Y_B ∪ C := Finset.notMem_union.mpr ⟨haYB, haC⟩
      have hlt := card_sdiff_lt_of_nonempty_disjoint_notMem hYB
        (hBC.mono_left Finset.inter_subset_right) ha_cond
      have hih := ih _ hlt hS₂_sat a B₂ (Y_B ∪ C) rfl ha_cond hB₂ne hdisj_B₂ himp_S₂
      have hY_part : Y' ∪ (Y_C ∪ Y_B) = Y :=
        Finset.sdiff_union_of_subset (Finset.union_subset Finset.inter_subset_left
          Finset.inter_subset_left)
      intro h hh
      rw [one_mul]
      have hτ₁_le : ciEval h ({a}, Y_B, C) ≤ ciEval h σ₁ := by
        refine ciEval_le_of_subset hh (Finset.singleton_subset_iff.mpr haX)
          Finset.Subset.rfl (Finset.union_subset Finset.inter_subset_right hZC) ?_
        intro c hc
        have hcU : c ∈ X ∪ Y ∪ Z := hsat.symm ▸ Finset.mem_univ c
        simp only [Finset.mem_union, Y_C] at hcU ⊢
        rcases hcU with (hcX | hcY) | hcZ
        · exact Or.inl (Or.inl hcX)
        · exact Or.inr (Or.inl (Finset.mem_inter.mpr ⟨hcY, hc⟩))
        · exact Or.inr (Or.inr hcZ)
      have hσ₁₂_le : ciEval h σ₁ + ciEval h σ₂ ≤ ciEval h (X, Y, Z) := by
        have hc1 : ciEval h σ₁ + ciEval h σ₂ = ciEval h (X, Y_B ∪ Y', Y_C ∪ Z) := by
          dsimp only [σ₁, σ₂]
          have hassoc : Y_B ∪ (Y_C ∪ Z) = Y_B ∪ Y_C ∪ Z := (Finset.union_assoc _ _ _).symm
          rw [← hassoc, ← ciEval_union_right]
        have hc2 : ciEval h (X, Y, Z) =
            ciEval h (X, Y_C, Z) + ciEval h (X, Y_B ∪ Y', Y_C ∪ Z) := by
          conv_lhs => rw [← hY_part, show Y' ∪ (Y_C ∪ Y_B) = Y_C ∪ (Y_B ∪ Y') by
            ext x; simp only [Finset.mem_union]; tauto]
          rw [ciEval_union_right]
        linarith [ciEval_nonneg hh (X, Y_C, Z)]
      have hτ₂_le := hih h hh
      rw [one_mul] at hτ₂_le
      have hS₂_le : ciSetEval h S₂ ≤ ciEval h σ₂ + ciSetEval h (S.erase (X, Y, Z)) :=
        ciSetEval_insert_le hh σ₂ (S.erase (X, Y, Z))
      have hS_split : ciEval h (X, Y, Z) + ciSetEval h (S.erase (X, Y, Z)) = ciSetEval h S :=
        Finset.add_sum_erase S (ciEval h) hσS
      rw [← hB_eq, ciEval_union_right]
      linarith

private lemma singleton_saturated_exactImplies_case2
    {S : Finset (CITriple V)} (hS : ∀ σ ∈ S, IsSaturatedCI σ)
    {a : V} {B C : Finset V}
    (ih : ∀ m < Fintype.card V - C.card, ∀ {S' : Finset (CITriple V)},
      (∀ σ ∈ S', IsSaturatedCI σ) → ∀ (a' : V) (B' C' : Finset V),
      Fintype.card V - C'.card = m → a' ∉ C' → B'.Nonempty → Disjoint B' C' →
      ExactImplies (positivePolymatroidCone V) S' ({a'}, B', C') →
      ApproxImpliesWith (polymatroidCone V) 1 S' ({a'}, B', C'))
    (haC : a ∉ C) (hBne : B.Nonempty) (hBC : Disjoint B C)
    (himp : ExactImplies (positivePolymatroidCone V) S ({a}, B, C))
    {X Y Z : Finset V} (hσS : (X, Y, Z) ∈ S) (hsat : X ∪ Y ∪ Z = Finset.univ)
    (hYZ : ¬ Y ⊆ C) (hZC : Z ⊆ C) (hYB : Y ∩ B = ∅) :
    ApproxImpliesWith (polymatroidCone V) 1 S ({a}, B, C) := by
  have hBX : B ⊆ X := fun b hb ↦ by
    have hbU : b ∈ X ∪ Y ∪ Z := hsat.symm ▸ Finset.mem_univ b
    rcases Finset.mem_union.mp hbU with hbXY | hbZ
    · rcases Finset.mem_union.mp hbXY with hbX | hbY
      · exact hbX
      · have hmem : b ∈ Y ∩ B := Finset.mem_inter.mpr ⟨hbY, hb⟩
        rw [hYB] at hmem
        exact absurd hmem (Finset.notMem_empty b)
    · exact absurd (hZC hbZ) (Finset.disjoint_left.mp hBC hb)
  by_cases haY : a ∈ Y
  · intro h hh
    rw [one_mul, ciEval_comm]
    refine (ciEval_le_of_subset hh hBX (Finset.singleton_subset_iff.mpr haY) hZC ?_).trans
      (ciEval_le_ciSetEval_of_mem hh hσS)
    rw [hsat]; exact Finset.subset_univ _
  · let Y_sdiff : Finset V := Y \ C
    have hY'_ne : Y_sdiff.Nonempty := Finset.sdiff_nonempty.mpr hYZ
    have hY'_disjC : Disjoint Y_sdiff C := Finset.sdiff_disjoint
    have hY'_disjB : Disjoint B Y_sdiff := Finset.disjoint_left.mpr fun b hbB hbY ↦ by
      have hmem : b ∈ Y ∩ B := Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hbY).1, hbB⟩
      rw [hYB] at hmem
      exact Finset.notMem_empty b hmem
    have ha_cond : a ∉ Y_sdiff ∪ C :=
      Finset.notMem_union.mpr ⟨fun h ↦ haY (Finset.mem_sdiff.mp h).1, haC⟩
    have himp_erase := case2_exactImplies_erase hσS hsat hBX hZC himp
    have hS_erase_sat : ∀ ρ ∈ S.erase (X, Y, Z), IsSaturatedCI ρ := fun ρ hρ ↦
      hS ρ (Finset.mem_of_mem_erase hρ)
    have hdisj_B : Disjoint B (Y_sdiff ∪ C) :=
      Finset.disjoint_union_right.mpr ⟨hY'_disjB, hBC⟩
    have hlt := card_sdiff_lt_of_nonempty_disjoint_notMem hY'_ne hY'_disjC ha_cond
    have hih := ih _ hlt hS_erase_sat a B (Y_sdiff ∪ C) rfl ha_cond hBne hdisj_B himp_erase
    intro h hh
    rw [one_mul]
    have hτ_le_τ' : ciEval h ({a}, B, C) ≤ ciEval h (insert a Y_sdiff, B, C) := by
      rw [ciEval_insert_left]
      linarith [ciEval_nonneg hh (Y_sdiff, B, insert a C)]
    have hτ'_eq : ciEval h (insert a Y_sdiff, B, C) =
        ciEval h (B, Y_sdiff, C) + ciEval h ({a}, B, Y_sdiff ∪ C) := by
      rw [← Finset.singleton_union, Finset.union_comm {a} Y_sdiff, ciEval_comm,
        ciEval_union_right, ciEval_comm h B {a} (Y_sdiff ∪ C)]
    have hτ₁_le : ciEval h (B, Y_sdiff, C) ≤ ciEval h (X, Y, Z) := by
      refine ciEval_le_of_subset hh hBX Finset.sdiff_subset hZC ?_
      rw [hsat]; exact Finset.subset_univ _
    have hτ₂_le := hih h hh
    rw [one_mul] at hτ₂_le
    have hS_split : ciEval h (X, Y, Z) + ciSetEval h (S.erase (X, Y, Z)) = ciSetEval h S :=
      Finset.add_sum_erase S (ciEval h) hσS
    linarith

private lemma singleton_saturated_exactImplies_aux :
    ∀ k : ℕ, ∀ {S : Finset (CITriple V)}, (∀ σ ∈ S, IsSaturatedCI σ) →
      ∀ (a : V) (B C : Finset V), Fintype.card V - C.card = k → a ∉ C → B.Nonempty →
      Disjoint B C → ExactImplies (positivePolymatroidCone V) S ({a}, B, C) →
      ApproxImpliesWith (polymatroidCone V) 1 S ({a}, B, C) := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro S hS a B C hk haC hBne hBC himp
    have ih' : ∀ m < Fintype.card V - C.card, ∀ {S' : Finset (CITriple V)},
        (∀ σ ∈ S', IsSaturatedCI σ) → ∀ (a' : V) (B' C' : Finset V),
        Fintype.card V - C'.card = m → a' ∉ C' → B'.Nonempty → Disjoint B' C' →
        ExactImplies (positivePolymatroidCone V) S' ({a'}, B', C') →
        ApproxImpliesWith (polymatroidCone V) 1 S' ({a'}, B', C') :=
      fun m hm ↦ ih m (hk ▸ hm)
    have h1 : ¬ ({a} : Finset V) ⊆ C := fun hsub ↦ haC (hsub (Finset.mem_singleton_self a))
    have h2 : ¬ B ⊆ C := fun hsub ↦ by
      obtain ⟨b, hb⟩ := hBne
      exact Finset.disjoint_left.mp hBC hb (hsub hb)
    obtain ⟨⟨X, Y, Z⟩, hσS, hXZ, hYZ, hZC⟩ :=
      exists_mem_not_subset_cond_of_exactImplies' himp h1 h2
    have hsat : X ∪ Y ∪ Z = Finset.univ := by
      have hs := hS (X, Y, Z) hσS
      rwa [isSaturatedCI_iff, ciVars_mk] at hs
    have haXY : a ∈ X ∨ a ∈ Y := by
      have haU : a ∈ X ∪ Y ∪ Z := hsat.symm ▸ Finset.mem_univ a
      rcases Finset.mem_union.mp haU with haXY | haZ
      · exact Finset.mem_union.mp haXY
      · exact absurd (hZC haZ) haC
    by_cases haX : a ∈ X
    · by_cases hYB : (Y ∩ B).Nonempty
      · exact singleton_saturated_exactImplies_case1 hS ih' haC hBC himp hσS hsat hZC haX hYB
      · rw [Finset.not_nonempty_iff_eq_empty] at hYB
        exact singleton_saturated_exactImplies_case2 hS ih' haC hBne hBC himp hσS hsat hYZ hZC hYB
    · have haY : a ∈ Y := haXY.resolve_left haX
      let S' : Finset (CITriple V) := insert (Y, X, Z) (S.erase (X, Y, Z))
      have hS'_sat : ∀ ρ ∈ S', IsSaturatedCI ρ := by
        intro ρ hρ
        rcases Finset.mem_insert.mp hρ with rfl | hρ'
        · exact isSaturatedCI_swap (hS (X, Y, Z) hσS)
        · exact hS ρ (Finset.mem_of_mem_erase hρ')
      have himp' := exactImplies_swap_insert himp (X := X) (Y := Y) (Z := Z)
      have hsat' : Y ∪ X ∪ Z = Finset.univ := by rw [Finset.union_comm Y X]; exact hsat
      have hres : ApproxImpliesWith (polymatroidCone V) 1 S' ({a}, B, C) := by
        by_cases hXB : (X ∩ B).Nonempty
        · exact singleton_saturated_exactImplies_case1 hS'_sat ih' haC hBC himp'
            (Finset.mem_insert_self _ _) hsat' hZC haY hXB
        · rw [Finset.not_nonempty_iff_eq_empty] at hXB
          exact singleton_saturated_exactImplies_case2 hS'_sat ih' haC hBne hBC himp'
            (Finset.mem_insert_self _ _) hsat' hXZ hZC hXB
      intro h hh
      have hle := hres h hh
      have hS'_le : ciSetEval h S' ≤ ciSetEval h S := by
        calc ciSetEval h S'
            ≤ ciEval h (Y, X, Z) + ciSetEval h (S.erase (X, Y, Z)) :=
              ciSetEval_insert_le hh (Y, X, Z) (S.erase (X, Y, Z))
          _ = ciEval h (X, Y, Z) + ciSetEval h (S.erase (X, Y, Z)) := by
              rw [ciEval_comm]
          _ = ciSetEval h S := Finset.add_sum_erase S (ciEval h) hσS
      rw [one_mul] at hle ⊢
      linarith

/-- **Singleton $1$-approximation from saturated CIs**: if every
triple in `S` is saturated, then exact implication `ExactImplies (positivePolymatroidCone V) S
({a}, B, C)` holds if and only if $I_h(\{a\}; B \mid C) \le h(S)$ holds for every
$h \in \Gamma_n$. -/
theorem singleton_saturated_exactImplies_iff_approxImpliesWith {S : Finset (CITriple V)}
    (hS : ∀ σ ∈ S, IsSaturatedCI σ) (a : V) (B C : Finset V) :
    ExactImplies (positivePolymatroidCone V) S ({a}, B, C) ↔
      ApproxImpliesWith (polymatroidCone V) 1 S ({a}, B, C) := by
  refine ⟨fun himp ↦ ?_, fun himp ↦ exactImplies_mono
    (positivePolymatroidCone_subset_polymatroidCone V)
    (approxImpliesWith_imp_exactImplies (Set.Subset.refl _) himp)⟩
  by_cases haC : a ∈ C
  · intro h hh
    rw [ciEval_of_subset_left hh (Finset.singleton_subset_iff.mpr haC), one_mul]
    exact ciSetEval_nonneg hh S
  by_cases hBC : B ⊆ C
  · intro h hh
    rw [ciEval_of_subset_right hh hBC, one_mul]
    exact ciSetEval_nonneg hh S
  · let B' : Finset V := B \ C
    have hB'ne : B'.Nonempty := Finset.sdiff_nonempty.mpr hBC
    have hB'disj : Disjoint B' C := Finset.sdiff_disjoint
    have himp' : ExactImplies (positivePolymatroidCone V) S ({a}, B', C) := by
      intro h hh hS0
      rw [ciEval_sdiff_right]
      exact himp h hh hS0
    have hres := singleton_saturated_exactImplies_aux (Fintype.card V - C.card) hS a B' C rfl
      haC hB'ne hB'disj himp'
    intro h hh
    rw [← ciEval_sdiff_right h {a} B C]
    exact hres h hh

private lemma saturated_exactImplies_imp_approxImpliesWith_card_left {S : Finset (CITriple V)}
    (hS : ∀ σ ∈ S, IsSaturatedCI σ) (A B C : Finset V)
    (himp : ExactImplies (positivePolymatroidCone V) S (A, B, C)) :
    ApproxImpliesWith (polymatroidCone V) (A.card : ℝ) S (A, B, C) := by
  induction A using Finset.induction_on generalizing C with
  | empty =>
    intro h hh
    rw [Finset.card_empty, Nat.cast_zero, zero_mul, ciEval_empty_left]
  | @insert a A' haA' ih =>
    have hsplit : ExactImplies (positivePolymatroidCone V) S ({a}, B, C) ∧
        ExactImplies (positivePolymatroidCone V) S (A', B, insert a C) :=
      exactImplies_of_add_nonneg (positivePolymatroidCone_subset_polymatroidCone V) himp
        fun h _ ↦ ciEval_insert_left h a A' B C
    have h1 := (singleton_saturated_exactImplies_iff_approxImpliesWith hS a B C).mp hsplit.1
    have h2 := ih (insert a C) hsplit.2
    intro h hh
    rw [ciEval_insert_left, Finset.card_insert_of_notMem haA', Nat.cast_add, Nat.cast_one, add_mul]
    have hle1 := h1 h hh
    have hle2 := h2 h hh
    linarith

/-- **$\min\{|A|, |B|\}$-relaxation over $\Delta_n$ for saturated CIs and conditionals**: if every
triple in `S` is saturated or a conditional, then
`ExactImplies (positivePolymatroidCone V) S τ` holds if and only if
`ApproxImpliesWith (polymatroidCone V) ((min τ.1.card τ.2.1.card : ℕ) : ℝ) S τ`. -/
theorem saturated_or_conditional_positive_exactImplies_iff {S : Finset (CITriple V)}
    (hS : ∀ σ ∈ S, IsSaturatedOrConditional σ) (τ : CITriple V) :
    ExactImplies (positivePolymatroidCone V) S τ ↔
      ApproxImpliesWith (polymatroidCone V) ((min τ.1.card τ.2.1.card : ℕ) : ℝ) S τ := by
  refine ⟨fun himp ↦ ?_, fun himp ↦ exactImplies_mono
    (positivePolymatroidCone_subset_polymatroidCone V)
    (approxImpliesWith_imp_exactImplies (Set.Subset.refl _) himp)⟩
  rcases τ with ⟨A, B, C⟩
  dsimp only
  let S' : Finset (CITriple V) := saturateCondSet S
  have hS'_sat : ∀ σ ∈ S', IsSaturatedCI σ := fun σ hσ ↦
    isSaturatedCI_of_mem_saturateCondSet hS hσ
  have himp' : ExactImplies (positivePolymatroidCone V) S' (A, B, C) :=
    (exactImplies_saturateCondSet_iff (positivePolymatroidCone_subset_polymatroidCone V) S
      (A, B, C)).mpr himp
  have himp'_swap : ExactImplies (positivePolymatroidCone V) S' (B, A, C) := by
    intro h hh hS0
    rw [ciEval_comm]
    exact himp' h hh hS0
  have hA := saturated_exactImplies_imp_approxImpliesWith_card_left hS'_sat A B C himp'
  have hB := saturated_exactImplies_imp_approxImpliesWith_card_left hS'_sat B A C himp'_swap
  intro h hh
  have hleA : ciEval h (A, B, C) ≤ (A.card : ℝ) * ciSetEval h S' := hA h hh
  have hleB : ciEval h (A, B, C) ≤ (B.card : ℝ) * ciSetEval h S' := by
    rw [ciEval_comm]; exact hB h hh
  have hmin : ciEval h (A, B, C) ≤ ((min A.card B.card : ℕ) : ℝ) * ciSetEval h S' := by
    rcases le_total A.card B.card with hAB | hBA
    · rwa [min_eq_left hAB]
    · rwa [min_eq_right hBA]
  have hS'_le := ciSetEval_saturateCondSet_le hh S
  exact hmin.trans (mul_le_mul_of_nonneg_left hS'_le (Nat.cast_nonneg _))

/-- **Exact implication equivalence between $\Delta_n$ and $\Gamma_n$ for saturated CIs and
conditionals**: when every triple in `S` is saturated or conditional,
`ExactImplies (positivePolymatroidCone V) S τ ↔ ExactImplies (polymatroidCone V) S τ`. -/
theorem saturated_or_conditional_exactImplies_positive_iff_polymatroid
    {S : Finset (CITriple V)} (hS : ∀ σ ∈ S, IsSaturatedOrConditional σ) (τ : CITriple V) :
    ExactImplies (positivePolymatroidCone V) S τ ↔ ExactImplies (polymatroidCone V) S τ :=
  ⟨fun h ↦ approxImpliesWith_imp_exactImplies (Set.Subset.refl _)
      ((saturated_or_conditional_positive_exactImplies_iff hS τ).mp h),
    exactImplies_mono (positivePolymatroidCone_subset_polymatroidCone V)⟩

/-- **$\min\{|A|, |B|\}$-relaxation for saturated CIs and conditionals**:
if every triple in `S` is saturated or a conditional, then `ExactImplies (polymatroidCone V) S τ`
holds if and only if
`ApproxImpliesWith (polymatroidCone V) ((min τ.1.card τ.2.1.card : ℕ) : ℝ) S τ`. -/
theorem saturated_or_conditional_exactImplies_iff {S : Finset (CITriple V)}
    (hS : ∀ σ ∈ S, IsSaturatedOrConditional σ) (τ : CITriple V) :
    ExactImplies (polymatroidCone V) S τ ↔
      ApproxImpliesWith (polymatroidCone V) ((min τ.1.card τ.2.1.card : ℕ) : ℝ) S τ :=
  (saturated_or_conditional_exactImplies_positive_iff_polymatroid hS τ).symm.trans
    (saturated_or_conditional_positive_exactImplies_iff hS τ)

/-- **$\frac{n}{2}$-relaxation for disjoint consequents** (`\label{thm:saturated}`, disjoint
specialization): if every triple in `S` is saturated or conditional and `Disjoint τ.1 τ.2.1`, then
`ExactImplies (polymatroidCone V) S τ ↔ ApproxImpliesWith (polymatroidCone V)
((Fintype.card V : ℝ) / 2) S τ`. -/
theorem saturated_or_conditional_approxImpliesWith_half_card {S : Finset (CITriple V)}
    (hS : ∀ σ ∈ S, IsSaturatedOrConditional σ) {τ : CITriple V} (hdisj : Disjoint τ.1 τ.2.1) :
    ExactImplies (polymatroidCone V) S τ ↔
      ApproxImpliesWith (polymatroidCone V) ((Fintype.card V : ℝ) / 2) S τ := by
  refine ⟨fun himp ↦ ?_, approxImpliesWith_imp_exactImplies (Set.Subset.refl _)⟩
  have hmin := (saturated_or_conditional_exactImplies_iff hS τ).mp himp
  have hcard_sum : τ.1.card + τ.2.1.card ≤ Fintype.card V := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_univ _
  have hle : ((min τ.1.card τ.2.1.card : ℕ) : ℝ) ≤ (Fintype.card V : ℝ) / 2 := by
    have h2 : 2 * min τ.1.card τ.2.1.card ≤ Fintype.card V := by omega
    have h2R : (2 : ℝ) * ((min τ.1.card τ.2.1.card : ℕ) : ℝ) ≤ (Fintype.card V : ℝ) := by
      exact_mod_cast h2
    linarith
  exact approxImpliesWith_mono_lam (Set.Subset.refl _) hle hmin

/-- **$\frac{n}{2}$-relaxation class statement**: the class of all
queries `(S, τ)` where every antecedent in `S` is saturated or conditional and `Disjoint τ.1 τ.2.1`
admits a `(Fintype.card V : ℝ) / 2`-relaxation over `polymatroidCone V`. -/
theorem saturated_or_conditional_admitsRelaxation_half_card :
    AdmitsRelaxation (polymatroidCone V)
      {p : Finset (CITriple V) × CITriple V |
        (∀ σ ∈ p.1, IsSaturatedOrConditional σ) ∧ Disjoint p.2.1 p.2.2.1}
      ((Fintype.card V : ℝ) / 2) :=
  fun _ ⟨hS, hdisj⟩ ↦ saturated_or_conditional_approxImpliesWith_half_card hS hdisj

end SaturatedTheorems

/-! ### Semi-graphoid completeness for saturated CIs -/

section SemiGraphoidCompleteness

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma singleton_saturated_semiGraphoidClosure_case1
    {S : Finset (CITriple V)} (hS : ∀ σ ∈ S, IsSaturatedCI σ)
    {a : V} {B C : Finset V}
    (ih : ∀ m < Fintype.card V - C.card, ∀ {S' : Finset (CITriple V)},
      (∀ σ ∈ S', IsSaturatedCI σ) → ∀ (a' : V) (B' C' : Finset V),
      Fintype.card V - C'.card = m → a' ∉ C' → a' ∉ B' → B'.Nonempty → Disjoint B' C' →
      ExactImplies (positivePolymatroidCone V) S' ({a'}, B', C') →
      SemiGraphoidClosure S' ({a'}, B', C'))
    (haC : a ∉ C) (haB : a ∉ B) (hBC : Disjoint B C)
    (himp : ExactImplies (positivePolymatroidCone V) S ({a}, B, C))
    {X Y Z : Finset V} (hσS : (X, Y, Z) ∈ S) (hsat : X ∪ Y ∪ Z = Finset.univ)
    (hZC : Z ⊆ C) (haX : a ∈ X) (hYB : (Y ∩ B).Nonempty) :
    SemiGraphoidClosure S ({a}, B, C) := by
  let Y_B : Finset V := Y ∩ B
  let Y_C : Finset V := Y ∩ C
  let Y' : Finset V := Y \ (Y_C ∪ Y_B)
  have hτ₁ : SemiGraphoidClosure S ({a}, Y_B, C) :=
    semiGraphoidClosure_of_saturated_subset hσS (hS _ hσS)
      (Finset.singleton_subset_iff.mpr haX) Finset.inter_subset_left hZC
  by_cases hBYB : B ⊆ Y_B
  · exact .mono_right hBYB hτ₁
  · let B₂ : Finset V := B \ Y_B
    have hB₂ne : B₂.Nonempty := Finset.sdiff_nonempty.mpr hBYB
    have hB_eq : Y_B ∪ B₂ = B := Finset.union_sdiff_of_subset Finset.inter_subset_right
    let σ₂ : CITriple V := (X, Y', Y_B ∪ Y_C ∪ Z)
    let S₂ : Finset (CITriple V) := insert σ₂ (S.erase (X, Y, Z))
    have hY_part : Y' ∪ (Y_C ∪ Y_B) = Y :=
      Finset.sdiff_union_of_subset (Finset.union_subset Finset.inter_subset_left
        Finset.inter_subset_left)
    have hS₂_sat : ∀ ρ ∈ S₂, IsSaturatedCI ρ := case1_S₂_isSaturatedCI hS hsat
    have himp_S₂ : ExactImplies (positivePolymatroidCone V) S₂ ({a}, B₂, Y_B ∪ C) :=
      case1_exactImplies_S₂ himp
    have haYB : a ∉ Y_B := fun h ↦ haB (Finset.inter_subset_right h)
    have haB₂ : a ∉ B₂ := fun h ↦ haB (Finset.sdiff_subset h)
    have hdisj_B₂ : Disjoint B₂ (Y_B ∪ C) :=
      Finset.disjoint_union_right.mpr ⟨Finset.sdiff_disjoint, hBC.mono_left Finset.sdiff_subset⟩
    have ha_cond : a ∉ Y_B ∪ C := Finset.notMem_union.mpr ⟨haYB, haC⟩
    have hlt := card_sdiff_lt_of_nonempty_disjoint_notMem hYB
      (hBC.mono_left Finset.inter_subset_right) ha_cond
    have hih := ih _ hlt hS₂_sat a B₂ (Y_B ∪ C) rfl ha_cond haB₂ hB₂ne hdisj_B₂ himp_S₂
    have hS₂_in_S : ∀ ρ ∈ S₂, SemiGraphoidClosure S ρ := by
      intro ρ hρ
      rcases Finset.mem_insert.mp hρ with rfl | hρ'
      · have hw : SemiGraphoidClosure S (X, Y', Z ∪ (Y_C ∪ Y_B)) :=
          .weak_union (by rw [hY_part]; exact .mem hσS)
        have heqZ : Z ∪ (Y_C ∪ Y_B) = Y_B ∪ Y_C ∪ Z := by
          ext x; simp only [Finset.mem_union]; tauto
        rwa [heqZ] at hw
      · exact .mem (Finset.mem_of_mem_erase hρ')
    have hτ₂ : SemiGraphoidClosure S ({a}, B₂, Y_B ∪ C) :=
      hih.sound (isFinsetSemiGraphoid_semiGraphoidClosure S) hS₂_in_S
    rw [← hB_eq]
    exact .contraction hτ₁ hτ₂

private lemma singleton_saturated_semiGraphoidClosure_case2
    {S : Finset (CITriple V)} (hS : ∀ σ ∈ S, IsSaturatedCI σ)
    {a : V} {B C : Finset V}
    (ih : ∀ m < Fintype.card V - C.card, ∀ {S' : Finset (CITriple V)},
      (∀ σ ∈ S', IsSaturatedCI σ) → ∀ (a' : V) (B' C' : Finset V),
      Fintype.card V - C'.card = m → a' ∉ C' → a' ∉ B' → B'.Nonempty → Disjoint B' C' →
      ExactImplies (positivePolymatroidCone V) S' ({a'}, B', C') →
      SemiGraphoidClosure S' ({a'}, B', C'))
    (haC : a ∉ C) (haB : a ∉ B) (hBne : B.Nonempty) (hBC : Disjoint B C)
    (himp : ExactImplies (positivePolymatroidCone V) S ({a}, B, C))
    {X Y Z : Finset V} (hσS : (X, Y, Z) ∈ S) (hsat : X ∪ Y ∪ Z = Finset.univ)
    (hYZ : ¬ Y ⊆ C) (hZC : Z ⊆ C) (hYB : Y ∩ B = ∅) :
    SemiGraphoidClosure S ({a}, B, C) := by
  have hBX : B ⊆ X := fun b hb ↦ by
    have hbU : b ∈ X ∪ Y ∪ Z := hsat.symm ▸ Finset.mem_univ b
    rcases Finset.mem_union.mp hbU with hbXY | hbZ
    · rcases Finset.mem_union.mp hbXY with hbX | hbY
      · exact hbX
      · have hmem : b ∈ Y ∩ B := Finset.mem_inter.mpr ⟨hbY, hb⟩
        rw [hYB] at hmem
        exact absurd hmem (Finset.notMem_empty b)
    · exact absurd (hZC hbZ) (Finset.disjoint_left.mp hBC hb)
  by_cases haY : a ∈ Y
  · exact .symm (semiGraphoidClosure_of_saturated_subset hσS (hS _ hσS) hBX
      (Finset.singleton_subset_iff.mpr haY) hZC)
  · let Y_sdiff : Finset V := Y \ C
    have hY'_ne : Y_sdiff.Nonempty := Finset.sdiff_nonempty.mpr hYZ
    have hY'_disjC : Disjoint Y_sdiff C := Finset.sdiff_disjoint
    have hY'_disjB : Disjoint B Y_sdiff := Finset.disjoint_left.mpr fun b hbB hbY ↦ by
      have hmem : b ∈ Y ∩ B := Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hbY).1, hbB⟩
      rw [hYB] at hmem
      exact Finset.notMem_empty b hmem
    have ha_cond : a ∉ Y_sdiff ∪ C :=
      Finset.notMem_union.mpr ⟨fun h ↦ haY (Finset.mem_sdiff.mp h).1, haC⟩
    have himp_erase := case2_exactImplies_erase hσS hsat hBX hZC himp
    have hS_erase_sat : ∀ ρ ∈ S.erase (X, Y, Z), IsSaturatedCI ρ := fun ρ hρ ↦
      hS ρ (Finset.mem_of_mem_erase hρ)
    have hdisj_B : Disjoint B (Y_sdiff ∪ C) :=
      Finset.disjoint_union_right.mpr ⟨hY'_disjB, hBC⟩
    have hlt := card_sdiff_lt_of_nonempty_disjoint_notMem hY'_ne hY'_disjC ha_cond
    have hih := ih _ hlt hS_erase_sat a B (Y_sdiff ∪ C) rfl ha_cond haB hBne hdisj_B himp_erase
    have hτ₁ : SemiGraphoidClosure S (B, Y_sdiff, C) :=
      semiGraphoidClosure_of_saturated_subset hσS (hS _ hσS) hBX Finset.sdiff_subset hZC
    have hτ₂ : SemiGraphoidClosure S (B, {a}, Y_sdiff ∪ C) :=
      .symm (hih.mono (Finset.erase_subset _ _))
    exact .symm (.mono_right Finset.subset_union_right (.contraction hτ₁ hτ₂))

private lemma singleton_saturated_semiGraphoidClosure_aux :
    ∀ k : ℕ, ∀ {S : Finset (CITriple V)}, (∀ σ ∈ S, IsSaturatedCI σ) →
      ∀ (a : V) (B C : Finset V), Fintype.card V - C.card = k → a ∉ C → a ∉ B → B.Nonempty →
      Disjoint B C → ExactImplies (positivePolymatroidCone V) S ({a}, B, C) →
      SemiGraphoidClosure S ({a}, B, C) := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro S hS a B C hk haC haB hBne hBC himp
    have ih' : ∀ m < Fintype.card V - C.card, ∀ {S' : Finset (CITriple V)},
        (∀ σ ∈ S', IsSaturatedCI σ) → ∀ (a' : V) (B' C' : Finset V),
        Fintype.card V - C'.card = m → a' ∉ C' → a' ∉ B' → B'.Nonempty → Disjoint B' C' →
        ExactImplies (positivePolymatroidCone V) S' ({a'}, B', C') →
        SemiGraphoidClosure S' ({a'}, B', C') :=
      fun m hm ↦ ih m (hk ▸ hm)
    have h1 : ¬ ({a} : Finset V) ⊆ C := fun hsub ↦ haC (hsub (Finset.mem_singleton_self a))
    have h2 : ¬ B ⊆ C := fun hsub ↦ by
      obtain ⟨b, hb⟩ := hBne
      exact Finset.disjoint_left.mp hBC hb (hsub hb)
    obtain ⟨⟨X, Y, Z⟩, hσS, hXZ, hYZ, hZC⟩ :=
      exists_mem_not_subset_cond_of_exactImplies' himp h1 h2
    have hsat : X ∪ Y ∪ Z = Finset.univ := by
      have hs := hS (X, Y, Z) hσS
      rwa [isSaturatedCI_iff, ciVars_mk] at hs
    have haXY : a ∈ X ∨ a ∈ Y := by
      have haU : a ∈ X ∪ Y ∪ Z := hsat.symm ▸ Finset.mem_univ a
      rcases Finset.mem_union.mp haU with haXY | haZ
      · exact Finset.mem_union.mp haXY
      · exact absurd (hZC haZ) haC
    by_cases haX : a ∈ X
    · by_cases hYB : (Y ∩ B).Nonempty
      · exact singleton_saturated_semiGraphoidClosure_case1 hS ih' haC haB hBC himp
          hσS hsat hZC haX hYB
      · rw [Finset.not_nonempty_iff_eq_empty] at hYB
        exact singleton_saturated_semiGraphoidClosure_case2 hS ih' haC haB hBne hBC himp
          hσS hsat hYZ hZC hYB
    · have haY : a ∈ Y := haXY.resolve_left haX
      let S' : Finset (CITriple V) := insert (Y, X, Z) (S.erase (X, Y, Z))
      have hS'_sat : ∀ ρ ∈ S', IsSaturatedCI ρ := by
        intro ρ hρ
        rcases Finset.mem_insert.mp hρ with rfl | hρ'
        · exact isSaturatedCI_swap (hS (X, Y, Z) hσS)
        · exact hS ρ (Finset.mem_of_mem_erase hρ')
      have himp' := exactImplies_swap_insert himp (X := X) (Y := Y) (Z := Z)
      have hsat' : Y ∪ X ∪ Z = Finset.univ := by rw [Finset.union_comm Y X]; exact hsat
      have hres : SemiGraphoidClosure S' ({a}, B, C) := by
        by_cases hXB : (X ∩ B).Nonempty
        · exact singleton_saturated_semiGraphoidClosure_case1 hS'_sat ih' haC haB hBC himp'
            (Finset.mem_insert_self _ _) hsat' hZC haY hXB
        · rw [Finset.not_nonempty_iff_eq_empty] at hXB
          exact singleton_saturated_semiGraphoidClosure_case2 hS'_sat ih' haC haB hBne hBC himp'
            (Finset.mem_insert_self _ _) hsat' hXZ hZC hXB
      have hS'_in_S : ∀ ρ ∈ S', SemiGraphoidClosure S ρ := by
        intro ρ hρ
        rcases Finset.mem_insert.mp hρ with rfl | hρ'
        · exact .symm (.mem hσS)
        · exact .mem (Finset.mem_of_mem_erase hρ')
      exact hres.sound (isFinsetSemiGraphoid_semiGraphoidClosure S) hS'_in_S

/-- **Semi-graphoid completeness for saturated CIs over $\Delta_n$**: if every triple in `S` is
saturated and `A, B, C : Finset V` are pairwise disjoint, then
`ExactImplies (positivePolymatroidCone V) S (A, B, C)` implies `SemiGraphoidClosure S (A, B, C)`.
-/
theorem exactImplies_positive_imp_semiGraphoidClosure_of_saturated
    {S : Finset (CITriple V)} (hS : ∀ σ ∈ S, IsSaturatedCI σ) {A B C : Finset V}
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (himp : ExactImplies (positivePolymatroidCone V) S (A, B, C)) :
    SemiGraphoidClosure S (A, B, C) := by
  induction A using Finset.induction_on generalizing C with
  | empty => exact .trivial_left B C
  | @insert a A' haA' ih =>
    have haB : a ∉ B := Finset.disjoint_left.mp hAB (Finset.mem_insert_self a A')
    have haC : a ∉ C := Finset.disjoint_left.mp hAC (Finset.mem_insert_self a A')
    have hA'B : Disjoint A' B := hAB.mono_left (Finset.subset_insert a A')
    have hA'C : Disjoint A' (insert a C) := Finset.disjoint_insert_right.mpr
      ⟨haA', hAC.mono_left (Finset.subset_insert a A')⟩
    have hBC' : Disjoint B (insert a C) := Finset.disjoint_insert_right.mpr ⟨haB, hBC⟩
    have hsplit : ExactImplies (positivePolymatroidCone V) S ({a}, B, C) ∧
        ExactImplies (positivePolymatroidCone V) S (A', B, insert a C) :=
      exactImplies_of_add_nonneg (positivePolymatroidCone_subset_polymatroidCone V) himp
        fun h _ ↦ ciEval_insert_left h a A' B C
    by_cases hBe : B = ∅
    · subst hBe; exact semiGraphoidClosure_empty_right S (insert a A') C
    · have hBne : B.Nonempty := Finset.nonempty_iff_ne_empty.mpr hBe
      have h1 : SemiGraphoidClosure S (B, {a}, C) :=
        .symm (singleton_saturated_semiGraphoidClosure_aux (Fintype.card V - C.card) hS a B C rfl
          haC haB hBne hBC hsplit.1)
      have h2 : SemiGraphoidClosure S (B, A', {a} ∪ C) := by
        rw [Finset.singleton_union]
        exact .symm (ih hA'B hA'C hBC' hsplit.2)
      rw [← Finset.singleton_union]
      exact .symm (.contraction h1 h2)

/-- **Semi-graphoid completeness for saturated CIs** (`\label{thm:saturatedPolymatroids}`,
including the Gyssens–Niepert–Van Gucht extension to arbitrary pairwise disjoint consequents): if
every triple in `S` is saturated and `A, B, C : Finset V` are pairwise disjoint, then
`ExactImplies (polymatroidCone V) S (A, B, C) ↔ SemiGraphoidClosure S (A, B, C)`. -/
theorem exactImplies_polymatroid_iff_semiGraphoidClosure_of_saturated
    {S : Finset (CITriple V)} (hS : ∀ σ ∈ S, IsSaturatedCI σ) {A B C : Finset V}
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C) :
    ExactImplies (polymatroidCone V) S (A, B, C) ↔ SemiGraphoidClosure S (A, B, C) := by
  refine ⟨fun himp ↦ ?_, fun hcl h hh hS0 ↦ ?_⟩
  · exact exactImplies_positive_imp_semiGraphoidClosure_of_saturated hS hAB hAC hBC
      (exactImplies_mono (positivePolymatroidCone_subset_polymatroidCone V) himp)
  · rw [ciEval_mk]
    refine InformationTheory.IsPolymatroidRank.condMutualInfo_eq_zero_of_semiGraphoidClosure
      hh (fun t ht ↦ ?_) hcl
    exact (ciSetEval_eq_zero_iff hh S).mp hS0 t ht

/-- **Four-way equivalence for saturated CIs on pairwise disjoint consequents**: when every triple
in `S` is saturated and `A, B, C : Finset V` are pairwise disjoint, the following are equivalent:
1. `SemiGraphoidClosure S (A, B, C)`
2. `ExactImplies (polymatroidCone V) S (A, B, C)`
3. `ExactImplies (positivePolymatroidCone V) S (A, B, C)`
4. `ApproxImpliesWith (polymatroidCone V) ((min A.card B.card : ℕ) : ℝ) S (A, B, C)`. -/
theorem saturated_tfae_of_pairwiseDisjoint {S : Finset (CITriple V)}
    (hS : ∀ σ ∈ S, IsSaturatedCI σ) {A B C : Finset V}
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C) :
    List.TFAE
      [ SemiGraphoidClosure S (A, B, C),
        ExactImplies (polymatroidCone V) S (A, B, C),
        ExactImplies (positivePolymatroidCone V) S (A, B, C),
        ApproxImpliesWith (polymatroidCone V) ((min A.card B.card : ℕ) : ℝ) S (A, B, C) ] := by
  have hS' : ∀ σ ∈ S, IsSaturatedOrConditional σ := fun σ hσ ↦ (hS σ hσ).isSaturatedOrConditional
  tfae_have 1 → 2 := fun h ↦
    (exactImplies_polymatroid_iff_semiGraphoidClosure_of_saturated hS hAB hAC hBC).mpr h
  tfae_have 2 → 3 := exactImplies_mono (positivePolymatroidCone_subset_polymatroidCone V)
  tfae_have 3 → 1 :=
    exactImplies_positive_imp_semiGraphoidClosure_of_saturated hS hAB hAC hBC
  tfae_have 3 → 4 := (saturated_or_conditional_positive_exactImplies_iff hS' (A, B, C)).mp
  tfae_have 4 → 2 := approxImpliesWith_imp_exactImplies (Set.Subset.refl _)
  tfae_finish

end SemiGraphoidCompleteness

/-! ### Non-vacuity and sharpness witness -/

section Witnesses

/-- **Non-vacuity and non-trivial witness for saturated CIs and conditionals**: on `Fin 4`, there
exist a mixed set `S` consisting of one saturated CI and one non-saturated conditional, and a
non-saturated disjoint triple `τ`, such that `ExactImplies (polymatroidCone (Fin 4)) S τ` holds
(with `min τ.1.card τ.2.1.card = 1 ≤ 4 / 2`), and there exists a polymatroid `h` with
`0 < ciEval h τ` and `ciEval h τ ≤ ciSetEval h S`. -/
theorem exists_saturated_and_conditional_implication_witness :
    ∃ (S : Finset (CITriple (Fin 4))) (τ : CITriple (Fin 4)),
      (∀ σ ∈ S, IsSaturatedOrConditional σ) ∧
      (∃ σ ∈ S, ¬ IsSaturatedCI σ) ∧
      ¬ IsSaturatedCI τ ∧
      Disjoint τ.1 τ.2.1 ∧
      ExactImplies (polymatroidCone (Fin 4)) S τ ∧
      ApproxImpliesWith (polymatroidCone (Fin 4)) 2 S τ ∧
      (∃ h ∈ polymatroidCone (Fin 4), 0 < ciEval h τ ∧ ciEval h τ ≤ ciSetEval h S) := by
  let σ₁ : CITriple (Fin 4) := ({0}, {1, 2, 3}, ∅)
  let σ₂ : CITriple (Fin 4) := ({1}, {1}, ∅)
  let S : Finset (CITriple (Fin 4)) := {σ₁, σ₂}
  let τ : CITriple (Fin 4) := ({0, 1}, {2}, ∅)
  have hS : ∀ σ ∈ S, IsSaturatedOrConditional σ := by
    intro σ hσ
    rcases Finset.mem_insert.mp hσ with rfl | hσ'
    · left; rw [isSaturatedCI_iff, ciVars_mk]; decide
    · rw [Finset.mem_singleton.mp hσ']; right; rfl
  have hnot_sat_σ₂ : σ₂ ∈ S ∧ ¬ IsSaturatedCI σ₂ := by
    refine ⟨by simp [S], ?_⟩
    rw [isSaturatedCI_iff, ciVars_mk]
    decide
  have hnot_sat_τ : ¬ IsSaturatedCI τ := by
    rw [isSaturatedCI_iff, ciVars_mk]
    decide
  have hdisj_τ : Disjoint τ.1 τ.2.1 := by decide
  have hex : ExactImplies (polymatroidCone (Fin 4)) S τ := by
    intro h hh hS0
    rw [ciSetEval_eq_zero_iff hh S] at hS0
    have hσ₁_0 := hS0 σ₁ (by simp [S])
    have hσ₂_0 := hS0 σ₂ (by simp [S])
    have hle₁ : ciEval h ({0}, {2}, ∅) ≤ ciEval h σ₁ :=
      ciEval_le_of_subset hh (by decide) (by decide) (by decide) (by decide)
    have hle₂ : ciEval h ({1}, {2}, {0}) ≤ ciEval h σ₂ := by
      have h1 : ciEval h ({1}, {2}, {0}) ≤ h ({1} ∪ {0}) - h {0} := by
        rw [ciEval_apply]
        have hmono : h ({2} ∪ {0}) ≤ h ({1} ∪ {2} ∪ {0}) := hh.2.1 (by decide)
        linarith
      have h2 : h ({1} ∪ {0}) - h {0} ≤ h {1} := by
        have hsub := hh.2.2 {1} {0}
        have hinter : ({1} : Finset (Fin 4)) ∩ {0} = ∅ := by decide
        rw [hinter, hh.1] at hsub
        linarith
      have h3 : ciEval h σ₂ = h {1} := by
        dsimp only [σ₂]
        rw [ciEval_self_eq, Finset.union_empty, hh.1, sub_zero]
      linarith
    have ht₁ : ciEval h ({0}, {2}, ∅) = 0 :=
      le_antisymm (hle₁.trans_eq hσ₁_0) (ciEval_nonneg hh _)
    have ht₂ : ciEval h ({1}, {2}, {0}) = 0 :=
      le_antisymm (hle₂.trans_eq hσ₂_0) (ciEval_nonneg hh _)
    have hchain : ciEval h τ = ciEval h ({0}, {2}, ∅) + ciEval h ({1}, {2}, {0}) := by
      dsimp only [τ]
      rw [show ({0, 1} : Finset (Fin 4)) = insert 0 {1} from rfl, ciEval_insert_left]
      rw [show insert (0 : Fin 4) ∅ = ({0} : Finset (Fin 4)) from rfl]
    rw [hchain, ht₁, ht₂, add_zero]
  have hhalf := (saturated_or_conditional_approxImpliesWith_half_card hS hdisj_τ).mp hex
  have hcard : (Fintype.card (Fin 4) : ℝ) / 2 = 2 := by norm_num
  rw [hcard] at hhalf
  let w : Finset (Fin 4) → ℝ := fun A ↦ if A = {0, 2} then 1 else 0
  let h : Finset (Fin 4) → ℝ := InformationTheory.polymatroidOfAtoms w
  have hh : h ∈ polymatroidCone (Fin 4) :=
    positivePolymatroidCone_subset_polymatroidCone (Fin 4) <|
      polymatroidOfAtoms_mem_positivePolymatroidCone fun _ _ ↦ by
        dsimp only [w]; split_ifs <;> norm_num
  have hτ_val : ciEval h τ = 1 := by
    rw [ciEval_polymatroidOfAtoms, Finset.sum_eq_single ({0, 2} : Finset (Fin 4))]
    · dsimp only [w]; simp
    · intro A _ hAne; dsimp only [w]; exact ite_eq_right_iff.mpr fun heq ↦ absurd heq hAne
    · intro hnot
      have hmem : ({0, 2} : Finset (Fin 4)) ∈ ciIMeasureSet τ := by
        rw [mem_ciIMeasureSet_iff]
        refine ⟨⟨0, by decide⟩, ⟨2, by decide⟩, by decide⟩
      exact absurd hmem hnot
  have hσ₁_val : ciEval h σ₁ = 1 := by
    rw [ciEval_polymatroidOfAtoms, Finset.sum_eq_single ({0, 2} : Finset (Fin 4))]
    · dsimp only [w]; simp
    · intro A _ hAne; dsimp only [w]; exact ite_eq_right_iff.mpr fun heq ↦ absurd heq hAne
    · intro hnot
      have hmem : ({0, 2} : Finset (Fin 4)) ∈ ciIMeasureSet σ₁ := by
        rw [mem_ciIMeasureSet_iff]
        refine ⟨⟨0, by decide⟩, ⟨2, by decide⟩, by decide⟩
      exact absurd hmem hnot
  have hσ₂_val : ciEval h σ₂ = 0 := by
    rw [ciEval_polymatroidOfAtoms]
    refine Finset.sum_eq_zero fun A hA ↦ ?_
    rw [mem_ciIMeasureSet_iff] at hA
    have hne : A ≠ {0, 2} := fun heq ↦ by
      rw [heq] at hA
      obtain ⟨x, hx⟩ := hA.1
      rcases Finset.mem_inter.mp hx with ⟨hx02, hx1⟩
      have h1 : (1 : Fin 4) ∈ ({0, 2} : Finset (Fin 4)) :=
        (Finset.mem_singleton.mp hx1) ▸ hx02
      exact absurd h1 (by decide)
    dsimp only [w]; exact ite_eq_right_iff.mpr fun heq ↦ absurd heq hne
  have hne_σ : σ₁ ≠ σ₂ := by decide
  have hS_val : ciSetEval h S = 1 := by
    dsimp only [S]
    rw [ciSetEval_insert h (Finset.notMem_singleton.mpr hne_σ), ciSetEval_singleton,
      hσ₁_val, hσ₂_val, add_zero]
  refine ⟨S, τ, hS, ⟨σ₂, hnot_sat_σ₂⟩, hnot_sat_τ, hdisj_τ, hex, hhalf, h, hh, ?_, ?_⟩
  · linarith
  · linarith

end Witnesses

end Papers.arxiv_2310_13942

end
