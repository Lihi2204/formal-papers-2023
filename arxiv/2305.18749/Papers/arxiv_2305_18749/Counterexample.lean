module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Nguyen Dinh, Miguel A. Goberna, M. Volle, "Around a Farkas type Lemma", arXiv:2305.18749 (v1,
2023-05-30), https://arxiv.org/abs/2305.18749v1. Original paper copyright (c) 2023 the authors,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2305_18749.ConeCalculus
public import Papers.arxiv_2305_18749.EpigraphCalculus

/-!
# Section 3 Counterexample (Example 1) for the Reverse Farkas Lemma (arXiv:2305.18749v1)

Formalization of Example 3.1 (Section 3) and Remark 4.4 (Section 4) from
N. Dinh, M. A. Goberna, and M. Volle, *Around a Farkas type Lemma* (`arXiv:2305.18749v1`). The
example constructs a Farkas–Minkowski system `\sigma = \{f_1(u, v) \le 0;\; (u, v) \in
\mathbb{R}^2\}` and an objective `f \in \Gamma(\mathbb{R}^2)` with disjoint effective domain
(`A \cap \mathrm{dom}\, f = \emptyset`) so that `(0, -\alpha) \in \mathrm{epi}\,(f +
\delta_A)^\star` holds for every `\alpha \in \mathbb{R}`, while `(0, -\alpha) \notin
w^\ast\text{-}\mathrm{cl}\,(\mathrm{epi}\, f^\star + K)` for every `\alpha \in \mathbb{R}`.

## Main declarations

* `Papers.arxiv_2305_18749.example1F1`, `Papers.arxiv_2305_18749.example1F_`,
  `Papers.arxiv_2305_18749.example1F`: the constraint functional `f_1`, singleton-indexed system
  `f_`, and objective `f` on `\mathbb{R}^2`, with `_def`, `@[simp, grind =]` evaluation lemmas,
  and `IsLscConvexProper` proofs (`example1F1_isLscConvexProper`, `example1F_isLscConvexProper`,
  `example1F_family_isLscConvexProper`).
* `Papers.arxiv_2305_18749.example1_solutionSet_eq`,
  `Papers.arxiv_2305_18749.example1_solutionSet_eq_setOf`,
  `Papers.arxiv_2305_18749.example1F1_eq_erealIndicator_solutionSet`: solution set `A = \{(0, 1)\}
  + \mathbb{R}_+ \{(1, 1)\}` and `f_1 = \delta_A`.
* `Papers.arxiv_2305_18749.example1_fenchelConjugate_erealIndicator_solutionSet`,
  `Papers.arxiv_2305_18749.example1_disproof_conj_erealIndicator_domain`,
  `Papers.arxiv_2305_18749.example1_conj_erealIndicator_domain_false`: exact evaluation of
  `\delta_A^\star` and explicit witness `\varphi_0 = (-2, 1)` showing the domain condition is
  `\varphi(1, 1) \le 0`.
* `Papers.arxiv_2305_18749.example1_charCone_eq`,
  `Papers.arxiv_2305_18749.example1_isFarkasMinkowski`: exact description of the characteristic
  cone `K` and verification that the system is Farkas–Minkowski.
* `Papers.arxiv_2305_18749.example1_solutionSet_inter_dom_empty`,
  `Papers.arxiv_2305_18749.example1_ineq_forall_alpha`,
  `Papers.arxiv_2305_18749.example1_fenchelConjugate_F`,
  `Papers.arxiv_2305_18749.example1_support_values_at_110`,
  `Papers.arxiv_2305_18749.example1_eq2nw`,
  `Papers.arxiv_2305_18749.example1_not_mem_closure_epigraph_add_charCone`: verification of
  Eq. (3.2) at `(1, 1, 0)` and failure of Eq. (3.1) for all
  `\alpha \in \mathbb{R}` despite `A \neq \emptyset` and closed `K`.
* `Papers.arxiv_2305_18749.example1_recession_witness`,
  `Papers.arxiv_2305_18749.example1_remark2`: recession direction `d = (1, 1) \in A^\infty` with
  `f^\infty(1, 1) = -1 < 0` witnessing Remark 4.4.

## Source correspondence

`main.tex`:
* Section 3, Example 3.1: `example1F1`, `example1F_`, `example1F`,
  `example1F1_isLscConvexProper`, `example1F_isLscConvexProper`, `example1_solutionSet_eq`,
  `example1F1_eq_erealIndicator_solutionSet`,
  `example1_fenchelConjugate_erealIndicator_solutionSet`, `example1_charCone_eq`,
  `example1_isFarkasMinkowski`, `example1_solutionSet_inter_dom_empty`,
  `example1_ineq_forall_alpha`, `example1_fenchelConjugate_F`, `example1_support_values_at_110`,
  Eq. (3.2) (`example1_eq2nw`), Eq. (3.1) (`example1_not_mem_closure_epigraph_add_charCone`).
* Section 4, Remark 4.4: `example1_recession_witness`, `example1_remark2`.

## Formalization Notes

* In `main.tex` inside Example 3.1 (lines 1527–1532), the formula for
  `\delta_A^\star(u', v')` writes the finiteness condition as `u', v' \le 0` instead of
  `u' + v' \le 0`. Since `A = \{(r, r + 1) \mid r \ge 0\}`, `\delta_A^\star(u', v') = v' +
  \sup_{r \ge 0} r(u' + v')` is finite (`= v'`) if and only if `u' + v' \le 0`; the subsequent
  identity `\mathrm{dom}\, \delta_A^\star = \{u' + v' \le 0\}` uses the corrected condition.
  Formalized in `example1_fenchelConjugate_erealIndicator_solutionSet`, witnessed by `\varphi_0 =
  (-2, 1)` in `example1_disproof_conj_erealIndicator_domain`, and negated in
  `example1_conj_erealIndicator_domain_false`.
-/

public section
noncomputable section

namespace Papers.arxiv_2305_18749

open Set TauCeti
open scoped Pointwise

/-! ### Definitions for Example 1 -/

/-- The constraint functional `f_1` of Example 1 on `\mathbb{R} \times \mathbb{R}`: equal to `0` on
`\{(u, v) \in \mathbb{R}_+^2 \mid v = u + 1\}` and `\top` elsewhere. -/
def example1F1 (p : ℝ × ℝ) : EReal :=
  if 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.2 = p.1 + 1 then 0 else ⊤

/-- Defining `ite` formula for `example1F1`. -/
theorem example1F1_def (p : ℝ × ℝ) :
    example1F1 p = if 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.2 = p.1 + 1 then 0 else ⊤ := (rfl)

/-- On `\{(u, v) \in \mathbb{R}_+^2 \mid v = u + 1\}`, `example1F1` evaluates to `0`. -/
@[grind =]
theorem example1F1_of_mem {p : ℝ × ℝ} (hp : 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.2 = p.1 + 1) :
    example1F1 p = 0 := by
  rw [example1F1_def, ite_eq_left hp]

/-- Outside `\{(u, v) \in \mathbb{R}_+^2 \mid v = u + 1\}`, `example1F1` evaluates to `\top`. -/
@[simp, grind =]
theorem example1F1_of_notMem {p : ℝ × ℝ} (hp : ¬ (0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.2 = p.1 + 1)) :
    example1F1 p = ⊤ := by
  rw [example1F1_def, ite_eq_right hp]

/-- `example1F1` never takes the value `\bot`. -/
@[simp]
theorem example1F1_ne_bot (p : ℝ × ℝ) : example1F1 p ≠ ⊥ := by
  by_cases hp : 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.2 = p.1 + 1
  · rw [example1F1_of_mem hp]
    exact EReal.zero_ne_bot
  · rw [example1F1_of_notMem hp]
    exact top_ne_bot

/-- The singleton-indexed constraint family `f_ : Unit → (\mathbb{R} \times \mathbb{R}) → EReal`
of Example 1. -/
def example1F_ : Unit → (ℝ × ℝ) → EReal := fun _ ↦ example1F1

/-- Evaluation formula for `example1F_`. -/
@[simp, grind =]
theorem example1F_eq (i : Unit) : example1F_ i = example1F1 := (rfl)

/-- Defining formula for `example1F_`. -/
theorem example1F_eq_const : example1F_ = fun _ ↦ example1F1 := funext example1F_eq

/-- The objective functional `f` of Example 1 on `\mathbb{R} \times \mathbb{R}`: equal to `-u` on
`\{(u, v) \in \mathbb{R}_+^2 \mid v = u\}` and `\top` elsewhere. -/
def example1F (p : ℝ × ℝ) : EReal :=
  if 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.2 = p.1 then ((-p.1 : ℝ) : EReal) else ⊤

/-- Defining `ite` formula for `example1F`. -/
theorem example1F_def (p : ℝ × ℝ) :
    example1F p = if 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.2 = p.1 then ((-p.1 : ℝ) : EReal) else ⊤ := (rfl)

/-- On `\{(u, v) \in \mathbb{R}_+^2 \mid v = u\}`, `example1F` evaluates to `(-p.1 : EReal)`. -/
@[simp, grind =]
theorem example1F_of_mem {p : ℝ × ℝ} (hp : 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.2 = p.1) :
    example1F p = ((-p.1 : ℝ) : EReal) := by
  rw [example1F_def, ite_eq_left hp]

/-- Outside `\{(u, v) \in \mathbb{R}_+^2 \mid v = u\}`, `example1F` evaluates to `\top`. -/
@[simp, grind =]
theorem example1F_of_notMem {p : ℝ × ℝ} (hp : ¬ (0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.2 = p.1)) :
    example1F p = ⊤ := by
  rw [example1F_def, ite_eq_right hp]

/-- `example1F` never takes the value `\bot`. -/
@[simp]
theorem example1F_ne_bot (p : ℝ × ℝ) : example1F p ≠ ⊥ := by
  by_cases hp : 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.2 = p.1
  · rw [example1F_of_mem hp]
    exact EReal.coe_ne_bot _
  · rw [example1F_of_notMem hp]
    exact top_ne_bot

/-! ### Solution set, regularity, and conjugate of `\delta_A` -/

/-- Set-comprehension form of the solution set `A = \{p \in \mathbb{R}^2 \mid 0 \le p.1 \land
p.2 = p.1 + 1\}` of Example 1. -/
theorem example1_solutionSet_eq_setOf :
    solutionSet univ example1F_ = {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.2 = p.1 + 1} := by
  ext p
  rw [mem_solutionSet_iff, mem_ofPred_eq]
  refine ⟨fun h ↦ ?_, fun h ↦ ⟨trivial, fun _ ↦ ?_⟩⟩
  · have hp := h.2 ()
    rw [example1F_eq] at hp
    by_cases hmem : 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.2 = p.1 + 1
    · exact ⟨hmem.1, hmem.2.2⟩
    · rw [example1F1_of_notMem hmem] at hp
      exact absurd hp (not_le_of_gt EReal.zero_lt_top)
  · rw [example1F_eq, example1F1_of_mem ⟨h.1, by linarith [h.1, h.2], h.2⟩]

/-- Minkowski-sum representation `A = \{(0, 1)\} + \mathbb{R}_+ \{(1, 1)\}` of the solution set of
Example 1. -/
theorem example1_solutionSet_eq :
    solutionSet univ example1F_ =
      ({((0 : ℝ), (1 : ℝ))} : Set (ℝ × ℝ)) +
        {p : ℝ × ℝ | ∃ r : ℝ, 0 ≤ r ∧ p = r • ((1 : ℝ), (1 : ℝ))} := by
  rw [example1_solutionSet_eq_setOf]
  ext p
  rw [mem_ofPred_eq, Set.mem_add]
  constructor
  · rintro ⟨hp1, hp2⟩
    refine ⟨(0, 1), rfl, (p.1, p.1), ⟨p.1, hp1, Prod.ext (by simp) (by simp)⟩, ?_⟩
    ext <;> dsimp <;> linarith
  · rintro ⟨_, rfl, q, ⟨r, hr, rfl⟩, rfl⟩
    refine ⟨by simp [hr], by simp; ring⟩

/-- `f_1 = \delta_A` in Example 1. -/
theorem example1F1_eq_erealIndicator_solutionSet :
    example1F1 = erealIndicator (solutionSet univ example1F_) := by
  ext p
  rw [example1_solutionSet_eq_setOf]
  by_cases hp : 0 ≤ p.1 ∧ p.2 = p.1 + 1
  · have hmem : p ∈ {q : ℝ × ℝ | 0 ≤ q.1 ∧ q.2 = q.1 + 1} := hp
    rw [erealIndicator_of_mem hmem, example1F1_of_mem ⟨hp.1, by linarith, hp.2⟩]
  · have hnot : p ∉ {q : ℝ × ℝ | 0 ≤ q.1 ∧ q.2 = q.1 + 1} := hp
    have hnot' : ¬ (0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.2 = p.1 + 1) := fun h ↦ hp ⟨h.1, h.2.2⟩
    rw [erealIndicator_of_notMem hnot, example1F1_of_notMem hnot']

/-- The constraint functional `f_1` belongs to `\Gamma(\mathbb{R}^2)`. -/
theorem example1F1_isLscConvexProper : IsLscConvexProper example1F1 := by
  rw [example1F1_eq_erealIndicator_solutionSet, isLscConvexProper_erealIndicator_iff,
    example1_solutionSet_eq_setOf]
  refine ⟨⟨(0, 1), le_rfl, by norm_num⟩, ?_, ?_⟩
  · intro x hx y hy a b ha hb hab
    simp only [mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
      smul_eq_mul] at hx hy ⊢
    refine ⟨add_nonneg (mul_nonneg ha hx.1) (mul_nonneg hb hy.1), ?_⟩
    rw [hx.2, hy.2]
    linear_combination hab
  · have hset : {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.2 = p.1 + 1} =
        {p : ℝ × ℝ | 0 ≤ p.1} ∩ {p : ℝ × ℝ | p.2 = p.1 + 1} := by
      ext p; simp
    rw [hset]
    exact (isClosed_le continuous_const continuous_fst).inter
      (isClosed_eq continuous_snd (continuous_fst.add continuous_const))

/-- Every member of the constraint family `example1F_` belongs to `\Gamma(\mathbb{R}^2)`. -/
theorem example1F_family_isLscConvexProper : ∀ i : Unit, IsLscConvexProper (example1F_ i) :=
  fun _ ↦ example1F1_isLscConvexProper

/-- The objective functional `f` belongs to `\Gamma(\mathbb{R}^2)`. -/
theorem example1F_isLscConvexProper : IsLscConvexProper example1F := by
  rw [isLscConvexProper_iff]
  refine ⟨isProper_iff.2 ⟨example1F_ne_bot, ⟨(0, 0), by simp⟩⟩, ?_, ?_⟩
  · intro p₁ hp₁ p₂ hp₂ a b ha hb hab
    simp only [mem_ofPred_eq] at hp₁ hp₂ ⊢
    have h₁ : 0 ≤ p₁.1.1 ∧ 0 ≤ p₁.1.2 ∧ p₁.1.2 = p₁.1.1 := by
      by_contra hnot
      rw [example1F_of_notMem hnot, top_le_iff] at hp₁
      exact EReal.coe_ne_top _ hp₁
    have h₂ : 0 ≤ p₂.1.1 ∧ 0 ≤ p₂.1.2 ∧ p₂.1.2 = p₂.1.1 := by
      by_contra hnot
      rw [example1F_of_notMem hnot, top_le_iff] at hp₂
      exact EReal.coe_ne_top _ hp₂
    rw [example1F_of_mem h₁, EReal.coe_le_coe_iff] at hp₁
    rw [example1F_of_mem h₂, EReal.coe_le_coe_iff] at hp₂
    have hmem : 0 ≤ (a • p₁ + b • p₂).1.1 ∧ 0 ≤ (a • p₁ + b • p₂).1.2 ∧
        (a • p₁ + b • p₂).1.2 = (a • p₁ + b • p₂).1.1 := by
      simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      refine ⟨add_nonneg (mul_nonneg ha h₁.1) (mul_nonneg hb h₂.1),
        add_nonneg (mul_nonneg ha h₁.2.1) (mul_nonneg hb h₂.2.1), ?_⟩
      rw [h₁.2.2, h₂.2.2]
    rw [example1F_of_mem hmem, EReal.coe_le_coe_iff]
    simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    nlinarith
  · rw [lowerSemicontinuous_iff_isClosed_preimage]
    intro y
    induction y with
    | bot =>
      have hemp : example1F ⁻¹' Iic ⊥ = ∅ := by
        ext p
        simp [example1F_ne_bot p]
      rw [hemp]
      exact isClosed_empty
    | top =>
      have huniv : example1F ⁻¹' Iic ⊤ = univ := by
        ext p
        simp
      rw [huniv]
      exact isClosed_univ
    | coe r =>
      have heq : example1F ⁻¹' Iic (r : EReal) =
          {p : ℝ × ℝ | 0 ≤ p.1} ∩ {p : ℝ × ℝ | 0 ≤ p.2} ∩
            {p : ℝ × ℝ | p.2 = p.1} ∩ {p : ℝ × ℝ | -p.1 ≤ r} := by
        ext p
        simp only [mem_preimage, mem_Iic, mem_inter_iff, mem_ofPred_eq]
        constructor
        · intro hp
          have hmem : 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.2 = p.1 := by
            by_contra hnot
            rw [example1F_of_notMem hnot, top_le_iff] at hp
            exact EReal.coe_ne_top _ hp
          rw [example1F_of_mem hmem, EReal.coe_le_coe_iff] at hp
          exact ⟨⟨⟨hmem.1, hmem.2.1⟩, hmem.2.2⟩, hp⟩
        · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
          rw [example1F_of_mem ⟨h1, h2, h3⟩, EReal.coe_le_coe_iff]
          exact h4
      rw [heq]
      exact (((isClosed_le continuous_const continuous_fst).inter
        (isClosed_le continuous_const continuous_snd)).inter
        (isClosed_eq continuous_snd continuous_fst)).inter
        (isClosed_le continuous_fst.neg continuous_const)

/-- Exact conjugate formula for `\delta_A^\star` in Example 1:
`\delta_A^\star(\varphi) = \varphi(0, 1)` when `\varphi(1, 1) \le 0`, and `\top` otherwise. -/
theorem example1_fenchelConjugate_erealIndicator_solutionSet (φ : WeakDual ℝ (ℝ × ℝ)) :
    fenchelConjugate (weakDualPairing ℝ (ℝ × ℝ)).flip
        (erealIndicator (solutionSet univ example1F_)) φ =
      if φ (1, 1) ≤ 0 then (φ (0, 1) : EReal) else ⊤ := by
  by_cases hφ : φ (1, 1) ≤ 0
  · rw [ite_eq_left hφ]
    refine le_antisymm (fenchelConjugate_le _ fun x ↦ ?_) ?_
    · by_cases hx : x ∈ solutionSet univ example1F_
      · rw [erealIndicator_of_mem hx, sub_zero, weakDualPairing_flip_apply, EReal.coe_le_coe_iff]
        rw [example1_solutionSet_eq_setOf, mem_ofPred_eq] at hx
        have hdecomp : x = (0, 1) + x.1 • ((1 : ℝ), (1 : ℝ)) := by
          ext <;> simp [hx.2, add_comm]
        rw [hdecomp, map_add, map_smul, smul_eq_mul]
        linarith [mul_nonpos_of_nonneg_of_nonpos hx.1 hφ]
      · rw [erealIndicator_of_notMem hx, EReal.sub_top]
        exact bot_le
    · have h01 : ((0 : ℝ), (1 : ℝ)) ∈ solutionSet univ example1F_ := by
        rw [example1_solutionSet_eq_setOf, mem_ofPred_eq]
        exact ⟨le_rfl, by norm_num⟩
      have hsub := sub_le_fenchelConjugate (weakDualPairing ℝ (ℝ × ℝ)).flip
        (erealIndicator (solutionSet univ example1F_)) (0, 1) φ
      simpa [erealIndicator_of_mem h01, weakDualPairing_flip_apply] using hsub
  · rw [ite_eq_right hφ]
    have hpos : 0 < φ (1, 1) := lt_of_not_ge hφ
    refine top_le_iff.1 (EReal.ge_of_forall_gt_iff_ge.1 fun z _ ↦ ?_)
    set r : ℝ := max 0 ((z + 1 - φ (0, 1)) / φ (1, 1))
    have hr_nn : 0 ≤ r := le_max_left _ _
    have hmem : (r, r + 1) ∈ solutionSet univ example1F_ := by
      rw [example1_solutionSet_eq_setOf, mem_ofPred_eq]
      exact ⟨hr_nn, rfl⟩
    have hsub := sub_le_fenchelConjugate (weakDualPairing ℝ (ℝ × ℝ)).flip
      (erealIndicator (solutionSet univ example1F_)) (r, r + 1) φ
    rw [erealIndicator_of_mem hmem, sub_zero, weakDualPairing_flip_apply] at hsub
    refine le_trans (EReal.coe_le_coe_iff.2 ?_) hsub
    have hdecomp : (r, r + 1) = (0, 1) + r • ((1 : ℝ), (1 : ℝ)) := by
      ext <;> simp [add_comm]
    rw [hdecomp, map_add, map_smul, smul_eq_mul]
    have hdiv := (div_le_iff₀ hpos).1 (le_max_right (0 : ℝ) ((z + 1 - φ (0, 1)) / φ (1, 1)))
    linarith

/-- Explicit witness disproving the domain condition `u', v' \le 0` printed in Example 1:
`\varphi_0(u, v) = -2u + v` satisfies `0 < \varphi_0(0, 1)` (hence not both `\varphi_0(1, 0) \le 0`
and `\varphi_0(0, 1) \le 0`), yet `\delta_A^\star(\varphi_0) = 1 \ne \top`. -/
theorem example1_disproof_conj_erealIndicator_domain :
    let φ₀ : WeakDual ℝ (ℝ × ℝ) :=
      StrongDual.toWeakDual
        (-2 • ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ)
    0 < φ₀ (0, 1) ∧ ¬ (φ₀ (1, 0) ≤ 0 ∧ φ₀ (0, 1) ≤ 0) ∧
      fenchelConjugate (weakDualPairing ℝ (ℝ × ℝ)).flip
          (erealIndicator (solutionSet univ example1F_)) φ₀ = (1 : EReal) ∧
        fenchelConjugate (weakDualPairing ℝ (ℝ × ℝ)).flip
          (erealIndicator (solutionSet univ example1F_)) φ₀ ≠ ⊤ := by
  dsimp only
  set φ₀ : WeakDual ℝ (ℝ × ℝ) :=
    StrongDual.toWeakDual
      (-2 • ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ)
  have heval (x : ℝ × ℝ) : φ₀ x = -2 * x.1 + x.2 := by
    dsimp only [φ₀]
    rw [StrongDual.toWeakDual_apply]
    simp
  have h10 : φ₀ (1, 0) = -2 := by rw [heval]; norm_num
  have h01 : φ₀ (0, 1) = 1 := by rw [heval]; norm_num
  have h11 : φ₀ (1, 1) = -1 := by rw [heval]; norm_num
  have hconj : fenchelConjugate (weakDualPairing ℝ (ℝ × ℝ)).flip
      (erealIndicator (solutionSet univ example1F_)) φ₀ = (1 : EReal) := by
    rw [example1_fenchelConjugate_erealIndicator_solutionSet, ite_eq_left (by linarith), h01]
    norm_cast
  exact ⟨by linarith, fun h ↦ by linarith [h.2], hconj, hconj ▸ EReal.coe_ne_top 1⟩

/-- Negation of the universally quantified formula `\delta_A^\star(u', v') = v'` for `u', v' \le 0`
printed in Example 1, derived from `example1_disproof_conj_erealIndicator_domain`. -/
theorem example1_conj_erealIndicator_domain_false :
    ¬ ∀ φ : WeakDual ℝ (ℝ × ℝ),
      fenchelConjugate (weakDualPairing ℝ (ℝ × ℝ)).flip
          (erealIndicator (solutionSet univ example1F_)) φ =
        if φ (1, 0) ≤ 0 ∧ φ (0, 1) ≤ 0 then (φ (0, 1) : EReal) else ⊤ := by
  intro hall
  have hw := example1_disproof_conj_erealIndicator_domain
  dsimp only at hw
  rcases hw with ⟨_, hnot, hval, _⟩
  have hspec := hall
    (StrongDual.toWeakDual
      (-2 • ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ))
  rw [hval, ite_eq_right hnot] at hspec
  exact EReal.coe_ne_top 1 hspec

/-! ### Characteristic cone, Farkas–Minkowski property, and failure of Eq. (3.1) -/

/-- Exact description of the characteristic cone `K` in Example 1:
`K = \{(\varphi, r) \mid \varphi(1, 1) \le 0 \land \varphi(0, 1) \le r\}`. -/
theorem example1_charCone_eq :
    charCone univ example1F_ =
      {p : WeakDual ℝ (ℝ × ℝ) × ℝ | p.1 (1, 1) ≤ 0 ∧ p.1 (0, 1) ≤ p.2} := by
  let Econe : Set (WeakDual ℝ (ℝ × ℝ) × ℝ) :=
    {p : WeakDual ℝ (ℝ × ℝ) × ℝ | p.1 (1, 1) ≤ 0 ∧ p.1 (0, 1) ≤ p.2}
  let Kcone : PointedCone ℝ (WeakDual ℝ (ℝ × ℝ) × ℝ) :=
    { carrier := Econe
      zero_mem' := by
        refine ⟨?_, ?_⟩ <;> change (0 : ℝ) ≤ 0 <;> exact le_rfl
      add_mem' := fun {p q} hp hq ↦ by
        simp only [Econe, mem_ofPred_eq, Prod.fst_add, Prod.snd_add] at hp hq ⊢
        exact ⟨add_nonpos hp.1 hq.1, add_le_add hp.2 hq.2⟩
      smul_mem' := fun ⟨c, hc⟩ {p} hp ↦ by
        simp only [Econe, mem_ofPred_eq] at hp ⊢
        rw [← Nonneg.coe_smul]
        simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, WeakDual.real_smul_apply]
        exact ⟨mul_nonpos_of_nonneg_of_nonpos hc hp.1, mul_le_mul_of_nonneg_left hp.2 hc⟩ }
  have hepi_univ : {p : WeakDual ℝ (ℝ × ℝ) × ℝ |
        fenchelConjugate (weakDualPairing ℝ (ℝ × ℝ)).flip (erealIndicator univ) p.1 ≤
          (p.2 : EReal)} =
      {(0 : WeakDual ℝ (ℝ × ℝ))} ×ˢ Ici (0 : ℝ) := by
    rw [erealIndicator_univ, epigraph_fenchelConjugate_zero_weakDualPairing]
  have hepi_union : epiUnion example1F_ = Econe := by
    ext ⟨φ, r⟩
    rw [mem_epiUnion_iff]
    constructor
    · rintro ⟨_, hle⟩
      rw [example1F_eq, example1F1_eq_erealIndicator_solutionSet,
        example1_fenchelConjugate_erealIndicator_solutionSet] at hle
      by_cases hφ : φ (1, 1) ≤ 0
      · rw [ite_eq_left hφ, EReal.coe_le_coe_iff] at hle
        exact ⟨hφ, hle⟩
      · rw [ite_eq_right hφ, top_le_iff] at hle
        exact absurd hle (EReal.coe_ne_top r)
    · rintro ⟨h1, h2⟩
      refine ⟨(), ?_⟩
      rw [example1F_eq, example1F1_eq_erealIndicator_solutionSet,
        example1_fenchelConjugate_erealIndicator_solutionSet, ite_eq_left h1, EReal.coe_le_coe_iff]
      exact h2
  have hunion : ({p : WeakDual ℝ (ℝ × ℝ) × ℝ |
        fenchelConjugate (weakDualPairing ℝ (ℝ × ℝ)).flip (erealIndicator univ) p.1 ≤
          (p.2 : EReal)} ∪
      epiUnion example1F_) = Econe := by
    rw [hepi_univ, hepi_union]
    refine union_eq_self_of_subset_left ?_
    rintro ⟨φ, r⟩ hmem
    simp only [mem_prod, mem_singleton_iff, mem_Ici] at hmem
    rcases hmem with ⟨rfl, hr⟩
    refine ⟨?_, ?_⟩
    · change (0 : ℝ) ≤ 0
      exact le_rfl
    · change (0 : ℝ) ≤ r
      exact hr
  rw [charCone_def, hunion]
  change (PointedCone.hull ℝ (Kcone : Set (WeakDual ℝ (ℝ × ℝ) × ℝ)) :
      Set (WeakDual ℝ (ℝ × ℝ) × ℝ)) = Econe
  rw [show PointedCone.hull ℝ (Kcone : Set (WeakDual ℝ (ℝ × ℝ) × ℝ)) = Kcone from
    Submodule.span_eq Kcone]
  rfl

/-- The constraint system of Example 1 satisfies the Farkas–Minkowski condition. -/
theorem example1_isFarkasMinkowski : IsFarkasMinkowski univ example1F_ := by
  rw [isFarkasMinkowski_iff]
  refine ⟨⟨(0, 1), ?_⟩, ?_⟩
  · rw [example1_solutionSet_eq_setOf, mem_ofPred_eq]
    exact ⟨le_rfl, by norm_num⟩
  · rw [example1_charCone_eq]
    have hset : {p : WeakDual ℝ (ℝ × ℝ) × ℝ | p.1 (1, 1) ≤ 0 ∧ p.1 (0, 1) ≤ p.2} =
        {p : WeakDual ℝ (ℝ × ℝ) × ℝ | p.1 (1, 1) ≤ 0} ∩
          {p : WeakDual ℝ (ℝ × ℝ) × ℝ | p.1 (0, 1) ≤ p.2} := by
      ext p; simp
    rw [hset]
    exact (isClosed_le ((WeakDual.eval_continuous (𝕜 := ℝ) (1, 1)).comp continuous_fst)
        continuous_const).inter
      (isClosed_le ((WeakDual.eval_continuous (𝕜 := ℝ) (0, 1)).comp continuous_fst) continuous_snd)

/-- In Example 1, `A \cap \mathrm{dom}\, f = \emptyset`. -/
theorem example1_solutionSet_inter_dom_empty :
    solutionSet univ example1F_ ∩ {x : ℝ × ℝ | example1F x ≠ ⊤} = ∅ := by
  rw [example1_solutionSet_eq_setOf, eq_empty_iff_forall_notMem]
  rintro x ⟨hxA, hxf⟩
  rw [mem_ofPred_eq] at hxA hxf
  by_cases hmem : 0 ≤ x.1 ∧ 0 ≤ x.2 ∧ x.2 = x.1
  · linarith [hxA.2, hmem.2.2]
  · exact hxf (example1F_of_notMem hmem)

/-- Every `\alpha \in \mathbb{R}` satisfies Eq. (2.10): `\alpha \le f(x)` for all `x \in A` and
`(0, -\alpha) \in \mathrm{epi}\,(f + \delta_A)^\star`. -/
theorem example1_ineq_forall_alpha :
    ∀ α : ℝ,
      (∀ x ∈ solutionSet univ example1F_, (α : EReal) ≤ example1F x) ∧
        ((0 : WeakDual ℝ (ℝ × ℝ)), -α) ∈
          {p : WeakDual ℝ (ℝ × ℝ) × ℝ |
            fenchelConjugate (weakDualPairing ℝ (ℝ × ℝ)).flip
              (example1F + erealIndicator (solutionSet univ example1F_)) p.1 ≤ (p.2 : EReal)} := by
  intro α
  have hineq : ∀ x ∈ solutionSet univ example1F_, (α : EReal) ≤ example1F x := by
    intro x hx
    have hnot : x ∉ {z : ℝ × ℝ | example1F z ≠ ⊤} := by
      intro hxdom
      have hmem : x ∈ solutionSet univ example1F_ ∩ {z : ℝ × ℝ | example1F z ≠ ⊤} := ⟨hx, hxdom⟩
      rw [example1_solutionSet_inter_dom_empty] at hmem
      exact hmem
    rw [mem_ofPred_eq, not_not] at hnot
    rw [hnot]
    exact le_top
  exact ⟨hineq, (ineq_zero_iff_mem_epigraph (C := univ) (f_ := example1F_)
    example1F_ne_bot α).1 hineq⟩

/-- Conjugate of the objective `f` in Example 1:
`f^\star(\varphi) = \delta_{\{\psi \mid \psi(1, 1) \le -1\}}(\varphi)`. -/
theorem example1_fenchelConjugate_F (φ : WeakDual ℝ (ℝ × ℝ)) :
    fenchelConjugate (weakDualPairing ℝ (ℝ × ℝ)).flip example1F φ =
      erealIndicator {ψ : WeakDual ℝ (ℝ × ℝ) | ψ (1, 1) ≤ -1} φ := by
  by_cases hφ : φ (1, 1) ≤ -1
  · have hmem : φ ∈ {ψ : WeakDual ℝ (ℝ × ℝ) | ψ (1, 1) ≤ -1} := hφ
    rw [erealIndicator_of_mem hmem]
    refine le_antisymm (fenchelConjugate_le _ fun x ↦ ?_) ?_
    · by_cases hx : 0 ≤ x.1 ∧ 0 ≤ x.2 ∧ x.2 = x.1
      · rw [example1F_of_mem hx, weakDualPairing_flip_apply, ← EReal.coe_sub,
          ← EReal.coe_zero, EReal.coe_le_coe_iff]
        have hval : φ x = x.1 * φ (1, 1) := by
          conv_lhs => rw [show x = x.1 • ((1 : ℝ), (1 : ℝ)) from by ext <;> simp [hx.2.2]]
          rw [map_smul, smul_eq_mul]
        rw [hval]
        have h1 : φ (1, 1) + 1 ≤ 0 := by linarith
        have hm := mul_nonpos_of_nonneg_of_nonpos hx.1 h1
        linarith
      · rw [example1F_of_notMem hx, EReal.sub_top]
        exact bot_le
    · have hsub := sub_le_fenchelConjugate (weakDualPairing ℝ (ℝ × ℝ)).flip example1F (0, 0) φ
      rw [example1F_of_mem (p := ((0 : ℝ), (0 : ℝ))) ⟨le_rfl, le_rfl, rfl⟩,
        weakDualPairing_flip_apply, show ((0 : ℝ), (0 : ℝ)) = 0 from rfl, map_zero] at hsub
      simpa using hsub
  · have hnot : φ ∉ {ψ : WeakDual ℝ (ℝ × ℝ) | ψ (1, 1) ≤ -1} := hφ
    rw [erealIndicator_of_notMem hnot]
    have hpos : 0 < φ (1, 1) + 1 := by linarith
    refine top_le_iff.1 (EReal.ge_of_forall_gt_iff_ge.1 fun z _ ↦ ?_)
    set u : ℝ := max 0 ((z + 1) / (φ (1, 1) + 1))
    have hu_nn : 0 ≤ u := le_max_left _ _
    have hsub := sub_le_fenchelConjugate (weakDualPairing ℝ (ℝ × ℝ)).flip example1F (u, u) φ
    rw [example1F_of_mem (p := (u, u)) ⟨hu_nn, hu_nn, rfl⟩, weakDualPairing_flip_apply,
      ← EReal.coe_sub] at hsub
    refine le_trans (EReal.coe_le_coe_iff.2 ?_) hsub
    have hval : φ (u, u) = u * φ (1, 1) := by
      rw [show (u, u) = u • ((1 : ℝ), (1 : ℝ)) from Prod.ext (by simp) (by simp),
        map_smul, smul_eq_mul]
    rw [hval]
    have hdiv := (div_le_iff₀ hpos).1 (le_max_right (0 : ℝ) ((z + 1) / (φ (1, 1) + 1)))
    dsimp only
    linarith

/-- Support-function values at `((1, 1), 0)` in Example 1:
`\delta_{\mathrm{epi}\, f^\star}^\star((1, 1), 0) = -1` and `\delta_K^\star((1, 1), 0) = 0`. -/
theorem example1_support_values_at_110 :
    fenchelConjugate (prodPairing (weakDualPairing ℝ (ℝ × ℝ)).flip).flip
        (erealIndicator
          {p : WeakDual ℝ (ℝ × ℝ) × ℝ |
            fenchelConjugate (weakDualPairing ℝ (ℝ × ℝ)).flip example1F p.1 ≤ (p.2 : EReal)})
        ((1, 1), 0) = (-1 : EReal) ∧
      fenchelConjugate (prodPairing (weakDualPairing ℝ (ℝ × ℝ)).flip).flip
        (erealIndicator (charCone univ example1F_)) ((1, 1), 0) = (0 : EReal) := by
  constructor
  · rw [fenchelConjugate_erealIndicator_epigraph_fenchelConjugate_of_zero]
    have hdom : {φ : WeakDual ℝ (ℝ × ℝ) |
          fenchelConjugate (weakDualPairing ℝ (ℝ × ℝ)).flip example1F φ ≠ ⊤} =
        {ψ : WeakDual ℝ (ℝ × ℝ) | ψ (1, 1) ≤ -1} := by
      ext ψ
      rw [mem_ofPred_eq, mem_ofPred_eq, example1_fenchelConjugate_F]
      by_cases hψ : ψ (1, 1) ≤ -1
      · have hmem : ψ ∈ {η : WeakDual ℝ (ℝ × ℝ) | η (1, 1) ≤ -1} := hψ
        simp [hψ]
      · have hnot : ψ ∉ {η : WeakDual ℝ (ℝ × ℝ) | η (1, 1) ≤ -1} := hψ
        simp [hψ]
    rw [hdom]
    refine le_antisymm (fenchelConjugate_le _ fun ψ ↦ ?_) ?_
    · by_cases hψ : ψ (1, 1) ≤ -1
      · have hmem : ψ ∈ {η : WeakDual ℝ (ℝ × ℝ) | η (1, 1) ≤ -1} := hψ
        rw [erealIndicator_of_mem hmem, sub_zero, weakDualPairing_apply]
        change (ψ (1, 1) : EReal) ≤ ((-1 : ℝ) : EReal)
        exact EReal.coe_le_coe_iff.2 hψ
      · have hnot : ψ ∉ {η : WeakDual ℝ (ℝ × ℝ) | η (1, 1) ≤ -1} := hψ
        rw [erealIndicator_of_notMem hnot, EReal.sub_top]
        exact bot_le
    · let ψ₀ : WeakDual ℝ (ℝ × ℝ) := StrongDual.toWeakDual (-ContinuousLinearMap.fst ℝ ℝ ℝ)
      have hψ₀_eval : ψ₀ (1, 1) = -1 := by
        dsimp only [ψ₀]
        rw [StrongDual.toWeakDual_apply]
        simp
      have hψ₀_mem : ψ₀ ∈ {η : WeakDual ℝ (ℝ × ℝ) | η (1, 1) ≤ -1} := by
        rw [mem_ofPred_eq, hψ₀_eval]
      have hsub := sub_le_fenchelConjugate (weakDualPairing ℝ (ℝ × ℝ))
        (erealIndicator {η : WeakDual ℝ (ℝ × ℝ) | η (1, 1) ≤ -1}) ψ₀ (1, 1)
      rw [erealIndicator_of_mem hψ₀_mem, sub_zero, weakDualPairing_apply, hψ₀_eval] at hsub
      exact hsub
  · refine le_antisymm (fenchelConjugate_le _ fun p ↦ ?_) ?_
    · by_cases hp : p ∈ charCone univ example1F_
      · rw [erealIndicator_of_mem hp, sub_zero, LinearMap.flip_apply, prodPairing_apply,
          weakDualPairing_flip_apply, zero_mul, add_zero, ← EReal.coe_zero, EReal.coe_le_coe_iff]
        rw [example1_charCone_eq, mem_ofPred_eq] at hp
        exact hp.1
      · rw [erealIndicator_of_notMem hp, EReal.sub_top]
        exact bot_le
    · have hsub := sub_le_fenchelConjugate (prodPairing (weakDualPairing ℝ (ℝ × ℝ)).flip).flip
        (erealIndicator (charCone univ example1F_)) (0 : WeakDual ℝ (ℝ × ℝ) × ℝ) ((1, 1), 0)
      simpa [erealIndicator_of_mem (zero_mem_charCone univ example1F_), LinearMap.flip_apply,
        prodPairing_apply, weakDualPairing_flip_apply] using hsub

/-- Eq. (3.2) in Example 3.1 at `(1, 1, 0)`: for every `\alpha \in \mathbb{R}`,
`\delta_{\mathrm{epi}\, f^\star + K}^\star(1, 1, 0) = -1 < 0 = -\alpha \cdot 0`. -/
theorem example1_eq2nw (α : ℝ) :
    fenchelConjugate (prodPairing (weakDualPairing ℝ (ℝ × ℝ)).flip).flip
        (erealIndicator
          ({p : WeakDual ℝ (ℝ × ℝ) × ℝ |
              fenchelConjugate (weakDualPairing ℝ (ℝ × ℝ)).flip example1F p.1 ≤ (p.2 : EReal)} +
            charCone univ example1F_))
        ((1, 1), 0) <
      (((-α : ℝ) * (0 : ℝ) : ℝ) : EReal) := by
  rw [fenchelConjugate_erealIndicator_add, example1_support_values_at_110.1,
    example1_support_values_at_110.2, add_zero, mul_zero, EReal.coe_zero]
  exact EReal.coe_lt_coe_iff.2 (by norm_num)

/-- Eq. (3.1) in Example 3.1: for every `\alpha \in \mathbb{R}`,
`(0, -\alpha) \notin w^\ast\text{-}\mathrm{cl}\,(\mathrm{epi}\, f^\star + K)`. -/
theorem example1_not_mem_closure_epigraph_add_charCone :
    ∀ α : ℝ,
      ((0 : WeakDual ℝ (ℝ × ℝ)), -α) ∉
        closure
          ({p : WeakDual ℝ (ℝ × ℝ) × ℝ |
              fenchelConjugate (weakDualPairing ℝ (ℝ × ℝ)).flip example1F p.1 ≤ (p.2 : EReal)} +
            charCone univ example1F_) := by
  intro α hmem
  let E : Set (WeakDual ℝ (ℝ × ℝ) × ℝ) :=
    {p : WeakDual ℝ (ℝ × ℝ) × ℝ |
      fenchelConjugate (weakDualPairing ℝ (ℝ × ℝ)).flip example1F p.1 ≤ (p.2 : EReal)}
  have hconv : Convex ℝ (E + charCone univ example1F_) :=
    (convex_epigraph_fenchelConjugate (weakDualPairing ℝ (ℝ × ℝ)).flip example1F).add
      (convex_charCone univ example1F_)
  change ((0 : WeakDual ℝ (ℝ × ℝ)), -α) ∈ closure (E + charCone univ example1F_) at hmem
  rw [← hconv.convexHull_eq, closure_convexHull_weakDual_prod_eq_setOf_le] at hmem
  have hle := hmem ((1, 1), 0)
  rw [fenchelConjugate_erealIndicator_add] at hle
  have hsup := example1_support_values_at_110
  rw [hsup.1, hsup.2, add_zero] at hle
  have h0 : ((((0 : WeakDual ℝ (ℝ × ℝ)) (1, 1) + (-α) * 0 : ℝ) : EReal)) = (0 : EReal) := by
    change (((0 : ℝ) + (-α) * 0 : ℝ) : EReal) = (0 : EReal)
    simp
  rw [h0] at hle
  have hle' : ((0 : ℝ) : EReal) ≤ ((-1 : ℝ) : EReal) := by simpa using hle
  rw [EReal.coe_le_coe_iff] at hle'
  linarith

/-! ### Recession-cone witness for Remark 2 -/

/-- Witness supporting Remark 4.4: `d = (1, 1)` belongs to the recession cone `A^\infty`
and satisfies `f^\infty(1, 1) = -1`. -/
theorem example1_recession_witness :
    ((1 : ℝ), (1 : ℝ)) ∈ (Set.recessionCone ℝ (solutionSet univ example1F_) : Set (ℝ × ℝ)) ∧
      recessionFun example1F (1, 1) = (-1 : EReal) := by
  refine ⟨?_, le_antisymm ?_ ?_⟩
  · rw [SetLike.mem_coe, Set.mem_recessionCone]
    intro x hx t ht
    rw [example1_solutionSet_eq_setOf, mem_ofPred_eq] at hx ⊢
    simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, smul_eq_mul, mul_one]
    exact ⟨add_nonneg hx.1 ht, by linarith [hx.2]⟩
  · rw [recessionFun_le_iff]
    intro x hx_top _ t ht
    have hx_mem : 0 ≤ x.1 ∧ 0 ≤ x.2 ∧ x.2 = x.1 := by
      by_contra hnot
      exact hx_top (example1F_of_notMem hnot)
    have hxt_mem : 0 ≤ (x + t • ((1 : ℝ), (1 : ℝ))).1 ∧
        0 ≤ (x + t • ((1 : ℝ), (1 : ℝ))).2 ∧
        (x + t • ((1 : ℝ), (1 : ℝ))).2 = (x + t • ((1 : ℝ), (1 : ℝ))).1 := by
      simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, smul_eq_mul, mul_one]
      exact ⟨add_nonneg hx_mem.1 ht.le, add_nonneg hx_mem.2.1 ht.le, by linarith [hx_mem.2.2]⟩
    rw [example1F_of_mem hxt_mem, example1F_of_mem hx_mem, EReal.toReal_coe]
    change ((t⁻¹ : ℝ) : EReal) * ((-(x + t • ((1 : ℝ), (1 : ℝ))).1 : ℝ) - (-x.1 : ℝ)) ≤
      ((-1 : ℝ) : EReal)
    simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, mul_one, ← EReal.coe_sub,
      ← EReal.coe_mul, EReal.coe_le_coe_iff]
    have hcalc : t⁻¹ * (-(x.1 + t) - -x.1) = -1 := by
      field_simp [ht.ne']
      ring
    linarith
  · have hstep := mul_sub_toReal_le_recessionFun (f := example1F) (x := (0, 0)) (d := (1, 1))
      (by simp) (example1F_ne_bot _) zero_lt_one
    rw [example1F_of_mem (p := ((0 : ℝ), (0 : ℝ))) ⟨le_rfl, le_rfl, rfl⟩] at hstep
    simpa [example1F_of_mem (p := ((1 : ℝ), (1 : ℝ))) ⟨zero_le_one, zero_le_one, rfl⟩] using hstep

/-- Verification of Remark 4.4: condition `(v)` of Theorem 4.10 holds in Example 3.1 with
`x^\ast = 0` and `d = (1, 1)`. -/
theorem example1_remark2 :
    ((1 : ℝ), (1 : ℝ)) ∈ (Set.recessionCone ℝ (solutionSet univ example1F_) : Set (ℝ × ℝ)) ∧
      recessionFun example1F (1, 1) < (((0 : WeakDual ℝ (ℝ × ℝ)) (1, 1) : ℝ) : EReal) := by
  refine ⟨example1_recession_witness.1, ?_⟩
  rw [example1_recession_witness.2]
  change ((-1 : ℝ) : EReal) < ((0 : ℝ) : EReal)
  exact EReal.coe_lt_coe_iff.2 (by norm_num)

end Papers.arxiv_2305_18749

end
end
