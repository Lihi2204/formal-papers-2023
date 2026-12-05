module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xi Chen, Cassandra Marcussen, "Uniformity
   Testing over Hypergrids with Subcube Conditioning", arXiv:2302.09013 (v1),
   https://arxiv.org/abs/2302.09013. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_09013.GraphOrientation

/-!
# Counterexamples to Section 4.5 Case 2 Claims

Formal counterexamples on genuine `PMF (Hypergrid m)` carriers refuting two false claims in
Section 4.5 (`Case_2_section`) of Xi Chen and Cassandra Marcussen, *"Uniformity Testing over
Hypergrids with Subcube Conditioning"* (`arXiv:2302.09013v1`), under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

- `erratum_lemma3_12_false` (Lemma `\ref{Lemma3.12}`, `main.tex:1286-1289`): exhibits an explicit
  distribution on $\mathbb{Z}_2 \times \mathbb{Z}_6 \times \mathbb{Z}_6$ where every punctured
  conditioning along coordinate $0$ has squared bias norm $10 < 21/2 = \gamma / m^{2\kappa+2}$,
  yet the unpunctured remaining coordinates have squared bias sum $45/4 = 11.25 \ge 21/2$,
  refuting the claimed linearity of pairwise coordinate bias $\mu_j^{c,d}$ under mixtures.
- `erratum_case2_subtraction_bound_false` (`main.tex:1374` and `main.tex:1377`): constructs an
  explicit distribution on $\mathbb{Z}_4^{300}$ whose actual scale-$1$ greedy-peeling digraph
  `scaleDigraph 4 ℓ 1` has disjoint sets $A, B$ with $2 \le \mathrm{outdeg}(z) \le 4$ on $A$
  such that the subtracted probability equals $2/1202 > (80/300) \cdot \Pr[B]$ and the Event $E$
  probability equals $0 < (\Pr[A] - (1 + 4 \cdot 4^3)\Pr[B]) \cdot 2 / (300 \cdot 4)$, refuting
  the upper bound obtained by summing incoming arcs across distinct coordinate-dependent targets
  $w^{(i) \to b}$.

## Main declarations

- `Papers.arxiv_2302_09013.erratum_lemma3_12_false`
- `Papers.arxiv_2302_09013.erratum_case2_subtraction_bound_false`

## Source correspondence

- Section 4.5, Lemma `\ref{Lemma3.12}` (`main.tex:1286-1289`): `erratum_lemma3_12_false`
- Section 4.5 (`main.tex:1331, 1336, 1346, 1374, 1377`): `erratum_case2_subtraction_bound_false`

## Formalization Notes

Both declarations formalize genuine-carrier counterexamples demonstrating that Lemma 3.12 and the
Section 4.5 subtraction bound in `arXiv:2302.09013v1` are mathematically false as stated.
-/

public section

namespace Papers.arxiv_2302_09013

open Finset ProbabilityTheory
open scoped BigOperators

/-! ### 1. Counterexample to Lemma 3.12 (`erratum_lemma3_12_false`) -/

section Lemma312Counterexample

private abbrev m3 : Fin 3 → ℕ
  | 0 => 2
  | 1 => 6
  | 2 => 6

private lemma m3_neZero (i : Fin 3) : NeZero (m3 i) := by
  fin_cases i <;> exact ⟨by decide⟩

private local instance instNeZeroM3 (i : Fin 3) : NeZero (m3 i) := m3_neZero i

private lemma validSideLengths_m3 : ValidSideLengths m3 :=
  validSideLengths_iff.mpr fun i ↦ by fin_cases i <;> decide

private lemma maxSide_m3 : maxSide m3 = 6 := by
  rw [maxSide_def]
  decide

private def hypergridM3Equiv : Hypergrid m3 ≃ ZMod 2 × ZMod 6 × ZMod 6 where
  toFun x := (x 0, x 1, x 2)
  invFun t
    | 0 => t.1
    | 1 => t.2.1
    | 2 => t.2.2
  left_inv x := by
    ext i
    fin_cases i <;> rfl
  right_inv _ := rfl

private noncomputable def p1Weight (x : Hypergrid m3) : ℝ :=
  if (x 0 = 0 ∧ x 1 = 0) ∨ (x 0 = 1 ∧ x 2 = 0) then 1 / 12 else 0

private lemma zmod2_ne : (0 : ZMod 2) ≠ 1 := by decide

private lemma isProbDist_p1Weight : IsProbDist p1Weight := by
  refine ⟨fun x ↦ by dsimp [p1Weight]; split_ifs <;> norm_num, ?_⟩
  rw [← hypergridM3Equiv.symm.sum_comp, Fintype.sum_prod_type]
  change ∑ x : Fin 2, ∑ y : ZMod 6 × ZMod 6, p1Weight (hypergridM3Equiv.symm (x, y)) = 1
  rw [Fin.sum_univ_two]
  simp only [hypergridM3Equiv, Equiv.coe_fn_symm_mk, p1Weight, Fintype.sum_prod_type]
  have h01 : ¬ ((0 : ZMod 2) = 1) := zmod2_ne
  have h10 : ¬ ((1 : ZMod 2) = 0) := zmod2_ne.symm
  have hsum0 : ∑ b : ZMod 6, ∑ c : ZMod 6,
      (if ((0 : ZMod 2) = 0 ∧ b = 0) ∨ ((0 : ZMod 2) = 1 ∧ c = 0) then (1 / 12 : ℝ) else 0) =
      1 / 2 := by
    simp only [true_and, h01, false_and, or_false]
    simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    rw [Finset.sum_eq_single (0 : ZMod 6)]
    · norm_num
    · intro b _ hb; simp [hb]
    · intro h; exact absurd (mem_univ _) h
  have hsum1 : ∑ b : ZMod 6, ∑ c : ZMod 6,
      (if ((1 : ZMod 2) = 0 ∧ b = 0) ∨ ((1 : ZMod 2) = 1 ∧ c = 0) then (1 / 12 : ℝ) else 0) =
      1 / 2 := by
    simp only [h10, false_and, true_and, false_or]
    trans ∑ _b : ZMod 6, (1 / 12 : ℝ)
    · refine Finset.sum_congr rfl fun _ _ ↦ ?_
      rw [Finset.sum_eq_single (0 : ZMod 6)]
      · simp
      · intro c _ hc; simp [hc]
      · intro h; exact absurd (mem_univ _) h
    · simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
      norm_num
  change (∑ b : ZMod 6, ∑ c : ZMod 6,
    if ((0 : ZMod 2) = 0 ∧ b = 0) ∨ ((0 : ZMod 2) = 1 ∧ c = 0) then (1 / 12 : ℝ) else 0) +
    (∑ b : ZMod 6, ∑ c : ZMod 6,
    if ((1 : ZMod 2) = 0 ∧ b = 0) ∨ ((1 : ZMod 2) = 1 ∧ c = 0) then (1 / 12 : ℝ) else 0) = 1
  rw [hsum0, hsum1]
  norm_num

private noncomputable def p1 : PMF (Hypergrid m3) :=
  isProbDist_p1Weight.toPMF

private lemma toProbDist_p1 (x : Hypergrid m3) : p1.toProbDist x = p1Weight x :=
  isProbDist_p1Weight.toReal_toPMF_apply x

private lemma sum_sq_bias_twoVal_zmod6 (α β : ℝ) :
    ∑ c : ZMod 6, ∑ d : ZMod 6,
      (((if c = 0 then α else β) - (if d = 0 then α else β)) /
        ((if c = 0 then α else β) + (if d = 0 then α else β))) ^ 2 =
      10 * ((α - β) / (α + β)) ^ 2 := by
  have hcard : (univ.erase (0 : ZMod 6)).card = 5 := by
    rw [Finset.card_erase_of_mem (mem_univ 0), Finset.card_univ, ZMod.card]
  rw [← Finset.add_sum_erase _ _ (mem_univ (0 : ZMod 6))]
  have hc0 : ∑ d : ZMod 6,
      (((if (0 : ZMod 6) = 0 then α else β) - (if d = 0 then α else β)) /
        ((if (0 : ZMod 6) = 0 then α else β) + (if d = 0 then α else β))) ^ 2 =
      5 * ((α - β) / (α + β)) ^ 2 := by
    rw [← Finset.add_sum_erase _ _ (mem_univ (0 : ZMod 6))]
    simp only [↓reduceIte, sub_self, zero_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_add]
    have hcongr : ∑ d ∈ univ.erase (0 : ZMod 6),
        ((α - (if d = 0 then α else β)) / (α + (if d = 0 then α else β))) ^ 2 =
        ∑ _d ∈ univ.erase (0 : ZMod 6), ((α - β) / (α + β)) ^ 2 := by
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      have hd0 : d ≠ 0 := (Finset.mem_erase.mp hd).1
      simp [hd0]
    rw [hcongr, Finset.sum_const, hcard, nsmul_eq_mul]
    norm_num
  have hcne : ∑ c ∈ univ.erase (0 : ZMod 6), ∑ d : ZMod 6,
      (((if c = 0 then α else β) - (if d = 0 then α else β)) /
        ((if c = 0 then α else β) + (if d = 0 then α else β))) ^ 2 =
      5 * ((α - β) / (α + β)) ^ 2 := by
    have hcongr : ∀ c ∈ univ.erase (0 : ZMod 6),
        ∑ d : ZMod 6,
          (((if c = 0 then α else β) - (if d = 0 then α else β)) /
            ((if c = 0 then α else β) + (if d = 0 then α else β))) ^ 2 =
          ((α - β) / (α + β)) ^ 2 := by
      intro c hc
      have hc0' : c ≠ 0 := (Finset.mem_erase.mp hc).1
      rw [← Finset.add_sum_erase _ _ (mem_univ (0 : ZMod 6))]
      have hrest : ∑ d ∈ univ.erase (0 : ZMod 6),
          (((if c = 0 then α else β) - (if d = 0 then α else β)) /
            ((if c = 0 then α else β) + (if d = 0 then α else β))) ^ 2 = 0 := by
        refine Finset.sum_eq_zero fun d hd ↦ ?_
        have hd0 : d ≠ 0 := (Finset.mem_erase.mp hd).1
        simp [hc0', hd0]
      rw [hrest, add_zero]
      simp only [hc0', ↓reduceIte]
      rw [add_comm β α, show β - α = -(α - β) by ring, neg_div, neg_sq]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, hcard, nsmul_eq_mul]
    norm_num
  rw [hc0, hcne]
  ring

private def π3 : CoordSeq 3 (Fin 3) := Function.Embedding.refl (Fin 3)

private def ρPunc (a : ZMod 2) : Restriction m3 :=
  seqRestriction (punctureSeq π3 0) (coordUpdate (0 : Hypergrid m3) 0 a)

private lemma mem_stars_ρPunc_iff (a : ZMod 2) (i : Fin 3) :
    i ∈ stars (ρPunc a) ↔ i ≠ 0 := by
  simp [ρPunc, π3, stars_seqRestriction, seqSet_punctureSeq, mem_seqSet_iff]

private def starsPuncEquiv (a : ZMod 2) :
    Hypergrid (fun i : stars (ρPunc a) ↦ m3 i.1) ≃ ZMod 6 × ZMod 6 where
  toFun v :=
    (v ⟨1, (mem_stars_ρPunc_iff a 1).mpr (by decide)⟩,
     v ⟨2, (mem_stars_ρPunc_iff a 2).mpr (by decide)⟩)
  invFun t
    | ⟨0, h⟩ => absurd ((mem_stars_ρPunc_iff a 0).mp h) (by decide)
    | ⟨1, _⟩ => t.1
    | ⟨2, _⟩ => t.2
  left_inv v := by
    ext ⟨i, hi⟩
    fin_cases i
    · exact absurd ((mem_stars_ρPunc_iff a 0).mp hi) (by decide)
    · rfl
    · rfl
  right_inv _ := rfl

private lemma extendRestriction_ρPunc_symm (a : ZMod 2) (t : ZMod 6 × ZMod 6) :
    extendRestriction (ρPunc a) ((starsPuncEquiv a).symm t) =
      hypergridM3Equiv.symm (a, t) := by
  ext i
  fin_cases i
  · have h0 : ρPunc a 0 = some a := by
      simp [ρPunc, seqRestriction_def, mkRestriction_apply, seqSet_punctureSeq, π3]
    exact (extendRestriction_eq_some _ _ h0).trans rfl
  · have h1 : (1 : Fin 3) ∈ stars (ρPunc a) := (mem_stars_ρPunc_iff a 1).mpr (by decide)
    exact extendRestriction_mem_stars (ρPunc a) ((starsPuncEquiv a).symm t) ⟨1, h1⟩
  · have h2 : (2 : Fin 3) ∈ stars (ρPunc a) := (mem_stars_ρPunc_iff a 2).mpr (by decide)
    exact extendRestriction_mem_stars (ρPunc a) ((starsPuncEquiv a).symm t) ⟨2, h2⟩

private lemma subgridMass_ρPunc (a : ZMod 2) : subgridMass p1 (ρPunc a) = 1 / 2 := by
  rw [subgridMass_def, ← (starsPuncEquiv a).symm.sum_comp, Fintype.sum_prod_type]
  simp_rw [extendRestriction_ρPunc_symm, toProbDist_p1]
  fin_cases a
  · simp only [p1Weight, hypergridM3Equiv, Equiv.coe_fn_symm_mk]
    have h01 : ¬ ((0 : ZMod 2) = 1) := zmod2_ne
    change ∑ b : ZMod 6, ∑ c : ZMod 6,
      (if ((0 : ZMod 2) = 0 ∧ b = 0) ∨ ((0 : ZMod 2) = 1 ∧ c = 0) then (1 / 12 : ℝ) else 0) =
      1 / 2
    simp only [true_and, h01, false_and, or_false]
    simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    rw [Finset.sum_eq_single (0 : ZMod 6)]
    · norm_num
    · intro b _ hb; simp [hb]
    · intro h; exact absurd (mem_univ _) h
  · simp only [p1Weight, hypergridM3Equiv, Equiv.coe_fn_symm_mk]
    have h10 : ¬ ((1 : ZMod 2) = 0) := zmod2_ne.symm
    change ∑ b : ZMod 6, ∑ c : ZMod 6,
      (if ((1 : ZMod 2) = 0 ∧ b = 0) ∨ ((1 : ZMod 2) = 1 ∧ c = 0) then (1 / 12 : ℝ) else 0) =
      1 / 2
    simp only [h10, false_and, true_and, false_or]
    trans ∑ _b : ZMod 6, (1 / 12 : ℝ)
    · refine Finset.sum_congr rfl fun _ _ ↦ ?_
      rw [Finset.sum_eq_single (0 : ZMod 6)]
      · simp
      · intro c _ hc; simp [hc]
      · intro h; exact absurd (mem_univ _) h
    · simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
      norm_num

private lemma coordMarginal_ρPunc_zero_1 (c : ZMod 6) :
    coordMarginal (condPMF p1 (ρPunc 0))
      ⟨1, (mem_stars_ρPunc_iff 0 1).mpr (by decide)⟩ c = if c = 0 then 1 else 0 := by
  rw [coordMarginal_eq_sum_filter, Finset.sum_filter, ← (starsPuncEquiv 0).symm.sum_comp,
    Fintype.sum_prod_type]
  have hmass : 0 < subgridMass p1 (ρPunc 0) := by rw [subgridMass_ρPunc]; norm_num
  have hterm (b d : ZMod 6) :
      (if (starsPuncEquiv 0).symm (b, d) ⟨1, (mem_stars_ρPunc_iff 0 1).mpr (by decide)⟩ = c
       then (condPMF p1 (ρPunc 0)).toProbDist ((starsPuncEquiv 0).symm (b, d)) else 0) =
      if b = c ∧ b = 0 then (1 / 6 : ℝ) else 0 := by
    rw [toProbDist_condPMF_of_pos p1 hmass, subgridMass_ρPunc, extendRestriction_ρPunc_symm,
      toProbDist_p1]
    change (if b = c then
        (if ((0 : ZMod 2) = 0 ∧ b = 0) ∨ ((0 : ZMod 2) = 1 ∧ d = 0) then (1 / 12 : ℝ) else 0) /
          (1 / 2)
      else 0) = if b = c ∧ b = 0 then 1 / 6 else 0
    have h01 : ¬ ((0 : ZMod 2) = 1) := zmod2_ne
    simp only [true_and, h01, false_and, or_false]
    by_cases hbc : b = c <;> by_cases hb0 : b = 0 <;> simp [hbc, hb0] <;> norm_num
  simp_rw [hterm]
  simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  rw [Finset.sum_eq_single (0 : ZMod 6)]
  · by_cases hc : c = 0
    · subst hc; norm_num
    · have hc' : (0 : ZMod 6) ≠ c := Ne.symm hc
      simp [hc, hc']
  · intro b _ hb; simp [hb]
  · intro h; exact absurd (mem_univ _) h

private lemma coordMarginal_ρPunc_zero_2 (c : ZMod 6) :
    coordMarginal (condPMF p1 (ρPunc 0))
      ⟨2, (mem_stars_ρPunc_iff 0 2).mpr (by decide)⟩ c = 1 / 6 := by
  rw [coordMarginal_eq_sum_filter, Finset.sum_filter, ← (starsPuncEquiv 0).symm.sum_comp,
    Fintype.sum_prod_type]
  have hmass : 0 < subgridMass p1 (ρPunc 0) := by rw [subgridMass_ρPunc]; norm_num
  have hterm (b d : ZMod 6) :
      (if (starsPuncEquiv 0).symm (b, d) ⟨2, (mem_stars_ρPunc_iff 0 2).mpr (by decide)⟩ = c
       then (condPMF p1 (ρPunc 0)).toProbDist ((starsPuncEquiv 0).symm (b, d)) else 0) =
      if d = c ∧ b = 0 then (1 / 6 : ℝ) else 0 := by
    rw [toProbDist_condPMF_of_pos p1 hmass, subgridMass_ρPunc, extendRestriction_ρPunc_symm,
      toProbDist_p1]
    change (if d = c then
        (if ((0 : ZMod 2) = 0 ∧ b = 0) ∨ ((0 : ZMod 2) = 1 ∧ d = 0) then (1 / 12 : ℝ) else 0) /
          (1 / 2)
      else 0) = if d = c ∧ b = 0 then 1 / 6 else 0
    have h01 : ¬ ((0 : ZMod 2) = 1) := zmod2_ne
    simp only [true_and, h01, false_and, or_false]
    by_cases hdc : d = c <;> by_cases hb0 : b = 0 <;> simp [hdc, hb0]; norm_num
  simp_rw [hterm]
  rw [Finset.sum_eq_single (0 : ZMod 6)]
  · simp
  · intro b _ hb; simp [hb]
  · intro h; exact absurd (mem_univ _) h

private lemma coordMarginal_ρPunc_one_1 (c : ZMod 6) :
    coordMarginal (condPMF p1 (ρPunc 1))
      ⟨1, (mem_stars_ρPunc_iff 1 1).mpr (by decide)⟩ c = 1 / 6 := by
  rw [coordMarginal_eq_sum_filter, Finset.sum_filter, ← (starsPuncEquiv 1).symm.sum_comp,
    Fintype.sum_prod_type]
  have hmass : 0 < subgridMass p1 (ρPunc 1) := by rw [subgridMass_ρPunc]; norm_num
  have hterm (b d : ZMod 6) :
      (if (starsPuncEquiv 1).symm (b, d) ⟨1, (mem_stars_ρPunc_iff 1 1).mpr (by decide)⟩ = c
       then (condPMF p1 (ρPunc 1)).toProbDist ((starsPuncEquiv 1).symm (b, d)) else 0) =
      if b = c ∧ d = 0 then (1 / 6 : ℝ) else 0 := by
    rw [toProbDist_condPMF_of_pos p1 hmass, subgridMass_ρPunc, extendRestriction_ρPunc_symm,
      toProbDist_p1]
    change (if b = c then
        (if ((1 : ZMod 2) = 0 ∧ b = 0) ∨ ((1 : ZMod 2) = 1 ∧ d = 0) then (1 / 12 : ℝ) else 0) /
          (1 / 2)
      else 0) = if b = c ∧ d = 0 then 1 / 6 else 0
    have h10 : ¬ ((1 : ZMod 2) = 0) := zmod2_ne.symm
    simp only [h10, false_and, true_and, false_or]
    by_cases hbc : b = c <;> by_cases hd0 : d = 0 <;> simp [hbc, hd0]; norm_num
  simp_rw [hterm]
  rw [Finset.sum_eq_single c]
  · simp
  · intro b _ hb; simp [hb]
  · intro h; exact absurd (mem_univ _) h

private lemma coordMarginal_ρPunc_one_2 (c : ZMod 6) :
    coordMarginal (condPMF p1 (ρPunc 1))
      ⟨2, (mem_stars_ρPunc_iff 1 2).mpr (by decide)⟩ c = if c = 0 then 1 else 0 := by
  rw [coordMarginal_eq_sum_filter, Finset.sum_filter, ← (starsPuncEquiv 1).symm.sum_comp,
    Fintype.sum_prod_type]
  have hmass : 0 < subgridMass p1 (ρPunc 1) := by rw [subgridMass_ρPunc]; norm_num
  have hterm (b d : ZMod 6) :
      (if (starsPuncEquiv 1).symm (b, d) ⟨2, (mem_stars_ρPunc_iff 1 2).mpr (by decide)⟩ = c
       then (condPMF p1 (ρPunc 1)).toProbDist ((starsPuncEquiv 1).symm (b, d)) else 0) =
      if d = c ∧ d = 0 then (1 / 6 : ℝ) else 0 := by
    rw [toProbDist_condPMF_of_pos p1 hmass, subgridMass_ρPunc, extendRestriction_ρPunc_symm,
      toProbDist_p1]
    change (if d = c then
        (if ((1 : ZMod 2) = 0 ∧ b = 0) ∨ ((1 : ZMod 2) = 1 ∧ d = 0) then (1 / 12 : ℝ) else 0) /
          (1 / 2)
      else 0) = if d = c ∧ d = 0 then 1 / 6 else 0
    have h10 : ¬ ((1 : ZMod 2) = 0) := zmod2_ne.symm
    simp only [h10, false_and, true_and, false_or]
    by_cases hdc : d = c <;> by_cases hd0 : d = 0 <;> simp [hdc, hd0] <;> norm_num
  simp_rw [hterm]
  have hrow (b : ZMod 6) :
      ∑ d : ZMod 6, (if d = c ∧ d = 0 then (1 / 6 : ℝ) else 0) =
        if c = 0 then 1 / 6 else 0 := by
    rw [Finset.sum_eq_single (0 : ZMod 6)]
    · by_cases hc : c = 0
      · subst hc; simp
      · have hc' : (0 : ZMod 6) ≠ c := Ne.symm hc
        simp [hc, hc']
    · intro d _ hd; simp [hd]
    · intro h; exact absurd (mem_univ _) h
  rw [Finset.sum_congr rfl fun b _ ↦ hrow b]
  simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  split_ifs <;> norm_num

private lemma biasNormSq_ρPunc (a : ZMod 2) :
    biasNormSq (condPMF p1 (ρPunc a)) = 10 := by
  rw [biasNormSq_def]
  have hstars : (univ : Finset (stars (ρPunc a))) =
      {⟨1, (mem_stars_ρPunc_iff a 1).mpr (by decide)⟩,
       ⟨2, (mem_stars_ρPunc_iff a 2).mpr (by decide)⟩} := by
    ext ⟨i, hi⟩
    simp only [mem_univ, mem_insert, mem_singleton, Subtype.mk.injEq, true_iff]
    fin_cases i
    · exact absurd ((mem_stars_ρPunc_iff a 0).mp hi) (by decide)
    · exact .inl rfl
    · exact .inr rfl
  have hne12 : (⟨1, (mem_stars_ρPunc_iff a 1).mpr (by decide)⟩ : stars (ρPunc a)) ≠
      ⟨2, (mem_stars_ρPunc_iff a 2).mpr (by decide)⟩ := by
    intro h
    have hval : (1 : Fin 3) = 2 := congrArg Subtype.val h
    exact absurd hval (by decide)
  rw [hstars, Finset.sum_pair hne12]
  fin_cases a
  · have h1 : ∑ c : ZMod 6, ∑ d : ZMod 6,
        (coordBias (condPMF p1 (ρPunc 0))
          ⟨1, (mem_stars_ρPunc_iff 0 1).mpr (by decide)⟩ c d) ^ 2 = 10 := by
      simp_rw [coordBias_def, coordMarginal_ρPunc_zero_1]
      rw [sum_sq_bias_twoVal_zmod6 1 0]
      norm_num
    have h2 : ∑ c : ZMod 6, ∑ d : ZMod 6,
        (coordBias (condPMF p1 (ρPunc 0))
          ⟨2, (mem_stars_ρPunc_iff 0 2).mpr (by decide)⟩ c d) ^ 2 = 0 := by
      simp_rw [coordBias_def, coordMarginal_ρPunc_zero_2]
      simp
    change (∑ c : ZMod 6, ∑ d : ZMod 6,
      (coordBias (condPMF p1 (ρPunc 0))
        ⟨1, (mem_stars_ρPunc_iff 0 1).mpr (by decide)⟩ c d) ^ 2) +
      (∑ c : ZMod 6, ∑ d : ZMod 6,
      (coordBias (condPMF p1 (ρPunc 0))
        ⟨2, (mem_stars_ρPunc_iff 0 2).mpr (by decide)⟩ c d) ^ 2) = 10
    rw [h1, h2, add_zero]
  · have h1 : ∑ c : ZMod 6, ∑ d : ZMod 6,
        (coordBias (condPMF p1 (ρPunc 1))
          ⟨1, (mem_stars_ρPunc_iff 1 1).mpr (by decide)⟩ c d) ^ 2 = 0 := by
      simp_rw [coordBias_def, coordMarginal_ρPunc_one_1]
      simp
    have h2 : ∑ c : ZMod 6, ∑ d : ZMod 6,
        (coordBias (condPMF p1 (ρPunc 1))
          ⟨2, (mem_stars_ρPunc_iff 1 2).mpr (by decide)⟩ c d) ^ 2 = 10 := by
      simp_rw [coordBias_def, coordMarginal_ρPunc_one_2]
      rw [sum_sq_bias_twoVal_zmod6 1 0]
      norm_num
    change (∑ c : ZMod 6, ∑ d : ZMod 6,
      (coordBias (condPMF p1 (ρPunc 1))
        ⟨1, (mem_stars_ρPunc_iff 1 1).mpr (by decide)⟩ c d) ^ 2) +
      (∑ c : ZMod 6, ∑ d : ZMod 6,
      (coordBias (condPMF p1 (ρPunc 1))
        ⟨2, (mem_stars_ρPunc_iff 1 2).mpr (by decide)⟩ c d) ^ 2) = 10
    rw [h1, h2, zero_add]

private def ρFull : Restriction m3 := seqRestriction π3 (0 : Hypergrid m3)

private lemma mem_stars_ρFull (i : Fin 3) : i ∈ stars ρFull := by
  rw [ρFull, stars_seqRestriction, mem_seqSet_iff]
  exact ⟨i, rfl⟩

private def starsFullEquiv : Hypergrid (fun i : stars ρFull ↦ m3 i.1) ≃ Hypergrid m3 where
  toFun v i := v ⟨i, mem_stars_ρFull i⟩
  invFun x i := x i.1
  left_inv _ := by ext ⟨i, hi⟩; rfl
  right_inv _ := by ext i; rfl

private lemma extendRestriction_ρFull (v : Hypergrid (fun i : stars ρFull ↦ m3 i.1)) :
    extendRestriction ρFull v = starsFullEquiv v := by
  ext i
  exact extendRestriction_mem_stars ρFull v ⟨i, mem_stars_ρFull i⟩

private lemma subgridMass_ρFull : subgridMass p1 ρFull = 1 := by
  rw [subgridMass_def]
  simp_rw [extendRestriction_ρFull]
  rw [Equiv.sum_comp starsFullEquiv (fun x ↦ p1.toProbDist x)]
  exact p1.isProbDist_toProbDist.sum_eq_one

private lemma coordMarginal_ρFull_eq (i : Fin 3) (c : ZMod (m3 i)) :
    coordMarginal (condPMF p1 ρFull) ⟨i, mem_stars_ρFull i⟩ c = coordMarginal p1 i c := by
  rw [coordMarginal_eq_sum_filter, coordMarginal_eq_sum_filter,
    Finset.sum_filter, Finset.sum_filter]
  have hmass : 0 < subgridMass p1 ρFull := by rw [subgridMass_ρFull]; norm_num
  rw [← starsFullEquiv.sum_comp]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [toProbDist_condPMF_of_pos p1 hmass, subgridMass_ρFull, div_one, extendRestriction_ρFull]
  rfl

private lemma coordMarginal_p1_1 (c : ZMod 6) :
    coordMarginal p1 1 c = if c = 0 then 7 / 12 else 1 / 12 := by
  rw [coordMarginal_eq_sum_filter, Finset.sum_filter, ← hypergridM3Equiv.symm.sum_comp,
    Fintype.sum_prod_type]
  change (∑ x : Fin 2, ∑ y : ZMod 6 × ZMod 6,
      if hypergridM3Equiv.symm (x, y) 1 = c then p1.toProbDist (hypergridM3Equiv.symm (x, y))
      else 0) = if c = 0 then 7 / 12 else 1 / 12
  rw [Fin.sum_univ_two]
  simp only [hypergridM3Equiv, Equiv.coe_fn_symm_mk, toProbDist_p1, p1Weight, Fintype.sum_prod_type]
  have h01 : ¬ ((0 : ZMod 2) = 1) := zmod2_ne
  have h10 : ¬ ((1 : ZMod 2) = 0) := zmod2_ne.symm
  have hs0 : ∑ b : ZMod 6, ∑ d : ZMod 6,
      (if b = c then
        if ((0 : ZMod 2) = 0 ∧ b = 0) ∨ ((0 : ZMod 2) = 1 ∧ d = 0) then (1 / 12 : ℝ) else 0
      else 0) = if c = 0 then 6 / 12 else 0 := by
    simp only [true_and, h01, false_and, or_false]
    rw [Finset.sum_eq_single c]
    · simp only [↓reduceIte, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
      split_ifs <;> norm_num
    · intro b _ hb; simp [hb]
    · intro h; exact absurd (mem_univ _) h
  have hs1 : ∑ b : ZMod 6, ∑ d : ZMod 6,
      (if b = c then
        if ((1 : ZMod 2) = 0 ∧ b = 0) ∨ ((1 : ZMod 2) = 1 ∧ d = 0) then (1 / 12 : ℝ) else 0
      else 0) = 1 / 12 := by
    simp only [h10, false_and, true_and, false_or]
    rw [Finset.sum_eq_single c]
    · simp
    · intro b _ hb; simp [hb]
    · intro h; exact absurd (mem_univ _) h
  change (∑ b : ZMod 6, ∑ d : ZMod 6,
    if b = c then
      if ((0 : ZMod 2) = 0 ∧ b = 0) ∨ ((0 : ZMod 2) = 1 ∧ d = 0) then (1 / 12 : ℝ) else 0
    else 0) +
    (∑ b : ZMod 6, ∑ d : ZMod 6,
    if b = c then
      if ((1 : ZMod 2) = 0 ∧ b = 0) ∨ ((1 : ZMod 2) = 1 ∧ d = 0) then (1 / 12 : ℝ) else 0
    else 0) = if c = 0 then 7 / 12 else 1 / 12
  rw [hs0, hs1]
  split_ifs <;> norm_num

private lemma coordMarginal_p1_2 (c : ZMod 6) :
    coordMarginal p1 2 c = if c = 0 then 7 / 12 else 1 / 12 := by
  rw [coordMarginal_eq_sum_filter, Finset.sum_filter, ← hypergridM3Equiv.symm.sum_comp,
    Fintype.sum_prod_type]
  change (∑ x : Fin 2, ∑ y : ZMod 6 × ZMod 6,
      if hypergridM3Equiv.symm (x, y) 2 = c then p1.toProbDist (hypergridM3Equiv.symm (x, y))
      else 0) = if c = 0 then 7 / 12 else 1 / 12
  rw [Fin.sum_univ_two]
  simp only [hypergridM3Equiv, Equiv.coe_fn_symm_mk, toProbDist_p1, p1Weight, Fintype.sum_prod_type]
  have h01 : ¬ ((0 : ZMod 2) = 1) := zmod2_ne
  have h10 : ¬ ((1 : ZMod 2) = 0) := zmod2_ne.symm
  have hs0 : ∑ b : ZMod 6, ∑ d : ZMod 6,
      (if d = c then
        if ((0 : ZMod 2) = 0 ∧ b = 0) ∨ ((0 : ZMod 2) = 1 ∧ d = 0) then (1 / 12 : ℝ) else 0
      else 0) = 1 / 12 := by
    simp only [true_and, h01, false_and, or_false]
    rw [Finset.sum_eq_single (0 : ZMod 6)]
    · simp
    · intro b _ hb; simp [hb]
    · intro h; exact absurd (mem_univ _) h
  have hs1 : ∑ b : ZMod 6, ∑ d : ZMod 6,
      (if d = c then
        if ((1 : ZMod 2) = 0 ∧ b = 0) ∨ ((1 : ZMod 2) = 1 ∧ d = 0) then (1 / 12 : ℝ) else 0
      else 0) = if c = 0 then 6 / 12 else 0 := by
    simp only [h10, false_and, true_and, false_or]
    have hrow (b : ZMod 6) :
        ∑ d : ZMod 6, (if d = c then if d = 0 then (1 / 12 : ℝ) else 0 else 0) =
          if c = 0 then 1 / 12 else 0 := by
      rw [Finset.sum_eq_single c]
      · simp
      · intro d _ hd; simp [hd]
      · intro h; exact absurd (mem_univ _) h
    rw [Finset.sum_congr rfl fun b _ ↦ hrow b]
    simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    split_ifs <;> norm_num
  change (∑ b : ZMod 6, ∑ d : ZMod 6,
    if d = c then
      if ((0 : ZMod 2) = 0 ∧ b = 0) ∨ ((0 : ZMod 2) = 1 ∧ d = 0) then (1 / 12 : ℝ) else 0
    else 0) +
    (∑ b : ZMod 6, ∑ d : ZMod 6,
    if d = c then
      if ((1 : ZMod 2) = 0 ∧ b = 0) ∨ ((1 : ZMod 2) = 1 ∧ d = 0) then (1 / 12 : ℝ) else 0
    else 0) = if c = 0 then 7 / 12 else 1 / 12
  rw [hs0, hs1]
  split_ifs <;> norm_num

/-- Counterexample refuting Lemma 3.12 (`\label{Lemma3.12}`, `main.tex:1286-1289`) on a genuine
`PMF (Hypergrid ![2, 6, 6])` distribution: every punctured conditioning has bias norm strictly
below $\sqrt{\gamma} / m^{\kappa + 1}$, yet the unpunctured remaining-coordinate squared bias sum
is at least $\gamma / m^{2\kappa + 2}$. -/
theorem erratum_lemma3_12_false :
    ∃ (m : Fin 3 → ℕ) (_ : ∀ i, NeZero (m i)) (_ : ValidSideLengths m)
      (p : PMF (Hypergrid m)) (π : CoordSeq 3 (Fin 3)) (y : Hypergrid m)
      (i : Fin 3) (κ : ℕ) (γ : ℝ),
      1 ≤ κ ∧ 1 ≤ γ ∧ 0 < p.toProbDist y ∧
      (∀ a : ZMod (m (π i)),
        biasNorm (condPMF p (seqRestriction (punctureSeq π i) (coordUpdate y (π i) a))) <
          √γ / ((maxSide m : ℝ) ^ (κ + 1))) ∧
      γ / ((maxSide m : ℝ) ^ (2 * κ + 2)) ≤
        ∑ j ∈ univ.filter (fun j : Fin 3 ↦ j ≠ i),
          ∑ c : ZMod (m (π j)), ∑ d : ZMod (m (π j)),
            (coordBias (condPMF p (seqRestriction π y))
              ⟨π j, by rw [stars_seqRestriction, mem_seqSet_iff]; exact ⟨j, rfl⟩⟩
              c d) ^ 2 := by
  refine ⟨m3, m3_neZero, validSideLengths_m3, p1, π3, (0 : Hypergrid m3), 0, 1, 13608,
    le_rfl, by norm_num, ?_, ?_, ?_⟩
  · rw [toProbDist_p1]
    dsimp [p1Weight]
    norm_num
  · intro a
    rw [biasNorm_def, maxSide_m3]
    change √(biasNormSq (condPMF p1 (ρPunc a))) < √(13608 : ℝ) / ((6 : ℝ) ^ (1 + 1))
    rw [biasNormSq_ρPunc a]
    have h6 : ((6 : ℝ) ^ (1 + 1)) = √(1296 : ℝ) := by
      rw [show (1296 : ℝ) = (36 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      norm_num
    rw [h6, ← Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 13608)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · rw [maxSide_m3]
    have hfilt : univ.filter (fun j : Fin 3 ↦ j ≠ 0) = ({1, 2} : Finset (Fin 3)) := by decide
    rw [hfilt, Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2)]
    have h1 : ∑ c : ZMod 6, ∑ d : ZMod 6,
        (coordBias (condPMF p1 ρFull) ⟨1, mem_stars_ρFull 1⟩ c d) ^ 2 = 45 / 8 := by
      simp_rw [coordBias_def, coordMarginal_ρFull_eq 1, coordMarginal_p1_1]
      rw [sum_sq_bias_twoVal_zmod6 (7 / 12) (1 / 12)]
      norm_num
    have h2 : ∑ c : ZMod 6, ∑ d : ZMod 6,
        (coordBias (condPMF p1 ρFull) ⟨2, mem_stars_ρFull 2⟩ c d) ^ 2 = 45 / 8 := by
      simp_rw [coordBias_def, coordMarginal_ρFull_eq 2, coordMarginal_p1_2]
      rw [sum_sq_bias_twoVal_zmod6 (7 / 12) (1 / 12)]
      norm_num
    change (13608 : ℝ) / (6 : ℝ) ^ (2 * 1 + 2) ≤
      (∑ c : ZMod 6, ∑ d : ZMod 6,
        (coordBias (condPMF p1 ρFull) ⟨1, mem_stars_ρFull 1⟩ c d) ^ 2) +
      (∑ c : ZMod 6, ∑ d : ZMod 6,
        (coordBias (condPMF p1 ρFull) ⟨2, mem_stars_ρFull 2⟩ c d) ^ 2)
    rw [h1, h2]
    norm_num

end Lemma312Counterexample

/-! ### 2. Counterexample to Section 4.5 subtraction bound
(`erratum_case2_subtraction_bound_false`) -/

section Case2SubtractionCounterexample

private abbrev K4 (n : ℕ) : Fin n → ℕ := fun _ ↦ 4

private lemma K4_neZero (n : ℕ) (i : Fin n) : NeZero (K4 n i) :=
  ⟨by change (4 : ℕ) ≠ 0; decide⟩

private lemma validSideLengths_K4 (n : ℕ) : ValidSideLengths (K4 n) :=
  validSideLengths_iff.mpr fun _ ↦ by norm_num

private lemma maxSide_K4 {n : ℕ} (hn : 0 < n) : maxSide (K4 n) = 4 := by
  rw [maxSide_def]
  have hsup : (univ : Finset (Fin n)).sup (fun _ ↦ 4) = 4 := by
    refine le_antisymm (Finset.sup_le fun _ _ ↦ le_rfl) ?_
    exact Finset.le_sup (f := fun _ : Fin n ↦ 4) (mem_univ ⟨0, hn⟩)
  rw [hsup]
  decide

private def axisPt {n : ℕ} (i : Fin n) (a : ZMod 4) : Hypergrid (K4 n) :=
  coordUpdate (0 : Hypergrid (K4 n)) i a

private def uPt {n : ℕ} (i : Fin n) : Hypergrid (K4 n) := axisPt i 1

private def vPt {n : ℕ} (i : Fin n) : Hypergrid (K4 n) := axisPt i 2

private def vPt' {n : ℕ} (i : Fin n) : Hypergrid (K4 n) := axisPt i 3

private lemma axisPt_zero {n : ℕ} (i : Fin n) : axisPt i 0 = (0 : Hypergrid (K4 n)) := by
  ext j
  by_cases hji : j = i
  · subst hji; simp [axisPt]
  · simp [axisPt, coordUpdate_of_ne, hji]

private lemma axisPt_ne_zero {n : ℕ} {i : Fin n} {a : ZMod 4} (ha : a ≠ 0) :
    axisPt i a ≠ (0 : Hypergrid (K4 n)) := by
  intro h
  have hi : axisPt i a i = (0 : Hypergrid (K4 n)) i := congrFun h i
  rw [axisPt, coordUpdate_same] at hi
  exact ha hi

private lemma axisPt_eq_iff {n : ℕ} {i j : Fin n} {a b : ZMod 4} :
    (ha : a ≠ 0) → (hb : b ≠ 0) → (axisPt i a = axisPt j b ↔ i = j ∧ a = b) := by
  intro ha hb
  constructor
  · intro h
    have hij : i = j := by
      by_contra hne
      have hi : axisPt i a i = axisPt j b i := congrFun h i
      rw [axisPt, axisPt, coordUpdate_same, coordUpdate_of_ne _ _ hne] at hi
      exact ha hi
    subst hij
    have hab : axisPt i a i = axisPt i b i := congrFun h i
    rw [axisPt, axisPt, coordUpdate_same, coordUpdate_same] at hab
    exact ⟨rfl, hab⟩
  · rintro ⟨rfl, rfl⟩; rfl

private lemma uPt_inj {n : ℕ} : Function.Injective (@uPt n) := fun _ _ h ↦
  ((axisPt_eq_iff (by decide) (by decide)).mp h).1

private lemma vPt_inj {n : ℕ} : Function.Injective (@vPt n) := fun _ _ h ↦
  ((axisPt_eq_iff (by decide) (by decide)).mp h).1

private lemma vPt'_inj {n : ℕ} : Function.Injective (@vPt' n) := fun _ _ h ↦
  ((axisPt_eq_iff (by decide) (by decide)).mp h).1

private lemma uPt_ne_zero {n : ℕ} (i : Fin n) : uPt i ≠ 0 := axisPt_ne_zero (by decide)
private lemma vPt_ne_zero {n : ℕ} (i : Fin n) : vPt i ≠ 0 := axisPt_ne_zero (by decide)
private lemma vPt'_ne_zero {n : ℕ} (i : Fin n) : vPt' i ≠ 0 := axisPt_ne_zero (by decide)

private lemma uPt_ne_vPt {n : ℕ} (i j : Fin n) : uPt i ≠ vPt j := fun h ↦
  absurd ((axisPt_eq_iff (by decide) (by decide)).mp h).2 (by decide)

private lemma uPt_ne_vPt' {n : ℕ} (i j : Fin n) : uPt i ≠ vPt' j := fun h ↦
  absurd ((axisPt_eq_iff (by decide) (by decide)).mp h).2 (by decide)

private lemma vPt_ne_vPt' {n : ℕ} (i j : Fin n) : vPt i ≠ vPt' j := fun h ↦
  absurd ((axisPt_eq_iff (by decide) (by decide)).mp h).2 (by decide)

private noncomputable def ℓ4Weight (n : ℕ) (x : Hypergrid (K4 n)) : ℝ :=
  if x = 0 then 2 / (4 * (n : ℝ) + 2)
  else if ∃ i : Fin n, x = uPt i then 2 / (4 * (n : ℝ) + 2)
  else if ∃ i : Fin n, x = vPt i ∨ x = vPt' i then 1 / (4 * (n : ℝ) + 2)
  else 0

private lemma denom_pos (n : ℕ) : (0 : ℝ) < 4 * (n : ℝ) + 2 := by positivity

private lemma ℓ4Weight_zero (n : ℕ) : ℓ4Weight n 0 = 2 / (4 * (n : ℝ) + 2) := by
  simp [ℓ4Weight]

private lemma ℓ4Weight_uPt {n : ℕ} (i : Fin n) :
    ℓ4Weight n (uPt i) = 2 / (4 * (n : ℝ) + 2) := by
  have hex : ∃ j : Fin n, uPt i = uPt j := ⟨i, rfl⟩
  simp [ℓ4Weight, uPt_ne_zero i, hex]

private lemma ℓ4Weight_vPt {n : ℕ} (i : Fin n) :
    ℓ4Weight n (vPt i) = 1 / (4 * (n : ℝ) + 2) := by
  have hnu : ¬ ∃ j : Fin n, vPt i = uPt j := fun ⟨j, hj⟩ ↦ uPt_ne_vPt j i hj.symm
  have hex : ∃ j : Fin n, vPt i = vPt j ∨ vPt i = vPt' j := ⟨i, .inl rfl⟩
  simp [ℓ4Weight, vPt_ne_zero i, hnu, hex]

private lemma ℓ4Weight_vPt' {n : ℕ} (i : Fin n) :
    ℓ4Weight n (vPt' i) = 1 / (4 * (n : ℝ) + 2) := by
  have hnu : ¬ ∃ j : Fin n, vPt' i = uPt j := fun ⟨j, hj⟩ ↦ uPt_ne_vPt' j i hj.symm
  have hex : ∃ j : Fin n, vPt' i = vPt j ∨ vPt' i = vPt' j := ⟨i, .inr rfl⟩
  simp [ℓ4Weight, vPt'_ne_zero i, hnu, hex]

private lemma isProbDist_ℓ4Weight (n : ℕ) : IsProbDist (ℓ4Weight n) := by
  refine ⟨fun x ↦ by dsimp [ℓ4Weight]; split_ifs <;> positivity, ?_⟩
  let S0 : Finset (Hypergrid (K4 n)) := {0}
  let Su : Finset (Hypergrid (K4 n)) := univ.image uPt
  let Sv : Finset (Hypergrid (K4 n)) := univ.image vPt
  let Sv' : Finset (Hypergrid (K4 n)) := univ.image vPt'
  let S : Finset (Hypergrid (K4 n)) := S0 ∪ Su ∪ Sv ∪ Sv'
  have hzero : ∀ x ∈ (univ : Finset (Hypergrid (K4 n))), x ∉ S → ℓ4Weight n x = 0 := by
    intro x _ hx
    simp only [S, S0, Su, Sv, Sv', mem_union, mem_singleton, mem_image, mem_univ, true_and,
      not_or, not_exists] at hx
    rcases hx with ⟨⟨⟨hx0, hxu⟩, hxv⟩, hxv'⟩
    have h1 : ¬ ∃ i, x = uPt i := fun ⟨i, hi⟩ ↦ hxu i hi.symm
    have h2 : ¬ ∃ i, x = vPt i ∨ x = vPt' i := by
      rintro ⟨i, hi | hi⟩
      · exact hxv i hi.symm
      · exact hxv' i hi.symm
    simp [ℓ4Weight, hx0, h1, h2]
  rw [← Finset.sum_subset (subset_univ S) hzero]
  have hd0u : Disjoint S0 Su := by
    rw [Finset.disjoint_left]
    intro x hx0 hxu
    rw [mem_singleton.mp hx0] at hxu
    rcases mem_image.mp hxu with ⟨i, _, hi⟩
    exact uPt_ne_zero i hi
  have hd0uv : Disjoint (S0 ∪ Su) Sv := by
    rw [Finset.disjoint_left]
    intro x hx hxv
    rcases mem_image.mp hxv with ⟨j, _, rfl⟩
    rcases mem_union.mp hx with h0 | hu
    · exact vPt_ne_zero j (mem_singleton.mp h0)
    · rcases mem_image.mp hu with ⟨i, _, hi⟩
      exact uPt_ne_vPt i j hi
  have hd0uvv' : Disjoint (S0 ∪ Su ∪ Sv) Sv' := by
    rw [Finset.disjoint_left]
    intro x hx hxv'
    rcases mem_image.mp hxv' with ⟨j, _, rfl⟩
    rcases mem_union.mp hx with h0u | hv
    · rcases mem_union.mp h0u with h0 | hu
      · exact vPt'_ne_zero j (mem_singleton.mp h0)
      · rcases mem_image.mp hu with ⟨i, _, hi⟩
        exact uPt_ne_vPt' i j hi
    · rcases mem_image.mp hv with ⟨i, _, hi⟩
      exact vPt_ne_vPt' i j hi
  rw [Finset.sum_union hd0uvv', Finset.sum_union hd0uv, Finset.sum_union hd0u]
  simp only [S0, Su, Sv, Sv', Finset.sum_singleton, ℓ4Weight_zero]
  rw [Finset.sum_image (fun a _ b _ h ↦ uPt_inj h),
    Finset.sum_image (fun a _ b _ h ↦ vPt_inj h),
    Finset.sum_image (fun a _ b _ h ↦ vPt'_inj h)]
  simp only [ℓ4Weight_uPt, ℓ4Weight_vPt, ℓ4Weight_vPt', Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  have hden : (4 * (n : ℝ) + 2) ≠ 0 := (denom_pos n).ne'
  field_simp [hden]
  ring

private noncomputable def ℓ4 (n : ℕ) : PMF (Hypergrid (K4 n)) :=
  (isProbDist_ℓ4Weight n).toPMF

private lemma toProbDist_ℓ4 (n : ℕ) (x : Hypergrid (K4 n)) :
    (ℓ4 n).toProbDist x = ℓ4Weight n x :=
  (isProbDist_ℓ4Weight n).toReal_toPMF_apply x

private lemma eq_axisPt_of_toProbDist_pos {n : ℕ} {x : Hypergrid (K4 n)}
    (hx : 0 < (ℓ4 n).toProbDist x) :
    x = 0 ∨ ∃ i : Fin n, ∃ a : ZMod 4, a ≠ 0 ∧ x = axisPt i a := by
  rw [toProbDist_ℓ4] at hx
  dsimp only [ℓ4Weight] at hx
  split_ifs at hx with h0 hu hv
  · exact .inl h0
  · rcases hu with ⟨i, rfl⟩
    exact .inr ⟨i, 1, by decide, rfl⟩
  · rcases hv with ⟨i, rfl | rfl⟩
    · exact .inr ⟨i, 2, by decide, rfl⟩
    · exact .inr ⟨i, 3, by decide, rfl⟩
  · linarith

private lemma axis_of_pos_adj_coordUpdate {n : ℕ} {x : Hypergrid (K4 n)} {i : Fin n} {b : ZMod 4}
    (hx : 0 < (ℓ4 n).toProbDist x) (hy : 0 < (ℓ4 n).toProbDist (coordUpdate x i b))
    (hne : x i ≠ b) :
    x = axisPt i (x i) ∧ coordUpdate x i b = axisPt i b := by
  have hzero : ∀ k : Fin n, k ≠ i → x k = 0 := by
    intro k hki
    by_contra hxk
    rcases eq_axisPt_of_toProbDist_pos hx with rfl | ⟨j, a, ha, rfl⟩
    · exact hxk rfl
    · have hjk : k = j := by
        by_contra hne'
        exact hxk (by simp [axisPt, coordUpdate_of_ne, hne'])
      subst hjk
      have hxi : axisPt k a i = 0 := by simp [axisPt, coordUpdate_of_ne, hki.symm]
      have hb0 : b ≠ 0 := by rw [← hxi]; exact hne.symm
      rcases eq_axisPt_of_toProbDist_pos hy with hy0 | ⟨j', a', _, hy'⟩
      · have hyi := congrFun hy0 i
        rw [coordUpdate_same] at hyi
        exact hb0 hyi
      · have hyk : coordUpdate (axisPt k a) i b k ≠ 0 := by
          rw [coordUpdate_of_ne _ _ hki]; simp [axisPt, ha]
        have hkj' : k = j' := by
          by_contra hne'
          rw [hy', axisPt, coordUpdate_of_ne _ _ hne'] at hyk
          exact hyk rfl
        subst hkj'
        have hyi := congrFun hy' i
        rw [coordUpdate_same, axisPt, coordUpdate_of_ne _ _ hki.symm] at hyi
        exact hb0 hyi
  have hx_eq : x = axisPt i (x i) := by
    ext k
    by_cases hki : k = i
    · subst hki; simp [axisPt]
    · simp [axisPt, coordUpdate_of_ne, hki, hzero k hki]
  refine ⟨hx_eq, ?_⟩
  rw [hx_eq, axisPt, coordUpdate_idem, axisPt]

private lemma zmod4_cases (a : ZMod 4) : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by
  fin_cases a
  · exact .inl rfl
  · exact .inr (.inl rfl)
  · exact .inr (.inr (.inl rfl))
  · exact .inr (.inr (.inr rfl))

private lemma toProbDist_ℓ4_axisPt {n : ℕ} (i : Fin n) (a : ZMod 4) :
    (ℓ4 n).toProbDist (axisPt i a) =
      if a = 0 ∨ a = 1 then 2 / (4 * (n : ℝ) + 2) else 1 / (4 * (n : ℝ) + 2) := by
  rw [toProbDist_ℓ4]
  rcases zmod4_cases a with rfl | rfl | rfl | rfl
  · simp [axisPt_zero, ℓ4Weight_zero]
  · simp [show axisPt i 1 = uPt i from rfl, ℓ4Weight_uPt]
  · have h2 : ¬ ((2 : ZMod 4) = 0 ∨ (2 : ZMod 4) = 1) := by decide
    simp [show axisPt i 2 = vPt i from rfl, ℓ4Weight_vPt, h2]
  · have h3 : ¬ ((3 : ZMod 4) = 0 ∨ (3 : ZMod 4) = 1) := by decide
    simp [show axisPt i 3 = vPt' i from rfl, ℓ4Weight_vPt', h3]

private lemma edgeWeight_axisPt_eq_half {n : ℕ} (i : Fin n) {a b : ZMod 4}
    (ha : a = 0 ∨ a = 1) (hb : ¬ (b = 0 ∨ b = 1)) :
    edgeWeight (ℓ4 n) (axisPt i a) (axisPt i b) = 1 / 2 := by
  rw [edgeWeight_def, toProbDist_ℓ4_axisPt, toProbDist_ℓ4_axisPt]
  simp only [ha, hb, ↓reduceIte]
  have hden := denom_pos n
  have hlt : (1 : ℝ) / (4 * (n : ℝ) + 2) ≤ 2 / (4 * (n : ℝ) + 2) := by
    exact div_le_div_of_nonneg_right (by norm_num) hden.le
  rw [max_eq_left hlt, abs_of_nonneg (sub_nonneg.mpr hlt)]
  field_simp [hden.ne']
  norm_num

private lemma not_hasUnevenOutAlong_axisPt {n : ℕ} (i : Fin n) (a : ZMod 4) :
    ¬ hasUnevenOutAlong 4 (ℓ4 n) (axisPt i a) i := by
  rw [hasUnevenOutAlong_iff]
  rintro ⟨c, huneven⟩
  rw [unevenDigraph_adj_iff, isUnevenEdge_iff] at huneven
  have hup : coordUpdate (axisPt i a) i c = axisPt i c := by simp [axisPt]
  rw [hup] at huneven
  have hw := huneven.1.2.2
  by_cases ha : a = 0 ∨ a = 1 <;> by_cases hc : c = 0 ∨ c = 1
  · have heq : (ℓ4 n).toProbDist (axisPt i a) = (ℓ4 n).toProbDist (axisPt i c) := by
      rw [toProbDist_ℓ4_axisPt, toProbDist_ℓ4_axisPt]; simp [ha, hc]
    exact huneven.1.2.1 heq
  · rw [edgeWeight_axisPt_eq_half i ha hc] at hw; norm_num at hw
  · rw [edgeWeight_comm, edgeWeight_axisPt_eq_half i hc ha] at hw; norm_num at hw
  · have heq : (ℓ4 n).toProbDist (axisPt i a) = (ℓ4 n).toProbDist (axisPt i c) := by
      rw [toProbDist_ℓ4_axisPt, toProbDist_ℓ4_axisPt]; simp [ha, hc]
    exact huneven.1.2.1 heq

private noncomputable def H4 (n : ℕ) : SimpleGraph (Hypergrid (K4 n)) :=
  scaleCleanGraph 4 (ℓ4 n) 1

private noncomputable def D4 (n : ℕ) : Digraph (Hypergrid (K4 n)) :=
  scaleDigraph 4 (ℓ4 n) 1

private lemma H4_adj_iff {n : ℕ} (x y : Hypergrid (K4 n)) :
    (H4 n).Adj x y ↔
      ∃ i : Fin n,
        ((x = 0 ∨ x = uPt i) ∧ (y = vPt i ∨ y = vPt' i)) ∨
        ((y = 0 ∨ y = uPt i) ∧ (x = vPt i ∨ x = vPt' i)) := by
  constructor
  · intro hadj
    rw [H4, scaleCleanGraph_adj_iff] at hadj
    rcases hadj with ⟨i, b, hne, rfl, hscale, _, _⟩
    rw [isScaleEdge_iff] at hscale
    obtain ⟨hx_pos, hy_pos⟩ := pos_of_isEvenEdge hscale.2.1
    obtain ⟨hx_ax, hy_ax⟩ := axis_of_pos_adj_coordUpdate hx_pos hy_pos hne
    have hprob_ne := (isEvenEdge_iff.mp hscale.2.1).2.1
    rw [hy_ax, hx_ax, toProbDist_ℓ4_axisPt, toProbDist_ℓ4_axisPt] at hprob_ne
    refine ⟨i, ?_⟩
    by_cases ha : x i = 0 ∨ x i = 1 <;> by_cases hb : b = 0 ∨ b = 1
    · exfalso; simp [ha, hb] at hprob_ne
    · left
      refine ⟨?_, ?_⟩
      · rcases ha with h0 | h1
        · left; rw [hx_ax, h0, axisPt_zero]
        · right; rw [hx_ax, h1]; rfl
      · rcases zmod4_cases b with rfl | rfl | rfl | rfl
        · exact absurd (.inl rfl) hb
        · exact absurd (.inr rfl) hb
        · left; rw [hy_ax]; rfl
        · right; rw [hy_ax]; rfl
    · right
      refine ⟨?_, ?_⟩
      · rcases hb with h0 | h1
        · left; rw [hy_ax, h0, axisPt_zero]
        · right; rw [hy_ax, h1]; rfl
      · rcases zmod4_cases (x i) with h0 | h1 | h2 | h3
        · exact absurd (.inl h0) ha
        · exact absurd (.inr h1) ha
        · left; rw [hx_ax, h2]; rfl
        · right; rw [hx_ax, h3]; rfl
    · exfalso; simp [ha, hb] at hprob_ne
  · rintro ⟨i, h⟩
    have hdir : ∀ {a b : ZMod 4}, (a = 0 ∨ a = 1) → (b = 2 ∨ b = 3) →
        (H4 n).Adj (axisPt i a) (axisPt i b) := by
      intro a b ha hb
      have hab : a ≠ b := by rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> decide
      have hupd : axisPt i b = coordUpdate (axisPt i a) i b := by simp [axisPt]
      rw [hupd, H4, scaleCleanGraph_adj_coordUpdate_iff]
      refine ⟨by simpa [axisPt] using hab, ?_,
        not_hasUnevenOutAlong_axisPt i a, by rw [← hupd]; exact not_hasUnevenOutAlong_axisPt i b⟩
      rw [← hupd, isScaleEdge_iff, isEvenEdge_iff]
      have hnb : ¬ (b = 0 ∨ b = 1) := by rcases hb with rfl | rfl <;> decide
      have hw : edgeWeight (ℓ4 n) (axisPt i a) (axisPt i b) = 1 / 2 :=
        edgeWeight_axisPt_eq_half i ha hnb
      refine ⟨le_rfl, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
      · rw [hupd, hypergridGraph_adj_coordUpdate_iff]; simpa [axisPt] using hab
      · rw [toProbDist_ℓ4_axisPt, toProbDist_ℓ4_axisPt]
        simp only [ha, hnb, ↓reduceIte]
        have hden := (denom_pos n).ne'
        intro heq
        have h12 : (2 : ℝ) = 1 := by
          have := congrArg (· * (4 * (n : ℝ) + 2)) heq
          field_simp [hden] at this
          linarith
        norm_num at h12
      · rw [hw]; norm_num
      · rw [hw]; norm_num
      · rw [hw]; norm_num
    rcases h with ⟨hx, hy⟩ | ⟨hy, hx⟩
    · rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · simpa [axisPt_zero, vPt] using hdir (.inl rfl) (.inl rfl)
      · simpa [axisPt_zero, vPt'] using hdir (.inl rfl) (.inr rfl)
      · exact hdir (.inr rfl) (.inl rfl)
      · exact hdir (.inr rfl) (.inr rfl)
    · rcases hy with rfl | rfl <;> rcases hx with rfl | rfl
      · exact (by simpa [axisPt_zero, vPt] using hdir (.inl rfl) (.inl rfl) :
          (H4 n).Adj 0 (vPt i)).symm
      · exact (by simpa [axisPt_zero, vPt'] using hdir (.inl rfl) (.inr rfl) :
          (H4 n).Adj 0 (vPt' i)).symm
      · exact (hdir (.inr rfl) (.inl rfl)).symm
      · exact (hdir (.inr rfl) (.inr rfl)).symm

private lemma H4_adj_zero_iff {n : ℕ} (y : Hypergrid (K4 n)) :
    (H4 n).Adj 0 y ↔ ∃ i : Fin n, y = vPt i ∨ y = vPt' i := by
  rw [H4_adj_iff]
  constructor
  · rintro ⟨i, ⟨_, hy⟩ | ⟨_, h0⟩⟩
    · exact ⟨i, hy⟩
    · rcases h0 with h | h
      · exact absurd h.symm (vPt_ne_zero i)
      · exact absurd h.symm (vPt'_ne_zero i)
  · rintro ⟨i, hy⟩
    exact ⟨i, .inl ⟨.inl rfl, hy⟩⟩

private lemma H4_adj_uPt_iff {n : ℕ} (i : Fin n) (y : Hypergrid (K4 n)) :
    (H4 n).Adj (uPt i) y ↔ y = vPt i ∨ y = vPt' i := by
  rw [H4_adj_iff]
  constructor
  · rintro ⟨j, ⟨hu, hy⟩ | ⟨_, hv⟩⟩
    · rcases hu with h0 | hu
      · exact absurd h0 (uPt_ne_zero i)
      · obtain rfl := uPt_inj hu; exact hy
    · rcases hv with h | h
      · exact absurd h (uPt_ne_vPt i j)
      · exact absurd h (uPt_ne_vPt' i j)
  · intro hy
    exact ⟨i, .inl ⟨.inr rfl, hy⟩⟩

private lemma H4_adj_vPt_iff {n : ℕ} (i : Fin n) (y : Hypergrid (K4 n)) :
    (H4 n).Adj (vPt i) y ↔ y = 0 ∨ y = uPt i := by
  rw [H4_adj_iff]
  constructor
  · rintro ⟨j, ⟨hv, _⟩ | ⟨hy, hv⟩⟩
    · rcases hv with h | h
      · exact absurd h (vPt_ne_zero i)
      · exact absurd h.symm (uPt_ne_vPt j i)
    · rcases hv with h | h
      · obtain rfl := vPt_inj h; exact hy
      · exact absurd h (vPt_ne_vPt' i j)
  · intro hy
    exact ⟨i, .inr ⟨hy, .inl rfl⟩⟩

private lemma H4_adj_vPt'_iff {n : ℕ} (i : Fin n) (y : Hypergrid (K4 n)) :
    (H4 n).Adj (vPt' i) y ↔ y = 0 ∨ y = uPt i := by
  rw [H4_adj_iff]
  constructor
  · rintro ⟨j, ⟨hv, _⟩ | ⟨hy, hv⟩⟩
    · rcases hv with h | h
      · exact absurd h (vPt'_ne_zero i)
      · exact absurd h.symm (uPt_ne_vPt' j i)
    · rcases hv with h | h
      · exact absurd h.symm (vPt_ne_vPt' j i)
      · obtain rfl := vPt'_inj h; exact hy
  · intro hy
    exact ⟨i, .inr ⟨hy, .inr rfl⟩⟩

private lemma card_H4_adj_zero (n : ℕ) [DecidableRel (H4 n).Adj] :
    #(univ.filter ((H4 n).Adj 0)) = 2 * n := by
  have heq : univ.filter ((H4 n).Adj 0) = univ.image vPt ∪ univ.image vPt' := by
    ext y
    simp only [mem_filter, mem_univ, true_and, H4_adj_zero_iff, mem_union, mem_image]
    constructor
    · rintro ⟨i, rfl | rfl⟩
      · exact .inl ⟨i, rfl⟩
      · exact .inr ⟨i, rfl⟩
    · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
      · exact ⟨i, .inl rfl⟩
      · exact ⟨i, .inr rfl⟩
  have hdisj : Disjoint (univ.image (@vPt n)) (univ.image (@vPt' n)) := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    rcases mem_image.mp h1 with ⟨i, _, rfl⟩
    rcases mem_image.mp h2 with ⟨j, _, hj⟩
    exact vPt_ne_vPt' i j hj.symm
  rw [heq, Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ vPt_inj,
    Finset.card_image_of_injective _ vPt'_inj, Finset.card_univ, Fintype.card_fin]
  omega

private lemma card_H4_adj_le_two_of_ne_zero {n : ℕ} [DecidableRel (H4 n).Adj]
    {x : Hypergrid (K4 n)} (hx : x ≠ 0) :
    #(univ.filter ((H4 n).Adj x)) ≤ 2 := by
  by_cases hu : ∃ i : Fin n, x = uPt i
  · rcases hu with ⟨i, rfl⟩
    have hsub : univ.filter ((H4 n).Adj (uPt i)) ⊆ {vPt i, vPt' i} := by
      intro y hy
      simp only [mem_filter, mem_univ, true_and, H4_adj_uPt_iff] at hy
      simp [hy]
    exact (Finset.card_le_card hsub).trans Finset.card_le_two
  · by_cases hv : ∃ i : Fin n, x = vPt i
    · rcases hv with ⟨i, rfl⟩
      have hsub : univ.filter ((H4 n).Adj (vPt i)) ⊆ {0, uPt i} := by
        intro y hy
        simp only [mem_filter, mem_univ, true_and, H4_adj_vPt_iff] at hy
        simp [hy]
      exact (Finset.card_le_card hsub).trans Finset.card_le_two
    · by_cases hv' : ∃ i : Fin n, x = vPt' i
      · rcases hv' with ⟨i, rfl⟩
        have hsub : univ.filter ((H4 n).Adj (vPt' i)) ⊆ {0, uPt i} := by
          intro y hy
          simp only [mem_filter, mem_univ, true_and, H4_adj_vPt'_iff] at hy
          simp [hy]
        exact (Finset.card_le_card hsub).trans Finset.card_le_two
      · have hempty : univ.filter ((H4 n).Adj x) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro y _ hadj
          rw [H4_adj_iff] at hadj
          rcases hadj with ⟨i, ⟨h0 | h1, _⟩ | ⟨_, h2 | h3⟩⟩
          · exact hx h0
          · exact hu ⟨i, h1⟩
          · exact hv ⟨i, h2⟩
          · exact hv' ⟨i, h3⟩
        rw [hempty, Finset.card_empty]
        omega

private lemma peel_zero_lt {n : ℕ} (hn : 2 ≤ n) {y : Hypergrid (K4 n)} (hy : y ≠ 0) :
    greedyPeelOrder (H4 n) 0 < greedyPeelOrder (H4 n) y := by
  let _ : DecidableRel (H4 n).Adj := Classical.decRel (H4 n).Adj
  let ρ := greedyPeelOrder (H4 n)
  have hpos : 0 < Fintype.card (Hypergrid (K4 n)) := Fintype.card_pos
  let x := ρ.symm ⟨0, hpos⟩
  have hx0 : ρ x = ⟨0, hpos⟩ := ρ.apply_symm_apply ⟨0, hpos⟩
  have hle_all : ∀ w : Hypergrid (K4 n), ρ x ≤ ρ w := fun w ↦ by
    rw [hx0]
    exact Nat.zero_le (ρ w).1
  have hx_eq_zero : x = 0 := by
    by_contra hne
    have hdeg := greedyPeelOrder_deg_le (H4 n) (hle_all 0)
    have hL : univ.filter (fun w ↦ ρ x ≤ ρ w ∧ (H4 n).Adj 0 w) = univ.filter ((H4 n).Adj 0) := by
      ext w; simp [hle_all w]
    have hR : univ.filter (fun w ↦ ρ x ≤ ρ w ∧ (H4 n).Adj x w) = univ.filter ((H4 n).Adj x) := by
      ext w; simp [hle_all w]
    change #(univ.filter (fun w ↦ ρ x ≤ ρ w ∧ (H4 n).Adj 0 w)) ≤
      #(univ.filter (fun w ↦ ρ x ≤ ρ w ∧ (H4 n).Adj x w)) at hdeg
    rw [hL, hR, card_H4_adj_zero] at hdeg
    have hle2 := card_H4_adj_le_two_of_ne_zero hne
    omega
  have hle : ρ 0 ≤ ρ y := hx_eq_zero ▸ hle_all y
  exact lt_of_le_of_ne hle fun heq ↦ hy (ρ.injective heq).symm

private lemma peel_uPt_lt_vPt_and_vPt' {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    greedyPeelOrder (H4 n) (uPt i) < greedyPeelOrder (H4 n) (vPt i) ∧
      greedyPeelOrder (H4 n) (uPt i) < greedyPeelOrder (H4 n) (vPt' i) := by
  classical
  let ρ := greedyPeelOrder (H4 n)
  let m_v : Hypergrid (K4 n) := if ρ (vPt i) ≤ ρ (vPt' i) then vPt i else vPt' i
  have hm_le_v : ρ m_v ≤ ρ (vPt i) := by
    dsimp only [m_v]; split_ifs with h
    · exact le_rfl
    · exact le_of_not_ge h
  have hm_le_v' : ρ m_v ≤ ρ (vPt' i) := by
    dsimp only [m_v]; split_ifs with h
    · exact h
    · exact le_rfl
  have hm_ne_zero : m_v ≠ 0 := by
    dsimp only [m_v]; split_ifs
    · exact vPt_ne_zero i
    · exact vPt'_ne_zero i
  have hm_adj : ∀ w, (H4 n).Adj m_v w → w = 0 ∨ w = uPt i := by
    intro w hw
    dsimp only [m_v] at hw
    split_ifs at hw
    · exact (H4_adj_vPt_iff i w).mp hw
    · exact (H4_adj_vPt'_iff i w).mp hw
  have hu_lt_m : ρ (uPt i) < ρ m_v := by
    by_contra hnot
    push Not at hnot
    have hdeg := greedyPeelOrder_deg_le (H4 n) hnot
    change #(univ.filter (fun w ↦ ρ m_v ≤ ρ w ∧ (H4 n).Adj (uPt i) w)) ≤
      #(univ.filter (fun w ↦ ρ m_v ≤ ρ w ∧ (H4 n).Adj m_v w)) at hdeg
    have hLsub : ({vPt i, vPt' i} : Finset (Hypergrid (K4 n))) ⊆
        univ.filter (fun w ↦ ρ m_v ≤ ρ w ∧ (H4 n).Adj (uPt i) w) := by
      intro w hw
      rw [mem_filter]
      refine ⟨mem_univ w, ?_, ?_⟩
      · rcases mem_insert.mp hw with rfl | hw'
        · exact hm_le_v
        · rw [mem_singleton.mp hw']; exact hm_le_v'
      · rw [H4_adj_uPt_iff]
        rcases mem_insert.mp hw with rfl | hw'
        · exact .inl rfl
        · exact .inr (mem_singleton.mp hw')
    have hL2 : 2 ≤ #(univ.filter (fun w ↦ ρ m_v ≤ ρ w ∧ (H4 n).Adj (uPt i) w)) := by
      have hpair : #({vPt i, vPt' i} : Finset (Hypergrid (K4 n))) = 2 :=
        Finset.card_pair (vPt_ne_vPt' i i)
      exact hpair ▸ Finset.card_le_card hLsub
    have hRsub : univ.filter (fun w ↦ ρ m_v ≤ ρ w ∧ (H4 n).Adj m_v w) ⊆ {uPt i} := by
      intro w hw
      rw [mem_filter] at hw
      rw [mem_singleton]
      rcases hm_adj w hw.2.2 with rfl | rfl
      · exact absurd (peel_zero_lt hn hm_ne_zero) (not_lt_of_ge hw.2.1)
      · rfl
    have hR1 : #(univ.filter (fun w ↦ ρ m_v ≤ ρ w ∧ (H4 n).Adj m_v w)) ≤ 1 :=
      (Finset.card_le_card hRsub).trans (by simp)
    omega
  exact ⟨lt_of_lt_of_le hu_lt_m hm_le_v, lt_of_lt_of_le hu_lt_m hm_le_v'⟩

private lemma D4_adj_uPt_iff {n : ℕ} (hn : 2 ≤ n) (i : Fin n) (y : Hypergrid (K4 n)) :
    (D4 n).Adj (uPt i) y ↔ y = vPt i ∨ y = vPt' i := by
  rw [D4, scaleDigraph_adj_iff]
  change (1 ≤ 1 ∧ (H4 n).Adj (uPt i) y ∧
    greedyPeelOrder (H4 n) (uPt i) < greedyPeelOrder (H4 n) y) ↔ y = vPt i ∨ y = vPt' i
  rw [H4_adj_uPt_iff]
  constructor
  · exact fun h ↦ h.2.1
  · rintro (rfl | rfl)
    · exact ⟨le_rfl, .inl rfl, (peel_uPt_lt_vPt_and_vPt' hn i).1⟩
    · exact ⟨le_rfl, .inr rfl, (peel_uPt_lt_vPt_and_vPt' hn i).2⟩

private lemma outDegree_D4_uPt {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    (D4 n).outDegree (uPt i) = 2 := by
  classical
  rw [(D4 n).outDegree_eq_card_filter]
  have hfilt : univ.filter (fun y ↦ (D4 n).Adj (uPt i) y) = {vPt i, vPt' i} := by
    ext y
    simp [D4_adj_uPt_iff hn]
  rw [hfilt, Finset.card_pair (vPt_ne_vPt' i i)]

private lemma exists_D4_adj_uPt_coordUpdate_iff {n : ℕ} (hn : 2 ≤ n) (i j : Fin n) :
    (∃ b : ZMod 4, (D4 n).Adj (uPt i) (coordUpdate (uPt i) j b)) ↔ j = i := by
  constructor
  · rintro ⟨b, hadj⟩
    rw [D4_adj_uPt_iff hn] at hadj
    by_contra hji
    rcases hadj with h | h
    · have h1 := congrFun h i
      rw [coordUpdate_of_ne _ _ (Ne.symm hji)] at h1
      simp only [uPt, vPt, axisPt, coordUpdate_same] at h1
      exact absurd h1 (by decide : (1 : ZMod 4) ≠ 2)
    · have h1 := congrFun h i
      rw [coordUpdate_of_ne _ _ (Ne.symm hji)] at h1
      simp only [uPt, vPt', axisPt, coordUpdate_same] at h1
      exact absurd h1 (by decide : (1 : ZMod 4) ≠ 3)
  · intro h
    subst h
    refine ⟨2, (D4_adj_uPt_iff hn j _).mpr (.inl ?_)⟩
    simp [uPt, vPt, axisPt]

private lemma case2_counterexample_general (n : ℕ) (hn : 2 ≤ n)
    [DecidableRel (D4 n).Adj] :
    let A : Finset (Hypergrid (K4 n)) := univ.image uPt
    let B : Finset (Hypergrid (K4 n)) := {0}
    Disjoint A B ∧
    (∀ z ∈ A, 2 ≤ (D4 n).outDegree z ∧ (D4 n).outDegree z ≤ 4) ∧
    probEvent (ℓ4 n) B = 2 / (4 * (n : ℝ) + 2) ∧
    probEvent (ℓ4 n) A = 2 * (n : ℝ) / (4 * (n : ℝ) + 2) ∧
    expectPMF (ℓ4 n) (fun z ↦ (Fintype.card (Fin n) : ℝ)⁻¹ *
      ∑ i : Fin n,
        if (∃ b : ZMod (K4 n i), (D4 n).Adj z (coordUpdate z i b)) ∧
            z ∈ A ∧ (∃ c : ZMod (K4 n i), coordUpdate z i c ∈ B)
        then (1 : ℝ) else 0) = 2 / (4 * (n : ℝ) + 2) ∧
    expectPMF (ℓ4 n) (fun z ↦ (Fintype.card (Fin n) : ℝ)⁻¹ *
      ∑ i : Fin n,
        if (∃ b : ZMod (K4 n i), (D4 n).Adj z (coordUpdate z i b)) ∧
            z ∈ A ∧ (∀ c : ZMod (K4 n i), coordUpdate z i c ∉ B)
        then (1 : ℝ) else 0) = 0 := by
  intro A B
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_right]
    intro x hxB hxA
    rw [mem_singleton.mp hxB] at hxA
    rcases mem_image.mp hxA with ⟨i, _, hi⟩
    exact uPt_ne_zero i hi
  have hprobB : probEvent (ℓ4 n) B = 2 / (4 * (n : ℝ) + 2) := by
    rw [probEvent_def, Finset.sum_singleton, toProbDist_ℓ4, ℓ4Weight_zero]
  have hprobA : probEvent (ℓ4 n) A = 2 * (n : ℝ) / (4 * (n : ℝ) + 2) := by
    rw [probEvent_def, Finset.sum_image (fun a _ b _ h ↦ uPt_inj h)]
    simp only [toProbDist_ℓ4, ℓ4Weight_uPt, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    ring
  refine ⟨hdisj, ?_, hprobB, hprobA, ?_, ?_⟩
  · intro z hz
    rcases mem_image.mp hz with ⟨i, _, rfl⟩
    rw [outDegree_D4_uPt hn i]
    omega
  · rw [expectPMF_def]
    have hterm : ∀ z : Hypergrid (K4 n),
        (ℓ4 n).toProbDist z * ((Fintype.card (Fin n) : ℝ)⁻¹ *
          ∑ i : Fin n,
            if (∃ b : ZMod (K4 n i), (D4 n).Adj z (coordUpdate z i b)) ∧
                z ∈ A ∧ (∃ c : ZMod (K4 n i), coordUpdate z i c ∈ B)
            then (1 : ℝ) else 0) =
        if z ∈ A then (n : ℝ)⁻¹ * (ℓ4 n).toProbDist z else 0 := by
      intro z
      by_cases hz : z ∈ A
      · rcases mem_image.mp hz with ⟨j, _, rfl⟩
        have hsum : (∑ i : Fin n,
            if (∃ b : ZMod (K4 n i), (D4 n).Adj (uPt j) (coordUpdate (uPt j) i b)) ∧
                uPt j ∈ A ∧ (∃ c : ZMod (K4 n i), coordUpdate (uPt j) i c ∈ B)
            then (1 : ℝ) else 0) = 1 := by
          rw [Finset.sum_eq_single j]
          · have h1 : ∃ b : ZMod 4, (D4 n).Adj (uPt j) (coordUpdate (uPt j) j b) :=
              (exists_D4_adj_uPt_coordUpdate_iff hn j j).mpr rfl
            have h3 : ∃ c : ZMod 4, coordUpdate (uPt j) j c ∈ B :=
              ⟨0, by rw [mem_singleton, uPt, axisPt, coordUpdate_idem]; exact axisPt_zero j⟩
            simp [h1, hz, h3]
          · intro i _ hij
            have h1 : ¬ ∃ b : ZMod 4, (D4 n).Adj (uPt j) (coordUpdate (uPt j) i b) :=
              fun h ↦ hij ((exists_D4_adj_uPt_coordUpdate_iff hn j i).mp h)
            simp [h1]
          · intro h; exact absurd (mem_univ _) h
        rw [hsum, Fintype.card_fin]
        simp only [hz, ↓reduceIte]
        ring
      · simp [hz]
    simp_rw [hterm]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, ← Finset.mul_sum,
      ← probEvent_def, hprobA]
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hn_ne]
  · rw [expectPMF_def]
    refine Finset.sum_eq_zero fun z _ ↦ ?_
    have hsum0 : (∑ i : Fin n,
        if (∃ b : ZMod (K4 n i), (D4 n).Adj z (coordUpdate z i b)) ∧
            z ∈ A ∧ (∀ c : ZMod (K4 n i), coordUpdate z i c ∉ B)
        then (1 : ℝ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hfalse : ¬ ((∃ b : ZMod (K4 n i), (D4 n).Adj z (coordUpdate z i b)) ∧
          z ∈ A ∧ (∀ c : ZMod (K4 n i), coordUpdate z i c ∉ B)) := by
        rintro ⟨hadj, hzA, hnotB⟩
        rcases mem_image.mp hzA with ⟨j, _, rfl⟩
        have hij : i = j := (exists_D4_adj_uPt_coordUpdate_iff hn j i).mp hadj
        subst hij
        have hmemB : coordUpdate (uPt i) i 0 ∈ B := by
          rw [mem_singleton, uPt, axisPt, coordUpdate_idem]
          exact axisPt_zero i
        exact hnotB 0 hmemB
      simp [hfalse]
    rw [hsum0, mul_zero, mul_zero]

/-- Counterexample refuting the Section 4.5 subtraction upper bound (`main.tex:1374`) and
resulting Event $E$ lower bound (`main.tex:1377`) for the actual greedy-peeling scale digraph
`scaleDigraph m_max ℓ κ` on a genuine `PMF (Hypergrid (fun _ : Fin 300 ↦ 4))` distribution. -/
theorem erratum_case2_subtraction_bound_false :
    ∃ (K : Fin 300 → ℕ) (_ : ∀ i, NeZero (K i)) (_ : ValidSideLengths K)
      (m_max κ d : ℕ) (ℓ : PMF (Hypergrid K)) (A B : Finset (Hypergrid K)),
      m_max = maxSide K ∧ 1 ≤ κ ∧ 1 ≤ d ∧ Disjoint A B ∧
      (∀ z ∈ A, d ≤ (scaleDigraph m_max ℓ κ).outDegree z ∧
        (scaleDigraph m_max ℓ κ).outDegree z ≤ 2 * d) ∧
      ∀ [DecidableRel (scaleDigraph m_max ℓ κ).Adj],
        (2 * (d : ℝ) * (m_max : ℝ) * ((m_max : ℝ) + 1)) / (Fintype.card (Fin 300) : ℝ) *
          probEvent ℓ B <
            expectPMF ℓ (fun z ↦ (Fintype.card (Fin 300) : ℝ)⁻¹ *
              ∑ i : Fin 300,
                if (∃ b : ZMod (K i), (scaleDigraph m_max ℓ κ).Adj z (coordUpdate z i b)) ∧
                    z ∈ A ∧ (∃ c : ZMod (K i), coordUpdate z i c ∈ B)
                then (1 : ℝ) else 0) ∧
        expectPMF ℓ (fun z ↦ (Fintype.card (Fin 300) : ℝ)⁻¹ *
          ∑ i : Fin 300,
            if (∃ b : ZMod (K i), (scaleDigraph m_max ℓ κ).Adj z (coordUpdate z i b)) ∧
                z ∈ A ∧ (∀ c : ZMod (K i), coordUpdate z i c ∉ B)
            then (1 : ℝ) else 0) <
          (probEvent ℓ A - (1 + 4 * (m_max : ℝ) ^ 3) * probEvent ℓ B) * (d : ℝ) /
            ((Fintype.card (Fin 300) : ℝ) * (m_max : ℝ)) := by
  obtain ⟨hdisj, hdeg, _, _, _, _⟩ :=
    @case2_counterexample_general 300 (by norm_num) (Classical.decRel _)
  refine ⟨K4 300, K4_neZero 300, validSideLengths_K4 300, 4, 1, 2, ℓ4 300,
    univ.image (@uPt 300), {0}, (maxSide_K4 (by norm_num)).symm, le_rfl, by decide,
    hdisj, hdeg, ?_⟩
  intro inst
  let _ : DecidableRel (D4 300).Adj := inst
  obtain ⟨_, _, hprobB', hprobA', hsubProb', hprobE'⟩ :=
    case2_counterexample_general 300 (by norm_num)
  constructor
  · change (2 * (2 : ℝ) * (4 : ℝ) * ((4 : ℝ) + 1)) / (Fintype.card (Fin 300) : ℝ) *
        probEvent (ℓ4 300) {0} <
        expectPMF (ℓ4 300) (fun z ↦ (Fintype.card (Fin 300) : ℝ)⁻¹ *
          ∑ i : Fin 300,
            if (∃ b : ZMod (K4 300 i), (D4 300).Adj z (coordUpdate z i b)) ∧
                z ∈ univ.image (@uPt 300) ∧
                (∃ c : ZMod (K4 300 i), coordUpdate z i c ∈ ({0} : Finset _))
            then (1 : ℝ) else 0)
    rw [hprobB', hsubProb', Fintype.card_fin]
    norm_num
  · change expectPMF (ℓ4 300) (fun z ↦ (Fintype.card (Fin 300) : ℝ)⁻¹ *
          ∑ i : Fin 300,
            if (∃ b : ZMod (K4 300 i), (D4 300).Adj z (coordUpdate z i b)) ∧
                z ∈ univ.image (@uPt 300) ∧
                (∀ c : ZMod (K4 300 i), coordUpdate z i c ∉ ({0} : Finset _))
            then (1 : ℝ) else 0) <
        (probEvent (ℓ4 300) (univ.image (@uPt 300)) -
          (1 + 4 * (4 : ℝ) ^ 3) * probEvent (ℓ4 300) {0}) * (2 : ℝ) /
          ((Fintype.card (Fin 300) : ℝ) * (4 : ℝ))
    rw [hprobE', hprobA', hprobB', Fintype.card_fin]
    norm_num

end Case2SubtractionCounterexample

end Papers.arxiv_2302_09013
