module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tewodros Amdeberhan, George E. Andrews, Ken
   Ono, Ajit Singh, "Hook lengths in self-conjugate partitions", arXiv:2312.02933,
   https://arxiv.org/abs/2312.02933, DOI: https://doi.org/10.1090/bproc/220. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_02933.SelfConjugateSeries
public import Papers.arxiv_2312_02933.GeorgeLemma
public import PaperLib.Combinatorics.Enumerative.Partition
public import PaperLib.Combinatorics.Young.HookMultiplicity

/-!
# Counting $1$-Hooks in Self-Conjugate Partitions

This module formalizes Section 3.1 of Amdeberhan–Andrews–Ono–Singh, *Hook lengths in
self-conjugate partitions* (`arXiv:2312.02933`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2312_02933.scHookSeries`, `Papers.arxiv_2312_02933.scHookSeriesEval`,
  `Papers.arxiv_2312_02933.scSeries_eq_qPochInf`: bivariate hook-count generating series and
  identification `scSeries R = (-X; X^2)_∞`.
- `Papers.arxiv_2312_02933.selfConjDurfeeEquiv`, `Papers.arxiv_2312_02933.IsTypeOne`,
  `Papers.arxiv_2312_02933.IsTypeTwo`, `Papers.arxiv_2312_02933.IsTypeOnePartition`,
  `Papers.arxiv_2312_02933.IsTypeTwoPartition`,
  `Papers.arxiv_2312_02933.odd_hookCount_one_iff_isTypeOne`,
  `Papers.arxiv_2312_02933.scTypeOneSeries`, `Papers.arxiv_2312_02933.scTypeTwoSeries`,
  `Papers.arxiv_2312_02933.scHookSeries_one_eq_one_add_typeOne_add_typeTwo`:
  self-conjugate Durfee decomposition, Type 1/2 classification, and $1$-hook parity/splitting.
- `Papers.arxiv_2312_02933.boundedOneHookSeries`,
  `Papers.arxiv_2312_02933.boundedOneHookSeries_eq`,
  `Papers.arxiv_2312_02933.scHookSeries_one_eq_gen1`,
  `Papers.arxiv_2312_02933.C_polyX_mul_scHookSeries_one`: explicit generating series identities.
- `Papers.arxiv_2312_02933.hStarSeries`, `Papers.arxiv_2312_02933.hStarSeriesEval`,
  `Papers.arxiv_2312_02933.C_polyX_mul_hStarSeries`,
  `Papers.arxiv_2312_02933.hStarSeriesEval_eq_field`,
  `Papers.arxiv_2312_02933.scHookSeriesEval_one_eq_field`,
  `Papers.arxiv_2312_02933.C_two_mul_mul_scHookSeriesEval_one`,
  `Papers.arxiv_2312_02933.scHookSeriesEval_one_eq_real`,
  `Papers.arxiv_2312_02933.example_typeOne_typeTwo_seventeen`:
  $H^\star(x; q)$, Theorem 3.1, and Example 3.2.

## Source correspondence

Source: `Self-ConjugatePartitions_revision.tex` (Section 3.1,
`arXiv:2312.02933`): `\label{Hstar}`/`\label{HstarFormula}`/`\label{scn}` (`hStarSeries`,
`hStarSeriesEval`, `scSeries_eq_qPochInf`, `C_polyX_mul_hStarSeries`, `hStarSeriesEval_eq_field`),
Type 1/2 and `\label{D1}`/`\label{D2}`/`\label{gen1}`/`\label{Thm3}` (`selfConjDurfeeEquiv`,
`IsTypeOne`, `IsTypeTwo`, `odd_hookCount_one_iff_isTypeOne`, `scTypeOneSeries`, `scTypeTwoSeries`,
`scHookSeries_one_eq_one_add_typeOne_add_typeTwo`, `scHookSeries_one_eq_gen1`,
`C_polyX_mul_scHookSeries_one`), Theorem `\label{newconj}`(1)–(2)
(`C_two_mul_mul_scHookSeriesEval_one`, `scHookSeriesEval_one_eq_real`,
`C_polyX_mul_scHookSeries_one_eq_scSeries_mul`, `scHookSeriesEval_one_eq_field`), and Example
`\label{AjitsPictures}` (`example_typeOne_typeTwo_seventeen`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2312_02933

open PowerSeries QAnalogue
open scoped BigOperators Finset PowerSeries PowerSeries.WithPiTopology

/-! ### Bivariate hook-count generating series for self-conjugate partitions -/

section HookGeneratingSeries

/-- Bivariate generating series `∑_{λ ∈ SC} x^{n_t(λ)} q^{|λ|} ∈ (Polynomial R)⟦X⟧` counting
length-`t` hooks in self-conjugate partitions. -/
noncomputable def scHookSeries (R : Type*) [Semiring R] (t : ℕ) : (Polynomial R)⟦X⟧ :=
  PowerSeries.mk fun n ↦
    ∑ p ∈ selfConjugates n, (Polynomial.X : Polynomial R) ^ (p.hookCount t)

/-- Definitional formula for `scHookSeries`. -/
theorem scHookSeries_def (R : Type*) [Semiring R] (t : ℕ) :
    scHookSeries R t = PowerSeries.mk fun n ↦
      ∑ p ∈ selfConjugates n, (Polynomial.X : Polynomial R) ^ (p.hookCount t) := by rfl

@[simp, grind =]
theorem coeff_scHookSeries (R : Type*) [Semiring R] (t n : ℕ) :
    (scHookSeries R t).coeff n =
      ∑ p ∈ selfConjugates n, (Polynomial.X : Polynomial R) ^ (p.hookCount t) := by
  rw [scHookSeries_def, PowerSeries.coeff_mk]

@[simp]
theorem constantCoeff_scHookSeries (R : Type*) [Semiring R] (t : ℕ) :
    (scHookSeries R t).constantCoeff = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_scHookSeries, selfConjugates_zero,
    Finset.sum_singleton, Nat.Partition.hookCount_of_zero, pow_zero]

@[simp]
theorem map_scHookSeries {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) (t : ℕ) :
    PowerSeries.map (Polynomial.mapRingHom f) (scHookSeries R t) = scHookSeries S t :=
  PowerSeries.ext fun _ ↦ by simp [map_sum]

/-- Specialization of `scHookSeries R t` at a scalar `x : R` via `Polynomial.evalRingHom x`. -/
noncomputable def scHookSeriesEval (R : Type*) [CommRing R] (t : ℕ) (x : R) : R⟦X⟧ :=
  PowerSeries.map (Polynomial.evalRingHom x) (scHookSeries R t)

/-- Definitional formula for `scHookSeriesEval`. -/
theorem scHookSeriesEval_def (R : Type*) [CommRing R] (t : ℕ) (x : R) :
    scHookSeriesEval R t x = PowerSeries.map (Polynomial.evalRingHom x) (scHookSeries R t) := by
  rfl

@[simp, grind =]
theorem coeff_scHookSeriesEval (R : Type*) [CommRing R] (t : ℕ) (x : R) (n : ℕ) :
    (scHookSeriesEval R t x).coeff n = ∑ p ∈ selfConjugates n, x ^ (p.hookCount t) := by
  rw [scHookSeriesEval_def, PowerSeries.coeff_map, coeff_scHookSeries, map_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp

@[simp]
theorem constantCoeff_scHookSeriesEval (R : Type*) [CommRing R] (t : ℕ) (x : R) :
    (scHookSeriesEval R t x).constantCoeff = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_scHookSeriesEval, selfConjugates_zero,
    Finset.sum_singleton, Nat.Partition.hookCount_of_zero, pow_zero]

@[simp]
theorem map_scHookSeriesEval {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (t : ℕ)
    (x : R) : PowerSeries.map f (scHookSeriesEval R t x) = scHookSeriesEval S t (f x) :=
  PowerSeries.ext fun _ ↦ by simp [map_sum]

@[simp]
theorem scHookSeriesEval_one_right (R : Type*) [CommRing R] (t : ℕ) :
    scHookSeriesEval R t 1 = scSeries R :=
  PowerSeries.ext fun _ ↦ by simp [sc_def]

/-- Identification `scSeries R = (-X; X^2)_∞` over any commutative ring `R`. -/
theorem scSeries_eq_qPochInf (R : Type*) [CommRing R] : scSeries R = qPochInf (-X) (X ^ 2) := by
  let : TopologicalSpace R := ⊥
  have : DiscreteTopology R := ⟨rfl⟩
  rw [scSeries_eq_tprod, qPochInf_neg_X_sq_eq_tprod]

end HookGeneratingSeries

/-! ### Self-conjugate Durfee decomposition, Type 1 and Type 2, and $1$-hooks -/

section DurfeeTypes

/-- For a self-conjugate Young diagram, the right arm and bottom leg of the Durfee decomposition
coincide. -/
theorem IsSelfConjugateDiagram.durfeeRightArm_eq_durfeeBottomLeg {μ : YoungDiagram}
    (hμ : IsSelfConjugateDiagram μ) : μ.durfeeRightArm = μ.durfeeBottomLeg := by
  conv_lhs => rw [← hμ.transpose_eq]
  exact μ.durfeeRightArm_transpose

/-- Size decomposition `|μ| = d^2 + 2 |τ|` for a self-conjugate Young diagram `μ`. -/
theorem IsSelfConjugateDiagram.card_eq_durfee_sq_add_two_mul {μ : YoungDiagram}
    (hμ : IsSelfConjugateDiagram μ) :
    μ.card = μ.durfee ^ 2 + 2 * μ.durfeeBottomLeg.card := by
  rw [YoungDiagram.card_eq_durfee_sq_add, hμ.durfeeRightArm_eq_durfeeBottomLeg]; ring

/-- Building a Young diagram from a Durfee square of side `d` and two equal twin diagrams `τ`
produces a self-conjugate Young diagram. -/
theorem isSelfConjugateDiagram_ofDurfeeDecomp (d : ℕ) (τ : YoungDiagram) (hτ : τ.rowLen 0 ≤ d) :
    IsSelfConjugateDiagram (YoungDiagram.ofDurfeeDecomp d τ τ hτ hτ) := by
  rw [isSelfConjugateDiagram_iff]; ext ⟨i, j⟩
  simp only [YoungDiagram.mem_cells, YoungDiagram.mem_transpose, YoungDiagram.mem_ofDurfeeDecomp]
  tauto

private lemma ofDurfeeDecomp_selfConj_eq {μ : YoungDiagram} (hμ : IsSelfConjugateDiagram μ)
    {d : ℕ} (hd : μ.durfee = d) (hτ : μ.durfeeBottomLeg.rowLen 0 ≤ d) :
    YoungDiagram.ofDurfeeDecomp d μ.durfeeBottomLeg μ.durfeeBottomLeg hτ hτ = μ := by
  subst hd; conv_rhs => rw [← YoungDiagram.ofDurfeeDecomp_durfee μ]
  ext c; simp only [hμ.durfeeRightArm_eq_durfeeBottomLeg]

/-- Bijection between self-conjugate Young diagrams of Durfee side `d` and Young diagrams with
largest part at most `d`. -/
def selfConjDurfeeEquiv (d : ℕ) :
    {μ : YoungDiagram // IsSelfConjugateDiagram μ ∧ μ.durfee = d} ≃
      {τ : YoungDiagram // τ.rowLen 0 ≤ d} where
  toFun μ := ⟨μ.1.durfeeBottomLeg, μ.1.durfeeBottomLeg_rowLen_zero_le.trans_eq μ.2.2⟩
  invFun τ := ⟨YoungDiagram.ofDurfeeDecomp d τ.1 τ.1 τ.2 τ.2,
    isSelfConjugateDiagram_ofDurfeeDecomp d τ.1 τ.2,
    YoungDiagram.durfee_ofDurfeeDecomp d τ.1 τ.1 τ.2 τ.2⟩
  left_inv μ := Subtype.ext
    (ofDurfeeDecomp_selfConj_eq μ.2.1 μ.2.2 (μ.1.durfeeBottomLeg_rowLen_zero_le.trans_eq μ.2.2))
  right_inv τ := Subtype.ext (YoungDiagram.durfeeBottomLeg_ofDurfeeDecomp d τ.1 τ.1 τ.2 τ.2)

@[simp]
theorem selfConjDurfeeEquiv_apply (d : ℕ)
    (μ : {μ : YoungDiagram // IsSelfConjugateDiagram μ ∧ μ.durfee = d}) :
    (selfConjDurfeeEquiv d μ : YoungDiagram) = μ.1.durfeeBottomLeg := by rfl

@[simp]
theorem selfConjDurfeeEquiv_symm_apply (d : ℕ) (τ : {τ : YoungDiagram // τ.rowLen 0 ≤ d}) :
    ((selfConjDurfeeEquiv d).symm τ : YoungDiagram) =
      YoungDiagram.ofDurfeeDecomp d τ.1 τ.1 τ.2 τ.2 := by rfl

/-- A self-conjugate Young diagram is of Type 1 if it is nonempty and the largest part of its
twin diagram is strictly smaller than its Durfee side. -/
def IsTypeOne (μ : YoungDiagram) : Prop :=
  IsSelfConjugateDiagram μ ∧ μ ≠ ⊥ ∧ μ.durfeeBottomLeg.rowLen 0 < μ.durfee

@[simp, grind =]
theorem isTypeOne_iff {μ : YoungDiagram} :
    IsTypeOne μ ↔ IsSelfConjugateDiagram μ ∧ μ ≠ ⊥ ∧ μ.durfeeBottomLeg.rowLen 0 < μ.durfee := by
  rfl

instance instDecidablePredIsTypeOne : DecidablePred IsTypeOne := fun μ ↦
  decidable_of_iff
    (IsSelfConjugateDiagram μ ∧ μ.durfee ≠ 0 ∧ μ.durfeeBottomLeg.rowLen 0 < μ.durfee)
    (by simp [isTypeOne_iff, YoungDiagram.durfee_eq_zero_iff])

/-- A self-conjugate Young diagram is of Type 2 if it is nonempty and the largest part of its
twin diagram equals its Durfee side. -/
def IsTypeTwo (μ : YoungDiagram) : Prop :=
  IsSelfConjugateDiagram μ ∧ μ ≠ ⊥ ∧ μ.durfeeBottomLeg.rowLen 0 = μ.durfee

@[simp, grind =]
theorem isTypeTwo_iff {μ : YoungDiagram} :
    IsTypeTwo μ ↔ IsSelfConjugateDiagram μ ∧ μ ≠ ⊥ ∧ μ.durfeeBottomLeg.rowLen 0 = μ.durfee := by
  rfl

instance instDecidablePredIsTypeTwo : DecidablePred IsTypeTwo := fun μ ↦
  decidable_of_iff
    (IsSelfConjugateDiagram μ ∧ μ.durfee ≠ 0 ∧ μ.durfeeBottomLeg.rowLen 0 = μ.durfee)
    (by simp [isTypeTwo_iff, YoungDiagram.durfee_eq_zero_iff])

/-- Partition-level Type 1 predicate via `YoungDiagram.ofPartition`. -/
def IsTypeOnePartition {n : ℕ} (p : n.Partition) : Prop := IsTypeOne (YoungDiagram.ofPartition p)

@[simp, grind =]
theorem isTypeOnePartition_iff {n : ℕ} {p : n.Partition} :
    IsTypeOnePartition p ↔ IsTypeOne (YoungDiagram.ofPartition p) := by rfl

instance instDecidablePredIsTypeOnePartition {n : ℕ} :
    DecidablePred (IsTypeOnePartition (n := n)) := fun p ↦
  decidable_of_iff (IsTypeOne (YoungDiagram.ofPartition p)) isTypeOnePartition_iff.symm

/-- Partition-level Type 2 predicate via `YoungDiagram.ofPartition`. -/
def IsTypeTwoPartition {n : ℕ} (p : n.Partition) : Prop := IsTypeTwo (YoungDiagram.ofPartition p)

@[simp, grind =]
theorem isTypeTwoPartition_iff {n : ℕ} {p : n.Partition} :
    IsTypeTwoPartition p ↔ IsTypeTwo (YoungDiagram.ofPartition p) := by rfl

instance instDecidablePredIsTypeTwoPartition {n : ℕ} :
    DecidablePred (IsTypeTwoPartition (n := n)) := fun p ↦
  decidable_of_iff (IsTypeTwo (YoungDiagram.ofPartition p)) isTypeTwoPartition_iff.symm

private lemma mem_ofDurfeeDecomp_twin_lt {d : ℕ} {τ : YoungDiagram} (hτ : τ.rowLen 0 ≤ d)
    {a b : ℕ} (h : (a, b) ∈ τ) : b < d := by
  have hb := YoungDiagram.mem_iff_lt_rowLen.mp h
  have hle := τ.rowLen_anti 0 a (Nat.zero_le a); omega

private lemma mem_hookCells_one_bottom_iff {d : ℕ} {τ : YoungDiagram} (hτ : τ.rowLen 0 ≤ d)
    {c : ℕ × ℕ} (h1 : d ≤ c.1) :
    c ∈ (YoungDiagram.ofDurfeeDecomp d τ τ hτ hτ).hookCells 1 ↔
      (c.1 - d, c.2) ∈ τ.hookCells 1 := by
  have hmem : ∀ i j : ℕ, d ≤ i →
      ((i, j) ∈ YoungDiagram.ofDurfeeDecomp d τ τ hτ hτ ↔ (i - d, j) ∈ τ) := fun i j hi ↦ by
    rw [YoungDiagram.mem_ofDurfeeDecomp]
    refine ⟨?_, fun h ↦ Or.inr (Or.inr ⟨hi, h⟩)⟩
    rintro (⟨_, _⟩ | ⟨_, h⟩ | ⟨_, h⟩)
    · omega
    · have := mem_ofDurfeeDecomp_twin_lt hτ h; omega
    · exact h
  rw [YoungDiagram.mem_hookCells, YoungDiagram.hookLength_eq_one_iff,
    YoungDiagram.mem_hookCells, YoungDiagram.hookLength_eq_one_iff,
    hmem c.1 c.2 h1, hmem c.1 (c.2 + 1) h1, hmem (c.1 + 1) c.2 (by omega),
    show c.1 + 1 - d = c.1 - d + 1 by omega]

private lemma mem_hookCells_one_ofDurfeeDecomp_iff {d : ℕ} (hd : 1 ≤ d) {τ : YoungDiagram}
    (hτ : τ.rowLen 0 ≤ d) {c : ℕ × ℕ} :
    c ∈ (YoungDiagram.ofDurfeeDecomp d τ τ hτ hτ).hookCells 1 ↔
      (c = (d - 1, d - 1) ∧ τ.rowLen 0 < d) ∨
      (d ≤ c.1 ∧ (c.1 - d, c.2) ∈ τ.hookCells 1) ∨
      (d ≤ c.2 ∧ (c.2 - d, c.1) ∈ τ.hookCells 1) := by
  set μ := YoungDiagram.ofDurfeeDecomp d τ τ hτ hτ
  have hsc : μ.transpose = μ := (isSelfConjugateDiagram_ofDurfeeDecomp d τ hτ).transpose_eq
  by_cases h1 : d ≤ c.1
  · have h2 : ¬ d ≤ c.2 ∨ (c.2 - d, c.1) ∉ τ.hookCells 1 := by
      by_cases hc2 : d ≤ c.2
      · right; intro h
        have := mem_ofDurfeeDecomp_twin_lt hτ (YoungDiagram.mem_hookCells.mp h).1; omega
      · exact Or.inl hc2
    rw [mem_hookCells_one_bottom_iff hτ h1]
    have hne : c ≠ (d - 1, d - 1) := fun h ↦ by have := congrArg Prod.fst h; omega
    tauto
  · by_cases h2 : d ≤ c.2
    · have hswap : c ∈ μ.hookCells 1 ↔ c.swap ∈ μ.hookCells 1 := by
        rw [YoungDiagram.mem_hookCells, YoungDiagram.mem_hookCells,
          ← YoungDiagram.hookLength_transpose, ← YoungDiagram.mem_transpose, hsc]
      rw [hswap, mem_hookCells_one_bottom_iff hτ h2]
      have hne : c ≠ (d - 1, d - 1) := fun h ↦ by have := congrArg Prod.snd h; omega
      simp only [Prod.fst_swap, Prod.snd_swap, h1, h2, hne, false_and, true_and, false_or]
    · simp only [h1, h2, false_and, or_false]
      rw [YoungDiagram.mem_hookCells, YoungDiagram.hookLength_eq_one_iff]
      have hmem : c ∈ μ := YoungDiagram.mem_ofDurfeeDecomp.mpr (Or.inl ⟨by omega, by omega⟩)
      constructor
      · rintro ⟨_, hr, hb⟩
        have hc1 : c.1 = d - 1 := by
          by_contra; exact hb (YoungDiagram.mem_ofDurfeeDecomp.mpr (Or.inl ⟨by omega, by omega⟩))
        have hc2 : c.2 = d - 1 := by
          by_contra; exact hr (YoungDiagram.mem_ofDurfeeDecomp.mpr (Or.inl ⟨by omega, by omega⟩))
        refine ⟨Prod.ext hc1 hc2, ?_⟩; by_contra hnot
        have h0 : (0, d - 1) ∈ τ := YoungDiagram.mem_iff_lt_rowLen.mpr (by omega)
        exact hb (YoungDiagram.mem_ofDurfeeDecomp.mpr (Or.inr (Or.inr
          ⟨by omega, by simpa [hc1, hc2, show d - 1 + 1 - d = 0 by omega] using h0⟩)))
      · rintro ⟨rfl, hlt⟩; refine ⟨hmem, ?_, ?_⟩ <;> intro h <;>
          rcases YoungDiagram.mem_ofDurfeeDecomp.mp h with ⟨_, _⟩ | ⟨_, hm⟩ | ⟨_, hm⟩ <;>
          first
          | omega
          | (have hlt' := YoungDiagram.mem_iff_lt_rowLen.mp hm
             dsimp only at hlt'; rw [show d - 1 + 1 - d = 0 by omega] at hlt'; omega)

private lemma hookCount_one_ofDurfeeDecomp_aux {d : ℕ} (hd : 1 ≤ d) {τ : YoungDiagram}
    (hτ : τ.rowLen 0 ≤ d) :
    (YoungDiagram.ofDurfeeDecomp d τ τ hτ hτ).hookCount 1 =
      2 * τ.hookCount 1 + if τ.rowLen 0 < d then 1 else 0 := by
  let embB : (ℕ × ℕ) ↪ (ℕ × ℕ) := ⟨fun c ↦ (d + c.1, c.2), fun _ _ h ↦ by
    simp only [Prod.mk.injEq] at h; exact Prod.ext (by omega) h.2⟩
  let embA : (ℕ × ℕ) ↪ (ℕ × ℕ) := ⟨fun c ↦ (c.2, d + c.1), fun _ _ h ↦ by
    simp only [Prod.mk.injEq] at h; exact Prod.ext (by omega) h.1⟩
  set B := (τ.hookCells 1).map embB; set A := (τ.hookCells 1).map embA
  have hdisjAB : Disjoint A B := Finset.disjoint_left.mpr fun _ hA hB ↦ by
    rcases Finset.mem_map.mp hA with ⟨p, hp, rfl⟩
    rcases Finset.mem_map.mp hB with ⟨q, _, hEq⟩
    have := mem_ofDurfeeDecomp_twin_lt hτ (YoungDiagram.mem_hookCells.mp hp).1
    have := (Prod.mk.inj hEq).1; omega
  have hcorner : (d - 1, d - 1) ∉ A ∪ B := by
    simp only [Finset.mem_union, A, B, Finset.mem_map, not_or, not_exists, not_and]
    exact ⟨fun p _ h ↦ by have h2 : d + p.1 = d - 1 := (Prod.mk.inj h).2; omega,
      fun p _ h ↦ by have h1 : d + p.1 = d - 1 := (Prod.mk.inj h).1; omega⟩
  have hmemAB : ∀ c : ℕ × ℕ, c ∈ A ∪ B ↔
      (d ≤ c.1 ∧ (c.1 - d, c.2) ∈ τ.hookCells 1) ∨
      (d ≤ c.2 ∧ (c.2 - d, c.1) ∈ τ.hookCells 1) := fun c ↦ by
    simp only [Finset.mem_union, A, B, Finset.mem_map, embA, embB]
    refine ⟨?_, ?_⟩
    · rintro (⟨p, hp, hEq⟩ | ⟨p, hp, hEq⟩)
      · right; rcases Prod.mk.inj hEq with ⟨h1, h2⟩
        exact ⟨by omega, by convert hp using 1; exact Prod.ext (by omega) h1.symm⟩
      · left; rcases Prod.mk.inj hEq with ⟨h1, h2⟩
        exact ⟨by omega, by convert hp using 1; exact Prod.ext (by omega) h2.symm⟩
    · rintro (⟨h1, hp⟩ | ⟨h2, hp⟩)
      · exact Or.inr ⟨(c.1 - d, c.2), hp, Prod.ext (show d + (c.1 - d) = c.1 by omega) rfl⟩
      · exact Or.inl ⟨(c.2 - d, c.1), hp, Prod.ext rfl (show d + (c.2 - d) = c.2 by omega)⟩
  rw [YoungDiagram.hookCount_def, YoungDiagram.hookCount_def]
  by_cases hlt : τ.rowLen 0 < d
  · rw [show (YoungDiagram.ofDurfeeDecomp d τ τ hτ hτ).hookCells 1 = insert (d - 1, d - 1) (A ∪ B)
        by ext c; rw [mem_hookCells_one_ofDurfeeDecomp_iff hd hτ, Finset.mem_insert, hmemAB]
           simp [hlt],
      Finset.card_insert_of_notMem hcorner, Finset.card_union_of_disjoint hdisjAB,
      Finset.card_map, Finset.card_map, ite_eq_left_iff.mpr fun h ↦ absurd hlt h]; omega
  · rw [show (YoungDiagram.ofDurfeeDecomp d τ τ hτ hτ).hookCells 1 = A ∪ B by
        ext c; rw [mem_hookCells_one_ofDurfeeDecomp_iff hd hτ, hmemAB]; simp [hlt],
      Finset.card_union_of_disjoint hdisjAB, Finset.card_map, Finset.card_map,
      ite_eq_right_iff.mpr fun h ↦ absurd h hlt]; omega

/-- Number of $1$-hooks in a Type 1 self-conjugate diagram: `2 * τ.hookCount 1 + 1`. -/
theorem hookCount_one_ofDurfeeDecomp_of_lt {d : ℕ} (hd : 1 ≤ d) {τ : YoungDiagram}
    (hτ : τ.rowLen 0 < d) :
    (YoungDiagram.ofDurfeeDecomp d τ τ hτ.le hτ.le).hookCount 1 = 2 * τ.hookCount 1 + 1 := by
  rw [hookCount_one_ofDurfeeDecomp_aux hd hτ.le, ite_eq_left_iff.mpr fun h ↦ absurd hτ h]

/-- Number of $1$-hooks in a Type 2 self-conjugate diagram: `2 * τ.hookCount 1`. -/
theorem hookCount_one_ofDurfeeDecomp_of_eq {d : ℕ} (hd : 1 ≤ d) {τ : YoungDiagram}
    (hτ : τ.rowLen 0 = d) :
    (YoungDiagram.ofDurfeeDecomp d τ τ hτ.le hτ.le).hookCount 1 = 2 * τ.hookCount 1 := by
  rw [hookCount_one_ofDurfeeDecomp_aux hd hτ.le, ite_eq_right_iff.mpr fun h ↦ by omega, add_zero]

/-- For a self-conjugate Young diagram `μ`, `μ.hookCount 1` is odd iff `μ` is of Type 1. -/
theorem odd_hookCount_one_iff_isTypeOne {μ : YoungDiagram} (hμ : IsSelfConjugateDiagram μ) :
    Odd (μ.hookCount 1) ↔ IsTypeOne μ := by
  by_cases hbot : μ = ⊥
  · subst hbot; simp [isTypeOne_iff]
  · have hd : 1 ≤ μ.durfee := by have := mt YoungDiagram.durfee_eq_zero_iff.mp hbot; omega
    have hcount := hookCount_one_ofDurfeeDecomp_aux hd μ.durfeeBottomLeg_rowLen_zero_le
    rw [ofDurfeeDecomp_selfConj_eq hμ rfl μ.durfeeBottomLeg_rowLen_zero_le] at hcount
    rw [hcount, isTypeOne_iff]
    by_cases hlt : μ.durfeeBottomLeg.rowLen 0 < μ.durfee
    · simp only [hlt, hμ, hbot, ne_eq, not_false_eq_true, and_self, ↓reduceIte, iff_true]
      exact ⟨μ.durfeeBottomLeg.hookCount 1, rfl⟩
    · simp only [hlt, ite_false, add_zero, and_false, iff_false]; rintro ⟨k, hk⟩; omega

/-- Partition-level $1$-hook parity: `Odd (p.hookCount 1) ↔ IsTypeOnePartition p`. -/
theorem odd_hookCount_one_iff_isTypeOnePartition {n : ℕ} {p : n.Partition}
    (hp : IsSelfConjugate p) : Odd (p.hookCount 1) ↔ IsTypeOnePartition p := by
  rw [Nat.Partition.hookCount_def, isTypeOnePartition_iff]
  exact odd_hookCount_one_iff_isTypeOne (isSelfConjugate_iff_ofPartition.mp hp)

private lemma ofPartition_eq_bot_of_zero (p : (0 : ℕ).Partition) :
    YoungDiagram.ofPartition p = ⊥ := by
  rw [← YoungDiagram.durfee_eq_zero_iff]
  have hle := (YoungDiagram.ofPartition p).durfee_sq_le_card
  rw [YoungDiagram.card_ofPartition] at hle; nlinarith

/-- Generating series $D_1(x; q)$ of Type 1 self-conjugate partitions. -/
noncomputable def scTypeOneSeries (R : Type*) [Semiring R] : (Polynomial R)⟦X⟧ :=
  PowerSeries.mk fun n ↦
    ∑ p ∈ (selfConjugates n).filter IsTypeOnePartition,
      (Polynomial.X : Polynomial R) ^ (p.hookCount 1)

/-- Definitional formula for `scTypeOneSeries`. -/
theorem scTypeOneSeries_def (R : Type*) [Semiring R] :
    scTypeOneSeries R = PowerSeries.mk fun n ↦
      ∑ p ∈ (selfConjugates n).filter IsTypeOnePartition,
        (Polynomial.X : Polynomial R) ^ (p.hookCount 1) := by rfl

@[simp, grind =]
theorem coeff_scTypeOneSeries (R : Type*) [Semiring R] (n : ℕ) :
    (scTypeOneSeries R).coeff n =
      ∑ p ∈ (selfConjugates n).filter IsTypeOnePartition,
        (Polynomial.X : Polynomial R) ^ (p.hookCount 1) := by
  rw [scTypeOneSeries_def, PowerSeries.coeff_mk]

@[simp]
theorem constantCoeff_scTypeOneSeries (R : Type*) [Semiring R] :
    (scTypeOneSeries R).constantCoeff = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_scTypeOneSeries, selfConjugates_zero,
    Finset.filter_singleton,
    ite_eq_right_iff.mpr fun h ↦ by simp [ofPartition_eq_bot_of_zero] at h, Finset.sum_empty]

@[simp]
theorem map_scTypeOneSeries {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) :
    PowerSeries.map (Polynomial.mapRingHom f) (scTypeOneSeries R) = scTypeOneSeries S :=
  PowerSeries.ext fun _ ↦ by simp [map_sum]

/-- Generating series $D_2(x; q)$ of Type 2 self-conjugate partitions. -/
noncomputable def scTypeTwoSeries (R : Type*) [Semiring R] : (Polynomial R)⟦X⟧ :=
  PowerSeries.mk fun n ↦
    ∑ p ∈ (selfConjugates n).filter IsTypeTwoPartition,
      (Polynomial.X : Polynomial R) ^ (p.hookCount 1)

/-- Definitional formula for `scTypeTwoSeries`. -/
theorem scTypeTwoSeries_def (R : Type*) [Semiring R] :
    scTypeTwoSeries R = PowerSeries.mk fun n ↦
      ∑ p ∈ (selfConjugates n).filter IsTypeTwoPartition,
        (Polynomial.X : Polynomial R) ^ (p.hookCount 1) := by rfl

@[simp, grind =]
theorem coeff_scTypeTwoSeries (R : Type*) [Semiring R] (n : ℕ) :
    (scTypeTwoSeries R).coeff n =
      ∑ p ∈ (selfConjugates n).filter IsTypeTwoPartition,
        (Polynomial.X : Polynomial R) ^ (p.hookCount 1) := by
  rw [scTypeTwoSeries_def, PowerSeries.coeff_mk]

@[simp]
theorem constantCoeff_scTypeTwoSeries (R : Type*) [Semiring R] :
    (scTypeTwoSeries R).constantCoeff = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_scTypeTwoSeries, selfConjugates_zero,
    Finset.filter_singleton,
    ite_eq_right_iff.mpr fun h ↦ by simp [ofPartition_eq_bot_of_zero] at h, Finset.sum_empty]

@[simp]
theorem map_scTypeTwoSeries {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) :
    PowerSeries.map (Polynomial.mapRingHom f) (scTypeTwoSeries R) = scTypeTwoSeries S :=
  PowerSeries.ext fun _ ↦ by simp [map_sum]

/-- Splitting of the $1$-hook generating series into empty, Type 1, and Type 2 partitions. -/
theorem scHookSeries_one_eq_one_add_typeOne_add_typeTwo (R : Type*) [Semiring R] :
    scHookSeries R 1 = 1 + scTypeOneSeries R + scTypeTwoSeries R := by
  refine PowerSeries.ext fun n ↦ ?_
  cases n with
  | zero => simp [PowerSeries.coeff_zero_eq_constantCoeff]
  | succ m =>
    rw [map_add, map_add, PowerSeries.coeff_one,
      ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero m), zero_add,
      coeff_scHookSeries, coeff_scTypeOneSeries, coeff_scTypeTwoSeries]
    have hfilt : (selfConjugates (m + 1)).filter IsTypeTwoPartition =
        (selfConjugates (m + 1)).filter (fun p ↦ ¬ IsTypeOnePartition p) := by
      ext p
      simp only [Finset.mem_filter, mem_selfConjugates, isTypeTwoPartition_iff,
        isTypeOnePartition_iff, isTypeTwo_iff, isTypeOne_iff]
      refine ⟨fun ⟨hp, _, _, heq⟩ ↦ ⟨hp, fun ⟨_, _, hlt⟩ ↦ by omega⟩, fun ⟨hp, hnot⟩ ↦ ?_⟩
      have hsc := isSelfConjugate_iff_ofPartition.mp hp
      have hne : YoungDiagram.ofPartition p ≠ ⊥ := fun hbot ↦ by
        have hcard := YoungDiagram.card_ofPartition p
        rw [hbot] at hcard; exact Nat.succ_ne_zero m hcard.symm
      refine ⟨hp, hsc, hne, ?_⟩
      by_contra hneq
      exact hnot ⟨hsc, hne, lt_of_le_of_ne
        (YoungDiagram.ofPartition p).durfeeBottomLeg_rowLen_zero_le hneq⟩
    rw [hfilt, Finset.sum_filter_add_sum_filter_not]

end DurfeeTypes

/-! ### Bounded-parts $1$-hook generating function, $D_1$, $D_2$, and George-series identity -/

section ExplicitFormulas

private lemma constantCoeff_qPochhammer_eq_one {R : Type*} [CommRing R] {a q : R⟦X⟧}
    (ha : constantCoeff a = 0) (k : ℕ) : constantCoeff (qPochhammer a q k) = 1 := by
  rw [qPochhammer_def, map_prod]; exact Finset.prod_eq_one fun _ _ ↦ by simp [ha]

private lemma map_invOfUnit {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) {f : R⟦X⟧}
    (hf : constantCoeff f = 1) :
    PowerSeries.map φ (invOfUnit f 1) = invOfUnit (PowerSeries.map φ f) 1 := by
  have hmap : constantCoeff (PowerSeries.map φ f) = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply, hf,
      map_one]
  refine (isUnit_iff_constantCoeff.mpr (hmap ▸ isUnit_one)).mul_left_cancel ?_
  rw [← map_mul, mul_invOfUnit _ 1 hf, map_one, mul_invOfUnit _ 1 hmap]

private lemma expand_qPochhammer {R : Type*} [CommRing R] {p : ℕ} (hp : p ≠ 0) (a q : R⟦X⟧)
    (m : ℕ) :
    expand p hp (qPochhammer a q m) = qPochhammer (expand p hp a) (expand p hp q) m := by
  rw [qPochhammer_def, qPochhammer_def, map_prod]
  exact Finset.prod_congr rfl fun _ _ ↦ by simp

private lemma expand_invOfUnit {R : Type*} [CommRing R] {p : ℕ} (hp : p ≠ 0) {f : R⟦X⟧}
    (hf : constantCoeff f = 1) :
    expand p hp (invOfUnit f 1) = invOfUnit (expand p hp f) 1 := by
  have hexp : constantCoeff (expand p hp f) = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, ← Nat.mul_zero p, coeff_expand_mul,
      coeff_zero_eq_constantCoeff_apply, hf]
  refine (isUnit_iff_constantCoeff.mpr (hexp ▸ isUnit_one)).mul_left_cancel ?_
  rw [← map_mul, mul_invOfUnit _ 1 hf, map_one, mul_invOfUnit _ 1 hexp]

/-- Finite set of multiplicity tuples `f : Fin m → ℕ` of partitions of `k` into parts `≤ m`. -/
def boundedMultSet (m k : ℕ) : Finset (Fin m → ℕ) :=
  (Fintype.piFinset fun _ : Fin m ↦ Finset.range (k + 1)).filter
    fun f ↦ ∑ j : Fin m, (j.1 + 1) * f j = k

/-- Definitional formula for `boundedMultSet`. -/
theorem boundedMultSet_def (m k : ℕ) :
    boundedMultSet m k = (Fintype.piFinset fun _ : Fin m ↦ Finset.range (k + 1)).filter
      fun f ↦ ∑ j : Fin m, (j.1 + 1) * f j = k := by rfl

@[simp]
theorem mem_boundedMultSet {m k : ℕ} {f : Fin m → ℕ} :
    f ∈ boundedMultSet m k ↔ ∑ j : Fin m, (j.1 + 1) * f j = k := by
  simp only [boundedMultSet_def, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    and_iff_right_iff_imp]
  intro hsum j
  have hle : (j.1 + 1) * f j ≤ k := hsum ▸ Finset.single_le_sum
    (f := fun i : Fin m ↦ (i.1 + 1) * f i) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
  have h1 : f j ≤ (j.1 + 1) * f j := Nat.le_mul_of_pos_left (f j) (Nat.succ_pos j.1)
  omega

private lemma rowLens_ofPartition_eq_parts {n : ℕ} (p : n.Partition) :
    ((YoungDiagram.ofPartition p).rowLens : Multiset ℕ) = p.parts := by
  ext r; rw [← YoungDiagram.rowMult_eq_count_rowLens, YoungDiagram.rowMult_ofPartition]

private lemma parts_toPartition_eq_rowLens {k : ℕ} {τ : YoungDiagram} (hcard : τ.card = k) :
    (τ.toPartition hcard).parts = (τ.rowLens : Multiset ℕ) := by
  have h := rowLens_ofPartition_eq_parts (τ.toPartition hcard)
  rwa [YoungDiagram.ofPartition_toPartition hcard] at h

private lemma multiset_eq_sum_replicate {M : Multiset ℕ} {m : ℕ}
    (hpos : ∀ a ∈ M, 0 < a) (hle : ∀ a ∈ M, a ≤ m) :
    M = ∑ j : Fin m, Multiset.replicate (M.count (j.1 + 1)) (j.1 + 1) := by
  ext r; rw [Multiset.count_sum']
  by_cases hr : 1 ≤ r ∧ r ≤ m
  · let j₀ : Fin m := ⟨r - 1, by omega⟩
    rw [Finset.sum_eq_single j₀]
    · simp [j₀, show r - 1 + 1 = r by omega]
    · intro j _ hj; rw [Multiset.count_replicate,
        ite_eq_right_iff.mpr fun h ↦ False.elim (hj (Fin.ext (by dsimp [j₀]; omega)))]
    · exact fun h ↦ absurd (Finset.mem_univ j₀) h
  · rw [Multiset.count_eq_zero.mpr fun hmem ↦ hr ⟨hpos r hmem, hle r hmem⟩]
    symm; refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [Multiset.count_replicate,
      ite_eq_right_iff.mpr fun h ↦ False.elim (hr ⟨by omega, by omega⟩)]

private def boundedMultPart {m k : ℕ} (f : Fin m → ℕ) (hf : f ∈ boundedMultSet m k) :
    k.Partition :=
  { parts := ∑ j : Fin m, Multiset.replicate (f j) (j.1 + 1)
    parts_pos := fun ha ↦ by
      rcases Multiset.mem_sum.mp ha with ⟨j, _, hj⟩
      have := Multiset.eq_of_mem_replicate hj; omega
    parts_sum := by
      rw [Multiset.sum_sum]
      simpa [Multiset.sum_replicate, smul_eq_mul, mul_comm] using mem_boundedMultSet.mp hf }

private def ofBoundedMult {m k : ℕ} (f : Fin m → ℕ) (hf : f ∈ boundedMultSet m k) :
    YoungDiagram := YoungDiagram.ofPartition (boundedMultPart f hf)

private lemma card_ofBoundedMult {m k : ℕ} (f : Fin m → ℕ) (hf : f ∈ boundedMultSet m k) :
    (ofBoundedMult f hf).card = k := YoungDiagram.card_ofPartition _

private lemma rowMult_ofBoundedMult {m k : ℕ} (f : Fin m → ℕ) (hf : f ∈ boundedMultSet m k)
    (j : Fin m) : (ofBoundedMult f hf).rowMult (j.1 + 1) = f j := by
  rw [ofBoundedMult, YoungDiagram.rowMult_ofPartition, boundedMultPart, Multiset.count_sum',
    Finset.sum_eq_single j]
  · simp
  · intro i _ hi; rw [Multiset.count_replicate,
      ite_eq_right_iff.mpr fun h ↦ False.elim (hi (Fin.ext (by omega)))]
  · exact fun h ↦ absurd (Finset.mem_univ j) h

private lemma rowLen_zero_ofBoundedMult_le {m k : ℕ} (f : Fin m → ℕ)
    (hf : f ∈ boundedMultSet m k) : (ofBoundedMult f hf).rowLen 0 ≤ m := by
  by_contra hgt
  have h0 : 0 < (ofBoundedMult f hf).colLen 0 :=
    YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_iff_lt_rowLen.mpr (by omega))
  set r := (ofBoundedMult f hf).rowLen 0
  have hpos : 1 ≤ (ofBoundedMult f hf).rowMult r := by
    rw [YoungDiagram.rowMult_def]
    exact Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h0, rfl⟩⟩
  have hcnt : (ofBoundedMult f hf).rowMult r = 0 := by
    rw [ofBoundedMult, YoungDiagram.rowMult_ofPartition, boundedMultPart, Multiset.count_sum']
    exact Finset.sum_eq_zero fun j _ ↦ by
      rw [Multiset.count_replicate, ite_eq_right_iff.mpr fun h ↦ by omega]
  omega

private lemma parts_le_of_rowLen_zero_le {m k : ℕ} {τ : YoungDiagram}
    (hrow : τ.rowLen 0 ≤ m) (hcard : τ.card = k) :
    ∀ a ∈ (τ.toPartition hcard).parts, a ≤ m := fun a ha ↦ by
  by_contra hgt
  have hcnt : (τ.toPartition hcard).parts.count a = 0 := by
    rw [parts_toPartition_eq_rowLens, ← YoungDiagram.rowMult_eq_count_rowLens]
    exact YoungDiagram.rowMult_eq_zero_of_rowLen_zero_lt (by omega)
  exact (Multiset.count_pos.mpr ha).ne' hcnt

private lemma rowMult_mem_boundedMultSet {m k : ℕ} {τ : YoungDiagram}
    (hrow : τ.rowLen 0 ≤ m) (hcard : τ.card = k) :
    (fun j : Fin m ↦ τ.rowMult (j.1 + 1)) ∈ boundedMultSet m k := by
  rw [mem_boundedMultSet]; let p := τ.toPartition hcard
  have hsum := congrArg Multiset.sum (multiset_eq_sum_replicate
    (fun _ ha ↦ p.parts_pos ha) (parts_le_of_rowLen_zero_le hrow hcard))
  rw [p.parts_sum, Multiset.sum_sum] at hsum; rw [hsum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [parts_toPartition_eq_rowLens, ← YoungDiagram.rowMult_eq_count_rowLens,
    Multiset.sum_replicate, smul_eq_mul, mul_comm]

private lemma ofBoundedMult_rowMult {m k : ℕ} {τ : YoungDiagram}
    (hrow : τ.rowLen 0 ≤ m) (hcard : τ.card = k) :
    ofBoundedMult (fun j : Fin m ↦ τ.rowMult (j.1 + 1))
      (rowMult_mem_boundedMultSet hrow hcard) = τ := by
  have hEqP : boundedMultPart (fun j : Fin m ↦ τ.rowMult (j.1 + 1))
      (rowMult_mem_boundedMultSet hrow hcard) = τ.toPartition hcard := by
    apply Nat.Partition.ext; dsimp only [boundedMultPart]
    rw [multiset_eq_sum_replicate (fun _ ha ↦ (τ.toPartition hcard).parts_pos ha)
      (parts_le_of_rowLen_zero_le hrow hcard)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [parts_toPartition_eq_rowLens, ← YoungDiagram.rowMult_eq_count_rowLens]
  rw [ofBoundedMult, hEqP, YoungDiagram.ofPartition_toPartition hcard]

private lemma hookCount_one_eq_card_filter_fin {m : ℕ} {τ : YoungDiagram}
    (hrow : τ.rowLen 0 ≤ m) :
    τ.hookCount 1 = (Finset.univ.filter fun j : Fin m ↦ 1 ≤ τ.rowMult (j.1 + 1)).card := by
  rw [YoungDiagram.hookCount_one_eq_card_filter τ hrow]
  refine Finset.card_bij
    (fun i hi ↦ (⟨i, Finset.mem_range.mp (Finset.mem_filter.mp hi).1⟩ : Fin m))
    (fun _ hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩)
    (fun _ _ _ _ h ↦ congrArg Fin.val h)
    (fun j hj ↦ ⟨j.1, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr j.2, (Finset.mem_filter.mp hj).2⟩, rfl⟩)

private lemma rowLen_zero_eq_iff_rowMult_pos {m : ℕ} {τ : YoungDiagram}
    (hrow : τ.rowLen 0 ≤ m + 1) : τ.rowLen 0 = m + 1 ↔ 1 ≤ τ.rowMult (m + 1) := by
  constructor
  · intro heq
    have h0 : 0 < τ.colLen 0 :=
      YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_iff_lt_rowLen.mpr (by omega))
    rw [YoungDiagram.rowMult_def]
    exact Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h0, heq⟩⟩
  · intro hpos; rw [YoungDiagram.rowMult_def] at hpos
    rcases Finset.card_pos.mp hpos with ⟨i, hi⟩
    have hiEq : τ.rowLen i = m + 1 := (Finset.mem_filter.mp hi).2
    have hle := τ.rowLen_anti 0 i (Nat.zero_le i); omega

private noncomputable def singlePartHookSeries {S : Type*} [CommRing S] (y : S) (j : ℕ) : S⟦X⟧ :=
  PowerSeries.mk fun n ↦ if n = 0 then 1 else if (j + 1) ∣ n then y else 0

private lemma one_sub_X_pow_mul_singlePartHookSeries {S : Type*} [CommRing S] (y : S) (j : ℕ) :
    (1 - (X : S⟦X⟧) ^ (j + 1)) * singlePartHookSeries y j =
      1 - C (1 - y) * (X : S⟦X⟧) ^ (j + 1) := by
  refine PowerSeries.ext fun n ↦ ?_
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul', singlePartHookSeries, coeff_mk,
    map_sub, coeff_one, coeff_C_mul, PowerSeries.coeff_X_pow]
  by_cases h0 : n = 0
  · subst h0; simp
  · by_cases hlt : n < j + 1
    · have hndvd : ¬ (j + 1) ∣ n := fun h ↦ by have := Nat.le_of_dvd (by omega) h; omega
      simp [h0, hndvd, show n ≠ j + 1 by omega, show ¬ j + 1 ≤ n by omega]
    · by_cases heq : n = j + 1
      · subst heq; simp
      · have hle : j + 1 ≤ n := by omega
        have hsub0 : n - (j + 1) ≠ 0 := by omega
        have hdvd : (j + 1) ∣ (n - (j + 1)) ↔ (j + 1) ∣ n :=
          ⟨fun ⟨c, hc⟩ ↦ ⟨c + 1, by rw [mul_add, mul_one]; omega⟩, fun ⟨c, hc⟩ ↦ by
            cases c with
            | zero => omega
            | succ c' => exact ⟨c', by rw [mul_add, mul_one] at hc; omega⟩⟩
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h h0, ite_eq_left_iff.mpr fun h ↦ absurd hle h,
          coeff_mk, ite_eq_right_iff.mpr fun h ↦ absurd h hsub0,
          ite_eq_right_iff.mpr fun h ↦ absurd h h0, ite_eq_right_iff.mpr fun h ↦ absurd h heq]
        simp only [hdvd, sub_self, mul_zero]

private lemma one_sub_X_pow_mul_singlePartHookSeries_sub_one {S : Type*} [CommRing S] (y : S)
    (j : ℕ) :
    (1 - (X : S⟦X⟧) ^ (j + 1)) * (singlePartHookSeries y j - 1) =
      C y * (X : S⟦X⟧) ^ (j + 1) := by
  rw [mul_sub, mul_one, one_sub_X_pow_mul_singlePartHookSeries,
    show (1 : S⟦X⟧) - C (1 - y) * X ^ (j + 1) - (1 - X ^ (j + 1)) =
      (1 - C (1 - y)) * X ^ (j + 1) by ring, map_sub, map_one, sub_sub_cancel]

/-- Bounded-parts $1$-hook generating series `∑_{τ : rowLen 0 ≤ m} y^{n_1(τ)} X^{|τ|} ∈ S⟦X⟧`. -/
noncomputable def boundedOneHookSeries {S : Type*} [CommRing S] (y : S) (m : ℕ) : S⟦X⟧ :=
  PowerSeries.mk fun k ↦
    ∑ f ∈ boundedMultSet m k, y ^ (Finset.univ.filter fun j : Fin m ↦ 1 ≤ f j).card

/-- Definitional formula for `boundedOneHookSeries`. -/
theorem boundedOneHookSeries_def {S : Type*} [CommRing S] (y : S) (m : ℕ) :
    boundedOneHookSeries y m = PowerSeries.mk fun k ↦
      ∑ f ∈ boundedMultSet m k, y ^ (Finset.univ.filter fun j : Fin m ↦ 1 ≤ f j).card := by rfl

@[simp]
theorem coeff_boundedOneHookSeries {S : Type*} [CommRing S] (y : S) (m k : ℕ) :
    (boundedOneHookSeries y m).coeff k =
      ∑ f ∈ boundedMultSet m k, y ^ (Finset.univ.filter fun j : Fin m ↦ 1 ≤ f j).card := by
  rw [boundedOneHookSeries_def, coeff_mk]

private lemma boundedOneHookSeries_zero {S : Type*} [CommRing S] (y : S) :
    boundedOneHookSeries y 0 = 1 := by
  refine PowerSeries.ext fun k ↦ ?_; rw [coeff_boundedOneHookSeries, coeff_one]
  by_cases hk : k = 0
  · subst hk
    have hset : boundedMultSet 0 0 = {Fin.elim0} := by
      ext f; simp [mem_boundedMultSet, funext_iff]
    rw [hset, Finset.sum_singleton, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]; simp
  · have hset : boundedMultSet 0 k = ∅ := by ext f; simp [mem_boundedMultSet, Ne.symm hk]
    rw [hset, Finset.sum_empty, ite_eq_right_iff.mpr fun h ↦ absurd h hk]

private lemma snoc_eq_self {m : ℕ} (f : Fin (m + 1) → ℕ) {c : ℕ} (h : f (Fin.last m) = c) :
    Fin.snoc (α := fun _ ↦ ℕ) (fun j : Fin m ↦ f j.castSucc) c = f := by
  ext j; refine Fin.lastCases ?_ (fun i ↦ by simp [Fin.snoc_castSucc]) j; simp [Fin.snoc_last, h]

private lemma card_filter_snoc {m : ℕ} (g : Fin m → ℕ) (c : ℕ) :
    (Finset.univ.filter fun j : Fin (m + 1) ↦ 1 ≤ Fin.snoc (α := fun _ ↦ ℕ) g c j).card =
      (Finset.univ.filter fun j : Fin m ↦ 1 ≤ g j).card + if c = 0 then 0 else 1 := by
  have hsum : ∀ {n : ℕ} (h : Fin n → ℕ),
      (Finset.univ.filter fun j : Fin n ↦ 1 ≤ h j).card =
        ∑ j : Fin n, if 1 ≤ h j then 1 else 0 := fun h ↦ by rw [Finset.sum_boole, Nat.cast_id]
  rw [hsum, hsum, Fin.sum_univ_castSucc]; congr 1
  · exact Finset.sum_congr rfl fun j _ ↦ by simp [Fin.snoc_castSucc]
  · simp only [Fin.snoc_last]; by_cases hc : c = 0 <;> simp [hc]

private lemma boundedOneHookSeries_succ {S : Type*} [CommRing S] (y : S) (m : ℕ) :
    boundedOneHookSeries y (m + 1) = boundedOneHookSeries y m * singlePartHookSeries y m := by
  refine PowerSeries.ext fun k ↦ ?_; rw [coeff_boundedOneHookSeries, coeff_mul]
  let split : (Fin (m + 1) → ℕ) → ℕ × ℕ := fun f ↦
    (∑ j : Fin m, (j.1 + 1) * f j.castSucc, (m + 1) * f (Fin.last m))
  have hmaps : ∀ f ∈ boundedMultSet (m + 1) k, split f ∈ Finset.antidiagonal k := fun f hf ↦ by
    rw [Finset.mem_antidiagonal]
    have hsum := mem_boundedMultSet.mp hf; rw [Fin.sum_univ_castSucc] at hsum; exact hsum
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun ab hab ↦ ?_
  rw [Finset.mem_antidiagonal] at hab
  rw [coeff_boundedOneHookSeries, singlePartHookSeries, coeff_mk]
  by_cases hdvd : (m + 1) ∣ ab.2
  · set c := ab.2 / (m + 1)
    have hc_mul : (m + 1) * c = ab.2 := Nat.mul_div_cancel' hdvd
    have hc0 : c = 0 ↔ ab.2 = 0 :=
      ⟨fun h ↦ by rw [← hc_mul, h, mul_zero], fun h ↦ by simp [c, h]⟩
    have hfac : (if ab.2 = 0 then (1 : S) else if (m + 1) ∣ ab.2 then y else 0) =
        y ^ (if c = 0 then 0 else 1) := by
      by_cases hb : ab.2 = 0
      · simp [hb, hc0.mpr hb]
      · simp [hb, hdvd, mt hc0.mp hb]
    have hfc_of : ∀ f ∈ (boundedMultSet (m + 1) k).filter (fun f ↦ split f = ab),
        f (Fin.last m) = c := fun f hf ↦ Nat.eq_of_mul_eq_mul_left (Nat.succ_pos m)
      ((congrArg Prod.snd (Finset.mem_filter.mp hf).2).trans hc_mul.symm)
    rw [hfac, Finset.sum_mul]
    refine Finset.sum_nbij' (fun f j ↦ f j.castSucc) (fun g ↦ Fin.snoc (α := fun _ ↦ ℕ) g c)
      (fun f hf ↦ mem_boundedMultSet.mpr (congrArg Prod.fst (Finset.mem_filter.mp hf).2))
      (fun g hg ↦ Finset.mem_filter.mpr ⟨mem_boundedMultSet.mpr (by
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.val_last, hc_mul]
        have := mem_boundedMultSet.mp hg; omega),
        Prod.ext (by simpa [split] using mem_boundedMultSet.mp hg) (by simp [split, hc_mul])⟩)
      (fun f hf ↦ snoc_eq_self f (hfc_of f hf))
      (fun g _ ↦ by ext j; simp [Fin.snoc_castSucc])
      (fun f hf ↦ by
        conv_lhs => rw [← snoc_eq_self f (hfc_of f hf)]
        rw [card_filter_snoc, pow_add])
  · have hb0 : ab.2 ≠ 0 := fun h ↦ hdvd (h ▸ dvd_zero _)
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hb0, ite_eq_right_iff.mpr fun h ↦ absurd h hdvd,
      mul_zero]
    exact Finset.sum_eq_zero fun f hf ↦
      absurd ⟨f (Fin.last m), (congrArg Prod.snd (Finset.mem_filter.mp hf).2).symm⟩ hdvd

/-- Finite-product identity `boundedOneHookSeries y m * (X; X)_m = ((1 - y) X; X)_m`. -/
theorem boundedOneHookSeries_mul_qPochhammer {S : Type*} [CommRing S] (y : S) (m : ℕ) :
    boundedOneHookSeries y m * qPochhammer (X : S⟦X⟧) X m =
      qPochhammer (C (1 - y) * X) X m := by
  induction m with
  | zero => simp [boundedOneHookSeries_zero]
  | succ m ih =>
    rw [boundedOneHookSeries_succ, qPochhammer_succ_right, qPochhammer_succ_right]
    have hX : (X : S⟦X⟧) * X ^ m = X ^ (m + 1) := by rw [pow_succ']
    rw [show boundedOneHookSeries y m * singlePartHookSeries y m *
        (qPochhammer X X m * (1 - X * X ^ m)) = (boundedOneHookSeries y m * qPochhammer X X m) *
        ((1 - X ^ (m + 1)) * singlePartHookSeries y m) by rw [hX]; ring,
      ih, one_sub_X_pow_mul_singlePartHookSeries, mul_assoc (C (1 - y)), hX]

/-- Explicit rational $q$-Pochhammer formula `((1 - y) X; X)_m / (X; X)_m` for
`boundedOneHookSeries`. -/
theorem boundedOneHookSeries_eq {S : Type*} [CommRing S] (y : S) (m : ℕ) :
    boundedOneHookSeries y m =
      qPochhammer (C (1 - y) * X) X m * invOfUnit (qPochhammer (X : S⟦X⟧) X m) 1 := by
  have hcc : constantCoeff (qPochhammer (X : S⟦X⟧) X m) = 1 :=
    constantCoeff_qPochhammer_eq_one (by simp) m
  rw [← boundedOneHookSeries_mul_qPochhammer, mul_assoc, mul_invOfUnit _ 1 hcc, mul_one]

private noncomputable def exactMaxPartOneHookSeries {S : Type*} [CommRing S] (y : S) (m : ℕ) :
    S⟦X⟧ :=
  PowerSeries.mk fun k ↦
    ∑ f ∈ (boundedMultSet (m + 1) k).filter (fun f ↦ 1 ≤ f (Fin.last m)),
      y ^ (Finset.univ.filter fun j : Fin (m + 1) ↦ 1 ≤ f j).card

private lemma boundedOneHookSeries_succ_eq_add_exactMaxPart {S : Type*} [CommRing S] (y : S)
    (m : ℕ) :
    boundedOneHookSeries y (m + 1) =
      boundedOneHookSeries y m + exactMaxPartOneHookSeries y m := by
  refine PowerSeries.ext fun k ↦ ?_
  rw [map_add, coeff_boundedOneHookSeries, coeff_boundedOneHookSeries,
    exactMaxPartOneHookSeries, coeff_mk, ← Finset.sum_filter_add_sum_filter_not
      (boundedMultSet (m + 1) k) (fun f ↦ f (Fin.last m) = 0)]
  congr 1
  · refine Finset.sum_nbij' (fun f j ↦ f j.castSucc) (fun g ↦ Fin.snoc (α := fun _ ↦ ℕ) g 0)
      (fun f hf ↦ by
        rcases Finset.mem_filter.mp hf with ⟨hmem, hf0⟩
        have hsum := mem_boundedMultSet.mp hmem
        rw [Fin.sum_univ_castSucc, hf0, mul_zero, add_zero] at hsum
        exact mem_boundedMultSet.mpr hsum)
      (fun g hg ↦ Finset.mem_filter.mpr ⟨mem_boundedMultSet.mpr (by
        rw [Fin.sum_univ_castSucc]
        simpa [Fin.snoc_castSucc, Fin.snoc_last] using mem_boundedMultSet.mp hg),
        by simp [Fin.snoc_last]⟩)
      (fun f hf ↦ snoc_eq_self f (Finset.mem_filter.mp hf).2)
      (fun g _ ↦ by ext j; simp [Fin.snoc_castSucc])
      (fun f hf ↦ by
        conv_lhs => rw [← snoc_eq_self f (Finset.mem_filter.mp hf).2]
        rw [card_filter_snoc]; simp)
  · exact Finset.sum_congr
      (by ext f; simp only [Finset.mem_filter]; exact and_congr_right fun _ ↦ by omega)
      fun _ _ ↦ rfl

private lemma exactMaxPartOneHookSeries_eq {S : Type*} [CommRing S] (y : S) (m : ℕ) :
    exactMaxPartOneHookSeries y m =
      C y * (X : S⟦X⟧) ^ (m + 1) * qPochhammer (C (1 - y) * X) X m *
        invOfUnit (qPochhammer (X : S⟦X⟧) X (m + 1)) 1 := by
  have hdiff : exactMaxPartOneHookSeries y m =
      boundedOneHookSeries y m * (singlePartHookSeries y m - 1) := by
    have h1 := boundedOneHookSeries_succ_eq_add_exactMaxPart y m
    rw [boundedOneHookSeries_succ] at h1; linear_combination -h1
  have hmul : exactMaxPartOneHookSeries y m * qPochhammer (X : S⟦X⟧) X (m + 1) =
      C y * (X : S⟦X⟧) ^ (m + 1) * qPochhammer (C (1 - y) * X) X m := by
    rw [hdiff, qPochhammer_succ_right]
    have hX : (X : S⟦X⟧) * X ^ m = X ^ (m + 1) := by rw [pow_succ']
    rw [show boundedOneHookSeries y m * (singlePartHookSeries y m - 1) *
        (qPochhammer X X m * (1 - X * X ^ m)) = (boundedOneHookSeries y m * qPochhammer X X m) *
        ((1 - X ^ (m + 1)) * (singlePartHookSeries y m - 1)) by rw [hX]; ring,
      boundedOneHookSeries_mul_qPochhammer, one_sub_X_pow_mul_singlePartHookSeries_sub_one]; ring
  have hcc := constantCoeff_qPochhammer_eq_one (a := (X : S⟦X⟧)) (q := X) (by simp) (m + 1)
  rw [← hmul, mul_assoc, mul_invOfUnit _ 1 hcc, mul_one]

/-- The `(m + 1)`-st Durfee-square summand of $D_1(x; q)$. -/
noncomputable def scTypeOneTerm (R : Type*) [CommRing R] (m : ℕ) : (Polynomial R)⟦X⟧ :=
  C (Polynomial.X : Polynomial R) * X ^ ((m + 1) ^ 2) *
    qPochhammer (C (1 - Polynomial.X ^ 2) * X ^ 2) (X ^ 2) m *
    invOfUnit (qPochhammer (X ^ 2) (X ^ 2) m) 1

/-- Definitional formula for `scTypeOneTerm`. -/
theorem scTypeOneTerm_def (R : Type*) [CommRing R] (m : ℕ) :
    scTypeOneTerm R m = C (Polynomial.X : Polynomial R) * X ^ ((m + 1) ^ 2) *
      qPochhammer (C (1 - Polynomial.X ^ 2) * X ^ 2) (X ^ 2) m *
      invOfUnit (qPochhammer (X ^ 2) (X ^ 2) m) 1 := by rfl

/-- The `(m + 1)`-st Durfee-square summand of $D_2(x; q)$. -/
noncomputable def scTypeTwoTerm (R : Type*) [CommRing R] (m : ℕ) : (Polynomial R)⟦X⟧ :=
  C ((Polynomial.X : Polynomial R) ^ 2) * X ^ ((m + 1) ^ 2 + 2 * (m + 1)) *
    qPochhammer (C (1 - Polynomial.X ^ 2) * X ^ 2) (X ^ 2) m *
    invOfUnit (qPochhammer (X ^ 2) (X ^ 2) (m + 1)) 1

/-- Definitional formula for `scTypeTwoTerm`. -/
theorem scTypeTwoTerm_def (R : Type*) [CommRing R] (m : ℕ) :
    scTypeTwoTerm R m = C ((Polynomial.X : Polynomial R) ^ 2) * X ^ ((m + 1) ^ 2 + 2 * (m + 1)) *
      qPochhammer (C (1 - Polynomial.X ^ 2) * X ^ 2) (X ^ 2) m *
      invOfUnit (qPochhammer (X ^ 2) (X ^ 2) (m + 1)) 1 := by rfl

/-- The `(m + 1)`-st combined Durfee-square summand of the $1$-hook generating series. -/
noncomputable def gen1Term (R : Type*) [CommRing R] (m : ℕ) : (Polynomial R)⟦X⟧ :=
  X ^ ((m + 1) ^ 2) * (1 - C (1 - (Polynomial.X : Polynomial R)) * X ^ (2 * (m + 1))) *
    qPochhammer (C (1 - Polynomial.X ^ 2) * X ^ 2) (X ^ 2) m *
    invOfUnit (qPochhammer (X ^ 2) (X ^ 2) (m + 1)) 1

/-- Definitional formula for `gen1Term`. -/
theorem gen1Term_def (R : Type*) [CommRing R] (m : ℕ) :
    gen1Term R m =
      X ^ ((m + 1) ^ 2) * (1 - C (1 - (Polynomial.X : Polynomial R)) * X ^ (2 * (m + 1))) *
        qPochhammer (C (1 - Polynomial.X ^ 2) * X ^ 2) (X ^ 2) m *
        invOfUnit (qPochhammer (X ^ 2) (X ^ 2) (m + 1)) 1 := by rfl

private lemma scTypeOneTerm_eq_expand (R : Type*) [CommRing R] (m : ℕ) :
    scTypeOneTerm R m =
      C (Polynomial.X : Polynomial R) * X ^ ((m + 1) ^ 2) *
        expand 2 (NeZero.ne 2) (boundedOneHookSeries ((Polynomial.X : Polynomial R) ^ 2) m) := by
  rw [boundedOneHookSeries_eq, map_mul, expand_qPochhammer,
    expand_invOfUnit (NeZero.ne 2) (constantCoeff_qPochhammer_eq_one (by simp) m),
    expand_qPochhammer, map_mul, expand_C, expand_X, scTypeOneTerm_def]; ring

private lemma scTypeTwoTerm_eq_expand (R : Type*) [CommRing R] (m : ℕ) :
    scTypeTwoTerm R m =
      X ^ ((m + 1) ^ 2) *
        expand 2 (NeZero.ne 2)
          (exactMaxPartOneHookSeries ((Polynomial.X : Polynomial R) ^ 2) m) := by
  have hcc := constantCoeff_qPochhammer_eq_one
    (a := (X : (Polynomial R)⟦X⟧)) (q := X) (by simp) (m + 1)
  simp only [exactMaxPartOneHookSeries_eq, map_mul, map_pow, expand_C, expand_X,
    expand_qPochhammer, expand_invOfUnit (NeZero.ne 2) hcc, scTypeTwoTerm_def, ← pow_mul, pow_add]
  ring

private lemma coeff_X_pow_mul_expand_two {S : Type*} [CommRing S] (a n : ℕ) (f : S⟦X⟧) :
    coeff n (X ^ a * expand 2 (NeZero.ne 2) f) =
      if a ≤ n ∧ 2 ∣ (n - a) then coeff ((n - a) / 2) f else 0 := by
  rw [coeff_X_pow_mul']
  by_cases hle : a ≤ n
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hle h, coeff_expand]
    by_cases he : 2 ∣ (n - a) <;> simp [hle, he]
  · simp [hle]

private lemma sum_selfConj_durfee_fiber {R : Type*} [CommRing R] (n m M : ℕ) (hM : M ≤ m + 1)
    (P : YoungDiagram → Prop) [DecidablePred P] (Q : (Fin M → ℕ) → Prop) [DecidablePred Q]
    (hP_le : ∀ τ, P τ → τ.rowLen 0 ≤ M)
    (hPQ : ∀ τ, τ.rowLen 0 ≤ M → (P τ ↔ Q (fun j : Fin M ↦ τ.rowMult (j.1 + 1))))
    (w : ℕ → Polynomial R) :
    (∑ p ∈ (selfConjugates n).filter
        (fun p ↦ p.durfee = m + 1 ∧ P (YoungDiagram.ofPartition p).durfeeBottomLeg),
      w ((YoungDiagram.ofPartition p).durfeeBottomLeg.hookCount 1)) =
    if (m + 1) ^ 2 ≤ n ∧ 2 ∣ (n - (m + 1) ^ 2) then
      ∑ f ∈ (boundedMultSet M ((n - (m + 1) ^ 2) / 2)).filter Q,
        w (Finset.univ.filter fun j : Fin M ↦ 1 ≤ f j).card
    else 0 := by
  by_cases hcond : (m + 1) ^ 2 ≤ n ∧ 2 ∣ (n - (m + 1) ^ 2)
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hcond h]
    set k := (n - (m + 1) ^ 2) / 2
    have hnk : (m + 1) ^ 2 + 2 * k = n := by have := Nat.mul_div_cancel' hcond.2; omega
    let toF : n.Partition → (Fin M → ℕ) := fun p j ↦
      (YoungDiagram.ofPartition p).durfeeBottomLeg.rowMult (j.1 + 1)
    let fromF : (Fin M → ℕ) → n.Partition := fun f ↦
      if hf : f ∈ boundedMultSet M k then
        (YoungDiagram.ofDurfeeDecomp (m + 1) (ofBoundedMult f hf) (ofBoundedMult f hf)
          ((rowLen_zero_ofBoundedMult_le f hf).trans hM)
          ((rowLen_zero_ofBoundedMult_le f hf).trans hM)).toPartition
            (by rw [YoungDiagram.card_ofDurfeeDecomp, card_ofBoundedMult]; omega)
      else default
    have hcard_of : ∀ p : n.Partition, IsSelfConjugateDiagram (YoungDiagram.ofPartition p) →
        p.durfee = m + 1 → (YoungDiagram.ofPartition p).durfeeBottomLeg.card = k :=
      fun p hsc hd ↦ by
        have hc := hsc.card_eq_durfee_sq_add_two_mul
        rw [YoungDiagram.card_ofPartition, ← Nat.Partition.durfee_def, hd] at hc; omega
    refine Finset.sum_nbij' toF fromF
      (fun p hp ↦ by
        rcases Finset.mem_filter.mp hp with ⟨hpSC, hdur, hP⟩
        have hsc := isSelfConjugate_iff_ofPartition.mp (mem_selfConjugates.mp hpSC)
        have hrow := hP_le _ hP
        exact Finset.mem_filter.mpr
          ⟨rowMult_mem_boundedMultSet hrow (hcard_of p hsc hdur), (hPQ _ hrow).mp hP⟩)
      (fun f hf ↦ by
        rcases Finset.mem_filter.mp hf with ⟨hmem, hQ⟩
        simp only [fromF, hmem, ↓reduceDIte]
        set τ := ofBoundedMult f hmem
        have hτM := rowLen_zero_ofBoundedMult_le f hmem
        set μ := YoungDiagram.ofDurfeeDecomp (m + 1) τ τ (hτM.trans hM) (hτM.trans hM)
        have hcard : μ.card = n := by
          rw [YoungDiagram.card_ofDurfeeDecomp, card_ofBoundedMult]; omega
        have hof := YoungDiagram.ofPartition_toPartition hcard
        exact Finset.mem_filter.mpr ⟨mem_selfConjugates.mpr (isSelfConjugate_iff_ofPartition.mpr
          (hof ▸ isSelfConjugateDiagram_ofDurfeeDecomp _ _ _)),
          by rw [Nat.Partition.durfee_def, hof, YoungDiagram.durfee_ofDurfeeDecomp],
          by rw [hof, YoungDiagram.durfeeBottomLeg_ofDurfeeDecomp]
             exact (hPQ τ hτM).mpr (by
               convert hQ using 1; ext j; exact rowMult_ofBoundedMult f hmem j)⟩)
      (fun p hp ↦ by
        rcases Finset.mem_filter.mp hp with ⟨hpSC, hdur, hP⟩
        have hsc := isSelfConjugate_iff_ofPartition.mp (mem_selfConjugates.mp hpSC)
        have hrow := hP_le _ hP; have hcard := hcard_of p hsc hdur
        have hmem : toF p ∈ boundedMultSet M k := rowMult_mem_boundedMultSet hrow hcard
        simp only [fromF, hmem, ↓reduceDIte]
        have hτ : ofBoundedMult (toF p) hmem = (YoungDiagram.ofPartition p).durfeeBottomLeg :=
          ofBoundedMult_rowMult hrow hcard
        have hμ : YoungDiagram.ofDurfeeDecomp (m + 1) (ofBoundedMult (toF p) hmem)
            (ofBoundedMult (toF p) hmem) ((rowLen_zero_ofBoundedMult_le _ hmem).trans hM)
            ((rowLen_zero_ofBoundedMult_le _ hmem).trans hM) = YoungDiagram.ofPartition p := by
          have h1 := ofDurfeeDecomp_selfConj_eq hsc (by rwa [← Nat.Partition.durfee_def])
            (hrow.trans hM)
          conv_rhs => rw [← h1]
          ext c; simp only [hτ]
        apply Nat.Partition.ext
        rw [← rowLens_ofPartition_eq_parts, ← rowLens_ofPartition_eq_parts,
          YoungDiagram.ofPartition_toPartition, hμ])
      (fun f hf ↦ by
        rcases Finset.mem_filter.mp hf with ⟨hmem, _⟩
        simp only [toF, fromF, hmem, ↓reduceDIte]; ext j
        rw [YoungDiagram.ofPartition_toPartition, YoungDiagram.durfeeBottomLeg_ofDurfeeDecomp,
          rowMult_ofBoundedMult])
      (fun p hp ↦ by
        rcases Finset.mem_filter.mp hp with ⟨_, _, hP⟩
        rw [hookCount_one_eq_card_filter_fin (hP_le _ hP)])
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hcond]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    rcases Finset.mem_filter.mp hp with ⟨hpSC, hdur, _⟩
    have hc := (isSelfConjugate_iff_ofPartition.mp
      (mem_selfConjugates.mp hpSC)).card_eq_durfee_sq_add_two_mul
    rw [YoungDiagram.card_ofPartition, ← Nat.Partition.durfee_def, hdur] at hc
    exact absurd ⟨by omega, ⟨(YoungDiagram.ofPartition p).durfeeBottomLeg.card, by omega⟩⟩ hcond

private lemma coeff_scTypeOne_durfee_fiber (R : Type*) [CommRing R] (n m : ℕ) :
    (∑ p ∈ ((selfConjugates n).filter IsTypeOnePartition).filter (fun p ↦ p.durfee - 1 = m),
        (Polynomial.X : Polynomial R) ^ (p.hookCount 1)) =
      coeff n (scTypeOneTerm R m) := by
  have hfilt : ((selfConjugates n).filter IsTypeOnePartition).filter (fun p ↦ p.durfee - 1 = m) =
      (selfConjugates n).filter (fun p ↦
        p.durfee = m + 1 ∧ (YoungDiagram.ofPartition p).durfeeBottomLeg.rowLen 0 ≤ m) := by
    refine Finset.ext fun p ↦ ?_
    simp only [Finset.mem_filter, mem_selfConjugates]
    simp only [isTypeOnePartition_iff, isTypeOne_iff, Nat.Partition.durfee_def]
    refine ⟨fun ⟨⟨hp, _, hne, hlt⟩, hsub⟩ ↦ by
      have := mt YoungDiagram.durfee_eq_zero_iff.mp hne; exact ⟨hp, by omega, by omega⟩,
      fun ⟨hp, hd, hle⟩ ↦ by
        have hne : YoungDiagram.ofPartition p ≠ ⊥ := fun h ↦ by
          rw [h, YoungDiagram.durfee_bot] at hd; omega
        exact ⟨⟨hp, isSelfConjugate_iff_ofPartition.mp hp, hne, by omega⟩, by omega⟩⟩
  rw [hfilt, Finset.sum_congr rfl (fun p hp ↦ show (Polynomial.X : Polynomial R) ^ p.hookCount 1 =
      Polynomial.X * (Polynomial.X ^ 2) ^ (YoungDiagram.ofPartition p).durfeeBottomLeg.hookCount 1
    by rcases Finset.mem_filter.mp hp with ⟨hpSC, hdur, hle⟩
       have hrec := ofDurfeeDecomp_selfConj_eq
         (isSelfConjugate_iff_ofPartition.mp (mem_selfConjugates.mp hpSC))
         (by rwa [← Nat.Partition.durfee_def]) (hle.trans (Nat.le_succ m))
       have hh1 : p.hookCount 1 =
           2 * (YoungDiagram.ofPartition p).durfeeBottomLeg.hookCount 1 + 1 := by
         conv_lhs => rw [Nat.Partition.hookCount_def, ← hrec]
         exact hookCount_one_ofDurfeeDecomp_of_lt (Nat.succ_pos m) (by omega)
       rw [hh1, pow_succ', pow_mul]),
    sum_selfConj_durfee_fiber n m m (Nat.le_succ m)
      (fun τ ↦ τ.rowLen 0 ≤ m) (fun _ ↦ True) (fun _ h ↦ h) (fun _ h ↦ by simp [h])
      (fun c ↦ (Polynomial.X : Polynomial R) * (Polynomial.X ^ 2) ^ c),
    scTypeOneTerm_eq_expand, mul_assoc, coeff_C_mul, coeff_X_pow_mul_expand_two]
  split_ifs <;> simp [Finset.mul_sum]

private lemma coeff_scTypeTwo_durfee_fiber (R : Type*) [CommRing R] (n m : ℕ) :
    (∑ p ∈ ((selfConjugates n).filter IsTypeTwoPartition).filter (fun p ↦ p.durfee - 1 = m),
        (Polynomial.X : Polynomial R) ^ (p.hookCount 1)) =
      coeff n (scTypeTwoTerm R m) := by
  have hfilt : ((selfConjugates n).filter IsTypeTwoPartition).filter (fun p ↦ p.durfee - 1 = m) =
      (selfConjugates n).filter (fun p ↦
        p.durfee = m + 1 ∧ (YoungDiagram.ofPartition p).durfeeBottomLeg.rowLen 0 = m + 1) := by
    refine Finset.ext fun p ↦ ?_
    simp only [Finset.mem_filter, mem_selfConjugates]
    simp only [isTypeTwoPartition_iff, isTypeTwo_iff, Nat.Partition.durfee_def]
    refine ⟨fun ⟨⟨hp, _, hne, heq⟩, hsub⟩ ↦ by
      have := mt YoungDiagram.durfee_eq_zero_iff.mp hne; exact ⟨hp, by omega, by omega⟩,
      fun ⟨hp, hd, heq⟩ ↦ by
        have hne : YoungDiagram.ofPartition p ≠ ⊥ := fun h ↦ by
          rw [h, YoungDiagram.durfee_bot] at hd; omega
        exact ⟨⟨hp, isSelfConjugate_iff_ofPartition.mp hp, hne, by omega⟩, by omega⟩⟩
  rw [hfilt, Finset.sum_congr rfl (fun p hp ↦ show (Polynomial.X : Polynomial R) ^ p.hookCount 1 =
      (Polynomial.X ^ 2) ^ (YoungDiagram.ofPartition p).durfeeBottomLeg.hookCount 1
    by rcases Finset.mem_filter.mp hp with ⟨hpSC, hdur, heq⟩
       have hrec := ofDurfeeDecomp_selfConj_eq
         (isSelfConjugate_iff_ofPartition.mp (mem_selfConjugates.mp hpSC))
         (by rwa [← Nat.Partition.durfee_def]) heq.le
       have hh1 : p.hookCount 1 = 2 * (YoungDiagram.ofPartition p).durfeeBottomLeg.hookCount 1 := by
         conv_lhs => rw [Nat.Partition.hookCount_def, ← hrec]
         exact hookCount_one_ofDurfeeDecomp_of_eq (Nat.succ_pos m) heq
       rw [hh1, pow_mul]),
    sum_selfConj_durfee_fiber n m (m + 1) le_rfl
      (fun τ ↦ τ.rowLen 0 = m + 1) (fun f ↦ 1 ≤ f (Fin.last m)) (fun _ h ↦ h.le)
      (fun τ hτ ↦ rowLen_zero_eq_iff_rowMult_pos hτ)
      (fun c ↦ ((Polynomial.X : Polynomial R) ^ 2) ^ c),
    scTypeTwoTerm_eq_expand, coeff_X_pow_mul_expand_two]
  split_ifs <;> simp [exactMaxPartOneHookSeries]

private lemma durfee_sub_one_mem_range {n : ℕ} (p : n.Partition) :
    p.durfee - 1 ∈ Finset.range (n + 1) := by
  have hsq := p.durfee_sq_le
  have hle : p.durfee ≤ p.durfee ^ 2 := Nat.le_self_pow two_ne_zero p.durfee
  exact Finset.mem_range.mpr (by omega)

/-- Closed-form series representation of $D_1(x; q)$. -/
theorem scTypeOneSeries_eq_mk_sum (R : Type*) [CommRing R] :
    scTypeOneSeries R =
      PowerSeries.mk fun n ↦ coeff n (∑ m ∈ Finset.range (n + 1), scTypeOneTerm R m) := by
  refine PowerSeries.ext fun n ↦ ?_; rw [coeff_scTypeOneSeries, coeff_mk, map_sum,
    ← Finset.sum_fiberwise_of_maps_to (fun p _ ↦ durfee_sub_one_mem_range p)]
  exact Finset.sum_congr rfl fun m _ ↦ coeff_scTypeOne_durfee_fiber R n m

/-- Closed-form series representation of $D_2(x; q)$. -/
theorem scTypeTwoSeries_eq_mk_sum (R : Type*) [CommRing R] :
    scTypeTwoSeries R =
      PowerSeries.mk fun n ↦ coeff n (∑ m ∈ Finset.range (n + 1), scTypeTwoTerm R m) := by
  refine PowerSeries.ext fun n ↦ ?_; rw [coeff_scTypeTwoSeries, coeff_mk, map_sum,
    ← Finset.sum_fiberwise_of_maps_to (fun p _ ↦ durfee_sub_one_mem_range p)]
  exact Finset.sum_congr rfl fun m _ ↦ coeff_scTypeTwo_durfee_fiber R n m

/-- Coefficientwise convergence `HasSum (scTypeOneTerm R) (scTypeOneSeries R)`. -/
theorem hasSum_scTypeOneSeries (R : Type*) [CommRing R] [TopologicalSpace (Polynomial R)] :
    HasSum (scTypeOneTerm R) (scTypeOneSeries R) := by
  rw [WithPiTopology.hasSum_iff_hasSum_coeff]; intro n
  rw [scTypeOneSeries_eq_mk_sum, coeff_mk, map_sum]
  refine hasSum_sum_of_ne_finset_zero fun m hm ↦ X_pow_dvd_iff.mp ?_ n (Nat.lt_succ_self n)
  have hle : n + 1 ≤ m := Nat.le_of_not_lt (Finset.mem_range.not.mp hm); rw [scTypeOneTerm_def]
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
    (pow_dvd_pow (X : (Polynomial R)⟦X⟧) (by nlinarith)) _) _) _

/-- Coefficientwise convergence `HasSum (scTypeTwoTerm R) (scTypeTwoSeries R)`. -/
theorem hasSum_scTypeTwoSeries (R : Type*) [CommRing R] [TopologicalSpace (Polynomial R)] :
    HasSum (scTypeTwoTerm R) (scTypeTwoSeries R) := by
  rw [WithPiTopology.hasSum_iff_hasSum_coeff]; intro n
  rw [scTypeTwoSeries_eq_mk_sum, coeff_mk, map_sum]
  refine hasSum_sum_of_ne_finset_zero fun m hm ↦ X_pow_dvd_iff.mp ?_ n (Nat.lt_succ_self n)
  have hle : n + 1 ≤ m := Nat.le_of_not_lt (Finset.mem_range.not.mp hm); rw [scTypeTwoTerm_def]
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
    (pow_dvd_pow (X : (Polynomial R)⟦X⟧) (by nlinarith)) _) _) _

/-- Algebraic combination of the `(m + 1)`-st summands of $D_1$ and $D_2$ into `x * gen1Term`. -/
theorem scTypeOneTerm_add_scTypeTwoTerm (R : Type*) [CommRing R] (m : ℕ) :
    scTypeOneTerm R m + scTypeTwoTerm R m = C (Polynomial.X : Polynomial R) * gen1Term R m := by
  rw [scTypeOneTerm_def, scTypeTwoTerm_def, gen1Term_def]
  have hcc_m : constantCoeff (qPochhammer ((X : (Polynomial R)⟦X⟧) ^ 2) (X ^ 2) m) = 1 :=
    constantCoeff_qPochhammer_eq_one (by simp) m
  have hcc1 : constantCoeff (qPochhammer ((X : (Polynomial R)⟦X⟧) ^ 2) (X ^ 2) (m + 1)) = 1 :=
    constantCoeff_qPochhammer_eq_one (by simp) (m + 1)
  have hpoch : qPochhammer ((X : (Polynomial R)⟦X⟧) ^ 2) (X ^ 2) (m + 1) =
      qPochhammer (X ^ 2) (X ^ 2) m * (1 - X ^ (2 * (m + 1))) := by
    simp only [qPochhammer_succ_right, ← pow_mul, ← pow_add,
      show 2 + 2 * m = 2 * (m + 1) by omega]
  have hinv : invOfUnit (qPochhammer ((X : (Polynomial R)⟦X⟧) ^ 2) (X ^ 2) m) 1 =
      (1 - X ^ (2 * (m + 1))) * invOfUnit (qPochhammer (X ^ 2) (X ^ 2) (m + 1)) 1 := by
    refine (isUnit_iff_constantCoeff.mpr (hcc1 ▸ isUnit_one)).mul_left_cancel ?_
    rw [mul_left_comm, mul_invOfUnit _ 1 hcc1, mul_one, hpoch, mul_right_comm,
      mul_invOfUnit _ 1 hcc_m, one_mul]
  rw [hinv, pow_add, show (C (1 - (Polynomial.X : Polynomial R)) : (Polynomial R)⟦X⟧) =
    1 - C Polynomial.X by rw [map_sub, map_one],
    show (C ((Polynomial.X : Polynomial R) ^ 2) : (Polynomial R)⟦X⟧) = C Polynomial.X ^ 2 from
      map_pow _ _ _]
  ring

/-- Combined Durfee-square series representation of `scHookSeries R 1`. -/
theorem scHookSeries_one_eq_gen1 (R : Type*) [CommRing R] :
    scHookSeries R 1 =
      1 + C (Polynomial.X : Polynomial R) *
        PowerSeries.mk fun n ↦ coeff n (∑ m ∈ Finset.range (n + 1), gen1Term R m) := by
  rw [scHookSeries_one_eq_one_add_typeOne_add_typeTwo, scTypeOneSeries_eq_mk_sum,
    scTypeTwoSeries_eq_mk_sum, add_assoc]
  congr 1; refine PowerSeries.ext fun n ↦ ?_
  rw [map_add, coeff_mk, coeff_mk, coeff_C_mul, coeff_mk, ← map_add, ← Finset.sum_add_distrib]
  simp_rw [scTypeOneTerm_add_scTypeTwoTerm, ← Finset.mul_sum, coeff_C_mul]

/-- Summand identity linking `x^2 * gen1Term R m` to `georgeFTerm (1 - x^2) (m + 1)` and
`georgeGTerm (1 - x^2) (m + 1)`. -/
theorem C_polyX_mul_C_polyX_mul_gen1Term (R : Type*) [CommRing R] (m : ℕ) :
    C (Polynomial.X : Polynomial R) * (C Polynomial.X * gen1Term R m) =
      georgeFTerm (1 - Polynomial.X ^ 2) (m + 1) +
        C (Polynomial.X - 1) * georgeGTerm (1 - Polynomial.X ^ 2) (m + 1) := by
  rw [gen1Term_def, georgeFTerm_def, georgeGTerm_def,
    qPochhammer_succ_left (C (1 - (Polynomial.X : Polynomial R) ^ 2)),
    show (1 : (Polynomial R)⟦X⟧) - C (1 - Polynomial.X ^ 2) =
      C Polynomial.X * C Polynomial.X by rw [map_sub, map_one, map_pow, sub_sub_cancel, sq],
    show (C (1 - (Polynomial.X : Polynomial R)) : (Polynomial R)⟦X⟧) = 1 - C Polynomial.X by
      rw [map_sub, map_one],
    show (C ((Polynomial.X : Polynomial R) - 1) : (Polynomial R)⟦X⟧) = C Polynomial.X - 1 by
      rw [map_sub, map_one], pow_add]
  ring

/-- Denominator-free George-series identity over every commutative ring `R`:
`C x * scHookSeries R 1 = F(1 - x^2; q) + (x - 1) * G(1 - x^2; q)`. -/
theorem C_polyX_mul_scHookSeries_one (R : Type*) [CommRing R] :
    C (Polynomial.X : Polynomial R) * scHookSeries R 1 =
      georgeF (1 - Polynomial.X ^ 2) +
        C (Polynomial.X - 1) * georgeG (1 - Polynomial.X ^ 2) := by
  rw [scHookSeries_one_eq_gen1, mul_add, mul_one]; refine PowerSeries.ext fun n ↦ ?_
  rw [map_add, coeff_C_mul, coeff_C_mul, coeff_mk, map_add, coeff_C_mul, georgeF_def, georgeG_def,
    coeff_mk, coeff_mk, ← coeff_C_mul, ← coeff_C_mul, ← coeff_C_mul, ← map_add, ← map_add]
  congr 1; rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  conv_rhs => rw [Finset.sum_range_succ']
  have hinv1 : invOfUnit (1 : (Polynomial R)⟦X⟧) 1 = 1 := by
    simpa using mul_invOfUnit (1 : (Polynomial R)⟦X⟧) 1 (by simp)
  rw [show georgeFTerm (1 - (Polynomial.X : Polynomial R) ^ 2) 0 +
      C (Polynomial.X - 1) * georgeGTerm (1 - Polynomial.X ^ 2) 0 = C Polynomial.X by
    rw [georgeFTerm_def, georgeGTerm_def]; simp [hinv1], add_comm]
  congr 1; exact Finset.sum_congr rfl fun m _ ↦ C_polyX_mul_C_polyX_mul_gen1Term R m

end ExplicitFormulas

/-! ### The quotient series $H^\star(x; q)$ and the $1$-hook generating series theorem -/

section HStarAndMainTheorem

/-- The quotient generating series $H^\star(x; q)$ in `(Polynomial R)⟦X⟧`. -/
noncomputable def hStarSeries (R : Type*) [CommRing R] : (Polynomial R)⟦X⟧ :=
  scHookSeries R 1 * PowerSeries.map Polynomial.C (invOfUnit (scSeries R) 1)

/-- Definitional formula for `hStarSeries`. -/
theorem hStarSeries_def (R : Type*) [CommRing R] :
    hStarSeries R =
      scHookSeries R 1 * PowerSeries.map Polynomial.C (invOfUnit (scSeries R) 1) := by rfl

@[simp]
theorem constantCoeff_hStarSeries (R : Type*) [CommRing R] :
    (hStarSeries R).constantCoeff = 1 := by
  rw [hStarSeries_def, map_mul, constantCoeff_scHookSeries, one_mul,
    ← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply,
    constantCoeff_invOfUnit, inv_one, Units.val_one, map_one]

@[simp]
theorem map_hStarSeries {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    PowerSeries.map (Polynomial.mapRingHom f) (hStarSeries R) = hStarSeries S := by
  rw [hStarSeries_def, hStarSeries_def, map_mul, map_scHookSeries,
    show PowerSeries.map (Polynomial.mapRingHom f)
      (PowerSeries.map Polynomial.C (invOfUnit (scSeries R) 1)) =
      PowerSeries.map Polynomial.C (PowerSeries.map f (invOfUnit (scSeries R) 1)) from
      PowerSeries.ext fun _ ↦ by simp,
    map_invOfUnit f (constantCoeff_scSeries R), map_scSeries]

/-- Factorization `scHookSeries R 1 = scSeries * hStarSeries R`. -/
theorem scHookSeries_one_eq_scSeries_mul_hStarSeries (R : Type*) [CommRing R] :
    scHookSeries R 1 = PowerSeries.map Polynomial.C (scSeries R) * hStarSeries R := by
  rw [hStarSeries_def, mul_left_comm, ← map_mul, mul_invOfUnit _ 1 (constantCoeff_scSeries R),
    map_one, mul_one]

/-- Specialization of `hStarSeries R` at a scalar `x : R` via `Polynomial.evalRingHom x`. -/
noncomputable def hStarSeriesEval (R : Type*) [CommRing R] (x : R) : R⟦X⟧ :=
  PowerSeries.map (Polynomial.evalRingHom x) (hStarSeries R)

/-- Definitional formula for `hStarSeriesEval`. -/
theorem hStarSeriesEval_def (R : Type*) [CommRing R] (x : R) :
    hStarSeriesEval R x = PowerSeries.map (Polynomial.evalRingHom x) (hStarSeries R) := by rfl

@[simp]
theorem constantCoeff_hStarSeriesEval (R : Type*) [CommRing R] (x : R) :
    (hStarSeriesEval R x).constantCoeff = 1 := by
  rw [hStarSeriesEval_def, ← coeff_zero_eq_constantCoeff_apply, coeff_map,
    coeff_zero_eq_constantCoeff_apply, constantCoeff_hStarSeries, map_one]

@[simp]
theorem map_hStarSeriesEval {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (x : R) :
    PowerSeries.map f (hStarSeriesEval R x) = hStarSeriesEval S (f x) := by
  rw [hStarSeriesEval_def, hStarSeriesEval_def,
    show PowerSeries.map f (PowerSeries.map (Polynomial.evalRingHom x) (hStarSeries R)) =
      PowerSeries.map (Polynomial.evalRingHom (f x))
        (PowerSeries.map (Polynomial.mapRingHom f) (hStarSeries R)) from
      PowerSeries.ext fun _ ↦ by
        simp only [coeff_map, Polynomial.coe_evalRingHom, Polynomial.coe_mapRingHom,
          Polynomial.eval_map_apply],
    map_hStarSeries]

private lemma map_eval_map_C {R : Type*} [CommRing R] (x : R) (φ : R⟦X⟧) :
    PowerSeries.map (Polynomial.evalRingHom x) (PowerSeries.map Polynomial.C φ) = φ :=
  PowerSeries.ext fun _ ↦ by simp

/-- Evaluated factorization `scHookSeriesEval R 1 x = scSeries R * hStarSeriesEval R x`. -/
theorem scHookSeriesEval_one_eq_scSeries_mul_hStarSeriesEval {R : Type*} [CommRing R] (x : R) :
    scHookSeriesEval R 1 x = scSeries R * hStarSeriesEval R x := by
  have h := congrArg (PowerSeries.map (Polynomial.evalRingHom x))
    (scHookSeries_one_eq_scSeries_mul_hStarSeries R)
  rwa [map_mul, map_eval_map_C, ← scHookSeriesEval_def, ← hStarSeriesEval_def] at h

/-- Evaluated factorization `scHookSeriesEval R 1 x = (-q; q^2)_∞ * hStarSeriesEval R x`. -/
theorem scHookSeriesEval_one_eq_qPochInf_mul_hStarSeriesEval {R : Type*} [CommRing R] (x : R) :
    scHookSeriesEval R 1 x = qPochInf (-X) (X ^ 2) * hStarSeriesEval R x := by
  rw [scHookSeriesEval_one_eq_scSeries_mul_hStarSeriesEval, scSeries_eq_qPochInf]

/-- Denominator-free polynomial form of the $H^\star$-sum identity for `scHookSeries R 1`. -/
theorem C_polyX_mul_scHookSeries_one_eq_scSeries_mul (R : Type*) [CommRing R] :
    C (Polynomial.X : Polynomial R) * scHookSeries R 1 =
      PowerSeries.map Polynomial.C (scSeries R) *
        (C (Polynomial.X - 1) * hStarSum1 (1 - Polynomial.X ^ 2) +
          hStarSum2 (1 - Polynomial.X ^ 2)) := by
  rw [C_polyX_mul_scHookSeries_one, georgeF_eq_qPochInf_mul_hStarSum2,
    georgeG_eq_qPochInf_mul_hStarSum1, map_scSeries, scSeries_eq_qPochInf]; ring

/-- Denominator-free polynomial identity expressing `x * H^\star(x; q)` via `hStarSum1` and
`hStarSum2`. -/
theorem C_polyX_mul_hStarSeries (R : Type*) [CommRing R] :
    C (Polynomial.X : Polynomial R) * hStarSeries R =
      C (Polynomial.X - 1) * hStarSum1 (1 - Polynomial.X ^ 2) +
        hStarSum2 (1 - Polynomial.X ^ 2) := by
  have hu : IsUnit (PowerSeries.map Polynomial.C (scSeries R)) := by
    rw [map_scSeries]; exact isUnit_scSeries (Polynomial R)
  refine hu.mul_left_cancel ?_
  rw [mul_left_comm, ← scHookSeries_one_eq_scSeries_mul_hStarSeries,
    C_polyX_mul_scHookSeries_one_eq_scSeries_mul]

/-- Denominator-free evaluated identity for `x * H^\star(x; q)` over any commutative ring `R`. -/
theorem C_mul_hStarSeriesEval {R : Type*} [CommRing R] (x : R) :
    C x * hStarSeriesEval R x =
      C (x - 1) * hStarSum1 (1 - x ^ 2) + hStarSum2 (1 - x ^ 2) := by
  have h := congrArg (PowerSeries.map (Polynomial.evalRingHom x)) (C_polyX_mul_hStarSeries R)
  simpa only [map_mul, map_add, map_C, map_hStarSum1, map_hStarSum2, ← hStarSeriesEval_def,
    Polynomial.coe_evalRingHom, Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_one,
    Polynomial.eval_pow] using h

/-- Denominator-free evaluated identity for `x * scHookSeriesEval R 1 x`. -/
theorem C_mul_scHookSeriesEval_one {R : Type*} [CommRing R] (x : R) :
    C x * scHookSeriesEval R 1 x =
      qPochInf (-X) (X ^ 2) * (C (x - 1) * hStarSum1 (1 - x ^ 2) + hStarSum2 (1 - x ^ 2)) := by
  rw [scHookSeriesEval_one_eq_qPochInf_mul_hStarSeriesEval, mul_left_comm, C_mul_hStarSeriesEval]

/-- Explicit formula for `H^\star(x; q)` over any field `K` and nonzero `x : K`. -/
theorem hStarSeriesEval_eq_field {K : Type*} [Field K] {x : K} (hx : x ≠ 0) :
    hStarSeriesEval K x =
      C (1 - x⁻¹) * hStarSum1 (1 - x ^ 2) + C x⁻¹ * hStarSum2 (1 - x ^ 2) := by
  have h := congrArg (C x⁻¹ * ·) (C_mul_hStarSeriesEval x)
  have hinv : C x⁻¹ * C x = (1 : K⟦X⟧) := by rw [← map_mul, inv_mul_cancel₀ hx, map_one]
  have hcoef : C x⁻¹ * C (x - 1) = (C (1 - x⁻¹) : K⟦X⟧) := by
    rw [← map_mul]; congr 1; field_simp
  rw [← mul_assoc, hinv, one_mul, mul_add, ← mul_assoc, hcoef] at h; exact h

/-- Explicit `q`-series formula for the $1$-hook generating series over any field `K` and
nonzero `x : K`. -/
theorem scHookSeriesEval_one_eq_field {K : Type*} [Field K] {x : K} (hx : x ≠ 0) :
    scHookSeriesEval K 1 x =
      qPochInf (-X) (X ^ 2) *
        (C (1 - x⁻¹) * hStarSum1 (1 - x ^ 2) + C x⁻¹ * hStarSum2 (1 - x ^ 2)) := by
  rw [scHookSeriesEval_one_eq_qPochInf_mul_hStarSeriesEval, hStarSeriesEval_eq_field hx]

/-- Denominator-free commutative-ring infinite-product formula for the $1$-hook generating series
for any `x s : R` satisfying `s ^ 2 = 1 - x ^ 2`. -/
theorem C_two_mul_mul_scHookSeriesEval_one {R : Type*} [CommRing R] {x s : R}
    (hs : s ^ 2 = 1 - x ^ 2) :
    C (2 * x * s) * scHookSeriesEval R 1 x =
      qPochInf (-X) (X ^ 2) *
        (C (s - (1 - x)) * qPochInf (-C s) (-X) + C (s + (1 - x)) * qPochInf (C s) (-X)) := by
  have heval : C x * scHookSeriesEval R 1 x = georgeF (s ^ 2) + C (x - 1) * georgeG (s ^ 2) := by
    have h := congrArg (PowerSeries.map (Polynomial.evalRingHom x))
      (C_polyX_mul_scHookSeries_one R)
    simp only [map_mul, map_add, map_C, map_georgeF, map_georgeG, Polynomial.coe_evalRingHom,
      Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_pow] at h
    rwa [← hs] at h
  have h1 : C (2 * x * s) * scHookSeriesEval R 1 x =
      C s * (2 * georgeF (s ^ 2)) + C (x - 1) * (2 * C s * georgeG (s ^ 2)) := by
    rw [map_mul, map_mul, map_ofNat,
      show (2 : R⟦X⟧) * C x * C s * scHookSeriesEval R 1 x =
        2 * C s * (C x * scHookSeriesEval R 1 x) by ring, heval]; ring
  rw [h1, two_mul_georgeF_sq s, two_mul_C_mul_georgeG_sq s,
    show C (s - (1 - x)) = C s + C (x - 1) by rw [← map_add]; congr 1; ring,
    show C (s + (1 - x)) = C s - C (x - 1) by rw [← map_sub]; congr 1; ring]
  ring

/-- Real infinite-product formula for the $1$-hook generating series on `-1 < x < 1`, `x ≠ 0`. -/
theorem scHookSeriesEval_one_eq_real {x : ℝ} (hx1 : -1 < x) (hx2 : x < 1) (hx0 : x ≠ 0) :
    scHookSeriesEval ℝ 1 x =
      C (1 / (2 * x)) * qPochInf (-X) (X ^ 2) *
        (C (1 - Real.sqrt ((1 - x) / (1 + x))) * qPochInf (-C (Real.sqrt (1 - x ^ 2))) (-X) +
         C (1 + Real.sqrt ((1 - x) / (1 + x))) * qPochInf (C (Real.sqrt (1 - x ^ 2))) (-X)) := by
  have h1mx : 0 < 1 - x := by linarith
  have h1px : 0 < 1 + x := by linarith
  have h1mx2 : 0 < 1 - x ^ 2 := by nlinarith
  set s := Real.sqrt (1 - x ^ 2)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr h1mx2
  have hs_ne : s ≠ 0 := hs_pos.ne'
  have hs_sq : s ^ 2 = 1 - x ^ 2 := Real.sq_sqrt h1mx2.le
  have hratio : (1 - x) / s = Real.sqrt ((1 - x) / (1 + x)) := by
    have hsq : ((1 - x) / s) ^ 2 = (1 - x) / (1 + x) := by
      rw [div_pow, hs_sq, show 1 - x ^ 2 = (1 - x) * (1 + x) by ring]; field_simp
    rw [← hsq, Real.sqrt_sq (div_nonneg h1mx.le hs_pos.le)]
  have hmul := congrArg (C (1 / (2 * x * s)) * ·) (C_two_mul_mul_scHookSeriesEval_one hs_sq)
  rw [← mul_assoc, ← map_mul,
    one_div_mul_cancel (mul_ne_zero (mul_ne_zero two_ne_zero hx0) hs_ne), map_one, one_mul] at hmul
  rw [hmul, show C (1 / (2 * x * s)) * (qPochInf (-X) (X ^ 2) *
      (C (s - (1 - x)) * qPochInf (-C s) (-X) + C (s + (1 - x)) * qPochInf (C s) (-X))) =
      qPochInf (-X) (X ^ 2) *
        ((C (1 / (2 * x * s)) * C (s - (1 - x))) * qPochInf (-C s) (-X) +
         (C (1 / (2 * x * s)) * C (s + (1 - x))) * qPochInf (C s) (-X)) by ring,
    ← map_mul, ← map_mul,
    show 1 / (2 * x * s) * (s - (1 - x)) = (1 / (2 * x)) * (1 - Real.sqrt ((1 - x) / (1 + x))) by
      rw [← hratio]; field_simp [hx0, hs_ne],
    show 1 / (2 * x * s) * (s + (1 - x)) = (1 / (2 * x)) * (1 + Real.sqrt ((1 - x) / (1 + x))) by
      rw [← hratio]; field_simp [hx0, hs_ne], map_mul, map_mul]
  ring

end HStarAndMainTheorem

/-! ### Self-conjugate partitions of 17 of Type 1 and Type 2 -/

section Example32

private lemma ofPartition_ofRowLens_parts {n : ℕ} (p : n.Partition) (w : List ℕ) (hw : w.SortedGE)
    (hwpos : ∀ a ∈ w, 0 < a) (hp : p.parts = (w : Multiset ℕ)) :
    YoungDiagram.ofPartition p = YoungDiagram.ofRowLens w hw := by
  have hrowLens : (YoungDiagram.ofRowLens w hw).rowLens = w := by
    have hmem : ∀ i : ℕ, (i, 0) ∈ YoungDiagram.ofRowLens w hw ↔ i < w.length := fun i ↦ by
      rw [YoungDiagram.mem_ofRowLens]
      exact ⟨fun ⟨hi, _⟩ ↦ hi, fun hi ↦ ⟨hi, hwpos _ (List.getElem_mem hi)⟩⟩
    have hcol : (YoungDiagram.ofRowLens w hw).colLen 0 = w.length := by
      refine le_antisymm ?_ ?_
      · by_contra; exact Nat.lt_irrefl w.length
          ((hmem w.length).mp (YoungDiagram.mem_iff_lt_colLen.mpr (by omega)))
      · by_contra; exact Nat.lt_irrefl _
          (YoungDiagram.mem_iff_lt_colLen.mp ((hmem _).mpr (by omega)))
    rw [YoungDiagram.rowLens, hcol]
    exact List.ext_getElem (by simp) fun i _ h2 ↦ by
      simpa using YoungDiagram.rowLen_ofRowLens (w := w) (hw := hw) ⟨i, h2⟩
  have hcard : (YoungDiagram.ofRowLens w hw).card = n := by
    rw [← YoungDiagram.sum_rowLens_eq_card, hrowLens, ← Multiset.sum_coe, ← hp, p.parts_sum]
  have hp_eq : p = (YoungDiagram.ofRowLens w hw).toPartition hcard :=
    Nat.Partition.ext (by rw [hp, parts_toPartition_eq_rowLens, hrowLens])
  rw [hp_eq, YoungDiagram.ofPartition_toPartition hcard]

private lemma ofRowLens_eq_ofDurfeeDecomp_five (w t : List ℕ) (hw : w.SortedGE) (ht : t.SortedGE)
    (hwlen : w.length = 5) (htlen : t.length = 2) (hwle : ∀ a ∈ w, a ≤ 5) (htle : ∀ a ∈ t, a ≤ 3)
    (hτ : (YoungDiagram.ofRowLens t ht).rowLen 0 ≤ 3)
    (hfin : ∀ i j : Fin 5, (j.1 < w[i.1]'(by omega)) ↔ (i.1 < 3 ∧ j.1 < 3) ∨
      (3 ≤ j.1 ∧ ∃ _ : j.1 - 3 < 2, i.1 < t[j.1 - 3]'(by omega)) ∨
      (3 ≤ i.1 ∧ ∃ _ : i.1 - 3 < 2, j.1 < t[i.1 - 3]'(by omega))) :
    YoungDiagram.ofRowLens w hw =
      YoungDiagram.ofDurfeeDecomp 3 (YoungDiagram.ofRowLens t ht)
        (YoungDiagram.ofRowLens t ht) hτ hτ := by
  ext ⟨i, j⟩
  simp only [YoungDiagram.mem_cells, YoungDiagram.mem_ofRowLens, YoungDiagram.mem_ofDurfeeDecomp]
  by_cases hi : i < 5
  · by_cases hj : j < 5
    · simpa [hi, hwlen, htlen] using hfin ⟨i, hi⟩ ⟨j, hj⟩
    · refine ⟨fun ⟨hi', _⟩ ↦ by have := hwle _ (List.getElem_mem hi'); omega, ?_⟩
      rintro (⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, hlt, _⟩) <;>
        first | omega | (have := htle _ (List.getElem_mem hlt); omega)
  · refine ⟨fun ⟨_, _⟩ ↦ by omega, ?_⟩
    rintro (⟨_, _⟩ | ⟨_, hlt, _⟩ | ⟨_, _, _⟩) <;>
      first | omega | (have := htle _ (List.getElem_mem hlt); omega)

/-- The two self-conjugate partitions of $17$ with $3 \times 3$ Durfee squares: `(5, 5, 3, 2, 2)`
is of Type 1 with `hookCount 1 = 3`, and `(5, 4, 4, 3, 1)` is of Type 2 with `hookCount 1 = 4`. -/
theorem example_typeOne_typeTwo_seventeen :
    (∃ p₁ : (17 : ℕ).Partition,
      p₁.parts = {5, 5, 3, 2, 2} ∧ IsSelfConjugate p₁ ∧ p₁.durfee = 3 ∧
        IsTypeOnePartition p₁ ∧ p₁.hookCount 1 = 3) ∧
    (∃ p₂ : (17 : ℕ).Partition,
      p₂.parts = {5, 4, 4, 3, 1} ∧ IsSelfConjugate p₂ ∧ p₂.durfee = 3 ∧
        IsTypeTwoPartition p₂ ∧ p₂.hookCount 1 = 4) := by
  let p₁ : (17 : ℕ).Partition := ⟨{5, 5, 3, 2, 2}, fun ha ↦ by simp at ha; omega, by decide⟩
  let p₂ : (17 : ℕ).Partition := ⟨{5, 4, 4, 3, 1}, fun ha ↦ by simp at ha; omega, by decide⟩
  let τ₁ := YoungDiagram.ofRowLens [2, 2] (by decide)
  let τ₂ := YoungDiagram.ofRowLens [3, 1] (by decide)
  have hτ₁ : τ₁.rowLen 0 = 2 := YoungDiagram.rowLen_ofRowLens (w := [2, 2]) ⟨0, by decide⟩
  have hτ₂ : τ₂.rowLen 0 = 3 := YoungDiagram.rowLen_ofRowLens (w := [3, 1]) ⟨0, by decide⟩
  have hτ₁_le : τ₁.rowLen 0 ≤ 3 := by omega
  have hτ₂_le : τ₂.rowLen 0 ≤ 3 := by omega
  have hμ₁ : YoungDiagram.ofPartition p₁ = YoungDiagram.ofDurfeeDecomp 3 τ₁ τ₁ hτ₁_le hτ₁_le :=
    (ofPartition_ofRowLens_parts p₁ [5, 5, 3, 2, 2] (by decide) (by decide) rfl).trans
      (ofRowLens_eq_ofDurfeeDecomp_five [5, 5, 3, 2, 2] [2, 2] (by decide) (by decide)
        rfl rfl (by decide) (by decide) hτ₁_le (by decide))
  have hμ₂ : YoungDiagram.ofPartition p₂ = YoungDiagram.ofDurfeeDecomp 3 τ₂ τ₂ hτ₂_le hτ₂_le :=
    (ofPartition_ofRowLens_parts p₂ [5, 4, 4, 3, 1] (by decide) (by decide) rfl).trans
      (ofRowLens_eq_ofDurfeeDecomp_five [5, 4, 4, 3, 1] [3, 1] (by decide) (by decide)
        rfl rfl (by decide) (by decide) hτ₂_le (by decide))
  have hne : ∀ (τ : YoungDiagram) (h : τ.rowLen 0 ≤ 3),
      YoungDiagram.ofDurfeeDecomp 3 τ τ h h ≠ ⊥ := fun τ h hbot ↦ by
    have hdur := YoungDiagram.durfee_ofDurfeeDecomp 3 τ τ h h
    rw [hbot, YoungDiagram.durfee_bot] at hdur; omega
  refine ⟨⟨p₁, rfl,
    isSelfConjugate_iff_ofPartition.mpr (hμ₁ ▸ isSelfConjugateDiagram_ofDurfeeDecomp 3 τ₁ hτ₁_le),
    by rw [Nat.Partition.durfee_def, hμ₁]; exact YoungDiagram.durfee_ofDurfeeDecomp _ _ _ _ _,
    by rw [isTypeOnePartition_iff, hμ₁, isTypeOne_iff,
        YoungDiagram.durfeeBottomLeg_ofDurfeeDecomp, YoungDiagram.durfee_ofDurfeeDecomp, hτ₁]
       exact ⟨isSelfConjugateDiagram_ofDurfeeDecomp 3 τ₁ hτ₁_le, hne τ₁ hτ₁_le, by omega⟩,
    by rw [Nat.Partition.hookCount_one_eq_card_filter p₁ le_rfl]; dsimp [p₁]; decide⟩,
    ⟨p₂, rfl,
    isSelfConjugate_iff_ofPartition.mpr (hμ₂ ▸ isSelfConjugateDiagram_ofDurfeeDecomp 3 τ₂ hτ₂_le),
    by rw [Nat.Partition.durfee_def, hμ₂]; exact YoungDiagram.durfee_ofDurfeeDecomp _ _ _ _ _,
    by rw [isTypeTwoPartition_iff, hμ₂, isTypeTwo_iff,
        YoungDiagram.durfeeBottomLeg_ofDurfeeDecomp, YoungDiagram.durfee_ofDurfeeDecomp, hτ₂]
       exact ⟨isSelfConjugateDiagram_ofDurfeeDecomp 3 τ₂ hτ₂_le, hne τ₂ hτ₂_le, rfl⟩,
    by rw [Nat.Partition.hookCount_one_eq_card_filter p₂ le_rfl]; dsimp [p₂]; decide⟩⟩

end Example32

end Papers.arxiv_2312_02933

end
