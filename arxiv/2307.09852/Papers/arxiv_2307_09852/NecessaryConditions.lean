module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anamari Nakic, "A few more Hadamard
   Partitioned Difference Families", arXiv:2307.09852, https://arxiv.org/abs/2307.09852.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_09852.DefsAndTwoBlocks
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.ZMod.Basic

import Mathlib.GroupTheory.Sylow
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

/-!
# Necessary Conditions for Hadamard Partitioned Difference Families

Formalization of Section 3 of Anamari Nakić, *A few more Hadamard Partitioned Difference Families*
(`arXiv:2307.09852v1`) under standard Lean axioms, in full finite-group generality (`[Group G]`
and `[AddGroup G]`).

## Main declarations

- **Elementary necessary conditions & involution argument**: `IsMulHPDF.sum_eq_two_mul`,
  `IsMulHPDF.sum_sq_eq`, `IsMulHPDF.even_l`, `IsMulHPDF.four_dvd_card`, `IsMulHPDF.l_pos`,
  `even_mulDiffCount_of_sq_eq_one`, `IsMulHPDF.even_l_of_involution`,
  `IsMulHPDF.even_l_via_cauchy` (plus `IsHPDF`, `IsMulHPDFOfSizes`, and `IsHPDFOfSizes`
  variants).
- **Admissible parameter predicate & small table**: `IsAdmissibleHPDFParams`,
  `IsMulHPDF.isAdmissibleHPDFParams`, `IsMulHPDFOfSizes.isAdmissibleHPDFParams`,
  `smallAdmissibleHPDFTable`, `smallAdmissibleHPDFTable_admissible`.
- **Three-block discriminant & quadratic formula**: `IsMulHPDF.three_blocks_two_mul_prod_eq`,
  `IsMulHPDF.three_blocks_sub_sq_eq`, `IsMulHPDF.three_blocks_isSquare_disc`,
  `IsMulHPDF.three_blocks_real_formula` (and ordered/additive versions),
  `not_isSquare_neg_three_zmod`, `IsMulHPDF.three_blocks_not_prime_dvd_mod_six_eq_five`,
  `IsMulHPDF.three_blocks_notMem_excluded_sizes`.

## Source correspondence

- `main.tex` Section 3 (`main.tex:185-287`, `\label{elementary}`,
  `\label{k1k2k3}`, `\label{forbidden}`).
-/

@[expose] public section

namespace Papers.arxiv_2307_09852

open Finset

section ElementaryNecessaryConditions

/-- The block sizes of a multiplicative `(G, k, l)`-HPDF sum to `2 * l`. -/
theorem IsMulHPDF.sum_eq_two_mul {G : Type*} [Group G] [Fintype G] [DecidableEq G] {t : ℕ}
    {k : Fin t → ℕ} {l : ℕ} {B : Fin t → Finset G} (hB : IsMulHPDF k l B) :
    (∑ i, k i) = 2 * l :=
  hB.1.sum_eq_card.trans hB.2

/-- The block sizes of an additive `(G, k, l)`-HPDF sum to `2 * l`. -/
theorem IsHPDF.sum_eq_two_mul {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G] {t : ℕ}
    {k : Fin t → ℕ} {l : ℕ} {B : Fin t → Finset G} (hB : IsHPDF k l B) :
    (∑ i, k i) = 2 * l :=
  hB.1.sum_eq_card.trans hB.2

/-- The parameter `l` of a multiplicative HPDF is positive. -/
theorem IsMulHPDF.l_pos {G : Type*} [Group G] [Fintype G] [DecidableEq G] {t : ℕ}
    {k : Fin t → ℕ} {l : ℕ} {B : Fin t → Finset G} (hB : IsMulHPDF k l B) : 0 < l := by
  have hpos : 0 < Fintype.card G := Fintype.card_pos
  rw [hB.2] at hpos
  omega

/-- The parameter `l` of an additive HPDF is positive. -/
theorem IsHPDF.l_pos {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G] {t : ℕ}
    {k : Fin t → ℕ} {l : ℕ} {B : Fin t → Finset G} (hB : IsHPDF k l B) : 0 < l :=
  (isMulHPDF_map_ofAdd_iff.mpr hB).l_pos

/-- The squares of the block sizes of a multiplicative `(G, k, l)`-HPDF sum to
`l * (2 * l + 1)`. -/
theorem IsMulHPDF.sum_sq_eq {G : Type*} [Group G] [Fintype G] [DecidableEq G] {t : ℕ}
    {k : Fin t → ℕ} {l : ℕ} {B : Fin t → Finset G} (hB : IsMulHPDF k l B) :
    (∑ i, k i ^ 2) = l * (2 * l + 1) := by
  have hmul : ∑ i, k i * (k i - 1) = l * (2 * l - 1) := by
    simpa only [hB.2] using hB.1.sum_mul_sub_one_eq
  have hsum : ∑ i, k i = 2 * l := hB.sum_eq_two_mul
  have hsplit : ∑ i, k i ^ 2 = (∑ i, k i * (k i - 1)) + ∑ i, k i := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    cases h : k i with
    | zero => simp
    | succ m =>
      simp only [sq, Nat.succ_sub_one]
      ring
  have hlpos : 0 < l := hB.l_pos
  rw [hsplit, hmul, hsum]
  zify [show 1 ≤ 2 * l by omega]
  ring

/-- The squares of the block sizes of an additive `(G, k, l)`-HPDF sum to `l * (2 * l + 1)`. -/
theorem IsHPDF.sum_sq_eq {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G] {t : ℕ}
    {k : Fin t → ℕ} {l : ℕ} {B : Fin t → Finset G} (hB : IsHPDF k l B) :
    (∑ i, k i ^ 2) = l * (2 * l + 1) :=
  (isMulHPDF_map_ofAdd_iff.mpr hB).sum_sq_eq

/-- The index `l` of a multiplicative `(G, k, l)`-HPDF is even. -/
theorem IsMulHPDF.even_l {G : Type*} [Group G] [Fintype G] [DecidableEq G] {t : ℕ}
    {k : Fin t → ℕ} {l : ℕ} {B : Fin t → Finset G} (hB : IsMulHPDF k l B) : Even l := by
  have hsum : ∑ i, k i = 2 * l := hB.sum_eq_two_mul
  have hsq : ∑ i, k i ^ 2 = l * (2 * l + 1) := hB.sum_sq_eq
  have hev : Even (∑ i, (k i ^ 2 + k i)) :=
    Finset.even_sum (fun i ↦ k i ^ 2 + k i) fun i _ ↦ by
      rw [show k i ^ 2 + k i = k i * (k i + 1) by ring]
      exact Nat.even_mul_succ_self (k i)
  rw [Finset.sum_add_distrib, hsq, hsum] at hev
  rw [show l * (2 * l + 1) + 2 * l = 2 * (l * l + l) + l by ring, Nat.even_add] at hev
  exact hev.mp ⟨l * l + l, by ring⟩

/-- The index `l` of an additive `(G, k, l)`-HPDF is even. -/
theorem IsHPDF.even_l {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G] {t : ℕ}
    {k : Fin t → ℕ} {l : ℕ} {B : Fin t → Finset G} (hB : IsHPDF k l B) : Even l :=
  (isMulHPDF_map_ofAdd_iff.mpr hB).even_l

/-- The order of a group admitting a multiplicative HPDF is divisible by `4`. -/
theorem IsMulHPDF.four_dvd_card {G : Type*} [Group G] [Fintype G] [DecidableEq G] {t : ℕ}
    {k : Fin t → ℕ} {l : ℕ} {B : Fin t → Finset G} (hB : IsMulHPDF k l B) :
    4 ∣ Fintype.card G := by
  rcases hB.even_l with ⟨m, hm⟩
  exact ⟨m, by rw [hB.2, hm]; ring⟩

/-- The order of an additive group admitting an HPDF is divisible by `4`. -/
theorem IsHPDF.four_dvd_card {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G] {t : ℕ}
    {k : Fin t → ℕ} {l : ℕ} {B : Fin t → Finset G} (hB : IsHPDF k l B) :
    4 ∣ Fintype.card G := by
  rcases hB.even_l with ⟨m, hm⟩
  exact ⟨m, by rw [hB.2, hm]; ring⟩

private lemma even_card_of_involutive_ne {α : Type*} (f : α → α) :
    ∀ (n : ℕ) (S : Finset α), #S = n →
      (∀ x ∈ S, f x ∈ S ∧ f (f x) = x ∧ f x ≠ x) → Even #S := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro S hcard hf
    rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · simp
    · obtain ⟨hfxS, hffx, hne⟩ := hf x hx
      let S' : Finset α := (S.erase x).erase (f x)
      have hfx_mem : f x ∈ S.erase x := mem_erase.mpr ⟨hne, hfxS⟩
      have hcard' : #S' + 2 = #S := by
        rw [card_erase_of_mem hfx_mem, card_erase_of_mem hx]
        have hpos : 2 ≤ #S := Finset.one_lt_card.mpr ⟨x, hx, f x, hfxS, hne.symm⟩
        omega
      have hlt : #S' < n := by omega
      have hev' : Even #S' := ih #S' hlt S' rfl fun y hy ↦ by
        rw [mem_erase, mem_erase] at hy
        obtain ⟨hyfx, hyx, hyS⟩ := hy
        obtain ⟨hfyS, hffy, hyne⟩ := hf y hyS
        refine ⟨mem_erase.mpr ⟨fun heq ↦ hyx (by rw [← hffy, heq, hffx]),
          mem_erase.mpr ⟨fun heq ↦ hyfx (by rw [← hffy, heq]), hfyS⟩⟩, hffy, hyne⟩
      rw [← hcard']
      rcases hev' with ⟨m, hm⟩
      exact ⟨m + 1, by omega⟩

/-- Any involution `g ≠ 1` (`g * g = 1`) occurs an even number of times in `\Delta B`. -/
theorem even_mulDiffCount_of_sq_eq_one {G : Type*} [Group G] [DecidableEq G] (B : Finset G)
    {g : G} (hg1 : g ≠ 1) (hg2 : g * g = 1) : Even (Finset.mulDiffCount B B g) := by
  rw [Finset.mulDiffCount_def]
  have hginv : g⁻¹ = g := inv_eq_of_mul_eq_one_left hg2
  refine even_card_of_involutive_ne (fun p : G × G ↦ (p.2, p.1)) _ _ rfl ?_
  rintro ⟨a, b⟩ hp
  rw [mem_filter, mem_product] at hp
  rcases hp with ⟨⟨ha, hb⟩, hab⟩
  refine ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hb, ha⟩, ?_⟩, rfl, fun heq ↦ ?_⟩
  · have hinv : (a * b⁻¹)⁻¹ = b * a⁻¹ := by simp [mul_inv_rev]
    rw [← hinv, hab, hginv]
  · injection heq with hba
    exact hg1 (by rw [← hab, hba, mul_inv_cancel])

/-- Any additive involution `g ≠ 0` (`g + g = 0`) occurs an even number of times in `\Delta B`. -/
theorem even_addDiffCount_of_add_self_eq_zero {G : Type*} [AddGroup G] [DecidableEq G]
    (B : Finset G) {g : G} (hg0 : g ≠ 0) (hg2 : g + g = 0) :
    Even (Finset.addDiffCount B B g) := by
  rw [← Finset.mulDiffCount_map_ofAdd]
  exact even_mulDiffCount_of_sq_eq_one (B.map Multiplicative.ofAdd.toEmbedding)
    (by simpa using hg0) (show Multiplicative.ofAdd (g + g) = 1 by rw [hg2]; rfl)

/-- If a finite group `G` contains an involution `g` (`g ≠ 1`, `g * g = 1`), then any
multiplicative `(G, k, l)`-HPDF has even index `l`. -/
theorem IsMulHPDF.even_l_of_involution {G : Type*} [Group G] [Fintype G] [DecidableEq G] {t : ℕ}
    {k : Fin t → ℕ} {l : ℕ} {B : Fin t → Finset G} (hB : IsMulHPDF k l B) {g : G}
    (hg1 : g ≠ 1) (hg2 : g * g = 1) : Even l := by
  rw [← hB.1.1.2 g hg1]
  exact Finset.even_sum (fun i ↦ Finset.mulDiffCount (B i) (B i) g) fun i _ ↦
    even_mulDiffCount_of_sq_eq_one (B i) hg1 hg2

/-- If a finite additive group `G` contains an involution `g` (`g ≠ 0`, `g + g = 0`), then any
additive `(G, k, l)`-HPDF has even index `l`. -/
theorem IsHPDF.even_l_of_involution {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G] {t : ℕ}
    {k : Fin t → ℕ} {l : ℕ} {B : Fin t → Finset G} (hB : IsHPDF k l B) {g : G}
    (hg0 : g ≠ 0) (hg2 : g + g = 0) : Even l := by
  rw [← hB.1.1.2 g hg0]
  exact Finset.even_sum (fun i ↦ Finset.addDiffCount (B i) (B i) g) fun i _ ↦
    even_addDiffCount_of_add_self_eq_zero (B i) hg0 hg2

/-- Alternative proof that `Even l` for a multiplicative HPDF, using Cauchy's theorem for `p = 2`
(`exists_prime_orderOf_dvd_card`) to produce an involution. -/
theorem IsMulHPDF.even_l_via_cauchy {G : Type*} [Group G] [Fintype G] [DecidableEq G] {t : ℕ}
    {k : Fin t → ℕ} {l : ℕ} {B : Fin t → Finset G} (hB : IsMulHPDF k l B) : Even l := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card (G := G) 2 ⟨l, hB.2⟩
  have hg1 : g ≠ 1 := fun h ↦ by simp [h] at hg
  have hg2 : g * g = 1 := by
    rw [← sq, ← hg]
    exact pow_orderOf_eq_one g
  exact hB.even_l_of_involution hg1 hg2

/-- Alternative proof that `Even l` for an additive HPDF, using Cauchy's theorem for `p = 2`
(`exists_prime_addOrderOf_dvd_card`) to produce an involution. -/
theorem IsHPDF.even_l_via_cauchy {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G] {t : ℕ}
    {k : Fin t → ℕ} {l : ℕ} {B : Fin t → Finset G} (hB : IsHPDF k l B) : Even l := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨g, hg⟩ := exists_prime_addOrderOf_dvd_card (G := G) 2 ⟨l, hB.2⟩
  have hg0 : g ≠ 0 := fun h ↦ by simp [h] at hg
  have hg2 : g + g = 0 := by
    rw [← two_nsmul, ← hg]
    exact addOrderOf_nsmul_eq_zero g
  exact hB.even_l_of_involution hg0 hg2

end ElementaryNecessaryConditions

section AdmissibleParamsAndTable

/-- Necessary numerical admissibility conditions for HPDF parameters `(v, K, l)`:
`v = 2 * l`, `K.sum = 2 * l`, `(K.map (· ^ 2)).sum = l * (2 * l + 1)`, `Even l`, and every block
size in `K` is positive. -/
def IsAdmissibleHPDFParams (v : ℕ) (K : Multiset ℕ) (l : ℕ) : Prop :=
  v = 2 * l ∧ K.sum = 2 * l ∧ (K.map (· ^ 2)).sum = l * (2 * l + 1) ∧ Even l ∧ ∀ k ∈ K, 0 < k

/-- Definitional unfolding of `IsAdmissibleHPDFParams`. -/
lemma isAdmissibleHPDFParams_def (v : ℕ) (K : Multiset ℕ) (l : ℕ) :
    IsAdmissibleHPDFParams v K l = (v = 2 * l ∧ K.sum = 2 * l ∧
      (K.map (· ^ 2)).sum = l * (2 * l + 1) ∧ Even l ∧ ∀ k ∈ K, 0 < k) := rfl

/-- Characterization of `IsAdmissibleHPDFParams`. -/
@[simp, grind =] lemma isAdmissibleHPDFParams_iff {v : ℕ} {K : Multiset ℕ} {l : ℕ} :
    IsAdmissibleHPDFParams v K l ↔ v = 2 * l ∧ K.sum = 2 * l ∧
      (K.map (· ^ 2)).sum = l * (2 * l + 1) ∧ Even l ∧ ∀ k ∈ K, 0 < k := Iff.rfl

private lemma list_ofFn_eq_map_univ_aux {t : ℕ} {α : Type*} (f : Fin t → α) :
    (List.ofFn f : Multiset α) = (Finset.univ : Finset (Fin t)).val.map f := by
  rw [List.ofFn_eq_map, ← Multiset.map_coe]
  rfl

/-- Every multiplicative `(G, k, l)`-HPDF yields admissible parameters
`(Fintype.card G, List.ofFn k, l)`. -/
theorem IsMulHPDF.isAdmissibleHPDFParams {G : Type*} [Group G] [Fintype G] [DecidableEq G] {t : ℕ}
    {k : Fin t → ℕ} {l : ℕ} {B : Fin t → Finset G} (hB : IsMulHPDF k l B) :
    IsAdmissibleHPDFParams (Fintype.card G) (List.ofFn k : Multiset ℕ) l := by
  refine ⟨hB.2, ?_, ?_, hB.even_l, ?_⟩
  · rw [list_ofFn_eq_map_univ_aux]
    exact hB.sum_eq_two_mul
  · rw [list_ofFn_eq_map_univ_aux, Multiset.map_map]
    exact hB.sum_sq_eq
  · intro m hm
    rw [Multiset.mem_coe, List.mem_ofFn] at hm
    rcases hm with ⟨i, rfl⟩
    rw [← hB.1.1.1 i, Finset.card_pos]
    exact hB.1.2.1 i

/-- Every additive `(G, k, l)`-HPDF yields admissible parameters
`(Fintype.card G, List.ofFn k, l)`. -/
theorem IsHPDF.isAdmissibleHPDFParams {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G] {t : ℕ}
    {k : Fin t → ℕ} {l : ℕ} {B : Fin t → Finset G} (hB : IsHPDF k l B) :
    IsAdmissibleHPDFParams (Fintype.card G) (List.ofFn k : Multiset ℕ) l := by
  simpa only [Fintype.card_congr Multiplicative.ofAdd] using
    (isMulHPDF_map_ofAdd_iff.mpr hB).isAdmissibleHPDFParams

/-- Every multiplicative partition HPDF `IsMulHPDFOfSizes K l P` yields admissible parameters
`(Fintype.card G, K, l)`. -/
theorem IsMulHPDFOfSizes.isAdmissibleHPDFParams {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {K : Multiset ℕ} {l : ℕ} {P : Finpartition (Finset.univ : Finset G)}
    (hP : IsMulHPDFOfSizes K l P) : IsAdmissibleHPDFParams (Fintype.card G) K l := by
  obtain ⟨t, k, B, hk, hB⟩ := hP.exists_isMulHPDF
  simpa [hk] using hB.isAdmissibleHPDFParams

/-- Every additive partition HPDF `IsHPDFOfSizes K l P` yields admissible parameters
`(Fintype.card G, K, l)`. -/
theorem IsHPDFOfSizes.isAdmissibleHPDFParams {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G]
    {K : Multiset ℕ} {l : ℕ} {P : Finpartition (Finset.univ : Finset G)}
    (hP : IsHPDFOfSizes K l P) : IsAdmissibleHPDFParams (Fintype.card G) K l := by
  obtain ⟨t, k, B, hk, hB⟩ := hP.exists_isHPDF
  simpa [hk] using hB.isAdmissibleHPDFParams

/-- The block sizes of a multiplicative partition HPDF sum to `2 * l`. -/
theorem IsMulHPDFOfSizes.sum_eq_two_mul {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {K : Multiset ℕ} {l : ℕ} {P : Finpartition (Finset.univ : Finset G)}
    (hP : IsMulHPDFOfSizes K l P) : K.sum = 2 * l :=
  hP.isAdmissibleHPDFParams.2.1

/-- The block sizes of an additive partition HPDF sum to `2 * l`. -/
theorem IsHPDFOfSizes.sum_eq_two_mul {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G]
    {K : Multiset ℕ} {l : ℕ} {P : Finpartition (Finset.univ : Finset G)}
    (hP : IsHPDFOfSizes K l P) : K.sum = 2 * l :=
  hP.isAdmissibleHPDFParams.2.1

/-- The squares of the block sizes of a multiplicative partition HPDF sum to `l * (2 * l + 1)`. -/
theorem IsMulHPDFOfSizes.sum_sq_eq {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {K : Multiset ℕ} {l : ℕ} {P : Finpartition (Finset.univ : Finset G)}
    (hP : IsMulHPDFOfSizes K l P) : (K.map (· ^ 2)).sum = l * (2 * l + 1) :=
  hP.isAdmissibleHPDFParams.2.2.1

/-- The squares of the block sizes of an additive partition HPDF sum to `l * (2 * l + 1)`. -/
theorem IsHPDFOfSizes.sum_sq_eq {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G]
    {K : Multiset ℕ} {l : ℕ} {P : Finpartition (Finset.univ : Finset G)}
    (hP : IsHPDFOfSizes K l P) : (K.map (· ^ 2)).sum = l * (2 * l + 1) :=
  hP.isAdmissibleHPDFParams.2.2.1

/-- The index `l` of a multiplicative partition HPDF is even. -/
theorem IsMulHPDFOfSizes.even_l {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {K : Multiset ℕ} {l : ℕ} {P : Finpartition (Finset.univ : Finset G)}
    (hP : IsMulHPDFOfSizes K l P) : Even l :=
  hP.isAdmissibleHPDFParams.2.2.2.1

/-- The index `l` of an additive partition HPDF is even. -/
theorem IsHPDFOfSizes.even_l {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G]
    {K : Multiset ℕ} {l : ℕ} {P : Finpartition (Finset.univ : Finset G)}
    (hP : IsHPDFOfSizes K l P) : Even l :=
  hP.isAdmissibleHPDFParams.2.2.2.1

/-- The parameter `l` of a multiplicative partition HPDF is positive. -/
theorem IsMulHPDFOfSizes.l_pos {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {K : Multiset ℕ} {l : ℕ} {P : Finpartition (Finset.univ : Finset G)}
    (hP : IsMulHPDFOfSizes K l P) : 0 < l := by
  have hpos : 0 < Fintype.card G := Fintype.card_pos
  rw [hP.2] at hpos
  omega

/-- The parameter `l` of an additive partition HPDF is positive. -/
theorem IsHPDFOfSizes.l_pos {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G]
    {K : Multiset ℕ} {l : ℕ} {P : Finpartition (Finset.univ : Finset G)}
    (hP : IsHPDFOfSizes K l P) : 0 < l := by
  have hpos : 0 < Fintype.card G := Fintype.card_pos
  rw [hP.2] at hpos
  omega

/-- The order of a group admitting a multiplicative partition HPDF is divisible by `4`. -/
theorem IsMulHPDFOfSizes.four_dvd_card {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {K : Multiset ℕ} {l : ℕ} {P : Finpartition (Finset.univ : Finset G)}
    (hP : IsMulHPDFOfSizes K l P) : 4 ∣ Fintype.card G := by
  rcases hP.even_l with ⟨m, hm⟩
  exact ⟨m, by rw [hP.2, hm]; ring⟩

/-- The order of an additive group admitting a partition HPDF is divisible by `4`. -/
theorem IsHPDFOfSizes.four_dvd_card {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G]
    {K : Multiset ℕ} {l : ℕ} {P : Finpartition (Finset.univ : Finset G)}
    (hP : IsHPDFOfSizes K l P) : 4 ∣ Fintype.card G := by
  rcases hP.even_l with ⟨m, hm⟩
  exact ⟨m, by rw [hP.2, hm]; ring⟩

/-- The 13 smallest admissible HPDF parameter triples `(v, K, l)` with at least 3 blocks, up to
`v = 40`. -/
def smallAdmissibleHPDFTable : List (ℕ × Multiset ℕ × ℕ) :=
  [ (20, {1, 2, 3, 14}, 10),
    (24, {1, 1, 1, 2, 2, 17}, 12),
    (28, {1, 9, 18}, 14),
    (28, {3, 6, 19}, 14),
    (32, {2, 2, 6, 22}, 16),
    (36, {3, 9, 24}, 18),
    (36, {3, 4, 4, 25}, 18),
    (36, {1, 1, 1, 1, 1, 6, 25}, 18),
    (40, {1, 3, 9, 27}, 20),
    (40, {3, 3, 3, 3, 28}, 20),
    (40, {1, 1, 3, 3, 4, 28}, 20),
    (40, {1, 1, 1, 1, 4, 4, 28}, 20),
    (40, {1, 1, 1, 2, 2, 5, 28}, 20) ]

/-- Definitional unfolding of `smallAdmissibleHPDFTable`. -/
lemma smallAdmissibleHPDFTable_def : smallAdmissibleHPDFTable =
    [ (20, {1, 2, 3, 14}, 10),
      (24, {1, 1, 1, 2, 2, 17}, 12),
      (28, {1, 9, 18}, 14),
      (28, {3, 6, 19}, 14),
      (32, {2, 2, 6, 22}, 16),
      (36, {3, 9, 24}, 18),
      (36, {3, 4, 4, 25}, 18),
      (36, {1, 1, 1, 1, 1, 6, 25}, 18),
      (40, {1, 3, 9, 27}, 20),
      (40, {3, 3, 3, 3, 28}, 20),
      (40, {1, 1, 3, 3, 4, 28}, 20),
      (40, {1, 1, 1, 1, 4, 4, 28}, 20),
      (40, {1, 1, 1, 2, 2, 5, 28}, 20) ] := rfl

/-- The parameter table has 13 entries. -/
theorem smallAdmissibleHPDFTable_length : smallAdmissibleHPDFTable.length = 13 := rfl

private lemma isAdmissible_and_three_le_of_check {v : ℕ} {K : Multiset ℕ} {l : ℕ}
    (h : v = 2 * l ∧ K.sum = 2 * l ∧ (K.map (· ^ 2)).sum = l * (2 * l + 1) ∧ l % 2 = 0 ∧
      (∀ k ∈ K, 0 < k) ∧ 3 ≤ Multiset.card K) :
    IsAdmissibleHPDFParams v K l ∧ 3 ≤ Multiset.card K :=
  ⟨⟨h.1, h.2.1, h.2.2.1, Nat.even_iff.mpr h.2.2.2.1, h.2.2.2.2.1⟩, h.2.2.2.2.2⟩

/-- All 13 rows of `smallAdmissibleHPDFTable` satisfy `IsAdmissibleHPDFParams` and have at least
`3` blocks. -/
theorem smallAdmissibleHPDFTable_admissible :
    ∀ row ∈ smallAdmissibleHPDFTable,
      IsAdmissibleHPDFParams row.1 row.2.1 row.2.2 ∧ 3 ≤ Multiset.card row.2.1 := by
  intro row hrow
  exact isAdmissible_and_three_le_of_check
    ((by decide : ∀ r ∈ smallAdmissibleHPDFTable, r.1 = 2 * r.2.2 ∧ r.2.1.sum = 2 * r.2.2 ∧
      (r.2.1.map (· ^ 2)).sum = r.2.2 * (2 * r.2.2 + 1) ∧ r.2.2 % 2 = 0 ∧
        (∀ k ∈ r.2.1, 0 < k) ∧ 3 ≤ Multiset.card r.2.1) row hrow)

end AdmissibleParamsAndTable

section ThreeBlocks

private lemma three_blocks_prod_of_sums {k : Fin 3 → ℕ} {l : ℕ}
    (hsum : k 0 + k 1 + k 2 = 2 * l) (hsq : k 0 ^ 2 + k 1 ^ 2 + k 2 ^ 2 = l * (2 * l + 1)) :
    2 * (k 0 : ℤ) * (k 1 : ℤ) =
      2 * (l : ℤ) ^ 2 - (4 * (k 2 : ℤ) + 1) * (l : ℤ) + 2 * (k 2 : ℤ) ^ 2 := by
  have hsumZ : (k 0 : ℤ) + k 1 + k 2 = 2 * l := by exact_mod_cast hsum
  have hsqZ : (k 0 : ℤ) ^ 2 + k 1 ^ 2 + k 2 ^ 2 = l * (2 * l + 1) := by exact_mod_cast hsq
  have h1 : (k 0 : ℤ) + k 1 = 2 * l - k 2 := by linarith
  have h2 : ((k 0 : ℤ) + k 1) ^ 2 = (2 * l - k 2) ^ 2 := congrArg (· ^ 2) h1
  linarith

private lemma three_blocks_sub_sq_of_sums {k : Fin 3 → ℕ} {l : ℕ}
    (hsum : k 0 + k 1 + k 2 = 2 * l) (hsq : k 0 ^ 2 + k 1 ^ 2 + k 2 ^ 2 = l * (2 * l + 1)) :
    ((k 0 : ℤ) - (k 1 : ℤ)) ^ 2 =
      2 * (l : ℤ) * (2 * (k 2 : ℤ) + 1) - 3 * (k 2 : ℤ) ^ 2 := by
  have hsumZ : (k 0 : ℤ) + k 1 + k 2 = 2 * l := by exact_mod_cast hsum
  have hprod := three_blocks_prod_of_sums hsum hsq
  have h1 : (k 0 : ℤ) + k 1 = 2 * l - k 2 := by linarith
  have h2 : ((k 0 : ℤ) + k 1) ^ 2 = (2 * l - k 2) ^ 2 := congrArg (· ^ 2) h1
  linarith

private lemma three_blocks_disc_nat_of_sums {k : Fin 3 → ℕ} {l : ℕ}
    (hsum : k 0 + k 1 + k 2 = 2 * l) (hsq : k 0 ^ 2 + k 1 ^ 2 + k 2 ^ 2 = l * (2 * l + 1)) :
    3 * k 2 ^ 2 ≤ 2 * l * (2 * k 2 + 1) ∧
      IsSquare (2 * l * (2 * k 2 + 1) - 3 * k 2 ^ 2) := by
  have hsub := three_blocks_sub_sq_of_sums hsum hsq
  have hnonneg : (0 : ℤ) ≤ 2 * (l : ℤ) * (2 * (k 2 : ℤ) + 1) - 3 * (k 2 : ℤ) ^ 2 := by
    rw [← hsub]
    exact sq_nonneg _
  have hle : 3 * k 2 ^ 2 ≤ 2 * l * (2 * k 2 + 1) := by exact_mod_cast Int.sub_nonneg.mp hnonneg
  refine ⟨hle, ?_⟩
  rcases le_total (k 1) (k 0) with hle01 | hle10
  · refine ⟨k 0 - k 1, ?_⟩
    zify [hle, hle01]
    rw [← hsub]
    ring
  · refine ⟨k 1 - k 0, ?_⟩
    zify [hle, hle10]
    rw [← hsub]
    ring

private lemma three_blocks_real_of_sums_of_ge {k : Fin 3 → ℕ} {l : ℕ}
    (hsum : k 0 + k 1 + k 2 = 2 * l) (hsq : k 0 ^ 2 + k 1 ^ 2 + k 2 ^ 2 = l * (2 * l + 1))
    (hk : k 1 ≤ k 0) :
    (k 0 : ℝ) = (2 * (l : ℝ) - (k 2 : ℝ) +
        Real.sqrt (2 * (l : ℝ) * (2 * (k 2 : ℝ) + 1) - 3 * (k 2 : ℝ) ^ 2)) / 2 ∧
      (k 1 : ℝ) = (2 * (l : ℝ) - (k 2 : ℝ) -
        Real.sqrt (2 * (l : ℝ) * (2 * (k 2 : ℝ) + 1) - 3 * (k 2 : ℝ) ^ 2)) / 2 := by
  have hsubR : ((k 0 : ℝ) - (k 1 : ℝ)) ^ 2 =
      2 * (l : ℝ) * (2 * (k 2 : ℝ) + 1) - 3 * (k 2 : ℝ) ^ 2 := by
    exact_mod_cast three_blocks_sub_sq_of_sums hsum hsq
  have hsumR : (k 0 : ℝ) + (k 1 : ℝ) + (k 2 : ℝ) = 2 * (l : ℝ) := by exact_mod_cast hsum
  have hdiff_nonneg : (0 : ℝ) ≤ (k 0 : ℝ) - (k 1 : ℝ) := by
    have : (k 1 : ℝ) ≤ (k 0 : ℝ) := by exact_mod_cast hk
    linarith
  have hsqrt : Real.sqrt (2 * (l : ℝ) * (2 * (k 2 : ℝ) + 1) - 3 * (k 2 : ℝ) ^ 2) =
      (k 0 : ℝ) - (k 1 : ℝ) := by
    rw [← hsubR, sq, Real.sqrt_mul_self hdiff_nonneg]
  rw [hsqrt]
  constructor <;> linarith

private lemma three_blocks_real_of_sums_of_le {k : Fin 3 → ℕ} {l : ℕ}
    (hsum : k 0 + k 1 + k 2 = 2 * l) (hsq : k 0 ^ 2 + k 1 ^ 2 + k 2 ^ 2 = l * (2 * l + 1))
    (hk : k 0 ≤ k 1) :
    (k 0 : ℝ) = (2 * (l : ℝ) - (k 2 : ℝ) -
        Real.sqrt (2 * (l : ℝ) * (2 * (k 2 : ℝ) + 1) - 3 * (k 2 : ℝ) ^ 2)) / 2 ∧
      (k 1 : ℝ) = (2 * (l : ℝ) - (k 2 : ℝ) +
        Real.sqrt (2 * (l : ℝ) * (2 * (k 2 : ℝ) + 1) - 3 * (k 2 : ℝ) ^ 2)) / 2 := by
  have hsubR : ((k 1 : ℝ) - (k 0 : ℝ)) ^ 2 =
      2 * (l : ℝ) * (2 * (k 2 : ℝ) + 1) - 3 * (k 2 : ℝ) ^ 2 := by
    have h := three_blocks_sub_sq_of_sums hsum hsq
    have hZ : ((k 1 : ℤ) - (k 0 : ℤ)) ^ 2 =
        2 * (l : ℤ) * (2 * (k 2 : ℤ) + 1) - 3 * (k 2 : ℤ) ^ 2 := by
      rw [← h]; ring
    exact_mod_cast hZ
  have hsumR : (k 0 : ℝ) + (k 1 : ℝ) + (k 2 : ℝ) = 2 * (l : ℝ) := by exact_mod_cast hsum
  have hdiff_nonneg : (0 : ℝ) ≤ (k 1 : ℝ) - (k 0 : ℝ) := by
    have : (k 0 : ℝ) ≤ (k 1 : ℝ) := by exact_mod_cast hk
    linarith
  have hsqrt : Real.sqrt (2 * (l : ℝ) * (2 * (k 2 : ℝ) + 1) - 3 * (k 2 : ℝ) ^ 2) =
      (k 1 : ℝ) - (k 0 : ℝ) := by
    rw [← hsubR, sq, Real.sqrt_mul_self hdiff_nonneg]
  rw [hsqrt]
  constructor <;> linarith

/-- Product identity for a 3-block multiplicative HPDF:
`2 * k 0 * k 1 = 2 * l ^ 2 - (4 * k 2 + 1) * l + 2 * k 2 ^ 2` in `ℤ`. -/
theorem IsMulHPDF.three_blocks_two_mul_prod_eq {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {k : Fin 3 → ℕ} {l : ℕ} {B : Fin 3 → Finset G} (hB : IsMulHPDF k l B) :
    2 * (k 0 : ℤ) * (k 1 : ℤ) =
      2 * (l : ℤ) ^ 2 - (4 * (k 2 : ℤ) + 1) * (l : ℤ) + 2 * (k 2 : ℤ) ^ 2 :=
  three_blocks_prod_of_sums (by simpa [Fin.sum_univ_three, add_assoc] using hB.sum_eq_two_mul)
    (by simpa [Fin.sum_univ_three, add_assoc] using hB.sum_sq_eq)

/-- Product identity for a 3-block additive HPDF. -/
theorem IsHPDF.three_blocks_two_mul_prod_eq {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G]
    {k : Fin 3 → ℕ} {l : ℕ} {B : Fin 3 → Finset G} (hB : IsHPDF k l B) :
    2 * (k 0 : ℤ) * (k 1 : ℤ) =
      2 * (l : ℤ) ^ 2 - (4 * (k 2 : ℤ) + 1) * (l : ℤ) + 2 * (k 2 : ℤ) ^ 2 :=
  (isMulHPDF_map_ofAdd_iff.mpr hB).three_blocks_two_mul_prod_eq

/-- Discriminant identity for a 3-block multiplicative HPDF:
`(k 0 - k 1) ^ 2 = 2 * l * (2 * k 2 + 1) - 3 * k 2 ^ 2` in `ℤ`. -/
theorem IsMulHPDF.three_blocks_sub_sq_eq {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {k : Fin 3 → ℕ} {l : ℕ} {B : Fin 3 → Finset G} (hB : IsMulHPDF k l B) :
    ((k 0 : ℤ) - (k 1 : ℤ)) ^ 2 =
      2 * (l : ℤ) * (2 * (k 2 : ℤ) + 1) - 3 * (k 2 : ℤ) ^ 2 :=
  three_blocks_sub_sq_of_sums (by simpa [Fin.sum_univ_three, add_assoc] using hB.sum_eq_two_mul)
    (by simpa [Fin.sum_univ_three, add_assoc] using hB.sum_sq_eq)

/-- Discriminant identity for a 3-block additive HPDF. -/
theorem IsHPDF.three_blocks_sub_sq_eq {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G]
    {k : Fin 3 → ℕ} {l : ℕ} {B : Fin 3 → Finset G} (hB : IsHPDF k l B) :
    ((k 0 : ℤ) - (k 1 : ℤ)) ^ 2 =
      2 * (l : ℤ) * (2 * (k 2 : ℤ) + 1) - 3 * (k 2 : ℤ) ^ 2 :=
  (isMulHPDF_map_ofAdd_iff.mpr hB).three_blocks_sub_sq_eq

/-- Nonnegativity of the 3-block discriminant in `ℕ` for a multiplicative HPDF. -/
theorem IsMulHPDF.three_blocks_disc_le {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {k : Fin 3 → ℕ} {l : ℕ} {B : Fin 3 → Finset G} (hB : IsMulHPDF k l B) :
    3 * k 2 ^ 2 ≤ 2 * l * (2 * k 2 + 1) :=
  (three_blocks_disc_nat_of_sums (by simpa [Fin.sum_univ_three, add_assoc] using hB.sum_eq_two_mul)
    (by simpa [Fin.sum_univ_three, add_assoc] using hB.sum_sq_eq)).1

/-- Nonnegativity of the 3-block discriminant in `ℕ` for an additive HPDF. -/
theorem IsHPDF.three_blocks_disc_le {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G]
    {k : Fin 3 → ℕ} {l : ℕ} {B : Fin 3 → Finset G} (hB : IsHPDF k l B) :
    3 * k 2 ^ 2 ≤ 2 * l * (2 * k 2 + 1) :=
  (isMulHPDF_map_ofAdd_iff.mpr hB).three_blocks_disc_le

/-- The integer discriminant `2 * l * (2 * k 2 + 1) - 3 * k 2 ^ 2` of a 3-block multiplicative
HPDF is a square in `ℤ`. -/
theorem IsMulHPDF.three_blocks_isSquare_disc_int {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {k : Fin 3 → ℕ} {l : ℕ} {B : Fin 3 → Finset G} (hB : IsMulHPDF k l B) :
    IsSquare (2 * (l : ℤ) * (2 * (k 2 : ℤ) + 1) - 3 * (k 2 : ℤ) ^ 2) :=
  ⟨(k 0 : ℤ) - k 1, by rw [← sq, hB.three_blocks_sub_sq_eq]⟩

/-- The integer discriminant of a 3-block additive HPDF is a square in `ℤ`. -/
theorem IsHPDF.three_blocks_isSquare_disc_int {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G]
    {k : Fin 3 → ℕ} {l : ℕ} {B : Fin 3 → Finset G} (hB : IsHPDF k l B) :
    IsSquare (2 * (l : ℤ) * (2 * (k 2 : ℤ) + 1) - 3 * (k 2 : ℤ) ^ 2) :=
  (isMulHPDF_map_ofAdd_iff.mpr hB).three_blocks_isSquare_disc_int

/-- The natural-number discriminant `2 * l * (2 * k 2 + 1) - 3 * k 2 ^ 2` of a 3-block
multiplicative HPDF is a square in `ℕ`. -/
theorem IsMulHPDF.three_blocks_isSquare_disc {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {k : Fin 3 → ℕ} {l : ℕ} {B : Fin 3 → Finset G} (hB : IsMulHPDF k l B) :
    IsSquare (2 * l * (2 * k 2 + 1) - 3 * k 2 ^ 2) :=
  (three_blocks_disc_nat_of_sums (by simpa [Fin.sum_univ_three, add_assoc] using hB.sum_eq_two_mul)
    (by simpa [Fin.sum_univ_three, add_assoc] using hB.sum_sq_eq)).2

/-- The natural-number discriminant of a 3-block additive HPDF is a square in `ℕ`. -/
theorem IsHPDF.three_blocks_isSquare_disc {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G]
    {k : Fin 3 → ℕ} {l : ℕ} {B : Fin 3 → Finset G} (hB : IsHPDF k l B) :
    IsSquare (2 * l * (2 * k 2 + 1) - 3 * k 2 ^ 2) :=
  (isMulHPDF_map_ofAdd_iff.mpr hB).three_blocks_isSquare_disc

/-- Ordered quadratic formula (`k 1 ≤ k 0`) for a 3-block multiplicative HPDF. -/
theorem IsMulHPDF.three_blocks_real_formula_of_ge {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {k : Fin 3 → ℕ} {l : ℕ} {B : Fin 3 → Finset G} (hB : IsMulHPDF k l B) (hk : k 1 ≤ k 0) :
    (k 0 : ℝ) = (2 * (l : ℝ) - (k 2 : ℝ) +
        Real.sqrt (2 * (l : ℝ) * (2 * (k 2 : ℝ) + 1) - 3 * (k 2 : ℝ) ^ 2)) / 2 ∧
      (k 1 : ℝ) = (2 * (l : ℝ) - (k 2 : ℝ) -
        Real.sqrt (2 * (l : ℝ) * (2 * (k 2 : ℝ) + 1) - 3 * (k 2 : ℝ) ^ 2)) / 2 :=
  three_blocks_real_of_sums_of_ge
    (by simpa [Fin.sum_univ_three, add_assoc] using hB.sum_eq_two_mul)
    (by simpa [Fin.sum_univ_three, add_assoc] using hB.sum_sq_eq) hk

/-- Ordered quadratic formula (`k 1 ≤ k 0`) for a 3-block additive HPDF. -/
theorem IsHPDF.three_blocks_real_formula_of_ge {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G]
    {k : Fin 3 → ℕ} {l : ℕ} {B : Fin 3 → Finset G} (hB : IsHPDF k l B) (hk : k 1 ≤ k 0) :
    (k 0 : ℝ) = (2 * (l : ℝ) - (k 2 : ℝ) +
        Real.sqrt (2 * (l : ℝ) * (2 * (k 2 : ℝ) + 1) - 3 * (k 2 : ℝ) ^ 2)) / 2 ∧
      (k 1 : ℝ) = (2 * (l : ℝ) - (k 2 : ℝ) -
        Real.sqrt (2 * (l : ℝ) * (2 * (k 2 : ℝ) + 1) - 3 * (k 2 : ℝ) ^ 2)) / 2 :=
  (isMulHPDF_map_ofAdd_iff.mpr hB).three_blocks_real_formula_of_ge hk

/-- Ordered quadratic formula (`k 0 ≤ k 1`) for a 3-block multiplicative HPDF. -/
theorem IsMulHPDF.three_blocks_real_formula_of_le {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {k : Fin 3 → ℕ} {l : ℕ} {B : Fin 3 → Finset G} (hB : IsMulHPDF k l B) (hk : k 0 ≤ k 1) :
    (k 0 : ℝ) = (2 * (l : ℝ) - (k 2 : ℝ) -
        Real.sqrt (2 * (l : ℝ) * (2 * (k 2 : ℝ) + 1) - 3 * (k 2 : ℝ) ^ 2)) / 2 ∧
      (k 1 : ℝ) = (2 * (l : ℝ) - (k 2 : ℝ) +
        Real.sqrt (2 * (l : ℝ) * (2 * (k 2 : ℝ) + 1) - 3 * (k 2 : ℝ) ^ 2)) / 2 :=
  three_blocks_real_of_sums_of_le
    (by simpa [Fin.sum_univ_three, add_assoc] using hB.sum_eq_two_mul)
    (by simpa [Fin.sum_univ_three, add_assoc] using hB.sum_sq_eq) hk

/-- Ordered quadratic formula (`k 0 ≤ k 1`) for a 3-block additive HPDF. -/
theorem IsHPDF.three_blocks_real_formula_of_le {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G]
    {k : Fin 3 → ℕ} {l : ℕ} {B : Fin 3 → Finset G} (hB : IsHPDF k l B) (hk : k 0 ≤ k 1) :
    (k 0 : ℝ) = (2 * (l : ℝ) - (k 2 : ℝ) -
        Real.sqrt (2 * (l : ℝ) * (2 * (k 2 : ℝ) + 1) - 3 * (k 2 : ℝ) ^ 2)) / 2 ∧
      (k 1 : ℝ) = (2 * (l : ℝ) - (k 2 : ℝ) +
        Real.sqrt (2 * (l : ℝ) * (2 * (k 2 : ℝ) + 1) - 3 * (k 2 : ℝ) ^ 2)) / 2 :=
  (isMulHPDF_map_ofAdd_iff.mpr hB).three_blocks_real_formula_of_le hk

/-- Quadratic formula for `k 0` and `k 1` in terms of `k 2` and `l` for a 3-block multiplicative
HPDF. -/
theorem IsMulHPDF.three_blocks_real_formula {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {k : Fin 3 → ℕ} {l : ℕ} {B : Fin 3 → Finset G} (hB : IsMulHPDF k l B) :
    ((k 0 : ℝ) = (2 * (l : ℝ) - (k 2 : ℝ) +
          Real.sqrt (2 * (l : ℝ) * (2 * (k 2 : ℝ) + 1) - 3 * (k 2 : ℝ) ^ 2)) / 2 ∧
        (k 1 : ℝ) = (2 * (l : ℝ) - (k 2 : ℝ) -
          Real.sqrt (2 * (l : ℝ) * (2 * (k 2 : ℝ) + 1) - 3 * (k 2 : ℝ) ^ 2)) / 2) ∨
      ((k 0 : ℝ) = (2 * (l : ℝ) - (k 2 : ℝ) -
          Real.sqrt (2 * (l : ℝ) * (2 * (k 2 : ℝ) + 1) - 3 * (k 2 : ℝ) ^ 2)) / 2 ∧
        (k 1 : ℝ) = (2 * (l : ℝ) - (k 2 : ℝ) +
          Real.sqrt (2 * (l : ℝ) * (2 * (k 2 : ℝ) + 1) - 3 * (k 2 : ℝ) ^ 2)) / 2) := by
  rcases le_total (k 1) (k 0) with hk | hk
  · exact Or.inl (hB.three_blocks_real_formula_of_ge hk)
  · exact Or.inr (hB.three_blocks_real_formula_of_le hk)

/-- Quadratic formula for `k 0` and `k 1` in terms of `k 2` and `l` for a 3-block additive
HPDF. -/
theorem IsHPDF.three_blocks_real_formula {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G]
    {k : Fin 3 → ℕ} {l : ℕ} {B : Fin 3 → Finset G} (hB : IsHPDF k l B) :
    ((k 0 : ℝ) = (2 * (l : ℝ) - (k 2 : ℝ) +
          Real.sqrt (2 * (l : ℝ) * (2 * (k 2 : ℝ) + 1) - 3 * (k 2 : ℝ) ^ 2)) / 2 ∧
        (k 1 : ℝ) = (2 * (l : ℝ) - (k 2 : ℝ) -
          Real.sqrt (2 * (l : ℝ) * (2 * (k 2 : ℝ) + 1) - 3 * (k 2 : ℝ) ^ 2)) / 2) ∨
      ((k 0 : ℝ) = (2 * (l : ℝ) - (k 2 : ℝ) -
          Real.sqrt (2 * (l : ℝ) * (2 * (k 2 : ℝ) + 1) - 3 * (k 2 : ℝ) ^ 2)) / 2 ∧
        (k 1 : ℝ) = (2 * (l : ℝ) - (k 2 : ℝ) +
          Real.sqrt (2 * (l : ℝ) * (2 * (k 2 : ℝ) + 1) - 3 * (k 2 : ℝ) ^ 2)) / 2) :=
  (isMulHPDF_map_ofAdd_iff.mpr hB).three_blocks_real_formula

private lemma not_isSquare_two_zmod_three : ¬ IsSquare ((2 : ℤ) : ZMod 3) := by decide

/-- For every prime `p ≡ 5 [MOD 6]`, `-3` is not a square in `ZMod p`. -/
theorem not_isSquare_neg_three_zmod {p : ℕ} (hp : p.Prime) (hp6 : p % 6 = 5) :
    ¬ IsSquare (-3 : ZMod p) := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hp2 : p ≠ 2 := by omega
  have hodd : p % 2 = 1 := by omega
  have hqr := legendreSym.quadratic_reciprocity' (p := 3) (q := p) (by decide) hp2
  change legendreSym p (3 : ℤ) = (-1 : ℤ) ^ (3 / 2 * (p / 2)) * legendreSym 3 (p : ℤ) at hqr
  have hneg := legendreSym.at_neg (p := p) hp2 3
  rw [hqr, ZMod.χ₄_eq_neg_one_pow hodd, show (3 : ℕ) / 2 = 1 by decide, one_mul, ← mul_assoc,
    ← pow_two, ← pow_mul, mul_comm (p / 2) 2, pow_mul, neg_one_sq, one_pow, one_mul] at hneg
  have hmod3 : ((p : ℤ) % 3 : ℤ) = 2 := by omega
  have h3p : legendreSym 3 (p : ℤ) = -1 := by
    rw [legendreSym.mod, Nat.cast_ofNat, hmod3]
    exact (legendreSym.eq_neg_one_iff 3 (a := 2)).mpr not_isSquare_two_zmod_three
  rw [h3p] at hneg
  simpa using (legendreSym.eq_neg_one_iff p (a := -3)).mp hneg

private lemma not_prime_dvd_entry_mod_six_eq_five {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {k : Fin 3 → ℕ} {l : ℕ} {B : Fin 3 → Finset G}
    (hB : IsMulHPDF k l B) {p : ℕ} (hp : p.Prime) (hdvd : p ∣ 2 * k 2 + 1) : p % 6 ≠ 5 := by
  intro hp6
  have : Fact p.Prime := ⟨hp⟩
  have hk2_ne : (k 2 : ZMod p) ≠ 0 := by
    intro hz
    have hdk : p ∣ k 2 := (ZMod.natCast_eq_zero_iff (k 2) p).mp hz
    have hd1 : p ∣ 1 := (Nat.dvd_add_right (dvd_mul_of_dvd_right hdk 2)).mp hdvd
    exact hp.ne_one (Nat.dvd_one.mp hd1)
  have hsub := congrArg (Int.cast (R := ZMod p)) hB.three_blocks_sub_sq_eq
  have h2k : (2 * (k 2 : ZMod p) + 1 : ZMod p) = 0 := by
    have hz : ((2 * k 2 + 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ p).mpr hdvd
    simpa using hz
  push_cast at hsub
  rw [h2k, mul_zero, zero_sub] at hsub
  have hsq : (-3 : ZMod p) = (((k 0 : ZMod p) - k 1) * (k 2 : ZMod p)⁻¹) ^ 2 := by
    rw [mul_pow, hsub]
    have hmul : (k 2 : ZMod p) ^ 2 * (k 2 : ZMod p)⁻¹ ^ 2 = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ hk2_ne, one_pow]
    calc (-3 : ZMod p) = (-3 : ZMod p) * 1 := (mul_one _).symm
      _ = (-3 : ZMod p) * ((k 2 : ZMod p) ^ 2 * (k 2 : ZMod p)⁻¹ ^ 2) := by rw [hmul]
      _ = -(3 * (k 2 : ZMod p) ^ 2) * (k 2 : ZMod p)⁻¹ ^ 2 := by ring
  exact not_isSquare_neg_three_zmod hp hp6 ⟨_, by rw [← sq, hsq]⟩

/-- In a 3-block multiplicative HPDF, no prime divisor of `(2 * k 0 + 1) * (2 * k 1 + 1) *
(2 * k 2 + 1)` is congruent to `5` modulo `6`. -/
theorem IsMulHPDF.three_blocks_not_prime_dvd_mod_six_eq_five {G : Type*} [Group G] [Fintype G]
    [DecidableEq G] {k : Fin 3 → ℕ} {l : ℕ} {B : Fin 3 → Finset G} (hB : IsMulHPDF k l B)
    {p : ℕ} (hp : p.Prime) (hdvd : p ∣ (2 * k 0 + 1) * (2 * k 1 + 1) * (2 * k 2 + 1)) :
    p % 6 ≠ 5 := by
  rcases hp.dvd_mul.mp hdvd with h01 | h2
  · rcases hp.dvd_mul.mp h01 with h0 | h1
    · have hperm := (isMulHPDF_comp_equiv_iff (Equiv.swap (0 : Fin 3) 2)).mpr hB
      exact not_prime_dvd_entry_mod_six_eq_five hperm hp
        (show p ∣ 2 * (k ∘ Equiv.swap (0 : Fin 3) 2) 2 + 1 by simpa using h0)
    · have hperm := (isMulHPDF_comp_equiv_iff (Equiv.swap (1 : Fin 3) 2)).mpr hB
      exact not_prime_dvd_entry_mod_six_eq_five hperm hp
        (show p ∣ 2 * (k ∘ Equiv.swap (1 : Fin 3) 2) 2 + 1 by simpa using h1)
  · exact not_prime_dvd_entry_mod_six_eq_five hB hp h2

/-- In a 3-block additive HPDF, no prime divisor of `(2 * k 0 + 1) * (2 * k 1 + 1) * (2 * k 2 + 1)`
is congruent to `5` modulo `6`. -/
theorem IsHPDF.three_blocks_not_prime_dvd_mod_six_eq_five {G : Type*} [AddGroup G] [Fintype G]
    [DecidableEq G] {k : Fin 3 → ℕ} {l : ℕ} {B : Fin 3 → Finset G} (hB : IsHPDF k l B)
    {p : ℕ} (hp : p.Prime) (hdvd : p ∣ (2 * k 0 + 1) * (2 * k 1 + 1) * (2 * k 2 + 1)) :
    p % 6 ≠ 5 :=
  (isMulHPDF_map_ofAdd_iff.mpr hB).three_blocks_not_prime_dvd_mod_six_eq_five hp hdvd

private lemma exists_prime_dvd_mod_six_of_mem_excluded {m : ℕ}
    (hm : m ∈ ({2, 5, 7, 8, 11, 12, 14, 16, 17} : Finset ℕ)) :
    ∃ p, p.Prime ∧ p ∣ 2 * m + 1 ∧ p % 6 = 5 := by
  have hdec : ∀ x ∈ ({2, 5, 7, 8, 11, 12, 14, 16, 17} : Finset ℕ),
      ∃ p ∈ ({5, 11, 17, 23, 29} : Finset ℕ), p.Prime ∧ p ∣ 2 * x + 1 ∧ p % 6 = 5 := by decide
  obtain ⟨p, -, hp, hdvd, hp6⟩ := hdec m hm
  exact ⟨p, hp, hdvd, hp6⟩

/-- No block in a 3-block multiplicative HPDF has size in `{2, 5, 7, 8, 11, 12, 14, 16, 17}`. -/
theorem IsMulHPDF.three_blocks_notMem_excluded_sizes {G : Type*} [Group G] [Fintype G]
    [DecidableEq G] {k : Fin 3 → ℕ} {l : ℕ} {B : Fin 3 → Finset G} (hB : IsMulHPDF k l B) :
    ∀ i : Fin 3, k i ∉ ({2, 5, 7, 8, 11, 12, 14, 16, 17} : Finset ℕ) := by
  intro i hi
  obtain ⟨p, hp, hdvd, hp6⟩ := exists_prime_dvd_mod_six_of_mem_excluded hi
  have hdvdProd : p ∣ (2 * k 0 + 1) * (2 * k 1 + 1) * (2 * k 2 + 1) := by
    fin_cases i
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hdvd _) _
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hdvd _) _
    · exact dvd_mul_of_dvd_right hdvd _
  exact hB.three_blocks_not_prime_dvd_mod_six_eq_five hp hdvdProd hp6

/-- No block in a 3-block additive HPDF has size in `{2, 5, 7, 8, 11, 12, 14, 16, 17}`. -/
theorem IsHPDF.three_blocks_notMem_excluded_sizes {G : Type*} [AddGroup G] [Fintype G]
    [DecidableEq G] {k : Fin 3 → ℕ} {l : ℕ} {B : Fin 3 → Finset G} (hB : IsHPDF k l B) :
    ∀ i : Fin 3, k i ∉ ({2, 5, 7, 8, 11, 12, 14, 16, 17} : Finset ℕ) :=
  (isMulHPDF_map_ofAdd_iff.mpr hB).three_blocks_notMem_excluded_sizes

end ThreeBlocks

end Papers.arxiv_2307_09852
