module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Todd Bichoupan, "Minimal Posets with
   Prescribed Maximal Chain Cardinalities", arXiv:2305.17541, https://arxiv.org/abs/2305.17541.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_17541.Validation

/-!
# Section 7 Validation Polynomial Erratum Witnesses

This module isolates the concrete counterexample witnesses documenting the two Section 7
(Validation) edge-case discrepancies in Todd Bichoupan, *"Minimal Posets with Prescribed Maximal
Chain Cardinalities"* (`arXiv:2305.17541v1`):

1. **Omission of `k = 0` (`A ^ 0 = 1`) in `L = ∑_{k=1}^{3n-1} A^k`**:
   - `fin_one_validationPoly_coeff_zero`: `Fin 1` (`S = {1}`, `l = 0`) witness where `k = 1`
     gives `0` instead of `1`, while `k = 0` gives `1`.
   - `trivialUpperPoset_one_two_validationPoly_coeff_zero`: non-degenerate `n = 2` witness on
     `TrivialUpperPoset {1, 2}` (`|P| = 3`, `1 ∈ S`, `l = 0`) where `k = 1` gives `0 ≠ 1` while
     `k = 0` gives `1`.
2. **Omission of consecutivity in `M'` on non-covering arcs of `G`**:
   - `trivialUpperPoset_three_three_rawCompressedPolyAdjMatrix_overcounts`: non-degenerate `n = 2`,
     `m = 3` witness on `TrivialUpperPoset {3, 3}` (`|P| = 4`, `1 ∉ S`, `l = 2`) where the
     un-repaired literal digraph `compressedDigraph M` (`rawCompressedPolyAdjMatrix M`) produces
     `X ^ 2` coefficient sum `≥ 3 ≠ 2`, whereas `compressedPolyAdjMatrix M` gives `2`.

All theorems in this module hold under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- `Papers.«arxiv-2305.17541».fin_one_validationPoly_coeff_zero`
- `Papers.«arxiv-2305.17541».trivialUpperPoset_one_two_validationPoly_coeff_zero`
- `Papers.«arxiv-2305.17541».trivialUpperPoset_three_three_rawCompressedPolyAdjMatrix_overcounts`

## Formalization notes

- In Section 7 (paragraph 4), `G` adds a weighted arc `(x, y)` "for any `x, y ∈ M'` where
  `x ⋖̸ y`", omitting both `x < y` (already added in `compressedDigraph` for acyclicity) and
  consecutivity in `M'` (`∀ z ∈ M', ¬ (x < z ∧ z < y)`). Without consecutivity in `M'`,
  `compressedDigraph M` (`rawCompressedPolyAdjMatrix M`) overcounts maximal chains whenever an
  off-spine element is adjacent to an interior element of `M`, as witnessed on
  `TrivialUpperPoset {3, 3}`
  (`trivialUpperPoset_three_three_rawCompressedPolyAdjMatrix_overcounts`).
  Restricting non-covering `M'`-arcs to consecutive pairs (`compressedStepDigraph`) repairs this.
- In Section 7 (paragraph 5), `L` is defined as `∑_{k=1}^{3n-1} A^k` (omitting `k = 0`), yet the
  coefficient of `x^l` is claimed to count maximal chains of cardinality `l + 1`. When `l = 0` and
  `1 ∈ maxChainCardMultiset P`, `L` yields `0` instead of `Multiset.count 1 S`, witnessed both on
  `Fin 1` (`fin_one_validationPoly_coeff_zero`) and on the non-degenerate `n = 2` poset
  `TrivialUpperPoset {1, 2}` (`trivialUpperPoset_one_two_validationPoly_coeff_zero`). The formula
  holds verbatim for `l ≥ 1`, for all `l` when `1 ∉ maxChainCardMultiset P`, and unconditionally
  for all `l` when `k = 0` is included (`L₀`).
-/

public section

open Finset Function Relation
open scoped Matrix Polynomial

namespace Papers.arxiv_2305_17541

section ValidationErrata

private lemma coeff_finset_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℕ) (l : ℕ) :
    (∑ i ∈ s, f i).coeff l = ∑ i ∈ s, (f i).coeff l := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha _ => simp [Finset.sum_insert ha]

/-- Concrete boundary witness on `P = Fin 1`: `S = maxChainCardMultiset (Fin 1) = {1}` has
`n = 1`, `m = 1`, and `Fintype.card (Fin 1) = 1 ≤ m + n - 1`, yet with
`L = ∑ k ∈ Finset.Icc 1 (3 * n - 1), (compressedPolyAdjMatrix Finset.univ) ^ k` (starting at
`k = 1`), the `l = 0` coefficient sum equals `0` whereas `L₀` (starting at `k = 0`) and
`Multiset.count 1 (maxChainCardMultiset (Fin 1))` both equal `1`. -/
theorem fin_one_validationPoly_coeff_zero :
    let M : Finset (Fin 1) := Finset.univ
    let n := (maxChainCardMultiset (Fin 1)).card
    let L := ∑ k ∈ Finset.Icc 1 (3 * n - 1), (compressedPolyAdjMatrix M) ^ k
    let L₀ := ∑ k ∈ Finset.Iic (3 * n - 1), (compressedPolyAdjMatrix M) ^ k
    (M ∈ maximalChains (Fin 1) ∧ M.card = (maxChainCardMultiset (Fin 1)).sup ∧
      Fintype.card (Fin 1) ≤ (maxChainCardMultiset (Fin 1)).sup + n - 1) ∧
    (∑ u ∈ minimalElements (CompressedVertex M),
      ∑ v ∈ maximalElements (CompressedVertex M),
        (L u v).coeff 0) = 0 ∧
    (∑ u ∈ minimalElements (CompressedVertex M),
      ∑ v ∈ maximalElements (CompressedVertex M),
        (L₀ u v).coeff 0) = 1 ∧
    Multiset.count 1 (maxChainCardMultiset (Fin 1)) = 1 := by
  dsimp only
  have hmc : maxChainCardMultiset (Fin 1) = {1} := by
    rw [maxChainCardMultiset_of_linearOrder, Fintype.card_fin]
  have hM : (Finset.univ : Finset (Fin 1)) ∈ maximalChains (Fin 1) := by
    rw [maximalChains_eq_singleton_univ]
    exact Finset.mem_singleton_self _
  have hMcard : (Finset.univ : Finset (Fin 1)).card = (maxChainCardMultiset (Fin 1)).sup := by
    simp [hmc]
  have hPcard :
      Fintype.card (Fin 1) ≤
        (maxChainCardMultiset (Fin 1)).sup + (maxChainCardMultiset (Fin 1)).card - 1 := by
    simp [hmc]
  refine ⟨⟨hM, hMcard, hPcard⟩, ?_, ?_, by simp [hmc]⟩
  · refine Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun v _ ↦ ?_
    simp_rw [Matrix.sum_apply, coeff_finset_sum]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    exact compressedPolyAdjMatrix_pow_apply_coeff_eq_zero_of_lt _ (Finset.mem_Icc.mp hk).1 u v
  · rw [sum_minimalElements_maximalElements_validationPolyZero_coeff hM hMcard hPcard 0]
    simp [hmc]

/-- Non-degenerate `n = 2` boundary witness on `P = TrivialUpperPoset {1, 2}`:
`Fintype.card P = 3`, `S = maxChainCardMultiset P = {1, 2}` (`n = 2`, `m = 2`, `1 ∈ S`), and
`Fintype.card P ≤ m + n - 1`. With `L` starting at `k = 1`, the `l = 0` coefficient sum equals
`0`, whereas `L₀` (starting at `k = 0`) and `Multiset.count 1 (maxChainCardMultiset P)` both
equal `1`. -/
theorem trivialUpperPoset_one_two_validationPoly_coeff_zero :
    let S : Multiset ℕ := {1, 2}
    let P := TrivialUpperPoset S
    let n := (maxChainCardMultiset P).card
    Fintype.card P = 3 ∧
      n = 2 ∧
      maxChainCardMultiset P = S ∧
      Fintype.card P ≤ (maxChainCardMultiset P).sup + n - 1 ∧
      Multiset.count 1 (maxChainCardMultiset P) = 1 ∧
      ∃ M ∈ maximalChains P, M.card = (maxChainCardMultiset P).sup ∧
        (∑ u ∈ minimalElements (CompressedVertex M),
          ∑ v ∈ maximalElements (CompressedVertex M),
            ((∑ k ∈ Finset.Icc 1 (3 * n - 1), (compressedPolyAdjMatrix M) ^ k) u v).coeff 0) =
          0 ∧
        (∑ u ∈ minimalElements (CompressedVertex M),
          ∑ v ∈ maximalElements (CompressedVertex M),
            ((∑ k ∈ Finset.Iic (3 * n - 1), (compressedPolyAdjMatrix M) ^ k) u v).coeff 0) =
          1 := by
  dsimp only
  let S : Multiset ℕ := {1, 2}
  have hS : S ≠ 0 := by decide
  have hpos : ∀ x ∈ S, 0 < x := by decide
  have hmc : maxChainCardMultiset (TrivialUpperPoset S) = S :=
    maxChainCardMultiset_trivialUpperPoset hS hpos
  have hcardP : Fintype.card (TrivialUpperPoset S) = 3 := by
    rw [card_trivialUpperPoset hS]
    decide
  have hsup : S.sup = 2 := by
    change ({1, 2} : Multiset ℕ).sup = 2
    simp
  have hcardS : S.card = 2 := by decide
  have hPcard :
      Fintype.card (TrivialUpperPoset S) ≤
        (maxChainCardMultiset (TrivialUpperPoset S)).sup +
          (maxChainCardMultiset (TrivialUpperPoset S)).card - 1 := by
    rw [hcardP, hmc, hsup, hcardS]
  have hcount : Multiset.count 1 (maxChainCardMultiset (TrivialUpperPoset S)) = 1 := by
    rw [hmc]
    decide
  refine ⟨hcardP, by rw [hmc, hcardS], hmc, hPcard, hcount, ?_⟩
  obtain ⟨M, hM, hMcard⟩ := exists_mem_maximalChains_card_eq_sup (P := TrivialUpperPoset S)
  let _ : Nonempty (TrivialUpperPoset S) := ⟨TrivialUpperPoset.inl ⟨0, by rw [hsup]; decide⟩⟩
  refine ⟨M, hM, hMcard, ?_, ?_⟩
  · refine Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun v _ ↦ ?_
    simp_rw [Matrix.sum_apply, coeff_finset_sum]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    exact compressedPolyAdjMatrix_pow_apply_coeff_eq_zero_of_lt _ (Finset.mem_Icc.mp hk).1 u v
  · rw [sum_minimalElements_maximalElements_validationPolyZero_coeff hM hMcard hPcard 0,
      zero_add, hcount]

private lemma trivialUpperPoset_cases {S : Multiset ℕ} (x : TrivialUpperPoset S) :
    (∃ i, x = TrivialUpperPoset.inl i) ∨ (∃ p, x = TrivialUpperPoset.inr p) := by
  rcases (TrivialUpperPoset.equiv S).symm.surjective x with ⟨i | p, rfl⟩
  · exact .inl ⟨i, TrivialUpperPoset.equiv_symm_inl i⟩
  · exact .inr ⟨p, TrivialUpperPoset.equiv_symm_inr p⟩

private lemma trivialUpper_inl_lt_inl_iff {S : Multiset ℕ} {i₁ i₂ : Fin S.sup} :
    TrivialUpperPoset.inl i₁ < TrivialUpperPoset.inl i₂ ↔ i₁ < i₂ := by
  rw [lt_iff_le_not_ge, lt_iff_le_not_ge, TrivialUpperPoset.inl_le_inl_iff,
    TrivialUpperPoset.inl_le_inl_iff]

private lemma trivialUpper_inl_lt_inr_iff {S : Multiset ℕ} {i : Fin S.sup}
    {p : Σ j : {j : ℕ // j ∈ S.erase S.sup}, Fin (Multiset.count j.1 (S.erase S.sup))} :
    TrivialUpperPoset.inl i < TrivialUpperPoset.inr p ↔ i.1 + 1 < p.1.1 := by
  rw [lt_iff_le_not_ge, TrivialUpperPoset.inl_le_inr_iff]
  simp [TrivialUpperPoset.not_inr_le_inl]

private lemma mem_compressedVertex_left {P : Type*} [PartialOrder P] [Fintype P]
    {M : Finset P} {u : P} (hu : u ∈ compressedSpine M) :
    u ∈ (let _ := Classical.decEq P; compressedSpine M ∪ (Finset.univ \ M)) := by
  classical
  exact Finset.mem_union_left _ hu

private lemma mem_compressedVertex_right {P : Type*} [PartialOrder P] [Fintype P]
    {M : Finset P} {u : P} (hu : u ∉ M) :
    u ∈ (let _ := Classical.decEq P; compressedSpine M ∪ (Finset.univ \ M)) := by
  classical
  exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hu⟩)

private lemma trivialUpperPoset_three_three_overcounts_aux
    (S : Multiset ℕ) (hS_eq : S = {3, 3})
    (M : Finset (TrivialUpperPoset S))
    (hM_eq : M = Finset.univ.map ⟨TrivialUpperPoset.inl, TrivialUpperPoset.inl_injective⟩)
    (n : ℕ) (hn_eq : n = (maxChainCardMultiset (TrivialUpperPoset S)).card)
    (L_raw : Matrix (CompressedVertex M) (CompressedVertex M) (Polynomial ℕ))
    (hLraw_eq : L_raw = ∑ k ∈ Finset.Icc 1 (3 * n - 1), (rawCompressedPolyAdjMatrix M) ^ k)
    (L : Matrix (CompressedVertex M) (CompressedVertex M) (Polynomial ℕ))
    (hL_eq : L = ∑ k ∈ Finset.Icc 1 (3 * n - 1), (compressedPolyAdjMatrix M) ^ k) :
    Fintype.card (TrivialUpperPoset S) = 4 ∧
      M ∈ maximalChains (TrivialUpperPoset S) ∧
      M.card = (maxChainCardMultiset (TrivialUpperPoset S)).sup ∧
      Fintype.card (TrivialUpperPoset S) ≤
        (maxChainCardMultiset (TrivialUpperPoset S)).sup + n - 1 ∧
      1 ∉ maxChainCardMultiset (TrivialUpperPoset S) ∧
      Multiset.count 3 (maxChainCardMultiset (TrivialUpperPoset S)) = 2 ∧
      3 ≤ (∑ u ∈ minimalElements (CompressedVertex M),
        ∑ v ∈ maximalElements (CompressedVertex M), (L_raw u v).coeff 2) ∧
      (∑ u ∈ minimalElements (CompressedVertex M),
        ∑ v ∈ maximalElements (CompressedVertex M), (L u v).coeff 2) = 2 := by
  have hS : S ≠ 0 := by rw [hS_eq]; decide
  have hpos : ∀ x ∈ S, 0 < x := by rw [hS_eq]; decide
  have hmc : maxChainCardMultiset (TrivialUpperPoset S) = S :=
    maxChainCardMultiset_trivialUpperPoset hS hpos
  have hcardP : Fintype.card (TrivialUpperPoset S) = 4 := by
    rw [card_trivialUpperPoset hS, hS_eq]
    decide
  have hsup : S.sup = 3 := by
    rw [hS_eq]
    simp
  have hcardS : S.card = 2 := by rw [hS_eq]; decide
  have h_eq3 : ∀ x ∈ S, x = 3 := by rw [hS_eq]; simp
  have hn : (maxChainCardMultiset (TrivialUpperPoset S)).card = 2 := by rw [hmc, hcardS]
  have hn2 : n = 2 := hn_eq.trans hn
  have hPcard :
      Fintype.card (TrivialUpperPoset S) ≤
        (maxChainCardMultiset (TrivialUpperPoset S)).sup + n - 1 := by
    rw [hcardP, hmc, hsup, hn2]
  have hPcard' :
      Fintype.card (TrivialUpperPoset S) ≤
        (maxChainCardMultiset (TrivialUpperPoset S)).sup +
          (maxChainCardMultiset (TrivialUpperPoset S)).card - 1 := by
    rw [hcardP, hmc, hsup, hcardS]
  have h1 : 1 ∉ maxChainCardMultiset (TrivialUpperPoset S) := by
    rw [hmc, hS_eq]
    decide
  have hcount : Multiset.count 3 (maxChainCardMultiset (TrivialUpperPoset S)) = 2 := by
    rw [hmc, hS_eq]
    decide
  have hMcard : M.card = (maxChainCardMultiset (TrivialUpperPoset S)).sup := by
    rw [hM_eq, Finset.card_map, Finset.card_univ, Fintype.card_fin, hmc]
  have hM : M ∈ maximalChains (TrivialUpperPoset S) := by
    rw [mem_maximalChains_iff]
    refine ⟨fun x hx y hy _ ↦ ?_, fun C hC hMC ↦ Set.Subset.antisymm hMC fun x hx ↦ ?_⟩
    · rw [hM_eq] at hx hy
      simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe, Finset.mem_univ, true_and,
        Function.Embedding.coeFn_mk] at hx hy
      rcases hx with ⟨i, rfl⟩
      rcases hy with ⟨j, rfl⟩
      exact (le_total i j).imp TrivialUpperPoset.inl_le_inl_iff.mpr
        TrivialUpperPoset.inl_le_inl_iff.mpr
    · rcases trivialUpperPoset_cases x with ⟨i, rfl⟩ | ⟨p, rfl⟩
      · rw [hM_eq]
        exact Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩)
      · exfalso
        have hp3 : p.1.1 = 3 := h_eq3 _ (Multiset.mem_of_mem_erase p.1.2)
        let imax : Fin S.sup := ⟨2, by rw [hsup]; decide⟩
        have himax : TrivialUpperPoset.inl imax ∈ C := by
          refine hMC ?_
          rw [hM_eq]
          exact Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨imax, Finset.mem_univ _, rfl⟩)
        rcases hC himax hx TrivialUpperPoset.inl_ne_inr with hle | hge
        · rw [TrivialUpperPoset.inl_le_inr_iff] at hle
          dsimp only [imax] at hle
          omega
        · exact TrivialUpperPoset.not_inr_le_inl hge
  let i₀ : Fin S.sup := ⟨0, by rw [hsup]; decide⟩
  let i₁ : Fin S.sup := ⟨1, by rw [hsup]; decide⟩
  let i₂ : Fin S.sup := ⟨2, by rw [hsup]; decide⟩
  let x₀ : TrivialUpperPoset S := TrivialUpperPoset.inl i₀
  let x₁ : TrivialUpperPoset S := TrivialUpperPoset.inl i₁
  let x₂ : TrivialUpperPoset S := TrivialUpperPoset.inl i₂
  have h3_mem : 3 ∈ S.erase S.sup := by
    rw [hsup, hS_eq]
    decide
  have hcnt3 : Multiset.count 3 (S.erase S.sup) = 1 := by
    rw [hsup, hS_eq]
    decide
  let p₀ : Σ j : {j : ℕ // j ∈ S.erase S.sup}, Fin (Multiset.count j.1 (S.erase S.sup)) :=
    ⟨⟨3, h3_mem⟩, ⟨0, by rw [hcnt3]; decide⟩⟩
  let s : TrivialUpperPoset S := TrivialUpperPoset.inr p₀
  let _ : Nonempty (TrivialUpperPoset S) := ⟨x₀⟩
  have hx₀_le : ∀ z : TrivialUpperPoset S, x₀ ≤ z := by
    intro z
    rcases trivialUpperPoset_cases z with ⟨i, rfl⟩ | ⟨q, rfl⟩
    · exact TrivialUpperPoset.inl_le_inl_iff.mpr (Nat.zero_le i.1)
    · have hq3 : q.1.1 = 3 := h_eq3 _ (Multiset.mem_of_mem_erase q.1.2)
      rw [TrivialUpperPoset.inl_le_inr_iff]
      dsimp only [i₀]
      omega
  have hx₀M : x₀ ∈ M := by rw [hM_eq]; exact Finset.mem_map.mpr ⟨i₀, Finset.mem_univ _, rfl⟩
  have hx₁M : x₁ ∈ M := by rw [hM_eq]; exact Finset.mem_map.mpr ⟨i₁, Finset.mem_univ _, rfl⟩
  have hx₂M : x₂ ∈ M := by rw [hM_eq]; exact Finset.mem_map.mpr ⟨i₂, Finset.mem_univ _, rfl⟩
  have hs_notM : s ∉ M := by
    rw [hM_eq]
    simp only [Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk, true_and, s]
    rintro ⟨i, hi⟩
    exact TrivialUpperPoset.inl_ne_inr hi
  have hx₀x₁ : x₀ ⋖ x₁ := by
    refine ⟨trivialUpper_inl_lt_inl_iff.mpr (Fin.lt_def.mpr (by dsimp only [i₀, i₁]; omega)),
      fun z hz1 hz2 ↦ ?_⟩
    rcases trivialUpperPoset_cases z with ⟨i, rfl⟩ | ⟨q, rfl⟩
    · rw [trivialUpper_inl_lt_inl_iff] at hz1 hz2
      have h1 : (0 : ℕ) < i.1 := hz1
      have h2 : i.1 < 1 := hz2
      omega
    · exact TrivialUpperPoset.not_inr_le_inl hz2.le
  have hx₁x₂ : x₁ ⋖ x₂ := by
    refine ⟨trivialUpper_inl_lt_inl_iff.mpr (Fin.lt_def.mpr (by dsimp only [i₁, i₂]; omega)),
      fun z hz1 hz2 ↦ ?_⟩
    rcases trivialUpperPoset_cases z with ⟨i, rfl⟩ | ⟨q, rfl⟩
    · rw [trivialUpper_inl_lt_inl_iff] at hz1 hz2
      have h1 : (1 : ℕ) < i.1 := hz1
      have h2 : i.1 < 2 := hz2
      omega
    · exact TrivialUpperPoset.not_inr_le_inl hz2.le
  have hx₁s : x₁ ⋖ s := by
    refine ⟨trivialUpper_inl_lt_inr_iff.mpr (by dsimp only [i₁, p₀]; omega), fun z hz1 hz2 ↦ ?_⟩
    rcases trivialUpperPoset_cases z with ⟨i, rfl⟩ | ⟨q, rfl⟩
    · rw [trivialUpper_inl_lt_inl_iff] at hz1
      have h1 : (1 : ℕ) < i.1 := hz1
      have h2 : i.1 + 1 < 3 := TrivialUpperPoset.inl_le_inr_iff.mp hz2.le
      omega
    · exact hz2.ne (congrArg TrivialUpperPoset.inr (TrivialUpperPoset.inr_le_inr_iff.mp hz2.le))
  have hx₀_sp : x₀ ∈ compressedSpine M :=
    mem_compressedSpine_iff.mpr ⟨hx₀M, .inl ⟨hx₀M, fun z _ ↦ hx₀_le z⟩⟩
  have hx₂_sp : x₂ ∈ compressedSpine M := by
    refine mem_compressedSpine_iff.mpr ⟨hx₂M, .inr (.inl ⟨hx₂M, fun z hzM ↦ ?_⟩)⟩
    rw [hM_eq] at hzM
    simp only [Finset.mem_coe, Finset.mem_map, Finset.mem_univ,
      Function.Embedding.coeFn_mk, true_and] at hzM
    rcases hzM with ⟨i, rfl⟩
    exact TrivialUpperPoset.inl_le_inl_iff.mpr
      (show i.1 ≤ 2 by have := Nat.lt_of_lt_of_eq i.isLt hsup; omega)
  have hs_sdiff : s ∈ (let _ := Classical.decEq (TrivialUpperPoset S); Finset.univ \ M) :=
    (@Finset.mem_sdiff (TrivialUpperPoset S) (Classical.decEq (TrivialUpperPoset S))
      Finset.univ M s).mpr ⟨Finset.mem_univ _, hs_notM⟩
  have hx₀P' := mem_compressedVertex_left hx₀_sp
  have hx₁P' := mem_compressedVertex_left (mem_compressedSpine_iff.mpr
    ⟨hx₁M, .inr (.inr ⟨s, hs_sdiff, .inr hx₁s⟩)⟩)
  have hx₂P' := mem_compressedVertex_left hx₂_sp
  have hsP' := mem_compressedVertex_right hs_notM
  let u₀ : CompressedVertex M := ⟨x₀, hx₀P'⟩
  let u₁ : CompressedVertex M := ⟨x₁, hx₁P'⟩
  let v₂ : CompressedVertex M := ⟨x₂, hx₂P'⟩
  let vs : CompressedVertex M := ⟨s, hsP'⟩
  have hu₀_min : u₀ ∈ minimalElements (CompressedVertex M) := by
    rw [mem_minimalElements_iff, minimal_compressedVertex_iff hM]
    exact ⟨trivial, fun z _ _ ↦ hx₀_le z⟩
  have hv₂_max : v₂ ∈ maximalElements (CompressedVertex M) := by
    rw [mem_maximalElements_iff, maximal_compressedVertex_iff hM]
    refine ⟨trivial, fun z _ hz ↦ ?_⟩
    rcases trivialUpperPoset_cases z with ⟨i, rfl⟩ | ⟨q, rfl⟩
    · exact TrivialUpperPoset.inl_le_inl_iff.mpr
        (show i.1 ≤ 2 by have := Nat.lt_of_lt_of_eq i.isLt hsup; omega)
    · exfalso
      have hq3 : q.1.1 = 3 := h_eq3 _ (Multiset.mem_of_mem_erase q.1.2)
      rw [TrivialUpperPoset.inl_le_inr_iff] at hz
      dsimp only [i₂] at hz
      omega
  have hvs_max : vs ∈ maximalElements (CompressedVertex M) := by
    rw [mem_maximalElements_iff, maximal_compressedVertex_iff hM]
    refine ⟨trivial, fun z _ hz ↦ ?_⟩
    rcases trivialUpperPoset_cases z with ⟨i, rfl⟩ | ⟨q, rfl⟩
    · exact (TrivialUpperPoset.not_inr_le_inl hz).elim
    · rw [TrivialUpperPoset.inr_le_inr_iff] at hz
      subst hz
      exact le_rfl
  have hne_v : v₂ ≠ vs := fun h ↦
    TrivialUpperPoset.inl_ne_inr (congrArg Subtype.val h)
  have hx₀x₂_lt : x₀ < x₂ := hx₀x₁.lt.trans hx₁x₂.lt
  have hx₀x₂_ncov : ¬ x₀ ⋖ x₂ := fun h ↦ h.2 hx₀x₁.lt hx₁x₂.lt
  have hw_02 : compressedEdgeWeight M x₀ x₂ = 2 := by
    rw [compressedEdgeWeight_of_not_covBy M hx₀_sp hx₂_sp hx₀x₂_lt hx₀x₂_ncov]
    have hi_mid : ∀ i : Fin S.sup, (0 : ℕ) < i.1 → i.1 < 2 → i = i₁ := fun i h1 h2 ↦
      Fin.ext (show i.1 = i₁.1 by dsimp only [i₁]; omega)
    have hfilt :
        (let _ := Classical.propDecidable; M.filter fun z ↦ x₀ < z ∧ z < x₂) = {x₁} := by
      let _ := Classical.propDecidable
      ext z
      rw [hM_eq]
      simp only [Finset.mem_filter, Finset.mem_singleton, Finset.mem_map, Finset.mem_univ,
        Function.Embedding.coeFn_mk, true_and]
      constructor
      · rintro ⟨⟨i, rfl⟩, h1, h2⟩
        rw [trivialUpper_inl_lt_inl_iff] at h1 h2
        rw [hi_mid i h1 h2]
      · rintro rfl
        exact ⟨⟨i₁, rfl⟩, hx₀x₁.lt, hx₁x₂.lt⟩
    rw [hfilt, Finset.card_singleton]
  have hadj_02 : (compressedDigraph M).Adj u₀ v₂ := by
    rw [compressedDigraph_adj, hw_02]
    decide
  have hadj_01 : (compressedDigraph M).Adj u₀ u₁ := by
    rw [compressedDigraph_adj, compressedEdgeWeight_of_covBy M hx₀x₁]
    decide
  have hadj_12 : (compressedDigraph M).Adj u₁ v₂ := by
    rw [compressedDigraph_adj, compressedEdgeWeight_of_covBy M hx₁x₂]
    decide
  have hadj_1s : (compressedDigraph M).Adj u₁ vs := by
    rw [compressedDigraph_adj, compressedEdgeWeight_of_covBy M hx₁s]
    decide
  let A := rawCompressedPolyAdjMatrix M
  have hA_02 : A u₀ v₂ = Polynomial.monomial 2 1 :=
    (rawCompressedPolyAdjMatrix_apply_of_adj hadj_02).trans (by rw [hw_02])
  have hA_01 : A u₀ u₁ = Polynomial.monomial 1 1 :=
    (rawCompressedPolyAdjMatrix_apply_of_adj hadj_01).trans
      (by rw [compressedEdgeWeight_of_covBy M hx₀x₁])
  have hA_12 : A u₁ v₂ = Polynomial.monomial 1 1 :=
    (rawCompressedPolyAdjMatrix_apply_of_adj hadj_12).trans
      (by rw [compressedEdgeWeight_of_covBy M hx₁x₂])
  have hA_1s : A u₁ vs = Polynomial.monomial 1 1 :=
    (rawCompressedPolyAdjMatrix_apply_of_adj hadj_1s).trans
      (by rw [compressedEdgeWeight_of_covBy M hx₁s])
  have h1_02 : ((A ^ 1) u₀ v₂).coeff 2 = 1 := by
    rw [pow_one, hA_02, Polynomial.coeff_monomial]
    simp
  have h2_02 : 1 ≤ ((A ^ 2) u₀ v₂).coeff 2 := by
    rw [pow_two, Matrix.mul_apply, coeff_finset_sum]
    have hterm : ((A u₀ u₁ * A u₁ v₂).coeff 2) = 1 := by
      rw [hA_01, hA_12, Polynomial.monomial_mul_monomial, mul_one, Polynomial.coeff_monomial]
      simp
    calc
      1 = (A u₀ u₁ * A u₁ v₂).coeff 2 := hterm.symm
      _ ≤ ∑ w : CompressedVertex M, (A u₀ w * A w v₂).coeff 2 :=
        Finset.single_le_sum (f := fun w ↦ (A u₀ w * A w v₂).coeff 2)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ u₁)
  have h2_1s : 1 ≤ ((A ^ 2) u₀ vs).coeff 2 := by
    rw [pow_two, Matrix.mul_apply, coeff_finset_sum]
    have hterm : ((A u₀ u₁ * A u₁ vs).coeff 2) = 1 := by
      rw [hA_01, hA_1s, Polynomial.monomial_mul_monomial, mul_one, Polynomial.coeff_monomial]
      simp
    calc
      1 = (A u₀ u₁ * A u₁ vs).coeff 2 := hterm.symm
      _ ≤ ∑ w : CompressedVertex M, (A u₀ w * A w vs).coeff 2 :=
        Finset.single_le_sum (f := fun w ↦ (A u₀ w * A w vs).coeff 2)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ u₁)
  have hLraw_02 : 2 ≤ (L_raw u₀ v₂).coeff 2 := by
    rw [hLraw_eq, Matrix.sum_apply, coeff_finset_sum]
    have h1mem : 1 ∈ Finset.Icc 1 (3 * n - 1) := by rw [hn2]; decide
    have h2mem : 2 ∈ Finset.Icc 1 (3 * n - 1) := by rw [hn2]; decide
    have hsub : {1, 2} ⊆ Finset.Icc 1 (3 * n - 1) := by
      intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl
      · exact h1mem
      · exact h2mem
    have hsum := Finset.sum_le_sum_of_subset_of_nonneg
      (f := fun k ↦ ((A ^ k) u₀ v₂).coeff 2) hsub (fun _ _ _ ↦ Nat.zero_le _)
    rw [Finset.sum_pair (by decide), h1_02] at hsum
    dsimp only [A] at h2_02 hsum
    omega
  have hLraw_0s : 1 ≤ (L_raw u₀ vs).coeff 2 := by
    rw [hLraw_eq, Matrix.sum_apply, coeff_finset_sum]
    have h2mem : 2 ∈ Finset.Icc 1 (3 * n - 1) := by rw [hn2]; decide
    exact h2_1s.trans (Finset.single_le_sum
      (f := fun k ↦ ((A ^ k) u₀ vs).coeff 2) (fun _ _ ↦ Nat.zero_le _) h2mem)
  have hsum_raw :
      3 ≤ ∑ u ∈ minimalElements (CompressedVertex M),
        ∑ v ∈ maximalElements (CompressedVertex M), (L_raw u v).coeff 2 := by
    have hinner_ge :
        3 ≤ ∑ v ∈ maximalElements (CompressedVertex M), (L_raw u₀ v).coeff 2 := by
      have hsub : {v₂, vs} ⊆ maximalElements (CompressedVertex M) := by
        intro v hv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl
        · exact hv₂_max
        · exact hvs_max
      have hsum := Finset.sum_le_sum_of_subset_of_nonneg
        (f := fun v ↦ (L_raw u₀ v).coeff 2) hsub (fun _ _ _ ↦ Nat.zero_le _)
      rw [Finset.sum_pair hne_v] at hsum
      omega
    exact hinner_ge.trans (Finset.single_le_sum
      (f := fun u ↦ ∑ v ∈ maximalElements (CompressedVertex M), (L_raw u v).coeff 2)
      (fun _ _ ↦ Nat.zero_le _) hu₀_min)
  refine ⟨hcardP, hM, hMcard, hPcard, h1, hcount, hsum_raw, ?_⟩
  rw [hL_eq, hn_eq, sum_minimalElements_maximalElements_validationPoly_coeff_of_pos
    hM hMcard hPcard' (by decide), hcount]

/-- Non-degenerate counterexample showing why non-consecutive `compressedSpine M` shortcut arcs
must be excluded: on `P = TrivialUpperPoset {3, 3}` (`|P| = 4`, `n = 2`, `m = 3`, `1 ∉ S`),
with spine `M = {x₀, x₁, x₂}`, the un-repaired literal matrix `rawCompressedPolyAdjMatrix M` of
`compressedDigraph M` produces `X ^ 2` coefficient sum `≥ 3` (counting both `x₀ → x₁ → x₂` and
the shortcut `x₀ → x₂`, plus `x₀ → x₁ → s`), whereas `Multiset.count 3 S = 2` and the repaired
`compressedPolyAdjMatrix M` gives `2`. -/
theorem trivialUpperPoset_three_three_rawCompressedPolyAdjMatrix_overcounts :
    let S : Multiset ℕ := {3, 3}
    let P := TrivialUpperPoset S
    let M : Finset P := Finset.univ.map ⟨TrivialUpperPoset.inl, TrivialUpperPoset.inl_injective⟩
    let n := (maxChainCardMultiset P).card
    let L_raw := ∑ k ∈ Finset.Icc 1 (3 * n - 1), (rawCompressedPolyAdjMatrix M) ^ k
    let L := ∑ k ∈ Finset.Icc 1 (3 * n - 1), (compressedPolyAdjMatrix M) ^ k
    Fintype.card P = 4 ∧
      M ∈ maximalChains P ∧
      M.card = (maxChainCardMultiset P).sup ∧
      Fintype.card P ≤ (maxChainCardMultiset P).sup + n - 1 ∧
      1 ∉ maxChainCardMultiset P ∧
      Multiset.count 3 (maxChainCardMultiset P) = 2 ∧
      3 ≤ (∑ u ∈ minimalElements (CompressedVertex M),
        ∑ v ∈ maximalElements (CompressedVertex M), (L_raw u v).coeff 2) ∧
      (∑ u ∈ minimalElements (CompressedVertex M),
        ∑ v ∈ maximalElements (CompressedVertex M), (L u v).coeff 2) = 2 := by
  dsimp only
  exact trivialUpperPoset_three_three_overcounts_aux {3, 3} rfl _ rfl _ rfl _ rfl _ rfl

end ValidationErrata

end Papers.arxiv_2305_17541
