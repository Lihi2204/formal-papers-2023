module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mahdi Ebrahimi, "A hook formula for
   eigenvalues of k-point fixing graph", arXiv:2302.00929 (v1), https://arxiv.org/abs/2302.00929v1.
   Original paper copyright (c) 2023 Mahdi Ebrahimi, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode, Section 5). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author or copyright holder is implied. See README.md.
-/

public import PaperLib.Combinatorics.Young.CorePartition
public import PaperLib.Combinatorics.Young.SkewExcited
public import PaperLib.Combinatorics.Young.SkewHookLength
public import TauCeti.Combinatorics.Young.HookLength.Basic
public import TauCeti.Combinatorics.Young.StandardTableau.Skew

/-!
# Bridge to Canonical Skew Excited Diagrams and Naruse's Hook-Length Formula

This module bridges `TauCeti.SkewStandardYoungTableau` and `YoungDiagram.excitedDiagrams`
(`PaperLib.Combinatorics.Young.SkewExcited` and `PaperLib.Combinatorics.Young.SkewHookLength`)
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), inside
`namespace Papers.arxiv_2302_00929`.

## Main declarations

- `skewStandardYoungTableauEquivSkewSYT`: equivalence between
  `TauCeti.SkewStandardYoungTableau μ lam` and `YoungDiagram.SkewSYT μ lam` when `μ ≤ lam`.
- `excitedDiagrams_of_not_le`: vanishing of `YoungDiagram.excitedDiagrams μ lam` when `¬ μ ≤ lam`.
- `card_skewStandardYoungTableau_eq_naruse_div`: quotient form of Naruse's skew hook-length
  formula over any characteristic-zero field `K`, proved directly from
  `YoungDiagram.linearExtensionCount_skewCell_mul_prod_hookLength` under standard Lean axioms.
- `excitedDiagrams_eq_singleton_of_notMem_one_one`: hook-shape singleton characterization of
  `YoungDiagram.excitedDiagrams μ lam` when `(1, 1) ∉ lam`.
- `excitedDiagrams_horizontal_one`, `excitedDiagrams_horizontal_two`,
  `sum_prod_excitedDiagrams_horizontal_two`: explicit characterizations of excited diagrams for
  one-row shapes `(1)` and `(2)`.
-/

public section

namespace Papers.arxiv_2302_00929

open PaperLib TauCeti
open scoped BigOperators Nat

/-! ### 1. Equivalence with `YoungDiagram.SkewSYT` and Naruse's Formula -/

section SkewSYTAndNaruse

private theorem skewCell_lt_of_row {μ lam : YoungDiagram}
    (a b : YoungDiagram.SkewCell μ lam) (hi : a.1.1 = b.1.1) (hj : a.1.2 < b.1.2) : a < b := by
  rw [← Subtype.coe_lt_coe, Prod.lt_iff]
  exact Or.inr ⟨le_of_eq hi, hj⟩

private theorem skewCell_lt_of_col {μ lam : YoungDiagram}
    (a b : YoungDiagram.SkewCell μ lam) (hj : a.1.2 = b.1.2) (hi : a.1.1 < b.1.1) : a < b := by
  rw [← Subtype.coe_lt_coe, Prod.lt_iff]
  exact Or.inl ⟨hi, le_of_eq hj⟩

/-- Canonical equivalence between `TauCeti.SkewStandardYoungTableau μ lam` and
`YoungDiagram.SkewSYT μ lam` whenever `μ ≤ lam`. -/
def skewStandardYoungTableauEquivSkewSYT {μ lam : YoungDiagram} (h : μ ≤ lam) :
    SkewStandardYoungTableau μ lam ≃ YoungDiagram.SkewSYT μ lam where
  toFun T :=
    { toEquiv := T.labeling.trans (finCongr (YoungDiagram.card_skewCell_eq_sub h).symm)
      strictMono := by
        intro a b hab
        rw [← Subtype.coe_lt_coe, Prod.lt_iff] at hab
        change (T.labeling a).val < (T.labeling b).val
        have hoff : a.1.1 < b.1.1 → a.1.2 < b.1.2 → (T.labeling a).val < (T.labeling b).val :=
          fun h1lt h2lt ↦ by
            have hb_lam : b.1 ∈ lam := (YoungDiagram.mem_cells _).mp (Finset.mem_sdiff.mp b.2).1
            have ha_not_mu : a.1 ∉ μ := fun hm ↦
              (Finset.mem_sdiff.mp a.2).2 ((YoungDiagram.mem_cells _).mpr hm)
            have hc_lam : (a.1.1, b.1.2) ∈ lam :=
              lam.up_left_mem (le_of_lt h1lt) le_rfl hb_lam
            have hc_not_mu : (a.1.1, b.1.2) ∉ μ := fun hm ↦
              ha_not_mu (μ.up_left_mem le_rfl (le_of_lt h2lt) hm)
            let c : YoungDiagram.SkewCell μ lam :=
              ⟨(a.1.1, b.1.2), Finset.mem_sdiff.mpr ⟨hc_lam, hc_not_mu⟩⟩
            exact lt_trans (T.row_strict' a c rfl h2lt) (T.col_strict' c b rfl h1lt)
        rcases hab with ⟨h1lt, h2le⟩ | ⟨h1le, h2lt⟩
        · rcases eq_or_lt_of_le h2le with h2eq | h2lt
          · exact T.col_strict' a b h2eq h1lt
          · exact hoff h1lt h2lt
        · rcases eq_or_lt_of_le h1le with h1eq | h1lt
          · exact T.row_strict' a b h1eq h2lt
          · exact hoff h1lt h2lt }
  invFun S :=
    { le := h
      labeling := S.toEquiv.trans (finCongr (YoungDiagram.card_skewCell_eq_sub h))
      row_strict' := fun a b hi hj ↦ S.strictMono (skewCell_lt_of_row a b hi hj)
      col_strict' := fun a b hj hi ↦ S.strictMono (skewCell_lt_of_col a b hj hi) }
  left_inv T := by
    ext
    rfl
  right_inv S := by
    ext
    rfl

private theorem subset_of_reflTransGen_excitedStep {lam : YoungDiagram} {A B : Finset (ℕ × ℕ)}
    (hreach : Relation.ReflTransGen (YoungDiagram.ExcitedStep lam) A B) (hB : B ⊆ lam.cells) :
    A ⊆ lam.cells := by
  induction hreach using Relation.ReflTransGen.head_induction_on with
  | refl => exact hB
  | head hstep _ ih =>
    obtain ⟨i, j, -, -, -, -, hmem, rfl⟩ := hstep
    intro x hx
    rcases eq_or_ne x (i, j) with rfl | hne
    · exact (YoungDiagram.mem_cells _).mpr
        (lam.up_left_mem (Nat.le_succ i) (Nat.le_succ j) hmem)
    · exact ih (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hne, hx⟩))

/-- When `¬ μ ≤ lam`, no subset of `lam.cells` is reachable from `μ.cells` by excited steps, so
`YoungDiagram.excitedDiagrams μ lam = ∅`. -/
theorem excitedDiagrams_of_not_le {μ lam : YoungDiagram} (h : ¬ μ ≤ lam) :
    YoungDiagram.excitedDiagrams μ lam = ∅ := by
  classical
  rw [Finset.eq_empty_iff_forall_notMem]
  intro D hD
  have hD' : D ∈ (let _ := Classical.decPred (YoungDiagram.IsExcitedDiagram μ lam)
      lam.cells.powerset.filter (YoungDiagram.IsExcitedDiagram μ lam)) := hD
  rw [Finset.mem_filter, Finset.mem_powerset] at hD'
  exact h (YoungDiagram.cells_subset_iff.mp
    (subset_of_reflTransGen_excitedStep hD'.2 hD'.1))

/-- **Naruse's skew hook-length formula** in numerator hook-product quotient form over any
characteristic-zero field `K`, proved under standard Lean axioms via
`YoungDiagram.linearExtensionCount_skewCell_mul_prod_hookLength`:
$$f^{\lambda / \mu} =
  (|\lambda| - |\mu|)! \frac{\sum_{D \in \mathcal{E}(\lambda / \mu)} \prod_{u \in D}
  h_\lambda(u)}{\prod_{u \in [\lambda]} h_\lambda(u)}.$$ -/
theorem card_skewStandardYoungTableau_eq_naruse_div (K : Type*) [Field K] [CharZero K]
    (μ lam : YoungDiagram) :
    (Fintype.card (SkewStandardYoungTableau μ lam) : K) =
      ((lam.card - μ.card)! : K) *
        (∑ D ∈ YoungDiagram.excitedDiagrams μ lam, ∏ u ∈ D, (lam.hookLength u : K)) /
        ∏ u ∈ lam.cells, (lam.hookLength u : K) := by
  by_cases h : μ ≤ lam
  · have hcard : Fintype.card (SkewStandardYoungTableau μ lam) =
        Order.linearExtensionCount (YoungDiagram.SkewCell μ lam) := by
      rw [Fintype.card_congr (skewStandardYoungTableauEquivSkewSYT h),
        YoungDiagram.card_skewSYT_eq_linearExtensionCount]
    have hnat := congrArg (Nat.cast (R := K))
      (YoungDiagram.linearExtensionCount_skewCell_mul_prod_hookLength h)
    rw [← hcard] at hnat
    push_cast at hnat
    have hprod_ne : (∏ u ∈ lam.cells, (lam.hookLength u : K)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun u _ ↦
        Nat.cast_ne_zero.mpr (lam.hookLength_pos (c := u)).ne'
    exact (eq_div_iff hprod_ne).mpr hnat
  · let _ : IsEmpty (SkewStandardYoungTableau μ lam) := ⟨fun T ↦ h T.le⟩
    rw [Fintype.card_eq_zero, excitedDiagrams_of_not_le h]
    simp

end SkewSYTAndNaruse

/-! ### 2. Hook-Shape and One-Row Excited Diagram Characterizations -/

section ExcitedDiagramSpecializations

/-- For any hook-shaped outer diagram `lam` (`(1, 1) ∉ lam`) and `μ ≤ lam`, `μ.cells` is the
unique excited diagram of `lam / μ`. -/
theorem excitedDiagrams_eq_singleton_of_notMem_one_one {μ lam : YoungDiagram} (hle : μ ≤ lam)
    (h11 : (1, 1) ∉ lam) : YoungDiagram.excitedDiagrams μ lam = {μ.cells} := by
  ext D
  rw [YoungDiagram.mem_excitedDiagrams_iff hle, Finset.mem_singleton]
  refine ⟨fun hreach ↦ ?_, fun hD ↦ hD ▸ .refl⟩
  induction hreach with
  | refl => rfl
  | @tail b c _ hstep _ =>
    obtain ⟨i, j, -, -, -, -, hmem, -⟩ := hstep
    exact absurd (lam.up_left_mem (Nat.succ_le_succ (Nat.zero_le i))
      (Nat.succ_le_succ (Nat.zero_le j)) hmem) h11

/-- For a one-cell inner shape `(1) = horizontal 1`, the excited diagrams of `lam / (1)` are
precisely the diagonal singletons `{(i, i)}` with `(i, i) ∈ lam`. -/
theorem excitedDiagrams_horizontal_one (lam : YoungDiagram) :
    YoungDiagram.excitedDiagrams (YoungDiagram.horizontal 1) lam =
      ((Finset.range (lam.colLen 0)).filter fun i ↦ (i, i) ∈ lam).image
        (fun i ↦ ({(i, i)} : Finset (ℕ × ℕ))) := by
  ext D
  rw [Finset.mem_image]
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hle : YoungDiagram.horizontal 1 ≤ lam := by
      by_contra hnot
      rw [excitedDiagrams_of_not_le hnot] at h
      exact Finset.notMem_empty D h
    have hreach := (YoungDiagram.mem_excitedDiagrams_iff hle).mp h
    clear h
    have hmem00 : (0, 0) ∈ lam := hle (YoungDiagram.mem_horizontal.mpr ⟨rfl, Nat.zero_lt_one⟩)
    have hdiag : ∃ i, (i, i) ∈ lam ∧ D = {(i, i)} := by
      induction hreach with
      | refl =>
        refine ⟨0, hmem00, ?_⟩
        ext c
        rw [YoungDiagram.mem_cells, YoungDiagram.mem_horizontal, Finset.mem_singleton]
        exact ⟨fun ⟨h1, h2⟩ ↦ Prod.ext h1 (Nat.lt_one_iff.mp h2), fun h ↦ by simp [h]⟩
      | @tail b c _ hstep ih =>
        obtain ⟨i, himem, rfl⟩ := ih
        obtain ⟨r, s, hrs, -, -, -, hmem, rfl⟩ := hstep
        rcases Prod.mk.inj (Finset.mem_singleton.mp hrs) with ⟨hri, hsi⟩
        rw [hri, hsi] at hmem ⊢
        exact ⟨i + 1, hmem, by simp⟩
    obtain ⟨i, himem, rfl⟩ := hdiag
    refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, himem⟩, rfl⟩
    exact YoungDiagram.mem_iff_lt_colLen.mp (lam.up_left_mem le_rfl (Nat.zero_le i) himem)
  · rintro ⟨i, hi, rfl⟩
    have himem : (i, i) ∈ lam := (Finset.mem_filter.mp hi).2
    have hle : YoungDiagram.horizontal 1 ≤ lam := fun c hc ↦ by
      rcases YoungDiagram.mem_horizontal.mp hc with ⟨hc1, hc2⟩
      have hc0 : c = (0, 0) := Prod.ext hc1 (Nat.lt_one_iff.mp hc2)
      exact hc0 ▸ lam.up_left_mem (Nat.zero_le i) (Nat.zero_le i) himem
    rw [YoungDiagram.mem_excitedDiagrams_iff hle]
    have hpath : ∀ k, (k, k) ∈ lam →
        Relation.ReflTransGen (YoungDiagram.ExcitedStep lam)
          (YoungDiagram.horizontal 1).cells {(k, k)} := by
      intro k hk
      induction k with
      | zero =>
        have hcell : (YoungDiagram.horizontal 1).cells = {(0, 0)} := by
          ext c
          rw [YoungDiagram.mem_cells, YoungDiagram.mem_horizontal, Finset.mem_singleton]
          exact ⟨fun ⟨h1, h2⟩ ↦ Prod.ext h1 (Nat.lt_one_iff.mp h2), fun h ↦ by simp [h]⟩
        rw [hcell]
      | succ k ih =>
        have hkmem : (k, k) ∈ lam := lam.up_left_mem (Nat.le_succ k) (Nat.le_succ k) hk
        have hstep : YoungDiagram.ExcitedStep lam {(k, k)} {(k + 1, k + 1)} :=
          ⟨k, k, Finset.mem_singleton_self _, by simp, by simp, by simp, hk, by simp⟩
        exact .tail (ih hkmem) hstep
    exact hpath i himem

private theorem excitedDiagrams_horizontal_two_step_fwd (lam : YoungDiagram) {i j : ℕ}
    (hij : i ≤ j) (hi : (i, i) ∈ lam) (hj : (j, j + 1) ∈ lam) :
    Relation.ReflTransGen (YoungDiagram.ExcitedStep lam)
      (YoungDiagram.horizontal 2).cells {(i, i), (j, j + 1)} := by
  have hcol : ∀ k ≤ j,
      Relation.ReflTransGen (YoungDiagram.ExcitedStep lam)
        (YoungDiagram.horizontal 2).cells {(0, 0), (k, k + 1)} := by
    intro k hk
    induction k with
    | zero =>
      have hcell : (YoungDiagram.horizontal 2).cells = {(0, 0), (0, 1)} := by
        ext c
        rw [YoungDiagram.mem_cells, YoungDiagram.mem_horizontal, Finset.mem_insert,
          Finset.mem_singleton]
        refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun h ↦ by rcases h with rfl | rfl <;> simp⟩
        rcases (by omega : c.2 = 0 ∨ c.2 = 1) with h20 | h21
        · exact Or.inl (Prod.ext h1 h20)
        · exact Or.inr (Prod.ext h1 h21)
      rw [hcell]
    | succ k ih =>
      have hk1 : (k + 1, k + 2) ∈ lam := lam.up_left_mem hk (Nat.succ_le_succ hk) hj
      have hstep : YoungDiagram.ExcitedStep lam
          {(0, 0), (k, k + 1)} {(0, 0), (k + 1, k + 2)} := by
        refine ⟨k, k + 1, by simp, by simp [Prod.ext_iff], by simp [Prod.ext_iff],
          by simp [Prod.ext_iff], hk1, ?_⟩
        ext c
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_erase, Prod.ext_iff]
        aesop
      exact .tail (ih (Nat.le_of_succ_le hk)) hstep
  have hrow : ∀ t ≤ i,
      Relation.ReflTransGen (YoungDiagram.ExcitedStep lam)
        (YoungDiagram.horizontal 2).cells {(t, t), (j, j + 1)} := by
    intro t ht
    induction t with
    | zero => exact hcol j le_rfl
    | succ t ih =>
      have ht1 : (t + 1, t + 1) ∈ lam := lam.up_left_mem ht ht hi
      have htj : t < j := lt_of_lt_of_le (Nat.lt_succ_self t) (ht.trans hij)
      have hstep : YoungDiagram.ExcitedStep lam
          {(t, t), (j, j + 1)} {(t + 1, t + 1), (j, j + 1)} := by
        refine ⟨t, t, by simp, by simp [Prod.ext_iff]; omega, by simp [Prod.ext_iff]; omega,
          by simp [Prod.ext_iff]; omega, ht1, ?_⟩
        ext c
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_erase, Prod.ext_iff]
        aesop
      exact .tail (ih (Nat.le_of_succ_le ht)) hstep
  exact hrow i le_rfl

/-- For the two-cell row `(2) = horizontal 2`, the excited diagrams of `lam / (2)` are precisely
the pairs `{(i, i), (j, j + 1)}` with `i ≤ j`, `(i, i) ∈ lam`, and `(j, j + 1) ∈ lam`. -/
theorem excitedDiagrams_horizontal_two (lam : YoungDiagram) :
    YoungDiagram.excitedDiagrams (YoungDiagram.horizontal 2) lam =
      ((Finset.range (lam.colLen 0) ×ˢ Finset.range (lam.colLen 0)).filter
        fun p : ℕ × ℕ ↦ p.1 ≤ p.2 ∧ (p.1, p.1) ∈ lam ∧ (p.2, p.2 + 1) ∈ lam).image
        (fun p ↦ ({(p.1, p.1), (p.2, p.2 + 1)} : Finset (ℕ × ℕ))) := by
  ext D
  rw [Finset.mem_image]
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hle : YoungDiagram.horizontal 2 ≤ lam := by
      by_contra hnot
      rw [excitedDiagrams_of_not_le hnot] at h
      exact Finset.notMem_empty D h
    have hreach := (YoungDiagram.mem_excitedDiagrams_iff hle).mp h
    clear h
    have h00 : (0, 0) ∈ lam := hle (YoungDiagram.mem_horizontal.mpr ⟨rfl, by omega⟩)
    have h01 : (0, 1) ∈ lam := hle (YoungDiagram.mem_horizontal.mpr ⟨rfl, by omega⟩)
    have hpair : ∃ i j : ℕ,
        i ≤ j ∧ (i, i) ∈ lam ∧ (j, j + 1) ∈ lam ∧ D = {(i, i), (j, j + 1)} := by
      induction hreach with
      | refl =>
        refine ⟨0, 0, le_rfl, h00, h01, ?_⟩
        ext c
        rw [YoungDiagram.mem_cells, YoungDiagram.mem_horizontal, Finset.mem_insert,
          Finset.mem_singleton]
        refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun h ↦ by rcases h with rfl | rfl <;> simp⟩
        rcases (by omega : c.2 = 0 ∨ c.2 = 1) with h20 | h21
        · exact Or.inl (Prod.ext h1 h20)
        · exact Or.inr (Prod.ext h1 h21)
      | @tail b c _ hstep ih =>
        obtain ⟨i, j, hij, hi, hj, rfl⟩ := ih
        obtain ⟨r, s, hrs, -, hnot1, -, hmem, rfl⟩ := hstep
        rcases Finset.mem_insert.mp hrs with hrs_eq | hrs'
        · rcases Prod.mk.inj hrs_eq with ⟨hri, hsi⟩
          rw [hri, hsi] at hnot1 hmem ⊢
          have hmemj : (j, j + 1) ∈ ({(i, i), (j, j + 1)} : Finset (ℕ × ℕ)) :=
            Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
          have hne : (i, i + 1) ≠ (j, j + 1) := fun h ↦ hnot1 (h ▸ hmemj)
          have hij_lt : i < j := by
            have : i ≠ j := fun h ↦ hne (by simp [h])
            omega
          refine ⟨i + 1, j, hij_lt, hmem, hj, ?_⟩
          ext d
          simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_erase, Prod.ext_iff]
          have hne_ij : (j, j + 1) ≠ (i, i) := by simp [Prod.ext_iff]; omega
          aesop
        · rcases Prod.mk.inj (Finset.mem_singleton.mp hrs') with ⟨hrj, hsj⟩
          rw [hrj, hsj] at hmem ⊢
          refine ⟨i, j + 1, Nat.le_trans hij (Nat.le_succ j), hi, hmem, ?_⟩
          ext d
          simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_erase, Prod.ext_iff]
          have hne_ij : (i, i) ≠ (j, j + 1) := by simp [Prod.ext_iff]; omega
          aesop
    obtain ⟨i, j, hij, hi, hj, rfl⟩ := hpair
    refine ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr ?_,
      Finset.mem_range.mpr ?_⟩, hij, hi, hj⟩, rfl⟩
    · exact YoungDiagram.mem_iff_lt_colLen.mp (lam.up_left_mem le_rfl (Nat.zero_le i) hi)
    · exact YoungDiagram.mem_iff_lt_colLen.mp (lam.up_left_mem le_rfl (Nat.zero_le (j + 1)) hj)
  · rintro ⟨⟨i, j⟩, hij, rfl⟩
    obtain ⟨-, hle_ij, hi, hj⟩ := Finset.mem_filter.mp hij
    have h00 : (0, 0) ∈ lam := lam.up_left_mem (Nat.zero_le i) (Nat.zero_le i) hi
    have h01 : (0, 1) ∈ lam :=
      lam.up_left_mem (Nat.zero_le j) (Nat.succ_le_succ (Nat.zero_le j)) hj
    have hle : YoungDiagram.horizontal 2 ≤ lam := fun c hc ↦ by
      rcases YoungDiagram.mem_horizontal.mp hc with ⟨hc1, hc2⟩
      rcases (by omega : c.2 = 0 ∨ c.2 = 1) with h20 | h21
      · have hc_eq : c = (0, 0) := Prod.ext hc1 h20
        exact hc_eq ▸ h00
      · have hc_eq : c = (0, 1) := Prod.ext hc1 h21
        exact hc_eq ▸ h01
    rw [YoungDiagram.mem_excitedDiagrams_iff hle]
    exact excitedDiagrams_horizontal_two_step_fwd lam hle_ij hi hj

/-- Sum of cell products over `YoungDiagram.excitedDiagrams (YoungDiagram.horizontal 2) lam`,
indexed directly by pairs `(i, j)` with `i ≤ j` and `(i, i), (j, j + 1) ∈ lam`. -/
theorem sum_prod_excitedDiagrams_horizontal_two {R : Type*} [CommSemiring R]
    (lam : YoungDiagram) (f : ℕ × ℕ → R) :
    ∑ E ∈ YoungDiagram.excitedDiagrams (YoungDiagram.horizontal 2) lam, ∏ u ∈ E, f u =
      ∑ p ∈ (Finset.range (lam.colLen 0) ×ˢ Finset.range (lam.colLen 0)).filter
        (fun p : ℕ × ℕ ↦ p.1 ≤ p.2 ∧ (p.1, p.1) ∈ lam ∧ (p.2, p.2 + 1) ∈ lam),
        f (p.1, p.1) * f (p.2, p.2 + 1) := by
  rw [excitedDiagrams_horizontal_two, Finset.sum_image]
  · refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hne : (p.1, p.1) ≠ (p.2, p.2 + 1) := by simp [Prod.ext_iff]; omega
    rw [Finset.prod_pair hne]
  · intro p₁ _ p₂ _ heq
    dsimp only at heq
    have hmem₁ : (p₁.1, p₁.1) ∈ ({(p₂.1, p₂.1), (p₂.2, p₂.2 + 1)} : Finset (ℕ × ℕ)) := by
      rw [← heq]; exact Finset.mem_insert_self _ _
    have hmem₂ : (p₁.2, p₁.2 + 1) ∈ ({(p₂.1, p₂.1), (p₂.2, p₂.2 + 1)} : Finset (ℕ × ℕ)) := by
      rw [← heq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    rcases Finset.mem_insert.mp hmem₁ with h11 | h12
    · rcases Finset.mem_insert.mp hmem₂ with h21 | h22
      · exfalso; simp only [Prod.ext_iff] at h21; omega
      · have h22' := Finset.mem_singleton.mp h22
        simp only [Prod.ext_iff] at h11 h22'
        exact Prod.ext h11.1 (by omega)
    · exfalso
      have h12' := Finset.mem_singleton.mp h12
      simp only [Prod.ext_iff] at h12'; omega

end ExcitedDiagramSpecializations

end Papers.arxiv_2302_00929
