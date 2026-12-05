module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vincent Cohen-Addad, Chenglin Fan, Suprovat
   Ghoshal, Euiwoong Lee, Arnaud de Mesmay, Alantha Newman, Tony Chang Wang, "A PTAS for
   $\ell_0$-Low Rank Approximation: Solving Dense CSPs over Reals", arXiv:2311.00892,
   https://arxiv.org/abs/2311.00892. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_00892.Defs
public import Papers.arxiv_2311_00892.LayersAndBlocks
public import Papers.arxiv_2311_00892.PTASPhase2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Hyperblock Equivalence, Convexity, Trichotomy, and Constraint Encoding (`main.tex` §4.2–4.3)

Establishes the structural hyperblock properties required by Phase 3 of the multiplicative PTAS:
equivalence and interval convexity of `SameRowHyper` / `SameColHyper` under `δ₂ < ε₁²`, the
clean / half-clean / dirty block trichotomy, clean inner-product preservation (`claim:clean`),
and matrix encoding of subspace + orthogonal-projection constraints into `ProjectionConstraints`.

## Main definitions

* `hyperRepRow`, `hyperRepCol`: maximum layer representatives of row and column hyperblock classes.
* `linearMapToMatrix`, `buildHyperblockConstraints`: linear projection constraint encoder.

## Main results

* `sameColHyper_of_between`: column hyperblock classes are contiguous intervals under `δ₂ < ε₁²`.
* `hyperblock_trichotomy`: clean / half-clean / dirty partition of `Fin ℓR × Fin ℓC`.
* `inner_eq_of_clean_proj_eq`: inner-product preservation on clean hyperblocks (`claim:clean`).
* `satisfiesRow_buildHyperblockConstraints_iff`, `satisfiesCol_buildHyperblockConstraints_iff`.
-/

public section

namespace Papers.arxiv_2311_00892

open Finset Matrix
open scoped BigOperators InnerProductSpace RealInnerProductSpace

/-! ### Hyperblock equivalence, convexity, and trichotomy (`main.tex:1001–1021`) -/

/-- Symmetry of `HalfCleanReach`. -/
theorem halfCleanReach_symm {ℓR ℓC : ℕ} {szR : Fin ℓR → ℕ} {szC : Fin ℓC → ℕ}
    {opt ε₁ δ₂ : ℝ} {p q : Fin ℓR × Fin ℓC}
    (h : HalfCleanReach szR szC opt ε₁ δ₂ p q) :
    HalfCleanReach szR szC opt ε₁ δ₂ q p := by
  rw [halfCleanReach_iff] at h ⊢
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail b c _ hbc ih => exact Relation.ReflTransGen.head hbc.symm ih

/-- Transitivity of `HalfCleanReach`. -/
theorem halfCleanReach_trans {ℓR ℓC : ℕ} {szR : Fin ℓR → ℕ} {szC : Fin ℓC → ℕ}
    {opt ε₁ δ₂ : ℝ} {p q r : Fin ℓR × Fin ℓC}
    (h₁ : HalfCleanReach szR szC opt ε₁ δ₂ p q)
    (h₂ : HalfCleanReach szR szC opt ε₁ δ₂ q r) :
    HalfCleanReach szR szC opt ε₁ δ₂ p r := by
  rw [halfCleanReach_iff] at h₁ h₂ ⊢
  exact h₁.trans h₂

/-- A non-trivial `HalfCleanReach` path has both endpoints half-clean. -/
theorem halfCleanReach_endpoints {ℓR ℓC : ℕ} {szR : Fin ℓR → ℕ} {szC : Fin ℓC → ℕ}
    {opt ε₁ δ₂ : ℝ} {p q : Fin ℓR × Fin ℓC}
    (h : HalfCleanReach szR szC opt ε₁ δ₂ p q) (hne : p ≠ q) :
    classifySuperblock szR szC opt ε₁ δ₂ p.1 p.2 = .halfClean ∧
    classifySuperblock szR szC opt ε₁ δ₂ q.1 q.2 = .halfClean := by
  rw [halfCleanReach_iff] at h
  constructor
  · rcases Relation.ReflTransGen.cases_head h with rfl | ⟨_, hstep, _⟩
    · exact absurd rfl hne
    · exact (halfCleanAdj_iff.1 hstep).1
  · rcases Relation.ReflTransGen.cases_tail h with rfl | ⟨_, _, hstep⟩
    · exact absurd rfl hne
    · exact (halfCleanAdj_iff.1 hstep).2.1

/-- Reflexivity of `SameRowHyper`. -/
theorem sameRowHyper_refl {ℓR ℓC : ℕ} (szR : Fin ℓR → ℕ) (szC : Fin ℓC → ℕ)
    (opt ε₁ δ₂ : ℝ) (i : Fin ℓR) : SameRowHyper szR szC opt ε₁ δ₂ i i :=
  sameRowHyper_iff.2 (Or.inl (SameSuperlayer.refl i))

/-- Symmetry of `SameRowHyper`. -/
theorem sameRowHyper_symm {ℓR ℓC : ℕ} {szR : Fin ℓR → ℕ} {szC : Fin ℓC → ℕ}
    {opt ε₁ δ₂ : ℝ} {i₁ i₂ : Fin ℓR}
    (h : SameRowHyper szR szC opt ε₁ δ₂ i₁ i₂) : SameRowHyper szR szC opt ε₁ δ₂ i₂ i₁ := by
  rw [sameRowHyper_iff] at h ⊢
  rcases h with hs | ⟨j₁, j₂, hr⟩
  · exact Or.inl hs.symm
  · exact Or.inr ⟨j₂, j₁, halfCleanReach_symm hr⟩

/-- Transitivity of `SameRowHyper`. -/
theorem sameRowHyper_trans {ℓR ℓC : ℕ} {szR : Fin ℓR → ℕ} {szC : Fin ℓC → ℕ}
    {opt ε₁ δ₂ : ℝ} {i₁ i₂ i₃ : Fin ℓR}
    (h₁ : SameRowHyper szR szC opt ε₁ δ₂ i₁ i₂)
    (h₂ : SameRowHyper szR szC opt ε₁ δ₂ i₂ i₃) :
    SameRowHyper szR szC opt ε₁ δ₂ i₁ i₃ := by
  rw [sameRowHyper_iff] at h₁ h₂ ⊢
  rcases h₁ with hs₁ | ⟨a₁, a₂, hr₁⟩
  · rcases h₂ with hs₂ | ⟨b₁, b₂, hr₂⟩
    · exact Or.inl (hs₁.trans hs₂)
    · by_cases heq : (i₂, b₁) = (i₃, b₂)
      · have hi : i₂ = i₃ := (Prod.mk.inj heq).1
        exact Or.inl (hi ▸ hs₁)
      · have hhc := (halfCleanReach_endpoints hr₂ heq).1
        have hhc1 : classifySuperblock szR szC opt ε₁ δ₂ i₁ b₁ = .halfClean := by
          rw [classifySuperblock_congr hs₁ (SameSuperlayer.refl b₁)]; exact hhc
        have hadj : HalfCleanAdj szR szC opt ε₁ δ₂ (i₁, b₁) (i₂, b₁) :=
          halfCleanAdj_iff.2 ⟨hhc1, hhc, Or.inl hs₁⟩
        exact Or.inr ⟨b₁, b₂, halfCleanReach_iff.2 (Relation.ReflTransGen.head hadj
          (halfCleanReach_iff.1 hr₂))⟩
  · rcases h₂ with hs₂ | ⟨b₁, b₂, hr₂⟩
    · by_cases heq : (i₁, a₁) = (i₂, a₂)
      · have hi : i₁ = i₂ := (Prod.mk.inj heq).1
        exact Or.inl (hi.symm ▸ hs₂)
      · have hhc := (halfCleanReach_endpoints hr₁ heq).2
        have hhc3 : classifySuperblock szR szC opt ε₁ δ₂ i₃ a₂ = .halfClean := by
          rw [classifySuperblock_congr hs₂.symm (SameSuperlayer.refl a₂)]; exact hhc
        have hadj : HalfCleanAdj szR szC opt ε₁ δ₂ (i₂, a₂) (i₃, a₂) :=
          halfCleanAdj_iff.2 ⟨hhc, hhc3, Or.inl hs₂⟩
        exact Or.inr ⟨a₁, a₂, halfCleanReach_iff.2 (Relation.ReflTransGen.tail
          (halfCleanReach_iff.1 hr₁) hadj)⟩
    · by_cases heq₁ : (i₁, a₁) = (i₂, a₂)
      · have hi : i₁ = i₂ := (Prod.mk.inj heq₁).1
        exact Or.inr ⟨b₁, b₂, hi ▸ hr₂⟩
      · by_cases heq₂ : (i₂, b₁) = (i₃, b₂)
        · have hi : i₂ = i₃ := (Prod.mk.inj heq₂).1
          exact Or.inr ⟨a₁, a₂, hi ▸ hr₁⟩
        · have hhc1 := (halfCleanReach_endpoints hr₁ heq₁).2
          have hhc2 := (halfCleanReach_endpoints hr₂ heq₂).1
          have hadj : HalfCleanAdj szR szC opt ε₁ δ₂ (i₂, a₂) (i₂, b₁) :=
            halfCleanAdj_iff.2 ⟨hhc1, hhc2, Or.inl (SameSuperlayer.refl i₂)⟩
          exact Or.inr ⟨a₁, b₂, halfCleanReach_trans hr₁
            (halfCleanReach_iff.2 (Relation.ReflTransGen.head hadj (halfCleanReach_iff.1 hr₂)))⟩

/-- Swapping rows and columns identifies `SameColHyper` with `SameRowHyper`. -/
theorem sameColHyper_eq_sameRowHyper_swap {ℓR ℓC : ℕ} (szR : Fin ℓR → ℕ) (szC : Fin ℓC → ℕ)
    (opt ε₁ δ₂ : ℝ) (j₁ j₂ : Fin ℓC) :
    SameColHyper szR szC opt ε₁ δ₂ j₁ j₂ ↔ SameRowHyper szC szR opt ε₁ δ₂ j₁ j₂ := by
  rw [sameColHyper_iff, sameRowHyper_iff]
  constructor
  · rintro (h | ⟨i₁, i₂, hr⟩)
    · exact Or.inl h
    · exact Or.inr ⟨i₁, i₂, halfCleanReach_swap hr⟩
  · rintro (h | ⟨i₁, i₂, hr⟩)
    · exact Or.inl h
    · exact Or.inr ⟨i₁, i₂, halfCleanReach_swap hr⟩

/-- Reflexivity of `SameColHyper`. -/
theorem sameColHyper_refl {ℓR ℓC : ℕ} (szR : Fin ℓR → ℕ) (szC : Fin ℓC → ℕ)
    (opt ε₁ δ₂ : ℝ) (j : Fin ℓC) : SameColHyper szR szC opt ε₁ δ₂ j j :=
  (sameColHyper_eq_sameRowHyper_swap szR szC opt ε₁ δ₂ j j).2 (sameRowHyper_refl _ _ _ _ _ j)

/-- Symmetry of `SameColHyper`. -/
theorem sameColHyper_symm {ℓR ℓC : ℕ} {szR : Fin ℓR → ℕ} {szC : Fin ℓC → ℕ}
    {opt ε₁ δ₂ : ℝ} {j₁ j₂ : Fin ℓC}
    (h : SameColHyper szR szC opt ε₁ δ₂ j₁ j₂) : SameColHyper szR szC opt ε₁ δ₂ j₂ j₁ :=
  (sameColHyper_eq_sameRowHyper_swap _ _ _ _ _ _ _).2
    (sameRowHyper_symm ((sameColHyper_eq_sameRowHyper_swap _ _ _ _ _ _ _).1 h))

/-- Transitivity of `SameColHyper`. -/
theorem sameColHyper_trans {ℓR ℓC : ℕ} {szR : Fin ℓR → ℕ} {szC : Fin ℓC → ℕ}
    {opt ε₁ δ₂ : ℝ} {j₁ j₂ j₃ : Fin ℓC}
    (h₁ : SameColHyper szR szC opt ε₁ δ₂ j₁ j₂)
    (h₂ : SameColHyper szR szC opt ε₁ δ₂ j₂ j₃) :
    SameColHyper szR szC opt ε₁ δ₂ j₁ j₃ :=
  (sameColHyper_eq_sameRowHyper_swap _ _ _ _ _ _ _).2
    (sameRowHyper_trans ((sameColHyper_eq_sameRowHyper_swap _ _ _ _ _ _ _).1 h₁)
      ((sameColHyper_eq_sameRowHyper_swap _ _ _ _ _ _ _).1 h₂))

/-- Superlayers are contiguous intervals in `Fin ℓ`. -/
theorem sameSuperlayer_of_between {ℓ : ℕ} {sz : Fin ℓ → ℕ} {δ₂ : ℝ} {a b c : Fin ℓ}
    (h : SameSuperlayer sz δ₂ a c) (hab : a ≤ b) (hbc : b ≤ c) :
    SameSuperlayer sz δ₂ a b := by
  intro r hr hlo hhi
  have habv : a.val ≤ b.val := hab
  have hbcv : b.val ≤ c.val := hbc
  have hmin1 : min a.val b.val = a.val := min_eq_left habv
  have hmax1 : max a.val b.val = b.val := max_eq_right habv
  have hmin2 : min a.val c.val = a.val := min_eq_left (habv.trans hbcv)
  have hmax2 : max a.val c.val = c.val := max_eq_right (habv.trans hbcv)
  exact h r hr (by omega) (by omega)

/-- Single-edge convexity for `SameColHyper` under `δ₂ < ε₁²`. -/
private theorem sameColHyper_of_adj_between {ℓR ℓC : ℕ}
    {szR : Fin ℓR → ℕ} {szC : Fin ℓC → ℕ} {opt ε₁ δ₂ : ℝ}
    (hε₁ : 0 < ε₁) (hε₁le : ε₁ ≤ 1) (hδ₂ : 0 < δ₂) (hδ₂lt : δ₂ < ε₁ ^ 2) (hopt : 0 < opt)
    (hantiC : Antitone szC) {p q : Fin ℓR × Fin ℓC}
    (hadj : HalfCleanAdj szR szC opt ε₁ δ₂ p q) {j : Fin ℓC}
    (hlo : p.2 ≤ j) (hhi : j ≤ q.2) :
    SameColHyper szR szC opt ε₁ δ₂ p.2 j := by
  by_cases hs1 : SameSuperlayer szC δ₂ p.2 j
  · exact sameColHyper_iff.2 (Or.inl hs1)
  · by_cases hs2 : SameSuperlayer szC δ₂ j q.2
    · exact sameColHyper_trans
        (sameColHyper_iff.2 (Or.inr ⟨p.1, q.1,
          halfCleanReach_iff.2 (Relation.ReflTransGen.single hadj)⟩))
        (sameColHyper_iff.2 (Or.inl hs2.symm))
    · obtain ⟨hpHC, hqHC, hRowOrCol⟩ := halfCleanAdj_iff.1 hadj
      rcases hRowOrCol with hRow | hCol
      · have hqHC' : classifySuperblock szR szC opt ε₁ δ₂ p.1 q.2 = .halfClean := by
          rw [classifySuperblock_congr hRow (SameSuperlayer.refl q.2)]; exact hqHC
        have hlt1 : p.2 < j := lt_of_le_of_ne hlo fun heq => hs1 (heq ▸ SameSuperlayer.refl p.2)
        have hlt2 : j < q.2 := lt_of_le_of_ne hhi fun heq => hs2 (heq ▸ SameSuperlayer.refl j)
        have hnotC := (superblock_status_of_halfClean_col_shift hε₁ hε₁le hδ₂ hδ₂lt hopt hantiC
          hpHC hs1).2 hlt1
        have hnotD := (superblock_status_of_halfClean_col_shift hε₁ hε₁le hδ₂ hδ₂lt hopt hantiC
          hqHC' (fun h => hs2 h.symm)).1 hlt2
        have hjHC : classifySuperblock szR szC opt ε₁ δ₂ p.1 j = .halfClean := by
          cases hst : classifySuperblock szR szC opt ε₁ δ₂ p.1 j
          · exact absurd hst hnotC
          · rfl
          · exact absurd hst hnotD
        have hadj' : HalfCleanAdj szR szC opt ε₁ δ₂ p (p.1, j) :=
          halfCleanAdj_iff.2 ⟨hpHC, hjHC, Or.inl (SameSuperlayer.refl p.1)⟩
        exact sameColHyper_iff.2 (Or.inr ⟨p.1, p.1,
          halfCleanReach_iff.2 (Relation.ReflTransGen.single hadj')⟩)
      · exact (hs1 (sameSuperlayer_of_between hCol hlo hhi)).elim

/-- Convexity of `SameColHyper` under `δ₂ < ε₁²`: every column hyperblock class is a contiguous
interval in `Fin ℓC`. -/
theorem sameColHyper_of_between {ℓR ℓC : ℕ}
    {szR : Fin ℓR → ℕ} {szC : Fin ℓC → ℕ} {opt ε₁ δ₂ : ℝ}
    (hε₁ : 0 < ε₁) (hε₁le : ε₁ ≤ 1) (hδ₂ : 0 < δ₂) (hδ₂lt : δ₂ < ε₁ ^ 2) (hopt : 0 < opt)
    (hantiC : Antitone szC) {j₁ j₂ j : Fin ℓC}
    (h : SameColHyper szR szC opt ε₁ δ₂ j₁ j₂) (hlo : j₁ ≤ j) (hhi : j ≤ j₂) :
    SameColHyper szR szC opt ε₁ δ₂ j₁ j := by
  rcases sameColHyper_iff.1 h with hs | ⟨i₁, i₂, hr⟩
  · exact sameColHyper_iff.2 (Or.inl (sameSuperlayer_of_between hs hlo hhi))
  · have hpath : ∀ {p q : Fin ℓR × Fin ℓC},
        HalfCleanReach szR szC opt ε₁ δ₂ p q →
        ∀ j : Fin ℓC, (p.2 ≤ j ∧ j ≤ q.2) ∨ (q.2 ≤ j ∧ j ≤ p.2) →
        SameColHyper szR szC opt ε₁ δ₂ p.2 j := by
      intro p q hrp
      rw [halfCleanReach_iff] at hrp
      induction hrp with
      | refl =>
        intro j hj
        have heq : j = p.2 := by
          rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact le_antisymm h2 h1
        rw [heq]
        exact sameColHyper_refl szR szC opt ε₁ δ₂ p.2
      | @tail b c hpb hbc ih =>
        intro j hj
        by_cases hmid : (p.2 ≤ j ∧ j ≤ b.2) ∨ (b.2 ≤ j ∧ j ≤ p.2)
        · exact ih j hmid
        · have hbcJ : (b.2 ≤ j ∧ j ≤ c.2) ∨ (c.2 ≤ j ∧ j ≤ b.2) := by
            rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · left
              have : b.2 < j := by
                by_contra hle; push Not at hle; exact hmid (Or.inl ⟨h1, hle⟩)
              exact ⟨this.le, h2⟩
            · right
              have : j < b.2 := by
                by_contra hge; push Not at hge; exact hmid (Or.inr ⟨hge, h2⟩)
              exact ⟨h1, this.le⟩
          have hpbC : SameColHyper szR szC opt ε₁ δ₂ p.2 b.2 :=
            sameColHyper_iff.2 (Or.inr ⟨p.1, b.1, halfCleanReach_iff.2 hpb⟩)
          rcases hbcJ with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact sameColHyper_trans hpbC
              (sameColHyper_of_adj_between hε₁ hε₁le hδ₂ hδ₂lt hopt hantiC hbc h1 h2)
          · have hpcC : SameColHyper szR szC opt ε₁ δ₂ p.2 c.2 :=
              sameColHyper_iff.2 (Or.inr ⟨p.1, c.1,
                halfCleanReach_iff.2 (Relation.ReflTransGen.tail hpb hbc)⟩)
            exact sameColHyper_trans hpcC
              (sameColHyper_of_adj_between hε₁ hε₁le hδ₂ hδ₂lt hopt hantiC hbc.symm h1 h2)
    exact hpath hr j (Or.inl ⟨hlo, hhi⟩)

/-- Row-shift analogue of `superblock_status_of_halfClean_col_shift`. -/
theorem superblock_status_of_halfClean_row_shift {ℓR ℓC : ℕ}
    {szR : Fin ℓR → ℕ} {szC : Fin ℓC → ℕ} {opt ε₁ δ₂ : ℝ}
    (hε₁ : 0 < ε₁) (hε₁le : ε₁ ≤ 1) (hδ₂ : 0 < δ₂) (hδ₂lt : δ₂ < ε₁ ^ 2) (hopt : 0 < opt)
    (hantiR : Antitone szR) {i i' : Fin ℓR} {j : Fin ℓC}
    (hhc : classifySuperblock szR szC opt ε₁ δ₂ i j = .halfClean)
    (hnot : ¬ SameSuperlayer szR δ₂ i i') :
    (i' < i → classifySuperblock szR szC opt ε₁ δ₂ i' j ≠ .dirty) ∧
    (i < i' → classifySuperblock szR szC opt ε₁ δ₂ i' j ≠ .clean) := by
  have hhc' : classifySuperblock szC szR opt ε₁ δ₂ j i = .halfClean := by
    rw [classifySuperblock_swap]; exact hhc
  have h := superblock_status_of_halfClean_col_shift hε₁ hε₁le hδ₂ hδ₂lt hopt hantiR hhc' hnot
  simpa only [classifySuperblock_swap] using h

/-- **Hyperblock trichotomy (`main.tex:1001–1012`)**: under `δ₂ < ε₁²`, every block `(i, j)` that
neither belongs to a clean hyperblock nor to a half-clean hyperblock is dirty. -/
theorem hyperblock_trichotomy {ℓR ℓC : ℕ}
    {szR : Fin ℓR → ℕ} {szC : Fin ℓC → ℕ} {opt ε₁ δ₂ : ℝ}
    (hε₁ : 0 < ε₁) (hε₁le : ε₁ ≤ 1) (hδ₂ : 0 < δ₂) (hδ₂lt : δ₂ < ε₁ ^ 2) (hopt : 0 < opt)
    (hantiR : Antitone szR) (hantiC : Antitone szC) (i : Fin ℓR) (j : Fin ℓC)
    (hnotClean : ¬ IsCleanHyperblockCell szR szC opt ε₁ δ₂ i j)
    (hnotHalf : ¬ ∃ i' j', SameRowHyper szR szC opt ε₁ δ₂ i i' ∧
      SameColHyper szR szC opt ε₁ δ₂ j j' ∧
      classifySuperblock szR szC opt ε₁ δ₂ i' j' = .halfClean) :
    classifyBlock opt ε₁ (szR i * szC j) = .dirty := by
  cases hst : classifySuperblock szR szC opt ε₁ δ₂ i j
  · -- Contradict `classifySuperblock i j = .clean`.
    exfalso
    rw [isCleanHyperblockCell_iff] at hnotClean
    push Not at hnotClean
    obtain ⟨i', j', hi', hj', hnc⟩ := hnotClean
    have hst' : classifySuperblock szR szC opt ε₁ δ₂ i' j' = .dirty := by
      cases hst2 : classifySuperblock szR szC opt ε₁ δ₂ i' j'
      · exact absurd (classifySuperblock_eq_clean_iff.1 hst2 i'
          (mem_superlayerOf.2 (SameSuperlayer.refl i')) j'
          (mem_superlayerOf.2 (SameSuperlayer.refl j'))) hnc
      · exact absurd ⟨i', j', hi', hj', hst2⟩ hnotHalf
      · rfl
    have hrowCase : ∀ {mA mB : ℕ} (i₀ i₁ : Fin mA) (j₀ j₁ : Fin mB)
        (szA : Fin mA → ℕ) (szB : Fin mB → ℕ),
        Antitone szB →
        classifySuperblock szA szB opt ε₁ δ₂ i₀ j₀ = .clean →
        classifySuperblock szA szB opt ε₁ δ₂ i₁ j₁ = .dirty →
        SameRowHyper szA szB opt ε₁ δ₂ i₀ i₁ →
        SameColHyper szA szB opt ε₁ δ₂ j₀ j₁ →
        ¬ SameSuperlayer szA δ₂ i₀ i₁ →
        (¬ ∃ x y, SameRowHyper szA szB opt ε₁ δ₂ i₀ x ∧ SameColHyper szA szB opt ε₁ δ₂ j₀ y ∧
          classifySuperblock szA szB opt ε₁ δ₂ x y = .halfClean) →
        False := by
      intro mA mB i₀ i₁ j₀ j₁ szA szB hantiB hcl hdir hR hC hnotSR hnoHC
      rcases sameRowHyper_iff.1 hR with hs | ⟨a, b, hr⟩
      · exact hnotSR hs
      · have hne : (i₀, a) ≠ (i₁, b) := fun heq =>
          hnotSR ((Prod.mk.inj heq).1 ▸ SameSuperlayer.refl i₀)
        obtain ⟨haHC, hbHC⟩ := halfCleanReach_endpoints hr hne
        have hnotSameA : ¬ SameSuperlayer szB δ₂ a j₀ := fun hs => by
          rw [classifySuperblock_congr (SameSuperlayer.refl i₀) hs.symm] at hcl
          rw [hcl] at haHC; cases haHC
        have hnotSameB : ¬ SameSuperlayer szB δ₂ b j₁ := fun hs => by
          rw [classifySuperblock_congr (SameSuperlayer.refl i₁) hs.symm] at hdir
          rw [hdir] at hbHC; cases hbHC
        have hj₀lt : j₀ < a := by
          rcases lt_trichotomy j₀ a with hlt | rfl | hgt
          · exact hlt
          · exact (hnotSameA (SameSuperlayer.refl j₀)).elim
          · exact ((superblock_status_of_halfClean_col_shift hε₁ hε₁le hδ₂ hδ₂lt hopt hantiB
              haHC hnotSameA).2 hgt hcl).elim
        have hblt : b < j₁ := by
          rcases lt_trichotomy b j₁ with hlt | rfl | hgt
          · exact hlt
          · exact (hnotSameB (SameSuperlayer.refl b)).elim
          · exact ((superblock_status_of_halfClean_col_shift hε₁ hε₁le hδ₂ hδ₂lt hopt hantiB
              hbHC hnotSameB).1 hgt hdir).elim
        have hColAB : SameColHyper szA szB opt ε₁ δ₂ a b :=
          sameColHyper_iff.2 (Or.inr ⟨i₀, i₁, hr⟩)
        have hColJ₀A : SameColHyper szA szB opt ε₁ δ₂ j₀ a := by
          by_cases haj₁ : a ≤ j₁
          · exact sameColHyper_of_between hε₁ hε₁le hδ₂ hδ₂lt hopt hantiB hC hj₀lt.le haj₁
          · push Not at haj₁
            have hColBJ₁ : SameColHyper szA szB opt ε₁ δ₂ b j₁ :=
              sameColHyper_of_between hε₁ hε₁le hδ₂ hδ₂lt hopt hantiB
                (sameColHyper_symm hColAB) hblt.le haj₁.le
            exact sameColHyper_trans hC (sameColHyper_trans (sameColHyper_symm hColBJ₁)
              (sameColHyper_symm hColAB))
        exact hnoHC ⟨i₀, a, sameRowHyper_refl _ _ _ _ _ i₀, hColJ₀A, haHC⟩
    by_cases hSR : SameSuperlayer szR δ₂ i i'
    · by_cases hSC : SameSuperlayer szC δ₂ j j'
      · rw [classifySuperblock_congr hSR hSC] at hst
        rw [hst] at hst'; cases hst'
      · exact hrowCase j j' i i' szC szR hantiR
          (by rw [classifySuperblock_swap]; exact hst)
          (by rw [classifySuperblock_swap]; exact hst')
          ((sameColHyper_eq_sameRowHyper_swap _ _ _ _ _ _ _).1 hj')
          ((sameColHyper_eq_sameRowHyper_swap _ _ _ _ _ _ _).2 hi')
          hSC
          (fun ⟨y, x, hy, hx, hhc⟩ => hnotHalf ⟨x, y,
            (sameColHyper_eq_sameRowHyper_swap _ _ _ _ _ _ _).1 hx,
            (sameColHyper_eq_sameRowHyper_swap _ _ _ _ _ _ _).2 hy,
            by rw [← classifySuperblock_swap]; exact hhc⟩)
    · exact hrowCase i i' j j' szR szC hantiC hst hst' hi' hj' hSR hnotHalf
  · exact (hnotHalf ⟨i, j, sameRowHyper_refl _ _ _ _ _ i,
      sameColHyper_refl _ _ _ _ _ j, hst⟩).elim
  · exact classifySuperblock_eq_dirty_iff.1 hst i
      (mem_superlayerOf.2 (SameSuperlayer.refl i)) j
      (mem_superlayerOf.2 (SameSuperlayer.refl j))

/-! ### Hyperblock representatives and clean inner-product preservation (`main.tex:1040, 1138`) -/

/-- `IsCleanHyperblockCell` is invariant under `SameRowHyper` and `SameColHyper`. -/
theorem isCleanHyperblockCell_congr {ℓR ℓC : ℕ} {szR : Fin ℓR → ℕ} {szC : Fin ℓC → ℕ}
    {opt ε₁ δ₂ : ℝ} {i₁ i₂ : Fin ℓR} {j₁ j₂ : Fin ℓC}
    (hR : SameRowHyper szR szC opt ε₁ δ₂ i₁ i₂) (hC : SameColHyper szR szC opt ε₁ δ₂ j₁ j₂) :
    IsCleanHyperblockCell szR szC opt ε₁ δ₂ i₁ j₁ ↔
      IsCleanHyperblockCell szR szC opt ε₁ δ₂ i₂ j₂ := by
  rw [isCleanHyperblockCell_iff, isCleanHyperblockCell_iff]
  constructor
  · intro h i' j' hi' hj'
    exact h i' j' (sameRowHyper_trans hR hi') (sameColHyper_trans hC hj')
  · intro h i' j' hi' hj'
    exact h i' j' (sameRowHyper_trans (sameRowHyper_symm hR) hi')
      (sameColHyper_trans (sameColHyper_symm hC) hj')

/-- `mRow` is invariant under `SameRowHyper`. -/
theorem mRow_congr {ℓR ℓC : ℕ} {szR : Fin ℓR → ℕ} {szC : Fin ℓC → ℕ}
    {opt ε₁ δ₂ : ℝ} {i₁ i₂ : Fin ℓR} (hR : SameRowHyper szR szC opt ε₁ δ₂ i₁ i₂) :
    mRow szR szC opt ε₁ δ₂ i₁ = mRow szR szC opt ε₁ δ₂ i₂ := by
  classical
  rw [mRow_eq_sup, mRow_eq_sup]
  congr 2; ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact isCleanHyperblockCell_congr hR (sameColHyper_refl _ _ _ _ _ j)

/-- `mCol` is invariant under `SameColHyper`. -/
theorem mCol_congr {ℓR ℓC : ℕ} {szR : Fin ℓR → ℕ} {szC : Fin ℓC → ℕ}
    {opt ε₁ δ₂ : ℝ} {j₁ j₂ : Fin ℓC} (hC : SameColHyper szR szC opt ε₁ δ₂ j₁ j₂) :
    mCol szR szC opt ε₁ δ₂ j₁ = mCol szR szC opt ε₁ δ₂ j₂ := by
  rw [mCol_eq_mRow_swap, mCol_eq_mRow_swap]
  exact mRow_congr ((sameColHyper_eq_sameRowHyper_swap _ _ _ _ _ _ _).1 hC)

/-- Every clean hyperblock cell `(i, j)` satisfies `j < mRow i`. -/
theorem lt_mRow_of_isCleanHyperblockCell {ℓR ℓC : ℕ} {szR : Fin ℓR → ℕ} {szC : Fin ℓC → ℕ}
    {opt ε₁ δ₂ : ℝ} {i : Fin ℓR} {j : Fin ℓC}
    (h : IsCleanHyperblockCell szR szC opt ε₁ δ₂ i j) :
    j.val < mRow szR szC opt ε₁ δ₂ i := by
  classical
  rw [mRow_eq_sup]
  have hle : j.val + 1 ≤ ((Finset.univ.filter fun j' : Fin ℓC =>
      IsCleanHyperblockCell szR szC opt ε₁ δ₂ i j').image fun j' => j'.val + 1).sup id :=
    Finset.le_sup (f := id)
      (Finset.mem_image.2 ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ j, h⟩, rfl⟩)
  omega

/-- Every clean hyperblock cell `(i, j)` satisfies `i < mCol j`. -/
theorem lt_mCol_of_isCleanHyperblockCell {ℓR ℓC : ℕ} {szR : Fin ℓR → ℕ} {szC : Fin ℓC → ℕ}
    {opt ε₁ δ₂ : ℝ} {i : Fin ℓR} {j : Fin ℓC}
    (h : IsCleanHyperblockCell szR szC opt ε₁ δ₂ i j) :
    i.val < mCol szR szC opt ε₁ δ₂ j := by
  rw [mCol_eq_mRow_swap]
  exact lt_mRow_of_isCleanHyperblockCell ((isCleanHyperblockCell_swap _ _ _ _ _ _ _).2 h)

/-- Maximum row layer index in the row hyperblock class of `i`. -/
noncomputable def hyperRepRow {ℓR ℓC : ℕ} (szR : Fin ℓR → ℕ) (szC : Fin ℓC → ℕ)
    (opt ε₁ δ₂ : ℝ) (i : Fin ℓR) : Fin ℓR := by
  classical
  exact (Finset.univ.filter fun i' : Fin ℓR => SameRowHyper szR szC opt ε₁ δ₂ i i').max'
    ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, sameRowHyper_refl _ _ _ _ _ i⟩⟩

/-- Maximum column layer index in the column hyperblock class of `j`. -/
noncomputable def hyperRepCol {ℓR ℓC : ℕ} (szR : Fin ℓR → ℕ) (szC : Fin ℓC → ℕ)
    (opt ε₁ δ₂ : ℝ) (j : Fin ℓC) : Fin ℓC := by
  classical
  exact (Finset.univ.filter fun j' : Fin ℓC => SameColHyper szR szC opt ε₁ δ₂ j j').max'
    ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ j, sameColHyper_refl _ _ _ _ _ j⟩⟩

/-- `i ≤ hyperRepRow i`. -/
theorem le_hyperRepRow {ℓR ℓC : ℕ} (szR : Fin ℓR → ℕ) (szC : Fin ℓC → ℕ)
    (opt ε₁ δ₂ : ℝ) (i : Fin ℓR) : i ≤ hyperRepRow szR szC opt ε₁ δ₂ i := by
  classical
  exact Finset.le_max' _ i
    (Finset.mem_filter.2 ⟨Finset.mem_univ i, sameRowHyper_refl _ _ _ _ _ i⟩)

/-- `j ≤ hyperRepCol j`. -/
theorem le_hyperRepCol {ℓR ℓC : ℕ} (szR : Fin ℓR → ℕ) (szC : Fin ℓC → ℕ)
    (opt ε₁ δ₂ : ℝ) (j : Fin ℓC) : j ≤ hyperRepCol szR szC opt ε₁ δ₂ j := by
  classical
  exact Finset.le_max' _ j
    (Finset.mem_filter.2 ⟨Finset.mem_univ j, sameColHyper_refl _ _ _ _ _ j⟩)

/-- `SameRowHyper i (hyperRepRow i)`. -/
theorem sameRowHyper_hyperRepRow {ℓR ℓC : ℕ} (szR : Fin ℓR → ℕ) (szC : Fin ℓC → ℕ)
    (opt ε₁ δ₂ : ℝ) (i : Fin ℓR) :
    SameRowHyper szR szC opt ε₁ δ₂ i (hyperRepRow szR szC opt ε₁ δ₂ i) := by
  classical
  exact (Finset.mem_filter.1 (Finset.max'_mem _
    ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, sameRowHyper_refl _ _ _ _ _ i⟩⟩)).2

/-- `SameColHyper j (hyperRepCol j)`. -/
theorem sameColHyper_hyperRepCol {ℓR ℓC : ℕ} (szR : Fin ℓR → ℕ) (szC : Fin ℓC → ℕ)
    (opt ε₁ δ₂ : ℝ) (j : Fin ℓC) :
    SameColHyper szR szC opt ε₁ δ₂ j (hyperRepCol szR szC opt ε₁ δ₂ j) := by
  classical
  exact (Finset.mem_filter.1 (Finset.max'_mem _
    ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ j, sameColHyper_refl _ _ _ _ _ j⟩⟩)).2

/-- `hyperRepRow i₁ = hyperRepRow i₂` iff `SameRowHyper i₁ i₂`. -/
theorem hyperRepRow_eq_iff {ℓR ℓC : ℕ} {szR : Fin ℓR → ℕ} {szC : Fin ℓC → ℕ}
    {opt ε₁ δ₂ : ℝ} {i₁ i₂ : Fin ℓR} :
    hyperRepRow szR szC opt ε₁ δ₂ i₁ = hyperRepRow szR szC opt ε₁ δ₂ i₂ ↔
      SameRowHyper szR szC opt ε₁ δ₂ i₁ i₂ := by
  classical
  constructor
  · intro h
    exact sameRowHyper_trans (sameRowHyper_hyperRepRow _ _ _ _ _ i₁)
      (h ▸ sameRowHyper_symm (sameRowHyper_hyperRepRow _ _ _ _ _ i₂))
  · intro h
    have hset : (Finset.univ.filter fun i' => SameRowHyper szR szC opt ε₁ δ₂ i₁ i') =
        (Finset.univ.filter fun i' => SameRowHyper szR szC opt ε₁ δ₂ i₂ i') := by
      ext i'; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h1 => sameRowHyper_trans (sameRowHyper_symm h) h1,
        fun h2 => sameRowHyper_trans h h2⟩
    unfold hyperRepRow
    congr 1

/-- `hyperRepCol j₁ = hyperRepCol j₂` iff `SameColHyper j₁ j₂`. -/
theorem hyperRepCol_eq_iff {ℓR ℓC : ℕ} {szR : Fin ℓR → ℕ} {szC : Fin ℓC → ℕ}
    {opt ε₁ δ₂ : ℝ} {j₁ j₂ : Fin ℓC} :
    hyperRepCol szR szC opt ε₁ δ₂ j₁ = hyperRepCol szR szC opt ε₁ δ₂ j₂ ↔
      SameColHyper szR szC opt ε₁ δ₂ j₁ j₂ := by
  classical
  constructor
  · intro h
    exact sameColHyper_trans (sameColHyper_hyperRepCol _ _ _ _ _ j₁)
      (h ▸ sameColHyper_symm (sameColHyper_hyperRepCol _ _ _ _ _ j₂))
  · intro h
    have hset : (Finset.univ.filter fun j' => SameColHyper szR szC opt ε₁ δ₂ j₁ j') =
        (Finset.univ.filter fun j' => SameColHyper szR szC opt ε₁ δ₂ j₂ j') := by
      ext j'; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h1 => sameColHyper_trans (sameColHyper_symm h) h1,
        fun h2 => sameColHyper_trans h h2⟩
    unfold hyperRepCol
    congr 1

/-- **Clean-hyperblock inner-product preservation (`claim:clean`, `main.tex:1138`)**: whenever
`TI ≤ TI₁`, `TJ ≤ TJ₁`, `u, u' ∈ TI`, `w, w' ∈ TJ`, and the orthogonal projections of `u, u'` onto
`projectedSubspace TI TJ₁` and of `w, w'` onto `projectedSubspace TJ TI₁` coincide, we have
`⟪u', w'⟫ = ⟪u, w⟫`. -/
theorem inner_eq_of_clean_proj_eq {k : ℕ}
    {TI TI₁ TJ TJ₁ : Submodule ℝ (EuclideanSpace ℝ (Fin k))}
    (hTI : TI ≤ TI₁) (hTJ : TJ ≤ TJ₁)
    {u u' w w' : EuclideanSpace ℝ (Fin k)}
    (hu : u ∈ TI) (hu' : u' ∈ TI) (hw : w ∈ TJ) (hw' : w' ∈ TJ)
    (hProjU : (projectedSubspace TI TJ₁).starProjection u' =
      (projectedSubspace TI TJ₁).starProjection u)
    (hProjW : (projectedSubspace TJ TI₁).starProjection w' =
      (projectedSubspace TJ TI₁).starProjection w) :
    ⟪u', w'⟫_ℝ = ⟪u, w⟫_ℝ := by
  have h1 : ⟪u', w'⟫_ℝ = ⟪u, w'⟫_ℝ := by
    rw [inner_eq_inner_proj_left TI TJ₁ hu' (hTJ hw'), hProjU,
      ← inner_eq_inner_proj_left TI TJ₁ hu (hTJ hw')]
  have h2 : ⟪u, w'⟫_ℝ = ⟪u, w⟫_ℝ := by
    rw [real_inner_comm, inner_eq_inner_proj_left TJ TI₁ hw' (hTI hu), hProjW,
      ← inner_eq_inner_proj_left TJ TI₁ hw (hTI hu), real_inner_comm]
  exact h1.trans h2

/-! ### Encoding subspace + projection constraints into `ProjectionConstraints` -/

/-- Matrix representing a linear endomorphism of `EuclideanSpace ℝ (Fin k)` in the standard
coordinate basis. -/
noncomputable def linearMapToMatrix {k : ℕ}
    (f : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] EuclideanSpace ℝ (Fin k)) :
    Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun r c => (f (WithLp.toLp 2 (Pi.single c 1))).ofLp r

/-- `linearMapToMatrix f` acts on `x.ofLp` identically to `f x`. -/
theorem linearMapToMatrix_mulVec {k : ℕ}
    (f : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] EuclideanSpace ℝ (Fin k))
    (x : EuclideanSpace ℝ (Fin k)) :
    (linearMapToMatrix f).mulVec x.ofLp = (f x).ofLp := by
  have hdecomp : x = ∑ c : Fin k, (x.ofLp c) • WithLp.toLp 2 (Pi.single c (1 : ℝ)) := by
    ext r
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Pi.single_apply]
    rw [Finset.sum_eq_single r]
    · simp
    · intro c _ hcr; simp [hcr.symm]
    · intro hr; exact absurd (Finset.mem_univ r) hr
  ext r
  conv_rhs => rw [hdecomp]
  rw [map_sum]
  simp only [Matrix.mulVec, dotProduct, linearMapToMatrix, Matrix.of_apply,
    WithLp.ofLp_sum, map_smul, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    mul_comm]

/-- Encode the subspace-membership and orthogonal-projection constraints of a half-clean hyperblock
into `ProjectionConstraints nR nC k (2 * k) (2 * k)`. -/
noncomputable def buildHyperblockConstraints {nR nC k : ℕ}
    (TI TJ Tu Tw : Submodule ℝ (EuclideanSpace ℝ (Fin k)))
    (useTu useTw : Bool)
    (uRef : Fin nR → EuclideanSpace ℝ (Fin k)) (wRef : Fin nC → EuclideanSpace ℝ (Fin k)) :
    ProjectionConstraints nR nC k (2 * k) (2 * k) :=
  let fR1 : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] EuclideanSpace ℝ (Fin k) :=
    LinearMap.id - TI.starProjection.toLinearMap
  let fR2 : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] EuclideanSpace ℝ (Fin k) :=
    if useTu then Tu.starProjection.toLinearMap else 0
  let fC1 : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] EuclideanSpace ℝ (Fin k) :=
    LinearMap.id - TJ.starProjection.toLinearMap
  let fC2 : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] EuclideanSpace ℝ (Fin k) :=
    if useTw then Tw.starProjection.toLinearMap else 0
  let MR1 := linearMapToMatrix fR1
  let MR2 := linearMapToMatrix fR2
  let MC1 := linearMapToMatrix fC1
  let MC2 := linearMapToMatrix fC2
  { rowProj := Matrix.of fun r c =>
      if hr : r.val < k then MR1 ⟨r.val, hr⟩ c else MR2 ⟨r.val - k, by omega⟩ c
    colProj := Matrix.of fun r c =>
      if hr : r.val < k then MC1 ⟨r.val, hr⟩ c else MC2 ⟨r.val - k, by omega⟩ c
    rowTarget := fun p r =>
      if hr : r.val < k then 0 else (fR2 (uRef p)).ofLp ⟨r.val - k, by omega⟩
    colTarget := fun q r =>
      if hr : r.val < k then 0 else (fC2 (wRef q)).ofLp ⟨r.val - k, by omega⟩ }

/-- Characterization of `SatisfiesRow` for `buildHyperblockConstraints`. -/
theorem satisfiesRow_buildHyperblockConstraints_iff {nR nC k : ℕ}
    (TI TJ Tu Tw : Submodule ℝ (EuclideanSpace ℝ (Fin k)))
    (useTu useTw : Bool)
    (uRef : Fin nR → EuclideanSpace ℝ (Fin k)) (wRef : Fin nC → EuclideanSpace ℝ (Fin k))
    (p : Fin nR) (x : Fin k → ℝ) :
    (buildHyperblockConstraints TI TJ Tu Tw useTu useTw uRef wRef).SatisfiesRow p x ↔
      WithLp.toLp 2 x ∈ TI ∧
      (useTu = true → Tu.starProjection (WithLp.toLp 2 x) = Tu.starProjection (uRef p)) := by
  let fR1 : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] EuclideanSpace ℝ (Fin k) :=
    LinearMap.id - TI.starProjection.toLinearMap
  let fR2 : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] EuclideanSpace ℝ (Fin k) :=
    if useTu then Tu.starProjection.toLinearMap else 0
  let v : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 x
  have hv1 : (linearMapToMatrix fR1).mulVec x = (fR1 v).ofLp := linearMapToMatrix_mulVec fR1 v
  have hv2 : (linearMapToMatrix fR2).mulVec x = (fR2 v).ofLp := linearMapToMatrix_mulVec fR2 v
  rw [ProjectionConstraints.satisfiesRow_iff]
  constructor
  · intro h
    have h1 : fR1 v = 0 := by
      ext r
      have hr := congrFun h ⟨r.val, by omega⟩
      have hlhs : (buildHyperblockConstraints TI TJ Tu Tw useTu useTw uRef wRef).rowProj.mulVec x
          ⟨r.val, by omega⟩ = (linearMapToMatrix fR1).mulVec x r := by
        simp [buildHyperblockConstraints, Matrix.mulVec, dotProduct, fR1]
      have hrhs : (buildHyperblockConstraints TI TJ Tu Tw useTu useTw uRef wRef).rowTarget p
          ⟨r.val, by omega⟩ = 0 := by
        simp [buildHyperblockConstraints]
      rw [hlhs, hrhs, hv1] at hr
      exact hr
    have hmem : v ∈ TI := by
      have hsub : v - TI.starProjection v = 0 := h1
      exact Submodule.starProjection_eq_self_iff.1 (sub_eq_zero.1 hsub).symm
    refine ⟨hmem, fun huse => ?_⟩
    have h2 : fR2 v = fR2 (uRef p) := by
      ext r
      have hr := congrFun h ⟨k + r.val, by omega⟩
      have hnot : ¬ (k + r.val < k) := by omega
      have hsub : k + r.val - k = r.val := by omega
      have hlhs : (buildHyperblockConstraints TI TJ Tu Tw useTu useTw uRef wRef).rowProj.mulVec x
          ⟨k + r.val, by omega⟩ = (linearMapToMatrix fR2).mulVec x r := by
        simp [buildHyperblockConstraints, Matrix.mulVec, dotProduct, hnot, hsub, fR2]
      have hrhs : (buildHyperblockConstraints TI TJ Tu Tw useTu useTw uRef wRef).rowTarget p
          ⟨k + r.val, by omega⟩ = (fR2 (uRef p)).ofLp r := by
        simp [buildHyperblockConstraints, hnot, hsub, fR2]
      rw [hlhs, hrhs, hv2] at hr
      exact hr
    simpa [fR2, huse] using h2
  · rintro ⟨hmem, hproj⟩
    ext r
    by_cases hr : r.val < k
    · have hlhs : (buildHyperblockConstraints TI TJ Tu Tw useTu useTw uRef wRef).rowProj.mulVec x r
          = (linearMapToMatrix fR1).mulVec x ⟨r.val, hr⟩ := by
        simp [buildHyperblockConstraints, Matrix.mulVec, dotProduct, hr, fR1]
      have hrhs : (buildHyperblockConstraints TI TJ Tu Tw useTu useTw uRef wRef).rowTarget p r
          = 0 := by simp [buildHyperblockConstraints, hr]
      rw [hlhs, hrhs, hv1]
      have h0 : fR1 v = 0 := sub_eq_zero.2 (Submodule.starProjection_eq_self_iff.2 hmem).symm
      rw [h0]; rfl
    · have hlhs : (buildHyperblockConstraints TI TJ Tu Tw useTu useTw uRef wRef).rowProj.mulVec x r
          = (linearMapToMatrix fR2).mulVec x ⟨r.val - k, by omega⟩ := by
        simp [buildHyperblockConstraints, Matrix.mulVec, dotProduct, hr, fR2]
      have hrhs : (buildHyperblockConstraints TI TJ Tu Tw useTu useTw uRef wRef).rowTarget p r
          = (fR2 (uRef p)).ofLp ⟨r.val - k, by omega⟩ := by
        simp [buildHyperblockConstraints, hr, fR2]
      rw [hlhs, hrhs, hv2]
      cases useTu with
      | false => simp [fR2]
      | true =>
        have hp := hproj rfl
        simp [fR2, v, hp]

/-- Characterization of `SatisfiesCol` for `buildHyperblockConstraints`. -/
theorem satisfiesCol_buildHyperblockConstraints_iff {nR nC k : ℕ}
    (TI TJ Tu Tw : Submodule ℝ (EuclideanSpace ℝ (Fin k)))
    (useTu useTw : Bool)
    (uRef : Fin nR → EuclideanSpace ℝ (Fin k)) (wRef : Fin nC → EuclideanSpace ℝ (Fin k))
    (q : Fin nC) (y : Fin k → ℝ) :
    (buildHyperblockConstraints TI TJ Tu Tw useTu useTw uRef wRef).SatisfiesCol q y ↔
      WithLp.toLp 2 y ∈ TJ ∧
      (useTw = true → Tw.starProjection (WithLp.toLp 2 y) = Tw.starProjection (wRef q)) := by
  let fC1 : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] EuclideanSpace ℝ (Fin k) :=
    LinearMap.id - TJ.starProjection.toLinearMap
  let fC2 : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] EuclideanSpace ℝ (Fin k) :=
    if useTw then Tw.starProjection.toLinearMap else 0
  let v : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 y
  have hv1 : (linearMapToMatrix fC1).mulVec y = (fC1 v).ofLp := linearMapToMatrix_mulVec fC1 v
  have hv2 : (linearMapToMatrix fC2).mulVec y = (fC2 v).ofLp := linearMapToMatrix_mulVec fC2 v
  rw [ProjectionConstraints.satisfiesCol_iff]
  constructor
  · intro h
    have h1 : fC1 v = 0 := by
      ext r
      have hr := congrFun h ⟨r.val, by omega⟩
      have hlhs : (buildHyperblockConstraints TI TJ Tu Tw useTu useTw uRef wRef).colProj.mulVec y
          ⟨r.val, by omega⟩ = (linearMapToMatrix fC1).mulVec y r := by
        simp [buildHyperblockConstraints, Matrix.mulVec, dotProduct, fC1]
      have hrhs : (buildHyperblockConstraints TI TJ Tu Tw useTu useTw uRef wRef).colTarget q
          ⟨r.val, by omega⟩ = 0 := by
        simp [buildHyperblockConstraints]
      rw [hlhs, hrhs, hv1] at hr
      exact hr
    have hmem : v ∈ TJ := by
      have hsub : v - TJ.starProjection v = 0 := h1
      exact Submodule.starProjection_eq_self_iff.1 (sub_eq_zero.1 hsub).symm
    refine ⟨hmem, fun huse => ?_⟩
    have h2 : fC2 v = fC2 (wRef q) := by
      ext r
      have hr := congrFun h ⟨k + r.val, by omega⟩
      have hnot : ¬ (k + r.val < k) := by omega
      have hsub : k + r.val - k = r.val := by omega
      have hlhs : (buildHyperblockConstraints TI TJ Tu Tw useTu useTw uRef wRef).colProj.mulVec y
          ⟨k + r.val, by omega⟩ = (linearMapToMatrix fC2).mulVec y r := by
        simp [buildHyperblockConstraints, Matrix.mulVec, dotProduct, hnot, hsub, fC2]
      have hrhs : (buildHyperblockConstraints TI TJ Tu Tw useTu useTw uRef wRef).colTarget q
          ⟨k + r.val, by omega⟩ = (fC2 (wRef q)).ofLp r := by
        simp [buildHyperblockConstraints, hnot, hsub, fC2]
      rw [hlhs, hrhs, hv2] at hr
      exact hr
    simpa [fC2, huse] using h2
  · rintro ⟨hmem, hproj⟩
    ext r
    by_cases hr : r.val < k
    · have hlhs : (buildHyperblockConstraints TI TJ Tu Tw useTu useTw uRef wRef).colProj.mulVec y r
          = (linearMapToMatrix fC1).mulVec y ⟨r.val, hr⟩ := by
        simp [buildHyperblockConstraints, Matrix.mulVec, dotProduct, hr, fC1]
      have hrhs : (buildHyperblockConstraints TI TJ Tu Tw useTu useTw uRef wRef).colTarget q r
          = 0 := by simp [buildHyperblockConstraints, hr]
      rw [hlhs, hrhs, hv1]
      have h0 : fC1 v = 0 := sub_eq_zero.2 (Submodule.starProjection_eq_self_iff.2 hmem).symm
      rw [h0]; rfl
    · have hlhs : (buildHyperblockConstraints TI TJ Tu Tw useTu useTw uRef wRef).colProj.mulVec y r
          = (linearMapToMatrix fC2).mulVec y ⟨r.val - k, by omega⟩ := by
        simp [buildHyperblockConstraints, Matrix.mulVec, dotProduct, hr, fC2]
      have hrhs : (buildHyperblockConstraints TI TJ Tu Tw useTu useTw uRef wRef).colTarget q r
          = (fC2 (wRef q)).ofLp ⟨r.val - k, by omega⟩ := by
        simp [buildHyperblockConstraints, hr, fC2]
      rw [hlhs, hrhs, hv2]
      cases useTw with
      | false => simp [fC2]
      | true =>
        have hp := hproj rfl
        simp [fC2, v, hp]

/-! ### Block-sum decomposition -/

/-- `submatrixL0Error` on a product of disjoint layer unions decomposes into the block sum. -/
theorem submatrixL0Error_biUnion {nR nC k ℓR ℓC : ℕ}
    (A : Matrix (Fin nR) (Fin nC) ℝ)
    (rowL : Fin ℓR → Finset (Fin nR)) (colL : Fin ℓC → Finset (Fin nC))
    (hdisjR : Pairwise fun i₁ i₂ => Disjoint (rowL i₁) (rowL i₂))
    (hdisjC : Pairwise fun j₁ j₂ => Disjoint (colL j₁) (colL j₂))
    (HR : Finset (Fin ℓR)) (HC : Finset (Fin ℓC))
    (u : Fin nR → Fin k → ℝ) (w : Fin nC → Fin k → ℝ) :
    submatrixL0Error A (HR.biUnion rowL) (HC.biUnion colL) u w =
      ∑ ij ∈ HR ×ˢ HC, submatrixL0Error A (rowL ij.1) (colL ij.2) u w := by
  classical
  rw [submatrixL0Error_eq_card_filter]
  have hprod : (HR.biUnion rowL) ×ˢ (HC.biUnion colL) =
      (HR ×ˢ HC).biUnion fun ij => rowL ij.1 ×ˢ colL ij.2 := by
    ext ⟨p, q⟩
    simp only [Finset.mem_product, Finset.mem_biUnion, Prod.exists]
    constructor
    · rintro ⟨⟨i, hi, hp⟩, ⟨j, hj, hq⟩⟩; exact ⟨i, j, ⟨hi, hj⟩, hp, hq⟩
    · rintro ⟨i, j, ⟨hi, hj⟩, hp, hq⟩; exact ⟨⟨i, hi, hp⟩, ⟨j, hj, hq⟩⟩
  rw [hprod, Finset.filter_biUnion, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun ij _ => ?_
    rw [submatrixL0Error_eq_card_filter]
  · intro ij₁ _ ij₂ _ hne
    refine Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) ?_
    rw [Finset.disjoint_left]
    intro ⟨p, q⟩ h1 h2
    obtain ⟨hp1, hq1⟩ := Finset.mem_product.1 h1
    obtain ⟨hp2, hq2⟩ := Finset.mem_product.1 h2
    by_cases h1eq : ij₁.1 = ij₂.1
    · have h2ne : ij₁.2 ≠ ij₂.2 := fun h2eq => hne (Prod.ext h1eq h2eq)
      exact Finset.disjoint_left.1 (hdisjC h2ne) hq1 hq2
    · exact Finset.disjoint_left.1 (hdisjR h1eq) hp1 hp2

/-- `l0Error` decomposes as the sum of `submatrixL0Error` over all `(i, j)` blocks of layer
decompositions covering `Fin nR` and `Fin nC`. -/
theorem l0Error_eq_sum_blocks {nR nC k ℓR ℓC : ℕ}
    (A : Matrix (Fin nR) (Fin nC) ℝ)
    (rowL : Fin ℓR → Finset (Fin nR)) (colL : Fin ℓC → Finset (Fin nC))
    (hdisjR : Pairwise fun i₁ i₂ => Disjoint (rowL i₁) (rowL i₂))
    (hdisjC : Pairwise fun j₁ j₂ => Disjoint (colL j₁) (colL j₂))
    (hcovR : Finset.univ.biUnion rowL = Finset.univ)
    (hcovC : Finset.univ.biUnion colL = Finset.univ)
    (U : Matrix (Fin nR) (Fin k) ℝ) (W : Matrix (Fin nC) (Fin k) ℝ) :
    l0Error A U W =
      ∑ ij : Fin ℓR × Fin ℓC, submatrixL0Error A (rowL ij.1) (colL ij.2) U W := by
  have h1 := submatrixL0Error_biUnion A rowL colL hdisjR hdisjC Finset.univ Finset.univ U W
  rw [hcovR, hcovC, submatrixL0Error_univ, Finset.univ_product_univ] at h1
  exact h1


end Papers.arxiv_2311_00892
