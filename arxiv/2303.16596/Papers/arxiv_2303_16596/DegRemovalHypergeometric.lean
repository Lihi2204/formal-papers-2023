module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Remco van der Hofstad, Manish Pandey,
   "Connectivity of random graphs after centrality-based vertex removal", arXiv:2303.16596,
   https://arxiv.org/abs/2303.16596, DOI: https://doi.org/10.1017/jpr.2023.106. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.Perm
public import Papers.arxiv_2303_16596.GiantRemoved

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Degree Removal Sets and Hypergeometric Permutation Concentration

Degree-based vertex removal set families `IsDegRemovalSet`, uniform conditional removal
probabilities `degRemovalProb`, and permutation-averaged hypergeometric Chebyshev concentration
bounds used in Remco van der Hofstad and Manish Pandey, *Connectivity of random graphs after
centrality-based vertex removal* (`arXiv:2303.16596v1`), proved under standard Lean axioms.

## Main declarations

- `IsDegRemovalSet`, `degRemovalSetFinset`, `exists_isDegRemovalSet`, `card_isDegRemovalSet`,
  `redCount_isDegRemovalSet`, `card_explodedVert_isDegRemovalSet`, `degRemovalProb`:
  finite degree-removal sets and uniform conditional removal probability.
- `configProb_congr_iff`, `sum_card_filter_perm_eq`, `sum_sq_card_filter_perm_le`,
  `hypergeometric_perm_chebyshev`: configuration-probability congruence, exact first-moment
  identity, finite-population variance upper bound, and Chebyshev tail concentration for uniform
  random permutations.

## Source correspondence

- `new.tex` (`arXiv:2303.16596v1`):
  Theorem A.2 and Appendix C.1 (lines
  212–286, 684–780).
-/

public section

namespace Papers.arxiv_2303_16596

open Finset ProbabilityTheory.ConfigurationModel
open scoped BigOperators

theorem degreeCount_eq_zero_of_notMem {V : Type*} [Fintype V] (d : V → ℕ) {j : ℕ}
    (hj : j ∉ Finset.univ.image d) : degreeCount d j = 0 := by
  rw [degreeCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact fun v _ hv ↦ hj (Finset.mem_image.mpr ⟨v, Finset.mem_univ v, hv⟩)

theorem configProb_congr_iff {V : Type*} [Fintype V] [DecidableEq V] {d : V → ℕ}
    {P Q : Configuration d → Prop} [DecidablePred P] [DecidablePred Q]
    (h : ∀ C, P C ↔ Q C) : configProb d P = configProb d Q := by
  rw [configProb_def, configProb_def, Finset.filter_congr fun C _ ↦ h C]

/-! ### 1. Degree Removal Sets and Uniform Conditional Model -/

section DegRemovalSets

variable {V : Type*} [Fintype V]

/-- Predicate that `S : Finset V` removes `⌊n_j r_j⌋` vertices of each positive degree `j ≥ 1`
and removes no degree-`0` vertices. -/
def IsDegRemovalSet (d : V → ℕ) (r : ℕ → ℝ) (S : Finset V) : Prop :=
  (∀ v ∈ S, 1 ≤ d v) ∧
    ∀ j : ℕ, 1 ≤ j → #(S.filter (d · = j)) = Nat.floor ((degreeCount d j : ℝ) * r j)

theorem isDegRemovalSet_iff {d : V → ℕ} {r : ℕ → ℝ} {S : Finset V} :
    IsDegRemovalSet d r S ↔
      (∀ v ∈ S, 1 ≤ d v) ∧
        ∀ j : ℕ, 1 ≤ j → #(S.filter (d · = j)) = Nat.floor ((degreeCount d j : ℝ) * r j) := by
  unfold IsDegRemovalSet; rfl

/-- Finite collection of all `S : Finset V` satisfying `IsDegRemovalSet d r S`. -/
noncomputable def degRemovalSetFinset (d : V → ℕ) (r : ℕ → ℝ) : Finset (Finset V) :=
  @Finset.filter (Finset V) (IsDegRemovalSet d r) (Classical.decPred _) Finset.univ

theorem degRemovalSetFinset_def (d : V → ℕ) (r : ℕ → ℝ) :
    degRemovalSetFinset d r =
      @Finset.filter (Finset V) (IsDegRemovalSet d r) (Classical.decPred _) Finset.univ := by
  unfold degRemovalSetFinset; rfl

@[simp] theorem mem_degRemovalSetFinset {d : V → ℕ} {r : ℕ → ℝ} {S : Finset V} :
    S ∈ degRemovalSetFinset d r ↔ IsDegRemovalSet d r S := by
  classical simp [degRemovalSetFinset_def]

theorem exists_isDegRemovalSet (d : V → ℕ) {r : ℕ → ℝ} (hr : IsRemovalSeq r) :
    ∃ S : Finset V, IsDegRemovalSet d r S := by
  classical
  have hT (j : ℕ) : ∃ T ⊆ Finset.univ.filter (d · = j),
      #T = if 1 ≤ j then Nat.floor ((degreeCount d j : ℝ) * r j) else 0 := by
    by_cases hj : 1 ≤ j
    · have hle : Nat.floor ((degreeCount d j : ℝ) * r j) ≤ #(Finset.univ.filter (d · = j)) := by
        rw [← degreeCount_def]
        exact Nat.floor_le_of_le (mul_le_of_le_one_right (Nat.cast_nonneg _) (hr.le_one hj))
      obtain ⟨T, hT1, hT2⟩ := Finset.exists_subset_card_eq hle
      exact ⟨T, hT1, by simp [hj, hT2]⟩
    · exact ⟨∅, Finset.empty_subset _, by simp [hj]⟩
  choose T hTsub hTcard using hT
  refine ⟨((Finset.univ.image d).erase 0).biUnion T, fun v hv ↦ ?_, fun j hj1 ↦ ?_⟩
  · obtain ⟨j, hj, hvj⟩ := Finset.mem_biUnion.mp hv
    have := (Finset.mem_filter.mp (hTsub j hvj)).2; have := Finset.ne_of_mem_erase hj; omega
  · by_cases hj : j ∈ (Finset.univ.image d).erase 0
    · have hflt : (((Finset.univ.image d).erase 0).biUnion T).filter (d · = j) = T j := by
        ext v; simp only [Finset.mem_filter, Finset.mem_biUnion]
        exact ⟨fun ⟨⟨k, _, hvk⟩, hdv⟩ ↦
            by rwa [← ((Finset.mem_filter.mp (hTsub k hvk)).2).symm.trans hdv],
          fun hvT ↦ ⟨⟨j, hj, hvT⟩, (Finset.mem_filter.mp (hTsub j hvT)).2⟩⟩
      rw [hflt, hTcard j]; simp [hj1]
    · have hnd : j ∉ Finset.univ.image d := fun hm ↦ hj (Finset.mem_erase.mpr ⟨by omega, hm⟩)
      have hem : (((Finset.univ.image d).erase 0).biUnion T).filter (d · = j) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun v _ hdv ↦
          hnd (Finset.mem_image.mpr ⟨v, Finset.mem_univ v, hdv⟩)
      rw [hem, Finset.card_empty, degreeCount_eq_zero_of_notMem d hnd]; simp

theorem isDegRemovalSet_finset_nonempty (d : V → ℕ) {r : ℕ → ℝ} (hr : IsRemovalSeq r) :
    (degRemovalSetFinset d r).Nonempty :=
  let ⟨S, hS⟩ := exists_isDegRemovalSet d hr; ⟨S, mem_degRemovalSetFinset.mpr hS⟩

theorem card_filter_isDegRemovalSet {d : V → ℕ} {r : ℕ → ℝ} {S : Finset V}
    (hS : IsDegRemovalSet d r S) {j : ℕ} (hj : 1 ≤ j) :
    #(S.filter (d · = j)) = Nat.floor ((degreeCount d j : ℝ) * r j) :=
  (isDegRemovalSet_iff.mp hS).2 j hj

theorem card_filter_zero_isDegRemovalSet {d : V → ℕ} {r : ℕ → ℝ} {S : Finset V}
    (hS : IsDegRemovalSet d r S) : #(S.filter (d · = 0)) = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro v hv h0; have := (isDegRemovalSet_iff.mp hS).1 v hv; omega

private lemma mapsTo_deg_erase_zero {d : V → ℕ} {r : ℕ → ℝ} {S : Finset V}
    (hS : IsDegRemovalSet d r S) : (S : Set V).MapsTo d ((Finset.univ.image d).erase 0) :=
  fun v hv ↦ Finset.mem_erase.mpr ⟨by have := (isDegRemovalSet_iff.mp hS).1 v hv; omega,
    Finset.mem_image.mpr ⟨v, Finset.mem_univ v, rfl⟩⟩

theorem card_isDegRemovalSet {d : V → ℕ} {r : ℕ → ℝ} {S : Finset V} (hS : IsDegRemovalSet d r S) :
    #S = ∑ j ∈ (Finset.univ.image d).erase 0, Nat.floor ((degreeCount d j : ℝ) * r j) := by
  rw [Finset.card_eq_sum_card_fiberwise (mapsTo_deg_erase_zero hS)]
  exact Finset.sum_congr rfl fun j hj ↦
    card_filter_isDegRemovalSet hS (Nat.one_le_iff_ne_zero.mpr (Finset.ne_of_mem_erase hj))

theorem redCount_isDegRemovalSet {d : V → ℕ} {r : ℕ → ℝ} {S : Finset V}
    (hS : IsDegRemovalSet d r S) :
    redCount d S =
      ∑ j ∈ (Finset.univ.image d).erase 0, j * Nat.floor ((degreeCount d j : ℝ) * r j) := by
  rw [redCount_def, ← Finset.sum_fiberwise_of_maps_to (mapsTo_deg_erase_zero hS)]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.sum_congr rfl (fun v hv ↦ (Finset.mem_filter.mp hv).2), Finset.sum_const,
    smul_eq_mul, mul_comm,
    card_filter_isDegRemovalSet hS (Nat.one_le_iff_ne_zero.mpr (Finset.ne_of_mem_erase hj))]

theorem card_explodedVert_isDegRemovalSet [DecidableEq V] {d : V → ℕ} {r : ℕ → ℝ}
    {S : Finset V} (hS : IsDegRemovalSet d r S) :
    Fintype.card (ExplodedVert d S) = Fintype.card V - #S + redCount d S ∧
      Fintype.card V ≤ Fintype.card (ExplodedVert d S) :=
  ⟨card_explodedVert d S,
    (card_explodedVert_of_one_le d S (isDegRemovalSet_iff.mp hS).1).symm ▸
      Nat.le_add_right _ _⟩

/-- Uniform average of `configProb d (fun C ↦ P C S)` over `S ∈ degRemovalSetFinset d r`. -/
noncomputable def degRemovalProb [DecidableEq V] (d : V → ℕ) (r : ℕ → ℝ)
    (P : Configuration d → Finset V → Prop) : ℝ :=
  if (degRemovalSetFinset d r).Nonempty then
    (∑ S ∈ degRemovalSetFinset d r,
      @configProb V _ _ d (fun C ↦ P C S) (Classical.decPred _)) /
      ((degRemovalSetFinset d r).card : ℝ) else 0

theorem degRemovalProb_def [DecidableEq V] (d : V → ℕ) (r : ℕ → ℝ)
    (P : Configuration d → Finset V → Prop) :
    degRemovalProb d r P = if (degRemovalSetFinset d r).Nonempty then
      (∑ S ∈ degRemovalSetFinset d r,
        @configProb V _ _ d (fun C ↦ P C S) (Classical.decPred _)) /
        ((degRemovalSetFinset d r).card : ℝ) else 0 := by
  unfold degRemovalProb; rfl

theorem degRemovalProb_nonneg [DecidableEq V] (d : V → ℕ) (r : ℕ → ℝ)
    (P : Configuration d → Finset V → Prop) : 0 ≤ degRemovalProb d r P := by
  rw [degRemovalProb_def]; split_ifs
  · exact div_nonneg (Finset.sum_nonneg fun S _ ↦
      @configProb_nonneg V _ _ d (fun C ↦ P C S) (Classical.decPred _)) (Nat.cast_nonneg _)
  · exact le_rfl

theorem degRemovalProb_le_one [DecidableEq V] (d : V → ℕ) (r : ℕ → ℝ)
    (P : Configuration d → Finset V → Prop) : degRemovalProb d r P ≤ 1 := by
  rw [degRemovalProb_def]; split_ifs with hne
  · rw [div_le_one (Nat.cast_pos.mpr hne.card_pos)]
    exact (Finset.sum_le_sum fun S _ ↦
      @configProb_le_one V _ _ d (fun C ↦ P C S) (Classical.decPred _)).trans (by simp)
  · exact zero_le_one

theorem degRemovalProb_le_of_forall [DecidableEq V] {d : V → ℕ} {r : ℕ → ℝ}
    {P : Configuration d → Finset V → Prop} {δ : ℝ} (hδ : 0 ≤ δ)
    (hbound : ∀ S, IsDegRemovalSet d r S →
      @configProb V _ _ d (fun C ↦ P C S) (Classical.decPred _) ≤ δ) :
    degRemovalProb d r P ≤ δ := by
  rw [degRemovalProb_def]; split_ifs with hne
  · rw [div_le_iff₀ (Nat.cast_pos.mpr hne.card_pos)]
    exact (Finset.sum_le_sum fun S hS ↦ hbound S (mem_degRemovalSetFinset.mp hS)).trans
      (by simp [mul_comm])
  · exact hδ

end DegRemovalSets

/-! ### 2. Hypergeometric Concentration via Permutation Averaging -/

section HypergeometricPerm

private lemma card_perm_eval_eq {U : Type*} [Fintype U] [DecidableEq U] (x y : U) :
    Fintype.card U * #(Finset.univ.filter fun π : Equiv.Perm U ↦ π x = y) =
      Fintype.card (Equiv.Perm U) := by
  have heq (y' : U) : #(Finset.univ.filter fun π : Equiv.Perm U ↦ π x = y') =
      #(Finset.univ.filter fun π : Equiv.Perm U ↦ π x = y) :=
    Finset.card_bij (fun π _ ↦ Equiv.swap y y' * π)
      (fun _ h ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [(Finset.mem_filter.mp h).2]⟩)
      (fun _ _ _ _ h ↦ mul_left_cancel h)
      (fun π' h ↦ ⟨Equiv.swap y y' * π', Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by simp [(Finset.mem_filter.mp h).2]⟩, by ext z; simp⟩)
  have hfib := Finset.card_eq_sum_card_fiberwise (f := fun π : Equiv.Perm U ↦ π x)
    (s := Finset.univ) (t := Finset.univ) fun _ _ ↦ Finset.mem_univ _
  rw [Finset.card_univ, Finset.sum_congr rfl fun y' _ ↦ heq y', Finset.sum_const,
    Finset.card_univ, smul_eq_mul] at hfib
  exact hfib.symm

private lemma card_perm_eval_pair_eq {U : Type*} [Fintype U] [DecidableEq U]
    {x₁ x₂ y₁ y₂ : U} (hx : x₁ ≠ x₂) (hy : y₁ ≠ y₂) :
    Fintype.card U * (Fintype.card U - 1) *
        #(Finset.univ.filter fun π : Equiv.Perm U ↦ π x₁ = y₁ ∧ π x₂ = y₂) =
      Fintype.card (Equiv.Perm U) := by
  have heq : ∀ p ∈ (Finset.univ : Finset U).offDiag,
      #(Finset.univ.filter fun π : Equiv.Perm U ↦ (π x₁, π x₂) = p) =
        #(Finset.univ.filter fun π : Equiv.Perm U ↦ π x₁ = y₁ ∧ π x₂ = y₂) := by
    rintro ⟨y₁', y₂'⟩ hp; have hne' := (Finset.mem_offDiag.mp hp).2.2
    let τ₁ := Equiv.swap y₁ y₁'; let σ := Equiv.swap (τ₁ y₂) y₂' * τ₁
    have hτ₁ : τ₁ y₂ ≠ y₁' :=
      fun h ↦ hy (τ₁.injective (h.trans (Equiv.swap_apply_left y₁ y₁').symm)).symm
    have hσ1 : σ y₁ = y₁' := by simp [σ, τ₁, Equiv.swap_apply_of_ne_of_ne hτ₁.symm hne']
    have hσ2 : σ y₂ = y₂' := by simp [σ]
    symm; refine Finset.card_bij (fun π _ ↦ σ * π) (fun π h ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, Prod.ext (by simp [(Finset.mem_filter.mp h).2.1, hσ1])
        (by simp [(Finset.mem_filter.mp h).2.2, hσ2])⟩)
      (fun _ _ _ _ h ↦ mul_left_cancel h) ?_
    intro π' h'; obtain ⟨h1, h2⟩ := Prod.mk.inj (Finset.mem_filter.mp h').2
    exact ⟨σ⁻¹ * π', Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by simp [h1, ← hσ1], by simp [h2, ← hσ2]⟩, by simp⟩
  have hfib := Finset.card_eq_sum_card_fiberwise (f := fun π : Equiv.Perm U ↦ (π x₁, π x₂))
    (s := Finset.univ) (t := (Finset.univ : Finset U).offDiag) fun π _ ↦
      Finset.mem_offDiag.mpr
        ⟨Finset.mem_univ _, Finset.mem_univ _, fun h ↦ hx (π.injective h)⟩
  rw [Finset.card_univ, Finset.sum_congr rfl heq, Finset.sum_const, Finset.offDiag_card,
    Finset.card_univ, smul_eq_mul, ← Nat.mul_sub_one] at hfib
  exact hfib.symm

private lemma mul_card_perm_filter_mem {U : Type*} [Fintype U] [DecidableEq U]
    (A : Finset U) (x : U) :
    Fintype.card U * #(Finset.univ.filter fun π : Equiv.Perm U ↦ π x ∈ A) =
      #A * Fintype.card (Equiv.Perm U) := by
  have hfib := Finset.card_eq_sum_card_fiberwise (f := fun π : Equiv.Perm U ↦ π x)
    (s := Finset.univ.filter fun π : Equiv.Perm U ↦ π x ∈ A) (t := A)
    fun _ hπ ↦ (Finset.mem_filter.mp hπ).2
  have hterm (y : U) (hy : y ∈ A) :
      Fintype.card U *
        #((Finset.univ.filter fun π : Equiv.Perm U ↦ π x ∈ A).filter fun π ↦ π x = y) =
        Fintype.card (Equiv.Perm U) := by
    rw [Finset.filter_filter, Finset.filter_congr (s := Finset.univ)
      (q := fun π : Equiv.Perm U ↦ π x = y) fun _ _ ↦ ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hy, h⟩⟩,
      card_perm_eval_eq]
  rw [hfib, Finset.mul_sum, Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]

private lemma mul_card_perm_filter_pair_mem {U : Type*} [Fintype U] [DecidableEq U]
    (A : Finset U) {x₁ x₂ : U} (hx : x₁ ≠ x₂) :
    Fintype.card U * (Fintype.card U - 1) *
        #(Finset.univ.filter fun π : Equiv.Perm U ↦ π x₁ ∈ A ∧ π x₂ ∈ A) =
      #A * (#A - 1) * Fintype.card (Equiv.Perm U) := by
  have hfib := Finset.card_eq_sum_card_fiberwise (f := fun π : Equiv.Perm U ↦ (π x₁, π x₂))
    (s := Finset.univ.filter fun π : Equiv.Perm U ↦ π x₁ ∈ A ∧ π x₂ ∈ A) (t := A.offDiag)
    fun π h ↦ let ⟨h1, h2⟩ := (Finset.mem_filter.mp h).2
      Finset.mem_offDiag.mpr ⟨h1, h2, fun he ↦ hx (π.injective he)⟩
  have hterm (p : U × U) (hp : p ∈ A.offDiag) :
      Fintype.card U * (Fintype.card U - 1) *
        #((Finset.univ.filter fun π : Equiv.Perm U ↦ π x₁ ∈ A ∧ π x₂ ∈ A).filter fun π ↦
          (π x₁, π x₂) = p) =
        Fintype.card (Equiv.Perm U) := by
    obtain ⟨hp1, hp2, hne⟩ := Finset.mem_offDiag.mp hp
    rw [Finset.filter_filter, Finset.filter_congr (s := Finset.univ)
      (q := fun π : Equiv.Perm U ↦ π x₁ = p.1 ∧ π x₂ = p.2) fun _ _ ↦
        ⟨fun ⟨_, h⟩ ↦ Prod.ext_iff.mp h, fun ⟨h1, h2⟩ ↦ ⟨⟨h1 ▸ hp1, h2 ▸ hp2⟩, Prod.ext h1 h2⟩⟩,
      card_perm_eval_pair_eq hx hne]
  rw [hfib, Finset.mul_sum, Finset.sum_congr rfl hterm, Finset.sum_const, Finset.offDiag_card,
    smul_eq_mul, ← Nat.mul_sub_one]

private lemma hypergeometric_var_alg_bound {m a b P S1 S2 : ℝ} (hm : 2 ≤ m) (hb0 : 0 ≤ b)
    (hb : b ≤ m) (hP : 0 ≤ P) (h1 : S1 = P * a * b / m)
    (h2 : m * (m - 1) * S2 = P * (b * (m - 1) * a + b * (b - 1) * (a * (a - 1)))) :
    S2 - 2 * (a * b / m) * S1 + P * (a * b / m) ^ 2 ≤ P * m / 4 := by
  have hm_pos : 0 < m := by linarith
  have hm1_pos : 0 < m - 1 := by linarith
  have hS2 : S2 = P * (b * (m - 1) * a + b * (b - 1) * (a * (a - 1))) / (m * (m - 1)) :=
    (eq_div_iff (mul_pos hm_pos hm1_pos).ne').mpr (by linarith)
  have hid : S2 - 2 * (a * b / m) * S1 + P * (a * b / m) ^ 2 =
      P * (a * b * (m - a) * (m - b) / (m ^ 2 * (m - 1))) := by rw [h1, hS2]; field_simp; ring
  have hprod : a * b * (m - a) * (m - b) ≤ m ^ 4 / 16 := by
    have haq : a * (m - a) ≤ m ^ 2 / 4 := by nlinarith [sq_nonneg (m - 2 * a)]
    have hbq : b * (m - b) ≤ m ^ 2 / 4 := by nlinarith [sq_nonneg (m - 2 * b)]
    calc a * b * (m - a) * (m - b) = (a * (m - a)) * (b * (m - b)) := by ring
      _ ≤ (m ^ 2 / 4) * (m ^ 2 / 4) :=
          mul_le_mul haq hbq (mul_nonneg hb0 (sub_nonneg.mpr hb)) (by positivity)
      _ = m ^ 4 / 16 := by ring
  have hq : a * b * (m - a) * (m - b) / (m ^ 2 * (m - 1)) ≤ m / 4 := by
    refine (div_le_div_of_nonneg_right hprod (mul_pos (sq_pos_of_pos hm_pos) hm1_pos).le).trans ?_
    rw [div_le_iff₀ (mul_pos (sq_pos_of_pos hm_pos) hm1_pos)]
    nlinarith [mul_nonneg (sq_nonneg m) (mul_nonneg hm_pos.le (by linarith : 0 ≤ 3 * m - 4))]
  rw [hid, mul_div_assoc P m 4]; exact mul_le_mul_of_nonneg_left hq hP

theorem sum_card_filter_perm_eq {U : Type*} [Fintype U] [DecidableEq U] (A B : Finset U) :
    ∑ π : Equiv.Perm U, (#(B.filter fun x ↦ π x ∈ A) : ℝ) =
      (Fintype.card (Equiv.Perm U) : ℝ) * (#A : ℝ) * (#B : ℝ) / (Fintype.card U : ℝ) := by
  rcases Nat.eq_zero_or_pos (Fintype.card U) with hm0 | hm_pos
  · have := Fintype.card_eq_zero_iff.mp hm0; simp [Finset.eq_empty_of_isEmpty B]
  have hnat : Fintype.card U * ∑ π : Equiv.Perm U, #(B.filter fun x ↦ π x ∈ A) =
      #B * (#A * Fintype.card (Equiv.Perm U)) := by
    simp_rw [Finset.card_filter]; rw [Finset.sum_comm, Finset.mul_sum]
    refine (Finset.sum_congr rfl fun x _ ↦ ?_).trans (by rw [Finset.sum_const, smul_eq_mul])
    rw [← Finset.card_filter, mul_card_perm_filter_mem A x]
  have hr : (Fintype.card U : ℝ) * ∑ π : Equiv.Perm U, (#(B.filter fun x ↦ π x ∈ A) : ℝ) =
      (#B : ℝ) * ((#A : ℝ) * (Fintype.card (Equiv.Perm U) : ℝ)) := by exact_mod_cast hnat
  exact (eq_div_iff (Nat.cast_pos.mpr hm_pos).ne').mpr (by linarith)

theorem sum_sq_card_filter_perm_le {U : Type*} [Fintype U] [DecidableEq U] (A B : Finset U) :
    ∑ π : Equiv.Perm U,
        ((#(B.filter fun x ↦ π x ∈ A) : ℝ) - (#A : ℝ) * (#B : ℝ) / (Fintype.card U : ℝ)) ^ 2 ≤
      (Fintype.card (Equiv.Perm U) : ℝ) * (Fintype.card U : ℝ) / 4 := by
  rcases Nat.lt_trichotomy (Fintype.card U) 1 with hm0 | hm1 | hm2
  · have := Fintype.card_eq_zero_iff.mp (by omega : Fintype.card U = 0)
    simp [Finset.eq_empty_of_isEmpty B]
  · have : Subsingleton U := Fintype.card_le_one_iff_subsingleton.mp hm1.le
    have hc (π : Equiv.Perm U) :
        (#(B.filter fun x ↦ π x ∈ A) : ℝ) = (#A : ℝ) * #B / Fintype.card U := by
      rcases A.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
      · simp
      · rcases B.eq_empty_or_nonempty with rfl | ⟨b, hb⟩
        · simp
        · have ha1 : #A = 1 :=
            le_antisymm (hm1 ▸ Finset.card_le_univ A) (Finset.card_pos.mpr ⟨a, ha⟩)
          have hb1 : #B = 1 :=
            le_antisymm (hm1 ▸ Finset.card_le_univ B) (Finset.card_pos.mpr ⟨b, hb⟩)
          have hsub : B.filter (fun x ↦ π x ∈ A) = B :=
            Finset.filter_true_of_mem fun x _ ↦ Subsingleton.elim (π x) a ▸ ha
          rw [hsub, ha1, hb1, hm1]; norm_num
    simp_rw [hc, sub_self, zero_pow two_ne_zero, Finset.sum_const_zero]; positivity
  · have hnat_sq : Fintype.card U * (Fintype.card U - 1) *
          ∑ π : Equiv.Perm U, (#(B.filter fun x ↦ π x ∈ A)) ^ 2 =
        Fintype.card (Equiv.Perm U) *
          (#B * (Fintype.card U - 1) * #A + #B * (#B - 1) * (#A * (#A - 1))) := by
      have hswap : ∑ π : Equiv.Perm U, (#(B.filter fun x ↦ π x ∈ A)) ^ 2 = ∑ x₁ ∈ B, ∑ x₂ ∈ B,
          #(Finset.univ.filter fun π : Equiv.Perm U ↦ π x₁ ∈ A ∧ π x₂ ∈ A) := by
        simp_rw [sq, Finset.card_filter, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x₂ _ ↦ ?_
        refine Finset.sum_congr rfl fun π _ ↦ ?_
        by_cases h1 : π x₁ ∈ A <;> by_cases h2 : π x₂ ∈ A <;> simp [h1, h2]
      rw [hswap, Finset.mul_sum]
      have hrow (x₁ : U) (hx₁ : x₁ ∈ B) : Fintype.card U * (Fintype.card U - 1) *
            (∑ x₂ ∈ B, #(Finset.univ.filter fun π : Equiv.Perm U ↦ π x₁ ∈ A ∧ π x₂ ∈ A)) =
          Fintype.card (Equiv.Perm U) *
            ((Fintype.card U - 1) * #A + (#B - 1) * (#A * (#A - 1))) := by
        rw [← Finset.add_sum_erase B _ hx₁, mul_add, Finset.mul_sum]
        have hd : Fintype.card U * (Fintype.card U - 1) *
            #(Finset.univ.filter fun π : Equiv.Perm U ↦ π x₁ ∈ A ∧ π x₁ ∈ A) =
            Fintype.card (Equiv.Perm U) * ((Fintype.card U - 1) * #A) := by
          simp_rw [and_self]
          calc _ = (Fintype.card U - 1) *
                (Fintype.card U * #(Finset.univ.filter fun π : Equiv.Perm U ↦ π x₁ ∈ A)) := by
                  ring
            _ = _ := by rw [mul_card_perm_filter_mem A x₁]; ring
        have ho : ∑ x₂ ∈ B.erase x₁, Fintype.card U * (Fintype.card U - 1) *
              #(Finset.univ.filter fun π : Equiv.Perm U ↦ π x₁ ∈ A ∧ π x₂ ∈ A) =
            Fintype.card (Equiv.Perm U) * ((#B - 1) * (#A * (#A - 1))) := by
          rw [Finset.sum_congr rfl fun x₂ hx₂ ↦
              mul_card_perm_filter_pair_mem A (Finset.ne_of_mem_erase hx₂).symm,
            Finset.sum_const, Finset.card_erase_of_mem hx₁, smul_eq_mul]; ring
        rw [hd, ho]; ring
      rw [Finset.sum_congr rfl hrow, Finset.sum_const, smul_eq_mul]; ring
    have cast_pred (k : ℕ) (hk : 1 ≤ k) : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      simp [Nat.cast_sub hk]
    have cast_mul_pred (k : ℕ) : ((k * (k - 1) : ℕ) : ℝ) = (k : ℝ) * ((k : ℝ) - 1) := by
      rcases k with _ | k <;> simp
    have hr_sq : (Fintype.card U : ℝ) * ((Fintype.card U : ℝ) - 1) *
          ∑ π : Equiv.Perm U, (#(B.filter fun x ↦ π x ∈ A) : ℝ) ^ 2 =
        (Fintype.card (Equiv.Perm U) : ℝ) *
          ((#B : ℝ) * ((Fintype.card U : ℝ) - 1) * #A + #B * (#B - 1) * (#A * (#A - 1))) := by
      simpa only [Nat.cast_sum, Nat.cast_pow, Nat.cast_mul, Nat.cast_add,
        cast_pred (Fintype.card U) (by omega), cast_mul_pred] using
          congrArg (Nat.cast (R := ℝ)) hnat_sq
    have hsq (x c : ℝ) : (x - c) ^ 2 = x ^ 2 - (2 * c) * x + c ^ 2 := by ring
    simp_rw [hsq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    refine hypergeometric_var_alg_bound (by exact_mod_cast hm2) (Nat.cast_nonneg _)
      (by exact_mod_cast Finset.card_le_univ B) (Nat.cast_nonneg _)
      (sum_card_filter_perm_eq A B) ?_
    simpa only [mul_assoc] using hr_sq

theorem hypergeometric_perm_chebyshev {U : Type*} [Fintype U] [DecidableEq U]
    (A B : Finset U) {t : ℝ} (ht : 0 < t) :
    (#(Finset.univ.filter fun π : Equiv.Perm U ↦
        t ≤ |(#(B.filter fun x ↦ π x ∈ A) : ℝ) - (#A : ℝ) * (#B : ℝ) / (Fintype.card U : ℝ)|) :
        ℝ) / (Fintype.card (Equiv.Perm U) : ℝ) ≤ (Fintype.card U : ℝ) / (4 * t ^ 2) := by
  let S := Finset.univ.filter fun π : Equiv.Perm U ↦
    t ≤ |(#(B.filter fun x ↦ π x ∈ A) : ℝ) - (#A : ℝ) * (#B : ℝ) / (Fintype.card U : ℝ)|
  have hP : (0 : ℝ) < Fintype.card (Equiv.Perm U) := Nat.cast_pos.mpr Fintype.card_pos
  have hsum : t ^ 2 * (#S : ℝ) ≤ ∑ π : Equiv.Perm U,
      ((#(B.filter fun x ↦ π x ∈ A) : ℝ) - (#A : ℝ) * (#B : ℝ) / (Fintype.card U : ℝ)) ^ 2 :=
    (by rw [Finset.sum_const, nsmul_eq_mul]; ring : t ^ 2 * (#S : ℝ) = ∑ _ ∈ S, t ^ 2).trans_le
      ((Finset.sum_le_sum fun π hπ ↦ sq_abs ((#(B.filter fun x ↦ π x ∈ A) : ℝ) - _) ▸
          pow_le_pow_left₀ ht.le (Finset.mem_filter.mp hπ).2 2).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
          fun _ _ _ ↦ sq_nonneg _))
  rw [div_le_div_iff₀ hP (by positivity)]
  nlinarith [hsum.trans (sum_sq_card_filter_perm_le A B)]

end HypergeometricPerm

end Papers.arxiv_2303_16596

end
