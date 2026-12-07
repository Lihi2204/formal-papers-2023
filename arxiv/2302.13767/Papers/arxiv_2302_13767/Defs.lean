module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yujie Du, Philip B. Zhang, "Enumerations of
   some pattern-avoiding Fishburn permutations", arXiv:2302.13767,
   https://arxiv.org/abs/2302.13767v3. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.PermutationPattern.SimionSchmidt
public import Papers.arxiv_2302_13767.Patterns

/-!
# Fishburn Pattern-Avoiding Sets, Classical `231`-Reduction, and Auxiliary Enumerations

Section 1 foundational definitions, structural reduction lemmas, and classical auxiliary
enumerations from Yujie Du and Philip B. Zhang, *On enumeration of pattern-avoiding Fishburn
permutations* (`arXiv:2302.13767v3`, staged in `Fishburn.tex`):

- The pattern-avoiding Fishburn finsets `F_n(σ_1, ..., σ_k)` (`fishburnAvoiding`) and their
  minimum-position refinements `F_n^{(1)}(321, σ_1, ..., σ_k)` (`fishburnAvoidingPos1`) and
  `F_n^{(2)}(321, σ_1, ..., σ_k)` (`fishburnAvoidingPos2`).
- Position-of-minimum dichotomy (`lem_12`), disjoint union partition and cardinality split
  (`card_fishburnAvoiding_perm321_eq_add`), and `F_n^{(1)}` zero-prepending / `1 ⊕ τ` reductions
  (`fishburnAvoidingPos1EquivOfPermZeroNeZero`, `fishburnAvoidingPos1EquivDirectSumOne`).
- Complete proof of the classical `231`-reduction (`lem_classical_pattern`), following the
  extremal-gap `231` diagram argument on regions `A, B, C, D, E, F, G`.
- The four auxiliary Fishburn enumerations deduced via Simion–Schmidt (`lem_321_132`,
  `lem_321_213`, `lem_321_312`, `lem_3142`).

## Main declarations

- `Papers.arxiv_2302_13767.fishburnAvoiding`,
  `Papers.arxiv_2302_13767.fishburnAvoidingPos1`,
  `Papers.arxiv_2302_13767.fishburnAvoidingPos2`: Fishburn pattern-avoiding permutation finsets.
- `Papers.arxiv_2302_13767.zero_eq_zero_or_one_eq_zero_of_isFishburn_of_avoidsPattern_perm321`,
  `Papers.arxiv_2302_13767.lem_12`,
  `Papers.arxiv_2302_13767.disjoint_fishburnAvoidingPos1_pos2`,
  `Papers.arxiv_2302_13767.fishburnAvoiding_perm321_eq_pos1_union_pos2`,
  `Papers.arxiv_2302_13767.card_fishburnAvoiding_perm321_eq_add`: minimum-position dichotomy and
  disjoint partition.
- `Papers.arxiv_2302_13767.fishburnAvoidingPos1EquivOfPermZeroNeZero`,
  `Papers.arxiv_2302_13767.card_fishburnAvoidingPos1_succ_of_perm_zero_ne_zero`,
  `Papers.arxiv_2302_13767.fishburnAvoidingPos1EquivDirectSumOne`,
  `Papers.arxiv_2302_13767.card_fishburnAvoidingPos1_succ_directSum_one`,
  `Papers.arxiv_2302_13767.card_fishburnAvoidingPos1_succ_directSum_one_of_le`: `F_n^{(1)}`
  zero-prepending reductions.
- `Papers.arxiv_2302_13767.exists_adjacent_val_perm231_of_avoidsPattern_perm321`,
  `exists_perm3142_of_isFishburn_of_avoidsPattern_perm321_of_containsPattern_perm231`,
  `Papers.arxiv_2302_13767.lem_classical_pattern`,
  `Papers.arxiv_2302_13767.fishburnAvoiding_perm321_perm3142_perm2143_eq`: classical
  `231`-reduction theorem and set equalities.
- `Papers.arxiv_2302_13767.lem_321_132`, `Papers.arxiv_2302_13767.lem_321_213`,
  `Papers.arxiv_2302_13767.card_fishburnAvoiding_perm321_perm312`,
  `Papers.arxiv_2302_13767.lem_321_312`, `Papers.arxiv_2302_13767.lem_3142`: auxiliary
  Fishburn enumerations.

## Source correspondence

- `Fishburn.tex` (`arXiv:2302.13767v3`):
  - Section 1 (`F_n`, `F_n^{(1)}`, `F_n^{(2)}`, `1 ⊕ τ` reductions):
    `Papers.arxiv_2302_13767.fishburnAvoiding`,
    `Papers.arxiv_2302_13767.fishburnAvoidingPos1`,
    `Papers.arxiv_2302_13767.fishburnAvoidingPos2`,
    `Papers.arxiv_2302_13767.card_fishburnAvoidingPos1_succ_of_perm_zero_ne_zero`,
    `Papers.arxiv_2302_13767.card_fishburnAvoidingPos1_succ_directSum_one`,
    `Papers.arxiv_2302_13767.card_fishburnAvoidingPos1_succ_directSum_one_of_le`.
  - : `Papers.arxiv_2302_13767.lem_12`.
  - : `Papers.arxiv_2302_13767.lem_classical_pattern`.
  - : `Papers.arxiv_2302_13767.lem_321_132`.
  - : `Papers.arxiv_2302_13767.lem_321_213`.
  - : `Papers.arxiv_2302_13767.lem_321_312`,
    `Papers.arxiv_2302_13767.card_fishburnAvoiding_perm321_perm312`.
  - : `Papers.arxiv_2302_13767.lem_3142`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2302_13767

open Equiv
open Equiv.Perm hiding Disjoint

section FishburnAvoidingSets

/-- The finset `F_n(σ_1, ..., σ_k)` of Fishburn permutations of `Fin n` avoiding every pattern in
`pats`. -/
@[expose] def fishburnAvoiding (n : ℕ) (pats : List PatternPerm) : Finset (Perm (Fin n)) :=
  Finset.univ.filter fun ω ↦ ω.IsFishburn ∧ ∀ σ ∈ pats, ω.AvoidsPattern σ

/-- Definitional unfolding of `fishburnAvoiding`. -/
theorem fishburnAvoiding_def (n : ℕ) (pats : List PatternPerm) :
    fishburnAvoiding n pats =
      Finset.univ.filter fun ω ↦ ω.IsFishburn ∧ ∀ σ ∈ pats, ω.AvoidsPattern σ := rfl

@[simp, grind =] theorem mem_fishburnAvoiding {n : ℕ} {pats : List PatternPerm}
    {ω : Perm (Fin n)} :
    ω ∈ fishburnAvoiding n pats ↔ ω.IsFishburn ∧ ∀ σ ∈ pats, ω.AvoidsPattern σ := by
  simp only [fishburnAvoiding_def, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Cons-list membership characterization of `fishburnAvoiding`. -/
theorem mem_fishburnAvoiding_cons {n : ℕ} {σ : PatternPerm} {pats : List PatternPerm}
    {ω : Perm (Fin n)} :
    ω ∈ fishburnAvoiding n (σ :: pats) ↔ ω ∈ fishburnAvoiding n pats ∧ ω.AvoidsPattern σ := by
  simp only [mem_fishburnAvoiding, List.mem_cons, forall_eq_or_imp]; tauto

/-- Singleton-list membership characterization of `fishburnAvoiding`. -/
theorem mem_fishburnAvoiding_singleton {n : ℕ} {σ : PatternPerm} {ω : Perm (Fin n)} :
    ω ∈ fishburnAvoiding n [σ] ↔ ω.IsFishburn ∧ ω.AvoidsPattern σ := by
  simp only [mem_fishburnAvoiding, List.mem_singleton, forall_eq]

/-- Two-pattern list membership characterization of `fishburnAvoiding`. -/
theorem mem_fishburnAvoiding_pair {n : ℕ} {σ₁ σ₂ : PatternPerm} {ω : Perm (Fin n)} :
    ω ∈ fishburnAvoiding n [σ₁, σ₂] ↔
      ω.IsFishburn ∧ ω.AvoidsPattern σ₁ ∧ ω.AvoidsPattern σ₂ := by
  simp only [mem_fishburnAvoiding, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq]

/-- Three-pattern list membership characterization of `fishburnAvoiding`. -/
theorem mem_fishburnAvoiding_triple {n : ℕ} {σ₁ σ₂ σ₃ : PatternPerm} {ω : Perm (Fin n)} :
    ω ∈ fishburnAvoiding n [σ₁, σ₂, σ₃] ↔
      ω.IsFishburn ∧ ω.AvoidsPattern σ₁ ∧ ω.AvoidsPattern σ₂ ∧ ω.AvoidsPattern σ₃ := by
  simp only [mem_fishburnAvoiding, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq]

/-- The finset `F_n^{(1)}(321, σ_1, ..., σ_k)` of `321`- and `pats`-avoiding Fishburn
permutations of `Fin n` whose minimum element `0` lies at position `0`. -/
@[expose] def fishburnAvoidingPos1 (n : ℕ) (pats : List PatternPerm) : Finset (Perm (Fin n)) :=
  (fishburnAvoiding n (PatternPerm.perm321 :: pats)).filter fun ω ↦
    ∃ h : 0 < n, ω ⟨0, h⟩ = ⟨0, h⟩

/-- Definitional unfolding of `fishburnAvoidingPos1`. -/
theorem fishburnAvoidingPos1_def (n : ℕ) (pats : List PatternPerm) :
    fishburnAvoidingPos1 n pats =
      (fishburnAvoiding n (PatternPerm.perm321 :: pats)).filter fun ω ↦
        ∃ h : 0 < n, ω ⟨0, h⟩ = ⟨0, h⟩ := rfl

@[simp, grind =] theorem mem_fishburnAvoidingPos1 {n : ℕ} {pats : List PatternPerm}
    {ω : Perm (Fin n)} :
    ω ∈ fishburnAvoidingPos1 n pats ↔
      ω.IsFishburn ∧ ω.AvoidsPattern PatternPerm.perm321 ∧
        (∀ σ ∈ pats, ω.AvoidsPattern σ) ∧ ∃ h : 0 < n, ω ⟨0, h⟩ = ⟨0, h⟩ := by
  simp only [fishburnAvoidingPos1_def, Finset.mem_filter, mem_fishburnAvoiding,
    List.mem_cons, forall_eq_or_imp, and_assoc]

/-- The finset `F_n^{(2)}(321, σ_1, ..., σ_k)` of `321`- and `pats`-avoiding Fishburn
permutations of `Fin n` whose minimum element `0` lies at position `1`. -/
@[expose] def fishburnAvoidingPos2 (n : ℕ) (pats : List PatternPerm) : Finset (Perm (Fin n)) :=
  (fishburnAvoiding n (PatternPerm.perm321 :: pats)).filter fun ω ↦
    ∃ h : 1 < n, ω ⟨1, h⟩ = ⟨0, Nat.zero_lt_of_lt h⟩

/-- Definitional unfolding of `fishburnAvoidingPos2`. -/
theorem fishburnAvoidingPos2_def (n : ℕ) (pats : List PatternPerm) :
    fishburnAvoidingPos2 n pats =
      (fishburnAvoiding n (PatternPerm.perm321 :: pats)).filter fun ω ↦
        ∃ h : 1 < n, ω ⟨1, h⟩ = ⟨0, Nat.zero_lt_of_lt h⟩ := rfl

@[simp, grind =] theorem mem_fishburnAvoidingPos2 {n : ℕ} {pats : List PatternPerm}
    {ω : Perm (Fin n)} :
    ω ∈ fishburnAvoidingPos2 n pats ↔
      ω.IsFishburn ∧ ω.AvoidsPattern PatternPerm.perm321 ∧
        (∀ σ ∈ pats, ω.AvoidsPattern σ) ∧
        ∃ h : 1 < n, ω ⟨1, h⟩ = ⟨0, Nat.zero_lt_of_lt h⟩ := by
  simp only [fishburnAvoidingPos2_def, Finset.mem_filter, mem_fishburnAvoiding,
    List.mem_cons, forall_eq_or_imp, and_assoc]

/-- Membership equivalence for `fishburnAvoidingPos1` under an explicit positivity witness. -/
theorem mem_fishburnAvoidingPos1_of_pos {n : ℕ} (hn : 0 < n) (pats : List PatternPerm)
    (ω : Perm (Fin n)) :
    ω ∈ fishburnAvoidingPos1 n pats ↔
      ω ∈ fishburnAvoiding n (PatternPerm.perm321 :: pats) ∧ ω ⟨0, hn⟩ = ⟨0, hn⟩ := by
  rw [fishburnAvoidingPos1_def, Finset.mem_filter]
  exact and_congr_right fun _ ↦ ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hn, h⟩⟩

/-- Membership equivalence for `fishburnAvoidingPos2` under `1 < n`. -/
theorem mem_fishburnAvoidingPos2_of_lt {n : ℕ} (h1 : 1 < n) (pats : List PatternPerm)
    (ω : Perm (Fin n)) :
    ω ∈ fishburnAvoidingPos2 n pats ↔
      ω ∈ fishburnAvoiding n (PatternPerm.perm321 :: pats) ∧
        ω ⟨1, h1⟩ = ⟨0, Nat.zero_lt_of_lt h1⟩ := by
  rw [fishburnAvoidingPos2_def, Finset.mem_filter]
  exact and_congr_right fun _ ↦ ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨h1, h⟩⟩

end FishburnAvoidingSets

section Section1LemmasAndPartitions

private lemma prependZero_deleteMin_of_zero {n : ℕ} {ω : Perm (Fin (n + 1))} (h0 : ω 0 = 0) :
    prependZero (deleteMin ω) = ω :=
  congrArg Subtype.val ((prependZeroEquiv n).symm_apply_apply ⟨ω, h0⟩)

/-- In any `321`-avoiding Fishburn permutation `ω` of positive length, the minimum value `0` lies
at position `0` or position `1`. -/
theorem zero_eq_zero_or_one_eq_zero_of_isFishburn_of_avoidsPattern_perm321 {n : ℕ} (hn : 0 < n)
    {ω : Perm (Fin n)} (hf : ω.IsFishburn) (h321 : ω.AvoidsPattern PatternPerm.perm321) :
    ω ⟨0, hn⟩ = ⟨0, hn⟩ ∨ ∃ h1 : 1 < n, ω ⟨1, h1⟩ = ⟨0, hn⟩ := by
  let z : Fin n := ω.symm ⟨0, hn⟩
  by_cases hz0 : z.val = 0
  · left
    have hzeq : z = ⟨0, hn⟩ := Fin.ext hz0
    simpa [z, hzeq] using ω.apply_symm_apply ⟨0, hn⟩
  · by_cases hz1 : z.val = 1
    · right
      have h1 : 1 < n := hz1 ▸ z.isLt
      have hzeq : z = ⟨1, h1⟩ := Fin.ext hz1
      refine ⟨h1, ?_⟩
      simpa [z, hzeq] using ω.apply_symm_apply ⟨0, hn⟩
    · exfalso
      have hz2 : 2 ≤ z.val := by omega
      have hk_lt : 1 < n := by have := z.isLt; omega
      let i : Fin n := ⟨0, hn⟩
      let k : Fin n := ⟨1, hk_lt⟩
      have hik : i < k := Fin.lt_def.mpr Nat.zero_lt_one
      have hkz : k < z := Fin.lt_def.mpr (by dsimp [k]; omega)
      have hωz : ω z = ⟨0, hn⟩ := ω.apply_symm_apply ⟨0, hn⟩
      have hzk_lt : ω z < ω k := by
        have hne : ω z ≠ ω k := fun h ↦ hkz.ne' (ω.injective h)
        rw [hωz] at hne ⊢
        exact Fin.lt_def.mpr (Nat.pos_of_ne_zero fun h0 ↦ hne (Fin.ext h0.symm))
      have hik_val : ω i < ω k := by
        have hne : ω i ≠ ω k := fun h ↦ hik.ne (ω.injective h)
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact hlt
        · exact absurd ⟨hzk_lt, hgt⟩ ((avoidsPattern_perm321_iff ω).mp h321 i k z hik hkz)
      have hi_pos : 0 < (ω i).val := by
        have hne : ω i ≠ ω z := fun h ↦ (hik.trans hkz).ne (ω.injective h)
        rw [hωz] at hne
        exact Nat.pos_of_ne_zero fun h0 ↦ hne (Fin.ext h0)
      let j : Fin n := ω.symm ⟨(ω i).val - 1, by have := (ω i).isLt; omega⟩
      have hj_val : (ω j).val = (ω i).val - 1 := congrArg Fin.val (ω.apply_symm_apply _)
      have hji : ω j < ω i := Fin.lt_def.mpr (by omega)
      have hj_ne_i : j ≠ i := fun h ↦ hji.ne (congrArg ω h)
      have hj_ne_k : j ≠ k := fun h ↦ (hji.trans hik_val).ne (congrArg ω h)
      have hkj : k < j := by
        refine Fin.lt_def.mpr ?_
        have hne0 : j.val ≠ 0 := fun h ↦ hj_ne_i (Fin.ext h)
        have hne1 : j.val ≠ 1 := fun h ↦ hj_ne_k (Fin.ext h)
        dsimp [k]; omega
      exact (isFishburn_iff_forall ω).mp hf i k j rfl hkj hji hik_val (by omega)

/-- Every `321`-avoiding Fishburn permutation `ω` of positive length satisfies `ω(0) = 0` or
`ω(1) = 0` (in 1-indexed notation, `π₁ = 1` or `π₂ = 1`). -/
theorem lem_12 {n : ℕ} (hn : 0 < n) {ω : Perm (Fin n)}
    (hω : ω ∈ fishburnAvoiding n [PatternPerm.perm321]) :
    ω ⟨0, hn⟩ = ⟨0, hn⟩ ∨ ∃ h1 : 1 < n, ω ⟨1, h1⟩ = ⟨0, hn⟩ := by
  rw [mem_fishburnAvoiding_singleton] at hω
  exact zero_eq_zero_or_one_eq_zero_of_isFishburn_of_avoidsPattern_perm321 hn hω.1 hω.2

/-- The sets `F_n^{(1)}(321, pats)` and `F_n^{(2)}(321, pats)` are disjoint. -/
theorem disjoint_fishburnAvoidingPos1_pos2 (n : ℕ) (pats : List PatternPerm) :
    Disjoint (fishburnAvoidingPos1 n pats) (fishburnAvoidingPos2 n pats) := by
  rw [Finset.disjoint_left]
  intro ω h1 h2
  rw [mem_fishburnAvoidingPos1] at h1; rw [mem_fishburnAvoidingPos2] at h2
  rcases h1.2.2.2 with ⟨_, h0⟩; rcases h2.2.2.2 with ⟨_, h1eq⟩
  have hval := congrArg Fin.val (ω.injective (h0.trans h1eq.symm))
  dsimp at hval; omega

/-- For `1 ≤ n`, `F_n(321, pats)` is the union of `F_n^{(1)}(321, pats)` and
`F_n^{(2)}(321, pats)`. -/
theorem fishburnAvoiding_perm321_eq_pos1_union_pos2 {n : ℕ} (hn : 1 ≤ n)
    (pats : List PatternPerm) :
    fishburnAvoiding n (PatternPerm.perm321 :: pats) =
      fishburnAvoidingPos1 n pats ∪ fishburnAvoidingPos2 n pats := by
  ext ω
  rw [Finset.mem_union, mem_fishburnAvoidingPos1, mem_fishburnAvoidingPos2, mem_fishburnAvoiding]
  simp only [List.mem_cons, forall_eq_or_imp]
  constructor
  · rintro ⟨hf, h321, hpats⟩
    rcases zero_eq_zero_or_one_eq_zero_of_isFishburn_of_avoidsPattern_perm321 hn hf h321 with
      h0 | ⟨h1lt, h1eq⟩
    · exact Or.inl ⟨hf, h321, hpats, hn, h0⟩
    · exact Or.inr ⟨hf, h321, hpats, h1lt, h1eq⟩
  · rintro (⟨hf, h321, hpats, _⟩ | ⟨hf, h321, hpats, _⟩) <;> exact ⟨hf, h321, hpats⟩

/-- For `1 ≤ n`, `|F_n(321, pats)| = |F_n^{(1)}(321, pats)| + |F_n^{(2)}(321, pats)|`. -/
theorem card_fishburnAvoiding_perm321_eq_add {n : ℕ} (hn : 1 ≤ n) (pats : List PatternPerm) :
    (fishburnAvoiding n (PatternPerm.perm321 :: pats)).card =
      (fishburnAvoidingPos1 n pats).card + (fishburnAvoidingPos2 n pats).card := by
  rw [fishburnAvoiding_perm321_eq_pos1_union_pos2 hn pats,
    Finset.card_union_of_disjoint (disjoint_fishburnAvoidingPos1_pos2 n pats)]

/-- Bijection between `F_{n+1}^{(1)}(321, pats)` and `F_n(321, pats)` whenever every pattern in
`pats` has nonzero first entry. -/
def fishburnAvoidingPos1EquivOfPermZeroNeZero (n : ℕ) (pats : List PatternPerm)
    (h0 : ∀ σ ∈ pats, (σ.perm ⟨0, σ.size_pos⟩).val ≠ 0) :
    {ω : Perm (Fin (n + 1)) // ω ∈ fishburnAvoidingPos1 (n + 1) pats} ≃
      {τ : Perm (Fin n) // τ ∈ fishburnAvoiding n (PatternPerm.perm321 :: pats)} where
  toFun ω := ⟨deleteMin ω.1, by
    have hmem := mem_fishburnAvoidingPos1.mp ω.2
    have hω0 : ω.1 0 = 0 := by rcases hmem.2.2.2 with ⟨_, h⟩; exact h
    have hpre : prependZero (deleteMin ω.1) = ω.1 := prependZero_deleteMin_of_zero hω0
    have h321_0 : (PatternPerm.perm321.perm ⟨0, PatternPerm.perm321.size_pos⟩).val ≠ 0 := by
      decide
    simp only [mem_fishburnAvoiding, List.mem_cons, forall_eq_or_imp]
    refine ⟨(isFishburn_prependZero_iff _).mp (hpre.symm ▸ hmem.1),
      (avoidsPattern_prependZero_iff_of_perm_zero_ne_zero _ h321_0).mp (hpre.symm ▸ hmem.2.1),
      fun σ hσ ↦ (avoidsPattern_prependZero_iff_of_perm_zero_ne_zero _ (h0 σ hσ)).mp
        (hpre.symm ▸ hmem.2.2.1 σ hσ)⟩⟩
  invFun τ := ⟨prependZero τ.1, by
    have hmem := mem_fishburnAvoiding.mp τ.2
    simp only [List.mem_cons, forall_eq_or_imp] at hmem
    have h321_0 : (PatternPerm.perm321.perm ⟨0, PatternPerm.perm321.size_pos⟩).val ≠ 0 := by
      decide
    rw [mem_fishburnAvoidingPos1]
    exact ⟨(isFishburn_prependZero_iff _).mpr hmem.1,
      (avoidsPattern_prependZero_iff_of_perm_zero_ne_zero _ h321_0).mpr hmem.2.1,
      fun σ hσ ↦ (avoidsPattern_prependZero_iff_of_perm_zero_ne_zero _ (h0 σ hσ)).mpr
        (hmem.2.2 σ hσ),
      Nat.succ_pos n, prependZero_zero τ.1⟩⟩
  left_inv ω := Subtype.ext <| by
    have hω0 : ω.1 0 = 0 := by rcases (mem_fishburnAvoidingPos1.mp ω.2).2.2.2 with ⟨_, h⟩; exact h
    exact prependZero_deleteMin_of_zero hω0
  right_inv τ := Subtype.ext (deleteMin_prependZero τ.1)

@[simp] theorem fishburnAvoidingPos1EquivOfPermZeroNeZero_apply (n : ℕ)
    (pats : List PatternPerm) (h0 : ∀ σ ∈ pats, (σ.perm ⟨0, σ.size_pos⟩).val ≠ 0)
    (ω : {ω : Perm (Fin (n + 1)) // ω ∈ fishburnAvoidingPos1 (n + 1) pats}) :
    (fishburnAvoidingPos1EquivOfPermZeroNeZero n pats h0 ω).1 = deleteMin ω.1 := by rfl

@[simp] theorem fishburnAvoidingPos1EquivOfPermZeroNeZero_symm_apply (n : ℕ)
    (pats : List PatternPerm) (h0 : ∀ σ ∈ pats, (σ.perm ⟨0, σ.size_pos⟩).val ≠ 0)
    (τ : {τ : Perm (Fin n) // τ ∈ fishburnAvoiding n (PatternPerm.perm321 :: pats)}) :
    ((fishburnAvoidingPos1EquivOfPermZeroNeZero n pats h0).symm τ).1 = prependZero τ.1 := by rfl

/-- If every pattern in `pats` has nonzero initial entry, then
`|F_{n+1}^{(1)}(321, pats)| = |F_n(321, pats)|`. -/
theorem card_fishburnAvoidingPos1_succ_of_perm_zero_ne_zero (n : ℕ) (pats : List PatternPerm)
    (h0 : ∀ σ ∈ pats, (σ.perm ⟨0, σ.size_pos⟩).val ≠ 0) :
    (fishburnAvoidingPos1 (n + 1) pats).card =
      (fishburnAvoiding n (PatternPerm.perm321 :: pats)).card := by
  rw [← Fintype.card_coe, ← Fintype.card_coe]
  exact Fintype.card_congr (fishburnAvoidingPos1EquivOfPermZeroNeZero n pats h0)

/-- Bijection between `F_{n+1}^{(1)}(321, 1 ⊕ τ, pats)` and `F_n(321, τ)` whenever every
pattern `σ ∈ pats` either has nonzero first entry and contains `τ`, or contains `1 ⊕ τ`. -/
def fishburnAvoidingPos1EquivDirectSumOne (n : ℕ) (τ : PatternPerm)
    (pats : List PatternPerm)
    (hpats : ∀ σ ∈ pats,
      ((σ.perm ⟨0, σ.size_pos⟩).val ≠ 0 ∧ τ ≤ σ) ∨ PatternPerm.perm1.directSum τ ≤ σ) :
    {ω : Perm (Fin (n + 1)) //
        ω ∈ fishburnAvoidingPos1 (n + 1) (PatternPerm.perm1.directSum τ :: pats)} ≃
      {ρ : Perm (Fin n) // ρ ∈ fishburnAvoiding n [PatternPerm.perm321, τ]} where
  toFun ω := ⟨deleteMin ω.1, by
    have hmem := mem_fishburnAvoidingPos1.mp ω.2
    have hω0 : ω.1 0 = 0 := by rcases hmem.2.2.2 with ⟨_, h⟩; exact h
    have hpre : prependZero (deleteMin ω.1) = ω.1 := prependZero_deleteMin_of_zero hω0
    have h321_0 : (PatternPerm.perm321.perm ⟨0, PatternPerm.perm321.size_pos⟩).val ≠ 0 := by
      decide
    have hdir := hmem.2.2.1 (PatternPerm.perm1.directSum τ) List.mem_cons_self
    rw [mem_fishburnAvoiding_pair]
    exact ⟨(isFishburn_prependZero_iff _).mp (hpre.symm ▸ hmem.1),
      (avoidsPattern_prependZero_iff_of_perm_zero_ne_zero _ h321_0).mp (hpre.symm ▸ hmem.2.1),
      (avoidsPattern_prependZero_directSum_one_iff _ τ).mp (hpre.symm ▸ hdir)⟩⟩
  invFun ρ := ⟨prependZero ρ.1, by
    have hmem := mem_fishburnAvoiding_pair.mp ρ.2
    have h321_0 : (PatternPerm.perm321.perm ⟨0, PatternPerm.perm321.size_pos⟩).val ≠ 0 := by
      decide
    have hdir : (prependZero ρ.1).AvoidsPattern (PatternPerm.perm1.directSum τ) :=
      (avoidsPattern_prependZero_directSum_one_iff _ τ).mpr hmem.2.2
    rw [mem_fishburnAvoidingPos1]
    refine ⟨(isFishburn_prependZero_iff _).mpr hmem.1,
      (avoidsPattern_prependZero_iff_of_perm_zero_ne_zero _ h321_0).mpr hmem.2.1, ?_,
      Nat.succ_pos n, prependZero_zero ρ.1⟩
    intro σ hσ
    rcases List.mem_cons.mp hσ with rfl | hσp
    · exact hdir
    · rcases hpats σ hσp with ⟨h0, hle⟩ | hdle
      · exact (avoidsPattern_prependZero_iff_of_perm_zero_ne_zero _ h0).mpr
          (hmem.2.2.mono_right hle)
      · exact hdir.mono_right hdle⟩
  left_inv ω := Subtype.ext <| by
    have hω0 : ω.1 0 = 0 := by rcases (mem_fishburnAvoidingPos1.mp ω.2).2.2.2 with ⟨_, h⟩; exact h
    exact prependZero_deleteMin_of_zero hω0
  right_inv ρ := Subtype.ext (deleteMin_prependZero ρ.1)

@[simp] theorem fishburnAvoidingPos1EquivDirectSumOne_apply (n : ℕ) (τ : PatternPerm)
    (pats : List PatternPerm)
    (hpats : ∀ σ ∈ pats,
      ((σ.perm ⟨0, σ.size_pos⟩).val ≠ 0 ∧ τ ≤ σ) ∨ PatternPerm.perm1.directSum τ ≤ σ)
    (ω : {ω : Perm (Fin (n + 1)) //
      ω ∈ fishburnAvoidingPos1 (n + 1) (PatternPerm.perm1.directSum τ :: pats)}) :
    (fishburnAvoidingPos1EquivDirectSumOne n τ pats hpats ω).1 = deleteMin ω.1 := by rfl

@[simp] theorem fishburnAvoidingPos1EquivDirectSumOne_symm_apply (n : ℕ)
    (τ : PatternPerm) (pats : List PatternPerm)
    (hpats : ∀ σ ∈ pats,
      ((σ.perm ⟨0, σ.size_pos⟩).val ≠ 0 ∧ τ ≤ σ) ∨ PatternPerm.perm1.directSum τ ≤ σ)
    (ρ : {ρ : Perm (Fin n) // ρ ∈ fishburnAvoiding n [PatternPerm.perm321, τ]}) :
    ((fishburnAvoidingPos1EquivDirectSumOne n τ pats hpats).symm ρ).1 =
      prependZero ρ.1 := by rfl

/-- Direct-sum reduction `|F_{n+1}^{(1)}(321, 1 ⊕ τ)| = |F_n(321, τ)|`. -/
theorem card_fishburnAvoidingPos1_succ_directSum_one (n : ℕ) (τ : PatternPerm) :
    (fishburnAvoidingPos1 (n + 1) [PatternPerm.perm1.directSum τ]).card =
      (fishburnAvoiding n [PatternPerm.perm321, τ]).card := by
  rw [← Fintype.card_coe, ← Fintype.card_coe]
  exact Fintype.card_congr
    (fishburnAvoidingPos1EquivDirectSumOne n τ [] fun _ h ↦ absurd h (by simp))

/-- Direct-sum reduction `|F_{n+1}^{(1)}(321, 1 ⊕ τ, σ₂)| = |F_n(321, τ)|` when `σ₂` has nonzero
initial entry and contains `τ`. -/
theorem card_fishburnAvoidingPos1_succ_directSum_one_of_le (n : ℕ) (τ σ₂ : PatternPerm)
    (h0 : (σ₂.perm ⟨0, σ₂.size_pos⟩).val ≠ 0) (hle : τ ≤ σ₂) :
    (fishburnAvoidingPos1 (n + 1) [PatternPerm.perm1.directSum τ, σ₂]).card =
      (fishburnAvoiding n [PatternPerm.perm321, τ]).card := by
  rw [← Fintype.card_coe, ← Fintype.card_coe]
  exact Fintype.card_congr
    (fishburnAvoidingPos1EquivDirectSumOne n τ [σ₂] fun σ hσ ↦ by
      rw [List.mem_singleton.mp hσ]; exact Or.inl ⟨h0, hle⟩)

end Section1LemmasAndPartitions

section ClassicalReduction

/-- Any `231`-occurrence in a `321`-avoiding permutation `ω` can be refined to a triple
`a < b < c` with `ω c < ω a < ω b` and `(ω a).val = (ω c).val + 1`. -/
theorem exists_adjacent_val_perm231_of_avoidsPattern_perm321 {n : ℕ} {ω : Perm (Fin n)}
    (h321 : ω.AvoidsPattern PatternPerm.perm321)
    (h231 : ω.ContainsPattern PatternPerm.perm231) :
    ∃ a b c : Fin n, a < b ∧ b < c ∧ ω c < ω a ∧ ω a < ω b ∧ (ω a).val = (ω c).val + 1 := by
  obtain ⟨a₀, b₀, c₀, ha₀b₀, hb₀c₀, hc₀a₀, ha₀b₀v⟩ :=
    (containsPattern_perm231_iff ω).mp h231
  let S : Finset (Fin n × Fin n × Fin n) := Finset.univ.filter fun t ↦
    t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧ ω t.2.2 < ω t.1 ∧ ω t.1 < ω t.2.1
  have hne : S.Nonempty :=
    ⟨(a₀, b₀, c₀), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha₀b₀, hb₀c₀, hc₀a₀, ha₀b₀v⟩⟩
  obtain ⟨⟨a, b, c⟩, hmem, hmin⟩ := S.exists_min_image (fun t ↦ (ω t.1).val - (ω t.2.2).val) hne
  rcases Finset.mem_filter.mp hmem with ⟨_, hab, hbc, hca, habv⟩
  refine ⟨a, b, c, hab, hbc, hca, habv, ?_⟩
  by_contra hne_succ
  have hca_val : (ω c).val < (ω a).val := hca
  have hmid_lt : (ω c).val + 1 < (ω a).val := by omega
  let x : Fin n := ω.symm ⟨(ω c).val + 1, by have := (ω a).isLt; omega⟩
  have hx_val : (ω x).val = (ω c).val + 1 := congrArg Fin.val (ω.apply_symm_apply _)
  have hcx : ω c < ω x := Fin.lt_def.mpr (by omega)
  have hxa : ω x < ω a := Fin.lt_def.mpr (by omega)
  have hxb : ω x < ω b := hxa.trans habv
  have hx_ne_a : x ≠ a := fun h ↦ hxa.ne (congrArg ω h)
  have hx_ne_c : x ≠ c := fun h ↦ hcx.ne' (congrArg ω h)
  rcases lt_or_gt_of_ne hx_ne_a with hxa_pos | hax_pos
  · have hle := hmin (x, b, c) (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hxa_pos.trans hab, hbc, hcx, hxb⟩)
    dsimp only at hle; omega
  · rcases lt_or_gt_of_ne hx_ne_c with hxc_pos | hcx_pos
    · exact (avoidsPattern_perm321_iff ω).mp h321 a x c hax_pos hxc_pos ⟨hcx, hxa⟩
    · have hle := hmin (a, b, x) (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hab, hbc.trans hcx_pos, hxa, habv⟩)
      dsimp only at hle; omega

/-- Any `231`-occurrence in a `321`-avoiding Fishburn permutation `ω` yields a `3142` quadruple
`a < k < b < c` with `k.val = a.val + 1` and `ω k < ω c < ω a < ω b`. -/
theorem exists_perm3142_of_isFishburn_of_avoidsPattern_perm321_of_containsPattern_perm231
    {n : ℕ} {ω : Perm (Fin n)} (hf : ω.IsFishburn)
    (h321 : ω.AvoidsPattern PatternPerm.perm321)
    (h231 : ω.ContainsPattern PatternPerm.perm231) :
    ∃ a k b c : Fin n,
      a < k ∧ k < b ∧ b < c ∧ ω k < ω c ∧ ω c < ω a ∧ ω a < ω b := by
  obtain ⟨a, b, c, hab, hbc, hca, habv, hsucc⟩ :=
    exists_adjacent_val_perm231_of_avoidsPattern_perm321 h321 h231
  have hak_lt : a.val + 1 < n := by
    have h1 : a.val < b.val := hab
    have h2 : b.val < n := b.isLt
    omega
  let k : Fin n := ⟨a.val + 1, hak_lt⟩
  have hak : a < k := Fin.lt_def.mpr (by dsimp [k]; omega)
  have hkb_le : k ≤ b := Fin.le_def.mpr (by have : a.val < b.val := hab; dsimp [k]; omega)
  rcases eq_or_lt_of_le hkb_le with rfl | hkb
  · exact absurd hsucc ((isFishburn_iff_forall ω).mp hf a k c rfl hbc hca habv)
  · have hkc : k < c := hkb.trans hbc
    have hne_c : k ≠ c := hkc.ne
    have hk_ne_v : ω k ≠ ω c := fun h ↦ hne_c (ω.injective h)
    have hne_a : k ≠ a := hak.ne'
    have hk_ne_a : ω k ≠ ω a := fun h ↦ hne_a (ω.injective h)
    rcases lt_or_gt_of_ne hk_ne_a with hka | hakv
    · have hkc_lt : ω k < ω c := by
        rcases lt_or_gt_of_ne hk_ne_v with hlt | hgt
        · exact hlt
        · have h1 : (ω c).val < (ω k).val := hgt
          have h2 : (ω k).val < (ω a).val := hka
          omega
      exact ⟨a, k, b, c, hak, hkb, hbc, hkc_lt, hca, habv⟩
    · exact absurd hsucc ((isFishburn_iff_forall ω).mp hf a k c rfl hkc hca hakv)

/-- Every `321`- and `3142`-avoiding Fishburn permutation avoids `231`. -/
theorem avoidsPattern_perm231_of_isFishburn_of_avoidsPattern_perm321_of_perm3142
    {n : ℕ} {ω : Perm (Fin n)} (hf : ω.IsFishburn)
    (h321 : ω.AvoidsPattern PatternPerm.perm321)
    (h3142 : ω.AvoidsPattern PatternPerm.perm3142) :
    ω.AvoidsPattern PatternPerm.perm231 := by
  rw [avoidsPattern_iff]
  intro h231
  obtain ⟨a, k, b, c, hak, hkb, hbc, hkc, hca, habv⟩ :=
    exists_perm3142_of_isFishburn_of_avoidsPattern_perm321_of_containsPattern_perm231 hf h321 h231
  exact (avoidsPattern_perm3142_iff ω).mp h3142 a k b c hak hkb hbc ⟨hkc, hca, habv⟩

/-- Every `321`- and `132`-avoiding Fishburn permutation avoids `231`. -/
theorem avoidsPattern_perm231_of_isFishburn_of_avoidsPattern_perm321_of_perm132
    {n : ℕ} {ω : Perm (Fin n)} (hf : ω.IsFishburn)
    (h321 : ω.AvoidsPattern PatternPerm.perm321)
    (h132 : ω.AvoidsPattern PatternPerm.perm132) :
    ω.AvoidsPattern PatternPerm.perm231 :=
  avoidsPattern_perm231_of_isFishburn_of_avoidsPattern_perm321_of_perm3142 hf h321
    (h132.mono_right perm132_le_perm3142)

/-- Every `321`- and `213`-avoiding Fishburn permutation avoids `231`. -/
theorem avoidsPattern_perm231_of_isFishburn_of_avoidsPattern_perm321_of_perm213
    {n : ℕ} {ω : Perm (Fin n)} (hf : ω.IsFishburn)
    (h321 : ω.AvoidsPattern PatternPerm.perm321)
    (h213 : ω.AvoidsPattern PatternPerm.perm213) :
    ω.AvoidsPattern PatternPerm.perm231 :=
  avoidsPattern_perm231_of_isFishburn_of_avoidsPattern_perm321_of_perm3142 hf h321
    (h213.mono_right perm213_le_perm3142)

/-- Every `321`- and `312`-avoiding Fishburn permutation avoids `231`. -/
theorem avoidsPattern_perm231_of_isFishburn_of_avoidsPattern_perm321_of_perm312
    {n : ℕ} {ω : Perm (Fin n)} (hf : ω.IsFishburn)
    (h321 : ω.AvoidsPattern PatternPerm.perm321)
    (h312 : ω.AvoidsPattern PatternPerm.perm312) :
    ω.AvoidsPattern PatternPerm.perm231 :=
  avoidsPattern_perm231_of_isFishburn_of_avoidsPattern_perm321_of_perm3142 hf h321
    (h312.mono_right perm312_le_perm3142)

/-- For any `σ ∈ {perm132, perm213, perm312, perm3142}`, every `321`- and `σ`-avoiding Fishburn
permutation avoids `231`. -/
theorem avoidsPattern_perm231_of_isFishburn_of_avoidsPattern_perm321_of_mem
    {n : ℕ} {ω : Perm (Fin n)} {σ : PatternPerm}
    (hσ : σ ∈ ({PatternPerm.perm132, PatternPerm.perm213,
      PatternPerm.perm312, PatternPerm.perm3142} : Finset PatternPerm))
    (hf : ω.IsFishburn) (h321 : ω.AvoidsPattern PatternPerm.perm321)
    (hωσ : ω.AvoidsPattern σ) : ω.AvoidsPattern PatternPerm.perm231 := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hσ
  rcases hσ with rfl | rfl | rfl | rfl
  · exact avoidsPattern_perm231_of_isFishburn_of_avoidsPattern_perm321_of_perm132 hf h321 hωσ
  · exact avoidsPattern_perm231_of_isFishburn_of_avoidsPattern_perm321_of_perm213 hf h321 hωσ
  · exact avoidsPattern_perm231_of_isFishburn_of_avoidsPattern_perm321_of_perm312 hf h321 hωσ
  · exact avoidsPattern_perm231_of_isFishburn_of_avoidsPattern_perm321_of_perm3142 hf h321 hωσ

/-- Under `σ`-avoidance for `σ ∈ {perm132, perm213, perm312, perm3142}`, being Fishburn and
avoiding `321` is equivalent to avoiding `231` and `321`. -/
theorem isFishburn_and_avoids_perm321_iff_avoids_perm231_of_mem {n : ℕ} (ω : Perm (Fin n))
    {σ : PatternPerm}
    (hσ : σ ∈ ({PatternPerm.perm132, PatternPerm.perm213,
      PatternPerm.perm312, PatternPerm.perm3142} : Finset PatternPerm))
    (hωσ : ω.AvoidsPattern σ) :
    (ω.IsFishburn ∧ ω.AvoidsPattern PatternPerm.perm321) ↔
      (ω.AvoidsPattern PatternPerm.perm231 ∧ ω.AvoidsPattern PatternPerm.perm321) :=
  ⟨fun ⟨hf, h321⟩ ↦
      ⟨avoidsPattern_perm231_of_isFishburn_of_avoidsPattern_perm321_of_mem hσ hf h321 hωσ, h321⟩,
   fun ⟨h231, h321⟩ ↦ ⟨isFishburn_of_avoidsPattern_perm231 h231, h321⟩⟩

/-- Pointwise equivalence between Fishburn `(321, σ)`-avoidance and `(231, 321, σ)`-avoidance for
`σ ∈ {perm132, perm213, perm312, perm3142}`. -/
theorem isFishburn_and_avoids_perm321_and_avoids_iff_of_mem {n : ℕ} (ω : Perm (Fin n))
    {σ : PatternPerm}
    (hσ : σ ∈ ({PatternPerm.perm132, PatternPerm.perm213,
      PatternPerm.perm312, PatternPerm.perm3142} : Finset PatternPerm)) :
    (ω.IsFishburn ∧ ω.AvoidsPattern PatternPerm.perm321 ∧ ω.AvoidsPattern σ) ↔
      (ω.AvoidsPattern PatternPerm.perm231 ∧ ω.AvoidsPattern PatternPerm.perm321 ∧
        ω.AvoidsPattern σ) :=
  ⟨fun ⟨hf, h321, hωσ⟩ ↦
      ⟨avoidsPattern_perm231_of_isFishburn_of_avoidsPattern_perm321_of_mem hσ hf h321 hωσ,
        h321, hωσ⟩,
   fun ⟨h231, h321, hωσ⟩ ↦ ⟨isFishburn_of_avoidsPattern_perm231 h231, h321, hωσ⟩⟩

/-- `Finset.filter` equality for `σ ∈ {perm132, perm213, perm312, perm3142}` equating Fishburn
`(321, σ)`-avoiding permutations with `(231, 321, σ)`-avoiding permutations. -/
theorem filter_isFishburn_avoids_perm321_eq_of_mem (n : ℕ) {σ : PatternPerm}
    (hσ : σ ∈ ({PatternPerm.perm132, PatternPerm.perm213,
      PatternPerm.perm312, PatternPerm.perm3142} : Finset PatternPerm)) :
    Finset.univ.filter (fun ω : Perm (Fin n) ↦
        ω.IsFishburn ∧ ω.AvoidsPattern PatternPerm.perm321 ∧ ω.AvoidsPattern σ) =
      Finset.univ.filter (fun ω : Perm (Fin n) ↦
        ω.AvoidsPattern PatternPerm.perm231 ∧ ω.AvoidsPattern PatternPerm.perm321 ∧
          ω.AvoidsPattern σ) := by
  ext ω
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact isFishburn_and_avoids_perm321_and_avoids_iff_of_mem ω hσ

/-- `Finset.filter` equality for `σ = 132`. -/
theorem filter_isFishburn_avoids_perm321_perm132_eq (n : ℕ) :
    Finset.univ.filter (fun ω : Perm (Fin n) ↦
        ω.IsFishburn ∧ ω.AvoidsPattern PatternPerm.perm321 ∧
          ω.AvoidsPattern PatternPerm.perm132) =
      Finset.univ.filter (fun ω : Perm (Fin n) ↦
        ω.AvoidsPattern PatternPerm.perm231 ∧ ω.AvoidsPattern PatternPerm.perm321 ∧
          ω.AvoidsPattern PatternPerm.perm132) :=
  filter_isFishburn_avoids_perm321_eq_of_mem n (by decide)

/-- `Finset.filter` equality for `σ = 213`. -/
theorem filter_isFishburn_avoids_perm321_perm213_eq (n : ℕ) :
    Finset.univ.filter (fun ω : Perm (Fin n) ↦
        ω.IsFishburn ∧ ω.AvoidsPattern PatternPerm.perm321 ∧
          ω.AvoidsPattern PatternPerm.perm213) =
      Finset.univ.filter (fun ω : Perm (Fin n) ↦
        ω.AvoidsPattern PatternPerm.perm231 ∧ ω.AvoidsPattern PatternPerm.perm321 ∧
          ω.AvoidsPattern PatternPerm.perm213) :=
  filter_isFishburn_avoids_perm321_eq_of_mem n (by decide)

/-- `Finset.filter` equality for `σ = 312`. -/
theorem filter_isFishburn_avoids_perm321_perm312_eq (n : ℕ) :
    Finset.univ.filter (fun ω : Perm (Fin n) ↦
        ω.IsFishburn ∧ ω.AvoidsPattern PatternPerm.perm321 ∧
          ω.AvoidsPattern PatternPerm.perm312) =
      Finset.univ.filter (fun ω : Perm (Fin n) ↦
        ω.AvoidsPattern PatternPerm.perm231 ∧ ω.AvoidsPattern PatternPerm.perm321 ∧
          ω.AvoidsPattern PatternPerm.perm312) :=
  filter_isFishburn_avoids_perm321_eq_of_mem n (by decide)

/-- `Finset.filter` equality for `σ = 3142`: since `231 ≤ 3142`, Fishburn `(321, 3142)`-avoidance
collapses to `(231, 321)`-avoidance. -/
theorem filter_isFishburn_avoids_perm321_perm3142_eq (n : ℕ) :
    Finset.univ.filter (fun ω : Perm (Fin n) ↦
        ω.IsFishburn ∧ ω.AvoidsPattern PatternPerm.perm321 ∧
          ω.AvoidsPattern PatternPerm.perm3142) =
      Finset.univ.filter (fun ω : Perm (Fin n) ↦
        ω.AvoidsPattern PatternPerm.perm231 ∧ ω.AvoidsPattern PatternPerm.perm321) := by
  ext ω
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun ⟨hf, h321, h3142⟩ ↦
      ⟨avoidsPattern_perm231_of_isFishburn_of_avoidsPattern_perm321_of_perm3142 hf h321 h3142,
        h321⟩,
    fun ⟨h231, h321⟩ ↦
      ⟨isFishburn_of_avoidsPattern_perm231 h231, h321, h231.mono_right perm231_le_perm3142⟩⟩

/-- `Finset.filter` equality for `(321, 3142, 2143)`-avoiding Fishburn permutations. -/
theorem filter_isFishburn_avoids_perm321_perm3142_perm2143_eq (n : ℕ) :
    Finset.univ.filter (fun ω : Perm (Fin n) ↦
        ω.IsFishburn ∧ ω.AvoidsPattern PatternPerm.perm321 ∧
          ω.AvoidsPattern PatternPerm.perm3142 ∧ ω.AvoidsPattern PatternPerm.perm2143) =
      Finset.univ.filter (fun ω : Perm (Fin n) ↦
        ω.AvoidsPattern PatternPerm.perm231 ∧ ω.AvoidsPattern PatternPerm.perm321 ∧
          ω.AvoidsPattern PatternPerm.perm2143) := by
  ext ω
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun ⟨hf, h321, h3142, h2143⟩ ↦
      ⟨avoidsPattern_perm231_of_isFishburn_of_avoidsPattern_perm321_of_perm3142 hf h321 h3142,
        h321, h2143⟩,
    fun ⟨h231, h321, h2143⟩ ↦
      ⟨isFishburn_of_avoidsPattern_perm231 h231, h321,
        h231.mono_right perm231_le_perm3142, h2143⟩⟩

/-- `fishburnAvoiding` set equality `F_n(321, 3142, 2143) = S_n(231, 321, 2143)`. -/
theorem fishburnAvoiding_perm321_perm3142_perm2143_eq (n : ℕ) :
    fishburnAvoiding n [PatternPerm.perm321, PatternPerm.perm3142, PatternPerm.perm2143] =
      Finset.univ.filter fun ω : Perm (Fin n) ↦
        ω.AvoidsPattern PatternPerm.perm231 ∧ ω.AvoidsPattern PatternPerm.perm321 ∧
          ω.AvoidsPattern PatternPerm.perm2143 := by
  rw [← filter_isFishburn_avoids_perm321_perm3142_perm2143_eq n]
  ext ω
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_fishburnAvoiding_triple]

/-- For each `σ ∈ {132, 213, 312, 3142}`, the Fishburn `(321, σ)`-avoiding set `F_n(321, σ)`
coincides with the classical `(231, 321, σ)`-avoiding set `S_n(231, 321, σ)`. -/
theorem lem_classical_pattern (n : ℕ) {σ : PatternPerm}
    (hσ : σ ∈ ({PatternPerm.perm132, PatternPerm.perm213,
      PatternPerm.perm312, PatternPerm.perm3142} : Finset PatternPerm)) :
    fishburnAvoiding n [PatternPerm.perm321, σ] =
      Finset.univ.filter fun ω : Perm (Fin n) ↦
        ω.AvoidsPattern PatternPerm.perm231 ∧ ω.AvoidsPattern PatternPerm.perm321 ∧
          ω.AvoidsPattern σ := by
  rw [← filter_isFishburn_avoids_perm321_eq_of_mem n hσ]
  ext ω; simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_fishburnAvoiding_pair]

end ClassicalReduction

section AuxiliaryEnumerations

/-- For `1 ≤ n`, `|F_n(321, 132)| = n`. -/
theorem lem_321_132 {n : ℕ} (hn : 1 ≤ n) :
    (fishburnAvoiding n [PatternPerm.perm321, PatternPerm.perm132]).card = n := by
  rw [lem_classical_pattern n (by decide)]
  exact card_avoids_perm231_perm321_perm132 hn

/-- For `1 ≤ n`, `|F_n(321, 213)| = n`. -/
theorem lem_321_213 {n : ℕ} (hn : 1 ≤ n) :
    (fishburnAvoiding n [PatternPerm.perm321, PatternPerm.perm213]).card = n := by
  rw [lem_classical_pattern n (by decide)]
  exact card_avoids_perm231_perm321_perm213 hn

/-- For all `n : ℕ`, `|F_n(321, 312)| = Nat.fib (n + 1)`, matching the shifted Fibonacci sequence
`F_0 = F_1 = 1, F_n = F_{n-1} + F_{n-2}`. -/
theorem card_fishburnAvoiding_perm321_perm312 (n : ℕ) :
    (fishburnAvoiding n [PatternPerm.perm321, PatternPerm.perm312]).card = Nat.fib (n + 1) := by
  rw [lem_classical_pattern n (by decide)]
  exact card_avoids_perm231_perm321_perm312 n

/-- For `2 ≤ n`, `|F_n(321, 312)| = Nat.fib (n + 1)`. -/
theorem lem_321_312 {n : ℕ} (hn : 2 ≤ n) :
    (fishburnAvoiding n [PatternPerm.perm321, PatternPerm.perm312]).card = Nat.fib (n + 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact card_fishburnAvoiding_perm321_perm312 (m + 2)

/-- For `1 ≤ n`, `|F_n(321, 3142)| = 2 ^ (n - 1)`. -/
theorem lem_3142 {n : ℕ} (hn : 1 ≤ n) :
    (fishburnAvoiding n [PatternPerm.perm321, PatternPerm.perm3142]).card = 2 ^ (n - 1) := by
  rw [lem_classical_pattern n (by decide)]
  have hsub :
      (Finset.univ.filter fun ω : Perm (Fin n) ↦
          ω.AvoidsPattern PatternPerm.perm231 ∧ ω.AvoidsPattern PatternPerm.perm321 ∧
            ω.AvoidsPattern PatternPerm.perm3142) =
        Finset.univ.filter fun ω : Perm (Fin n) ↦
          ω.AvoidsPattern PatternPerm.perm231 ∧ ω.AvoidsPattern PatternPerm.perm321 := by
    ext ω; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨h231, h321, _⟩ ↦ ⟨h231, h321⟩,
      fun ⟨h231, h321⟩ ↦ ⟨h231, h321, h231.mono_right perm231_le_perm3142⟩⟩
  rw [hsub]
  exact card_avoids_perm231_perm321 hn

end AuxiliaryEnumerations

section NonVacuityAndSharpnessWitnesses

/-- Non-vacuity and concrete evaluation witnesses on the paper patterns and small `F_n` sets. -/
theorem paper_defs_witnesses :
    (fishburnAvoiding 4 [PatternPerm.perm321, PatternPerm.perm1243]).card = 8 ∧
      (fishburnAvoidingPos1 4 [PatternPerm.perm1243]).card = 3 ∧
      (fishburnAvoidingPos2 4 [PatternPerm.perm1243]).card = 5 ∧
      (fishburnAvoiding 4 [PatternPerm.perm321, PatternPerm.perm132]).card = 4 ∧
      (fishburnAvoiding 4 [PatternPerm.perm321, PatternPerm.perm213]).card = 4 ∧
      (fishburnAvoiding 4 [PatternPerm.perm321, PatternPerm.perm312]).card = 5 ∧
      (fishburnAvoiding 4 [PatternPerm.perm321, PatternPerm.perm3142]).card = 8 ∧
      (perm14253.perm : Perm (Fin 5)).ContainsPattern perm14253 ∧
      (1 : Perm (Fin 5)).AvoidsPattern perm14253 := by
  decide

/-- Sharpness witnesses for the classical `231`-reduction: `3142` in `S_4` is Fishburn and avoids
`321` yet contains `231`, while `231` in `S_3` avoids `321`, `132`, `213`, `312`, and `3142` yet
is not Fishburn. -/
theorem perm3142_sharpness_witness :
    (PatternPerm.perm3142.perm : Perm (Fin 4)).IsFishburn ∧
      (PatternPerm.perm3142.perm : Perm (Fin 4)).AvoidsPattern PatternPerm.perm321 ∧
      (PatternPerm.perm3142.perm : Perm (Fin 4)).ContainsPattern PatternPerm.perm231 ∧
      (PatternPerm.perm231.perm : Perm (Fin 3)).AvoidsPattern PatternPerm.perm321 ∧
      (PatternPerm.perm231.perm : Perm (Fin 3)).AvoidsPattern PatternPerm.perm132 ∧
      (PatternPerm.perm231.perm : Perm (Fin 3)).AvoidsPattern PatternPerm.perm213 ∧
      (PatternPerm.perm231.perm : Perm (Fin 3)).AvoidsPattern PatternPerm.perm312 ∧
      (PatternPerm.perm231.perm : Perm (Fin 3)).AvoidsPattern PatternPerm.perm3142 ∧
      ¬ (PatternPerm.perm231.perm : Perm (Fin 3)).IsFishburn := by
  decide

end NonVacuityAndSharpnessWitnesses

end Papers.arxiv_2302_13767
