module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julián C. Cano, Carlos A. Di Prisco,
   "Topological games in Ramsey spaces", arXiv:2305.09611 (v2),
   https://arxiv.org/abs/2305.09611v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.SetTheory.Ramsey.TopologicalRamseySpace.StrictFinitization
public import PaperLib.Combinatorics.Ramsey.InfiniteRamsey

/-!
# Ramsey Property on the Ellentuck Space

Formalization of Section 2 ("Ramsey property on Ellentuck space") of Julián C. Cano and
Carlos A. Di Prisco, "Topological games in Ramsey spaces" (`arXiv:2305.09611v2`), under standard
Lean axioms:

1. **Infinite Ramsey's theorem (`ramsey_theorem`)**: finite-cover homogeneity for `k`-element
   subsets of `ℕ`.
2. **Ellentuck basic open sets (`paperBasicOpen`)**: `[s, B] = {A ∈ [ℕ]^∞ | A ⊆ B ∧ s ⊑ A}` and
   exact identification with `TopologicalRamseySpace.matSet` and `ellentuckSet`.
3. **Ramsey and Ramsey-null subsets (`IsPaperRamsey`, `IsPaperRamseyNull`)**: equivalences with
   `TopologicalRamseySpace.IsCompletelyRamsey`, `TopologicalRamseySpace.IsRamseyNull`, and
   `TopologicalRamseySpace.HasAbstractBaire`.
4. **Ellentuck's theorem (`ellentuck_theorem_part1`, `ellentuck_theorem_part2`,
   `ellentuck_theorem_part3`)**: topological characterization of Ramsey-null and Ramsey sets via
   the Ellentuck topology and finite Baire-measurable partition homogeneity.
5. **The Kastanas game (`KastanasGame`)**: legal histories, legal strategies for Players I and II,
   legal runs, strictly increasing index sequence `n`, initial-segment outcome
   `N_∞ = s ∪ range n`, winning strategies, determinacy, exclusivity, and concrete inhabited run
   witnesses.
-/

public section

namespace Papers.arxiv_2305_09611

open Descriptive PaperLib.SetTheory.Ramsey PaperLib.SetTheory.Ramsey.TopologicalRamseySpace Set
  TopologicalSpace

/-! ### 1. Infinite Ramsey's Theorem and Ellentuck Basic Sets -/

section RamseyAndBasicSets

/-- Infinite Ramsey's theorem in finite-cover form: every finite cover of `[ℕ]^n` admits an
infinite monochromatic subset `H : InfSubNat`. -/
theorem ramsey_theorem {n k : ℕ} (hn : n ≠ 0) (hk : k ≠ 0) {G : Fin k → Set (Finset ℕ)}
    (hcov : (⋃ i : Fin k, G i) = Finset.kSubsets (Set.univ : Set ℕ) n) :
    ∃ (H : InfSubNat) (i : Fin k), Finset.kSubsets (H : Set ℕ) n ⊆ G i := by
  cases n with
  | zero => exact absurd rfl hn
  | succ _ =>
    cases k with
    | zero => exact absurd rfl hk
    | succ _ =>
      obtain ⟨Y, hYinf, i, hsub⟩ :=
        Finset.exists_infinite_kSubsets_subset_univ G hcov.symm.subset
      exact ⟨⟨Y, hYinf⟩, i, hsub⟩

/-- Basic Ellentuck set `[s, B] = {A ∈ InfSubNat | (A : Set ℕ) ⊆ B ∧ IsNatInitialSegment s A}`. -/
def paperBasicOpen (s : Finset ℕ) (B : InfSubNat) : Set InfSubNat :=
  {A : InfSubNat | (A : Set ℕ) ⊆ ↑B ∧ IsNatInitialSegment s ↑A}

/-- Definitional equality for `paperBasicOpen`. -/
lemma paperBasicOpen_def (s : Finset ℕ) (B : InfSubNat) :
    paperBasicOpen s B = {A : InfSubNat | (A : Set ℕ) ⊆ ↑B ∧ IsNatInitialSegment s ↑A} := by
  rfl

/-- Membership characterization for `paperBasicOpen`. -/
@[simp, grind =]
lemma mem_paperBasicOpen_iff {s : Finset ℕ} {B A : InfSubNat} :
    A ∈ paperBasicOpen s B ↔ (A : Set ℕ) ⊆ ↑B ∧ IsNatInitialSegment s ↑A := by rfl

/-- `paperBasicOpen s B` agrees unconditionally with `matSet s B` on `InfSubNat`. -/
theorem paperBasicOpen_eq_matSet (s : Finset ℕ) (B : InfSubNat) :
    paperBasicOpen s B = matSet s B := by
  rw [matSet_infSubNat_eq]
  ext A
  simp only [mem_paperBasicOpen_iff, Set.mem_ofPred_eq]
  exact and_comm

/-- When `(s : Set ℕ) ⊆ B`, `paperBasicOpen s B` equals `ellentuckSet s B`. -/
theorem paperBasicOpen_eq_ellentuckSet_of_subset {s : Finset ℕ} {B : InfSubNat}
    (hsB : (s : Set ℕ) ⊆ ↑B) :
    paperBasicOpen s B = ellentuckSet s B := by
  ext A
  simp only [mem_paperBasicOpen_iff, mem_ellentuckSet_iff]
  exact and_comm.trans (and_congr_right fun _ ↦
    ⟨fun h ↦ Set.sdiff_subset.trans h,
     fun h ↦ (Set.sdiff_subset_iff.mp h).trans (Set.union_subset hsB Set.Subset.rfl)⟩)

/-- When `¬ (s : Set ℕ) ⊆ B`, `paperBasicOpen s B` is empty. -/
theorem paperBasicOpen_eq_empty_of_not_subset {s : Finset ℕ} {B : InfSubNat}
    (hsB : ¬ (s : Set ℕ) ⊆ ↑B) :
    paperBasicOpen s B = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro A hA
  obtain ⟨hAB, hAs⟩ := mem_paperBasicOpen_iff.mp hA
  exact hsB (hAs.subset.trans hAB)

end RamseyAndBasicSets

/-! ### 2. Ramsey and Ramsey-Null Sets and Ellentuck's Theorem -/

section RamseyPropertyAndEllentuck

private lemma nonempty_matSet_of_subset {s : Finset ℕ} {B : InfSubNat}
    (hsB : (s : Set ℕ) ⊆ ↑B) : (matSet s B).Nonempty := by
  refine ⟨InfSubNat.appendFinset s (B.dropFinset s), ?_⟩
  rw [matSet_infSubNat_eq]
  refine ⟨InfSubNat.isNatInitialSegment_appendFinset (B.finsetLtInfSub_dropFinset s), ?_⟩
  rw [InfSubNat.coe_appendFinset]
  exact Set.union_subset hsB (B.dropFinset_subset s)

private lemma subset_of_nonempty_matSet {s : Finset ℕ} {B : InfSubNat}
    (hne : (matSet s B).Nonempty) : (s : Set ℕ) ⊆ ↑B := by
  obtain ⟨X, hXB⟩ := hne
  rw [matSet_infSubNat_eq] at hXB
  exact hXB.1.subset.trans hXB.2

/-- The Ellentuck topology `ellentuckTopology InfSubNat` coincides with
`InfSubNat.ellentuckTopology`. -/
theorem ellentuckTopology_infSubNat_eq :
    ellentuckTopology InfSubNat = InfSubNat.ellentuckTopology := by
  have hbasis : ellentuckBasis InfSubNat = InfSubNat.ellentuckBasis := by
    ext U
    simp only [mem_ellentuckBasis_iff, InfSubNat.mem_ellentuckBasis_iff]
    constructor
    · rintro ⟨s, B, hne, rfl⟩
      refine ⟨s, B.dropFinset s, B.finsetLtInfSub_dropFinset s, ?_⟩
      rw [← paperBasicOpen_eq_matSet,
        paperBasicOpen_eq_ellentuckSet_of_subset (subset_of_nonempty_matSet hne),
        ellentuckSet_eq_ellentuckSet_dropFinset]
    · rintro ⟨s, Y, hlt, rfl⟩
      exact ⟨s, InfSubNat.appendFinset s Y,
        by rw [matSet_infSubNat_appendFinset]; exact ⟨_, appendFinset_mem_ellentuckSet hlt⟩,
        (matSet_infSubNat_appendFinset s Y).symm⟩
  rw [ellentuckTopology_def, InfSubNat.ellentuckTopology_def, hbasis]

/-- Characterization of `HasAbstractBaire` on `InfSubNat` in terms of `paperBasicOpen`. -/
theorem hasAbstractBaire_infSubNat_iff {A : Set InfSubNat} :
    HasAbstractBaire A ↔
      ∀ (s : Finset ℕ) (N : InfSubNat), (paperBasicOpen s N).Nonempty →
        ∃ (t : Finset ℕ) (M : InfSubNat),
          (paperBasicOpen t M).Nonempty ∧ paperBasicOpen t M ⊆ paperBasicOpen s N ∧
          (paperBasicOpen t M ⊆ A ∨ Disjoint (paperBasicOpen t M) A) := by
  simp only [hasAbstractBaire_iff, paperBasicOpen_eq_matSet]

/-- A subset `A : Set InfSubNat` is **Ramsey** if every `N : InfSubNat` and finite `s ⊆ N`
admit `M ⊆ N` with `s ⊆ M` such that `[s, M] ⊆ A` or `[s, M]` is disjoint from `A`. -/
def IsPaperRamsey (A : Set InfSubNat) : Prop :=
  ∀ (N : InfSubNat) (s : Finset ℕ), (s : Set ℕ) ⊆ ↑N →
    ∃ M : InfSubNat, (M : Set ℕ) ⊆ ↑N ∧ (s : Set ℕ) ⊆ ↑M ∧
      (paperBasicOpen s M ⊆ A ∨ Disjoint (paperBasicOpen s M) A)

/-- Definitional equality for `IsPaperRamsey`. -/
lemma isPaperRamsey_def (A : Set InfSubNat) :
    IsPaperRamsey A =
      (∀ (N : InfSubNat) (s : Finset ℕ), (s : Set ℕ) ⊆ ↑N →
        ∃ M : InfSubNat, (M : Set ℕ) ⊆ ↑N ∧ (s : Set ℕ) ⊆ ↑M ∧
          (paperBasicOpen s M ⊆ A ∨ Disjoint (paperBasicOpen s M) A)) := by rfl

/-- Characterization of `IsPaperRamsey`. -/
@[simp, grind =]
lemma isPaperRamsey_iff {A : Set InfSubNat} :
    IsPaperRamsey A ↔
      ∀ (N : InfSubNat) (s : Finset ℕ), (s : Set ℕ) ⊆ ↑N →
        ∃ M : InfSubNat, (M : Set ℕ) ⊆ ↑N ∧ (s : Set ℕ) ⊆ ↑M ∧
          (paperBasicOpen s M ⊆ A ∨ Disjoint (paperBasicOpen s M) A) := by rfl

/-- A subset `A : Set InfSubNat` is **Ramsey null** if every `N : InfSubNat` and finite `s ⊆ N`
admit `M ⊆ N` with `s ⊆ M` such that `[s, M]` is disjoint from `A`. -/
def IsPaperRamseyNull (A : Set InfSubNat) : Prop :=
  ∀ (N : InfSubNat) (s : Finset ℕ), (s : Set ℕ) ⊆ ↑N →
    ∃ M : InfSubNat, (M : Set ℕ) ⊆ ↑N ∧ (s : Set ℕ) ⊆ ↑M ∧ Disjoint (paperBasicOpen s M) A

/-- Definitional equality for `IsPaperRamseyNull`. -/
lemma isPaperRamseyNull_def (A : Set InfSubNat) :
    IsPaperRamseyNull A =
      (∀ (N : InfSubNat) (s : Finset ℕ), (s : Set ℕ) ⊆ ↑N →
        ∃ M : InfSubNat, (M : Set ℕ) ⊆ ↑N ∧ (s : Set ℕ) ⊆ ↑M ∧
          Disjoint (paperBasicOpen s M) A) := by rfl

/-- Characterization of `IsPaperRamseyNull`. -/
@[simp, grind =]
lemma isPaperRamseyNull_iff {A : Set InfSubNat} :
    IsPaperRamseyNull A ↔
      ∀ (N : InfSubNat) (s : Finset ℕ), (s : Set ℕ) ⊆ ↑N →
        ∃ M : InfSubNat, (M : Set ℕ) ⊆ ↑N ∧ (s : Set ℕ) ⊆ ↑M ∧
          Disjoint (paperBasicOpen s M) A := by rfl

/-- Every Ramsey-null subset is Ramsey. -/
theorem IsPaperRamseyNull.isPaperRamsey {A : Set InfSubNat} (hA : IsPaperRamseyNull A) :
    IsPaperRamsey A := by
  intro N s hsN
  obtain ⟨M, hMN, hsM, hdisj⟩ := hA N s hsN
  exact ⟨M, hMN, hsM, Or.inr hdisj⟩

/-- `IsPaperRamsey` coincides with `TopologicalRamseySpace.IsCompletelyRamsey`. -/
theorem isPaperRamsey_iff_isCompletelyRamsey {A : Set InfSubNat} :
    IsPaperRamsey A ↔ IsCompletelyRamsey A := by
  rw [isPaperRamsey_iff, isCompletelyRamsey_iff_matSet_nonempty]
  refine ⟨fun hA s B hne ↦ ?_, fun hA N s hsN ↦ ?_⟩
  · obtain ⟨M, hMB, hsM, hAlt⟩ := hA B s (subset_of_nonempty_matSet hne)
    refine ⟨M, InfSubNat.le_iff_subset.mpr hMB, nonempty_matSet_of_subset hsM, ?_⟩
    simpa only [← paperBasicOpen_eq_matSet] using hAlt
  · obtain ⟨M, hMN, hMne, hAlt⟩ := hA s N (nonempty_matSet_of_subset hsN)
    refine ⟨M, InfSubNat.le_iff_subset.mp hMN, subset_of_nonempty_matSet hMne, ?_⟩
    simpa only [paperBasicOpen_eq_matSet] using hAlt

/-- `IsPaperRamseyNull` coincides with `TopologicalRamseySpace.IsRamseyNull`. -/
theorem isPaperRamseyNull_iff_isRamseyNull {A : Set InfSubNat} :
    IsPaperRamseyNull A ↔ IsRamseyNull A := by
  rw [isPaperRamseyNull_iff, isRamseyNull_iff_matSet_nonempty]
  refine ⟨fun hA s B hne ↦ ?_, fun hA N s hsN ↦ ?_⟩
  · obtain ⟨M, hMB, hsM, hdisj⟩ := hA B s (subset_of_nonempty_matSet hne)
    refine ⟨M, InfSubNat.le_iff_subset.mpr hMB, nonempty_matSet_of_subset hsM, ?_⟩
    simpa only [← paperBasicOpen_eq_matSet] using hdisj
  · obtain ⟨M, hMN, hMne, hdisj⟩ := hA s N (nonempty_matSet_of_subset hsN)
    refine ⟨M, InfSubNat.le_iff_subset.mp hMN, subset_of_nonempty_matSet hMne, ?_⟩
    simpa only [paperBasicOpen_eq_matSet] using hdisj

/-- Ellentuck's theorem (part 1): `IsPaperRamseyNull A`, nowhere density, and meagerness in the
Ellentuck topology are equivalent. -/
theorem ellentuck_theorem_part1 (A : Set InfSubNat) :
    List.TFAE [IsPaperRamseyNull A,
      @IsNowhereDense InfSubNat InfSubNat.ellentuckTopology A,
      @IsMeagre InfSubNat InfSubNat.ellentuckTopology A] := by
  have h := isRamseyNull_tfae A
  rw [ellentuckTopology_infSubNat_eq] at h
  tfae_have 1 ↔ 2 := isPaperRamseyNull_iff_isRamseyNull.trans (h.out 1 2)
  tfae_have 1 ↔ 3 := isPaperRamseyNull_iff_isRamseyNull.trans (h.out 1 3)
  tfae_finish

/-- Ellentuck's theorem (part 2): `IsPaperRamsey A`, the abstract Baire property, and the
topological Baire property in the Ellentuck topology are equivalent. -/
theorem ellentuck_theorem_part2 (A : Set InfSubNat) :
    List.TFAE [IsPaperRamsey A,
      HasAbstractBaire A,
      @BaireMeasurableSet InfSubNat InfSubNat.ellentuckTopology A] := by
  have h := isCompletelyRamsey_tfae A
  rw [ellentuckTopology_infSubNat_eq] at h
  tfae_have 1 ↔ 2 := isPaperRamsey_iff_isCompletelyRamsey.trans (h.out 1 2)
  tfae_have 1 ↔ 3 := isPaperRamsey_iff_isCompletelyRamsey.trans (h.out 1 3)
  tfae_finish

/-- Ellentuck's theorem (part 3): every finite cover of `InfSubNat` by sets with the Baire
property in the Ellentuck topology admits an infinite homogeneous cube `infSubCube H ⊆ P i`. -/
theorem ellentuck_theorem_part3 {k : ℕ} {P : Fin k → Set InfSubNat}
    (hP : ∀ i, @BaireMeasurableSet InfSubNat InfSubNat.ellentuckTopology (P i))
    (hcov : (⋃ i : Fin k, P i) = Set.univ) :
    ∃ (H : InfSubNat) (i : Fin k), infSubCube H ⊆ P i := by
  obtain ⟨H, i, hsub⟩ := abstractEllentuck_partition
    (fun i ↦ ellentuckTopology_infSubNat_eq ▸ hP i) hcov
  exact ⟨H, i, (cone_infSubNat_eq_infSubCube H) ▸ hsub⟩

end RamseyPropertyAndEllentuck

/-! ### 3. The Kastanas Game -/

section KastanasGame

/-- Current bounding infinite set `N / s` (initially) or `N'` (after turn `(M, n, N')`) in the
Kastanas game `J(A, N, s)`. -/
def kastanasBound (N : InfSubNat) (s : Finset ℕ) (h : List (InfSubNat × ℕ × InfSubNat)) :
    InfSubNat :=
  match h with
  | [] => N.dropFinset s
  | (_, _, N') :: _ => N'

/-- Definitional equality for `kastanasBound`. -/
lemma kastanasBound_def (N : InfSubNat) (s : Finset ℕ)
    (h : List (InfSubNat × ℕ × InfSubNat)) :
    kastanasBound N s h =
      match h with
      | [] => N.dropFinset s
      | (_, _, N') :: _ => N' := by rfl

/-- Evaluation of `kastanasBound` on the empty history. -/
@[simp, grind =]
lemma kastanasBound_nil (N : InfSubNat) (s : Finset ℕ) :
    kastanasBound N s [] = N.dropFinset s := by rfl

/-- Evaluation of `kastanasBound` on a nonempty history. -/
@[simp, grind =]
lemma kastanasBound_cons (N : InfSubNat) (s : Finset ℕ) (M N' : InfSubNat) (n : ℕ)
    (h : List (InfSubNat × ℕ × InfSubNat)) :
    kastanasBound N s ((M, n, N') :: h) = N' := by rfl

/-- Legality predicate for a reverse-chronological history of turns `(M, n, N')` in the
Kastanas game `J(A, N, s)`. -/
def IsLegalKastanasHistory (N : InfSubNat) (s : Finset ℕ) :
    List (InfSubNat × ℕ × InfSubNat) → Prop
  | [] => True
  | (M, n, N') :: h =>
    IsLegalKastanasHistory N s h ∧ (M : Set ℕ) ⊆ kastanasBound N s h ∧ n ∈ M ∧
      (N' : Set ℕ) ⊆ M.dropUpTo n

/-- Definitional equality for `IsLegalKastanasHistory`. -/
lemma isLegalKastanasHistory_def (N : InfSubNat) (s : Finset ℕ)
    (h : List (InfSubNat × ℕ × InfSubNat)) :
    IsLegalKastanasHistory N s h =
      match h with
      | [] => True
      | (M, n, N') :: h' =>
        IsLegalKastanasHistory N s h' ∧ (M : Set ℕ) ⊆ kastanasBound N s h' ∧ n ∈ M ∧
          (N' : Set ℕ) ⊆ M.dropUpTo n := by
  cases h <;> rfl

/-- The empty history is always legal in the Kastanas game. -/
@[simp, grind .]
lemma isLegalKastanasHistory_nil (N : InfSubNat) (s : Finset ℕ) :
    IsLegalKastanasHistory N s [] := by trivial

/-- Recursive legality characterization for a nonempty Kastanas history. -/
@[simp, grind =]
lemma isLegalKastanasHistory_cons (N : InfSubNat) (s : Finset ℕ) (M N' : InfSubNat) (n : ℕ)
    (h : List (InfSubNat × ℕ × InfSubNat)) :
    IsLegalKastanasHistory N s ((M, n, N') :: h) ↔
      IsLegalKastanasHistory N s h ∧ (M : Set ℕ) ⊆ kastanasBound N s h ∧ n ∈ M ∧
        (N' : Set ℕ) ⊆ M.dropUpTo n := by rfl

/-- Legality of a Player I strategy `σ` in the Kastanas game `J(A, N, s)`. -/
def IsLegalKastanasStrategyI (N : InfSubNat) (s : Finset ℕ)
    (σ : List (InfSubNat × ℕ × InfSubNat) → InfSubNat) : Prop :=
  ∀ h : List (InfSubNat × ℕ × InfSubNat),
    IsLegalKastanasHistory N s h → (σ h : Set ℕ) ⊆ kastanasBound N s h

/-- Definitional equality for `IsLegalKastanasStrategyI`. -/
lemma isLegalKastanasStrategyI_def (N : InfSubNat) (s : Finset ℕ)
    (σ : List (InfSubNat × ℕ × InfSubNat) → InfSubNat) :
    IsLegalKastanasStrategyI N s σ =
      ∀ h : List (InfSubNat × ℕ × InfSubNat),
        IsLegalKastanasHistory N s h → (σ h : Set ℕ) ⊆ kastanasBound N s h := by rfl

/-- Characterization of `IsLegalKastanasStrategyI`. -/
@[simp, grind =]
lemma isLegalKastanasStrategyI_iff {N : InfSubNat} {s : Finset ℕ}
    {σ : List (InfSubNat × ℕ × InfSubNat) → InfSubNat} :
    IsLegalKastanasStrategyI N s σ ↔
      ∀ h : List (InfSubNat × ℕ × InfSubNat),
        IsLegalKastanasHistory N s h → (σ h : Set ℕ) ⊆ kastanasBound N s h := by rfl

/-- Legality of a Player II strategy `τ` in the Kastanas game `J(A, N, s)`. -/
def IsLegalKastanasStrategyII (N : InfSubNat) (s : Finset ℕ)
    (τ : List (InfSubNat × ℕ × InfSubNat) → InfSubNat → ℕ × InfSubNat) : Prop :=
  ∀ (h : List (InfSubNat × ℕ × InfSubNat)) (M : InfSubNat),
    IsLegalKastanasHistory N s h → (M : Set ℕ) ⊆ kastanasBound N s h →
      (τ h M).1 ∈ M ∧ ((τ h M).2 : Set ℕ) ⊆ M.dropUpTo (τ h M).1

/-- Definitional equality for `IsLegalKastanasStrategyII`. -/
lemma isLegalKastanasStrategyII_def (N : InfSubNat) (s : Finset ℕ)
    (τ : List (InfSubNat × ℕ × InfSubNat) → InfSubNat → ℕ × InfSubNat) :
    IsLegalKastanasStrategyII N s τ =
      ∀ (h : List (InfSubNat × ℕ × InfSubNat)) (M : InfSubNat),
        IsLegalKastanasHistory N s h → (M : Set ℕ) ⊆ kastanasBound N s h →
          (τ h M).1 ∈ M ∧ ((τ h M).2 : Set ℕ) ⊆ M.dropUpTo (τ h M).1 := by rfl

/-- Characterization of `IsLegalKastanasStrategyII`. -/
@[simp, grind =]
lemma isLegalKastanasStrategyII_iff {N : InfSubNat} {s : Finset ℕ}
    {τ : List (InfSubNat × ℕ × InfSubNat) → InfSubNat → ℕ × InfSubNat} :
    IsLegalKastanasStrategyII N s τ ↔
      ∀ (h : List (InfSubNat × ℕ × InfSubNat)) (M : InfSubNat),
        IsLegalKastanasHistory N s h → (M : Set ℕ) ⊆ kastanasBound N s h →
          (τ h M).1 ∈ M ∧ ((τ h M).2 : Set ℕ) ⊆ M.dropUpTo (τ h M).1 := by rfl

/-- Legality of an infinite play `(M, n, N')` in the Kastanas game `J(A, N, s)`. -/
def IsLegalKastanasRun (N : InfSubNat) (s : Finset ℕ)
    (M : ℕ → InfSubNat) (n : ℕ → ℕ) (N' : ℕ → InfSubNat) : Prop :=
  (M 0 : Set ℕ) ⊆ N.dropFinset s ∧
    ∀ k : ℕ, n k ∈ M k ∧ (N' k : Set ℕ) ⊆ (M k).dropUpTo (n k) ∧ (M (k + 1) : Set ℕ) ⊆ N' k

/-- Definitional equality for `IsLegalKastanasRun`. -/
lemma isLegalKastanasRun_def (N : InfSubNat) (s : Finset ℕ)
    (M : ℕ → InfSubNat) (n : ℕ → ℕ) (N' : ℕ → InfSubNat) :
    IsLegalKastanasRun N s M n N' =
      ((M 0 : Set ℕ) ⊆ N.dropFinset s ∧
        ∀ k : ℕ, n k ∈ M k ∧ (N' k : Set ℕ) ⊆ (M k).dropUpTo (n k) ∧
          (M (k + 1) : Set ℕ) ⊆ N' k) := by rfl

/-- Characterization of `IsLegalKastanasRun`. -/
@[simp, grind =]
lemma isLegalKastanasRun_iff {N : InfSubNat} {s : Finset ℕ}
    {M : ℕ → InfSubNat} {n : ℕ → ℕ} {N' : ℕ → InfSubNat} :
    IsLegalKastanasRun N s M n N' ↔
      (M 0 : Set ℕ) ⊆ N.dropFinset s ∧
        ∀ k : ℕ, n k ∈ M k ∧ (N' k : Set ℕ) ⊆ (M k).dropUpTo (n k) ∧
          (M (k + 1) : Set ℕ) ⊆ N' k := by rfl

/-- In any legal Kastanas run, the sequence `n : ℕ → ℕ` played by Player II is strictly
increasing. -/
theorem kastanasRun_strictMono_n {N : InfSubNat} {s : Finset ℕ}
    {M : ℕ → InfSubNat} {n : ℕ → ℕ} {N' : ℕ → InfSubNat}
    (hrun : IsLegalKastanasRun N s M n N') : StrictMono n := by
  refine strictMono_nat_of_lt_succ fun k ↦ ?_
  have hk := hrun.2 k
  have hk1 := hrun.2 (k + 1)
  have hmem : n (k + 1) ∈ (M k).dropUpTo (n k) := hk.2.1 (hk.2.2 hk1.1)
  exact (InfSubNat.mem_dropUpTo_iff.mp hmem).2

private lemma kastanasRun_subset_dropFinset {N : InfSubNat} {s : Finset ℕ}
    {M : ℕ → InfSubNat} {n : ℕ → ℕ} {N' : ℕ → InfSubNat}
    (hrun : IsLegalKastanasRun N s M n N') :
    ∀ k : ℕ, (M k : Set ℕ) ⊆ N.dropFinset s := by
  intro k
  induction k with
  | zero => exact hrun.1
  | succ k ih =>
    intro x hx
    have hk := hrun.2 k
    exact ih (InfSubNat.dropUpTo_subset _ _ (hk.2.1 (hk.2.2 hx)))

/-- In any legal Kastanas run, every element `n k` lies strictly above `s` (`s < {n k}`). -/
theorem kastanasRun_finsetLtInfSub {N : InfSubNat} {s : Finset ℕ}
    {M : ℕ → InfSubNat} {n : ℕ → ℕ} {N' : ℕ → InfSubNat}
    (hrun : IsLegalKastanasRun N s M n N') :
    FinsetLtInfSub s (InfSubNat.ofStrictMono n (kastanasRun_strictMono_n hrun)) := by
  rw [finsetLtInfSub_iff]
  intro a ha b hb
  rw [InfSubNat.mem_ofStrictMono] at hb
  obtain ⟨k, rfl⟩ := hb
  have hk_drop : n k ∈ N.dropFinset s := kastanasRun_subset_dropFinset hrun k (hrun.2 k).1
  exact (InfSubNat.mem_dropFinset_iff.mp hk_drop).2 a ha

/-- Reverse-chronological prefix of the first `k` turns of a Kastanas run `(M, n, N')`. -/
def kastanasPrefix (M : ℕ → InfSubNat) (n : ℕ → ℕ) (N' : ℕ → InfSubNat) :
    ℕ → List (InfSubNat × ℕ × InfSubNat)
  | 0 => []
  | k + 1 => (M k, n k, N' k) :: kastanasPrefix M n N' k

/-- Definitional equality for `kastanasPrefix`. -/
lemma kastanasPrefix_def (M : ℕ → InfSubNat) (n : ℕ → ℕ) (N' : ℕ → InfSubNat) (k : ℕ) :
    kastanasPrefix M n N' k =
      match k with
      | 0 => []
      | j + 1 => (M j, n j, N' j) :: kastanasPrefix M n N' j := by
  cases k <;> rfl

/-- Evaluation of `kastanasPrefix` at `0`. -/
@[simp, grind =]
lemma kastanasPrefix_zero (M : ℕ → InfSubNat) (n : ℕ → ℕ) (N' : ℕ → InfSubNat) :
    kastanasPrefix M n N' 0 = [] := by rfl

/-- Evaluation of `kastanasPrefix` at `k + 1`. -/
@[simp, grind =]
lemma kastanasPrefix_succ (M : ℕ → InfSubNat) (n : ℕ → ℕ) (N' : ℕ → InfSubNat) (k : ℕ) :
    kastanasPrefix M n N' (k + 1) = (M k, n k, N' k) :: kastanasPrefix M n N' k := by rfl

private lemma kastanasBound_kastanasPrefix (N : InfSubNat) (s : Finset ℕ)
    (M : ℕ → InfSubNat) (n : ℕ → ℕ) (N' : ℕ → InfSubNat) (k : ℕ) :
    kastanasBound N s (kastanasPrefix M n N' k) =
      match k with
      | 0 => N.dropFinset s
      | j + 1 => N' j := by
  cases k <;> rfl

/-- Every finite prefix of a legal Kastanas run is a legal Kastanas history. -/
theorem kastanasPrefix_legal {N : InfSubNat} {s : Finset ℕ}
    {M : ℕ → InfSubNat} {n : ℕ → ℕ} {N' : ℕ → InfSubNat}
    (hrun : IsLegalKastanasRun N s M n N') (k : ℕ) :
    IsLegalKastanasHistory N s (kastanasPrefix M n N' k) := by
  induction k with
  | zero => exact isLegalKastanasHistory_nil N s
  | succ k ih =>
    have hk := hrun.2 k
    have hM : (M k : Set ℕ) ⊆ kastanasBound N s (kastanasPrefix M n N' k) := by
      rw [kastanasBound_kastanasPrefix]
      cases k with
      | zero => exact hrun.1
      | succ j => exact (hrun.2 j).2.2
    exact ⟨ih, hM, hk.1, hk.2.1⟩

/-- Outcome `N_∞ = s ∪ {n_k | k ∈ ℕ}` of a Kastanas run with strictly increasing `n`. -/
def kastanasOutcome (s : Finset ℕ) (n : ℕ → ℕ) (hstrict : StrictMono n) : InfSubNat :=
  InfSubNat.appendFinset s (InfSubNat.ofStrictMono n hstrict)

/-- Definitional equality for `kastanasOutcome`. -/
lemma kastanasOutcome_def (s : Finset ℕ) (n : ℕ → ℕ) (hstrict : StrictMono n) :
    kastanasOutcome s n hstrict =
      InfSubNat.appendFinset s (InfSubNat.ofStrictMono n hstrict) := by rfl

/-- Underlying set of `kastanasOutcome s n hstrict`. -/
@[simp, grind =]
lemma coe_kastanasOutcome (s : Finset ℕ) (n : ℕ → ℕ) (hstrict : StrictMono n) :
    (kastanasOutcome s n hstrict : Set ℕ) = (s : Set ℕ) ∪ Set.range n := by
  rw [kastanasOutcome_def, InfSubNat.coe_appendFinset, InfSubNat.coe_ofStrictMono]

/-- Membership characterization for `kastanasOutcome`. -/
@[simp, grind =]
lemma mem_kastanasOutcome_iff {s : Finset ℕ} {n : ℕ → ℕ} {hstrict : StrictMono n} {x : ℕ} :
    x ∈ kastanasOutcome s n hstrict ↔ x ∈ s ∨ ∃ k : ℕ, n k = x := by
  rw [← SetLike.mem_coe, coe_kastanasOutcome, Set.mem_union, Finset.mem_coe, Set.mem_range]

/-- When `s ⊆ N`, the outcome `N_∞` of any legal Kastanas run belongs to `[s, N]`. -/
theorem kastanasOutcome_mem_paperBasicOpen {N : InfSubNat} {s : Finset ℕ}
    {M : ℕ → InfSubNat} {n : ℕ → ℕ} {N' : ℕ → InfSubNat}
    (hsN : (s : Set ℕ) ⊆ ↑N) (hrun : IsLegalKastanasRun N s M n N') :
    kastanasOutcome s n (kastanasRun_strictMono_n hrun) ∈ paperBasicOpen s N := by
  rw [mem_paperBasicOpen_iff]
  refine ⟨?_, ?_⟩
  · intro x hx
    rw [SetLike.mem_coe, mem_kastanasOutcome_iff] at hx
    rcases hx with hxs | ⟨k, rfl⟩
    · exact hsN hxs
    · exact N.dropFinset_subset s (kastanasRun_subset_dropFinset hrun k (hrun.2 k).1)
  · exact InfSubNat.isNatInitialSegment_appendFinset (kastanasRun_finsetLtInfSub hrun)

/-- Predicate asserting that run `(M, n, N')` follows Player I strategy `σ`. -/
def RunFollowsKastanasI (M : ℕ → InfSubNat) (n : ℕ → ℕ) (N' : ℕ → InfSubNat)
    (σ : List (InfSubNat × ℕ × InfSubNat) → InfSubNat) : Prop :=
  ∀ k : ℕ, M k = σ (kastanasPrefix M n N' k)

/-- Definitional equality for `RunFollowsKastanasI`. -/
lemma runFollowsKastanasI_def (M : ℕ → InfSubNat) (n : ℕ → ℕ) (N' : ℕ → InfSubNat)
    (σ : List (InfSubNat × ℕ × InfSubNat) → InfSubNat) :
    RunFollowsKastanasI M n N' σ = ∀ k : ℕ, M k = σ (kastanasPrefix M n N' k) := by rfl

/-- Characterization of `RunFollowsKastanasI`. -/
@[simp, grind =]
lemma runFollowsKastanasI_iff {M : ℕ → InfSubNat} {n : ℕ → ℕ} {N' : ℕ → InfSubNat}
    {σ : List (InfSubNat × ℕ × InfSubNat) → InfSubNat} :
    RunFollowsKastanasI M n N' σ ↔ ∀ k : ℕ, M k = σ (kastanasPrefix M n N' k) := by rfl

/-- Predicate asserting that run `(M, n, N')` follows Player II strategy `τ`. -/
def RunFollowsKastanasII (M : ℕ → InfSubNat) (n : ℕ → ℕ) (N' : ℕ → InfSubNat)
    (τ : List (InfSubNat × ℕ × InfSubNat) → InfSubNat → ℕ × InfSubNat) : Prop :=
  ∀ k : ℕ, (n k, N' k) = τ (kastanasPrefix M n N' k) (M k)

/-- Definitional equality for `RunFollowsKastanasII`. -/
lemma runFollowsKastanasII_def (M : ℕ → InfSubNat) (n : ℕ → ℕ) (N' : ℕ → InfSubNat)
    (τ : List (InfSubNat × ℕ × InfSubNat) → InfSubNat → ℕ × InfSubNat) :
    RunFollowsKastanasII M n N' τ =
      ∀ k : ℕ, (n k, N' k) = τ (kastanasPrefix M n N' k) (M k) := by rfl

/-- Characterization of `RunFollowsKastanasII`. -/
@[simp, grind =]
lemma runFollowsKastanasII_iff {M : ℕ → InfSubNat} {n : ℕ → ℕ} {N' : ℕ → InfSubNat}
    {τ : List (InfSubNat × ℕ × InfSubNat) → InfSubNat → ℕ × InfSubNat} :
    RunFollowsKastanasII M n N' τ ↔
      ∀ k : ℕ, (n k, N' k) = τ (kastanasPrefix M n N' k) (M k) := by rfl

/-- Player I has a winning strategy in the Kastanas game `J(A, N, s)`. -/
def PlayerIHasWinningStrategyKastanas (A : Set InfSubNat) (N : InfSubNat) (s : Finset ℕ) : Prop :=
  ∃ σ : List (InfSubNat × ℕ × InfSubNat) → InfSubNat,
    IsLegalKastanasStrategyI N s σ ∧
      ∀ (M : ℕ → InfSubNat) (n : ℕ → ℕ) (N' : ℕ → InfSubNat)
        (hrun : IsLegalKastanasRun N s M n N'),
        RunFollowsKastanasI M n N' σ →
          kastanasOutcome s n (kastanasRun_strictMono_n hrun) ∈ A

/-- Definitional equality for `PlayerIHasWinningStrategyKastanas`. -/
lemma playerIHasWinningStrategyKastanas_def (A : Set InfSubNat) (N : InfSubNat) (s : Finset ℕ) :
    PlayerIHasWinningStrategyKastanas A N s =
      (∃ σ : List (InfSubNat × ℕ × InfSubNat) → InfSubNat,
        IsLegalKastanasStrategyI N s σ ∧
          ∀ (M : ℕ → InfSubNat) (n : ℕ → ℕ) (N' : ℕ → InfSubNat)
            (hrun : IsLegalKastanasRun N s M n N'),
            RunFollowsKastanasI M n N' σ →
              kastanasOutcome s n (kastanasRun_strictMono_n hrun) ∈ A) := by rfl

/-- Characterization of `PlayerIHasWinningStrategyKastanas`. -/
@[simp, grind =]
lemma playerIHasWinningStrategyKastanas_iff {A : Set InfSubNat} {N : InfSubNat} {s : Finset ℕ} :
    PlayerIHasWinningStrategyKastanas A N s ↔
      ∃ σ : List (InfSubNat × ℕ × InfSubNat) → InfSubNat,
        IsLegalKastanasStrategyI N s σ ∧
          ∀ (M : ℕ → InfSubNat) (n : ℕ → ℕ) (N' : ℕ → InfSubNat)
            (hrun : IsLegalKastanasRun N s M n N'),
            RunFollowsKastanasI M n N' σ →
              kastanasOutcome s n (kastanasRun_strictMono_n hrun) ∈ A := by rfl

/-- Player II has a winning strategy in the Kastanas game `J(A, N, s)`. -/
def PlayerIIHasWinningStrategyKastanas (A : Set InfSubNat) (N : InfSubNat) (s : Finset ℕ) :
    Prop :=
  ∃ τ : List (InfSubNat × ℕ × InfSubNat) → InfSubNat → ℕ × InfSubNat,
    IsLegalKastanasStrategyII N s τ ∧
      ∀ (M : ℕ → InfSubNat) (n : ℕ → ℕ) (N' : ℕ → InfSubNat)
        (hrun : IsLegalKastanasRun N s M n N'),
        RunFollowsKastanasII M n N' τ →
          kastanasOutcome s n (kastanasRun_strictMono_n hrun) ∉ A

/-- Definitional equality for `PlayerIIHasWinningStrategyKastanas`. -/
lemma playerIIHasWinningStrategyKastanas_def (A : Set InfSubNat) (N : InfSubNat) (s : Finset ℕ) :
    PlayerIIHasWinningStrategyKastanas A N s =
      (∃ τ : List (InfSubNat × ℕ × InfSubNat) → InfSubNat → ℕ × InfSubNat,
        IsLegalKastanasStrategyII N s τ ∧
          ∀ (M : ℕ → InfSubNat) (n : ℕ → ℕ) (N' : ℕ → InfSubNat)
            (hrun : IsLegalKastanasRun N s M n N'),
            RunFollowsKastanasII M n N' τ →
              kastanasOutcome s n (kastanasRun_strictMono_n hrun) ∉ A) := by rfl

/-- Characterization of `PlayerIIHasWinningStrategyKastanas`. -/
@[simp, grind =]
lemma playerIIHasWinningStrategyKastanas_iff {A : Set InfSubNat} {N : InfSubNat} {s : Finset ℕ} :
    PlayerIIHasWinningStrategyKastanas A N s ↔
      ∃ τ : List (InfSubNat × ℕ × InfSubNat) → InfSubNat → ℕ × InfSubNat,
        IsLegalKastanasStrategyII N s τ ∧
          ∀ (M : ℕ → InfSubNat) (n : ℕ → ℕ) (N' : ℕ → InfSubNat)
            (hrun : IsLegalKastanasRun N s M n N'),
            RunFollowsKastanasII M n N' τ →
              kastanasOutcome s n (kastanasRun_strictMono_n hrun) ∉ A := by rfl

/-- Determinacy of the Kastanas game `J(A, N, s)`. -/
def IsDeterminedKastanas (A : Set InfSubNat) (N : InfSubNat) (s : Finset ℕ) : Prop :=
  PlayerIHasWinningStrategyKastanas A N s ∨ PlayerIIHasWinningStrategyKastanas A N s

/-- Definitional equality for `IsDeterminedKastanas`. -/
lemma isDeterminedKastanas_def (A : Set InfSubNat) (N : InfSubNat) (s : Finset ℕ) :
    IsDeterminedKastanas A N s =
      (PlayerIHasWinningStrategyKastanas A N s ∨ PlayerIIHasWinningStrategyKastanas A N s) := by
  rfl

/-- Characterization of `IsDeterminedKastanas`. -/
@[simp, grind =]
lemma isDeterminedKastanas_iff {A : Set InfSubNat} {N : InfSubNat} {s : Finset ℕ} :
    IsDeterminedKastanas A N s ↔
      PlayerIHasWinningStrategyKastanas A N s ∨ PlayerIIHasWinningStrategyKastanas A N s := by
  rfl

/-- Any pair of legal strategies `(σ, τ)` in the Kastanas game `J(A, N, s)` determines a legal
run following both strategies. -/
theorem exists_kastanasRun_of_strategies {N : InfSubNat} {s : Finset ℕ}
    {σ : List (InfSubNat × ℕ × InfSubNat) → InfSubNat}
    {τ : List (InfSubNat × ℕ × InfSubNat) → InfSubNat → ℕ × InfSubNat}
    (hσ : IsLegalKastanasStrategyI N s σ) (hτ : IsLegalKastanasStrategyII N s τ) :
    ∃ (M : ℕ → InfSubNat) (n : ℕ → ℕ) (N' : ℕ → InfSubNat),
      IsLegalKastanasRun N s M n N' ∧
        RunFollowsKastanasI M n N' σ ∧ RunFollowsKastanasII M n N' τ := by
  let State := {h : List (InfSubNat × ℕ × InfSubNat) // IsLegalKastanasHistory N s h}
  let step : State → State := fun st ↦
    let M₀ := σ st.1
    have hM₀ : (M₀ : Set ℕ) ⊆ kastanasBound N s st.1 := hσ st.1 st.2
    let p := τ st.1 M₀
    have hp := hτ st.1 M₀ st.2 hM₀
    ⟨(M₀, p.1, p.2) :: st.1, ⟨st.2, hM₀, hp.1, hp.2⟩⟩
  let st : ℕ → State := Nat.rec ⟨[], trivial⟩ (fun _ s₀ ↦ step s₀)
  let M : ℕ → InfSubNat := fun k ↦ σ (st k).1
  let n : ℕ → ℕ := fun k ↦ (τ (st k).1 (M k)).1
  let N' : ℕ → InfSubNat := fun k ↦ (τ (st k).1 (M k)).2
  have hst_eq : ∀ k : ℕ, (st k).1 = kastanasPrefix M n N' k := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      change (M k, n k, N' k) :: (st k).1 = (M k, n k, N' k) :: kastanasPrefix M n N' k
      rw [ih]
  refine ⟨M, n, N', ⟨?_, fun k ↦ ?_⟩, fun k ↦ ?_, fun k ↦ ?_⟩
  · have h0 : (M 0 : Set ℕ) ⊆ kastanasBound N s [] := hσ [] (isLegalKastanasHistory_nil N s)
    rwa [kastanasBound_nil] at h0
  · have hM_legal : (M k : Set ℕ) ⊆ kastanasBound N s (st k).1 := hσ (st k).1 (st k).2
    have hp_legal := hτ (st k).1 (M k) (st k).2 hM_legal
    have hM_succ : (M (k + 1) : Set ℕ) ⊆ N' k := by
      have h1 := hσ (st (k + 1)).1 (st (k + 1)).2
      have hbound : kastanasBound N s (st (k + 1)).1 = N' k := by
        change kastanasBound N s ((M k, n k, N' k) :: (st k).1) = N' k
        exact kastanasBound_cons N s (M k) (N' k) (n k) (st k).1
      exact hbound ▸ h1
    exact ⟨hp_legal.1, hp_legal.2, hM_succ⟩
  · rw [← hst_eq k]
  · rw [← hst_eq k]

/-- Player I and Player II cannot both have winning strategies in the same Kastanas game. -/
theorem not_both_winning_strategies_kastanas (A : Set InfSubNat) (N : InfSubNat) (s : Finset ℕ) :
    ¬ (PlayerIHasWinningStrategyKastanas A N s ∧ PlayerIIHasWinningStrategyKastanas A N s) := by
  rintro ⟨⟨σ, hσ_leg, hσ_win⟩, ⟨τ, hτ_leg, hτ_win⟩⟩
  obtain ⟨M, n, N', hrun, hfolI, hfolII⟩ := exists_kastanasRun_of_strategies hσ_leg hτ_leg
  exact hτ_win M n N' hrun hfolII (hσ_win M n N' hrun hfolI)

/-- The canonical copy strategy `kastanasBound N s` is legal for Player I. -/
theorem isLegalKastanasStrategyI_kastanasBound (N : InfSubNat) (s : Finset ℕ) :
    IsLegalKastanasStrategyI N s (kastanasBound N s) :=
  fun _ _ ↦ Set.Subset.rfl

/-- The minimum-selection strategy `M ↦ (M.min, M / M.min)` is legal for Player II. -/
theorem isLegalKastanasStrategyII_min (N : InfSubNat) (s : Finset ℕ) :
    IsLegalKastanasStrategyII N s (fun _ M ↦ (M.min, M.dropUpTo M.min)) :=
  fun _ M _ _ ↦ ⟨M.min_mem, Set.Subset.rfl⟩

/-- Concrete inhabited legal run on `(InfSubNat.univ, ∅)` given by `M_k = [k, ∞)`, `n_k = k`,
`N'_k = [k + 1, ∞)`. -/
theorem isLegalKastanasRun_Ici_univ_empty :
    IsLegalKastanasRun InfSubNat.univ ∅ InfSubNat.Ici id (fun k ↦ InfSubNat.Ici (k + 1)) := by
  refine ⟨fun _ _ ↦ ⟨trivial, fun _ h ↦ False.elim (Finset.notMem_empty _ h)⟩, fun k ↦ ?_⟩
  refine ⟨InfSubNat.mem_Ici.mpr le_rfl, fun x hx ↦ ?_, Set.Subset.rfl⟩
  rw [SetLike.mem_coe, InfSubNat.mem_Ici] at hx
  exact InfSubNat.mem_dropUpTo_iff.mpr ⟨InfSubNat.mem_Ici.mpr (Nat.le_of_succ_le hx), hx⟩

/-- Concrete witness of an inhabited legal Kastanas run on `(InfSubNat.univ, ∅)`. -/
theorem exists_legalKastanasRun_univ_empty :
    ∃ (M : ℕ → InfSubNat) (n : ℕ → ℕ) (N' : ℕ → InfSubNat),
      IsLegalKastanasRun InfSubNat.univ ∅ M n N' :=
  ⟨InfSubNat.Ici, id, fun k ↦ InfSubNat.Ici (k + 1), isLegalKastanasRun_Ici_univ_empty⟩

/-- Player I has a winning strategy in `J(Set.univ, N, s)`. -/
theorem playerIHasWinningStrategyKastanas_univ (N : InfSubNat) (s : Finset ℕ) :
    PlayerIHasWinningStrategyKastanas Set.univ N s :=
  ⟨kastanasBound N s, isLegalKastanasStrategyI_kastanasBound N s, fun _ _ _ _ _ ↦ Set.mem_univ _⟩

/-- Player II has a winning strategy in `J(∅, N, s)`. -/
theorem playerIIHasWinningStrategyKastanas_empty (N : InfSubNat) (s : Finset ℕ) :
    PlayerIIHasWinningStrategyKastanas ∅ N s :=
  ⟨fun _ M ↦ (M.min, M.dropUpTo M.min), isLegalKastanasStrategyII_min N s,
    fun _ _ _ _ _ hmem ↦ hmem⟩

/-- Determinacy sanity witness on `(InfSubNat.univ, ∅)` for `Set.univ`. -/
theorem isDeterminedKastanas_univ_empty :
    IsDeterminedKastanas Set.univ InfSubNat.univ ∅ :=
  Or.inl (playerIHasWinningStrategyKastanas_univ InfSubNat.univ ∅)

/-- Determinacy sanity witness on `(InfSubNat.univ, ∅)` for `∅`. -/
theorem isDeterminedKastanas_empty_univ_empty :
    IsDeterminedKastanas ∅ InfSubNat.univ ∅ :=
  Or.inr (playerIIHasWinningStrategyKastanas_empty InfSubNat.univ ∅)

end KastanasGame

end Papers.arxiv_2305_09611
