module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ilan Doron-Arad, Ariel Kulik, Hadas
   Shachnai, "Lower Bounds for Matroid Optimization Problems with a Linear Constraint",
   arXiv:2307.07773, https://arxiv.org/abs/2307.07773. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Matroid.Basic
public import Mathlib.Combinatorics.Matroid.IndepAxioms
public import Mathlib.Combinatorics.Matroid.Rank.ENat
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# $\Pi$-Matroids, Exact Matroid Basis, and Combinatorial Lower-Bound Parameters

This module formalizes the foundational matroid definitions and combinatorial lemmas from
Section 1 and Section 2 of *Lower Bounds for Matroid Optimization Problems with a Linear
Constraint* (`arXiv:2307.07773`):

- `EMBInstance` (`def:EMB`): instances $I = (E, \mathcal{I}, c, T)$ of Exact Matroid Basis
  (EMB), solutions, and yes-instances.
- `piMatroid` (`def:Matroid`, `lem:1`): the $\Pi$-matroid $M_{n,k,\alpha}(\Pi)$ constructed on
  Mathlib's `Matroid ℕ` via `IndepMatroid.ofFinite`, together with its exact rank formula.
- `inducedEMB` (`def:EMBpi`) and `inducedEMB_isYes_iff` (`obs:YesNo`): induced EMB instances
  $I_{n,k,\alpha}(\Pi)$ and characterization of their solutions under the Section 2 standing
  hypothesis $k \in [n]$.
- `familyF` and `claim_H1` (`claim:H1`): existence of parameters $\tilde{n}, \tilde{k},
  \tilde{\alpha}$ with $|\mathcal{F}_{\tilde{n},\tilde{k},\tilde{\alpha}}| > 2 (12 \tilde{n}^5)^d$.
-/

public section

namespace Papers.arxiv_2307_07773

/-! ### Ground set `[n]` and subset sum -/

/-- The canonical ground set `[n] = {1, ..., n}` of positive integers. -/
def groundSet (n : ℕ) : Finset ℕ := Finset.Icc 1 n

/-- The sum `∑ i ∈ S, i` of elements of a finite set `S ⊆ ℕ`. -/
def setSum (S : Finset ℕ) : ℕ := ∑ i ∈ S, i

theorem setSum_eq (S : Finset ℕ) : setSum S = ∑ i ∈ S, i := by
  rfl

@[simp]
theorem mem_groundSet {n i : ℕ} : i ∈ groundSet n ↔ 1 ≤ i ∧ i ≤ n :=
  Finset.mem_Icc

@[simp]
theorem card_groundSet (n : ℕ) : (groundSet n).card = n := by
  simp [groundSet]

theorem one_le_of_mem_groundSet {n i : ℕ} (hi : i ∈ groundSet n) : 1 ≤ i :=
  (mem_groundSet.mp hi).1

theorem le_of_mem_groundSet {n i : ℕ} (hi : i ∈ groundSet n) : i ≤ n :=
  (mem_groundSet.mp hi).2

theorem groundSet_succ (n : ℕ) : groundSet (n + 1) = insert (n + 1) (groundSet n) := by
  ext x
  simp only [mem_groundSet, Finset.mem_insert]
  omega

theorem two_mul_setSum_groundSet (n : ℕ) : 2 * setSum (groundSet n) = n * (n + 1) := by
  induction n with
  | zero => simp [groundSet, setSum]
  | succ n ih =>
    have hnot : n + 1 ∉ groundSet n := by simp
    rw [groundSet_succ, setSum, Finset.sum_insert hnot]
    change 2 * (n + 1 + setSum (groundSet n)) = (n + 1) * (n + 1 + 1)
    nlinarith

theorem setSum_insert {S : Finset ℕ} {a : ℕ} (ha : a ∉ S) :
    setSum (insert a S) = a + setSum S :=
  Finset.sum_insert ha

theorem setSum_le_card_mul_n {n : ℕ} {S : Finset ℕ} (hS : S ⊆ groundSet n) :
    setSum S ≤ S.card * n := by
  calc setSum S = ∑ i ∈ S, i := rfl
    _ ≤ ∑ _i ∈ S, n := Finset.sum_le_sum fun i hi => le_of_mem_groundSet (hS hi)
    _ = S.card * n := by simp

theorem one_le_setSum_of_nonempty {n : ℕ} {S : Finset ℕ} (hS : S ⊆ groundSet n)
    (hne : S.Nonempty) : 1 ≤ setSum S := by
  obtain ⟨a, ha⟩ := hne
  have ha1 : 1 ≤ a := one_le_of_mem_groundSet (hS ha)
  have hle : a ≤ setSum S :=
    Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) ha
  exact ha1.trans hle

theorem setSum_lt_of_ssubset_groundSet {n : ℕ} {S : Finset ℕ} (hS : S ⊂ groundSet n) :
    setSum S < setSum (groundSet n) := by
  obtain ⟨a, haG, haS⟩ := Finset.exists_of_ssubset hS
  have ha1 : 1 ≤ a := one_le_of_mem_groundSet haG
  have hsub : insert a S ⊆ groundSet n := Finset.insert_subset haG hS.subset
  have hle : setSum (insert a S) ≤ setSum (groundSet n) :=
    Finset.sum_le_sum_of_subset hsub
  rw [setSum_insert haS] at hle
  omega

/-! ### $\Pi$-matroids (`def:Matroid`, `lem:1`) -/

/-- Family `𝒥_{n,k}` of subsets of `[n]` with strictly fewer than `k` elements (`def:Matroid`). -/
def piFamilyJ (n k : ℕ) : Set (Finset ℕ) :=
  {S | S ⊆ groundSet n ∧ S.card < k}

/-- Family `𝒦_{n,k,α}` of `k`-element subsets of `[n]` with sum `≠ α` (`def:Matroid`). -/
def piFamilyK (n k α : ℕ) : Set (Finset ℕ) :=
  {S | S ⊆ groundSet n ∧ S.card = k ∧ setSum S ≠ α}

/-- Family `ℒ_{n,k,α}(secret)` of `k`-element subsets of `[n]` in `secret` with sum `α`
(`def:Matroid`). -/
def piFamilyL (n k α : ℕ) (secret : Set (Finset ℕ)) : Set (Finset ℕ) :=
  {S | S ⊆ groundSet n ∧ S.card = k ∧ setSum S = α ∧ S ∈ secret}

/-- Finite-set independence predicate `ℐ_{n,k,α}(secret) = 𝒥 ∪ 𝒦 ∪ ℒ(secret)` (`def:Matroid`). -/
def piIndepPred (n k α : ℕ) (secret : Set (Finset ℕ)) (S : Finset ℕ) : Prop :=
  S ∈ piFamilyJ n k ∨ S ∈ piFamilyK n k α ∨ S ∈ piFamilyL n k α secret

/-- Set-level lift of `piIndepPred` for constructing a Mathlib `Matroid ℕ`. -/
def piIndepSet (n k α : ℕ) (secret : Set (Finset ℕ)) (A : Set ℕ) : Prop :=
  ∃ S : Finset ℕ, (S : Set ℕ) = A ∧ piIndepPred n k α secret S

/-- Semantic characterization of `piIndepPred` for downstream modules. -/
theorem piIndepPred_iff {n k α : ℕ} {secret : Set (Finset ℕ)} {S : Finset ℕ} :
    piIndepPred n k α secret S ↔
      S ⊆ groundSet n ∧ (S.card < k ∨ (S.card = k ∧ (setSum S ≠ α ∨ S ∈ secret))) := by
  constructor
  · rintro (⟨hsub, hlt⟩ | ⟨hsub, hcard, hne⟩ | ⟨hsub, hcard, -, hmem⟩)
    · exact ⟨hsub, Or.inl hlt⟩
    · exact ⟨hsub, Or.inr ⟨hcard, Or.inl hne⟩⟩
    · exact ⟨hsub, Or.inr ⟨hcard, Or.inr hmem⟩⟩
  · rintro ⟨hsub, hlt | ⟨hcard, hne | hmem⟩⟩
    · exact Or.inl ⟨hsub, hlt⟩
    · exact Or.inr (Or.inl ⟨hsub, hcard, hne⟩)
    · by_cases hsum : setSum S = α
      · exact Or.inr (Or.inr ⟨hsub, hcard, hsum, hmem⟩)
      · exact Or.inr (Or.inl ⟨hsub, hcard, hsum⟩)

theorem piIndepPred_subset_groundSet {n k α : ℕ} {secret : Set (Finset ℕ)} {S : Finset ℕ}
    (hS : piIndepPred n k α secret S) : S ⊆ groundSet n := by
  rcases hS with h | h | h
  · exact h.1
  · exact h.1
  · exact h.1

theorem piIndepPred_card_le {n k α : ℕ} {secret : Set (Finset ℕ)} {S : Finset ℕ}
    (hS : piIndepPred n k α secret S) : S.card ≤ k := by
  rcases hS with h | h | h
  · exact Nat.le_of_lt h.2
  · exact h.2.1.le
  · exact h.2.1.le

theorem piIndepPred_empty {n k α : ℕ} (hk : 0 < k) (secret : Set (Finset ℕ)) :
    piIndepPred n k α secret ∅ :=
  Or.inl ⟨Finset.empty_subset _, by simpa using hk⟩

theorem piIndepPred_subset {n k α : ℕ} {secret : Set (Finset ℕ)} {B A : Finset ℕ}
    (hA : piIndepPred n k α secret A) (hBA : B ⊆ A) : piIndepPred n k α secret B := by
  by_cases hEq : B = A
  · rwa [hEq]
  · have hlt : B.card < A.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hBA, hEq⟩)
    exact Or.inl ⟨hBA.trans (piIndepPred_subset_groundSet hA),
      lt_of_lt_of_le hlt (piIndepPred_card_le hA)⟩

/-- Finite-set exchange property for `piIndepPred`, following the proof of Lemma 2.2 (`lem:1`). -/
theorem piIndepPred_aug {n k α : ℕ} {secret : Set (Finset ℕ)} {B A : Finset ℕ}
    (hB : piIndepPred n k α secret B) (hA : piIndepPred n k α secret A) (hlt : B.card < A.card) :
    ∃ e ∈ A, e ∉ B ∧ piIndepPred n k α secret (insert e B) := by
  have hA_le : A.card ≤ k := piIndepPred_card_le hA
  have hB_sub : B ⊆ groundSet n := piIndepPred_subset_groundSet hB
  have hA_sub : A ⊆ groundSet n := piIndepPred_subset_groundSet hA
  by_cases hB_lt : B.card + 1 < k
  · -- Case 1: `|B| < k - 1`, so any `e ∈ A \ B` yields `B + e ∈ 𝒥`.
    obtain ⟨e, heA, heB⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    refine ⟨e, heA, heB, Or.inl ⟨Finset.insert_subset (hA_sub heA) hB_sub, ?_⟩⟩
    rw [Finset.card_insert_of_notMem heB]
    exact hB_lt
  · -- Case 2: `|B| = k - 1` and `|A| = k`.
    have hA_eq : A.card = k := by omega
    have hB_eq : B.card + 1 = k := by omega
    by_cases hBA : B ⊆ A
    · -- Subcase 2a: `B ⊆ A`, so `B + e = A ∈ ℐ(secret)`.
      obtain ⟨e, heA, heB⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      have hEq : insert e B = A := by
        apply Finset.eq_of_subset_of_card_le (Finset.insert_subset heA hBA)
        rw [Finset.card_insert_of_notMem heB]
        omega
      exact ⟨e, heA, heB, hEq.symm ▸ hA⟩
    · -- Subcase 2b: `B ⊄ A`, so `|A \ B| ≥ 2` and one of two distinct elements avoids sum `α`.
      have hinter_lt : (A ∩ B).card < B.card := by
        refine Finset.card_lt_card
          (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_right, ?_⟩)
        intro hEq
        exact hBA (hEq ▸ Finset.inter_subset_left)
      have hsdiff_gt : 1 < (A \ B).card := by
        have hpart := Finset.card_sdiff_add_card_inter A B
        omega
      obtain ⟨e, he, f, hf, hef⟩ := Finset.one_lt_card.mp hsdiff_gt
      have heA : e ∈ A := (Finset.mem_sdiff.mp he).1
      have heB : e ∉ B := (Finset.mem_sdiff.mp he).2
      have hfA : f ∈ A := (Finset.mem_sdiff.mp hf).1
      have hfB : f ∉ B := (Finset.mem_sdiff.mp hf).2
      by_cases hsum_e : setSum (insert e B) ≠ α
      · refine ⟨e, heA, heB, Or.inr (Or.inl ⟨Finset.insert_subset (hA_sub heA) hB_sub, ?_, hsum_e⟩)⟩
        rw [Finset.card_insert_of_notMem heB]
        exact hB_eq
      · push Not at hsum_e
        have hsum_f : setSum (insert f B) ≠ α := by
          rw [setSum_insert heB] at hsum_e
          rw [setSum_insert hfB]
          intro hEq
          exact hef (by omega)
        refine ⟨f, hfA, hfB, Or.inr (Or.inl ⟨Finset.insert_subset (hA_sub hfA) hB_sub, ?_, hsum_f⟩)⟩
        rw [Finset.card_insert_of_notMem hfB]
        exact hB_eq

theorem piIndepSet_iff_finset {n k α : ℕ} {secret : Set (Finset ℕ)} {S : Finset ℕ} :
    piIndepSet n k α secret (S : Set ℕ) ↔ piIndepPred n k α secret S := by
  constructor
  · rintro ⟨T, hTS, hT⟩
    have : T = S := Finset.coe_injective hTS
    rwa [← this]
  · intro hS
    exact ⟨S, rfl, hS⟩

/-- Helper `IndepMatroid` construction for Lemma 2.2 (`lem:1`). -/
private def piIndepMatroid (n k α : ℕ) (hk : 0 < k) (secret : Set (Finset ℕ)) :
    IndepMatroid ℕ :=
  IndepMatroid.ofFinite (E := (groundSet n : Set ℕ)) (Finset.finite_toSet (groundSet n))
    (piIndepSet n k α secret)
    (by exact ⟨∅, by simp, piIndepPred_empty hk secret⟩)
    (by
      intro I J hJ hIJ
      obtain ⟨A, rfl, hA⟩ := hJ
      have hIfin : I.Finite := (Finset.finite_toSet A).subset hIJ
      refine ⟨hIfin.toFinset, Set.Finite.coe_toFinset hIfin, ?_⟩
      refine piIndepPred_subset hA ?_
      intro x hx
      exact Finset.mem_coe.mp (hIJ ((Set.Finite.mem_toFinset hIfin).mp hx)))
    (by
      intro I J hI hJ hcard
      obtain ⟨B, rfl, hB⟩ := hI
      obtain ⟨A, rfl, hA⟩ := hJ
      rw [Set.ncard_coe_finset, Set.ncard_coe_finset] at hcard
      obtain ⟨e, heA, heB, hins⟩ := piIndepPred_aug hB hA hcard
      exact ⟨e, Finset.mem_coe.mpr heA, by simpa using heB,
        ⟨insert e B, by simp, hins⟩⟩)
    (by
      intro I hI
      obtain ⟨S, rfl, hS⟩ := hI
      exact Finset.coe_subset.mpr (piIndepPred_subset_groundSet hS))

/-- The $\Pi$-matroid `M_{n,k,α}(secret)` on ground set `[n]` (`def:Matroid`, `lem:1`). -/
def piMatroid (n k α : ℕ) (_hn : 0 < n) (hk : 0 < k) (_hα : 0 < α) (secret : Set (Finset ℕ)) :
    Matroid ℕ :=
  (piIndepMatroid n k α hk secret).matroid

@[simp]
theorem piMatroid_E (n k α : ℕ) (hn : 0 < n) (hk : 0 < k) (hα : 0 < α)
    (secret : Set (Finset ℕ)) :
    (piMatroid n k α hn hk hα secret).E = (groundSet n : Set ℕ) := by
  rfl

theorem piMatroid_indep_finset_iff (n k α : ℕ) (hn : 0 < n) (hk : 0 < k) (hα : 0 < α)
    (secret : Set (Finset ℕ)) (S : Finset ℕ) :
    (piMatroid n k α hn hk hα secret).Indep (S : Set ℕ) ↔ piIndepPred n k α secret S := by
  change piIndepSet n k α secret (S : Set ℕ) ↔ piIndepPred n k α secret S
  exact piIndepSet_iff_finset

/-- **Lemma 2.2 (`lem:1`)**: For every `n, k, α > 0` and `secret ⊆ 2^[n]`, `M_{n,k,α}(secret)` is
a finite matroid with ground set `[n]` and independent sets `ℐ_{n,k,α}(secret)`. -/
theorem piMatroid_isMatroid (n k α : ℕ) (hn : 0 < n) (hk : 0 < k) (hα : 0 < α)
    (secret : Set (Finset ℕ)) :
    ∃ M : Matroid ℕ, M.E = (groundSet n : Set ℕ) ∧
      ∀ S : Finset ℕ, M.Indep (S : Set ℕ) ↔ piIndepPred n k α secret S :=
  ⟨piMatroid n k α hn hk hα secret, piMatroid_E n k α hn hk hα secret,
    piMatroid_indep_finset_iff n k α hn hk hα secret⟩

theorem piMatroid_indep_card_le {n k α : ℕ} {hn : 0 < n} {hk : 0 < k} {hα : 0 < α}
    {secret : Set (Finset ℕ)} {S : Finset ℕ}
    (hS : (piMatroid n k α hn hk hα secret).Indep (S : Set ℕ)) : S.card ≤ k :=
  piIndepPred_card_le ((piMatroid_indep_finset_iff n k α hn hk hα secret S).mp hS)

theorem piMatroid_isBase_of_card_eq {n k α : ℕ} {hn : 0 < n} {hk : 0 < k} {hα : 0 < α}
    {secret : Set (Finset ℕ)} {S : Finset ℕ}
    (hS : (piMatroid n k α hn hk hα secret).Indep (S : Set ℕ)) (hcard : S.card = k) :
    (piMatroid n k α hn hk hα secret).IsBase (S : Set ℕ) := by
  rw [Matroid.isBase_iff_maximal_indep]
  refine ⟨hS, ?_⟩
  intro T hT hST
  have hTfin : T.Finite := (Finset.finite_toSet (groundSet n)).subset hT.subset_ground
  have hTcard : hTfin.toFinset.card ≤ k := by
    have hTi : (piMatroid n k α hn hk hα secret).Indep (hTfin.toFinset : Set ℕ) := by
      simpa [Set.Finite.coe_toFinset] using hT
    exact piMatroid_indep_card_le hTi
  have hsub : S ⊆ hTfin.toFinset := by
    intro x hx
    exact (Set.Finite.mem_toFinset hTfin).mpr (hST (Finset.mem_coe.mpr hx))
  have hEq : S = hTfin.toFinset := Finset.eq_of_subset_of_card_le hsub (by omega)
  rw [hEq, Set.Finite.coe_toFinset]

/-- If `1 ≤ k < n`, there exist two `k`-element subsets of `[n]` with distinct sums, so
`𝒦_{n,k,α}` is nonempty. -/
theorem exists_mem_piFamilyK_of_lt {n k α : ℕ} (hk : 0 < k) (hkn : k < n) :
    ∃ S : Finset ℕ, S ∈ piFamilyK n k α := by
  let S₁ : Finset ℕ := Finset.Icc 1 k
  let S₂ : Finset ℕ := insert (k + 1) (Finset.Icc 1 (k - 1))
  have hS₁_sub : S₁ ⊆ groundSet n := by
    intro x hx
    simp only [S₁, Finset.mem_Icc] at hx
    exact mem_groundSet.mpr ⟨hx.1, by omega⟩
  have hS₁_card : S₁.card = k := by simp [S₁]
  have hnot : k + 1 ∉ Finset.Icc 1 (k - 1) := by
    simp only [Finset.mem_Icc]
    omega
  have hS₂_sub : S₂ ⊆ groundSet n := by
    intro x hx
    simp only [S₂, Finset.mem_insert, Finset.mem_Icc] at hx
    rcases hx with rfl | hx
    · exact mem_groundSet.mpr ⟨by omega, by omega⟩
    · exact mem_groundSet.mpr ⟨hx.1, by omega⟩
  have hS₂_card : S₂.card = k := by
    rw [Finset.card_insert_of_notMem hnot, Nat.card_Icc]
    omega
  have hS₁_eq : S₁ = insert k (Finset.Icc 1 (k - 1)) := by
    ext x
    simp only [S₁, Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnot_k : k ∉ Finset.Icc 1 (k - 1) := by
    simp only [Finset.mem_Icc]
    omega
  have hsum_ne : setSum S₁ ≠ setSum S₂ := by
    rw [hS₁_eq, setSum_insert hnot_k]
    change k + setSum (Finset.Icc 1 (k - 1)) ≠ setSum (insert (k + 1) (Finset.Icc 1 (k - 1)))
    rw [setSum_insert hnot]
    omega
  by_cases h1 : setSum S₁ ≠ α
  · exact ⟨S₁, hS₁_sub, hS₁_card, h1⟩
  · push Not at h1
    exact ⟨S₂, hS₂_sub, hS₂_card, by omega⟩

/-- Exact rank of `piMatroid n k α secret` when `1 ≤ k ≤ n`. -/
theorem piMatroid_eRank_toNat {n k α : ℕ} (hn : 0 < n) (hk : 0 < k) (hkn : k ≤ n) (hα : 0 < α)
    (secret : Set (Finset ℕ)) [Decidable (groundSet n ∈ secret)] :
    (piMatroid n k α hn hk hα secret).eRank.toNat =
      if k < n ∨ setSum (groundSet n) ≠ α ∨ groundSet n ∈ secret then k else k - 1 := by
  let M := piMatroid n k α hn hk hα secret
  split_ifs with hfull
  · have hex : ∃ S : Finset ℕ, M.Indep (S : Set ℕ) ∧ S.card = k := by
      rcases hfull with hlt | hsum | hmem
      · obtain ⟨S, hS⟩ := exists_mem_piFamilyK_of_lt (α := α) hk hlt
        exact ⟨S, (piMatroid_indep_finset_iff n k α hn hk hα secret S).mpr (Or.inr (Or.inl hS)),
          hS.2.1⟩
      · rcases eq_or_lt_of_le hkn with rfl | hlt
        · exact ⟨groundSet k,
            (piMatroid_indep_finset_iff k k α hn hk hα secret (groundSet k)).mpr
              (Or.inr (Or.inl ⟨Finset.Subset.rfl, card_groundSet k, hsum⟩)),
            card_groundSet k⟩
        · obtain ⟨S, hS⟩ := exists_mem_piFamilyK_of_lt (α := α) hk hlt
          exact ⟨S, (piMatroid_indep_finset_iff n k α hn hk hα secret S).mpr (Or.inr (Or.inl hS)),
            hS.2.1⟩
      · rcases eq_or_lt_of_le hkn with rfl | hlt
        · by_cases hsum : setSum (groundSet k) = α
          · exact ⟨groundSet k,
              (piMatroid_indep_finset_iff k k α hn hk hα secret (groundSet k)).mpr
                (Or.inr (Or.inr ⟨Finset.Subset.rfl, card_groundSet k, hsum, hmem⟩)),
              card_groundSet k⟩
          · exact ⟨groundSet k,
              (piMatroid_indep_finset_iff k k α hn hk hα secret (groundSet k)).mpr
                (Or.inr (Or.inl ⟨Finset.Subset.rfl, card_groundSet k, hsum⟩)),
              card_groundSet k⟩
        · obtain ⟨S, hS⟩ := exists_mem_piFamilyK_of_lt (α := α) hk hlt
          exact ⟨S, (piMatroid_indep_finset_iff n k α hn hk hα secret S).mpr (Or.inr (Or.inl hS)),
            hS.2.1⟩
    obtain ⟨S, hS_ind, hS_card⟩ := hex
    have hB : M.IsBase (S : Set ℕ) := piMatroid_isBase_of_card_eq hS_ind hS_card
    have hrk : M.eRank = (S : Set ℕ).encard := hB.encard_eq_eRank.symm
    rw [hrk, Set.encard_coe_eq_coe_finsetCard, ENat.toNat_natCast, hS_card]
  · push Not at hfull
    obtain ⟨hge, hsum, hnotmem⟩ := hfull
    have hkeq : k = n := le_antisymm hkn hge
    subst hkeq
    let B : Finset ℕ := Finset.Icc 1 (k - 1)
    have hB_sub : B ⊆ groundSet k := by
      intro x hx
      simp only [B, Finset.mem_Icc] at hx
      exact mem_groundSet.mpr ⟨hx.1, by omega⟩
    have hB_card : B.card = k - 1 := by simp [B]
    have hB_ind : M.Indep (B : Set ℕ) :=
      (piMatroid_indep_finset_iff k k α hn hk hα secret B).mpr (Or.inl ⟨hB_sub, by omega⟩)
    have hB_base : M.IsBase (B : Set ℕ) := by
      rw [Matroid.isBase_iff_maximal_indep]
      refine ⟨hB_ind, ?_⟩
      intro T hT hBT
      have hTfin : T.Finite := (Finset.finite_toSet (groundSet k)).subset hT.subset_ground
      have hTsub : hTfin.toFinset ⊆ groundSet k := by
        intro x hx
        exact Finset.mem_coe.mp (hT.subset_ground ((Set.Finite.mem_toFinset hTfin).mp hx))
      have hTi : piIndepPred k k α secret hTfin.toFinset := by
        refine (piMatroid_indep_finset_iff k k α hn hk hα secret hTfin.toFinset).mp ?_
        simpa [Set.Finite.coe_toFinset] using hT
      have hTcard_lt : hTfin.toFinset.card < k := by
        rcases hTi with h | h | h
        · exact h.2
        · have hEq : hTfin.toFinset = groundSet k :=
            Finset.eq_of_subset_of_card_le hTsub (by rw [card_groundSet, h.2.1])
          exact absurd (hEq ▸ hsum) h.2.2
        · have hEq : hTfin.toFinset = groundSet k :=
            Finset.eq_of_subset_of_card_le hTsub (by rw [card_groundSet, h.2.1])
          exact absurd (hEq ▸ h.2.2.2) hnotmem
      have hsub : B ⊆ hTfin.toFinset := by
        intro x hx
        exact (Set.Finite.mem_toFinset hTfin).mpr (hBT (Finset.mem_coe.mpr hx))
      have hEq : B = hTfin.toFinset := Finset.eq_of_subset_of_card_le hsub (by omega)
      rw [hEq, Set.Finite.coe_toFinset]
    have hrk : M.eRank = (B : Set ℕ).encard := hB_base.encard_eq_eRank.symm
    rw [hrk, Set.encard_coe_eq_coe_finsetCard, ENat.toNat_natCast, hB_card]

/-! ### Exact Matroid Basis (`def:EMB`, `def:EMBpi`, `obs:YesNo`) -/

/-- An instance `I = (E, ℐ, c, T)` of Exact Matroid Basis (`def:EMB`). -/
@[ext]
structure EMBInstance where
  /-- Finite ground set `E ⊆ ℕ`. -/
  ground : Finset ℕ
  /-- Underlying matroid `(E, ℐ)`. -/
  matroid : Matroid ℕ
  /-- The matroid's ground set equals `ground`. -/
  ground_eq : matroid.E = (ground : Set ℕ)
  /-- Nonnegative integer weight function `c : E → ℕ`. -/
  weight : ℕ → ℕ
  /-- Target weight `T ∈ ℕ`. -/
  target : ℕ

namespace EMBInstance

/-- The rank `k_I` of the matroid of an EMB instance. -/
noncomputable def rank (I : EMBInstance) : ℕ :=
  I.matroid.eRank.toNat

/-- Total weight `c(E) = ∑ e ∈ E, c(e)` of all elements in the ground set. -/
def totalWeight (I : EMBInstance) : ℕ :=
  ∑ e ∈ I.ground, I.weight e

/-- A solution of an EMB instance `I` is a basis `S` of `I.matroid` with `c(S) = T` (`def:EMB`). -/
def IsSolution (I : EMBInstance) (S : Finset ℕ) : Prop :=
  I.matroid.IsBase (S : Set ℕ) ∧ ∑ e ∈ S, I.weight e = I.target

/-- `I` is a "yes"-instance of EMB iff it admits at least one solution (`def:EMB`). -/
def IsYes (I : EMBInstance) : Prop :=
  ∃ S : Finset ℕ, I.IsSolution S

theorem isSolution_iff {I : EMBInstance} {S : Finset ℕ} :
    I.IsSolution S ↔ I.matroid.IsBase (S : Set ℕ) ∧ ∑ e ∈ S, I.weight e = I.target := by
  rfl

theorem isYes_iff {I : EMBInstance} :
    I.IsYes ↔ ∃ S : Finset ℕ, I.IsSolution S := by
  rfl

theorem totalWeight_eq (I : EMBInstance) : I.totalWeight = ∑ e ∈ I.ground, I.weight e := by
  rfl

theorem rank_eq (I : EMBInstance) : I.rank = I.matroid.eRank.toNat := by
  rfl

theorem eRank_eq_rank (I : EMBInstance) : I.matroid.eRank = (I.rank : ℕ∞) := by
  have hle : I.matroid.eRank ≤ (I.ground : Set ℕ).encard := by
    rw [← I.ground_eq]
    exact I.matroid.eRank_le_encard_ground
  have hne : I.matroid.eRank ≠ ⊤ := by
    intro htop
    rw [htop, Set.encard_coe_eq_coe_finsetCard] at hle
    exact (ENat.natCast_lt_top I.ground.card).not_ge hle
  exact (ENat.natCast_toNat hne).symm

theorem card_eq_rank_of_isBase {I : EMBInstance} {S : Finset ℕ}
    (hS : I.matroid.IsBase (S : Set ℕ)) : S.card = I.rank := by
  have h := hS.encard_eq_eRank
  rw [Set.encard_coe_eq_coe_finsetCard, I.eRank_eq_rank] at h
  exact Nat.cast_injective h

theorem card_le_rank_of_indep {I : EMBInstance} {S : Finset ℕ}
    (hS : I.matroid.Indep (S : Set ℕ)) : S.card ≤ I.rank := by
  have h := hS.encard_le_eRank
  rw [Set.encard_coe_eq_coe_finsetCard, I.eRank_eq_rank] at h
  exact Nat.cast_le.mp h

theorem isBase_of_indep_card_eq_rank {I : EMBInstance} {S : Finset ℕ}
    (hS : I.matroid.Indep (S : Set ℕ)) (hcard : S.card = I.rank) :
    I.matroid.IsBase (S : Set ℕ) := by
  rw [Matroid.isBase_iff_maximal_indep]
  refine ⟨hS, ?_⟩
  intro T hT hST
  have hTfin : T.Finite := (Finset.finite_toSet I.ground).subset (I.ground_eq ▸ hT.subset_ground)
  have hTi : I.matroid.Indep (hTfin.toFinset : Set ℕ) := by
    simpa [Set.Finite.coe_toFinset] using hT
  have hTle : hTfin.toFinset.card ≤ I.rank := I.card_le_rank_of_indep hTi
  have hsub : S ⊆ hTfin.toFinset := by
    intro x hx
    exact (Set.Finite.mem_toFinset hTfin).mpr (hST (Finset.mem_coe.mpr hx))
  have hEq : S = hTfin.toFinset := Finset.eq_of_subset_of_card_le hsub (by omega)
  rw [hEq, Set.Finite.coe_toFinset]

theorem isBase_iff_indep_card_eq_rank {I : EMBInstance} {S : Finset ℕ} :
    I.matroid.IsBase (S : Set ℕ) ↔ I.matroid.Indep (S : Set ℕ) ∧ S.card = I.rank :=
  ⟨fun h => ⟨h.indep, I.card_eq_rank_of_isBase h⟩,
    fun ⟨h1, h2⟩ => I.isBase_of_indep_card_eq_rank h1 h2⟩

theorem rank_le_card_ground (I : EMBInstance) : I.rank ≤ I.ground.card := by
  have hle : I.matroid.eRank ≤ (I.ground : Set ℕ).encard := by
    rw [← I.ground_eq]
    exact I.matroid.eRank_le_encard_ground
  rw [I.eRank_eq_rank, Set.encard_coe_eq_coe_finsetCard] at hle
  exact Nat.cast_le.mp hle

theorem subset_ground_of_indep {I : EMBInstance} {S : Finset ℕ}
    (hS : I.matroid.Indep (S : Set ℕ)) : S ⊆ I.ground := by
  have h := hS.subset_ground
  rw [I.ground_eq] at h
  exact Finset.coe_subset.mp h

end EMBInstance

/-- The induced EMB instance `I_{n,k,α}(secret) = ([n], ℐ_{n,k,α}(secret), id_n, α)`
(`def:EMBpi`). -/
def inducedEMB (n k α : ℕ) (hn : 0 < n) (hk : 0 < k) (hα : 0 < α) (secret : Set (Finset ℕ)) :
    EMBInstance where
  ground := groundSet n
  matroid := piMatroid n k α hn hk hα secret
  ground_eq := piMatroid_E n k α hn hk hα secret
  weight := id
  target := α

@[simp]
theorem inducedEMB_ground (n k α : ℕ) (hn : 0 < n) (hk : 0 < k) (hα : 0 < α)
    (secret : Set (Finset ℕ)) :
    (inducedEMB n k α hn hk hα secret).ground = groundSet n := by
  rfl

@[simp]
theorem inducedEMB_matroid (n k α : ℕ) (hn : 0 < n) (hk : 0 < k) (hα : 0 < α)
    (secret : Set (Finset ℕ)) :
    (inducedEMB n k α hn hk hα secret).matroid = piMatroid n k α hn hk hα secret := by
  rfl

@[simp]
theorem inducedEMB_weight (n k α : ℕ) (hn : 0 < n) (hk : 0 < k) (hα : 0 < α)
    (secret : Set (Finset ℕ)) :
    (inducedEMB n k α hn hk hα secret).weight = id := by
  rfl

@[simp]
theorem inducedEMB_target (n k α : ℕ) (hn : 0 < n) (hk : 0 < k) (hα : 0 < α)
    (secret : Set (Finset ℕ)) :
    (inducedEMB n k α hn hk hα secret).target = α := by
  rfl

/-- **Observation 2.4 (`obs:YesNo`)** (solution-level characterization): under the Section 2
standing hypothesis `k ∈ [n]`, a subset `S ⊆ [n]` is a solution of `I_{n,k,α}(secret)` iff
`S ∈ secret`, `|S| = k`, and `sum(S) = α`. -/
theorem inducedEMB_isSolution_iff {n k α : ℕ} (hn : 0 < n) (hk : 0 < k) (hkn : k ≤ n) (hα : 0 < α)
    (secret : Set (Finset ℕ)) (S : Finset ℕ) :
    (inducedEMB n k α hn hk hα secret).IsSolution S ↔
      S ⊆ groundSet n ∧ S ∈ secret ∧ S.card = k ∧ setSum S = α := by
  classical
  constructor
  · rintro ⟨hB, hsum⟩
    have hsum' : setSum S = α := hsum
    have hind : piIndepPred n k α secret S :=
      (piMatroid_indep_finset_iff n k α hn hk hα secret S).mp hB.indep
    have hsub : S ⊆ groundSet n := piIndepPred_subset_groundSet hind
    have hcard : S.card = (inducedEMB n k α hn hk hα secret).rank :=
      (inducedEMB n k α hn hk hα secret).card_eq_rank_of_isBase hB
    have hrk := piMatroid_eRank_toNat hn hk hkn hα secret
    change (inducedEMB n k α hn hk hα secret).rank = _ at hrk
    split_ifs at hrk with hfull
    · have hSk : S.card = k := hcard.trans hrk
      rcases hind with h | h | h
      · exact absurd hSk (ne_of_lt h.2)
      · exact absurd hsum' h.2.2
      · exact ⟨hsub, h.2.2.2, hSk, hsum'⟩
    · push Not at hfull
      obtain ⟨hge, hsumG, -⟩ := hfull
      have hkeq : k = n := le_antisymm hkn hge
      have hS_lt : S.card < n := by omega
      have hssub : S ⊂ groundSet n :=
        Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun hEq => by
          rw [hEq, card_groundSet] at hS_lt; omega⟩
      have hlt := setSum_lt_of_ssubset_groundSet hssub
      rw [hsum', hsumG] at hlt
      exact (lt_irrefl α hlt).elim
  · rintro ⟨hsub, hmem, hcard, hsum⟩
    have hind : (piMatroid n k α hn hk hα secret).Indep (S : Set ℕ) :=
      (piMatroid_indep_finset_iff n k α hn hk hα secret S).mpr
        (Or.inr (Or.inr ⟨hsub, hcard, hsum, hmem⟩))
    exact ⟨piMatroid_isBase_of_card_eq hind hcard, hsum⟩

/-- **Observation 2.4 (`obs:YesNo`)**: under the Section 2 standing hypothesis `k ∈ [n]`,
`I_{n,k,α}(secret)` is a "yes"-instance iff there is `S ∈ secret` with `S ⊆ [n]`, `|S| = k`, and
`sum(S) = α`. -/
theorem inducedEMB_isYes_iff {n k α : ℕ} (hn : 0 < n) (hk : 0 < k) (hkn : k ≤ n) (hα : 0 < α)
    (secret : Set (Finset ℕ)) :
    (inducedEMB n k α hn hk hα secret).IsYes ↔
      ∃ S ∈ secret, S ⊆ groundSet n ∧ S.card = k ∧ setSum S = α := by
  constructor
  · rintro ⟨S, hS⟩
    obtain ⟨hsub, hmem, hcard, hsum⟩ := (inducedEMB_isSolution_iff hn hk hkn hα secret S).mp hS
    exact ⟨S, hmem, hsub, hcard, hsum⟩
  · rintro ⟨S, hmem, hsub, hcard, hsum⟩
    exact ⟨S, (inducedEMB_isSolution_iff hn hk hkn hα secret S).mpr ⟨hsub, hmem, hcard, hsum⟩⟩

/-! ### Combinatorial family `ℱ_{n,k,α}` and Claim 2.5 (`claim:H1`) -/

/-- The finite collection `ℱ_{n,k,α} = {S ⊆ [n] | |S| = k ∧ sum(S) = α}`. -/
def familyF (n k α : ℕ) : Finset (Finset ℕ) :=
  ((groundSet n).powersetCard k).filter fun S => setSum S = α

theorem mem_familyF {n k α : ℕ} {S : Finset ℕ} :
    S ∈ familyF n k α ↔ S ⊆ groundSet n ∧ S.card = k ∧ setSum S = α := by
  simp only [familyF, Finset.mem_filter, Finset.mem_powersetCard, and_assoc]

/-- Elementary exponential-beats-polynomial bound over `ℕ`: for every `C, e : ℕ`, there exists
`n > 0` such that `C * n ^ e < 2 ^ n - 1`. -/
private theorem exists_mul_pow_lt_two_pow_sub_one (C e : ℕ) :
    ∃ n : ℕ, 0 < n ∧ C * n ^ e < 2 ^ n - 1 := by
  have hsq : ∀ m ≥ 5, m * m < 2 ^ m := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => decide
    | succ k hk ih =>
      have hstep : (k + 1) * (k + 1) ≤ 2 * (k * k) := by nlinarith
      calc (k + 1) * (k + 1) ≤ 2 * (k * k) := hstep
        _ < 2 * 2 ^ k := by omega
        _ = 2 ^ (k + 1) := by ring
  set m := max 5 ((e + 1) + (C + 2) + 1)
  have hm5 : 5 ≤ m := le_max_left _ _
  have hmab : (e + 1) + (C + 2) + 1 ≤ m := le_max_right _ _
  have hm : (e + 1) * m + (C + 2) < 2 ^ m := by
    have h1 : (e + 1) * m + (C + 2) ≤ m * m := by nlinarith
    exact lt_of_le_of_lt h1 (hsq m hm5)
  refine ⟨2 ^ m, by positivity, ?_⟩
  have h1 : (C + 1) * (2 ^ m) ^ e + 1 ≤ 2 ^ ((e + 1) * m + (C + 2)) := by
    have hpow : (2 ^ m) ^ e = 2 ^ (m * e) := (Nat.pow_mul 2 m e).symm
    rw [hpow]
    have hle1 : C + 1 ≤ 2 ^ (C + 1) := Nat.lt_two_pow_self.le
    calc (C + 1) * 2 ^ (m * e) + 1
        ≤ 2 ^ (C + 1) * 2 ^ (m * e) + 2 ^ (C + 1) * 2 ^ (m * e) := by
          have hpos : 1 ≤ 2 ^ (C + 1) * 2 ^ (m * e) := Nat.one_le_iff_ne_zero.mpr (by positivity)
          have hmul := Nat.mul_le_mul_right (2 ^ (m * e)) hle1
          omega
      _ = 2 * (2 ^ (C + 1) * 2 ^ (m * e)) := by ring
      _ = 2 ^ (m * e + (C + 2)) := by
          rw [← Nat.pow_add, show 2 * 2 ^ (C + 1 + m * e) = 2 ^ (C + 1 + m * e + 1) by
            rw [Nat.pow_succ, Nat.mul_comm]]
          congr 1
          omega
      _ ≤ 2 ^ ((e + 1) * m + (C + 2)) :=
          Nat.pow_le_pow_right (by omega) (by nlinarith)
  have h2 : 2 ^ ((e + 1) * m + (C + 2)) < 2 ^ (2 ^ m) :=
    Nat.pow_lt_pow_right (by omega) hm
  have h3 : C * (2 ^ m) ^ e + 1 < 2 ^ (2 ^ m) := by
    have : C * (2 ^ m) ^ e ≤ (C + 1) * (2 ^ m) ^ e :=
      Nat.mul_le_mul_right _ (Nat.le_succ C)
    omega
  omega

/-- **Claim 2.5 (`claim:H1`)**: For every `d ∈ ℕ`, there exist `n > 0`, `k ∈ [n]`, and
`α ∈ [n^2]` such that `|ℱ_{n,k,α}| > 2 * (12 * n^5)^d`. -/
theorem claim_H1 (d : ℕ) :
    ∃ n k α : ℕ, 0 < n ∧ 1 ≤ k ∧ k ≤ n ∧ 1 ≤ α ∧ α ≤ n ^ 2 ∧
      2 * (12 * n ^ 5) ^ d < (familyF n k α).card := by
  -- Step 1 (`eq:nTild`): pick `n > 0` with `2 * n^3 * (12 * n^5)^d < 2^n - 1`.
  obtain ⟨n, hn, hn_ineq⟩ := exists_mul_pow_lt_two_pow_sub_one (2 * 12 ^ d) (5 * d + 3)
  have hn_bound : 2 * n ^ 3 * (12 * n ^ 5) ^ d < 2 ^ n - 1 := by
    have hEq : 2 * n ^ 3 * (12 * n ^ 5) ^ d = 2 * 12 ^ d * n ^ (5 * d + 3) := by
      rw [mul_pow, ← pow_mul, pow_add]
      ring
    rwa [hEq]
  -- Step 2 (`eq:kTild`): pigeonhole over `k ∈ [n]` using `∑_{k=1}^n C(n,k) = 2^n - 1`.
  have hsum_choose : ∑ k ∈ groundSet n, Nat.choose n k = 2 ^ n - 1 := by
    have hfull := Nat.sum_range_choose n
    have hsplit : ∑ k ∈ Finset.range (n + 1), Nat.choose n k =
        Nat.choose n 0 + ∑ k ∈ groundSet n, Nat.choose n k := by
      have hU : Finset.range (n + 1) = insert 0 (groundSet n) := by
        ext x
        simp only [Finset.mem_range, Finset.mem_insert, mem_groundSet]
        omega
      rw [hU, Finset.sum_insert (by simp)]
    rw [hsplit, Nat.choose_zero_right] at hfull
    omega
  have hex_k : ∃ k ∈ groundSet n, 2 ^ n - 1 ≤ n * Nat.choose n k := by
    by_contra hno
    push Not at hno
    have hlt : ∑ k ∈ groundSet n, n * Nat.choose n k < ∑ _k ∈ groundSet n, (2 ^ n - 1) := by
      refine Finset.sum_lt_sum_of_nonempty ?_ fun k hk => hno k hk
      exact ⟨1, mem_groundSet.mpr ⟨le_rfl, hn⟩⟩
    rw [← Finset.mul_sum, hsum_choose, Finset.sum_const, card_groundSet, smul_eq_mul] at hlt
    omega
  obtain ⟨k, hk_mem, hk_ineq⟩ := hex_k
  have hk1 : 1 ≤ k := (mem_groundSet.mp hk_mem).1
  have hkn : k ≤ n := (mem_groundSet.mp hk_mem).2
  -- Step 3: pigeonhole over `α ∈ [n^2]` on `(groundSet n).powersetCard k`.
  have hpart :
      ∑ α ∈ groundSet (n ^ 2), (familyF n k α).card = Nat.choose n k := by
    have hcard_pc : ((groundSet n).powersetCard k).card = Nat.choose n k := by
      rw [Finset.card_powersetCard, card_groundSet]
    rw [← hcard_pc]
    have hmaps : ∀ S ∈ (groundSet n).powersetCard k, setSum S ∈ groundSet (n ^ 2) := by
      intro S hS
      rw [Finset.mem_powersetCard] at hS
      refine mem_groundSet.mpr ⟨?_, ?_⟩
      · exact one_le_setSum_of_nonempty hS.1 (Finset.card_pos.mp (by omega))
      · calc setSum S ≤ S.card * n := setSum_le_card_mul_n hS.1
          _ = k * n := by rw [hS.2]
          _ ≤ n * n := Nat.mul_le_mul_right n hkn
          _ = n ^ 2 := by ring
    exact Finset.sum_card_fiberwise_eq_card_filter _ _ setSum |>.trans (by
      rw [Finset.filter_true_of_mem hmaps])
  have hex_α : ∃ α ∈ groundSet (n ^ 2), Nat.choose n k ≤ n ^ 2 * (familyF n k α).card := by
    by_contra hno
    push Not at hno
    have hn2_pos : 1 ≤ n ^ 2 := by nlinarith
    have hlt : ∑ α ∈ groundSet (n ^ 2), n ^ 2 * (familyF n k α).card <
        ∑ _α ∈ groundSet (n ^ 2), Nat.choose n k := by
      refine Finset.sum_lt_sum_of_nonempty ?_ fun α hα => hno α hα
      exact ⟨1, mem_groundSet.mpr ⟨le_rfl, hn2_pos⟩⟩
    rw [← Finset.mul_sum, hpart, Finset.sum_const, card_groundSet, smul_eq_mul] at hlt
    omega
  obtain ⟨α, hα_mem, hα_ineq⟩ := hex_α
  have hα1 : 1 ≤ α := (mem_groundSet.mp hα_mem).1
  have hαn2 : α ≤ n ^ 2 := (mem_groundSet.mp hα_mem).2
  refine ⟨n, k, α, hn, hk1, hkn, hα1, hαn2, ?_⟩
  have hcomb : 2 * n ^ 3 * (12 * n ^ 5) ^ d < n ^ 3 * (familyF n k α).card := by
    calc 2 * n ^ 3 * (12 * n ^ 5) ^ d < 2 ^ n - 1 := hn_bound
      _ ≤ n * Nat.choose n k := hk_ineq
      _ ≤ n * (n ^ 2 * (familyF n k α).card) := Nat.mul_le_mul_left n hα_ineq
      _ = n ^ 3 * (familyF n k α).card := by ring
  have hn3_pos : 0 < n ^ 3 := by positivity
  nlinarith

end Papers.arxiv_2307_07773

end
