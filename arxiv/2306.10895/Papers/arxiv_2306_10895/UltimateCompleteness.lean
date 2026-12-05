module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shoichi Kamada, "On the construction of a family of sets of positive integers closed under taking
subsets", arXiv:2306.10895v2, https://arxiv.org/abs/2306.10895. Original paper copyright (c) 2023
Shoichi Kamada, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Papers.arxiv_2306_10895.GeneralInverse

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max

/-!
# Ultimate Completeness, `w ‖ 1_∞`, `FS(A)`, and Eq. `(4.1)`–`(4.4)` Identities

This module formalizes ultimate completeness and the `w ‖ 1_∞` characterization from Section 4,
the finite-sums operator `FS(A)` of Subsection 5.2, and the Section 4 operator identities and
counterexample witnesses for Shoichi Kamada, *On the construction of a family of sets of positive
integers closed under taking subsets* (`arXiv:2306.10895v2`).

## Main declarations

- `Papers.arxiv_2306_10895.IsUltimatelyComplete`,
  `Papers.arxiv_2306_10895.isUltimatelyComplete_def`,
  `Papers.arxiv_2306_10895.isUltimatelyComplete_iff_finite`,
  `Papers.arxiv_2306_10895.isUltimatelyComplete_iff_zeros_finite`: ultimate completeness w.r.t.
  `J` and its general characterization via finitely many zeros of `𝒢(A)`.
- `Papers.arxiv_2306_10895.concatOnes`, `Papers.arxiv_2306_10895.concatOnes_def`,
  `Papers.arxiv_2306_10895.concatOnes_nil`, `Papers.arxiv_2306_10895.concatOnes_lt`,
  `Papers.arxiv_2306_10895.concatOnes_ge`,
  `Papers.arxiv_2306_10895.finite_zeros_iff_exists_concatOnes`,
  `Papers.arxiv_2306_10895.isUltimatelyComplete_greedyF_iff_concatOnes`: finite-prefix
  sequences `w ‖ 1_∞` and equivalence with ultimate completeness of `ℱ(σ)`.
- `Papers.arxiv_2306_10895.finiteSumsOp`, `Papers.arxiv_2306_10895.finiteSumsOp_def`,
  `Papers.arxiv_2306_10895.finiteSumsOp_empty`, `Papers.arxiv_2306_10895.finiteSumsOp_mono`,
  `Papers.arxiv_2306_10895.coInfiniteOnFinset_finiteSumsOp`,
  `Papers.arxiv_2306_10895.isLowerSet_range_greedyF_finiteSumsOp`: the finite-sums operator
  `FS(A)` and verification that its greedy range satisfies Condition (I).
- `Papers.arxiv_2306_10895.IsUltimatelyCompleteFS`,
  `Papers.arxiv_2306_10895.isUltimatelyCompleteFS_def`,
  `Papers.arxiv_2306_10895.isUltimatelyCompleteFS_iff_isUltimatelyComplete`: ultimate
  completeness w.r.t. `FS`.
- `Papers.arxiv_2306_10895.inter_iUnion_prefixOp_eq_empty`,
  `Papers.arxiv_2306_10895.plusOp_add_eq`,
  `Papers.arxiv_2306_10895.sumOp_ne_iUnion_prefixOp_witness`: Section 4 identity `𝒥^+ = 𝒥` for
  `𝒥(A) = A + A`, disjointness of `A` from `⋃ i, 𝒥_i(A)`, and counterexample to `𝒥 = ⋃ i, 𝒥_i`.

## Source correspondence

- `Construction2025.tex`:
  - Section 4, Eq. `(4.1)`–`(4.4)` (`\label{eq:cJi}`, lines 544–563):
    `Papers.arxiv_2306_10895.plusOp_add_eq`,
    `Papers.arxiv_2306_10895.inter_iUnion_prefixOp_eq_empty`,
    `Papers.arxiv_2306_10895.sumOp_ne_iUnion_prefixOp_witness`.
  - Section 4, ultimate completeness and `w ‖ 1_∞` (lines 669–673):
    `Papers.arxiv_2306_10895.IsUltimatelyComplete`,
    `Papers.arxiv_2306_10895.isUltimatelyComplete_iff_finite`,
    `Papers.arxiv_2306_10895.isUltimatelyComplete_iff_zeros_finite`,
    `Papers.arxiv_2306_10895.concatOnes`,
    `Papers.arxiv_2306_10895.finite_zeros_iff_exists_concatOnes`,
    `Papers.arxiv_2306_10895.isUltimatelyComplete_greedyF_iff_concatOnes`.
  - Subsection 5.2 (`Finite sums`, lines 776–806), `FS(A)` and Remark:
    `Papers.arxiv_2306_10895.finiteSumsOp`,
    `Papers.arxiv_2306_10895.IsUltimatelyCompleteFS`,
    `Papers.arxiv_2306_10895.isUltimatelyCompleteFS_iff_isUltimatelyComplete`,
    `Papers.arxiv_2306_10895.isLowerSet_range_greedyF_finiteSumsOp`.

## Formalization notes

- `arXiv:2306.10895v2` added `𝒥^+(A) = ⋃ i, 𝒥_i^+(A)` (`plusOp`) so Eq. `(4.4)` matches
  `forbFamily`, and line 548 correctly states `𝒥^+ = 𝒥` for `𝒥(A) = A + A`
  (`Papers.arxiv_2306_10895.plusOp_add_eq`).
- However, `Construction2025.tex` line 553 still claims `𝒥 = ⋃ i, 𝒥_i` for `𝒥(A) = A + A`, which
  fails on `{1, 2}` (`Papers.arxiv_2306_10895.sumOp_ne_iUnion_prefixOp_witness`), because
  `prefixOp J A i` excludes `A` by definition and hence `A ∩ ⋃ i, prefixOp J A i = ∅` identically
  (`Papers.arxiv_2306_10895.inter_iUnion_prefixOp_eq_empty`).
- At `Construction2025.tex` line 672, ultimate completeness of `ℱ(σ)` holds as an equivalence with
  `∃ w, σ = w ‖ 1_∞` under the Section 4 hypotheses `J ∅ = ∅`, `Monotone J`, and
  `CoInfiniteOnFinset J` (`Papers.arxiv_2306_10895.isUltimatelyComplete_greedyF_iff_concatOnes`).
-/

@[expose] public section

namespace Papers.arxiv_2306_10895

open Filter Set Topology

private theorem finite_Iic_pnat (n : ℕ+) : (Set.Iic n).Finite :=
  (Set.finite_Iic (n : ℕ)).preimage PNat.coe_injective.injOn

private theorem finite_Iio_pnat (n : ℕ+) : (Set.Iio n).Finite :=
  (Set.finite_Iio (n : ℕ)).preimage PNat.coe_injective.injOn

/-! ### 1. Ultimate Completeness and `FS(A)` -/

/-- A set `A : Set ℕ+` is ultimately complete with respect to `J` if every sufficiently large
`a ∈ ℕ+ \ A` belongs to `⋃ i : ℕ+, prefixOp J A i`. -/
def IsUltimatelyComplete (J : Set ℕ+ → Set ℕ+) (A : Set ℕ+) : Prop :=
  ∀ᶠ a : ℕ+ in atTop, a ∉ A → a ∈ ⋃ i : ℕ+, prefixOp J A i

/-- Definitional equality for `Papers.arxiv_2306_10895.IsUltimatelyComplete`. -/
theorem isUltimatelyComplete_def (J : Set ℕ+ → Set ℕ+) (A : Set ℕ+) :
    IsUltimatelyComplete J A ↔ ∀ᶠ a : ℕ+ in atTop, a ∉ A → a ∈ ⋃ i : ℕ+, prefixOp J A i :=
  Iff.rfl

/-- `IsUltimatelyComplete J A` holds if and only if only finitely many positive integers outside
`A` fail to lie in `⋃ i, prefixOp J A i`. -/
theorem isUltimatelyComplete_iff_finite {J : Set ℕ+ → Set ℕ+} {A : Set ℕ+} :
    IsUltimatelyComplete J A ↔ {a : ℕ+ | a ∉ A ∧ a ∉ ⋃ i : ℕ+, prefixOp J A i}.Finite := by
  rw [isUltimatelyComplete_def, eventually_atTop]
  constructor
  · rintro ⟨N, hN⟩
    refine (finite_Iio_pnat N).subset fun a ⟨haA, haJ⟩ ↦ ?_
    by_contra hlt
    exact haJ (hN a (not_lt.mp hlt) haA)
  · intro hfin
    by_cases hne : {a : ℕ+ | a ∉ A ∧ a ∉ ⋃ i : ℕ+, prefixOp J A i}.Nonempty
    · let S : Finset ℕ+ := hfin.toFinset
      have hSne : S.Nonempty := hfin.toFinset_nonempty.mpr hne
      refine ⟨S.max' hSne + 1, fun a ha hnotA ↦ ?_⟩
      by_contra hnotJ
      have haS : a ∈ S := hfin.mem_toFinset.mpr ⟨hnotA, hnotJ⟩
      have hle : a ≤ S.max' hSne := Finset.le_max' S a haS
      exact (not_le_of_gt (lt_of_lt_of_le (PNat.lt_add_right _ 1) ha)) hle
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      refine ⟨1, fun a _ haA ↦ ?_⟩
      by_contra haJ
      have hmem : a ∈ {x : ℕ+ | x ∉ A ∧ x ∉ ⋃ i : ℕ+, prefixOp J A i} := ⟨haA, haJ⟩
      rw [hne] at hmem
      exact hmem

/-- General Calkin–Finch characterization: `A` is ultimately complete w.r.t. `J` if and only if
`𝒢(A)` contains only finitely many zeros. -/
theorem isUltimatelyComplete_iff_zeros_finite {J : Set ℕ+ → Set ℕ+}
    (hcoinf : CoInfiniteOnFinset J) (A : Set ℕ+) :
    IsUltimatelyComplete J A ↔ {n : ℕ+ | greedyG J A n = 0}.Finite := by
  rw [isUltimatelyComplete_iff_finite]
  have hSinf : (nonStarSet J A).Infinite := nonStarSet_infinite hcoinf A
  have hset : {a : ℕ+ | a ∉ A ∧ a ∉ ⋃ i : ℕ+, prefixOp J A i} =
      nthPos (nonStarSet J A) '' {n : ℕ+ | greedyG J A n = 0} := by
    ext a
    simp only [Set.mem_ofPred_eq, Set.mem_image, greedyG_eq_zero_iff]
    constructor
    · rintro ⟨haA, haJ⟩
      have haS : a ∈ nonStarSet J A := Or.inr haJ
      obtain ⟨n, rfl⟩ := (mem_iff_exists_nthPos hSinf).mp haS
      exact ⟨n, haA, rfl⟩
    · rintro ⟨n, hnA, rfl⟩
      refine ⟨hnA, ?_⟩
      have haS := nthPos_mem hSinf n
      rcases haS with hnA' | haJ
      · exact absurd hnA' hnA
      · exact haJ
  rw [hset]
  exact ⟨fun hfin ↦ hfin.of_finite_image (nthPos_injective hSinf).injOn,
    fun hfin ↦ hfin.image _⟩

/-- Binary sequence `w ‖ 1_∞ : ℕ+ → Fin 2` obtained by concatenating a finite binary word `w`
with the all-ones infinite sequence. -/
def concatOnes (w : List (Fin 2)) (n : ℕ+) : Fin 2 :=
  if h : n.natPred < w.length then w[n.natPred] else 1

/-- Definitional formula for `Papers.arxiv_2306_10895.concatOnes`. -/
theorem concatOnes_def (w : List (Fin 2)) (n : ℕ+) :
    concatOnes w n = if h : n.natPred < w.length then w[n.natPred] else 1 :=
  rfl

/-- Concatenating the empty list with `1_∞` gives the constant `1` sequence. -/
@[simp]
theorem concatOnes_nil : concatOnes [] = fun _ ↦ 1 := by
  ext n
  simp [concatOnes_def]

/-- Within the prefix `w`, `concatOnes w n` evaluates to `w[n.natPred]`. -/
theorem concatOnes_lt {w : List (Fin 2)} {n : ℕ+} (h : n.natPred < w.length) :
    concatOnes w n = w[n.natPred] := by
  rw [concatOnes_def]
  split_ifs
  rfl

/-- Beyond the prefix `w`, `concatOnes w n` evaluates to `1`. -/
theorem concatOnes_ge {w : List (Fin 2)} {n : ℕ+} (h : w.length ≤ n.natPred) :
    concatOnes w n = 1 := by
  rw [concatOnes_def]
  split_ifs with hlt
  · exact absurd hlt (not_lt.mpr h)
  · rfl

/-- A binary sequence `σ : ℕ+ → Fin 2` has finitely many zeros if and only if `σ = concatOnes w`
for some finite list `w : List (Fin 2)`. -/
theorem finite_zeros_iff_exists_concatOnes (σ : ℕ+ → Fin 2) :
    {n : ℕ+ | σ n = 0}.Finite ↔ ∃ w : List (Fin 2), σ = concatOnes w := by
  constructor
  · intro hfin
    let S : Finset ℕ+ := hfin.toFinset
    let M : ℕ := S.sup fun n ↦ (n : ℕ)
    let w : List (Fin 2) := List.ofFn fun i : Fin M ↦ σ i.1.succPNat
    refine ⟨w, funext fun n ↦ ?_⟩
    have hwlen : w.length = M := List.length_ofFn
    by_cases hlt : n.natPred < M
    · have hltw : n.natPred < w.length := hwlen ▸ hlt
      rw [concatOnes_lt hltw]
      change σ n = (List.ofFn fun i : Fin M ↦ σ i.1.succPNat)[n.natPred]'hltw
      rw [List.getElem_ofFn, PNat.succPNat_natPred]
    · have hge : w.length ≤ n.natPred := hwlen ▸ Nat.le_of_not_lt hlt
      rw [concatOnes_ge hge]
      have hne0 : σ n ≠ 0 := by
        intro h0
        have hnS : n ∈ S := hfin.mem_toFinset.mpr h0
        have hleM : (n : ℕ) ≤ M := Finset.le_sup (f := fun k : ℕ+ ↦ (k : ℕ)) hnS
        have hpos : 1 ≤ (n : ℕ) := n.2
        have hle_pred : M ≤ n.natPred := Nat.le_of_not_lt hlt
        rw [PNat.natPred] at hle_pred
        omega
      have hv : (σ n).val = 0 ∨ (σ n).val = 1 := by omega
      rcases hv with hv | hv
      · exact absurd (Fin.ext hv) hne0
      · exact Fin.ext hv
  · rintro ⟨w, rfl⟩
    refine (finite_Iic_pnat ⟨w.length + 1, Nat.succ_pos _⟩).subset fun n hn ↦ ?_
    change concatOnes w n = 0 at hn
    change (n : ℕ) ≤ w.length + 1
    by_contra! hgt
    have hge : w.length ≤ n.natPred := by
      rw [PNat.natPred]
      omega
    have h1 : concatOnes w n = 1 := concatOnes_ge hge
    rw [h1] at hn
    exact absurd hn (by decide)

/-- Under `J ∅ = ∅`, monotonicity, and `CoInfiniteOnFinset J`, `greedyF J σ` is ultimately
complete with respect to `J` if and only if `σ = concatOnes w` for some finite list `w`. -/
theorem isUltimatelyComplete_greedyF_iff_concatOnes {J : Set ℕ+ → Set ℕ+} (h0 : J ∅ = ∅)
    (hmono : Monotone J) (hcoinf : CoInfiniteOnFinset J) (σ : ℕ+ → Fin 2) :
    IsUltimatelyComplete J (greedyF J σ) ↔ ∃ w : List (Fin 2), σ = concatOnes w := by
  rw [isUltimatelyComplete_iff_zeros_finite hcoinf (greedyF J σ),
    greedyG_greedyF h0 hmono hcoinf σ, finite_zeros_iff_exists_concatOnes σ]

/-- The finite-sums operator `FS(A)` consisting of all sums of nonempty finite subsets of `A`. -/
def finiteSumsOp (A : Set ℕ+) : Set ℕ+ :=
  {s : ℕ+ | ∃ S : Finset ℕ+, S.Nonempty ∧ (S : Set ℕ+) ⊆ A ∧ ∑ a ∈ S, (a : ℕ) = (s : ℕ)}

/-- Definitional equality for `Papers.arxiv_2306_10895.finiteSumsOp`. -/
theorem finiteSumsOp_def (A : Set ℕ+) :
    finiteSumsOp A =
      {s : ℕ+ | ∃ S : Finset ℕ+, S.Nonempty ∧ (S : Set ℕ+) ⊆ A ∧ ∑ a ∈ S, (a : ℕ) = (s : ℕ)} :=
  rfl

@[simp]
theorem finiteSumsOp_empty : finiteSumsOp ∅ = ∅ := by
  ext s
  simp only [finiteSumsOp_def, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists,
    not_and]
  intro S hSne hsub
  obtain ⟨x, hx⟩ := hSne
  exact (hsub hx).elim

/-- Monotonicity of `Papers.arxiv_2306_10895.finiteSumsOp` under set inclusion. -/
theorem finiteSumsOp_mono : Monotone finiteSumsOp := by
  intro A B hAB s ⟨S, hSne, hSA, hsum⟩
  exact ⟨S, hSne, hSA.trans hAB, hsum⟩

/-- For every finite set `S : Finset ℕ+`, `finiteSumsOp S` has infinite complement in `ℕ+`. -/
theorem coInfiniteOnFinset_finiteSumsOp : CoInfiniteOnFinset finiteSumsOp := by
  intro S
  have hfin : (finiteSumsOp (S : Set ℕ+)).Finite := by
    let N : ℕ+ := ⟨∑ a ∈ S, (a : ℕ) + 1, Nat.succ_pos _⟩
    refine (finite_Iic_pnat N).subset fun s ⟨T, _, hTS, hsum⟩ ↦ ?_
    have hTsub : T ⊆ S := Finset.coe_subset.mp hTS
    have hle : ∑ a ∈ T, (a : ℕ) ≤ ∑ a ∈ S, (a : ℕ) := Finset.sum_le_sum_of_subset hTsub
    change (s : ℕ) ≤ (N : ℕ)
    rw [← hsum]
    exact hle.trans (Nat.le_succ _)
  exact hfin.infinite_compl

/-- The range of `greedyF finiteSumsOp` coincides with `forbFamily finiteSumsOp` and therefore
satisfies Condition (I) (`IsLowerSet`), because `finiteSumsOp` is monotone and co-infinite on
finite sets. -/
theorem isLowerSet_range_greedyF_finiteSumsOp :
    IsLowerSet (Set.range (greedyF finiteSumsOp)) := by
  have hrange : Set.range (greedyF finiteSumsOp) = forbFamily finiteSumsOp := by
    ext A
    refine ⟨?_, fun hA ↦ ⟨greedyG finiteSumsOp A,
      greedyF_greedyG finiteSumsOp_empty finiteSumsOp_mono coInfiniteOnFinset_finiteSumsOp hA⟩⟩
    rintro ⟨σ, rfl⟩
    exact greedyF_mem_forbFamily finiteSumsOp_mono coInfiniteOnFinset_finiteSumsOp σ
  rw [hrange]
  exact isLowerSet_forbFamily finiteSumsOp_mono

/-- A set `A : Set ℕ+` is ultimately complete with respect to finite sums if every sufficiently
large positive integer outside `A` belongs to `FS(A)`. -/
def IsUltimatelyCompleteFS (A : Set ℕ+) : Prop :=
  ∀ᶠ c : ℕ+ in atTop, c ∉ A → c ∈ finiteSumsOp A

/-- Definitional equality for `Papers.arxiv_2306_10895.IsUltimatelyCompleteFS`. -/
theorem isUltimatelyCompleteFS_def (A : Set ℕ+) :
    IsUltimatelyCompleteFS A ↔ ∀ᶠ c : ℕ+ in atTop, c ∉ A → c ∈ finiteSumsOp A :=
  Iff.rfl

/-- Ultimate completeness w.r.t. `FS` coincides with `IsUltimatelyComplete finiteSumsOp`. -/
theorem isUltimatelyCompleteFS_iff_isUltimatelyComplete (A : Set ℕ+) :
    IsUltimatelyCompleteFS A ↔ IsUltimatelyComplete finiteSumsOp A := by
  rw [isUltimatelyCompleteFS_def, isUltimatelyComplete_def]
  refine eventually_congr (Filter.Eventually.of_forall fun c ↦ forall_congr' fun hcA ↦ ?_)
  rw [mem_iUnion_prefixOp_iff_of_empty finiteSumsOp_empty]
  refine ⟨fun ⟨S, hSne, hSA, hsum⟩ ↦ ⟨hcA, S, hSne, fun a ha ↦ ?_, hsum⟩,
    fun ⟨_, hJ⟩ ↦ finiteSumsOp_mono Set.inter_subset_left hJ⟩
  have hle : (a : ℕ) ≤ (c : ℕ) := hsum ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) ha
  have hne : a ≠ c := fun heq ↦ hcA (heq ▸ hSA ha)
  exact ⟨hSA ha, lt_of_le_of_ne hle fun h ↦ hne (PNat.coe_injective h)⟩

/-! ### 2. Section 4 Operator Identities and Witnesses -/

/-- Because `prefixOp J A i` excludes `A` by definition, `A ∩ ⋃ i, prefixOp J A i = ∅` holds
identically for every operator `J` and every subset `A ⊆ ℕ+`. -/
theorem inter_iUnion_prefixOp_eq_empty (J : Set ℕ+ → Set ℕ+) (A : Set ℕ+) :
    A ∩ (⋃ i : ℕ+, prefixOp J A i) = ∅ := by
  ext a
  simp only [Set.mem_inter_iff, mem_iUnion_prefixOp_iff, Set.mem_empty_iff_false, iff_false,
    not_and]
  intro ha _ ha' _
  exact ha' ha

section

open scoped Pointwise

/-- For `𝒥(A) = A + A`, the cumulative prefix operator `𝒥^+` coincides with `𝒥` itself. -/
theorem plusOp_add_eq (A : Set ℕ+) :
    plusOp (fun S : Set ℕ+ ↦ S + S) A = A + A := by
  ext x
  rw [mem_plusOp_iff]
  constructor
  · rintro ⟨_, _, _, hx⟩
    exact Set.add_subset_add Set.inter_subset_left Set.inter_subset_left hx
  · intro hx
    obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_add.mp hx
    refine ⟨max a b, ?_, ?_, ?_⟩
    · rcases le_total a b with hab | hba
      · rwa [max_eq_right hab]
      · rwa [max_eq_left hba]
    · exact max_lt (PNat.lt_add_right a b) (add_comm a b ▸ PNat.lt_add_right b a)
    · exact Set.add_mem_add ⟨ha, le_max_left a b⟩ ⟨hb, le_max_right a b⟩

/-- Counterexample to `𝒥 = ⋃ i, 𝒥_i` for `𝒥(A) = A + A`: on `A = {1, 2}`,
`2 = 1 + 1 ∈ A + A`, whereas `2 ∉ ⋃ i, prefixOp (fun S ↦ S + S) A i`. -/
theorem sumOp_ne_iUnion_prefixOp_witness :
    let A : Set ℕ+ := {1, 2}
    (2 : ℕ+) ∈ A + A ∧ (2 : ℕ+) ∉ ⋃ i : ℕ+, prefixOp (fun S ↦ S + S) A i := by
  refine ⟨Set.add_mem_add (Set.mem_insert 1 _) (Set.mem_insert 1 _), ?_⟩
  rw [mem_iUnion_prefixOp_iff]
  rintro ⟨_, hnotA, _⟩
  exact hnotA (Set.mem_insert_of_mem 1 (Set.mem_singleton 2))

end

end Papers.arxiv_2306_10895
