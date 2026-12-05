module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Mahesh Krishna, "Localized Bounded Below
   Approximate Schauder Frames are Finite Unions of Approximate Riesz Sequences",
   arXiv:2301.03365, https://arxiv.org/abs/2301.03365v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.FeichtingerPartition.Basic
public import PaperLib.Analysis.SchauderFrame.Approximate

/-!
# Section 2: Localized Bounded-Below Approximate Schauder Frames and Approximate Riesz Sequences

Formalization of Section 2 (, , , and ,
together with Definitions 2.1–2.4) of K. Mahesh Krishna, *Localized Bounded Below Approximate
Schauder Frames are Finite Unions of Approximate Riesz Sequences* (`arXiv:2301.03365`,
`LOCALIZED.tex`).

Every definition and result in this module is proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), strictly inside `namespace Papers.arxiv_2301_03365`.

## Source correspondence (`Papers.arxiv_2301_03365`)

* `LOCALIZED.tex`:
  - Standing hypotheses (line 111): `localized_boundedBelow_asf_both`,
    `localized_boundedBelow_asf_pnat_both`, `standing_hypotheses_nonvacuity_witness`.
  - Definition 2.1 (lines 113–121): `IsApproxSchauderFramePNat`,
    `isApproxSchauderFramePNat_iff_zero`, `isApproxSchauderFramePNat_iff_bijective_clm`,
    `isApproxSchauderFramePNat_iff_bijective_tendsto`.
  - Definition 2.2 (lines 123–128): `IsBoundedBelowPairPNat`,
    `isBoundedBelowPairPNat_iff_exists_pos_le`, `isBoundedBelowPairPNat_iff_zero`.
  - Definition 2.3 (lines 130–135): `IsLocalizedPairPNat`, `isLocalizedPairPNat_iff_zero`.
  - Definition 2.4 (, lines 138–147): `IsDiagDominantPairOnPNat`,
    `IsApproxRieszSequencePNat`, `isApproxRieszSequencePNat_iff_nonempty_parts`,
    `isApproxRieszSequence_iff_pos_iInf`, `isApproxRieszSequencePNat_iff_zero`,
    `IsFiniteUnionOfApproxRieszSequences`, `IsFiniteUnionOfApproxRieszSequencesPNat`,
    `isFiniteUnionOfApproxRieszSequences_iff_isFiniteUnionOfDiagDominantPairs`,
    `isFiniteUnionOfApproxRieszSequencesPNat_iff_zero`.
  - Conjecture 2.5 (, lines 150–152):
    `banachFeichtingerConjectureFor_iff_pnat`. (Editorial note: the source prints "ARBs" for
    "ARSs" at line 151.)
  - Theorem 2.6 (, lines 154–169): `grochenig_uniform_bound_pnat`,
    `grochenig_separated_bound_pnat_univ`, `grochenig_separated_bound_pnat_subset`,
    `grochenig_separated_bound_pnat_subset_pointwise`, `grochenig_separated_bound_nat_subset`,
    `grochenig_theorem`.
  - Theorem 2.7 (, lines 170–205):
    `localized_boundedBelow_asf_isApproxRieszSequence`,
    `localized_boundedBelow_asf_isApproxRieszSequence_pnat`,
    `localized_boundedBelow_asf_mod_margin`, `localized_boundedBelow_asf_pnat_mod_margin`,
    `localized_boundedBelow_asf_both`, `localized_boundedBelow_asf_pnat_both`,
    `localized_hilbert_asf_isFiniteUnionOfRieszSequences`.
  - Witnesses on `lp (fun _ : ℕ ↦ 𝕜) 2`: `lpTwoDup_joint_localized_asf_witness`,
    `lpTwoDupPNat_joint_localized_asf_witness`, `lpTwo_zero_sharpness_witness`,
    `standing_hypotheses_nonvacuity_witness`.

## Formalization notes

See `Papers/arxiv_2301_03365/README.md` (`## Formalization Notes`) and
`Papers/arxiv_2301_03365/Errata.lean` for the line 148 Hilbert-space equivalence remark, the
refutation of Conjecture  under Definition , and the line 201
`=` versus `≥` proof step.
-/

public section

namespace Papers.arxiv_2301_03365

open Filter Set Topology TopologicalSpace NormedSpace InnerProductSpace
open PaperLib.InnerProductSpace
open scoped ENNReal InnerProductSpace Function lp

/-! ### 1. Index-shift helpers and `1`-indexed (`ℕ+`) definitions (Defs 2.1–2.4) -/

section OneIndexedDefs

variable (𝕜 : Type*) {E : Type*} [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup E]
  [NormedSpace 𝕜 E]

/-- `1`-indexed (`ℕ+`) **approximate Schauder frame**: a pair `(τ, f)` in `E × StrongDual 𝕜 E`
whose `ℕ+`-indexed partial sums `∑ k ∈ Finset.Icc 1 N, f k x • τ k` converge for every `x : E` to
`S x` for some continuous linear equivalence `S : E ≃L[𝕜] E`. -/
def IsApproxSchauderFramePNat (τ : ℕ+ → E) (f : ℕ+ → StrongDual 𝕜 E) : Prop :=
  ∃ S : E ≃L[𝕜] E,
    ∀ x : E, Tendsto (fun N : ℕ+ ↦ ∑ k ∈ Finset.Icc (1 : ℕ+) N, f k x • τ k) atTop (𝓝 (S x))

/-- `1`-indexed (`ℕ+`) **bounded-below pair**: `0 < ⨅ n : ℕ+, ‖f n (τ n)‖`. -/
def IsBoundedBelowPairPNat (τ : ℕ+ → E) (f : ℕ+ → StrongDual 𝕜 E) : Prop :=
  0 < ⨅ n : ℕ+, ‖f n (τ n)‖

/-- `1`-indexed (`ℕ+`) **intrinsically localized pair**: there exist `s > 1` and `A > 0` such
that `‖f n (τ m)‖ ≤ A / (1 + |((n : ℕ) : ℝ) - (m : ℕ)|) ^ s` for all `n, m : ℕ+`. -/
def IsLocalizedPairPNat (τ : ℕ+ → E) (f : ℕ+ → StrongDual 𝕜 E) : Prop :=
  ∃ s A : ℝ, 1 < s ∧ 0 < A ∧
    ∀ n m : ℕ+, ‖f n (τ m)‖ ≤ A / (1 + |((n : ℕ) : ℝ) - (m : ℕ)|) ^ s

/-- `1`-indexed (`ℕ+`) diagonal dominance of a pair `(τ, f)` on a subset `Q ⊆ ℕ+`. -/
def IsDiagDominantPairOnPNat (τ : ℕ+ → E) (f : ℕ+ → StrongDual 𝕜 E) (Q : Set ℕ+) : Prop :=
  (∀ n ∈ Q, Summable fun m : {m : ℕ+ // m ∈ Q ∧ m ≠ n} ↦ ‖f n (τ m.1)‖) ∧
    ∃ c > 0, ∀ n ∈ Q,
      c ≤ ‖f n (τ n)‖ - ∑' m : {m : ℕ+ // m ∈ Q ∧ m ≠ n}, ‖f n (τ m.1)‖

/-- `1`-indexed (`ℕ+`) **approximate Riesz sequence**: an approximate Schauder frame `(τ, f)`
whose index set `ℕ+` admits a finite disjoint partition `Q : Fin N → Set ℕ+` (`0 < N`,
`⋃ j, Q j = Set.univ`) with summable off-diagonal rows and
`0 < ⨅ n : Q j, (‖f n.1 (τ n.1)‖ - ∑' m : {m : ℕ+ // m ∈ Q j ∧ m ≠ n.1}, ‖f n.1 (τ m.1)‖)`
for every `j : Fin N`. -/
def IsApproxRieszSequencePNat (τ : ℕ+ → E) (f : ℕ+ → StrongDual 𝕜 E) : Prop :=
  IsApproxSchauderFramePNat 𝕜 τ f ∧
    ∃ (N : ℕ) (Q : Fin N → Set ℕ+), 0 < N ∧ Pairwise (Disjoint on Q) ∧
      (⋃ j, Q j) = Set.univ ∧
      (∀ j, ∀ n ∈ Q j, Summable fun m : {m : ℕ+ // m ∈ Q j ∧ m ≠ n} ↦ ‖f n (τ m.1)‖) ∧
      ∀ j, 0 < ⨅ n : Q j,
        (‖f n.1 (τ n.1)‖ - ∑' m : {m : ℕ+ // m ∈ Q j ∧ m ≠ n.1}, ‖f n.1 (τ m.1)‖)

/-- Literal `0`-indexed (`ℕ`) finite union of approximate Riesz sequences: `ℕ` admits a finite
pairwise disjoint partition `Q : Fin K → Set ℕ` into nonempty pieces, each of which itself admits
a finite pairwise disjoint partition into diagonally dominant subfamilies of `(τ, f)`. -/
def IsFiniteUnionOfApproxRieszSequences (τ : ℕ → E) (f : ℕ → StrongDual 𝕜 E) : Prop :=
  ∃ (K : ℕ) (Q : Fin K → Set ℕ), 0 < K ∧ Pairwise (Disjoint on Q) ∧
    (⋃ k, Q k) = Set.univ ∧ (∀ k, (Q k).Nonempty) ∧
    ∀ k, ∃ (M : ℕ) (P : Fin M → Set ℕ), 0 < M ∧ Pairwise (Disjoint on P) ∧
      (⋃ j, P j) = Q k ∧ ∀ j, IsDiagDominantPairOn 𝕜 τ f (P j)

/-- Literal `1`-indexed (`ℕ+`) finite union of approximate Riesz sequences: `ℕ+` admits a finite
pairwise disjoint partition `Q : Fin K → Set ℕ+` into nonempty pieces, each of which itself admits
a finite pairwise disjoint partition into diagonally dominant subfamilies of `(τ, f)`. -/
def IsFiniteUnionOfApproxRieszSequencesPNat (τ : ℕ+ → E) (f : ℕ+ → StrongDual 𝕜 E) : Prop :=
  ∃ (K : ℕ) (Q : Fin K → Set ℕ+), 0 < K ∧ Pairwise (Disjoint on Q) ∧
    (⋃ k, Q k) = Set.univ ∧ (∀ k, (Q k).Nonempty) ∧
    ∀ k, ∃ (M : ℕ) (P : Fin M → Set ℕ+), 0 < M ∧ Pairwise (Disjoint on P) ∧
      (⋃ j, P j) = Q k ∧ ∀ j, IsDiagDominantPairOnPNat 𝕜 τ f (P j)

variable {𝕜} {τ : ℕ+ → E} {f : ℕ+ → StrongDual 𝕜 E}

lemma isApproxSchauderFramePNat_def : IsApproxSchauderFramePNat 𝕜 τ f ↔
    ∃ S : E ≃L[𝕜] E,
      ∀ x : E, Tendsto (fun N : ℕ+ ↦ ∑ k ∈ Finset.Icc (1 : ℕ+) N, f k x • τ k) atTop (𝓝 (S x)) :=
  Iff.rfl

@[simp, grind =]
lemma isApproxSchauderFramePNat_iff : IsApproxSchauderFramePNat 𝕜 τ f ↔
    ∃ S : E ≃L[𝕜] E,
      ∀ x : E, Tendsto (fun N : ℕ+ ↦ ∑ k ∈ Finset.Icc (1 : ℕ+) N, f k x • τ k) atTop (𝓝 (S x)) :=
  Iff.rfl

lemma isBoundedBelowPairPNat_def : IsBoundedBelowPairPNat 𝕜 τ f ↔
    0 < ⨅ n : ℕ+, ‖f n (τ n)‖ := Iff.rfl

@[simp, grind =]
lemma isBoundedBelowPairPNat_iff : IsBoundedBelowPairPNat 𝕜 τ f ↔
    0 < ⨅ n : ℕ+, ‖f n (τ n)‖ := Iff.rfl

lemma isLocalizedPairPNat_def : IsLocalizedPairPNat 𝕜 τ f ↔
    ∃ s A : ℝ, 1 < s ∧ 0 < A ∧
      ∀ n m : ℕ+, ‖f n (τ m)‖ ≤ A / (1 + |((n : ℕ) : ℝ) - (m : ℕ)|) ^ s := Iff.rfl

@[simp, grind =]
lemma isLocalizedPairPNat_iff : IsLocalizedPairPNat 𝕜 τ f ↔
    ∃ s A : ℝ, 1 < s ∧ 0 < A ∧
      ∀ n m : ℕ+, ‖f n (τ m)‖ ≤ A / (1 + |((n : ℕ) : ℝ) - (m : ℕ)|) ^ s := Iff.rfl

lemma isDiagDominantPairOnPNat_def {Q : Set ℕ+} : IsDiagDominantPairOnPNat 𝕜 τ f Q ↔
    (∀ n ∈ Q, Summable fun m : {m : ℕ+ // m ∈ Q ∧ m ≠ n} ↦ ‖f n (τ m.1)‖) ∧
      ∃ c > 0, ∀ n ∈ Q,
        c ≤ ‖f n (τ n)‖ - ∑' m : {m : ℕ+ // m ∈ Q ∧ m ≠ n}, ‖f n (τ m.1)‖ := Iff.rfl

@[simp, grind =]
lemma isDiagDominantPairOnPNat_iff {Q : Set ℕ+} : IsDiagDominantPairOnPNat 𝕜 τ f Q ↔
    (∀ n ∈ Q, Summable fun m : {m : ℕ+ // m ∈ Q ∧ m ≠ n} ↦ ‖f n (τ m.1)‖) ∧
      ∃ c > 0, ∀ n ∈ Q,
        c ≤ ‖f n (τ n)‖ - ∑' m : {m : ℕ+ // m ∈ Q ∧ m ≠ n}, ‖f n (τ m.1)‖ := Iff.rfl

lemma isApproxRieszSequencePNat_def : IsApproxRieszSequencePNat 𝕜 τ f ↔
    IsApproxSchauderFramePNat 𝕜 τ f ∧
      ∃ (N : ℕ) (Q : Fin N → Set ℕ+), 0 < N ∧ Pairwise (Disjoint on Q) ∧
        (⋃ j, Q j) = Set.univ ∧
        (∀ j, ∀ n ∈ Q j, Summable fun m : {m : ℕ+ // m ∈ Q j ∧ m ≠ n} ↦ ‖f n (τ m.1)‖) ∧
        ∀ j, 0 < ⨅ n : Q j,
          (‖f n.1 (τ n.1)‖ - ∑' m : {m : ℕ+ // m ∈ Q j ∧ m ≠ n.1}, ‖f n.1 (τ m.1)‖) :=
  Iff.rfl

@[simp, grind =]
lemma isApproxRieszSequencePNat_iff : IsApproxRieszSequencePNat 𝕜 τ f ↔
    IsApproxSchauderFramePNat 𝕜 τ f ∧
      ∃ (N : ℕ) (Q : Fin N → Set ℕ+), 0 < N ∧ Pairwise (Disjoint on Q) ∧
        (⋃ j, Q j) = Set.univ ∧
        (∀ j, ∀ n ∈ Q j, Summable fun m : {m : ℕ+ // m ∈ Q j ∧ m ≠ n} ↦ ‖f n (τ m.1)‖) ∧
        ∀ j, 0 < ⨅ n : Q j,
          (‖f n.1 (τ n.1)‖ - ∑' m : {m : ℕ+ // m ∈ Q j ∧ m ≠ n.1}, ‖f n.1 (τ m.1)‖) :=
  Iff.rfl

lemma isFiniteUnionOfApproxRieszSequences_def {a : ℕ → E} {bDual : ℕ → StrongDual 𝕜 E} :
    IsFiniteUnionOfApproxRieszSequences 𝕜 a bDual ↔
      ∃ (K : ℕ) (Q : Fin K → Set ℕ), 0 < K ∧ Pairwise (Disjoint on Q) ∧
        (⋃ k, Q k) = Set.univ ∧ (∀ k, (Q k).Nonempty) ∧
        ∀ k, ∃ (M : ℕ) (P : Fin M → Set ℕ), 0 < M ∧ Pairwise (Disjoint on P) ∧
          (⋃ j, P j) = Q k ∧ ∀ j, IsDiagDominantPairOn 𝕜 a bDual (P j) := Iff.rfl

@[simp, grind =]
lemma isFiniteUnionOfApproxRieszSequences_iff {a : ℕ → E} {bDual : ℕ → StrongDual 𝕜 E} :
    IsFiniteUnionOfApproxRieszSequences 𝕜 a bDual ↔
      ∃ (K : ℕ) (Q : Fin K → Set ℕ), 0 < K ∧ Pairwise (Disjoint on Q) ∧
        (⋃ k, Q k) = Set.univ ∧ (∀ k, (Q k).Nonempty) ∧
        ∀ k, ∃ (M : ℕ) (P : Fin M → Set ℕ), 0 < M ∧ Pairwise (Disjoint on P) ∧
          (⋃ j, P j) = Q k ∧ ∀ j, IsDiagDominantPairOn 𝕜 a bDual (P j) := Iff.rfl

lemma isFiniteUnionOfApproxRieszSequencesPNat_def :
    IsFiniteUnionOfApproxRieszSequencesPNat 𝕜 τ f ↔
      ∃ (K : ℕ) (Q : Fin K → Set ℕ+), 0 < K ∧ Pairwise (Disjoint on Q) ∧
        (⋃ k, Q k) = Set.univ ∧ (∀ k, (Q k).Nonempty) ∧
        ∀ k, ∃ (M : ℕ) (P : Fin M → Set ℕ+), 0 < M ∧ Pairwise (Disjoint on P) ∧
          (⋃ j, P j) = Q k ∧ ∀ j, IsDiagDominantPairOnPNat 𝕜 τ f (P j) := Iff.rfl

@[simp, grind =]
lemma isFiniteUnionOfApproxRieszSequencesPNat_iff :
    IsFiniteUnionOfApproxRieszSequencesPNat 𝕜 τ f ↔
      ∃ (K : ℕ) (Q : Fin K → Set ℕ+), 0 < K ∧ Pairwise (Disjoint on Q) ∧
        (⋃ k, Q k) = Set.univ ∧ (∀ k, (Q k).Nonempty) ∧
        ∀ k, ∃ (M : ℕ) (P : Fin M → Set ℕ+), 0 < M ∧ Pairwise (Disjoint on P) ∧
          (⋃ j, P j) = Q k ∧ ∀ j, IsDiagDominantPairOnPNat 𝕜 τ f (P j) := Iff.rfl

/-- Equivalence between `1`-indexed `IsApproxSchauderFramePNat` and `0`-indexed
`IsApproxSchauderFrame` under `Nat.succPNat`. -/
theorem isApproxSchauderFramePNat_iff_zero :
    IsApproxSchauderFramePNat 𝕜 τ f ↔
      IsApproxSchauderFrame 𝕜 (τ ∘ Nat.succPNat) (f ∘ Nat.succPNat) := by
  simp only [isApproxSchauderFramePNat_iff, isApproxSchauderFrame_iff_tendsto_sum,
    Function.comp_apply]
  refine exists_congr fun S ↦ forall_congr' fun x ↦ ?_
  exact tendsto_Icc_pnat_iff_range (fun k : ℕ+ ↦ f k x • τ k) (S x)

/-- Existence characterization of `IsBoundedBelowPairPNat`: `0 < ⨅ n : ℕ+, ‖f n (τ n)‖` iff
there exists `C > 0` such that `C ≤ ‖f n (τ n)‖` for all `n : ℕ+`. -/
theorem isBoundedBelowPairPNat_iff_exists_pos_le :
    IsBoundedBelowPairPNat 𝕜 τ f ↔ ∃ C > 0, ∀ n : ℕ+, C ≤ ‖f n (τ n)‖ := by
  have hbdd : BddBelow (Set.range fun n : ℕ+ ↦ ‖f n (τ n)‖) :=
    ⟨0, Set.forall_mem_range.mpr fun _ ↦ norm_nonneg _⟩
  rw [isBoundedBelowPairPNat_iff]
  exact ⟨fun hpos ↦ ⟨⨅ n : ℕ+, ‖f n (τ n)‖, hpos, fun n ↦ ciInf_le hbdd n⟩,
    fun ⟨C, hC, hle⟩ ↦ hC.trans_le (le_ciInf hle)⟩

/-- Equivalence between `1`-indexed `IsBoundedBelowPairPNat` and `0`-indexed
`IsBoundedBelowPair` under `Nat.succPNat`. -/
theorem isBoundedBelowPairPNat_iff_zero :
    IsBoundedBelowPairPNat 𝕜 τ f ↔
      IsBoundedBelowPair 𝕜 (τ ∘ Nat.succPNat) (f ∘ Nat.succPNat) := by
  rw [isBoundedBelowPairPNat_iff_exists_pos_le, isBoundedBelowPair_iff]
  exact ⟨fun ⟨C, hC, hle⟩ ↦ ⟨C, hC, fun n ↦ hle (Nat.succPNat n)⟩,
    fun ⟨C, hC, hle⟩ ↦ ⟨C, hC, fun k ↦ by simpa [PNat.succPNat_natPred] using hle k.natPred⟩⟩

private lemma abs_sub_succPNat_coe (n m : ℕ) :
    |(((Nat.succPNat n : ℕ+) : ℕ) : ℝ) - (((Nat.succPNat m : ℕ+) : ℕ) : ℝ)| =
      |(n : ℝ) - m| := by
  simp only [Nat.succPNat_coe]; push_cast; ring_nf

private lemma abs_sub_pnat_natPred (n m : ℕ+) :
    |(n.natPred : ℝ) - (m.natPred : ℝ)| = |((n : ℕ) : ℝ) - (m : ℕ)| := by
  simpa [PNat.succPNat_natPred] using (abs_sub_succPNat_coe n.natPred m.natPred).symm

/-- Equivalence between `1`-indexed `IsLocalizedPairPNat` and `0`-indexed `IsLocalizedPair` under
`Nat.succPNat`. -/
theorem isLocalizedPairPNat_iff_zero :
    IsLocalizedPairPNat 𝕜 τ f ↔
      IsLocalizedPair 𝕜 (τ ∘ Nat.succPNat) (f ∘ Nat.succPNat) := by
  simp only [isLocalizedPairPNat_iff, isLocalizedPair_iff, isLocalizedPairWith_iff,
    Function.comp_apply]
  refine exists_congr fun s ↦ exists_congr fun A ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun h n m ↦ ?_, fun h n m ↦ ?_⟩
  · rw [← abs_sub_succPNat_coe n m]; exact h (Nat.succPNat n) (Nat.succPNat m)
  · rw [← abs_sub_pnat_natPred n m]; simpa [PNat.succPNat_natPred] using h n.natPred m.natPred

/-- Positive-infimum diagonal-dominance characterization of `0`-indexed `IsApproxRieszSequence`
over a finite disjoint partition of `ℕ`. -/
theorem isApproxRieszSequence_iff_pos_iInf {a : ℕ → E} {bDual : ℕ → StrongDual 𝕜 E} :
    IsApproxRieszSequence 𝕜 a bDual ↔
      IsApproxSchauderFrame 𝕜 a bDual ∧
        ∃ (N : ℕ) (Q : Fin N → Set ℕ), 0 < N ∧ Pairwise (Disjoint on Q) ∧
          (⋃ j, Q j) = Set.univ ∧
          (∀ j, ∀ n ∈ Q j, Summable fun m : {m : ℕ // m ∈ Q j ∧ m ≠ n} ↦ ‖bDual n (a m.1)‖) ∧
          ∀ j, 0 < ⨅ n : Q j,
            (‖bDual n.1 (a n.1)‖ - ∑' m : {m : ℕ // m ∈ Q j ∧ m ≠ n.1}, ‖bDual n.1 (a m.1)‖) := by
  rw [isApproxRieszSequence_iff, isFiniteUnionOfDiagDominantPairs_iff_pos_iInf]

/-- Nonempty-parts characterization of `1`-indexed `IsApproxRieszSequencePNat`: strict positivity
`0 < ⨅ n : Q j, ...` automatically forces every part `Q j` to be nonempty. -/
theorem isApproxRieszSequencePNat_iff_nonempty_parts :
    IsApproxRieszSequencePNat 𝕜 τ f ↔
      IsApproxSchauderFramePNat 𝕜 τ f ∧
        ∃ (N : ℕ) (Q : Fin N → Set ℕ+), 0 < N ∧ Pairwise (Disjoint on Q) ∧
          (⋃ j, Q j) = Set.univ ∧ (∀ j, (Q j).Nonempty) ∧
          (∀ j, ∀ n ∈ Q j, Summable fun m : {m : ℕ+ // m ∈ Q j ∧ m ≠ n} ↦ ‖f n (τ m.1)‖) ∧
          ∀ j, 0 < ⨅ n : Q j,
            (‖f n.1 (τ n.1)‖ - ∑' m : {m : ℕ+ // m ∈ Q j ∧ m ≠ n.1}, ‖f n.1 (τ m.1)‖) := by
  rw [isApproxRieszSequencePNat_iff]
  refine and_congr_right fun _ ↦ ⟨?_, fun ⟨N, Q, hN, hdisj, huniv, _, hsum, hpos⟩ ↦
    ⟨N, Q, hN, hdisj, huniv, hsum, hpos⟩⟩
  rintro ⟨N, Q, hN, hdisj, huniv, hsum, hpos⟩
  refine ⟨N, Q, hN, hdisj, huniv, fun j ↦ ?_, hsum, hpos⟩
  by_contra hne
  let _ : IsEmpty (Q j) := Set.isEmpty_coe_sort.mpr (Set.not_nonempty_iff_eq_empty.mp hne)
  have h0 := hpos j
  rw [Real.iInf_of_isEmpty] at h0
  exact lt_irrefl 0 h0

private def equiv_succPNat_preimage_sub (Q : Set ℕ+) (n : ℕ) :
    {m : ℕ // m ∈ Nat.succPNat ⁻¹' Q ∧ m ≠ n} ≃
      {m : ℕ+ // m ∈ Q ∧ m ≠ Nat.succPNat n} where
  toFun m := ⟨Nat.succPNat m.1, m.2.1, fun h ↦ m.2.2 (Nat.succPNat_injective h)⟩
  invFun m := ⟨m.1.natPred, by simp [PNat.succPNat_natPred, m.2.1],
    fun h ↦ m.2.2 (by simp [← h, PNat.succPNat_natPred])⟩
  left_inv m := Subtype.ext (Nat.natPred_succPNat m.1)
  right_inv m := Subtype.ext (PNat.succPNat_natPred m.1)

private lemma diag_pnat_preimage_summable_iff {τ : ℕ+ → E} {f : ℕ+ → StrongDual 𝕜 E}
    (Q : Set ℕ+) (n : ℕ) :
    (Summable fun m : {m : ℕ // m ∈ Nat.succPNat ⁻¹' Q ∧ m ≠ n} ↦
        ‖f (Nat.succPNat n) (τ (Nat.succPNat m.1))‖) ↔
      (Summable fun m : {m : ℕ+ // m ∈ Q ∧ m ≠ Nat.succPNat n} ↦
        ‖f (Nat.succPNat n) (τ m.1)‖) := by
  simpa [Function.comp_def, equiv_succPNat_preimage_sub] using
    (equiv_succPNat_preimage_sub Q n).summable_iff
      (f := fun m : {m : ℕ+ // m ∈ Q ∧ m ≠ Nat.succPNat n} ↦ ‖f (Nat.succPNat n) (τ m.1)‖)

private lemma diag_pnat_preimage_tsum_eq {τ : ℕ+ → E} {f : ℕ+ → StrongDual 𝕜 E}
    (Q : Set ℕ+) (n : ℕ) :
    (∑' m : {m : ℕ // m ∈ Nat.succPNat ⁻¹' Q ∧ m ≠ n},
        ‖f (Nat.succPNat n) (τ (Nat.succPNat m.1))‖) =
      (∑' m : {m : ℕ+ // m ∈ Q ∧ m ≠ Nat.succPNat n},
        ‖f (Nat.succPNat n) (τ m.1)‖) := by
  simpa [equiv_succPNat_preimage_sub] using
    (equiv_succPNat_preimage_sub Q n).tsum_eq
      (fun m : {m : ℕ+ // m ∈ Q ∧ m ≠ Nat.succPNat n} ↦ ‖f (Nat.succPNat n) (τ m.1)‖)

private lemma diag_pnat_preimage_iInf_eq {τ : ℕ+ → E} {f : ℕ+ → StrongDual 𝕜 E} (Q : Set ℕ+) :
    (⨅ n : (Nat.succPNat ⁻¹' Q : Set ℕ),
        (‖(f ∘ Nat.succPNat) n.1 ((τ ∘ Nat.succPNat) n.1)‖ -
          ∑' m : {m : ℕ // m ∈ Nat.succPNat ⁻¹' Q ∧ m ≠ n.1},
            ‖(f ∘ Nat.succPNat) n.1 ((τ ∘ Nat.succPNat) m.1)‖)) =
      ⨅ n : Q, (‖f n.1 (τ n.1)‖ - ∑' m : {m : ℕ+ // m ∈ Q ∧ m ≠ n.1}, ‖f n.1 (τ m.1)‖) := by
  have heq : (Set.range fun n : (Nat.succPNat ⁻¹' Q : Set ℕ) ↦
        ‖(f ∘ Nat.succPNat) n.1 ((τ ∘ Nat.succPNat) n.1)‖ -
          ∑' m : {m : ℕ // m ∈ Nat.succPNat ⁻¹' Q ∧ m ≠ n.1},
            ‖(f ∘ Nat.succPNat) n.1 ((τ ∘ Nat.succPNat) m.1)‖) =
      Set.range fun n : Q ↦
        ‖f n.1 (τ n.1)‖ - ∑' m : {m : ℕ+ // m ∈ Q ∧ m ≠ n.1}, ‖f n.1 (τ m.1)‖ := by
    ext r; simp only [Set.mem_range, Function.comp_apply]; constructor
    · rintro ⟨n, hn⟩
      exact ⟨⟨Nat.succPNat n.1, n.2⟩, by
        rw [← diag_pnat_preimage_tsum_eq (τ := τ) (f := f) Q n.1]; exact hn⟩
    · rintro ⟨⟨n₁, hnQ⟩, hn⟩
      obtain ⟨k, rfl⟩ : ∃ k : ℕ, Nat.succPNat k = n₁ := ⟨n₁.natPred, PNat.succPNat_natPred n₁⟩
      exact ⟨⟨k, hnQ⟩, by rw [diag_pnat_preimage_tsum_eq (τ := τ) (f := f) Q k]; exact hn⟩
  rw [iInf, heq, ← iInf]

private lemma equiv_succPNat_image_univ : Set.range Nat.succPNat = (Set.univ : Set ℕ+) := by
  ext k; simp only [Set.mem_range, Set.mem_univ, iff_true]
  exact ⟨k.natPred, PNat.succPNat_natPred k⟩

/-- Equivalence between `1`-indexed `IsApproxRieszSequencePNat` and `0`-indexed
`IsApproxRieszSequence` under `Nat.succPNat`. -/
theorem isApproxRieszSequencePNat_iff_zero :
    IsApproxRieszSequencePNat 𝕜 τ f ↔
      IsApproxRieszSequence 𝕜 (τ ∘ Nat.succPNat) (f ∘ Nat.succPNat) := by
  rw [isApproxRieszSequencePNat_iff, isApproxSchauderFramePNat_iff_zero,
    isApproxRieszSequence_iff_pos_iInf]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨N, Q, hN, hdisj, huniv, hsum, hpos⟩
    refine ⟨N, fun j ↦ Nat.succPNat ⁻¹' Q j, hN, fun j₁ j₂ hne ↦ (hdisj hne).preimage _,
      by rw [← Set.preimage_iUnion, huniv, Set.preimage_univ],
      fun j n hn ↦ (diag_pnat_preimage_summable_iff (τ := τ) (f := f) (Q j) n).mpr
        (hsum j (Nat.succPNat n) hn),
      fun j ↦ by rw [diag_pnat_preimage_iInf_eq]; exact hpos j⟩
  · rintro ⟨N, Q₀, hN, hdisj, huniv, hsum, hpos⟩
    have hpre : ∀ j, Nat.succPNat ⁻¹' (Nat.succPNat '' Q₀ j) = Q₀ j :=
      fun j ↦ Set.preimage_image_eq (Q₀ j) Nat.succPNat_injective
    refine ⟨N, fun j ↦ Nat.succPNat '' Q₀ j, hN, fun j₁ j₂ hne ↦ Set.disjoint_left.mpr ?_,
      by rw [← Set.image_iUnion, huniv, Set.image_univ, equiv_succPNat_image_univ],
      fun j n₁ hn₁ ↦ ?_, fun j ↦ ?_⟩
    · rintro x ⟨a, ha, rfl⟩ ⟨b, hb, hba⟩
      exact Set.disjoint_left.mp (hdisj hne) ha (Nat.succPNat_injective hba ▸ hb)
    · rcases hn₁ with ⟨n, hn, rfl⟩
      have h := (diag_pnat_preimage_summable_iff (τ := τ) (f := f) (Nat.succPNat '' Q₀ j) n).mp
      rw [hpre j] at h
      exact h (hsum j n hn)
    · have hi := diag_pnat_preimage_iInf_eq (τ := τ) (f := f) (Nat.succPNat '' Q₀ j)
      rw [hpre j] at hi
      rw [← hi]
      exact hpos j

private lemma isDiagDominantPairOnPNat_iff_preimage (Q : Set ℕ+) :
    IsDiagDominantPairOnPNat 𝕜 τ f Q ↔
      IsDiagDominantPairOn 𝕜 (τ ∘ Nat.succPNat) (f ∘ Nat.succPNat) (Nat.succPNat ⁻¹' Q) := by
  rw [isDiagDominantPairOnPNat_iff, isDiagDominantPairOn_iff]
  constructor
  · rintro ⟨hsum, c, hc, hle⟩
    refine ⟨fun n hn ↦ (diag_pnat_preimage_summable_iff (τ := τ) (f := f) Q n).mpr
        (hsum (Nat.succPNat n) hn), c, hc, fun n hn ↦ ?_⟩
    simp only [Function.comp_apply]
    rw [diag_pnat_preimage_tsum_eq (τ := τ) (f := f) Q n]
    exact hle (Nat.succPNat n) hn
  · rintro ⟨hsum, c, hc, hle⟩
    refine ⟨fun n₁ hn₁ ↦ ?_, c, hc, fun n₁ hn₁ ↦ ?_⟩
    · obtain ⟨n, rfl⟩ : ∃ n : ℕ, Nat.succPNat n = n₁ := ⟨n₁.natPred, PNat.succPNat_natPred n₁⟩
      exact (diag_pnat_preimage_summable_iff (τ := τ) (f := f) Q n).mp (hsum n hn₁)
    · obtain ⟨n, rfl⟩ : ∃ n : ℕ, Nat.succPNat n = n₁ := ⟨n₁.natPred, PNat.succPNat_natPred n₁⟩
      rw [← diag_pnat_preimage_tsum_eq (τ := τ) (f := f) Q n]
      exact hle n hn₁

/-- Every finite union of diagonally dominant pairs is a `1`-part finite union of approximate Riesz
sequences, and conversely every literal finite union of approximate Riesz sequences refines to
`IsFiniteUnionOfDiagDominantPairs`. -/
theorem isFiniteUnionOfApproxRieszSequences_iff_isFiniteUnionOfDiagDominantPairs
    {a : ℕ → E} {bDual : ℕ → StrongDual 𝕜 E} :
    IsFiniteUnionOfApproxRieszSequences 𝕜 a bDual ↔
      IsFiniteUnionOfDiagDominantPairs 𝕜 a bDual := by
  rw [isFiniteUnionOfApproxRieszSequences_iff, isFiniteUnionOfDiagDominantPairs_iff]
  constructor
  · classical
    rintro ⟨K, Q, hK, hQdisj, hQuniv, hQne, hparts⟩
    choose M P hM hPdisj hPuniv hPdd using hparts
    let I := {p : Σ k : Fin K, Fin (M k) // (P p.1 p.2).Nonempty}
    let e : Fin (Fintype.card I) ≃ I := (Fintype.equivFin I).symm
    have hI_nonempty : Nonempty I := by
      let k₀ : Fin K := ⟨0, hK⟩
      obtain ⟨n, hn⟩ := hQne k₀
      rw [← hPuniv k₀, Set.mem_iUnion] at hn
      obtain ⟨j₀, hnj⟩ := hn
      exact ⟨⟨⟨k₀, j₀⟩, ⟨n, hnj⟩⟩⟩
    refine ⟨Fintype.card I, fun i ↦ P (e i).1.1 (e i).1.2, Fintype.card_pos,
      fun i₁ i₂ hij ↦ ?_, ?_, fun i ↦ (e i).2, fun i ↦ hPdd (e i).1.1 (e i).1.2⟩
    · change Disjoint (P (e i₁).1.1 (e i₁).1.2) (P (e i₂).1.1 (e i₂).1.2)
      rcases h1 : (e i₁).1 with ⟨k₁, j₁⟩
      rcases h2 : (e i₂).1 with ⟨k₂, j₂⟩
      have hne : (⟨k₁, j₁⟩ : Σ k : Fin K, Fin (M k)) ≠ ⟨k₂, j₂⟩ := by
        rw [← h1, ← h2]
        exact fun h ↦ hij (e.injective (Subtype.ext h))
      by_cases hk : k₁ = k₂
      · subst hk
        exact hPdisj k₁ (fun h ↦ hne (congrArg (Sigma.mk k₁) h))
      · exact (hQdisj hk).mono (hPuniv k₁ ▸ Set.subset_iUnion (P k₁) j₁)
          (hPuniv k₂ ▸ Set.subset_iUnion (P k₂) j₂)
    · ext n
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      have hn : n ∈ ⋃ k, Q k := by rw [hQuniv]; trivial
      obtain ⟨k, hnk⟩ := Set.mem_iUnion.mp hn
      obtain ⟨j, hnj⟩ := Set.mem_iUnion.mp (hPuniv k ▸ hnk)
      let p : I := ⟨⟨k, j⟩, ⟨n, hnj⟩⟩
      exact ⟨e.symm p, by rw [e.apply_symm_apply]; exact hnj⟩
  · rintro ⟨M, P, hM, hPdisj, hPuniv, _, hPdd⟩
    exact ⟨1, fun _ ↦ Set.univ, Nat.one_pos, fun i j hij ↦ (hij (Subsingleton.elim i j)).elim,
      Set.iUnion_const Set.univ, fun _ ↦ Set.univ_nonempty, fun _ ↦ ⟨M, P, hM, hPdisj, hPuniv,
        hPdd⟩⟩

/-- Equivalence between `1`-indexed `IsFiniteUnionOfApproxRieszSequencesPNat` and `0`-indexed
`IsFiniteUnionOfApproxRieszSequences` under `Nat.succPNat`. -/
theorem isFiniteUnionOfApproxRieszSequencesPNat_iff_zero :
    IsFiniteUnionOfApproxRieszSequencesPNat 𝕜 τ f ↔
      IsFiniteUnionOfApproxRieszSequences 𝕜 (τ ∘ Nat.succPNat) (f ∘ Nat.succPNat) := by
  rw [isFiniteUnionOfApproxRieszSequencesPNat_iff, isFiniteUnionOfApproxRieszSequences_iff]
  constructor
  · rintro ⟨K, Q, hK, hQdisj, hQuniv, hQne, hparts⟩
    refine ⟨K, fun k ↦ Nat.succPNat ⁻¹' Q k, hK, fun k₁ k₂ hne ↦ (hQdisj hne).preimage _,
      by rw [← Set.preimage_iUnion, hQuniv, Set.preimage_univ], fun k ↦ ?_, fun k ↦ ?_⟩
    · obtain ⟨n₁, hn₁⟩ := hQne k
      exact ⟨n₁.natPred, by simpa [PNat.succPNat_natPred] using hn₁⟩
    · obtain ⟨M, P, hM, hPdisj, hPuniv, hPdd⟩ := hparts k
      exact ⟨M, fun j ↦ Nat.succPNat ⁻¹' P j, hM, fun j₁ j₂ hne ↦ (hPdisj hne).preimage _,
        by rw [← Set.preimage_iUnion, hPuniv],
        fun j ↦ (isDiagDominantPairOnPNat_iff_preimage (τ := τ) (f := f) (P j)).mp (hPdd j)⟩
  · rintro ⟨K, Q₀, hK, hQdisj, hQuniv, hQne, hparts⟩
    refine ⟨K, fun k ↦ Nat.succPNat '' Q₀ k, hK, fun k₁ k₂ hne ↦ Set.disjoint_left.mpr ?_,
      by rw [← Set.image_iUnion, hQuniv, Set.image_univ, equiv_succPNat_image_univ],
      fun k ↦ (hQne k).image Nat.succPNat, fun k ↦ ?_⟩
    · rintro x ⟨a, ha, rfl⟩ ⟨b, hb, hba⟩
      exact Set.disjoint_left.mp (hQdisj hne) ha (Nat.succPNat_injective hba ▸ hb)
    · obtain ⟨M, P₀, hM, hPdisj, hPuniv, hPdd⟩ := hparts k
      refine ⟨M, fun j ↦ Nat.succPNat '' P₀ j, hM, fun j₁ j₂ hne ↦ Set.disjoint_left.mpr ?_,
        by rw [← Set.image_iUnion, hPuniv], fun j ↦ ?_⟩
      · rintro x ⟨a, ha, rfl⟩ ⟨b, hb, hba⟩
        exact Set.disjoint_left.mp (hPdisj hne) ha (Nat.succPNat_injective hba ▸ hb)
      · rw [isDiagDominantPairOnPNat_iff_preimage,
          Set.preimage_image_eq (P₀ j) Nat.succPNat_injective]
        exact hPdd j

end OneIndexedDefs

section OneIndexedBanach

/-- Banach–Steinhaus and Open Mapping characterization for `1`-indexed ASFs on a Banach space:
existence of a bounded linear bijective frame operator `S : E →L[𝕜] E` with
`∑_{k=1}^N f_k(x) τ_k → S x` for all `x` is equivalent to `IsApproxSchauderFramePNat`. -/
theorem isApproxSchauderFramePNat_iff_bijective_clm {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E] {τ : ℕ+ → E}
    {f : ℕ+ → StrongDual 𝕜 E} :
    IsApproxSchauderFramePNat 𝕜 τ f ↔
      ∃ S : E →L[𝕜] E, Function.Bijective S ∧
        ∀ x : E, Tendsto (fun N : ℕ+ ↦ ∑ k ∈ Finset.Icc (1 : ℕ+) N, f k x • τ k) atTop
          (𝓝 (S x)) := by
  rw [isApproxSchauderFramePNat_iff_zero, isApproxSchauderFrame_iff_bijective_clm]
  refine exists_congr fun S ↦ and_congr_right fun _ ↦ forall_congr' fun x ↦ ?_
  simpa only [schauderFramePartialSum_apply, Function.comp_apply] using
    (tendsto_Icc_pnat_iff_range (fun k : ℕ+ ↦ f k x • τ k) (S x)).symm

/-- Banach–Steinhaus and Open Mapping characterization for `1`-indexed ASFs on a Banach space:
pointwise convergence of `∑_{k=1}^N f_k(x) τ_k` to a bijective map `S : E → E` automatically makes
`S` continuous, linear, and continuously invertible (`E ≃L[𝕜] E`). -/
theorem isApproxSchauderFramePNat_iff_bijective_tendsto {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E] {τ : ℕ+ → E}
    {f : ℕ+ → StrongDual 𝕜 E} :
    IsApproxSchauderFramePNat 𝕜 τ f ↔
      ∃ S : E → E, Function.Bijective S ∧
        ∀ x : E, Tendsto (fun N : ℕ+ ↦ ∑ k ∈ Finset.Icc (1 : ℕ+) N, f k x • τ k) atTop
          (𝓝 (S x)) := by
  rw [isApproxSchauderFramePNat_iff_zero, isApproxSchauderFrame_iff_bijective_tendsto]
  refine exists_congr fun S ↦ and_congr_right fun _ ↦ forall_congr' fun x ↦ ?_
  simpa only [schauderFramePartialSum_apply, Function.comp_apply] using
    (tendsto_Icc_pnat_iff_range (fun k : ℕ+ ↦ f k x • τ k) (S x)).symm

end OneIndexedBanach

/-! ### 2. Conjecture 2.5 -/

section Conjecture

/-- Equivalence between `NormedSpace.BanachFeichtingerConjectureFor 𝕜 E` and its `1`-indexed (`ℕ+`)
approximate Riesz sequence formulation. -/
theorem banachFeichtingerConjectureFor_iff_pnat (𝕜 E : Type*) [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] :
    BanachFeichtingerConjectureFor 𝕜 E ↔
      ∀ (τ : ℕ+ → E) (f : ℕ+ → StrongDual 𝕜 E),
        IsApproxSchauderFramePNat 𝕜 τ f → IsBoundedBelowPairPNat 𝕜 τ f →
          IsApproxRieszSequencePNat 𝕜 τ f := by
  rw [banachFeichtingerConjectureFor_iff]
  constructor
  · intro h τ f hf hb
    rw [isApproxRieszSequencePNat_iff_zero, isApproxRieszSequence_iff]
    rw [isApproxSchauderFramePNat_iff_zero] at hf
    rw [isBoundedBelowPairPNat_iff_zero] at hb
    exact ⟨hf, h (τ ∘ Nat.succPNat) (f ∘ Nat.succPNat) hf hb⟩
  · intro h τ f hf hb
    have hf1 : IsApproxSchauderFramePNat 𝕜 (τ ∘ PNat.natPred) (f ∘ PNat.natPred) := by
      rw [isApproxSchauderFramePNat_iff_zero]
      simpa [Function.comp_def, Nat.natPred_succPNat] using hf
    have hb1 : IsBoundedBelowPairPNat 𝕜 (τ ∘ PNat.natPred) (f ∘ PNat.natPred) := by
      rw [isBoundedBelowPairPNat_iff_zero]
      simpa [Function.comp_def, Nat.natPred_succPNat] using hb
    have hars := (isApproxRieszSequence_iff.mp
      (isApproxRieszSequencePNat_iff_zero.mp (h _ _ hf1 hb1))).2
    simpa [Function.comp_def, Nat.natPred_succPNat] using hars

end Conjecture

/-! ### 3. Gröchenig's localized kernel decay theorem -/

section GrochenigTheorem

/-- **Gröchenig uniform localized kernel bound**: for every `s > 1`, the family
`x ↦ ∑' n : ℕ+, 1 / (1 + |((n : ℕ) : ℝ) - x|) ^ s` is summable for every `x : ℝ`, bounded above on
`ℝ`, and satisfies `⨆ x : ℝ, ∑' n : ℕ+, ... ≤ 1 + Real.grochenigKernelConst s` (and `< ⊤` in
`ℝ≥0∞`). -/
theorem grochenig_uniform_bound_pnat {s : ℝ} (hs : 1 < s) :
    (∀ x : ℝ, Summable fun n : ℕ+ ↦ 1 / (1 + |((n : ℕ) : ℝ) - x|) ^ s) ∧
      BddAbove (Set.range fun x : ℝ ↦ ∑' n : ℕ+, 1 / (1 + |((n : ℕ) : ℝ) - x|) ^ s) ∧
      (⨆ x : ℝ, ∑' n : ℕ+, 1 / (1 + |((n : ℕ) : ℝ) - x|) ^ s) ≤
        1 + Real.grochenigKernelConst s ∧
      (⨆ x : ℝ, ∑' n : ℕ+, ENNReal.ofReal (1 / (1 + |((n : ℕ) : ℝ) - x|) ^ s)) < ⊤ :=
  ⟨Real.summable_one_add_abs_sub_pnat_rpow hs,
    Real.bddAbove_tsum_one_add_abs_sub_pnat_rpow hs,
    Real.iSup_tsum_one_add_abs_sub_pnat_le hs,
    Real.iSup_tsum_one_add_abs_sub_pnat_ennreal_lt_top hs⟩

/-- **Gröchenig separated kernel bound (`ℕ+`)**: for every `s > 1`, there exists `Cs > 0`
independent of `δ` such that whenever `δ > 0` satisfies `δ ≤ sInf {|n - m| : n ≠ m}`,
`⨆ m : ℕ+, ∑' n : {n : ℕ+ // n ≠ m}, 1 / (1 + |((n.1 : ℕ) : ℝ) - (m : ℕ)|) ^ s ≤ Cs / δ ^ s`. -/
theorem grochenig_separated_bound_pnat_univ {s : ℝ} (hs : 1 < s) :
    ∃ Cs > 0, ∀ {δ : ℝ}, 0 < δ →
      δ ≤ sInf ((fun p : ℕ+ × ℕ+ ↦ |((p.1 : ℕ) : ℝ) - (p.2 : ℕ)|) ''
        {p : ℕ+ × ℕ+ | p.1 ≠ p.2}) →
      (⨆ m : ℕ+, ∑' n : {n : ℕ+ // n ≠ m},
        1 / (1 + |((n.1 : ℕ) : ℝ) - (m : ℕ)|) ^ s) ≤ Cs / δ ^ s :=
  ⟨Real.grochenigKernelConst s, Real.grochenigKernelConst_pos hs, fun hδ hinf ↦
    Real.iSup_tsum_one_add_abs_sub_pnat_ne_le_of_le_sInf hs hδ hinf⟩

/-- **Gröchenig separated kernel bound (subset `Q ⊆ ℕ+`, `sInf` form)**: for every `s > 1`, there
exists `Cs > 0` independent of `δ` and `Q : Set ℕ+` such that whenever `δ > 0` and
`δ ≤ sInf {|n - m| : n, m ∈ Q, n ≠ m}`, the separated off-diagonal row supremum over `m : Q`
is at most `Cs / δ ^ s`. -/
theorem grochenig_separated_bound_pnat_subset {s : ℝ} (hs : 1 < s) :
    ∃ Cs > 0, ∀ {δ : ℝ}, 0 < δ → ∀ {Q : Set ℕ+},
      δ ≤ sInf ((fun p : ℕ+ × ℕ+ ↦ |((p.1 : ℕ) : ℝ) - (p.2 : ℕ)|) ''
        {p : ℕ+ × ℕ+ | p.1 ∈ Q ∧ p.2 ∈ Q ∧ p.1 ≠ p.2}) →
      (⨆ m : Q, ∑' n : {n : ℕ+ // n ∈ Q ∧ n ≠ m.1},
        1 / (1 + |((n.1 : ℕ) : ℝ) - (m.1 : ℕ)|) ^ s) ≤ Cs / δ ^ s :=
  ⟨Real.grochenigKernelConst s, Real.grochenigKernelConst_pos hs, fun hδ _ hinf ↦
    Real.iSup_tsum_one_add_abs_sub_pnat_le_of_le_sInf hs hδ hinf⟩

/-- **Gröchenig separated kernel bound (subset `Q ⊆ ℕ+`, pointwise separation)**: for every
`s > 1`, there exists `Cs > 0` independent of `δ` and `Q : Set ℕ+` such that whenever `δ > 0` and
`∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → δ ≤ |((x : ℕ) : ℝ) - (y : ℕ)|` (avoiding `sInf ∅` degeneracy for
singletons), the separated off-diagonal row supremum over `m : Q` is at most `Cs / δ ^ s`. -/
theorem grochenig_separated_bound_pnat_subset_pointwise {s : ℝ} (hs : 1 < s) :
    ∃ Cs > 0, ∀ {δ : ℝ}, 0 < δ → ∀ {Q : Set ℕ+},
      (∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → δ ≤ |((x : ℕ) : ℝ) - (y : ℕ)|) →
      (⨆ m : Q, ∑' n : {n : ℕ+ // n ∈ Q ∧ n ≠ m.1},
        1 / (1 + |((n.1 : ℕ) : ℝ) - (m.1 : ℕ)|) ^ s) ≤ Cs / δ ^ s :=
  ⟨Real.grochenigKernelConst s, Real.grochenigKernelConst_pos hs, fun hδ _ hsep ↦
    Real.iSup_tsum_one_add_abs_sub_pnat_le_of_separated hs hδ hsep⟩

/-- **Gröchenig separated kernel bound (subset `Q ⊆ ℕ`)**: for every `s > 1`, there exists `Cs > 0`
independent of `δ` and `Q : Set ℕ` such that whenever `δ > 0` and
`δ ≤ sInf {|n - m| : n, m ∈ Q, n ≠ m}`,
`⨆ m : Q, ∑' n : {n : ℕ // n ∈ Q ∧ n ≠ m.1}, 1 / (1 + |(n.1 : ℝ) - m.1|) ^ s ≤ Cs / δ ^ s`. -/
theorem grochenig_separated_bound_nat_subset {s : ℝ} (hs : 1 < s) :
    ∃ Cs > 0, ∀ {δ : ℝ}, 0 < δ → ∀ {Q : Set ℕ},
      δ ≤ sInf ((fun p : ℕ × ℕ ↦ |(p.1 : ℝ) - p.2|) ''
        {p : ℕ × ℕ | p.1 ∈ Q ∧ p.2 ∈ Q ∧ p.1 ≠ p.2}) →
      (⨆ m : Q, ∑' n : {n : ℕ // n ∈ Q ∧ n ≠ m.1}, 1 / (1 + |(n.1 : ℝ) - m.1|) ^ s) ≤
        Cs / δ ^ s :=
  ⟨Real.grochenigKernelConst s, Real.grochenigKernelConst_pos hs, fun hδ _ hinf ↦
    Real.iSup_tsum_one_add_abs_sub_nat_le_of_le_sInf hs hδ hinf⟩

/-- **Gröchenig's localized kernel decay theorem**: combines part `(i)` (uniform
finiteness and boundedness above of `x ↦ ∑_{n=1}^∞ (1 + |n - x|)^{-s}`) and part `(ii)` (the
`Cs / δ^s` separated off-diagonal row bound on `ℕ+` and on every `δ`-separated subset
`Q ⊆ ℕ+`). -/
theorem grochenig_theorem {s : ℝ} (hs : 1 < s) :
    ((∀ x : ℝ, Summable fun n : ℕ+ ↦ 1 / (1 + |((n : ℕ) : ℝ) - x|) ^ s) ∧
      BddAbove (Set.range fun x : ℝ ↦ ∑' n : ℕ+, 1 / (1 + |((n : ℕ) : ℝ) - x|) ^ s) ∧
      (⨆ x : ℝ, ∑' n : ℕ+, 1 / (1 + |((n : ℕ) : ℝ) - x|) ^ s) ≤
        1 + Real.grochenigKernelConst s ∧
      (⨆ x : ℝ, ∑' n : ℕ+, ENNReal.ofReal (1 / (1 + |((n : ℕ) : ℝ) - x|) ^ s)) < ⊤) ∧
    ∃ Cs > 0,
      (∀ {δ : ℝ}, 0 < δ →
        δ ≤ sInf ((fun p : ℕ+ × ℕ+ ↦ |((p.1 : ℕ) : ℝ) - (p.2 : ℕ)|) ''
          {p : ℕ+ × ℕ+ | p.1 ≠ p.2}) →
        (⨆ m : ℕ+, ∑' n : {n : ℕ+ // n ≠ m},
          1 / (1 + |((n.1 : ℕ) : ℝ) - (m : ℕ)|) ^ s) ≤ Cs / δ ^ s) ∧
      (∀ {δ : ℝ}, 0 < δ → ∀ {Q : Set ℕ+},
        (∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → δ ≤ |((x : ℕ) : ℝ) - (y : ℕ)|) →
        (⨆ m : Q, ∑' n : {n : ℕ+ // n ∈ Q ∧ n ≠ m.1},
          1 / (1 + |((n.1 : ℕ) : ℝ) - (m.1 : ℕ)|) ^ s) ≤ Cs / δ ^ s) :=
  ⟨grochenig_uniform_bound_pnat hs,
    ⟨Real.grochenigKernelConst s, Real.grochenigKernelConst_pos hs,
      fun hδ hinf ↦ Real.iSup_tsum_one_add_abs_sub_pnat_ne_le_of_le_sInf hs hδ hinf,
      fun hδ _ hsep ↦ Real.iSup_tsum_one_add_abs_sub_pnat_le_of_separated hs hδ hsep⟩⟩

end GrochenigTheorem

/-! ### 4. Main theorem, Hilbert bridge, and non-vacuity witnesses -/

section MainTheorem

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- **Localized ASF partition theorem (`0`-indexed)**: every intrinsically localized, bounded-below
approximate Schauder frame `(τ, f)` for `E` is an approximate Riesz sequence
(`IsApproxRieszSequence`). -/
theorem localized_boundedBelow_asf_isApproxRieszSequence {τ : ℕ → E} {f : ℕ → StrongDual 𝕜 E}
    (hf : IsApproxSchauderFrame 𝕜 τ f) (hb : IsBoundedBelowPair 𝕜 τ f)
    (hl : IsLocalizedPair 𝕜 τ f) : IsApproxRieszSequence 𝕜 τ f :=
  IsApproxRieszSequence.of_isBoundedBelow_of_isLocalized hf hb hl

/-- **Localized ASF partition theorem (`1`-indexed `ℕ+`)**: every `1`-indexed intrinsically
localized, bounded-below approximate Schauder frame `(τ, f)` for `E` is an approximate Riesz
sequence (`IsApproxRieszSequencePNat`). -/
theorem localized_boundedBelow_asf_isApproxRieszSequence_pnat {τ : ℕ+ → E}
    {f : ℕ+ → StrongDual 𝕜 E} (hf : IsApproxSchauderFramePNat 𝕜 τ f)
    (hb : IsBoundedBelowPairPNat 𝕜 τ f) (hl : IsLocalizedPairPNat 𝕜 τ f) :
    IsApproxRieszSequencePNat 𝕜 τ f := by
  rw [isApproxRieszSequencePNat_iff_zero]
  exact IsApproxRieszSequence.of_isBoundedBelow_of_isLocalized
    (isApproxSchauderFramePNat_iff_zero.mp hf)
    (isBoundedBelowPairPNat_iff_zero.mp hb)
    (isLocalizedPairPNat_iff_zero.mp hl)

private lemma mod_residue_separated {M : ℕ} (hM : 0 < M) (j : Fin M) :
    ∀ x ∈ ({n : ℕ | n % M = j.1} : Set ℕ), ∀ y ∈ ({n : ℕ | n % M = j.1} : Set ℕ),
      x ≠ y → (M : ℝ) ≤ |(x : ℝ) - y| := by
  intro x hx y hy hxy
  have hx' : (x / M) * M + j.1 = x := by rw [← hx, mul_comm (x / M) M, Nat.div_add_mod x M]
  have hy' : (y / M) * M + j.1 = y := by rw [← hy, mul_comm (y / M) M, Nat.div_add_mod y M]
  have hdiv_ne : (x / M : ℤ) ≠ y / M := fun h ↦
    hxy (by rw [← hx', ← hy', Int.ofNat.inj h])
  have heq : (x : ℤ) - y = ((x / M : ℤ) - y / M) * M := by
    calc (x : ℤ) - y = (((x / M) * M + j.1 : ℕ) : ℤ) - (((y / M) * M + j.1 : ℕ) : ℤ) := by
          rw [hx', hy']
      _ = ((x / M : ℤ) - y / M) * M := by push_cast; ring
  have hle_int : (M : ℤ) ≤ |(x : ℤ) - y| := by
    rw [heq, abs_mul, abs_of_pos (Int.natCast_pos.mpr hM)]
    exact le_mul_of_one_le_left (Int.natCast_nonneg M) (Int.one_le_abs (sub_ne_zero.mpr hdiv_ne))
  exact_mod_cast hle_int

private lemma mod_residue_separated_pnat {M : ℕ} (hM : 0 < M) (j : Fin M) :
    ∀ x ∈ ({n : ℕ+ | (n : ℕ) % M = j.1} : Set ℕ+),
      ∀ y ∈ ({n : ℕ+ | (n : ℕ) % M = j.1} : Set ℕ+),
        x ≠ y → (M : ℝ) ≤ |((x : ℕ) : ℝ) - (y : ℕ)| :=
  fun x hx y hy hxy ↦ mod_residue_separated hM j (x : ℕ) hx (y : ℕ) hy (PNat.coe_injective.ne hxy)

/-- **Explicit modulo-`M` `C / 2` margin for localized ASFs (`0`-indexed `ℕ`)**: for any
intrinsically `(s, A)`-localized, bounded-below ASF `(τ, f)` with `C := ⨅ n, ‖f n (τ n)‖ > 0`, any
modulus `M > 0` with `A * (Real.grochenigKernelConst s / (M : ℝ) ^ s) ≤ C / 2` yields the
residue-class partition `Q j := {n : ℕ | n % M = j.1}` with off-diagonal margin at least `C / 2`
on every part `Q j` and `IsApproxRieszSequence 𝕜 τ f`. -/
theorem localized_boundedBelow_asf_mod_margin {τ : ℕ → E} {f : ℕ → StrongDual 𝕜 E}
    {s A : ℝ} (hf : IsApproxSchauderFrame 𝕜 τ f) (hb : IsBoundedBelowPair 𝕜 τ f)
    (hl : IsLocalizedPairWith 𝕜 s A τ f) {M : ℕ} (hM : 0 < M)
    (hM_bound : A * (Real.grochenigKernelConst s / (M : ℝ) ^ s) ≤
      (⨅ n : ℕ, ‖f n (τ n)‖) / 2) :
    IsApproxRieszSequence 𝕜 τ f ∧
      ∀ j : Fin M,
        (∀ n ∈ ({n : ℕ | n % M = j.1} : Set ℕ),
          Summable fun m : {m : ℕ // m ∈ ({n : ℕ | n % M = j.1} : Set ℕ) ∧ m ≠ n} ↦
            ‖f n (τ m.1)‖) ∧
        (⨅ n : ℕ, ‖f n (τ n)‖) / 2 ≤
          ⨅ n : ({n : ℕ | n % M = j.1} : Set ℕ),
            (‖f n.1 (τ n.1)‖ -
              ∑' m : {m : ℕ // m ∈ ({n : ℕ | n % M = j.1} : Set ℕ) ∧ m ≠ n.1},
                ‖f n.1 (τ m.1)‖) := by
  have hl' := isLocalizedPairWith_iff.mp hl
  have hC_le : ∀ n : ℕ, (⨅ k : ℕ, ‖f k (τ k)‖) ≤ ‖f n (τ n)‖ :=
    fun n ↦ ciInf_le ⟨0, Set.forall_mem_range.mpr fun _ ↦ norm_nonneg _⟩ n
  refine ⟨IsApproxRieszSequence.of_isBoundedBelow_of_isLocalized hf hb
      (isLocalizedPair_iff.mpr ⟨s, A, hl⟩), fun j ↦ ?_⟩
  let Qj : Set ℕ := {n : ℕ | n % M = j.1}
  let _ : Nonempty Qj := ⟨⟨j.1, Nat.mod_eq_of_lt j.2⟩⟩
  have hsum : ∀ n ∈ Qj, Summable fun m : {m : ℕ // m ∈ Qj ∧ m ≠ n} ↦ ‖f n (τ m.1)‖ :=
    fun n _ ↦ hl.summable_norm_dual_apply_offDiag Qj n
  refine ⟨hsum, le_ciInf fun n ↦ ?_⟩
  have hsep := mod_residue_separated hM j
  have hsum_dom : Summable fun m : {m : ℕ // m ∈ Qj ∧ m ≠ n.1} ↦
      A * (1 / (1 + |(m.1 : ℝ) - n.1|) ^ s) :=
    (Real.summable_one_add_abs_sub_nat_rpow_of_separated hl'.1 (by positivity) hsep n.1).mul_left A
  have htsum_le : (∑' m : {m : ℕ // m ∈ Qj ∧ m ≠ n.1}, ‖f n.1 (τ m.1)‖) ≤
      A * (Real.grochenigKernelConst s / (M : ℝ) ^ s) :=
    calc (∑' m : {m : ℕ // m ∈ Qj ∧ m ≠ n.1}, ‖f n.1 (τ m.1)‖)
        ≤ ∑' m : {m : ℕ // m ∈ Qj ∧ m ≠ n.1}, A * (1 / (1 + |(m.1 : ℝ) - n.1|) ^ s) :=
          (hsum n.1 n.2).tsum_le_tsum (fun m ↦ by
            rw [mul_one_div, abs_sub_comm (m.1 : ℝ) n.1]; exact hl'.2.2 n.1 m.1) hsum_dom
      _ = A * ∑' m : {m : ℕ // m ∈ Qj ∧ m ≠ n.1}, 1 / (1 + |(m.1 : ℝ) - n.1|) ^ s := tsum_mul_left
      _ ≤ A * (Real.grochenigKernelConst s / (M : ℝ) ^ s) := mul_le_mul_of_nonneg_left
          (Real.tsum_one_add_abs_sub_nat_rpow_le_of_separated hl'.1 (by positivity) hsep n.2)
          hl'.2.1.le
  linarith [hC_le n.1]

/-- **Explicit modulo-`M` `C / 2` margin for localized ASFs (`1`-indexed `ℕ+`)**: directly matches
the residue-class partition `Q j := {n : ℕ+ | (n : ℕ) % M = j.1}` on `ℕ+`, yielding nonempty parts,
summable off-diagonal rows, diagonal-dominance margin at least `(⨅ n : ℕ+, ‖f n (τ n)‖) / 2`, and
`IsApproxRieszSequencePNat 𝕜 τ f`. -/
theorem localized_boundedBelow_asf_pnat_mod_margin {τ : ℕ+ → E} {f : ℕ+ → StrongDual 𝕜 E}
    {s A : ℝ} (hf : IsApproxSchauderFramePNat 𝕜 τ f) (hb : IsBoundedBelowPairPNat 𝕜 τ f)
    (hs : 1 < s) (hA : 0 < A)
    (hl : ∀ n m : ℕ+, ‖f n (τ m)‖ ≤ A / (1 + |((n : ℕ) : ℝ) - (m : ℕ)|) ^ s)
    {M : ℕ} (hM : 0 < M)
    (hM_bound : A * (Real.grochenigKernelConst s / (M : ℝ) ^ s) ≤
      (⨅ n : ℕ+, ‖f n (τ n)‖) / 2) :
    IsApproxRieszSequencePNat 𝕜 τ f ∧
      ∀ j : Fin M,
        ({n : ℕ+ | (n : ℕ) % M = j.1} : Set ℕ+).Nonempty ∧
        (∀ n ∈ ({n : ℕ+ | (n : ℕ) % M = j.1} : Set ℕ+),
          Summable fun m : {m : ℕ+ // m ∈ ({n : ℕ+ | (n : ℕ) % M = j.1} : Set ℕ+) ∧ m ≠ n} ↦
            ‖f n (τ m.1)‖) ∧
        (⨅ n : ℕ+, ‖f n (τ n)‖) / 2 ≤
          ⨅ n : ({n : ℕ+ | (n : ℕ) % M = j.1} : Set ℕ+),
            (‖f n.1 (τ n.1)‖ -
              ∑' m : {m : ℕ+ // m ∈ ({n : ℕ+ | (n : ℕ) % M = j.1} : Set ℕ+) ∧ m ≠ n.1},
                ‖f n.1 (τ m.1)‖) := by
  have hC_le : ∀ n : ℕ+, (⨅ k : ℕ+, ‖f k (τ k)‖) ≤ ‖f n (τ n)‖ :=
    fun n ↦ ciInf_le ⟨0, Set.forall_mem_range.mpr fun _ ↦ norm_nonneg _⟩ n
  refine ⟨localized_boundedBelow_asf_isApproxRieszSequence_pnat hf hb
      (isLocalizedPairPNat_iff.mpr ⟨s, A, hs, hA, hl⟩), fun j ↦ ?_⟩
  let Qj : Set ℕ+ := {n : ℕ+ | (n : ℕ) % M = j.1}
  have hne : Qj.Nonempty := ⟨⟨j.1 + M, Nat.add_pos_right j.1 hM⟩, by
    change (j.1 + M) % M = j.1; simp [Nat.mod_eq_of_lt j.2]⟩
  let _ : Nonempty Qj := hne.to_subtype
  have hsep := mod_residue_separated_pnat hM j
  have hdom_le : ∀ (n : ℕ+) (m : {m : ℕ+ // m ∈ Qj ∧ m ≠ n}),
      ‖f n (τ m.1)‖ ≤ A * (1 / (1 + |((m.1 : ℕ) : ℝ) - (n : ℕ)|) ^ s) := fun n m ↦ by
    rw [mul_one_div, abs_sub_comm ((m.1 : ℕ) : ℝ) (n : ℕ)]; exact hl n m.1
  have hsum : ∀ n ∈ Qj, Summable fun m : {m : ℕ+ // m ∈ Qj ∧ m ≠ n} ↦ ‖f n (τ m.1)‖ := fun n _ ↦
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (hdom_le n)
      ((Real.summable_one_add_abs_sub_pnat_rpow_of_separated hs (by positivity) hsep n).mul_left A)
  refine ⟨hne, hsum, le_ciInf fun n ↦ ?_⟩
  have hsum_dom : Summable fun m : {m : ℕ+ // m ∈ Qj ∧ m ≠ n.1} ↦
      A * (1 / (1 + |((m.1 : ℕ) : ℝ) - (n.1 : ℕ)|) ^ s) :=
    (Real.summable_one_add_abs_sub_pnat_rpow_of_separated hs (by positivity) hsep n.1).mul_left A
  have htsum_le : (∑' m : {m : ℕ+ // m ∈ Qj ∧ m ≠ n.1}, ‖f n.1 (τ m.1)‖) ≤
      A * (Real.grochenigKernelConst s / (M : ℝ) ^ s) :=
    calc (∑' m : {m : ℕ+ // m ∈ Qj ∧ m ≠ n.1}, ‖f n.1 (τ m.1)‖)
        ≤ ∑' m : {m : ℕ+ // m ∈ Qj ∧ m ≠ n.1},
            A * (1 / (1 + |((m.1 : ℕ) : ℝ) - (n.1 : ℕ)|) ^ s) :=
          (hsum n.1 n.2).tsum_le_tsum (hdom_le n.1) hsum_dom
      _ = A * ∑' m : {m : ℕ+ // m ∈ Qj ∧ m ≠ n.1},
            1 / (1 + |((m.1 : ℕ) : ℝ) - (n.1 : ℕ)|) ^ s := tsum_mul_left
      _ ≤ A * (Real.grochenigKernelConst s / (M : ℝ) ^ s) := mul_le_mul_of_nonneg_left
          (Real.tsum_one_add_abs_sub_pnat_rpow_le_of_separated hs (by positivity) hsep n.2) hA.le
  linarith [hC_le n.1]

end MainTheorem

section CombinedAndHilbert

/-- **Combined ARS and literal finite-union theorem (`0`-indexed `ℕ`)**: on any normed space `E`
over `𝕜` (`[NontriviallyNormedField 𝕜]`, specializing to any separable Banach space over `ℝ` or
`ℂ`), every intrinsically localized, bounded-below approximate Schauder frame `(τ, f)` is both an
approximate Riesz sequence and a literal finite union of approximate Riesz sequences. -/
theorem localized_boundedBelow_asf_both {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {τ : ℕ → E} {f : ℕ → StrongDual 𝕜 E}
    (hf : IsApproxSchauderFrame 𝕜 τ f) (hb : IsBoundedBelowPair 𝕜 τ f)
    (hl : IsLocalizedPair 𝕜 τ f) :
    IsApproxRieszSequence 𝕜 τ f ∧ IsFiniteUnionOfApproxRieszSequences 𝕜 τ f := by
  have hars := localized_boundedBelow_asf_isApproxRieszSequence hf hb hl
  exact ⟨hars, isFiniteUnionOfApproxRieszSequences_iff_isFiniteUnionOfDiagDominantPairs.mpr
    (isApproxRieszSequence_iff.mp hars).2⟩

/-- **Combined ARS and literal finite-union theorem (`1`-indexed `ℕ+`)**: on any normed space `E`
over `𝕜` (`[NontriviallyNormedField 𝕜]`, specializing to any separable Banach space over `ℝ` or
`ℂ`), every `1`-indexed intrinsically localized, bounded-below approximate Schauder frame `(τ, f)`
is both a `1`-indexed approximate Riesz sequence and a literal finite union of approximate Riesz
sequences. -/
theorem localized_boundedBelow_asf_pnat_both {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {τ : ℕ+ → E} {f : ℕ+ → StrongDual 𝕜 E}
    (hf : IsApproxSchauderFramePNat 𝕜 τ f) (hb : IsBoundedBelowPairPNat 𝕜 τ f)
    (hl : IsLocalizedPairPNat 𝕜 τ f) :
    IsApproxRieszSequencePNat 𝕜 τ f ∧ IsFiniteUnionOfApproxRieszSequencesPNat 𝕜 τ f := by
  have hars := localized_boundedBelow_asf_isApproxRieszSequence_pnat hf hb hl
  exact ⟨hars, isFiniteUnionOfApproxRieszSequencesPNat_iff_zero.mpr
    (isFiniteUnionOfApproxRieszSequences_iff_isFiniteUnionOfDiagDominantPairs.mpr
      (isApproxRieszSequence_iff.mp (isApproxRieszSequencePNat_iff_zero.mp hars)).2)⟩

/-- **Hilbert-space localized Feichtinger bridge (under standard Lean axioms)**: every intrinsically
localized, bounded-below symmetric ASF `(τ, fun n ↦ innerSL 𝕜 (τ n))` on a Hilbert space `H`
decomposes into finitely many Riesz sequences via the Schur–Gershgorin criterion, without
invoking `InnerProductSpace.marcusSpielmanSrivastava_feichtinger`. -/
theorem localized_hilbert_asf_isFiniteUnionOfRieszSequences {𝕜 H : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H] {τ : ℕ → H}
    (hf : IsApproxSchauderFrame 𝕜 τ (fun n ↦ innerSL 𝕜 (τ n)))
    (hb : IsBoundedBelowPair 𝕜 τ (fun n ↦ innerSL 𝕜 (τ n)))
    (hl : IsLocalizedPair 𝕜 τ (fun n ↦ innerSL 𝕜 (τ n))) :
    IsFiniteUnionOfRieszSequences 𝕜 τ :=
  IsApproxRieszSequence.isFiniteUnionOfRieszSequences
    (IsApproxRieszSequence.of_isBoundedBelow_of_isLocalized hf hb hl)

end CombinedAndHilbert

section NonVacuityWitnesses

/-- Joint intended-domain non-vacuity witness on `lp (fun _ : ℕ ↦ 𝕜) 2`: the duplicated
coordinate pair `(lp.single 2 (n / 2) 1, lp.evalCLM ... (n / 2))` is an unconditional approximate
Schauder frame (`S = 2 • id`), bounded below, and intrinsically `(2, 4)`-localized; it fails
global diagonal dominance on `Set.univ` (so `N ≥ 2` parts are genuinely required) yet is an
approximate Riesz sequence (`IsApproxRieszSequence`). -/
theorem lpTwoDup_joint_localized_asf_witness (𝕜 : Type*) [RCLike 𝕜] :
    IsUnconditionalApproxSchauderFrame 𝕜
        (fun n : ℕ ↦ lp.single (2 : ℝ≥0∞) (n / 2) (1 : 𝕜))
        (fun n : ℕ ↦ lp.evalCLM 𝕜 (fun _ : ℕ ↦ 𝕜) 2 (n / 2)) ∧
      IsApproxSchauderFrame 𝕜
        (fun n : ℕ ↦ lp.single (2 : ℝ≥0∞) (n / 2) (1 : 𝕜))
        (fun n : ℕ ↦ lp.evalCLM 𝕜 (fun _ : ℕ ↦ 𝕜) 2 (n / 2)) ∧
      IsBoundedBelowPair 𝕜
        (fun n : ℕ ↦ lp.single (2 : ℝ≥0∞) (n / 2) (1 : 𝕜))
        (fun n : ℕ ↦ lp.evalCLM 𝕜 (fun _ : ℕ ↦ 𝕜) 2 (n / 2)) ∧
      IsLocalizedPair 𝕜
        (fun n : ℕ ↦ lp.single (2 : ℝ≥0∞) (n / 2) (1 : 𝕜))
        (fun n : ℕ ↦ lp.evalCLM 𝕜 (fun _ : ℕ ↦ 𝕜) 2 (n / 2)) ∧
      ¬ IsDiagDominantPairOn 𝕜
        (fun n : ℕ ↦ lp.single (2 : ℝ≥0∞) (n / 2) (1 : 𝕜))
        (fun n : ℕ ↦ lp.evalCLM 𝕜 (fun _ : ℕ ↦ 𝕜) 2 (n / 2)) Set.univ ∧
      IsApproxRieszSequence 𝕜
        (fun n : ℕ ↦ lp.single (2 : ℝ≥0∞) (n / 2) (1 : 𝕜))
        (fun n : ℕ ↦ lp.evalCLM 𝕜 (fun _ : ℕ ↦ 𝕜) 2 (n / 2)) :=
  ⟨isUnconditionalApproxSchauderFrame_lp_two_dup 𝕜,
    isApproxSchauderFrame_lp_two_dup 𝕜,
    isBoundedBelowPair_lp_two_dup 𝕜,
    isLocalizedPair_lp_two_dup 𝕜,
    not_isDiagDominantPairOn_univ_lp_two_dup 𝕜,
    isApproxRieszSequence_lp_two_dup 𝕜⟩

/-- `1`-indexed (`ℕ+`) joint intended-domain non-vacuity witness on `lp (fun _ : ℕ ↦ 𝕜) 2`
verifying `IsApproxSchauderFramePNat`, `IsBoundedBelowPairPNat`, `IsLocalizedPairPNat`, and
`IsApproxRieszSequencePNat`. -/
theorem lpTwoDupPNat_joint_localized_asf_witness (𝕜 : Type*) [RCLike 𝕜] :
    IsApproxSchauderFramePNat 𝕜
        (fun n : ℕ+ ↦ lp.single (2 : ℝ≥0∞) (n.natPred / 2) (1 : 𝕜))
        (fun n : ℕ+ ↦ lp.evalCLM 𝕜 (fun _ : ℕ ↦ 𝕜) 2 (n.natPred / 2)) ∧
      IsBoundedBelowPairPNat 𝕜
        (fun n : ℕ+ ↦ lp.single (2 : ℝ≥0∞) (n.natPred / 2) (1 : 𝕜))
        (fun n : ℕ+ ↦ lp.evalCLM 𝕜 (fun _ : ℕ ↦ 𝕜) 2 (n.natPred / 2)) ∧
      IsLocalizedPairPNat 𝕜
        (fun n : ℕ+ ↦ lp.single (2 : ℝ≥0∞) (n.natPred / 2) (1 : 𝕜))
        (fun n : ℕ+ ↦ lp.evalCLM 𝕜 (fun _ : ℕ ↦ 𝕜) 2 (n.natPred / 2)) ∧
      IsApproxRieszSequencePNat 𝕜
        (fun n : ℕ+ ↦ lp.single (2 : ℝ≥0∞) (n.natPred / 2) (1 : 𝕜))
        (fun n : ℕ+ ↦ lp.evalCLM 𝕜 (fun _ : ℕ ↦ 𝕜) 2 (n.natPred / 2)) := by
  have hcomp :
      ((fun n : ℕ+ ↦ lp.single (2 : ℝ≥0∞) (n.natPred / 2) (1 : 𝕜)) ∘ Nat.succPNat =
          (fun n : ℕ ↦ (lp.single (2 : ℝ≥0∞) (n / 2) (1 : 𝕜) : lp (fun _ : ℕ ↦ 𝕜) 2))) ∧
        ((fun n : ℕ+ ↦ lp.evalCLM 𝕜 (fun _ : ℕ ↦ 𝕜) 2 (n.natPred / 2)) ∘ Nat.succPNat =
          fun n : ℕ ↦ lp.evalCLM 𝕜 (fun _ : ℕ ↦ 𝕜) 2 (n / 2)) := by
    refine ⟨funext fun n ↦ ?_, funext fun n ↦ ?_⟩ <;> simp [Nat.natPred_succPNat]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [isApproxSchauderFramePNat_iff_zero, hcomp.1, hcomp.2]
    exact isApproxSchauderFrame_lp_two_dup 𝕜
  · rw [isBoundedBelowPairPNat_iff_zero, hcomp.1, hcomp.2]
    exact isBoundedBelowPair_lp_two_dup 𝕜
  · rw [isLocalizedPairPNat_iff_zero, hcomp.1, hcomp.2]
    exact isLocalizedPair_lp_two_dup 𝕜
  · rw [isApproxRieszSequencePNat_iff_zero, hcomp.1, hcomp.2]
    exact isApproxRieszSequence_lp_two_dup 𝕜

/-- Negative sharpness witness: on `lp (fun _ : ℕ ↦ 𝕜) 2`, the zero pair fails both
`IsBoundedBelowPair` and `IsApproxSchauderFrame`. -/
theorem lpTwo_zero_sharpness_witness (𝕜 : Type*) [RCLike 𝕜] :
    ¬ IsBoundedBelowPair 𝕜
        (0 : ℕ → lp (fun _ : ℕ ↦ 𝕜) 2) (0 : ℕ → StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2)) ∧
      ¬ IsApproxSchauderFrame 𝕜
        (0 : ℕ → lp (fun _ : ℕ ↦ 𝕜) 2) (0 : ℕ → StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2)) := by
  have hnt : Nontrivial (lp (fun _ : ℕ ↦ 𝕜) 2) :=
    ⟨⟨lp.single (2 : ℝ≥0∞) 0 (1 : 𝕜), 0, fun h ↦ one_ne_zero (α := 𝕜) (by
      simpa using congrArg (fun x : lp (fun _ : ℕ ↦ 𝕜) 2 ↦ x 0) h)⟩⟩
  let _ : Nontrivial (lp (fun _ : ℕ ↦ 𝕜) 2) := hnt
  exact ⟨not_isBoundedBelowPair_zero 𝕜 (E := lp (fun _ : ℕ ↦ 𝕜) 2),
    not_isApproxSchauderFrame_zero 𝕜 (E := lp (fun _ : ℕ ↦ 𝕜) 2)⟩

/-- Standing-hypotheses non-vacuity witness: for every `[RCLike 𝕜]`, `E := lp (fun _ : ℕ ↦ 𝕜) 2`
is a nontrivial separable Banach space (`CompleteSpace`, `SeparableSpace`, `Nontrivial`) admitting
an intrinsically localized, bounded-below unconditional approximate Schauder frame that is not
globally diagonally dominant. -/
theorem standing_hypotheses_nonvacuity_witness (𝕜 : Type*) [RCLike 𝕜] :
    CompleteSpace (lp (fun _ : ℕ ↦ 𝕜) 2) ∧
      SeparableSpace (lp (fun _ : ℕ ↦ 𝕜) 2) ∧
      Nontrivial (lp (fun _ : ℕ ↦ 𝕜) 2) ∧
      ∃ (τ : ℕ → lp (fun _ : ℕ ↦ 𝕜) 2) (f : ℕ → StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2)),
        IsUnconditionalApproxSchauderFrame 𝕜 τ f ∧ IsApproxSchauderFrame 𝕜 τ f ∧
          IsBoundedBelowPair 𝕜 τ f ∧ IsLocalizedPair 𝕜 τ f ∧
          ¬ IsDiagDominantPairOn 𝕜 τ f Set.univ ∧ IsApproxRieszSequence 𝕜 τ f := by
  refine ⟨inferInstance, (isApproxSchauderFrame_lp_two_dup 𝕜).separableSpace, ?_,
    _, _, lpTwoDup_joint_localized_asf_witness 𝕜⟩
  exact ⟨⟨lp.single (2 : ℝ≥0∞) 0 (1 : 𝕜), 0, fun h ↦ one_ne_zero (α := 𝕜) (by
    simpa using congrArg (fun x : lp (fun _ : ℕ ↦ 𝕜) 2 ↦ x 0) h)⟩⟩

end NonVacuityWitnesses

end Papers.arxiv_2301_03365
