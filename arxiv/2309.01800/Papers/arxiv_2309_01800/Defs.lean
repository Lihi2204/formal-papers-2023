module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Resch, Chen Yuan, Yihan Zhang,
   "Tight Bounds on List-Decodable and List-Recoverable Zero-Rate Codes", arXiv:2309.01800 (v1),
   https://arxiv.org/abs/2309.01800. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.SpherePacking
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.InformationTheory.Hamming
public import Mathlib.Topology.Instances.Real.Lemmas

import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.NormNum

/-!
# Core Code, Radius, Plurality, and Distribution Definitions

This module defines the combinatorial coding-theoretic and probabilistic objects for
`arXiv:2309.01800v1` ("Tight Bounds on List-Decodable and List-Recoverable Zero-Rate Codes"),
building on `Mathlib.InformationTheory.Hamming`, `TauCeti.hammingBall`
(`PaperLib.InformationTheory.Coding.SpherePacking`), `ProbabilityTheory.IsProbDist`, and
`Optimization.piStdSimplex`.

## Main declarations

- List-decoding and list-recovery codes and radii: `LSet`, `IsListDecodable`, `distLR`,
  `listRecBall`, `IsListRecoverable`, `natRadH`, `radH`, `radCodeH`, `natRadLR`, `radLR`,
  `radCodeLR`, `isListDecodable_iff_lt_radH`, `isListRecoverable_iff_lt_radLR`.
- Pluralities, zero-rate thresholds, extremal distributions, and types: `plur`, `plurL`,
  `uniformDist`, `pStarLD`, `pStarLR`, `Pqp`, `Pqlp`, `maxOmega`, `maxOmegaLR`, `fLD`, `fLR`,
  `tupleType`, `pStarLD_pos`, `pStarLR_pos`.

## Source correspondence

- `prelims.tex`: `\label{def:listdec}`,
  `\label{def:type}`.
- `list-dec-function-props.tex`: `f(P, ω)`, `P_{q,p}`.
- `list-rec-function-property.tex`: `f_\ell(P, ω)`,
  `P_{q,\ell,p}`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset Function

namespace ProbabilityTheory

/-- A finite real-valued probability distribution: nonnegative entries summing to `1`. -/
structure IsProbDist {ι : Type*} [Fintype ι] (p : ι → ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ p i
  sum_eq_one : ∑ i, p i = 1

theorem isProbDist_iff {ι : Type*} [Fintype ι] {p : ι → ℝ} :
    IsProbDist p ↔ (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 :=
  ⟨fun h ↦ ⟨h.nonneg, h.sum_eq_one⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

theorem IsProbDist.le_one {ι : Type*} [Fintype ι] {p : ι → ℝ} (hp : IsProbDist p) (i : ι) :
    p i ≤ 1 := by
  calc p i ≤ ∑ j : ι, p j :=
        Finset.single_le_sum (fun j _ ↦ hp.nonneg j) (Finset.mem_univ i)
    _ = 1 := hp.sum_eq_one

theorem IsProbDist.nonempty {ι : Type*} [Fintype ι] {p : ι → ℝ} (hp : IsProbDist p) :
    Nonempty ι := by
  by_contra h
  have : IsEmpty ι := not_nonempty_iff.mp h
  have h0 := hp.sum_eq_one
  simp at h0

theorem IsProbDist.comp_equiv {ι κ : Type*} [Fintype ι] [Fintype κ] {p : κ → ℝ}
    (hp : IsProbDist p) (e : ι ≃ κ) : IsProbDist (p ∘ e) :=
  ⟨fun i ↦ hp.nonneg (e i),
    by simpa [Function.comp] using (Equiv.sum_comp e p).trans hp.sum_eq_one⟩

theorem isProbDist_ite_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι) :
    IsProbDist (fun k ↦ if k = x then (1 : ℝ) else 0) :=
  ⟨fun k ↦ by split_ifs <;> norm_num, by simp⟩

end ProbabilityTheory

namespace Optimization

/-- Standard probability simplex `Δ(ι) = {p : ι → ℝ | IsProbDist p}` in `ι → ℝ`. -/
abbrev piStdSimplex (ι : Type*) [Fintype ι] : Set (ι → ℝ) :=
  {p | ProbabilityTheory.IsProbDist p}

theorem mem_piStdSimplex_iff {ι : Type*} [Fintype ι] {p : ι → ℝ} :
    p ∈ piStdSimplex ι ↔ ProbabilityTheory.IsProbDist p :=
  Iff.rfl

theorem convex_piStdSimplex {ι : Type*} [Fintype ι] :
    Convex ℝ (piStdSimplex ι) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun i ↦ add_nonneg (mul_nonneg ha (hx.nonneg i)) (mul_nonneg hb (hy.nonneg i)), ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
    hx.sum_eq_one, hy.sum_eq_one, mul_one, hab]

theorem isClosed_piStdSimplex {ι : Type*} [Fintype ι] :
    IsClosed (piStdSimplex ι) := by
  have h : piStdSimplex ι = (⋂ i : ι, {p : ι → ℝ | 0 ≤ p i}) ∩ {p : ι → ℝ | ∑ i, p i = 1} := by
    ext p
    simp [piStdSimplex, ProbabilityTheory.isProbDist_iff]
  rw [h]
  exact (isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i)).inter
    (isClosed_eq (continuous_finsetSum _ fun i _ ↦ continuous_apply i) continuous_const)

theorem isCompact_piStdSimplex {ι : Type*} [Fintype ι] :
    IsCompact (piStdSimplex ι) :=
  (isCompact_Icc (a := (0 : ι → ℝ)) (b := fun _ ↦ 1)).of_isClosed_subset
    isClosed_piStdSimplex fun _ hp ↦ ⟨hp.nonneg, hp.le_one⟩

theorem single_mem_piStdSimplex {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) :
    Pi.single i (1 : ℝ) ∈ piStdSimplex ι :=
  ⟨fun j ↦ by by_cases h : j = i <;> simp [h], by simp⟩

theorem nonempty_piStdSimplex {ι : Type*} [Fintype ι] [Nonempty ι] :
    (piStdSimplex ι).Nonempty := by
  classical
  exact ⟨Pi.single (Classical.arbitrary ι) 1, single_mem_piStdSimplex _⟩

end Optimization

namespace Papers.arxiv_2309_01800

/-! ### 1. List-Decoding, List-Recovery, and Chebyshev Radii -/

section CodeDefs

/-- Type of `ℓ`-element subsets of `Fin q`. -/
abbrev LSet (q ℓ : ℕ) : Type := {A : Finset (Fin q) // A.card = ℓ}

/-- A code `C ⊆ [q]^n` is `(p, L)`-list-decodable if every closed Hamming ball of radius
`⌊n * p⌋₊` captures fewer than `L` codewords (`prelims.tex`). -/
def IsListDecodable {q n : ℕ} (C : Finset (Fin n → Fin q)) (p : ℝ) (L : ℕ) : Prop :=
  ∀ y : Fin n → Fin q, (C ∩ TauCeti.hammingBall y ⌊(n : ℝ) * p⌋₊).card < L

theorem isListDecodable_def {q n : ℕ} (C : Finset (Fin n → Fin q)) (p : ℝ) (L : ℕ) :
    IsListDecodable C p L =
      (∀ y : Fin n → Fin q, (C ∩ TauCeti.hammingBall y ⌊(n : ℝ) * p⌋₊).card < L) := rfl

@[simp, grind =]
theorem isListDecodable_iff {q n : ℕ} {C : Finset (Fin n → Fin q)} {p : ℝ} {L : ℕ} :
    IsListDecodable C p L ↔
      ∀ y : Fin n → Fin q, (C ∩ TauCeti.hammingBall y ⌊(n : ℝ) * p⌋₊).card < L := Iff.rfl

/-- List-recovery distance `dist_ℓ(x, Y) = #{i | x i ∉ (Y i).1}` between a word `x : Fin n → Fin q`
and a list tuple `Y : Fin n → LSet q ℓ` (`prelims.tex`). -/
def distLR {q n ℓ : ℕ} (x : Fin n → Fin q) (Y : Fin n → LSet q ℓ) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦ x i ∉ (Y i).1).card

theorem distLR_def {q n ℓ : ℕ} (x : Fin n → Fin q) (Y : Fin n → LSet q ℓ) :
    distLR x Y = (Finset.univ.filter fun i : Fin n ↦ x i ∉ (Y i).1).card := rfl

/-- Closed list-recovery ball `B_ℓ(Y, r) = {c ∈ [q]^n | distLR c Y ≤ r}`. -/
noncomputable def listRecBall {q n ℓ : ℕ} (Y : Fin n → LSet q ℓ) (r : ℕ) :
    Finset (Fin n → Fin q) := by
  classical exact Finset.univ.filter fun c ↦ distLR c Y ≤ r

@[simp, grind =]
theorem mem_listRecBall {q n ℓ : ℕ} {Y : Fin n → LSet q ℓ} {r : ℕ} {c : Fin n → Fin q} :
    c ∈ listRecBall Y r ↔ distLR c Y ≤ r := by
  classical simp [listRecBall]

/-- A code `C ⊆ [q]^n` is `(p, ℓ, L)`-list-recoverable if every closed list-recovery ball of
radius `⌊n * p⌋₊` captures fewer than `L` codewords (`prelims.tex`). -/
def IsListRecoverable {q n : ℕ} (C : Finset (Fin n → Fin q)) (p : ℝ) (ℓ L : ℕ) : Prop :=
  ∀ Y : Fin n → LSet q ℓ, (C ∩ listRecBall Y ⌊(n : ℝ) * p⌋₊).card < L

theorem isListRecoverable_def {q n : ℕ} (C : Finset (Fin n → Fin q)) (p : ℝ) (ℓ L : ℕ) :
    IsListRecoverable C p ℓ L =
      (∀ Y : Fin n → LSet q ℓ, (C ∩ listRecBall Y ⌊(n : ℝ) * p⌋₊).card < L) := rfl

@[simp, grind =]
theorem isListRecoverable_iff {q n : ℕ} {C : Finset (Fin n → Fin q)} {p : ℝ} {ℓ L : ℕ} :
    IsListRecoverable C p ℓ L ↔
      ∀ Y : Fin n → LSet q ℓ, (C ∩ listRecBall Y ⌊(n : ℝ) * p⌋₊).card < L := Iff.rfl

/-- Unnormalized Chebyshev Hamming radius `n * radH c` as a natural number. -/
noncomputable def natRadH {q n L : ℕ} (c : Fin L → Fin n → Fin q) : ℕ :=
  sInf {m : ℕ | ∃ r : Fin n → Fin q, ∀ i : Fin L, hammingDist (c i) r ≤ m}

theorem natRadH_def {q n L : ℕ} (c : Fin L → Fin n → Fin q) :
    natRadH c = sInf {m : ℕ | ∃ r : Fin n → Fin q, ∀ i : Fin L, hammingDist (c i) r ≤ m} := rfl

/-- Relative Chebyshev radius of an `L`-tuple of words in `[q]^n`. -/
noncomputable def radH {q n L : ℕ} (c : Fin L → Fin n → Fin q) : ℝ :=
  (natRadH c : ℝ) / (n : ℝ)

theorem radH_def {q n L : ℕ} (c : Fin L → Fin n → Fin q) :
    radH c = (natRadH c : ℝ) / (n : ℝ) := rfl

/-- Relative Chebyshev radius of a code `C ⊆ [q]^n`. -/
noncomputable def radCodeH {q n : ℕ} (C : Finset (Fin n → Fin q)) : ℝ :=
  ((sInf {m : ℕ | ∃ r : Fin n → Fin q, ∀ c ∈ C, hammingDist c r ≤ m} : ℕ) : ℝ) / (n : ℝ)

theorem radCodeH_def {q n : ℕ} (C : Finset (Fin n → Fin q)) :
    radCodeH C =
      ((sInf {m : ℕ | ∃ r : Fin n → Fin q, ∀ c ∈ C, hammingDist c r ≤ m} : ℕ) : ℝ) /
        (n : ℝ) := rfl

/-- Unnormalized `ℓ`-radius `n * radLR c` as a natural number. -/
noncomputable def natRadLR {q n ℓ L : ℕ} (c : Fin L → Fin n → Fin q) : ℕ :=
  sInf {m : ℕ | ∃ Y : Fin n → LSet q ℓ, ∀ i : Fin L, distLR (c i) Y ≤ m}

theorem natRadLR_def {q n ℓ L : ℕ} (c : Fin L → Fin n → Fin q) :
    natRadLR (ℓ := ℓ) c =
      sInf {m : ℕ | ∃ Y : Fin n → LSet q ℓ, ∀ i : Fin L, distLR (c i) Y ≤ m} := rfl

/-- Relative `ℓ`-radius of an `L`-tuple of words in `[q]^n`. -/
noncomputable def radLR {q n ℓ L : ℕ} (c : Fin L → Fin n → Fin q) : ℝ :=
  (natRadLR (ℓ := ℓ) c : ℝ) / (n : ℝ)

theorem radLR_def {q n ℓ L : ℕ} (c : Fin L → Fin n → Fin q) :
    radLR (ℓ := ℓ) c = (natRadLR (ℓ := ℓ) c : ℝ) / (n : ℝ) := rfl

/-- Relative `ℓ`-radius of a code `C ⊆ [q]^n`. -/
noncomputable def radCodeLR {q n : ℕ} (C : Finset (Fin n → Fin q)) (ℓ : ℕ) : ℝ :=
  ((sInf {m : ℕ | ∃ Y : Fin n → LSet q ℓ, ∀ c ∈ C, distLR c Y ≤ m} : ℕ) : ℝ) / (n : ℝ)

theorem radCodeLR_def {q n : ℕ} (C : Finset (Fin n → Fin q)) (ℓ : ℕ) :
    radCodeLR C ℓ =
      ((sInf {m : ℕ | ∃ Y : Fin n → LSet q ℓ, ∀ c ∈ C, distLR c Y ≤ m} : ℕ) : ℝ) /
        (n : ℝ) := rfl

theorem distLR_le_length {q n ℓ : ℕ} (x : Fin n → Fin q) (Y : Fin n → LSet q ℓ) :
    distLR x Y ≤ n := by
  rw [distLR]
  simpa using Finset.card_filter_le (Finset.univ : Finset (Fin n)) (fun i ↦ x i ∉ (Y i).1)

theorem natRadH_le_length {q n L : ℕ} [NeZero q] (c : Fin L → Fin n → Fin q) :
    natRadH c ≤ n := by
  refine Nat.sInf_le ⟨fun _ ↦ ⟨0, NeZero.pos q⟩, fun i ↦ ?_⟩
  simpa using hammingDist_le_card_fintype (x := c i)

theorem exists_natRadH_center {q n L : ℕ} [NeZero q] (c : Fin L → Fin n → Fin q) :
    ∃ r : Fin n → Fin q, ∀ i : Fin L, hammingDist (c i) r ≤ natRadH c := by
  have hne : {m : ℕ | ∃ r : Fin n → Fin q, ∀ i : Fin L, hammingDist (c i) r ≤ m}.Nonempty :=
    ⟨n, fun _ ↦ ⟨0, NeZero.pos q⟩, fun i ↦ by
      simpa using hammingDist_le_card_fintype (x := c i)⟩
  exact Nat.sInf_mem hne

theorem natRadH_le_iff {q n L : ℕ} [NeZero q] {c : Fin L → Fin n → Fin q} {m : ℕ} :
    natRadH c ≤ m ↔ ∃ r : Fin n → Fin q, ∀ i : Fin L, hammingDist (c i) r ≤ m := by
  refine ⟨fun h ↦ ?_, fun h ↦ Nat.sInf_le h⟩
  obtain ⟨r, hr⟩ := exists_natRadH_center c
  exact ⟨r, fun i ↦ (hr i).trans h⟩

theorem radH_le_iff {q n L : ℕ} [NeZero q] (hn : 0 < n) {c : Fin L → Fin n → Fin q}
    {t : ℝ} (ht : 0 ≤ t) :
    radH c ≤ t ↔ ∃ r : Fin n → Fin q, ∀ i : Fin L, (hammingDist (c i) r : ℝ) / n ≤ t := by
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  refine ⟨fun h ↦ ?_, fun ⟨r, hr⟩ ↦ ?_⟩
  · obtain ⟨r, hr⟩ := exists_natRadH_center c
    exact ⟨r, fun i ↦ (div_le_div_of_nonneg_right (Nat.cast_le.mpr (hr i))
      (Nat.cast_nonneg n)).trans h⟩
  · rw [radH, div_le_iff₀ hnpos, mul_comm]
    have hnat : natRadH c ≤ ⌊(n : ℝ) * t⌋₊ := natRadH_le_iff.mpr
      ⟨r, fun i ↦ Nat.le_floor (by rw [mul_comm]; exact (div_le_iff₀ hnpos).mp (hr i))⟩
    exact (Nat.cast_le.mpr hnat).trans (Nat.floor_le (mul_nonneg (Nat.cast_nonneg n) ht))

theorem radH_nonneg {q n L : ℕ} (c : Fin L → Fin n → Fin q) : 0 ≤ radH c := by
  rw [radH]; positivity

theorem radH_le_one {q n L : ℕ} [NeZero q] (c : Fin L → Fin n → Fin q) : radH c ≤ 1 := by
  rw [radH]
  by_cases hn : n = 0
  · simp [hn]
  · exact (div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))).mpr
      (Nat.cast_le.mpr (natRadH_le_length c))

theorem exists_natRadLR_center {q n ℓ L : ℕ} (hℓq : ℓ ≤ q) (c : Fin L → Fin n → Fin q) :
    ∃ Y : Fin n → LSet q ℓ, ∀ i : Fin L, distLR (c i) Y ≤ natRadLR (ℓ := ℓ) c := by
  obtain ⟨A, hA⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin q)))
    (by simpa using hℓq)
  have hne : {m : ℕ | ∃ Y : Fin n → LSet q ℓ, ∀ i : Fin L, distLR (c i) Y ≤ m}.Nonempty :=
    ⟨n, fun _ ↦ ⟨A, hA.2⟩, fun i ↦ distLR_le_length _ _⟩
  exact Nat.sInf_mem hne

theorem natRadLR_le_iff {q n ℓ L : ℕ} (hℓq : ℓ ≤ q) {c : Fin L → Fin n → Fin q} {m : ℕ} :
    natRadLR (ℓ := ℓ) c ≤ m ↔
      ∃ Y : Fin n → LSet q ℓ, ∀ i : Fin L, distLR (c i) Y ≤ m := by
  refine ⟨fun h ↦ ?_, fun h ↦ Nat.sInf_le h⟩
  obtain ⟨Y, hY⟩ := exists_natRadLR_center hℓq c
  exact ⟨Y, fun i ↦ (hY i).trans h⟩

theorem natRadLR_le_length {q n ℓ L : ℕ} (hℓq : ℓ ≤ q) (c : Fin L → Fin n → Fin q) :
    natRadLR (ℓ := ℓ) c ≤ n := by
  obtain ⟨A, hA⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin q)))
    (by simpa using hℓq)
  exact (natRadLR_le_iff hℓq).mpr ⟨fun _ ↦ ⟨A, hA.2⟩, fun i ↦ distLR_le_length _ _⟩

theorem radLR_le_iff {q n ℓ L : ℕ} (hℓq : ℓ ≤ q) (hn : 0 < n) {c : Fin L → Fin n → Fin q}
    {t : ℝ} (ht : 0 ≤ t) :
    radLR (ℓ := ℓ) c ≤ t ↔
      ∃ Y : Fin n → LSet q ℓ, ∀ i : Fin L, (distLR (c i) Y : ℝ) / n ≤ t := by
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  refine ⟨fun h ↦ ?_, fun ⟨Y, hY⟩ ↦ ?_⟩
  · obtain ⟨Y, hY⟩ := exists_natRadLR_center hℓq c
    exact ⟨Y, fun i ↦ (div_le_div_of_nonneg_right (Nat.cast_le.mpr (hY i))
      (Nat.cast_nonneg n)).trans h⟩
  · rw [radLR, div_le_iff₀ hnpos, mul_comm]
    have hnat : natRadLR (ℓ := ℓ) c ≤ ⌊(n : ℝ) * t⌋₊ := (natRadLR_le_iff hℓq).mpr
      ⟨Y, fun i ↦ Nat.le_floor (by rw [mul_comm]; exact (div_le_iff₀ hnpos).mp (hY i))⟩
    exact (Nat.cast_le.mpr hnat).trans (Nat.floor_le (mul_nonneg (Nat.cast_nonneg n) ht))

theorem radLR_nonneg {q n ℓ L : ℕ} (c : Fin L → Fin n → Fin q) : 0 ≤ radLR (ℓ := ℓ) c := by
  rw [radLR]; positivity

theorem radLR_le_one {q n ℓ L : ℕ} (hℓq : ℓ ≤ q) (c : Fin L → Fin n → Fin q) :
    radLR (ℓ := ℓ) c ≤ 1 := by
  rw [radLR]
  by_cases hn : n = 0
  · simp [hn]
  · exact (div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))).mpr
      (Nat.cast_le.mpr (natRadLR_le_length hℓq c))

theorem exists_radCodeH_center {q n : ℕ} [NeZero q] (C : Finset (Fin n → Fin q)) :
    ∃ r : Fin n → Fin q, ∀ c ∈ C, (hammingDist c r : ℝ) / n ≤ radCodeH C := by
  have hne : {m : ℕ | ∃ r : Fin n → Fin q, ∀ c ∈ C, hammingDist c r ≤ m}.Nonempty :=
    ⟨n, fun _ ↦ ⟨0, NeZero.pos q⟩, fun c _ ↦ by
      simpa using hammingDist_le_card_fintype (x := c)⟩
  obtain ⟨r, hr⟩ := Nat.sInf_mem hne
  refine ⟨r, fun c hc ↦ ?_⟩
  rw [radCodeH]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (hr c hc)) (Nat.cast_nonneg n)

theorem radCodeH_le_of_center {q n : ℕ} (hn : 0 < n) {C : Finset (Fin n → Fin q)}
    {t : ℝ} (ht : 0 ≤ t) (r : Fin n → Fin q)
    (hr : ∀ c ∈ C, (hammingDist c r : ℝ) / n ≤ t) :
    radCodeH C ≤ t := by
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [radCodeH, div_le_iff₀ hnpos, mul_comm]
  have hs : sInf {k : ℕ | ∃ r : Fin n → Fin q, ∀ c ∈ C, hammingDist c r ≤ k} ≤ ⌊(n : ℝ) * t⌋₊ :=
    Nat.sInf_le ⟨r, fun c hc ↦
      Nat.le_floor (by rw [mul_comm]; exact (div_le_iff₀ hnpos).mp (hr c hc))⟩
  exact (Nat.cast_le.mpr hs).trans (Nat.floor_le (mul_nonneg (Nat.cast_nonneg n) ht))

theorem radCodeH_nonneg {q n : ℕ} (C : Finset (Fin n → Fin q)) : 0 ≤ radCodeH C := by
  rw [radCodeH]; positivity

theorem radCodeH_subset {q n : ℕ} [NeZero q] {C₁ C₂ : Finset (Fin n → Fin q)} (hsub : C₁ ⊆ C₂) :
    radCodeH C₁ ≤ radCodeH C₂ := by
  have hne : {m : ℕ | ∃ r : Fin n → Fin q, ∀ c ∈ C₂, hammingDist c r ≤ m}.Nonempty :=
    ⟨n, fun _ ↦ ⟨0, NeZero.pos q⟩, fun c _ ↦ by
      simpa using hammingDist_le_card_fintype (x := c)⟩
  obtain ⟨r, hr⟩ := Nat.sInf_mem hne
  rw [radCodeH, radCodeH]
  exact div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (Nat.sInf_le ⟨r, fun c hc ↦ hr c (hsub hc)⟩)) (Nat.cast_nonneg n)

theorem exists_radCodeLR_center {q n ℓ : ℕ} (hℓq : ℓ ≤ q) (C : Finset (Fin n → Fin q)) :
    ∃ Y : Fin n → LSet q ℓ, ∀ c ∈ C, (distLR c Y : ℝ) / n ≤ radCodeLR C ℓ := by
  obtain ⟨A, hA⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin q)))
    (by simpa using hℓq)
  have hne : {m : ℕ | ∃ Y : Fin n → LSet q ℓ, ∀ c ∈ C, distLR c Y ≤ m}.Nonempty :=
    ⟨n, fun _ ↦ ⟨A, hA.2⟩, fun c _ ↦ distLR_le_length _ _⟩
  obtain ⟨Y, hY⟩ := Nat.sInf_mem hne
  refine ⟨Y, fun c hc ↦ ?_⟩
  rw [radCodeLR]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (hY c hc)) (Nat.cast_nonneg n)

theorem radCodeLR_le_of_center {q n ℓ : ℕ} (hn : 0 < n) {C : Finset (Fin n → Fin q)}
    {t : ℝ} (ht : 0 ≤ t) (Y : Fin n → LSet q ℓ)
    (hY : ∀ c ∈ C, (distLR c Y : ℝ) / n ≤ t) :
    radCodeLR C ℓ ≤ t := by
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [radCodeLR, div_le_iff₀ hnpos, mul_comm]
  have hs : sInf {k : ℕ | ∃ Y : Fin n → LSet q ℓ, ∀ c ∈ C, distLR c Y ≤ k} ≤ ⌊(n : ℝ) * t⌋₊ :=
    Nat.sInf_le ⟨Y, fun c hc ↦
      Nat.le_floor (by rw [mul_comm]; exact (div_le_iff₀ hnpos).mp (hY c hc))⟩
  exact (Nat.cast_le.mpr hs).trans (Nat.floor_le (mul_nonneg (Nat.cast_nonneg n) ht))

theorem radCodeLR_nonneg {q n ℓ : ℕ} (C : Finset (Fin n → Fin q)) : 0 ≤ radCodeLR C ℓ := by
  rw [radCodeLR]; positivity

theorem radCodeLR_subset {q n ℓ : ℕ} (hℓq : ℓ ≤ q) {C₁ C₂ : Finset (Fin n → Fin q)}
    (hsub : C₁ ⊆ C₂) :
    radCodeLR C₁ ℓ ≤ radCodeLR C₂ ℓ := by
  obtain ⟨A, hA⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin q)))
    (by simpa using hℓq)
  have hne : {m : ℕ | ∃ Y : Fin n → LSet q ℓ, ∀ c ∈ C₂, distLR c Y ≤ m}.Nonempty :=
    ⟨n, fun _ ↦ ⟨A, hA.2⟩, fun c _ ↦ distLR_le_length _ _⟩
  obtain ⟨Y, hY⟩ := Nat.sInf_mem hne
  rw [radCodeLR, radCodeLR]
  exact div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (Nat.sInf_le ⟨Y, fun c hc ↦ hY c (hsub hc)⟩)) (Nat.cast_nonneg n)

/-- Chebyshev-radius equivalence for list-decodability (`prelims.tex`):
when `0 < n` and `0 ≤ p`, `C` is `(p, L)`-list-decodable iff every injective `L`-tuple in `C` has
`p < radH c`. -/
theorem isListDecodable_iff_lt_radH {q n L : ℕ} [NeZero q] (hn : 0 < n) {C : Finset (Fin n → Fin q)}
    {p : ℝ} (hp : 0 ≤ p) :
    IsListDecodable C p L ↔
      ∀ c : Fin L → Fin n → Fin q, Function.Injective c → (∀ i, c i ∈ C) → p < radH c := by
  classical
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  refine ⟨fun hLD c hc_inj hc_mem ↦ ?_, fun hrad y ↦ ?_⟩
  · by_contra! hle
    obtain ⟨r, hr⟩ := (radH_le_iff hn hp).mp hle
    have hsub : Finset.univ.image c ⊆ C ∩ TauCeti.hammingBall r ⌊(n : ℝ) * p⌋₊ := by
      intro w hw
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hw
      refine Finset.mem_inter.mpr ⟨hc_mem i, TauCeti.mem_hammingBall.mpr ?_⟩
      rw [hammingDist_comm]
      exact Nat.le_floor (by rw [mul_comm]; exact (div_le_iff₀ hnpos).mp (hr i))
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective Finset.univ hc_inj, Finset.card_fin] at hcard
    exact (hcard.trans_lt (hLD r)).false
  · by_contra! hge
    let S := C ∩ TauCeti.hammingBall y ⌊(n : ℝ) * p⌋₊
    obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq hge
    let e := T.equivFin
    let c : Fin L → Fin n → Fin q := fun i ↦ (e.symm (Fin.cast hTcard.symm i)).1
    have hc_inj : Function.Injective c := by
      intro i j hij
      exact Fin.cast_injective hTcard.symm (e.symm.injective (Subtype.ext hij))
    have hc_mem : ∀ i, c i ∈ C := fun i ↦ by
      let w : T := e.symm (Fin.cast hTcard.symm i)
      exact (Finset.mem_inter.mp (hTS w.2)).1
    have hdist : ∀ i, (hammingDist (c i) y : ℝ) / n ≤ p := fun i ↦ by
      let w : T := e.symm (Fin.cast hTcard.symm i)
      have hball := TauCeti.mem_hammingBall.mp (Finset.mem_inter.mp (hTS w.2)).2
      rw [hammingDist_comm] at hball
      exact (div_le_iff₀ hnpos).mpr ((Nat.cast_le.mpr hball).trans
        ((Nat.floor_le (mul_nonneg (Nat.cast_nonneg n) hp)).trans_eq (mul_comm _ _)))
    have hle : radH c ≤ p := (radH_le_iff hn hp).mpr ⟨y, hdist⟩
    exact (lt_of_lt_of_le (hrad c hc_inj hc_mem) hle).false

/-- Chebyshev `ℓ`-radius equivalence for list-recoverability (`prelims.tex`, Section 2.2):
when `0 < n`, `ℓ ≤ q`, and `0 ≤ p`, `C` is `(p, ℓ, L)`-list-recoverable iff every injective
`L`-tuple in `C` has `p < radLR c`. -/
theorem isListRecoverable_iff_lt_radLR {q n ℓ L : ℕ} (hℓq : ℓ ≤ q) (hn : 0 < n)
    {C : Finset (Fin n → Fin q)} {p : ℝ} (hp : 0 ≤ p) :
    IsListRecoverable C p ℓ L ↔
      ∀ c : Fin L → Fin n → Fin q,
        Function.Injective c → (∀ i, c i ∈ C) → p < radLR (ℓ := ℓ) c := by
  classical
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  refine ⟨fun hLR c hc_inj hc_mem ↦ ?_, fun hrad Y ↦ ?_⟩
  · by_contra! hle
    obtain ⟨Y, hY⟩ := (radLR_le_iff hℓq hn hp).mp hle
    have hsub : Finset.univ.image c ⊆ C ∩ listRecBall Y ⌊(n : ℝ) * p⌋₊ := by
      intro w hw
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hw
      refine Finset.mem_inter.mpr ⟨hc_mem i, mem_listRecBall.mpr ?_⟩
      exact Nat.le_floor (by rw [mul_comm]; exact (div_le_iff₀ hnpos).mp (hY i))
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective Finset.univ hc_inj, Finset.card_fin] at hcard
    exact (hcard.trans_lt (hLR Y)).false
  · by_contra! hge
    let S := C ∩ listRecBall Y ⌊(n : ℝ) * p⌋₊
    obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq hge
    let e := T.equivFin
    let c : Fin L → Fin n → Fin q := fun i ↦ (e.symm (Fin.cast hTcard.symm i)).1
    have hc_inj : Function.Injective c := by
      intro i j hij
      exact Fin.cast_injective hTcard.symm (e.symm.injective (Subtype.ext hij))
    have hc_mem : ∀ i, c i ∈ C := fun i ↦ by
      let w : T := e.symm (Fin.cast hTcard.symm i)
      exact (Finset.mem_inter.mp (hTS w.2)).1
    have hdist : ∀ i, (distLR (c i) Y : ℝ) / n ≤ p := fun i ↦ by
      let w : T := e.symm (Fin.cast hTcard.symm i)
      have hball := mem_listRecBall.mp (Finset.mem_inter.mp (hTS w.2)).2
      exact (div_le_iff₀ hnpos).mpr ((Nat.cast_le.mpr hball).trans
        ((Nat.floor_le (mul_nonneg (Nat.cast_nonneg n) hp)).trans_eq (mul_comm _ _)))
    have hle : radLR (ℓ := ℓ) c ≤ p := (radLR_le_iff hℓq hn hp).mpr ⟨Y, hdist⟩
    exact (lt_of_lt_of_le (hrad c hc_inj hc_mem) hle).false

end CodeDefs

/-! ### 2. Pluralities, Zero-Rate Thresholds, Distributions, and Types -/

section PluralityAndDistributions

/-- Top-1 plurality of an `L`-tuple `x : Fin L → Fin q`: maximum count of any single symbol. -/
noncomputable def plur {q L : ℕ} (x : Fin L → Fin q) : ℕ :=
  Finset.univ.sup fun a : Fin q ↦ (Finset.univ.filter fun i : Fin L ↦ x i = a).card

theorem plur_def {q L : ℕ} (x : Fin L → Fin q) :
    plur x = Finset.univ.sup fun a : Fin q ↦ (Finset.univ.filter fun i : Fin L ↦ x i = a).card :=
  rfl

/-- Top-`ℓ` plurality of an `L`-tuple `x : Fin L → Fin q`: maximum count of indices landing in an
`ℓ`-subset `A : LSet q ℓ` (`prelims.tex`). -/
noncomputable def plurL {q L : ℕ} (ℓ : ℕ) (x : Fin L → Fin q) : ℕ :=
  Finset.univ.sup fun A : LSet q ℓ ↦ (Finset.univ.filter fun i : Fin L ↦ x i ∈ A.1).card

theorem plurL_def {q L : ℕ} (ℓ : ℕ) (x : Fin L → Fin q) :
    plurL ℓ x =
      Finset.univ.sup fun A : LSet q ℓ ↦ (Finset.univ.filter fun i : Fin L ↦ x i ∈ A.1).card :=
  rfl

theorem plur_le {q L : ℕ} (x : Fin L → Fin q) : plur x ≤ L := by
  refine Finset.sup_le fun a _ ↦ ?_
  simpa using Finset.card_filter_le (Finset.univ : Finset (Fin L)) (fun i ↦ x i = a)

theorem plurL_le {q L ℓ : ℕ} (x : Fin L → Fin q) : plurL ℓ x ≤ L := by
  refine Finset.sup_le fun A _ ↦ ?_
  simpa using Finset.card_filter_le (Finset.univ : Finset (Fin L)) (fun i ↦ x i ∈ A.1)

/-- Uniform probability distribution on `Fin k`. -/
noncomputable def uniformDist (k : ℕ) : Fin k → ℝ :=
  fun _ ↦ (k : ℝ)⁻¹

theorem uniformDist_def (k : ℕ) : uniformDist k = fun _ ↦ (k : ℝ)⁻¹ := rfl

@[simp, grind =]
theorem uniformDist_apply (k : ℕ) (i : Fin k) : uniformDist k i = (k : ℝ)⁻¹ := rfl

theorem isProbDist_uniformDist {k : ℕ} (hk : 0 < k) :
    ProbabilityTheory.IsProbDist (uniformDist k) := by
  rw [ProbabilityTheory.isProbDist_iff]
  refine ⟨fun _ ↦ by dsimp [uniformDist]; positivity, ?_⟩
  simp [uniformDist, Nat.cast_ne_zero.mpr hk.ne']

theorem uniformDist_mem_stdSimplex {k : ℕ} (hk : 0 < k) :
    uniformDist k ∈ Optimization.piStdSimplex (Fin k) :=
  isProbDist_uniformDist hk

/-- List-decoding zero-rate threshold `p_*(q, L)`. -/
noncomputable def pStarLD (q L : ℕ) : ℝ :=
  1 - (L : ℝ)⁻¹ * (q : ℝ)⁻¹ ^ L * ∑ x : Fin L → Fin q, (plur x : ℝ)

theorem pStarLD_def (q L : ℕ) :
    pStarLD q L = 1 - (L : ℝ)⁻¹ * (q : ℝ)⁻¹ ^ L * ∑ x : Fin L → Fin q, (plur x : ℝ) := rfl

/-- List-recovery zero-rate threshold `p_*(q, ℓ, L)`. -/
noncomputable def pStarLR (q ℓ L : ℕ) : ℝ :=
  1 - (L : ℝ)⁻¹ * (q : ℝ)⁻¹ ^ L * ∑ x : Fin L → Fin q, (plurL ℓ x : ℝ)

theorem pStarLR_def (q ℓ L : ℕ) :
    pStarLR q ℓ L =
      1 - (L : ℝ)⁻¹ * (q : ℝ)⁻¹ ^ L * ∑ x : Fin L → Fin q, (plurL ℓ x : ℝ) := rfl

/-- Two-level extremal distribution `P_{q,p}` placing mass `p` on the last symbol and
`(1 - p)/(q - 1)` on the first `q - 1` symbols (`list-dec-function-props.tex`). -/
noncomputable def Pqp (q : ℕ) (p : ℝ) : Fin q → ℝ :=
  fun i ↦ if i.1 + 1 = q then p else (1 - p) / ((q : ℝ) - 1)

theorem Pqp_def (q : ℕ) (p : ℝ) :
    Pqp q p = fun i ↦ if i.1 + 1 = q then p else (1 - p) / ((q : ℝ) - 1) := rfl

theorem Pqp_apply (q : ℕ) (p : ℝ) (i : Fin q) :
    Pqp q p i = if i.1 + 1 = q then p else (1 - p) / ((q : ℝ) - 1) := rfl

theorem isProbDist_Pqp {q : ℕ} (hq : 2 ≤ q) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ProbabilityTheory.IsProbDist (Pqp q p) := by
  have hq1 : (0 : ℝ) < (q : ℝ) - 1 := by
    have : (2 : ℝ) ≤ q := Nat.cast_le.mpr hq
    linarith
  rw [ProbabilityTheory.isProbDist_iff]
  refine ⟨fun i ↦ ?_, ?_⟩
  · dsimp only [Pqp]
    split_ifs
    · exact hp0
    · exact div_nonneg (sub_nonneg.mpr hp1) hq1.le
  · let qLast : Fin q := ⟨q - 1, by omega⟩
    have hsplit := Finset.add_sum_erase (Finset.univ : Finset (Fin q)) (Pqp q p)
      (Finset.mem_univ qLast)
    rw [← hsplit]
    have hlast : Pqp q p qLast = p := by
      simp [Pqp, qLast, Nat.sub_add_cancel (by omega : 1 ≤ q)]
    have hrest : ∀ i ∈ Finset.univ.erase qLast, Pqp q p i = (1 - p) / ((q : ℝ) - 1) := by
      intro i hi
      have hne : i ≠ qLast := (Finset.mem_erase.mp hi).1
      have hif : ¬ (i.1 + 1 = q) := fun heq ↦ hne (Fin.ext (by
        change i.1 = q - 1; omega))
      simp [Pqp, hif]
    rw [hlast, Finset.sum_congr rfl hrest, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ qLast), Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one, mul_div_cancel₀ _ hq1.ne']
    ring

/-- Two-level extremal distribution `P_{q,\ell,p}` placing mass `(1 - p)/(q - \ell)` on the first
`q - \ell` symbols and `p / \ell` on the last `\ell` symbols. -/
noncomputable def Pqlp (q ℓ : ℕ) (p : ℝ) : Fin q → ℝ :=
  fun i ↦ if i.1 < q - ℓ then (1 - p) / ((q : ℝ) - (ℓ : ℝ)) else p / (ℓ : ℝ)

theorem Pqlp_def (q ℓ : ℕ) (p : ℝ) :
    Pqlp q ℓ p = fun i ↦ if i.1 < q - ℓ then (1 - p) / ((q : ℝ) - (ℓ : ℝ)) else p / (ℓ : ℝ) := rfl

theorem Pqlp_apply (q ℓ : ℕ) (p : ℝ) (i : Fin q) :
    Pqlp q ℓ p i = if i.1 < q - ℓ then (1 - p) / ((q : ℝ) - (ℓ : ℝ)) else p / (ℓ : ℝ) := rfl

theorem isProbDist_Pqlp {q ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hℓq : ℓ < q) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ProbabilityTheory.IsProbDist (Pqlp q ℓ p) := by
  have hℓpos : (0 : ℝ) < ℓ := Nat.cast_pos.mpr hℓ
  have hqℓpos : (0 : ℝ) < (q : ℝ) - ℓ := by
    have : (ℓ : ℝ) < q := Nat.cast_lt.mpr hℓq
    linarith
  rw [ProbabilityTheory.isProbDist_iff]
  refine ⟨fun i ↦ ?_, ?_⟩
  · dsimp only [Pqlp]
    split_ifs
    · exact div_nonneg (sub_nonneg.mpr hp1) hqℓpos.le
    · exact div_nonneg hp0 hℓpos.le
  · rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin q))
      (fun i ↦ i.1 < q - ℓ)]
    have hs1 : (Finset.univ.filter fun i : Fin q ↦ i.1 < q - ℓ).card = q - ℓ := by
      have hbi : Finset.univ.filter (fun i : Fin q ↦ i.1 < q - ℓ) =
          (Finset.range (q - ℓ)).attach.map
            ⟨fun k ↦ ⟨k.1, Nat.lt_of_lt_of_le (Finset.mem_range.mp k.2) (Nat.sub_le q ℓ)⟩,
              fun a b hab ↦ Subtype.ext (congrArg Fin.val hab)⟩ := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          Finset.mem_attach, Subtype.exists, Finset.mem_range]
        exact ⟨fun h ↦ ⟨i.1, h, Fin.ext rfl⟩, fun ⟨k, hk, hki⟩ ↦ by cases hki; exact hk⟩
      rw [hbi, Finset.card_map, Finset.card_attach, Finset.card_range]
    have hs2 : (Finset.univ.filter fun i : Fin q ↦ ¬ i.1 < q - ℓ).card = ℓ := by
      have htot := (Finset.univ : Finset (Fin q)).card_filter_add_card_filter_not
        (fun i ↦ i.1 < q - ℓ)
      rw [hs1, Finset.card_univ, Fintype.card_fin] at htot
      omega
    have hsum1 : ∑ i ∈ Finset.univ.filter (fun i : Fin q ↦ i.1 < q - ℓ), Pqlp q ℓ p i =
        1 - p := by
      have hcongr : ∑ i ∈ Finset.univ.filter (fun i : Fin q ↦ i.1 < q - ℓ), Pqlp q ℓ p i =
          ∑ _i ∈ Finset.univ.filter (fun i : Fin q ↦ i.1 < q - ℓ),
            (1 - p) / ((q : ℝ) - (ℓ : ℝ)) := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        dsimp only [Pqlp]
        split_ifs with hlt
        · rfl
        · exact absurd (Finset.mem_filter.mp hi).2 hlt
      rw [hcongr, Finset.sum_const, hs1, nsmul_eq_mul, Nat.cast_sub hℓq.le,
        mul_div_cancel₀ _ hqℓpos.ne']
    have hsum2 : ∑ i ∈ Finset.univ.filter (fun i : Fin q ↦ ¬ i.1 < q - ℓ), Pqlp q ℓ p i =
        p := by
      have hcongr : ∑ i ∈ Finset.univ.filter (fun i : Fin q ↦ ¬ i.1 < q - ℓ), Pqlp q ℓ p i =
          ∑ _i ∈ Finset.univ.filter (fun i : Fin q ↦ ¬ i.1 < q - ℓ), p / (ℓ : ℝ) := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        dsimp only [Pqlp]
        split_ifs with hlt
        · exact absurd hlt (Finset.mem_filter.mp hi).2
        · rfl
      rw [hcongr, Finset.sum_const, hs2, nsmul_eq_mul, mul_div_cancel₀ _ hℓpos.ne']
    rw [hsum1, hsum2]
    ring

/-- Weight-dependent plurality `max_ω(x) = max_{a ∈ [q]} ∑_{x_i = a} ω(i)`. -/
noncomputable def maxOmega {q L : ℕ} (ω : Fin L → ℝ) (x : Fin L → Fin q) : ℝ :=
  if hq : 0 < q then
    Finset.univ.sup' ⟨⟨0, hq⟩, Finset.mem_univ _⟩
      fun a : Fin q ↦ ∑ i : Fin L, if x i = a then ω i else 0
  else 0

theorem maxOmega_def {q L : ℕ} (ω : Fin L → ℝ) (x : Fin L → Fin q) :
    maxOmega ω x =
      if hq : 0 < q then
        Finset.univ.sup' ⟨⟨0, hq⟩, Finset.mem_univ _⟩
          fun a : Fin q ↦ ∑ i : Fin L, if x i = a then ω i else 0
      else 0 := rfl

/-- Weight-dependent `ℓ`-plurality `max_{ω,ℓ}(x) = max_{|A|=ℓ} ∑_{x_i ∈ A} ω(i)`. -/
noncomputable def maxOmegaLR {q L : ℕ} (ℓ : ℕ) (ω : Fin L → ℝ) (x : Fin L → Fin q) : ℝ :=
  if hℓq : ℓ ≤ q then
    let _ : Nonempty (LSet q ℓ) := by
      obtain ⟨A, hA⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin q)))
        (by simpa using hℓq)
      exact ⟨⟨A, hA.2⟩⟩
    Finset.univ.sup' Finset.univ_nonempty
      fun A : LSet q ℓ ↦ ∑ i : Fin L, if x i ∈ A.1 then ω i else 0
  else 0

theorem maxOmegaLR_def {q L : ℕ} (ℓ : ℕ) (ω : Fin L → ℝ) (x : Fin L → Fin q) :
    maxOmegaLR ℓ ω x =
      if hℓq : ℓ ≤ q then
        let _ : Nonempty (LSet q ℓ) := by
          obtain ⟨A, hA⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin q)))
            (by simpa using hℓq)
          exact ⟨⟨A, hA.2⟩⟩
        Finset.univ.sup' Finset.univ_nonempty
          fun A : LSet q ℓ ↦ ∑ i : Fin L, if x i ∈ A.1 then ω i else 0
      else 0 := rfl

/-- Expected weighted average list-decoding radius `f(P, ω)` (`list-dec-function-props.tex`). -/
noncomputable def fLD {q L : ℕ} (P : Fin q → ℝ) (ω : Fin L → ℝ) : ℝ :=
  1 - ∑ x : Fin L → Fin q, (∏ i : Fin L, P (x i)) * maxOmega ω x

theorem fLD_def {q L : ℕ} (P : Fin q → ℝ) (ω : Fin L → ℝ) :
    fLD P ω = 1 - ∑ x : Fin L → Fin q, (∏ i : Fin L, P (x i)) * maxOmega ω x := rfl

/-- Expected weighted average list-recovery radius `f_ℓ(P, ω)`
(`list-rec-function-property.tex`). -/
noncomputable def fLR {q L : ℕ} (ℓ : ℕ) (P : Fin q → ℝ) (ω : Fin L → ℝ) : ℝ :=
  1 - ∑ x : Fin L → Fin q, (∏ i : Fin L, P (x i)) * maxOmegaLR ℓ ω x

theorem fLR_def {q L : ℕ} (ℓ : ℕ) (P : Fin q → ℝ) (ω : Fin L → ℝ) :
    fLR ℓ P ω = 1 - ∑ x : Fin L → Fin q, (∏ i : Fin L, P (x i)) * maxOmegaLR ℓ ω x := rfl

/-- Joint empirical type `typ_u(c_1, ..., c_L)` (`prelims.tex`). -/
noncomputable def tupleType {q n L : ℕ} (c : Fin L → Fin n → Fin q) (u : Fin L → Fin q) : ℝ :=
  (n : ℝ)⁻¹ * ((Finset.univ.filter fun j : Fin n ↦ (fun i ↦ c i j) = u).card : ℝ)

theorem tupleType_def {q n L : ℕ} (c : Fin L → Fin n → Fin q) (u : Fin L → Fin q) :
    tupleType c u =
      (n : ℝ)⁻¹ * ((Finset.univ.filter fun j : Fin n ↦ (fun i ↦ c i j) = u).card : ℝ) :=
  rfl

theorem pStarLD_pos {q L : ℕ} (hq : 3 ≤ q) (hL : 2 ≤ L) : 0 < pStarLD q L := by
  have hqpos : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr (by omega)
  let x₀ : Fin L → Fin q := fun i ↦ if i.1 = 0 then ⟨0, by omega⟩ else ⟨1, by omega⟩
  have hplur_lt : plur x₀ < L := by
    rw [plur, Finset.sup_lt_iff (by omega : 0 < L)]
    intro a _
    have hsub : Finset.univ.filter (fun i : Fin L ↦ x₀ i = a) ⊂ Finset.univ := by
      rw [Finset.ssubset_iff_of_subset (Finset.subset_univ _)]
      by_cases ha : a = ⟨0, by omega⟩
      · refine ⟨⟨1, by omega⟩, Finset.mem_univ _, ?_⟩
        simp [x₀, ha, Fin.ext_iff]
      · refine ⟨⟨0, by omega⟩, Finset.mem_univ _, ?_⟩
        simp [x₀, Ne.symm ha]
    simpa using Finset.card_lt_card hsub
  have hsum_lt : ∑ x : Fin L → Fin q, (plur x : ℝ) < ∑ _x : Fin L → Fin q, (L : ℝ) :=
    Finset.sum_lt_sum (fun x _ ↦ Nat.cast_le.mpr (plur_le x))
      ⟨x₀, Finset.mem_univ x₀, Nat.cast_lt.mpr hplur_lt⟩
  have hsum_univ : ∑ _x : Fin L → Fin q, (L : ℝ) = (q : ℝ) ^ L * (L : ℝ) := by
    simp [Finset.sum_const, nsmul_eq_mul]
  rw [hsum_univ] at hsum_lt
  rw [pStarLD, sub_pos]
  calc (L : ℝ)⁻¹ * (q : ℝ)⁻¹ ^ L * ∑ x : Fin L → Fin q, (plur x : ℝ)
      < (L : ℝ)⁻¹ * (q : ℝ)⁻¹ ^ L * ((q : ℝ) ^ L * (L : ℝ)) := by
        refine mul_lt_mul_of_pos_left hsum_lt (by positivity)
    _ = 1 := by
        rw [inv_pow]
        field_simp [hqpos.ne', hLpos.ne']

theorem pStarLR_pos {q ℓ L : ℕ} (hℓ : 1 ≤ ℓ) (hℓq : ℓ < q) (hL : ℓ < L) :
    0 < pStarLR q ℓ L := by
  have hqpos : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr (by omega)
  let x₀ : Fin L → Fin q := fun i ↦ if hi : i.1 < ℓ + 1 then ⟨i.1, by omega⟩ else ⟨0, by omega⟩
  have hplur_lt : plurL ℓ x₀ < L := by
    rw [plurL, Finset.sup_lt_iff (by omega : 0 < L)]
    intro A _
    have hex : ∃ k : Fin (ℓ + 1), ⟨k.1, by omega⟩ ∉ A.1 := by
      by_contra! hall
      let S : Finset (Fin q) := Finset.univ.image fun k : Fin (ℓ + 1) ↦ ⟨k.1, by omega⟩
      have hSA : S ⊆ A.1 := by
        intro a ha
        obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp ha
        exact hall k
      have hinj : Function.Injective (fun k : Fin (ℓ + 1) ↦ (⟨k.1, by omega⟩ : Fin q)) := by
        intro a b hab
        exact Fin.ext (Fin.mk.inj hab)
      have hcardS : S.card = ℓ + 1 := by
        rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
      have := (hcardS ▸ Finset.card_le_card hSA).trans_eq A.2
      omega
    obtain ⟨k, hk⟩ := hex
    have hsub : Finset.univ.filter (fun i : Fin L ↦ x₀ i ∈ A.1) ⊂ Finset.univ := by
      rw [Finset.ssubset_iff_of_subset (Finset.subset_univ _)]
      refine ⟨⟨k.1, by omega⟩, Finset.mem_univ _, ?_⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hx₀k : x₀ ⟨k.1, by omega⟩ = ⟨k.1, by omega⟩ := by
        dsimp only [x₀]
        split_ifs with h
        · rfl
        · exact absurd k.2 h
      rw [hx₀k]
      exact hk
    simpa using Finset.card_lt_card hsub
  have hsum_lt : ∑ x : Fin L → Fin q, (plurL ℓ x : ℝ) < ∑ _x : Fin L → Fin q, (L : ℝ) :=
    Finset.sum_lt_sum (fun x _ ↦ Nat.cast_le.mpr (plurL_le x))
      ⟨x₀, Finset.mem_univ x₀, Nat.cast_lt.mpr hplur_lt⟩
  have hsum_univ : ∑ _x : Fin L → Fin q, (L : ℝ) = (q : ℝ) ^ L * (L : ℝ) := by
    simp [Finset.sum_const, nsmul_eq_mul]
  rw [hsum_univ] at hsum_lt
  rw [pStarLR, sub_pos]
  calc (L : ℝ)⁻¹ * (q : ℝ)⁻¹ ^ L * ∑ x : Fin L → Fin q, (plurL ℓ x : ℝ)
      < (L : ℝ)⁻¹ * (q : ℝ)⁻¹ ^ L * ((q : ℝ) ^ L * (L : ℝ)) := by
        refine mul_lt_mul_of_pos_left hsum_lt (by positivity)
    _ = 1 := by
        rw [inv_pow]
        field_simp [hqpos.ne', hLpos.ne']

theorem pStarLD_le_one {q L : ℕ} : pStarLD q L ≤ 1 := by
  rw [pStarLD, sub_le_self_iff]
  exact mul_nonneg (mul_nonneg (by positivity) (by positivity))
    (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)

theorem pStarLR_le_one {q ℓ L : ℕ} : pStarLR q ℓ L ≤ 1 := by
  rw [pStarLR, sub_le_self_iff]
  exact mul_nonneg (mul_nonneg (by positivity) (by positivity))
    (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)

end PluralityAndDistributions

end Papers.arxiv_2309_01800
