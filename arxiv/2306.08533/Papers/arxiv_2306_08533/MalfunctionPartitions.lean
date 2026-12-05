module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hong-fu Chou, "Early-Stopped Technique for
   BCH Decoding Algorithm Under Tolerant Fault Probability", arXiv:2306.08533 (v1),
   https://arxiv.org/abs/2306.08533. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2306_08533/README.md.
-/

public import PaperLib.InformationTheory.ChannelCoding.BinarySymmetric
public import PaperLib.InformationTheory.Coding.BerlekampMassey.SyndromeDecoding

import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Undetected-Error Shell Decompositions and Supercode Malfunction Partitions

This module formalizes the Hamming-shell undetected-error decompositions, nested linear-code and
narrow-sense BCH supercode inclusions, and exact shell-subtraction identities for early-stopped
Berlekamp--Massey malfunction probabilities from Section 2.1 (`Heuristic 1` and `Heuristic 2`)
and Section 2.2 (Equations (1)--(2)) of Hong-fu Chou, *Early-Stopped Technique for BCH Decoding
Algorithm Under Tolerant Fault Probability* (`arXiv:2306.08533v1`), under standard Lean axioms.

## Main declarations

* `hammingDist_add_right_eq_hammingNorm`, `hammingDist_add_sub_eq`,
  `not_hammingDist_add_eq_hammingDist_err`: translation identity
  $d_{\mathrm{H}}(c + \xi, c) = \mathrm{wt}_{\mathrm{H}}(\xi)$, coset reduction, and
  counterexample to literal $d_{\mathrm{H}}(c + \xi, c) = d_{\mathrm{H}}(\xi, c)$.
* `undetectedShellEvent`, `undetectedShellProb`, `mem_undetectedShellEvent_zero_iff`,
  `disjoint_undetectedShellEvent`, `biUnion_undetectedShellEvent_eq`,
  `undetectedErrorProb_eq_sum_undetectedShellProb`: shell-`i` undetected error event and
  probability, `i = 0` identity $C \setminus \{0\}$, and Equation (2) shell decomposition.
* `sdiff_eq_empty_of_le`, `cyclicCodeOfGenPoly_supercode_le`, `narrowSenseBCHCode_supercode_le`:
  reversed-subcode vacuity versus supercode containment $\zeta \subseteq \zeta^{\delta_s}$.
* `codeDiffBallEvent`, `codeDiffShellEvent`, `codeDiffShellProb`, `codeDiffShellEvent_eq_sdiff`,
  `codeDiffShellProb_eq_sub`, `codeDiffBallProb_eq_sub_undetectedErrorProb`: supercode
  difference events/probabilities and Equation (1) shell and total-ball subtraction identities.
* `familyMalfunctionShellProb`, `familyMalfunctionShellProb_eq_sum_sub`,
  `familyMalfunctionShellProb_nonneg`, `narrowSenseBCH_familyMalfunctionShellProb_eq_sum_sub`:
  Equation (1) shell-indexed supercode family malfunction probability and subtraction identity.
* `codeDiffShellProb_pos_of_lt`, `exists_narrowSenseBCH_strict_supercode_fin_seven`,
  `exists_narrowSenseBCH_malfunction_partition_witness`: strict positivity and concrete
  `[Nontrivial]` BCH witnesses over $\mathrm{GF}(2^3)$ at length $n = 7$.

## Source correspondence

Formalizes `Heuristic 1`, `Heuristic 2`, Equation (1), and the shell decomposition in
Equation (2) of `esbm010821.tex` (`arXiv:2306.08533v1`),
Sections 2.1--2.2 (lines 105--120).

## Formalization Notes

* **Translation identity typo `$d(r, c) = d(\xi, c)$` in `Heuristic 2`** (`esbm010821.tex`,
  line 108): For $r = c + \xi$, line 108 prints $d(r, c) = d(\xi, c)$ instead of
  $d(r, c) = d(\xi, 0) = \mathrm{wt}(\xi)$ (`hammingDist_add_right_eq_hammingNorm`), refuted on
  `TauCeti.repetitionCode (ZMod 2) (Fin 3)` both at $\xi = 0$ and at $\xi = (1, 0, 0)$
  (`not_hammingDist_add_eq_hammingDist_err`). By linearity of $C$, distance
  $d_{\mathrm{H}}(c_{\mathrm{tx}} + \xi, c') = i$ to a wrong codeword $c' \ne c_{\mathrm{tx}}$
  reduces to $d_{\mathrm{H}}(\xi, c' - c_{\mathrm{tx}}) = i$
  (`exists_wrong_codeword_dist_iff_mem_undetectedShellEvent`).
* **Reversed BCH code inclusion `$\zeta^{v+\kappa} \subset \zeta$` in `Heuristic 1`**
  (`esbm010821.tex`, lines 107, 110, 113): Literal subcode containment $C_{\mathrm{sub}} \le C$
  forces $C_{\mathrm{sub}} \setminus C = \emptyset$ (`sdiff_eq_empty_of_le`). Relaxing the
  designed distance of a narrow-sense BCH code from $2t + 1$ to $\delta_s \le 2t + 1$ instead
  yields the supercode containment $\zeta \subseteq \zeta^{\delta_s}$
  (`narrowSenseBCHCode_supercode_le`), strictly inhabited over $\mathrm{GF}(2^3)$ at $n = 7$
  (`exists_narrowSenseBCH_strict_supercode_fin_seven`).
-/

public section

namespace Papers.arxiv_2306_08533

open scoped BigOperators
open Finset InformationTheory Polynomial TauCeti

/-! ### 1. Heuristic 2 Translation Identities, Coset Reduction, and Counterexample -/

/-- For any received word `r = c + ξ` over a finite-coordinate additive group, the Hamming
distance `hammingDist (c + ξ) c` equals the Hamming weight `hammingNorm ξ` of `ξ`. -/
theorem hammingDist_add_right_eq_hammingNorm {ι G : Type*} [Fintype ι] [AddGroup G]
    [DecidableEq G] (c ξ : ι → G) : hammingDist (c + ξ) c = hammingNorm ξ := by
  change (Finset.univ.filter fun j ↦ (c + ξ) j ≠ c j).card =
    (Finset.univ.filter fun j ↦ ξ j ≠ 0).card
  congr 1; ext j; simp

/-- Coset translation identity: `hammingDist (c_tx + ξ) c' = hammingDist ξ (c' - c_tx)`. -/
theorem hammingDist_add_sub_eq {ι G : Type*} [Fintype ι] [AddCommGroup G] [DecidableEq G]
    (c_tx ξ c' : ι → G) : hammingDist (c_tx + ξ) c' = hammingDist ξ (c' - c_tx) := by
  change (Finset.univ.filter fun j ↦ (c_tx + ξ) j ≠ c' j).card =
    (Finset.univ.filter fun j ↦ ξ j ≠ (c' - c_tx) j).card
  congr 1; ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.add_apply, Pi.sub_apply]
  constructor <;> intro h heq <;> apply h
  · rw [heq, add_sub_cancel]
  · rw [← heq, add_comm, add_sub_cancel_right]

/-- For every nonzero word `c ≠ 0`, `hammingDist (c + 0) c ≠ hammingDist 0 c`. -/
theorem hammingDist_add_zero_ne_hammingDist_zero_of_ne_zero {ι G : Type*} [Fintype ι]
    [AddGroup G] [DecidableEq G] {c : ι → G} (hc : c ≠ 0) :
    hammingDist (c + 0) c ≠ hammingDist 0 c := by
  rw [add_zero, hammingDist_self, hammingDist_zero_left]
  exact fun h ↦ hc (hammingNorm_eq_zero.mp h.symm)

/-- Concrete counterexample on `repetitionCode (ZMod 2) (Fin 3)` refuting the literal
`Heuristic 2` identity `hammingDist (c + ξ) c = hammingDist ξ c` both at `ξ = 0` (`0 ≠ 3`) and
at a single-bit error `ξ = ![1, 0, 0]` (`1 ≠ 2`). -/
theorem not_hammingDist_add_eq_hammingDist_err :
    ∃ (c ξ : Fin 3 → ZMod 2),
      c ∈ repetitionCode (ZMod 2) (Fin 3) ∧ c ≠ 0 ∧
      hammingDist (c + 0) c = 0 ∧ hammingDist 0 c = 3 ∧
      hammingNorm ξ = 1 ∧ hammingDist (c + ξ) c = 1 ∧ hammingDist ξ c = 2 ∧
      hammingDist (c + ξ) c ≠ hammingDist ξ c := by
  refine ⟨![1, 1, 1], ![1, 0, 0], ?_, fun h ↦ one_ne_zero (congrFun h 0),
    by decide, by decide, by decide, by decide, by decide, by decide⟩
  rw [mem_repetitionCode]
  exact ⟨1, by ext j; fin_cases j <;> rfl⟩

/-! ### 2. Code-Shell Undetected Error Events, Probabilities, and Equation (2) Decomposition -/

/-- The shell-`i` undetected error event
$\mathcal{E}_{\mathrm{ud}}^{(i)}(C) = \{x \in (\mathbb{Z}/2\mathbb{Z})^n :
\exists c \in C \setminus \{0\},\; d_{\mathrm{H}}(x, c) = i\}$ for a binary linear code `C`. -/
noncomputable def undetectedShellEvent {n : ℕ} (C : LinearCode (ZMod 2) (Fin n)) (i : ℕ) :
    Finset (Fin n → ZMod 2) := by
  classical exact Finset.univ.filter fun x ↦ ∃ c ∈ C, c ≠ 0 ∧ hammingDist x c = i

/-- Definitional expansion of `undetectedShellEvent`. -/
theorem undetectedShellEvent_def {n : ℕ} (C : LinearCode (ZMod 2) (Fin n)) (i : ℕ) :
    undetectedShellEvent C i = by
      classical exact Finset.univ.filter fun x ↦ ∃ c ∈ C, c ≠ 0 ∧ hammingDist x c = i := by
  rfl

/-- Membership characterization of `undetectedShellEvent C i`. -/
@[simp, grind =]
theorem mem_undetectedShellEvent_iff {n : ℕ} (C : LinearCode (ZMod 2) (Fin n)) (i : ℕ)
    (x : Fin n → ZMod 2) :
    x ∈ undetectedShellEvent C i ↔ ∃ c ∈ C, c ≠ 0 ∧ hammingDist x c = i := by
  rw [undetectedShellEvent_def]; simp

/-- The shell-`i` undetected error event of the trivial zero code `⊥` is empty. -/
@[simp, grind =]
theorem undetectedShellEvent_bot (n i : ℕ) :
    undetectedShellEvent (⊥ : LinearCode (ZMod 2) (Fin n)) i = ∅ := by
  ext x; simp

/-- Characterization of the radius-`0` undetected error shell: `x ∈ undetectedShellEvent C 0`
if and only if `x` is a nonzero codeword of `C`, explaining why `i = 0` (`s = 0`) appears in
Equations (1), (2), (4), and (5). -/
theorem mem_undetectedShellEvent_zero_iff {n : ℕ} (C : LinearCode (ZMod 2) (Fin n))
    (x : Fin n → ZMod 2) : x ∈ undetectedShellEvent C 0 ↔ x ∈ C ∧ x ≠ 0 := by
  rw [mem_undetectedShellEvent_iff]
  refine ⟨fun ⟨c, hc, hc0, hd⟩ ↦ hammingDist_eq_zero.mp hd ▸ ⟨hc, hc0⟩,
    fun ⟨hx, hx0⟩ ↦ ⟨x, hx, hx0, hammingDist_self x⟩⟩

/-- Coset invariance of shell undetected error events: for any transmitted codeword `c_tx ∈ C`,
`c_tx + ξ` lies at Hamming distance `i` from a distinct codeword `c' ∈ C` if and only if `ξ`
belongs to `undetectedShellEvent C i`. -/
theorem exists_wrong_codeword_dist_iff_mem_undetectedShellEvent {n : ℕ}
    (C : LinearCode (ZMod 2) (Fin n)) {c_tx : Fin n → ZMod 2} (hc_tx : c_tx ∈ C)
    (ξ : Fin n → ZMod 2) (i : ℕ) :
    (∃ c' ∈ C, c' ≠ c_tx ∧ hammingDist (c_tx + ξ) c' = i) ↔ ξ ∈ undetectedShellEvent C i := by
  rw [mem_undetectedShellEvent_iff]
  constructor
  · rintro ⟨c', hc', hne, hdist⟩
    refine ⟨c' - c_tx, C.sub_mem hc' hc_tx, sub_ne_zero.mpr hne, ?_⟩
    rwa [← hammingDist_add_sub_eq]
  · rintro ⟨c, hc, hc0, hdist⟩
    refine ⟨c_tx + c, C.add_mem hc_tx hc, fun h ↦ hc0 ?_, ?_⟩
    · have hsub : (c_tx + c) - c_tx = 0 := by rw [h, sub_self]
      simpa using hsub
    · rwa [hammingDist_add_sub_eq, add_sub_cancel_left]

/-- Monotonicity of `undetectedShellEvent` with respect to subcode inclusion `C₁ ≤ C₂`. -/
theorem undetectedShellEvent_mono {n : ℕ} {C₁ C₂ : LinearCode (ZMod 2) (Fin n)} (hC : C₁ ≤ C₂)
    (i : ℕ) : undetectedShellEvent C₁ i ⊆ undetectedShellEvent C₂ i := fun x hx ↦ by
  obtain ⟨c, hc, hc0, hdist⟩ := (mem_undetectedShellEvent_iff C₁ i x).mp hx
  exact (mem_undetectedShellEvent_iff C₂ i x).mpr ⟨c, hC hc, hc0, hdist⟩

/-- The shell-`i` undetected error probability
$P_{\mathrm{ud}}^{(i)}(C, \varepsilon) = \sum_{x \in \mathcal{E}_{\mathrm{ud}}^{(i)}(C)}
P_{\mathrm{BSC}}(n, \varepsilon; x)$ over $\mathrm{BSC}(\varepsilon)$. -/
noncomputable def undetectedShellProb {n : ℕ} (C : LinearCode (ZMod 2) (Fin n)) (i : ℕ)
    (ε : ℝ) : ℝ :=
  ∑ x ∈ undetectedShellEvent C i, bscWordProb n ε x

/-- Definitional expansion of `undetectedShellProb`. -/
theorem undetectedShellProb_def {n : ℕ} (C : LinearCode (ZMod 2) (Fin n)) (i : ℕ) (ε : ℝ) :
    undetectedShellProb C i ε = ∑ x ∈ undetectedShellEvent C i, bscWordProb n ε x := by
  rfl

/-- The shell-`i` undetected error probability of the zero code `⊥` vanishes identically. -/
@[simp, grind =]
theorem undetectedShellProb_bot (n i : ℕ) (ε : ℝ) :
    undetectedShellProb (⊥ : LinearCode (ZMod 2) (Fin n)) i ε = 0 := by
  simp [undetectedShellProb_def]

/-- Nonnegativity of `undetectedShellProb C i ε` when `0 ≤ ε ≤ 1`. -/
theorem undetectedShellProb_nonneg {n : ℕ} (C : LinearCode (ZMod 2) (Fin n)) (i : ℕ) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) : 0 ≤ undetectedShellProb C i ε := by
  rw [undetectedShellProb_def]
  exact Finset.sum_nonneg fun x _ ↦ bscWordProb_nonneg hε0 hε1 x

/-- Monotonicity of `undetectedShellProb` under subcode inclusion `C₁ ≤ C₂` when `0 ≤ ε ≤ 1`. -/
theorem undetectedShellProb_mono {n : ℕ} {C₁ C₂ : LinearCode (ZMod 2) (Fin n)} (hC : C₁ ≤ C₂)
    (i : ℕ) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    undetectedShellProb C₁ i ε ≤ undetectedShellProb C₂ i ε := by
  rw [undetectedShellProb_def, undetectedShellProb_def]
  exact Finset.sum_le_sum_of_subset_of_nonneg (undetectedShellEvent_mono hC i)
    fun x _ _ ↦ bscWordProb_nonneg hε0 hε1 x

/-- On a noiseless channel (`ε = 0`), every shell probability `undetectedShellProb C i 0` within
unique-decoding radius (`2 * i + 1 ≤ C.hammingMinDist`) vanishes. -/
@[simp, grind =]
theorem undetectedShellProb_zero_crossover {n : ℕ} (C : LinearCode (ZMod 2) (Fin n)) {i : ℕ}
    (hi : 2 * i + 1 ≤ (C : Set (Fin n → ZMod 2)).hammingMinDist) :
    undetectedShellProb C i 0 = 0 := by
  rw [undetectedShellProb_def]
  refine Finset.sum_eq_zero fun x hx ↦ ?_
  obtain ⟨c, hc, hc0, hxc⟩ := (mem_undetectedShellEvent_iff C i x).mp hx
  have hmin : 2 * i + 1 ≤ hammingNorm c :=
    hi.trans (Set.hammingMinDist_le_hammingNorm C.zero_mem hc hc0)
  have htri : hammingNorm c ≤ hammingDist x c + hammingNorm x := by
    simpa only [hammingDist_zero_right] using hammingDist_triangle_left c 0 x
  have hwt_pos : hammingNorm x ≠ 0 := by omega
  rw [bscWordProb_def, zero_pow hwt_pos, zero_mul]

/-- **Pairwise disjointness of undetected-error shells**: when `2 * t + 1 ≤ C.hammingMinDist`,
distinct shell radii `i₁ ≠ i₂` (`i₁, i₂ ≤ t`) have disjoint undetected error events. -/
theorem disjoint_undetectedShellEvent {n : ℕ} (C : LinearCode (ZMod 2) (Fin n)) {t i₁ i₂ : ℕ}
    (ht : 2 * t + 1 ≤ (C : Set (Fin n → ZMod 2)).hammingMinDist)
    (hi₁ : i₁ ≤ t) (hi₂ : i₂ ≤ t) (hne : i₁ ≠ i₂) :
    Disjoint (undetectedShellEvent C i₁) (undetectedShellEvent C i₂) := by
  refine Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
  obtain ⟨c₁, hc₁, -, hd₁⟩ := (mem_undetectedShellEvent_iff C i₁ x).mp hx₁
  obtain ⟨c₂, hc₂, -, hd₂⟩ := (mem_undetectedShellEvent_iff C i₂ x).mp hx₂
  have hb₁ : x ∈ hammingBall c₁ t :=
    mem_hammingBall.mpr (by rw [hammingDist_comm, hd₁]; exact hi₁)
  have hb₂ : x ∈ hammingBall c₂ t :=
    mem_hammingBall.mpr (by rw [hammingDist_comm, hd₂]; exact hi₂)
  have heq : c₁ = c₂ :=
    eq_of_mem_hammingBall_of_two_mul_add_one_le_hammingMinDist ht hc₁ hc₂ hb₁ hb₂
  rw [heq, hd₂] at hd₁
  exact hne hd₁.symm

/-- The union of `undetectedShellEvent C i` over `0 ≤ i ≤ t` is `undetectedErrorEvent C t`. -/
theorem biUnion_undetectedShellEvent_eq {n : ℕ} (C : LinearCode (ZMod 2) (Fin n)) (t : ℕ) :
    (Finset.range (t + 1)).biUnion (undetectedShellEvent C) = undetectedErrorEvent C t := by
  ext x
  rw [Finset.mem_biUnion, mem_undetectedErrorEvent_iff]
  constructor
  · rintro ⟨i, hi, hx⟩
    have hi' : i < t + 1 := Finset.mem_range.mp hi
    obtain ⟨c, hc, hc0, hxc⟩ := (mem_undetectedShellEvent_iff C i x).mp hx
    exact ⟨c, hc, hc0, by omega⟩
  · rintro ⟨c, hc, hc0, hxc⟩
    exact ⟨hammingDist x c, Finset.mem_range.mpr (by omega),
      (mem_undetectedShellEvent_iff C (hammingDist x c) x).mpr ⟨c, hc, hc0, rfl⟩⟩

/-- **Equation (2) exact shell decomposition** (`esbm010821.tex`, line 118): when
`2 * t + 1 ≤ C.hammingMinDist`, `undetectedErrorProb C t ε` equals the sum of
`undetectedShellProb C i ε` over `0 ≤ i ≤ t`. -/
theorem undetectedErrorProb_eq_sum_undetectedShellProb {n : ℕ} (C : LinearCode (ZMod 2) (Fin n))
    {t : ℕ} (ht : 2 * t + 1 ≤ (C : Set (Fin n → ZMod 2)).hammingMinDist) (ε : ℝ) :
    undetectedErrorProb C t ε = ∑ i ∈ Finset.range (t + 1), undetectedShellProb C i ε := by
  have hdisj : ((Finset.range (t + 1) : Finset ℕ) : Set ℕ).PairwiseDisjoint
      (undetectedShellEvent C) := fun i₁ hi₁ i₂ hi₂ hne ↦
    disjoint_undetectedShellEvent C ht
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi₁))
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi₂)) hne
  rw [undetectedErrorProb_def, ← biUnion_undetectedShellEvent_eq C t, Finset.sum_biUnion hdisj]
  rfl

/-! ### 3. Supercode Inclusion, Equation (1) Difference Partitions, and BCH Witness -/

/-- The supercode-difference ball event
$\mathcal{E}_{\mathrm{diff}}(C, C_{\mathrm{sup}}, i) = \{x \in (\mathbb{Z}/2\mathbb{Z})^n :
\exists c \in C_{\mathrm{sup}} \setminus C,\; d_{\mathrm{H}}(x, c) \le i\}$. -/
noncomputable def codeDiffBallEvent {n : ℕ} (C C_sup : LinearCode (ZMod 2) (Fin n)) (i : ℕ) :
    Finset (Fin n → ZMod 2) := by
  classical exact Finset.univ.filter fun x ↦ ∃ c ∈ C_sup, c ∉ C ∧ hammingDist x c ≤ i

/-- Definitional expansion of `codeDiffBallEvent`. -/
theorem codeDiffBallEvent_def {n : ℕ} (C C_sup : LinearCode (ZMod 2) (Fin n)) (i : ℕ) :
    codeDiffBallEvent C C_sup i = by
      classical exact Finset.univ.filter fun x ↦ ∃ c ∈ C_sup, c ∉ C ∧ hammingDist x c ≤ i := by
  rfl

/-- Membership characterization of `codeDiffBallEvent C C_sup i`. -/
@[simp, grind =]
theorem mem_codeDiffBallEvent_iff {n : ℕ} (C C_sup : LinearCode (ZMod 2) (Fin n)) (i : ℕ)
    (x : Fin n → ZMod 2) :
    x ∈ codeDiffBallEvent C C_sup i ↔ ∃ c ∈ C_sup, c ∉ C ∧ hammingDist x c ≤ i := by
  rw [codeDiffBallEvent_def]; simp

/-- The supercode-difference shell-`i` event
$\mathcal{E}_{\mathrm{diff}}^{(i)}(C, C_{\mathrm{sup}}) = \{x \in (\mathbb{Z}/2\mathbb{Z})^n :
\exists c \in C_{\mathrm{sup}} \setminus C,\; d_{\mathrm{H}}(x, c) = i\}$. -/
noncomputable def codeDiffShellEvent {n : ℕ} (C C_sup : LinearCode (ZMod 2) (Fin n)) (i : ℕ) :
    Finset (Fin n → ZMod 2) := by
  classical exact Finset.univ.filter fun x ↦ ∃ c ∈ C_sup, c ∉ C ∧ hammingDist x c = i

/-- Definitional expansion of `codeDiffShellEvent`. -/
theorem codeDiffShellEvent_def {n : ℕ} (C C_sup : LinearCode (ZMod 2) (Fin n)) (i : ℕ) :
    codeDiffShellEvent C C_sup i = by
      classical exact Finset.univ.filter fun x ↦ ∃ c ∈ C_sup, c ∉ C ∧ hammingDist x c = i := by
  rfl

/-- Membership characterization of `codeDiffShellEvent C C_sup i`. -/
@[simp, grind =]
theorem mem_codeDiffShellEvent_iff {n : ℕ} (C C_sup : LinearCode (ZMod 2) (Fin n)) (i : ℕ)
    (x : Fin n → ZMod 2) :
    x ∈ codeDiffShellEvent C C_sup i ↔ ∃ c ∈ C_sup, c ∉ C ∧ hammingDist x c = i := by
  rw [codeDiffShellEvent_def]; simp

/-- Total BSC probability of the supercode-difference shell event
`codeDiffShellEvent C C_sup i`. -/
noncomputable def codeDiffShellProb {n : ℕ} (C C_sup : LinearCode (ZMod 2) (Fin n)) (i : ℕ)
    (ε : ℝ) : ℝ :=
  ∑ x ∈ codeDiffShellEvent C C_sup i, bscWordProb n ε x

/-- Definitional expansion of `codeDiffShellProb`. -/
theorem codeDiffShellProb_def {n : ℕ} (C C_sup : LinearCode (ZMod 2) (Fin n)) (i : ℕ) (ε : ℝ) :
    codeDiffShellProb C C_sup i ε = ∑ x ∈ codeDiffShellEvent C C_sup i, bscWordProb n ε x := by
  rfl

/-- Nonnegativity of `codeDiffShellProb C C_sup i ε` when `0 ≤ ε ≤ 1`. -/
theorem codeDiffShellProb_nonneg {n : ℕ} (C C_sup : LinearCode (ZMod 2) (Fin n)) (i : ℕ)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) : 0 ≤ codeDiffShellProb C C_sup i ε := by
  rw [codeDiffShellProb_def]
  exact Finset.sum_nonneg fun x _ ↦ bscWordProb_nonneg hε0 hε1 x

/-- **Vacuity under reversed subcode inclusion**: if `C_sub ≤ C` (the literal inclusion symbol
printed in `Heuristic 1`), both `(C_sub : Set _) \ (C : Set _)` and
`undetectedErrorEvent C_sub t \ undetectedErrorEvent C t` are empty. -/
theorem sdiff_eq_empty_of_le {n : ℕ} {C_sub C : LinearCode (ZMod 2) (Fin n)} (hsub : C_sub ≤ C)
    (t : ℕ) :
    ((C_sub : Set (Fin n → ZMod 2)) \ (C : Set (Fin n → ZMod 2))) = ∅ ∧
      undetectedErrorEvent C_sub t \ undetectedErrorEvent C t = ∅ := by
  refine ⟨Set.sdiff_eq_empty.mpr hsub, Finset.sdiff_eq_empty_iff_subset.mpr fun x hx ↦ ?_⟩
  obtain ⟨c, hc, hc0, hdist⟩ := (mem_undetectedErrorEvent_iff C_sub t x).mp hx
  exact (mem_undetectedErrorEvent_iff C t x).mpr ⟨c, hsub hc, hc0, hdist⟩

/-- If `C_sup ≤ C`, `codeDiffShellEvent C C_sup i` is empty. -/
@[simp, grind =]
theorem codeDiffShellEvent_eq_empty_of_le {n : ℕ} {C C_sup : LinearCode (ZMod 2) (Fin n)}
    (hle : C_sup ≤ C) (i : ℕ) : codeDiffShellEvent C C_sup i = ∅ := by
  ext x
  rw [mem_codeDiffShellEvent_iff]
  simp only [Finset.notMem_empty, iff_false, not_exists, not_and]
  exact fun c hc hnotC _ ↦ hnotC (hle hc)

/-- If `C_sup ≤ C`, `codeDiffShellProb C C_sup i ε = 0`. -/
theorem codeDiffShellProb_eq_zero_of_le {n : ℕ} {C C_sup : LinearCode (ZMod 2) (Fin n)}
    (hle : C_sup ≤ C) (i : ℕ) (ε : ℝ) : codeDiffShellProb C C_sup i ε = 0 := by
  simp [codeDiffShellProb_def, codeDiffShellEvent_eq_empty_of_le hle i]

/-- Relaxing a cyclic code's generator polynomial `g` to a divisor `g_sup ∣ g` yields a
supercode `cyclicCodeOfGenPoly n g ≤ cyclicCodeOfGenPoly n g_sup`. -/
theorem cyclicCodeOfGenPoly_supercode_le {R : Type*} [CommRing R] {n : ℕ} {g_sup g : R[X]}
    (hdvd : g_sup ∣ g) : cyclicCodeOfGenPoly n g ≤ cyclicCodeOfGenPoly n g_sup :=
  cyclicCodeOfGenPoly_antitone hdvd

/-- Relaxing the designed distance of a narrow-sense BCH code from `2 * t + 1` to `v + κ + 1`
(`v + κ ≤ 2 * t`) reverses `Heuristic 1` to the supercode containment
`narrowSenseBCHCode F K n α (2 * t + 1) ≤ narrowSenseBCHCode F K n α (v + κ + 1)`. -/
theorem narrowSenseBCHCode_supercode_le (F K : Type*) [Field F] [Field K] [Algebra F K]
    (n : ℕ) (α : K) {t v κ : ℕ} (hvk : v + κ ≤ 2 * t) :
    narrowSenseBCHCode F K n α (2 * t + 1) ≤ narrowSenseBCHCode F K n α (v + κ + 1) :=
  narrowSenseBCHCode_anti (Nat.succ_le_succ hvk)

/-- General designed-distance relaxation for narrow-sense BCH codes (`δ_sup ≤ 2 * t + 1`). -/
theorem narrowSenseBCHCode_supercode_le_of_le (F K : Type*) [Field F] [Field K] [Algebra F K]
    (n : ℕ) (α : K) {t δ_sup : ℕ} (hδ : δ_sup ≤ 2 * t + 1) :
    narrowSenseBCHCode F K n α (2 * t + 1) ≤ narrowSenseBCHCode F K n α δ_sup :=
  narrowSenseBCHCode_anti hδ

/-- **Exact supercode-difference shell partition**: when `C ≤ C_sup` and
`2 * i + 1 ≤ C_sup.hammingMinDist`, `codeDiffShellEvent C C_sup i` equals
`undetectedShellEvent C_sup i \ undetectedShellEvent C i`. -/
theorem codeDiffShellEvent_eq_sdiff {n : ℕ} {C C_sup : LinearCode (ZMod 2) (Fin n)}
    (hC : C ≤ C_sup) {i : ℕ} (hi : 2 * i + 1 ≤ (C_sup : Set (Fin n → ZMod 2)).hammingMinDist) :
    codeDiffShellEvent C C_sup i = undetectedShellEvent C_sup i \ undetectedShellEvent C i := by
  ext x
  rw [mem_codeDiffShellEvent_iff, Finset.mem_sdiff, mem_undetectedShellEvent_iff,
    mem_undetectedShellEvent_iff]
  constructor
  · rintro ⟨c, hc_sup, hc_notC, hxc⟩
    have hc0 : c ≠ 0 := fun h0 ↦ hc_notC (h0 ▸ C.zero_mem)
    refine ⟨⟨c, hc_sup, hc0, hxc⟩, fun ⟨c', hc', _, hxc'⟩ ↦ ?_⟩
    have hb : x ∈ hammingBall c i := mem_hammingBall.mpr (by rw [hammingDist_comm, hxc])
    have hb' : x ∈ hammingBall c' i := mem_hammingBall.mpr (by rw [hammingDist_comm, hxc'])
    have heq : c = c' :=
      eq_of_mem_hammingBall_of_two_mul_add_one_le_hammingMinDist hi hc_sup (hC hc') hb hb'
    exact hc_notC (heq ▸ hc')
  · rintro ⟨⟨c, hc_sup, hc0, hxc⟩, hnotC⟩
    exact ⟨c, hc_sup, fun hcC ↦ hnotC ⟨c, hcC, hc0, hxc⟩, hxc⟩

/-- **Equation (1) exact single-shell probability subtraction**: when `C ≤ C_sup` and
`2 * i + 1 ≤ C_sup.hammingMinDist`, `codeDiffShellProb C C_sup i ε` equals
`undetectedShellProb C_sup i ε - undetectedShellProb C i ε`. -/
theorem codeDiffShellProb_eq_sub {n : ℕ} {C C_sup : LinearCode (ZMod 2) (Fin n)}
    (hC : C ≤ C_sup) {i : ℕ} (hi : 2 * i + 1 ≤ (C_sup : Set (Fin n → ZMod 2)).hammingMinDist)
    (ε : ℝ) : codeDiffShellProb C C_sup i ε =
      undetectedShellProb C_sup i ε - undetectedShellProb C i ε := by
  rw [codeDiffShellProb_def, codeDiffShellEvent_eq_sdiff hC hi,
    Finset.sum_sdiff_eq_sub (undetectedShellEvent_mono hC i), ← undetectedShellProb_def,
    ← undetectedShellProb_def]

/-- **Fixed-supercode Equation (1) total ball identity**: when `C ≤ C_sup` and
`2 * t + 1 ≤ C_sup.hammingMinDist`, summing `codeDiffShellProb C C_sup i ε` over `0 ≤ i ≤ t`
equals `undetectedErrorProb C_sup t ε - undetectedErrorProb C t ε`. -/
theorem codeDiffBallProb_eq_sub_undetectedErrorProb {n : ℕ}
    {C C_sup : LinearCode (ZMod 2) (Fin n)} (hC : C ≤ C_sup) {t : ℕ}
    (ht : 2 * t + 1 ≤ (C_sup : Set (Fin n → ZMod 2)).hammingMinDist) (ε : ℝ) :
    ∑ i ∈ Finset.range (t + 1), codeDiffShellProb C C_sup i ε =
      undetectedErrorProb C_sup t ε - undetectedErrorProb C t ε := by
  have hcongr : ∑ i ∈ Finset.range (t + 1), codeDiffShellProb C C_sup i ε =
      ∑ i ∈ Finset.range (t + 1),
        (undetectedShellProb C_sup i ε - undetectedShellProb C i ε) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi' : i < t + 1 := Finset.mem_range.mp hi
    exact codeDiffShellProb_eq_sub hC (by omega) ε
  have hsumC : ∑ i ∈ Finset.range (t + 1), undetectedShellProb C i ε =
      undetectedErrorProb C t ε := by
    by_cases hC_bot : C = ⊥
    · subst hC_bot; simp
    · obtain ⟨c, hc, hc0⟩ :=
        IsConcreteLE.not_le_iff_exists.mp (fun h ↦ hC_bot (le_bot_iff.mp h))
      rw [Submodule.mem_bot] at hc0
      have hC_nontriv : (C : Set (Fin n → ZMod 2)).Nontrivial := ⟨c, hc, 0, C.zero_mem, hc0⟩
      have htC : 2 * t + 1 ≤ (C : Set (Fin n → ZMod 2)).hammingMinDist :=
        ht.trans (Set.hammingMinDist_le_of_subset hC_nontriv hC)
      exact (undetectedErrorProb_eq_sum_undetectedShellProb C htC ε).symm
  rw [hcongr, Finset.sum_sub_distrib,
    ← undetectedErrorProb_eq_sum_undetectedShellProb C_sup ht ε, hsumC]

/-- **Family Equation (1) malfunction shell probability** summing
`codeDiffShellProb C (C_fam i) i ε` over `0 ≤ i ≤ sMax` for a supercode family `C_fam`. -/
noncomputable def familyMalfunctionShellProb {n : ℕ} (C : LinearCode (ZMod 2) (Fin n))
    (C_fam : ℕ → LinearCode (ZMod 2) (Fin n)) (sMax : ℕ) (ε : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (sMax + 1), codeDiffShellProb C (C_fam i) i ε

/-- Definitional expansion of `familyMalfunctionShellProb`. -/
theorem familyMalfunctionShellProb_def {n : ℕ} (C : LinearCode (ZMod 2) (Fin n))
    (C_fam : ℕ → LinearCode (ZMod 2) (Fin n)) (sMax : ℕ) (ε : ℝ) :
    familyMalfunctionShellProb C C_fam sMax ε =
      ∑ i ∈ Finset.range (sMax + 1), codeDiffShellProb C (C_fam i) i ε := by
  rfl

/-- **Equation (1) exact shell-family difference decomposition** (`esbm010821.tex`,
lines 113--114): if `C ≤ C_fam i` and `2 * i + 1 ≤ (C_fam i).hammingMinDist` for all
`i ≤ sMax`, `familyMalfunctionShellProb C C_fam sMax ε` equals the shell-difference sum. -/
theorem familyMalfunctionShellProb_eq_sum_sub {n : ℕ} (C : LinearCode (ZMod 2) (Fin n))
    (C_fam : ℕ → LinearCode (ZMod 2) (Fin n)) (sMax : ℕ) (hC : ∀ i ≤ sMax, C ≤ C_fam i)
    (hd : ∀ i ≤ sMax, 2 * i + 1 ≤ (C_fam i : Set (Fin n → ZMod 2)).hammingMinDist) (ε : ℝ) :
    familyMalfunctionShellProb C C_fam sMax ε =
      ∑ i ∈ Finset.range (sMax + 1),
        (undetectedShellProb (C_fam i) i ε - undetectedShellProb C i ε) := by
  rw [familyMalfunctionShellProb_def]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi' : i ≤ sMax := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  exact codeDiffShellProb_eq_sub (hC i hi') (hd i hi') ε

/-- Nonnegativity of `familyMalfunctionShellProb C C_fam sMax ε` when `0 ≤ ε ≤ 1`. -/
theorem familyMalfunctionShellProb_nonneg {n : ℕ} (C : LinearCode (ZMod 2) (Fin n))
    (C_fam : ℕ → LinearCode (ZMod 2) (Fin n)) (sMax : ℕ) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    0 ≤ familyMalfunctionShellProb C C_fam sMax ε := by
  rw [familyMalfunctionShellProb_def]
  exact Finset.sum_nonneg fun i _ ↦ codeDiffShellProb_nonneg C (C_fam i) i hε0 hε1

/-- Nonnegativity of each shell probability difference
`undetectedShellProb C_sup i ε - undetectedShellProb C i ε` when `C ≤ C_sup` and `0 ≤ ε ≤ 1`. -/
theorem undetectedShellProb_sub_nonneg_of_le {n : ℕ} {C C_sup : LinearCode (ZMod 2) (Fin n)}
    (hC : C ≤ C_sup) (i : ℕ) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    0 ≤ undetectedShellProb C_sup i ε - undetectedShellProb C i ε :=
  sub_nonneg.mpr (undetectedShellProb_mono hC i hε0 hε1)

/-- Specialization of Equation (1) to narrow-sense BCH supercode families
`i ↦ narrowSenseBCHCode (ZMod 2) K n α (δ_fam i)` when `C ≠ ⊥` and
`2 * i + 1 ≤ δ_fam i ≤ 2 * t + 1` for all `i ≤ sMax`. -/
theorem narrowSenseBCH_familyMalfunctionShellProb_eq_sum_sub {K : Type*} [Field K]
    [Algebra (ZMod 2) K] {n t sMax : ℕ} {α : K} (hα : IsPrimitiveRoot α n)
    (hne_bot : narrowSenseBCHCode (ZMod 2) K n α (2 * t + 1) ≠ ⊥)
    (δ_fam : ℕ → ℕ) (hδ_lo : ∀ i ≤ sMax, 2 * i + 1 ≤ δ_fam i)
    (hδ_hi : ∀ i ≤ sMax, δ_fam i ≤ 2 * t + 1) (ε : ℝ) :
    let C := narrowSenseBCHCode (ZMod 2) K n α (2 * t + 1)
    let C_fam := fun i ↦ narrowSenseBCHCode (ZMod 2) K n α (δ_fam i)
    familyMalfunctionShellProb C C_fam sMax ε =
      ∑ i ∈ Finset.range (sMax + 1),
        (undetectedShellProb (C_fam i) i ε - undetectedShellProb C i ε) := by
  intro C C_fam
  refine familyMalfunctionShellProb_eq_sum_sub C C_fam sMax
    (fun i hi ↦ narrowSenseBCHCode_anti (hδ_hi i hi)) (fun i hi ↦ ?_) ε
  have hle_i : C ≤ C_fam i := narrowSenseBCHCode_anti (hδ_hi i hi)
  have hne_i : C_fam i ≠ ⊥ := fun hbot ↦ hne_bot (le_bot_iff.mp (hbot ▸ hle_i))
  have h1 : 1 ≤ δ_fam i := by have := hδ_lo i hi; omega
  exact (hδ_lo i hi).trans (bch_le_hammingMinDist_narrowSenseBCHCode hα h1 hne_i)

/-- **Strict positivity of `codeDiffShellProb`**: for any strict supercode `C < C_sup`, valid
shell radius `i ≤ n`, and `0 < ε < 1`, `0 < codeDiffShellProb C C_sup i ε`. -/
theorem codeDiffShellProb_pos_of_lt {n : ℕ} {C C_sup : LinearCode (ZMod 2) (Fin n)}
    (hlt : C < C_sup) {i : ℕ} (hi : i ≤ n) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    0 < codeDiffShellProb C C_sup i ε := by
  obtain ⟨c, hc_sup, hc_notC⟩ := IsConcreteLE.not_le_iff_exists.mp (not_le_of_gt hlt)
  have hcard_pos : 0 < (hammingSphere c i).card := by
    rw [card_hammingSphere, hammingSphereVolume_def, ZMod.card, Fintype.card_fin]
    simp [Nat.choose_pos hi]
  obtain ⟨x, hx_sph⟩ := Finset.card_pos.mp hcard_pos
  have hx_mem : x ∈ codeDiffShellEvent C C_sup i :=
    (mem_codeDiffShellEvent_iff C C_sup i x).mpr
      ⟨c, hc_sup, hc_notC, by rw [hammingDist_comm]; exact mem_hammingSphere.mp hx_sph⟩
  have hx_pos : 0 < bscWordProb n ε x := by
    rw [bscWordProb_def]
    have h1 : 0 < 1 - ε := sub_pos.mpr hε1
    positivity
  rw [codeDiffShellProb_def]
  exact Finset.sum_pos' (fun y _ ↦ bscWordProb_nonneg hε0.le hε1.le y) ⟨x, hx_mem, hx_pos⟩

/-- **Strict narrow-sense BCH supercode containment on $\mathrm{GF}(2^3)$**: at block length
`n = 7`, relaxing the designed distance from `5` to `3` yields a strict supercode
`narrowSenseBCHCode (ZMod 2) (GaloisField 2 3) 7 α 5 <
 narrowSenseBCHCode (ZMod 2) (GaloisField 2 3) 7 α 3`. -/
theorem exists_narrowSenseBCH_strict_supercode_fin_seven :
    ∃ α : GaloisField 2 3,
      IsPrimitiveRoot α 7 ∧
      narrowSenseBCHCode (ZMod 2) (GaloisField 2 3) 7 α 5 ≠ ⊥ ∧
      5 ≤ (narrowSenseBCHCode (ZMod 2) (GaloisField 2 3) 7 α 5 :
        Set (Fin 7 → ZMod 2)).hammingMinDist ∧
      3 ≤ (narrowSenseBCHCode (ZMod 2) (GaloisField 2 3) 7 α 3 :
        Set (Fin 7 → ZMod 2)).hammingMinDist ∧
      narrowSenseBCHCode (ZMod 2) (GaloisField 2 3) 7 α 5 <
        narrowSenseBCHCode (ZMod 2) (GaloisField 2 3) 7 α 3 := by
  obtain ⟨α, hα, hne5, hd5, -⟩ := exists_bch_length_seven_earlyStop_witness
  have hle : narrowSenseBCHCode (ZMod 2) (GaloisField 2 3) 7 α 5 ≤
      narrowSenseBCHCode (ZMod 2) (GaloisField 2 3) 7 α 3 :=
    narrowSenseBCHCode_anti (by decide : 3 ≤ 5)
  have hne3 : narrowSenseBCHCode (ZMod 2) (GaloisField 2 3) 7 α 3 ≠ ⊥ :=
    fun hbot ↦ hne5 (le_bot_iff.mp (hbot ▸ hle))
  have hd3 : 3 ≤ (narrowSenseBCHCode (ZMod 2) (GaloisField 2 3) 7 α 3 :
      Set (Fin 7 → ZMod 2)).hammingMinDist :=
    bch_le_hammingMinDist_narrowSenseBCHCode hα (by decide) hne3
  let p : (ZMod 2)[X] := minpoly (ZMod 2) α
  have hmonic : p.Monic := minpoly.monic (Algebra.IsIntegral.isIntegral α)
  have hdeg_le : p.natDegree ≤ 3 := by
    have hle_fin : p.natDegree ≤ Module.finrank (ZMod 2) (GaloisField 2 3) :=
      minpoly.natDegree_le α
    have hfin : Module.finrank (ZMod 2) (GaloisField 2 3) = 3 :=
      GaloisField.finrank 2 (by decide : 3 ≠ 0)
    omega
  let c : Fin 7 → ZMod 2 := polyToCodeword 7 p
  have hpoly_c : codewordToPoly c = p :=
    codewordToPoly_polyToCodeword_of_natDegree_lt (by omega)
  have hc_ne : c ≠ 0 := fun hc0 ↦ hmonic.ne_zero (by rw [← hpoly_c, hc0, map_zero])
  have hc_C3 : c ∈ narrowSenseBCHCode (ZMod 2) (GaloisField 2 3) 7 α 3 := by
    rw [mem_narrowSenseBCHCode_iff_bchSyndrome_eq_zero]
    have hs0 : bchSyndrome α c 0 = 0 := by
      rw [bchSyndrome_eq_aeval_codewordToPoly, hpoly_c, pow_one]; exact minpoly.aeval (ZMod 2) α
    intro k hk
    have hk2 : k < 2 := by omega
    interval_cases k
    · exact hs0
    · rw [show (1 : ℕ) = 2 * 0 + 1 by rfl, bchSyndrome_two_mul_add_one_zmod, hs0, sq, zero_mul]
  have hc_wt_le : hammingNorm c ≤ 4 := by
    have hsub : (Finset.univ.filter fun j : Fin 7 ↦ c j ≠ 0) ⊆
        Finset.univ.filter (fun j : Fin 7 ↦ (j : ℕ) < 4) := fun j hj ↦ by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ j, ?_⟩
      by_contra hge
      refine (Finset.mem_filter.mp hj).2 ?_
      change polyToCodeword 7 p j = 0
      rw [polyToCodeword_apply]
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    have hcard4 : (Finset.univ.filter fun j : Fin 7 ↦ (j : ℕ) < 4).card = 4 := by decide
    exact (Finset.card_le_card hsub).trans_eq hcard4
  have hc_not_C5 : c ∉ narrowSenseBCHCode (ZMod 2) (GaloisField 2 3) 7 α 5 := fun hc5 ↦ by
    have h5 : 5 ≤ hammingNorm c :=
      le_hammingNorm_of_mem_narrowSenseBCHCode hα (by decide) hc5 hc_ne
    omega
  exact ⟨α, hα, hne5, hd5, hd3, lt_of_le_of_ne hle fun heq ↦ hc_not_C5 (heq ▸ hc_C3)⟩

/-- **Concrete `[Nontrivial]` BCH malfunction-partition witness** on `GaloisField 2 3` at block
length `n = 7`, shell `i = 1`, and crossover probability `ε = 1 / 10`: exhibits a primitive
$7$-th root `α` such that `C = narrowSenseBCHCode (ZMod 2) (GaloisField 2 3) 7 α 5` and
`C_sup = narrowSenseBCHCode (ZMod 2) (GaloisField 2 3) 7 α 3` satisfy `C ≠ ⊥`, `C < C_sup`,
`3 ≤ C_sup.hammingMinDist`, exact shell subtraction, and
`0 < codeDiffShellProb C C_sup 1 (1 / 10)`. -/
theorem exists_narrowSenseBCH_malfunction_partition_witness :
    ∃ α : GaloisField 2 3,
      let C := narrowSenseBCHCode (ZMod 2) (GaloisField 2 3) 7 α 5
      let C_sup := narrowSenseBCHCode (ZMod 2) (GaloisField 2 3) 7 α 3
      IsPrimitiveRoot α 7 ∧ C ≠ ⊥ ∧ C < C_sup ∧
      5 ≤ (C : Set (Fin 7 → ZMod 2)).hammingMinDist ∧
      3 ≤ (C_sup : Set (Fin 7 → ZMod 2)).hammingMinDist ∧
      codeDiffShellProb C C_sup 1 (1 / 10) =
        undetectedShellProb C_sup 1 (1 / 10) - undetectedShellProb C 1 (1 / 10) ∧
      0 < codeDiffShellProb C C_sup 1 (1 / 10) := by
  obtain ⟨α, hα, hne5, hd5, hd3, hlt⟩ := exists_narrowSenseBCH_strict_supercode_fin_seven
  exact ⟨α, hα, hne5, hlt, hd5, hd3,
    codeDiffShellProb_eq_sub hlt.le hd3 (1 / 10),
    codeDiffShellProb_pos_of_lt hlt (by decide : 1 ≤ 7) (by norm_num) (by norm_num)⟩

end Papers.arxiv_2306_08533
