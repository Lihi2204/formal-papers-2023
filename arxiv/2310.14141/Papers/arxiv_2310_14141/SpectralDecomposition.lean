module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pedro H. G. Lugão, Renato Portugal,
   "Quantum search by continuous-time quantum walk on t-designs", arXiv:2310.14141 (v1),
   https://arxiv.org/abs/2310.14141v1, DOI: https://doi.org/10.1007/s11128-024-04355-4. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.BlockDesign.TDesign
public import PaperLib.Combinatorics.Configuration.LeviGraph
public import PaperLib.Combinatorics.SpectralGraph.QuantumStateTransfer
import PaperLib.Combinatorics.BlockDesign.Hadamard

/-!
# Spectral Decomposition of Symmetric `t`-Designs

This module formalizes Section 2 ("Spectral decomposition of symmetric `t`-designs") of
Lugão and Portugal (arXiv:2310.14141v1) under standard Lean axioms, establishing the parameter
identities, incidence-matrix and block-matrix relations, orthogonal spectral idempotents,
spectral decomposition, and continuous-time quantum walk expansion for the Levi incidence graph
of any symmetric `t`-design (`t ≥ 2`). Constructive infinite Hadamard symmetric design families
and concrete Fano and `2-(15, 7, 3)` witnesses are provided in
`Papers.arxiv_2310_14141.HadamardDesignWitness`.

## Main declarations

- **Design parameter identities**: `Papers.arxiv_2310_14141.designLambda`, `designBlockCount`,
  `designReplication`, `designPairCount`, `card_blocks_eq_designBlockCount`,
  `card_filter_mem_eq_designReplication`, `isTDesign_one_designReplication`,
  `isBIBD_designPairCount`, `isTDesign_subdesign`, `designReplication_mul_pred_eq`,
  `symmetric_replication_eq_blockSize`,
  `symmetric_blockSize_lt_card_ground`, `symmetric_two_le_blockSize`,
  `symmetric_pairCount_pos_and_lt`, `symmetric_sq_sub_eq`, `symmetric_denom_eq`,
  `symmetric_numer_eq`, `symmetric_isSymmetricBIBD`.
- **Incidence matrix, Levi graph, and block-matrix identities**: `designIncidenceMatrix`,
  `designLeviGraph`, `isBipartite_designLeviGraph`, `degree_designLeviGraph_inl`,
  `degree_designLeviGraph_inr`, `isRegularOfDegree_designLeviGraph`,
  `adjMatrix_designLeviGraph_eq_fromBlocks`, `allOnesMatrix`,
  `projOrthAllOnes`, `designOffDiagBlock`, their `_def` / `_apply` APIs, and the seven
  block-matrix identities (`allOnesMatrix_mul_allOnesMatrix`, `projOrthAllOnes_sq`,
  `allOnesMatrix_mul_projOrthAllOnes`, `projOrthAllOnes_mul_allOnesMatrix`,
  `*incidenceMatrix*`, `*designOffDiagBlock*`).
- **Spectral idempotents, completeness, spectral decomposition, and quantum walk**:
  `designEigenvalue`, `strictAnti_designEigenvalue`, `projTop`, `projMid`, `projNegMid`,
  `projNegTop`, `designSpectralProj`, `designSpectralProj_transpose`, `designSpectralProj_isSymm`,
  `designSpectralProj_mul_self`, `designSpectralProj_mul_of_ne`, `sum_designSpectralProj_eq_one`,
  `adjMatrix_designLeviGraph_eq_sum_smul`, `spectralProj_designLeviGraph_eq`,
  `spectralProj_designLeviGraph_eq_zero_of_notMem_range`,
  `mem_spectrumMultiset_designLeviGraph_iff`,
  `eigenvalueMultiplicity_designLeviGraph_zero`..`three`, `quantumWalk_designLeviGraph_eq`.

## Source correspondence

Corresponds to Section 2 (`\label{sec:spec}`, lines 176–257) of
`sn-article.tex`:
- Definition of `t`-design & parameter identities (`λ_i`, `b = λ_0`, `r = λ_1`, `λ_2`,
  symmetric identities): `designLambda`, `designBlockCount`, `designReplication`,
  `designPairCount`, `card_blocks_eq_designBlockCount`, `card_filter_mem_eq_designReplication`,
  `isTDesign_one_designReplication`, `isBIBD_designPairCount`, `designReplication_mul_pred_eq`,
  `symmetric_*`.
- Levi graph adjacency block matrix: `designIncidenceMatrix`, `designLeviGraph`,
  `adjMatrix_designLeviGraph_eq_fromBlocks`.
- Theorem in `\label{sec:spec}`, and `\label{id1}`–`\label{id7}`:
  `allOnesMatrix`, `projOrthAllOnes`, `designOffDiagBlock`, the seven block-matrix identities,
  `designEigenvalue`, `designSpectralProj`, idempotency, orthogonality, completeness, spectral
  reconstruction, and bridges to `SimpleGraph.spectralProj`, `SimpleGraph.spectrumMultiset`,
  `SimpleGraph.eigenvalueMultiplicity`, and `SimpleGraph.quantumWalk`.

## Formalization Notes

None.
-/

public section

open scoped Finset Matrix

namespace Papers.arxiv_2310_14141

/-! ### 1. Combinatorial `t`-Design and Symmetric `t`-Design Parameter Identities -/

section DesignParameters

/-- Higher-order intersection parameter
`λ_i = l * Nat.choose (v - i) (t - i) / Nat.choose (k - i) (t - i)` of a `t`-`(v, k, l)`-design
over `ℝ`. -/
noncomputable def designLambda (t v k l i : ℕ) : ℝ :=
  (l : ℝ) * ((v - i).choose (t - i) : ℝ) / ((k - i).choose (t - i) : ℝ)

/-- Definitional unfolding of `designLambda`. -/
theorem designLambda_def (t v k l i : ℕ) : designLambda t v k l i =
    (l : ℝ) * ((v - i).choose (t - i) : ℝ) / ((k - i).choose (t - i) : ℝ) := by rfl

/-- Evaluation of `designLambda` at `i = 0` (`b = λ_0`). -/
theorem designLambda_zero (t v k l : ℕ) :
    designLambda t v k l 0 = (l : ℝ) * (v.choose t : ℝ) / (k.choose t : ℝ) := by rfl

/-- Evaluation of `designLambda` at `i = 1` (`r = λ_1`). -/
theorem designLambda_one (t v k l : ℕ) : designLambda t v k l 1 =
    (l : ℝ) * ((v - 1).choose (t - 1) : ℝ) / ((k - 1).choose (t - 1) : ℝ) := by rfl

/-- Evaluation of `designLambda` at `i = 2` (`λ_2`). -/
theorem designLambda_two (t v k l : ℕ) : designLambda t v k l 2 =
    (l : ℝ) * ((v - 2).choose (t - 2) : ℝ) / ((k - 2).choose (t - 2) : ℝ) := by rfl

/-- Evaluation of `designLambda` at `i = t`: `λ_t = l`. -/
@[simp, grind =]
theorem designLambda_self (t v k l : ℕ) : designLambda t v k l t = (l : ℝ) := by
  simp [designLambda_def]

/-- Natural-number block count `b = l * v.choose t / k.choose t` of a `t`-`(v, k, l)`-design. -/
@[expose] def designBlockCount (t v k l : ℕ) : ℕ := l * v.choose t / k.choose t

/-- Definitional unfolding of `designBlockCount`. -/
theorem designBlockCount_def (t v k l : ℕ) :
    designBlockCount t v k l = l * v.choose t / k.choose t := rfl

/-- Natural-number replication number `r = l * (v - 1).choose (t - 1) / (k - 1).choose (t - 1)`
of a `t`-`(v, k, l)`-design. -/
@[expose] def designReplication (t v k l : ℕ) : ℕ :=
  l * (v - 1).choose (t - 1) / (k - 1).choose (t - 1)

/-- Definitional unfolding of `designReplication`. -/
theorem designReplication_def (t v k l : ℕ) :
    designReplication t v k l = l * (v - 1).choose (t - 1) / (k - 1).choose (t - 1) := rfl

/-- Natural-number pair index `λ_2 = l * (v - 2).choose (t - 2) / (k - 2).choose (t - 2)` of a
`t`-`(v, k, l)`-design. -/
@[expose] def designPairCount (t v k l : ℕ) : ℕ :=
  l * (v - 2).choose (t - 2) / (k - 2).choose (t - 2)

/-- Definitional unfolding of `designPairCount`. -/
theorem designPairCount_def (t v k l : ℕ) :
    designPairCount t v k l = l * (v - 2).choose (t - 2) / (k - 2).choose (t - 2) := rfl

variable {V : Type*} [Fintype V]

private lemma cast_subdesign_div {t v k l s : ℕ} {B : Finset (Finset V)}
    (hB : B.IsTDesign t v k l) (hst : s ≤ t) (htv : t ≤ v) :
    ((l * (v - s).choose (t - s) / (k - s).choose (t - s) : ℕ) : ℝ) =
      designLambda t v k l s := by
  have htk : t ≤ k := (hB.le_of_isTDesign htv).1
  have hpos : 0 < (k - s).choose (t - s) := Nat.choose_pos (Nat.sub_le_sub_right htk s)
  have hdvd : (k - s).choose (t - s) ∣ l * (v - s).choose (t - s) :=
    hB.choose_dvd_mul_choose hst (hst.trans htv)
  rw [Nat.cast_div hdvd (Nat.cast_ne_zero.mpr hpos.ne'), Nat.cast_mul, designLambda_def]

/-- In any `t`-`(v, k, l)`-design `B` with `t ≤ v`, the number of blocks equals
`designBlockCount t v k l`. -/
theorem card_blocks_eq_designBlockCount {t v k l : ℕ} {B : Finset (Finset V)}
    (hB : B.IsTDesign t v k l) (htv : t ≤ v) :
    #B = designBlockCount t v k l := hB.card_blocks_eq (hB.le_of_isTDesign htv).1

/-- Casting `designBlockCount t v k l` to `ℝ` recovers `designLambda t v k l 0`. -/
theorem cast_designBlockCount {t v k l : ℕ} {B : Finset (Finset V)}
    (hB : B.IsTDesign t v k l) (htv : t ≤ v) :
    (designBlockCount t v k l : ℝ) = designLambda t v k l 0 :=
  cast_subdesign_div hB (Nat.zero_le t) htv

/-- Every `t`-`(v, k, l)`-design `B` with `1 ≤ t` and `t ≤ v` is a
`1`-`(v, k, designReplication t v k l)`-design. -/
theorem isTDesign_one_designReplication {t v k l : ℕ} {B : Finset (Finset V)}
    (hB : B.IsTDesign t v k l) (ht : 1 ≤ t) (htv : t ≤ v) :
    B.IsTDesign 1 v k (designReplication t v k l) :=
  hB.isTDesign_one ht (hB.le_of_isTDesign htv).1 (hB.le_of_isTDesign htv).2

/-- In any `t`-`(v, k, l)`-design `B` with `1 ≤ t` and `t ≤ v`, every point `x : V` lies in
`designReplication t v k l` blocks of `B`. -/
theorem card_filter_mem_eq_designReplication [DecidableEq V] {t v k l : ℕ}
    {B : Finset (Finset V)} (hB : B.IsTDesign t v k l) (ht : 1 ≤ t) (htv : t ≤ v) (x : V) :
    #(B.filter (x ∈ ·)) = designReplication t v k l := by
  have h1 := isTDesign_one_designReplication hB ht htv
  have hsub : B.filter (x ∈ ·) = B.filter ({x} ⊆ ·) := by ext β; simp
  rw [hsub]; exact h1.card_filter_subset_eq (Finset.card_singleton x)

/-- Casting `designReplication t v k l` to `ℝ` recovers `designLambda t v k l 1`. -/
theorem cast_designReplication {t v k l : ℕ} {B : Finset (Finset V)}
    (hB : B.IsTDesign t v k l) (ht : 1 ≤ t) (htv : t ≤ v) :
    (designReplication t v k l : ℝ) = designLambda t v k l 1 := cast_subdesign_div hB ht htv

/-- Flag-counting identity `#B * k = v * designReplication t v k l` for a `t`-`(v, k, l)`-design
with `1 ≤ t ≤ v`. -/
theorem card_blocks_mul_blockSize_eq {t v k l : ℕ} {B : Finset (Finset V)}
    (hB : B.IsTDesign t v k l) (ht : 1 ≤ t) (htv : t ≤ v) :
    #B * k = v * designReplication t v k l := by
  simpa [Nat.choose_one_right, mul_comm] using
    (isTDesign_one_designReplication hB ht htv).card_mul_choose_eq

/-- Every `t`-`(v, k, l)`-design `B` with `s ≤ t ≤ v` is also an
`s`-`(v, k, l * (v - s).choose (t - s) / (k - s).choose (t - s))`-design. -/
theorem isTDesign_subdesign {s t v k l : ℕ} {B : Finset (Finset V)}
    (hB : B.IsTDesign t v k l) (hst : s ≤ t) (htv : t ≤ v) :
    B.IsTDesign s v k (l * (v - s).choose (t - s) / (k - s).choose (t - s)) :=
  hB.of_le hst (hB.le_of_isTDesign htv).1 (hB.le_of_isTDesign htv).2

/-- Every `t`-`(v, k, l)`-design `B` with `2 ≤ t` and `t ≤ v` is a
`(v, k, designPairCount t v k l)`-BIBD. -/
theorem isBIBD_designPairCount {t v k l : ℕ} {B : Finset (Finset V)}
    (hB : B.IsTDesign t v k l) (ht : 2 ≤ t) (htv : t ≤ v) :
    B.IsBIBD v k (designPairCount t v k l) :=
  hB.isBIBD_of_two_le ht (hB.le_of_isTDesign htv).1 (hB.le_of_isTDesign htv).2

/-- Casting `designPairCount t v k l` to `ℝ` recovers `designLambda t v k l 2`. -/
theorem cast_designPairCount {t v k l : ℕ} {B : Finset (Finset V)}
    (hB : B.IsTDesign t v k l) (ht : 2 ≤ t) (htv : t ≤ v) :
    (designPairCount t v k l : ℝ) = designLambda t v k l 2 := cast_subdesign_div hB ht htv

/-- Pointed-pair double counting `r * (k - 1) = λ_2 * (v - 1)` for a `t`-`(v, k, l)`-design with
`2 ≤ t ≤ v`. -/
theorem designReplication_mul_pred_eq {t v k l : ℕ} {B : Finset (Finset V)}
    (hB : B.IsTDesign t v k l) (ht : 2 ≤ t) (htv : t ≤ v) :
    designReplication t v k l * (k - 1) = designPairCount t v k l * (v - 1) := by
  classical
  obtain ⟨x⟩ := Fintype.card_pos_iff.mp (by rw [hB.card_ground]; omega : 0 < Fintype.card V)
  have hr := card_filter_mem_eq_designReplication hB (by omega) htv x
  have hpair := (isBIBD_designPairCount hB ht htv).card_filter_mem_mul_eq (by decide : 1 ≤ 2) x
  simpa [hr] using hpair

/-- In a symmetric `t`-`(v, k, l)`-design (`2 ≤ t ≤ v`, `#B = v`), the block size strictly precedes
the point count: `k < v`. -/
theorem symmetric_blockSize_lt_card_ground {t v k l : ℕ} {B : Finset (Finset V)}
    (ht : 2 ≤ t) (htv : t ≤ v) (hB : B.IsTDesign t v k l) (hsym : #B = v) : k < v := by
  by_contra hnot
  have hkv : k = v := Nat.le_antisymm (hB.le_of_isTDesign htv).2 (Nat.le_of_not_lt hnot)
  have hsub : B ⊆ {Finset.univ} := fun β hβ ↦ Finset.mem_singleton.mpr <|
    Finset.eq_univ_of_card β (by rw [hB.card_block hβ, hkv, hB.card_ground])
  have hcard_le : #B ≤ 1 := (Finset.card_le_card hsub).trans (by simp)
  omega

/-- In a symmetric `t`-`(v, k, l)`-design (`2 ≤ t ≤ v`, `#B = v`), `2 ≤ k` and `3 ≤ v`. -/
theorem symmetric_two_le_blockSize {t v k l : ℕ} {B : Finset (Finset V)}
    (ht : 2 ≤ t) (htv : t ≤ v) (hB : B.IsTDesign t v k l) (hsym : #B = v) :
    2 ≤ k ∧ 3 ≤ v := by
  have htk : t ≤ k := (hB.le_of_isTDesign htv).1
  have hlt : k < v := symmetric_blockSize_lt_card_ground ht htv hB hsym
  omega

/-- In a symmetric `t`-`(v, k, l)`-design (`2 ≤ t ≤ v`, `#B = v`), the replication number equals
the block size: `designReplication t v k l = k`. -/
theorem symmetric_replication_eq_blockSize {t v k l : ℕ} {B : Finset (Finset V)}
    (ht : 2 ≤ t) (htv : t ≤ v) (hB : B.IsTDesign t v k l) (hsym : #B = v) :
    designReplication t v k l = k := by
  have hmul := card_blocks_mul_blockSize_eq hB (by omega) htv
  rw [hsym] at hmul
  exact (Nat.mul_left_cancel (by omega) hmul).symm

/-- Every symmetric `t`-`(v, k, l)`-design (`2 ≤ t ≤ v`, `#B = v`) is a symmetric
`(v, k, l * (v - 2).choose (t - 2) / (k - 2).choose (t - 2))`-BIBD. -/
theorem symmetric_isSymmetricBIBD {t v k l : ℕ} {B : Finset (Finset V)}
    (ht : 2 ≤ t) (htv : t ≤ v) (hB : B.IsTDesign t v k l) (hsym : #B = v) :
    B.IsSymmetricBIBD v k (l * (v - 2).choose (t - 2) / (k - 2).choose (t - 2)) :=
  Finset.isSymmetricBIBD_iff.mpr ⟨isBIBD_designPairCount hB ht htv, hsym⟩

/-- In a symmetric `t`-`(v, k, l)`-design (`2 ≤ t ≤ v`, `#B = v`), `0 < designPairCount t v k l`
and `designPairCount t v k l < k`. -/
theorem symmetric_pairCount_pos_and_lt {t v k l : ℕ} {B : Finset (Finset V)}
    (ht : 2 ≤ t) (htv : t ≤ v) (hB : B.IsTDesign t v k l) (hsym : #B = v) :
    0 < designPairCount t v k l ∧ designPairCount t v k l < k := by
  have hpos : 0 < designPairCount t v k l := (isBIBD_designPairCount hB ht htv).pos
  have hkv : k < v := symmetric_blockSize_lt_card_ground ht htv hB hsym
  have hr : designReplication t v k l = k := symmetric_replication_eq_blockSize ht htv hB hsym
  have hmul := designReplication_mul_pred_eq hB ht htv
  rw [hr] at hmul
  have hlt_mul : designPairCount t v k l * (k - 1) < k * (k - 1) := by
    rw [hmul]; exact Nat.mul_lt_mul_of_pos_left (by omega) hpos
  exact ⟨hpos, Nat.lt_of_mul_lt_mul_right hlt_mul⟩

private lemma symmetric_sub_pairCount_pos {t v k l : ℕ} {B : Finset (Finset V)}
    (ht : 2 ≤ t) (htv : t ≤ v) (hB : B.IsTDesign t v k l) (hsym : #B = v) :
    0 < (designReplication t v k l : ℝ) - (designPairCount t v k l : ℝ) := by
  rw [symmetric_replication_eq_blockSize ht htv hB hsym]
  exact sub_pos.mpr (Nat.cast_lt.mpr (symmetric_pairCount_pos_and_lt ht htv hB hsym).2)

private lemma symmetric_cast_mul_pred {t v k l : ℕ} {B : Finset (Finset V)}
    (ht : 2 ≤ t) (htv : t ≤ v) (hB : B.IsTDesign t v k l) (hsym : #B = v) :
    (k : ℝ) * ((k : ℝ) - 1) = (designPairCount t v k l : ℝ) * ((v : ℝ) - 1) := by
  have hr := symmetric_replication_eq_blockSize ht htv hB hsym
  have ⟨hk2, hv3⟩ := symmetric_two_le_blockSize ht htv hB hsym
  have hmul := designReplication_mul_pred_eq hB ht htv
  rw [hr] at hmul
  have hcast := congrArg (Nat.cast (R := ℝ)) hmul
  push_cast [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_sub (by omega : 1 ≤ v)] at hcast
  exact hcast

/-- Quadratic parameter identity `(k : ℝ)^2 - (r - λ_2) = v * λ_2`, positivity
`0 < (k : ℝ)^2 - (r - λ_2)`, and strict eigenvalue gap `Real.sqrt (r - λ_2) < k` for a symmetric
`t`-design (`2 ≤ t ≤ v`, `#B = v`). -/
theorem symmetric_sq_sub_eq {t v k l : ℕ} {B : Finset (Finset V)}
    (ht : 2 ≤ t) (htv : t ≤ v) (hB : B.IsTDesign t v k l) (hsym : #B = v) :
    ((k : ℝ) ^ 2 - ((designReplication t v k l : ℝ) - (designPairCount t v k l : ℝ)) =
        (v : ℝ) * (designPairCount t v k l : ℝ)) ∧
      0 < (k : ℝ) ^ 2 - ((designReplication t v k l : ℝ) - (designPairCount t v k l : ℝ)) ∧
      Real.sqrt ((designReplication t v k l : ℝ) - (designPairCount t v k l : ℝ)) < (k : ℝ) := by
  have hr := symmetric_replication_eq_blockSize ht htv hB hsym
  have ⟨hk2, hv3⟩ := symmetric_two_le_blockSize ht htv hB hsym
  have hlam_pos := (symmetric_pairCount_pos_and_lt ht htv hB hsym).1
  have hcast := symmetric_cast_mul_pred ht htv hB hsym
  have heq : (k : ℝ) ^ 2 - ((designReplication t v k l : ℝ) - (designPairCount t v k l : ℝ)) =
      (v : ℝ) * (designPairCount t v k l : ℝ) := by rw [hr]; linarith
  have hpos :
      0 < (k : ℝ) ^ 2 - ((designReplication t v k l : ℝ) - (designPairCount t v k l : ℝ)) := by
    rw [heq]; exact mul_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr hlam_pos)
  have hsqrt : Real.sqrt ((designReplication t v k l : ℝ) - (designPairCount t v k l : ℝ)) <
      (k : ℝ) := by
    rw [Real.sqrt_lt' (Nat.cast_pos.mpr (by omega))]; linarith
  exact ⟨heq, hpos, hsqrt⟩

/-- Rational identity `(k : ℝ)^2 - r + λ_2 = v * k * (k - 1) / (v - 1)` for a symmetric `t`-design
(`2 ≤ t ≤ v`, `#B = v`). -/
theorem symmetric_denom_eq {t v k l : ℕ} {B : Finset (Finset V)}
    (ht : 2 ≤ t) (htv : t ≤ v) (hB : B.IsTDesign t v k l) (hsym : #B = v) :
    (k : ℝ) ^ 2 - (designReplication t v k l : ℝ) + (designPairCount t v k l : ℝ) =
      (v : ℝ) * (k : ℝ) * ((k : ℝ) - 1) / ((v : ℝ) - 1) := by
  have hv3 := (symmetric_two_le_blockSize ht htv hB hsym).2
  have hcast := symmetric_cast_mul_pred ht htv hB hsym
  have hv_ne : (v : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (Nat.cast_ne_one.mpr (by omega))
  rw [show (k : ℝ) ^ 2 - (designReplication t v k l : ℝ) + (designPairCount t v k l : ℝ) =
      (k : ℝ) ^ 2 - ((designReplication t v k l : ℝ) - (designPairCount t v k l : ℝ)) by ring,
    (symmetric_sq_sub_eq ht htv hB hsym).1]
  field_simp
  exact hcast.symm

/-- Rational identity `(k : ℝ)^2 + r - λ_2 = (v * k * (k + 1) - 2 * k^2) / (v - 1)` for a
symmetric `t`-design (`2 ≤ t ≤ v`, `#B = v`). -/
theorem symmetric_numer_eq {t v k l : ℕ} {B : Finset (Finset V)}
    (ht : 2 ≤ t) (htv : t ≤ v) (hB : B.IsTDesign t v k l) (hsym : #B = v) :
    (k : ℝ) ^ 2 + (designReplication t v k l : ℝ) - (designPairCount t v k l : ℝ) =
      ((v : ℝ) * (k : ℝ) * ((k : ℝ) + 1) - 2 * (k : ℝ) ^ 2) / ((v : ℝ) - 1) := by
  have hr := symmetric_replication_eq_blockSize ht htv hB hsym
  have hv3 := (symmetric_two_le_blockSize ht htv hB hsym).2
  have hcast := symmetric_cast_mul_pred ht htv hB hsym
  have hv_ne : (v : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (Nat.cast_ne_one.mpr (by omega))
  rw [hr]
  field_simp
  linear_combination hcast

end DesignParameters

/-! ### 2. Incidence Matrix, Levi Incidence Graph, and Block-Matrix Identities -/

section BlockMatrixIdentities

/-- The `V × B` real `0`-`1` point-block incidence matrix `N` of a block family
`B : Finset (Finset V)`. -/
noncomputable def designIncidenceMatrix (V : Type*) (B : Finset (Finset V)) : Matrix V B ℝ :=
  Configuration.incidenceMatrix ℝ V B

/-- Definitional unfolding of `designIncidenceMatrix`. -/
theorem designIncidenceMatrix_def (V : Type*) (B : Finset (Finset V)) :
    designIncidenceMatrix V B = Configuration.incidenceMatrix ℝ V B := by rfl

/-- If `p ∈ β`, the `(p, β)`-entry of `designIncidenceMatrix V B` equals `1`. -/
@[simp, grind =]
theorem designIncidenceMatrix_apply_of_mem {V : Type*} {B : Finset (Finset V)} {p : V} {β : B}
    (h : p ∈ β) : designIncidenceMatrix V B p β = 1 := Configuration.incidenceMatrix_apply_of_mem h

/-- If `p ∉ β`, the `(p, β)`-entry of `designIncidenceMatrix V B` equals `0`. -/
@[simp, grind =]
theorem designIncidenceMatrix_apply_of_notMem {V : Type*} {B : Finset (Finset V)} {p : V} {β : B}
    (h : p ∉ β) :
    designIncidenceMatrix V B p β = 0 := Configuration.incidenceMatrix_apply_of_notMem h

/-- Entrywise `if`-expression for `designIncidenceMatrix V B`. -/
theorem designIncidenceMatrix_apply {V : Type*} [DecidableEq V] (B : Finset (Finset V))
    (p : V) (β : B) :
    designIncidenceMatrix V B p β =
      if p ∈ β then 1 else 0 := Configuration.incidenceMatrix_apply p β

/-- The bipartite Levi incidence graph `G` on `V ⊕ B` of a block family `B : Finset (Finset V)`. -/
@[expose] def designLeviGraph (V : Type*) (B : Finset (Finset V)) :
    SimpleGraph (V ⊕ B) := Configuration.leviGraph V B

/-- Definitional unfolding of `designLeviGraph`. -/
theorem designLeviGraph_def (V : Type*) (B : Finset (Finset V)) :
    designLeviGraph V B = Configuration.leviGraph V B := rfl

/-- Decidable adjacency for `designLeviGraph V B` inherited from `Configuration.leviGraph`. -/
instance instDecidableRelDesignLeviGraphAdj {V : Type*} [DecidableEq V]
    (B : Finset (Finset V)) :
    DecidableRel (designLeviGraph V B).Adj := Configuration.instDecidableRelLeviGraphAdj V B

/-- A point vertex `Sum.inl p` is adjacent to a block vertex `Sum.inr β` in `designLeviGraph V B`
iff `p ∈ β`. -/
@[simp, grind =]
theorem designLeviGraph_adj_inl_inr {V : Type*} {B : Finset (Finset V)} {p : V} {β : B} :
    (designLeviGraph V B).Adj (Sum.inl p) (Sum.inr β) ↔
      p ∈ β := Configuration.leviGraph_adj_inl_inr

/-- A block vertex `Sum.inr β` is adjacent to a point vertex `Sum.inl p` in `designLeviGraph V B`
iff `p ∈ β`. -/
@[simp, grind =]
theorem designLeviGraph_adj_inr_inl {V : Type*} {B : Finset (Finset V)} {β : B} {p : V} :
    (designLeviGraph V B).Adj (Sum.inr β) (Sum.inl p) ↔
      p ∈ β := Configuration.leviGraph_adj_inr_inl

/-- Two point vertices `Sum.inl p₁` and `Sum.inl p₂` are never adjacent in `designLeviGraph V B`.
-/
@[simp]
theorem not_designLeviGraph_adj_inl_inl {V : Type*} {B : Finset (Finset V)} {p₁ p₂ : V} :
    ¬ (designLeviGraph V B).Adj (Sum.inl p₁) (Sum.inl p₂) :=
  Configuration.not_leviGraph_adj_inl_inl

/-- Two block vertices `Sum.inr β₁` and `Sum.inr β₂` are never adjacent in `designLeviGraph V B`.
-/
@[simp]
theorem not_designLeviGraph_adj_inr_inr {V : Type*} {B : Finset (Finset V)} {β₁ β₂ : B} :
    ¬ (designLeviGraph V B).Adj (Sum.inr β₁) (Sum.inr β₂) :=
  Configuration.not_leviGraph_adj_inr_inr

/-- Block-matrix decomposition of the adjacency matrix of `designLeviGraph V B`:
`A = Matrix.fromBlocks 0 N Nᵀ 0`. -/
theorem adjMatrix_designLeviGraph_eq_fromBlocks {V : Type*} (B : Finset (Finset V))
    [DecidableRel (designLeviGraph V B).Adj] :
    (designLeviGraph V B).adjMatrix ℝ =
      Matrix.fromBlocks 0 (designIncidenceMatrix V B) (designIncidenceMatrix V B)ᵀ 0 := by
  classical
  ext (p₁ | β₁) (p₂ | β₂) <;>
    rw [SimpleGraph.adjMatrix_apply] <;>
    simp [designLeviGraph_def, designIncidenceMatrix_def, Configuration.incidenceMatrix_apply,
      Configuration.not_leviGraph_adj_inl_inl, Configuration.not_leviGraph_adj_inr_inr]

/-- The Levi incidence graph `designLeviGraph V B` is bipartite. -/
theorem isBipartite_designLeviGraph {V : Type*} (B : Finset (Finset V)) :
    (designLeviGraph V B).IsBipartite :=
  Configuration.isBipartite_leviGraph V B

/-- Every point vertex `Sum.inl p` of `designLeviGraph V B` has degree `designReplication t v k l`
when `B.IsTDesign t v k l` with `1 ≤ t ≤ v`. -/
theorem degree_designLeviGraph_inl {V : Type*} [Fintype V] {t v k l : ℕ}
    {B : Finset (Finset V)} (hB : B.IsTDesign t v k l) (ht : 1 ≤ t) (htv : t ≤ v)
    (p : V) [Fintype ((designLeviGraph V B).neighborSet (Sum.inl p))] :
    (designLeviGraph V B).degree (Sum.inl p) = designReplication t v k l := by
  classical
  rw [← SimpleGraph.card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card]
  exact (Configuration.natCard_neighborSet_leviGraph_inl (P := V) (L := B) p).trans <| by
    rw [Finset.lineCount_blockSubtype_eq_card_filter,
      card_filter_mem_eq_designReplication hB ht htv p]

/-- Every block vertex `Sum.inr β` of `designLeviGraph V B` has degree `k` when
`B.IsTDesign t v k l`. -/
theorem degree_designLeviGraph_inr {V : Type*} [Fintype V] {t v k l : ℕ}
    {B : Finset (Finset V)} (hB : B.IsTDesign t v k l) (β : B)
    [Fintype ((designLeviGraph V B).neighborSet (Sum.inr β))] :
    (designLeviGraph V B).degree (Sum.inr β) = k := by
  rw [← SimpleGraph.card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card]
  exact (Configuration.natCard_neighborSet_leviGraph_inr (P := V) (L := B) β).trans <| by
    rw [Finset.pointCount_blockSubtype, hB.card_block β.2]

/-- For a symmetric `t`-design (`2 ≤ t ≤ v`, `#B = v`), `designLeviGraph V B` is `k`-regular. -/
theorem isRegularOfDegree_designLeviGraph {V : Type*} [Fintype V] {t v k l : ℕ}
    {B : Finset (Finset V)} (ht : 2 ≤ t) (htv : t ≤ v) (hB : B.IsTDesign t v k l)
    (hsym : #B = v) [(designLeviGraph V B).LocallyFinite] :
    (designLeviGraph V B).IsRegularOfDegree k := by
  rintro (p | β)
  · rw [degree_designLeviGraph_inl hB (by omega) htv p,
      symmetric_replication_eq_blockSize ht htv hB hsym]
  · exact degree_designLeviGraph_inr hB β

/-- The `X × Y` real all-ones matrix `J_{X, Y}`. -/
def allOnesMatrix (X Y : Type*) : Matrix X Y ℝ := Matrix.of fun _ _ ↦ 1

/-- Definitional unfolding of `allOnesMatrix`. -/
theorem allOnesMatrix_def (X Y : Type*) :
    allOnesMatrix X Y = Matrix.of fun _ _ ↦ (1 : ℝ) := by rfl

/-- Entry evaluation of `allOnesMatrix`. -/
@[simp, grind =]
theorem allOnesMatrix_apply {X Y : Type*} (x : X) (y : Y) : allOnesMatrix X Y x y = 1 := by rfl

/-- Transposing `allOnesMatrix X Y` swaps the row and column index types. -/
@[simp, grind =]
theorem allOnesMatrix_transpose (X Y : Type*) :
    (allOnesMatrix X Y)ᵀ = allOnesMatrix Y X := by rfl

/-- The orthogonal complement projector `I - v⁻¹ • J_{X, X}` onto vectors orthogonal to the
all-ones vector. -/
noncomputable def projOrthAllOnes (X : Type*) [DecidableEq X] (v : ℕ) : Matrix X X ℝ :=
  1 - (v : ℝ)⁻¹ • allOnesMatrix X X

/-- Definitional unfolding of `projOrthAllOnes`. -/
theorem projOrthAllOnes_def (X : Type*) [DecidableEq X] (v : ℕ) :
    projOrthAllOnes X v = 1 - (v : ℝ)⁻¹ • allOnesMatrix X X := by rfl

/-- Entry evaluation of `projOrthAllOnes`. -/
@[simp, grind =]
theorem projOrthAllOnes_apply {X : Type*} [DecidableEq X] (v : ℕ) (x y : X) :
    projOrthAllOnes X v x y = (if x = y then 1 else 0) - (v : ℝ)⁻¹ := by
  simp [projOrthAllOnes_def, Matrix.one_apply]

/-- `projOrthAllOnes X v` is symmetric. -/
@[simp, grind =]
theorem projOrthAllOnes_transpose (X : Type*) [DecidableEq X] (v : ℕ) :
    (projOrthAllOnes X v)ᵀ = projOrthAllOnes X v := by
  simp [projOrthAllOnes_def]

/-- Product of two all-ones matrices: `J_{X, Y} * J_{Y, Z} = (Fintype.card Y : ℝ) • J_{X, Z}`. -/
theorem allOnesMatrix_mul_allOnesMatrix {X Y Z : Type*} [Fintype Y] :
    allOnesMatrix X Y * allOnesMatrix Y Z = (Fintype.card Y : ℝ) • allOnesMatrix X Z := by
  ext x z; simp [Matrix.mul_apply]

/-- Idempotency `(I - v⁻¹ J)^2 = I - v⁻¹ J` of `projOrthAllOnes` when `Fintype.card X = v`. -/
theorem projOrthAllOnes_sq {X : Type*} [Fintype X] [DecidableEq X] {v : ℕ}
    (hcard : Fintype.card X = v) :
    projOrthAllOnes X v * projOrthAllOnes X v = projOrthAllOnes X v := by
  simp only [projOrthAllOnes_def, Matrix.mul_sub, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_one,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, allOnesMatrix_mul_allOnesMatrix, hcard]
  have hcoef : (v : ℝ)⁻¹ + (v : ℝ)⁻¹ - (v : ℝ)⁻¹ * ((v : ℝ)⁻¹ * (v : ℝ)) = (v : ℝ)⁻¹ := by
    by_cases hv : (v : ℝ) = 0
    · simp [hv]
    · field_simp; ring
  ext x y
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  linear_combination -hcoef * allOnesMatrix X X x y

/-- Left annihilation `J_{Y, X} * (I - v⁻¹ J_{X, X}) = 0` when `Fintype.card X = v`. -/
theorem allOnesMatrix_mul_projOrthAllOnes {X Y : Type*} [Fintype X] [DecidableEq X] {v : ℕ}
    (hcard : Fintype.card X = v) :
    allOnesMatrix Y X * projOrthAllOnes X v = 0 := by
  rw [projOrthAllOnes_def, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul,
    allOnesMatrix_mul_allOnesMatrix, hcard, smul_smul]
  ext y x
  have hv : (v : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hcard ▸ Fintype.card_pos_iff.mpr ⟨x⟩).ne'
  simp [inv_mul_cancel₀ hv]

/-- Right annihilation `(I - v⁻¹ J_{X, X}) * J_{X, Y} = 0` when `Fintype.card X = v`. -/
theorem projOrthAllOnes_mul_allOnesMatrix {X Y : Type*} [Fintype X] [DecidableEq X] {v : ℕ}
    (hcard : Fintype.card X = v) :
    projOrthAllOnes X v * allOnesMatrix X Y = 0 := by
  have h := congrArg Matrix.transpose (allOnesMatrix_mul_projOrthAllOnes (Y := Y) hcard)
  simpa only [Matrix.transpose_mul, allOnesMatrix_transpose, projOrthAllOnes_transpose,
    Matrix.transpose_zero] using h

/-- Column-sum matrix identity `J_{X, V} * N = k • J_{X, B}` for any `t`-`(v, k, l)`-design. -/
theorem allOnesMatrix_mul_incidenceMatrix {V : Type*} [Fintype V] (X : Type*) {t v k l : ℕ}
    {B : Finset (Finset V)} (hB : B.IsTDesign t v k l) :
    allOnesMatrix X V * designIncidenceMatrix V B = (k : ℝ) • allOnesMatrix X B := by
  ext x β
  rw [Matrix.mul_apply]
  simp only [allOnesMatrix_apply, one_mul, Matrix.smul_apply, smul_eq_mul, mul_one,
    designIncidenceMatrix_def, Configuration.sum_incidenceMatrix_col,
    Finset.pointCount_blockSubtype, hB.card_block β.2]

/-- Row-sum matrix identity `N * J_{B, Y} = r • J_{V, Y}` for any `t`-`(v, k, l)`-design with
`1 ≤ t ≤ v`. -/
theorem incidenceMatrix_mul_allOnesMatrix {V : Type*} [Fintype V] (Y : Type*) {t v k l : ℕ}
    {B : Finset (Finset V)} (hB : B.IsTDesign t v k l) (ht : 1 ≤ t) (htv : t ≤ v) :
    designIncidenceMatrix V B * allOnesMatrix B Y =
      (designReplication t v k l : ℝ) • allOnesMatrix V Y := by
  classical
  ext p y
  rw [Matrix.mul_apply]
  simp only [allOnesMatrix_apply, mul_one, Matrix.smul_apply, smul_eq_mul,
    designIncidenceMatrix_def, Configuration.sum_incidenceMatrix_row,
    Finset.lineCount_blockSubtype_eq_card_filter,
    card_filter_mem_eq_designReplication hB ht htv p]

/-- Transposed column-sum identity `Nᵀ * J_{V, X} = k • J_{B, X}` for any `t`-`(v, k, l)`-design.
-/
theorem incidenceMatrix_transpose_mul_allOnesMatrix {V : Type*} [Fintype V] (X : Type*)
    {t v k l : ℕ} {B : Finset (Finset V)} (hB : B.IsTDesign t v k l) :
    (designIncidenceMatrix V B)ᵀ * allOnesMatrix V X = (k : ℝ) • allOnesMatrix B X := by
  have h := congrArg Matrix.transpose (allOnesMatrix_mul_incidenceMatrix X hB)
  simpa only [Matrix.transpose_mul, allOnesMatrix_transpose, Matrix.transpose_smul] using h

/-- Transposed row-sum identity `J_{Y, B} * Nᵀ = r • J_{Y, V}` for any `t`-`(v, k, l)`-design with
`1 ≤ t ≤ v`. -/
theorem allOnesMatrix_mul_incidenceMatrix_transpose {V : Type*} [Fintype V] (Y : Type*)
    {t v k l : ℕ} {B : Finset (Finset V)} (hB : B.IsTDesign t v k l) (ht : 1 ≤ t) (htv : t ≤ v) :
    allOnesMatrix Y B * (designIncidenceMatrix V B)ᵀ =
      (designReplication t v k l : ℝ) • allOnesMatrix Y V := by
  have h := congrArg Matrix.transpose (incidenceMatrix_mul_allOnesMatrix Y hB ht htv)
  simpa only [Matrix.transpose_mul, allOnesMatrix_transpose, Matrix.transpose_smul] using h

/-- The normalized off-diagonal block
`M = ((v : ℝ) * Real.sqrt (r - λ_2))⁻¹ • (-(k : ℝ) • J_{V, B} + (v : ℝ) • N)` of a symmetric
`t`-design. -/
noncomputable def designOffDiagBlock (V : Type*) (B : Finset (Finset V)) (t v k l : ℕ) :
    Matrix V B ℝ :=
  ((v : ℝ) * Real.sqrt ((designReplication t v k l : ℝ) - (designPairCount t v k l : ℝ)))⁻¹ •
    (-(k : ℝ) • allOnesMatrix V B + (v : ℝ) • designIncidenceMatrix V B)

/-- Definitional unfolding of `designOffDiagBlock`. -/
theorem designOffDiagBlock_def (V : Type*) (B : Finset (Finset V)) (t v k l : ℕ) :
    designOffDiagBlock V B t v k l =
      ((v : ℝ) * Real.sqrt ((designReplication t v k l : ℝ) - (designPairCount t v k l : ℝ)))⁻¹ •
        (-(k : ℝ) • allOnesMatrix V B + (v : ℝ) • designIncidenceMatrix V B) := by rfl

/-- Entry evaluation of `designOffDiagBlock`. -/
@[simp, grind =]
theorem designOffDiagBlock_apply {V : Type*} [DecidableEq V] (B : Finset (Finset V))
    (t v k l : ℕ) (p : V) (β : B) :
    designOffDiagBlock V B t v k l p β =
      ((v : ℝ) * Real.sqrt ((designReplication t v k l : ℝ) - (designPairCount t v k l : ℝ)))⁻¹ *
        (-(k : ℝ) + if p ∈ β then (v : ℝ) else 0) := by
  simp only [designOffDiagBlock_def, Matrix.smul_apply, Matrix.add_apply, allOnesMatrix_apply,
    designIncidenceMatrix_apply, smul_eq_mul]
  split_ifs <;> ring

/-- Left all-ones annihilation `J_{X, V} * M = 0` for `designOffDiagBlock`. -/
theorem allOnesMatrix_mul_designOffDiagBlock {V : Type*} [Fintype V] (X : Type*) {t v k l : ℕ}
    {B : Finset (Finset V)} (hB : B.IsTDesign t v k l) :
    allOnesMatrix X V * designOffDiagBlock V B t v k l = 0 := by
  rw [designOffDiagBlock_def, Matrix.mul_smul, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul,
    allOnesMatrix_mul_allOnesMatrix, hB.card_ground, allOnesMatrix_mul_incidenceMatrix X hB]
  simp only [smul_smul, neg_mul, ← add_smul, mul_comm (v : ℝ) (k : ℝ), neg_add_cancel, zero_smul,
    smul_zero]

/-- Right all-ones annihilation `M * J_{B, Y} = 0` for any symmetric `t`-design
(`2 ≤ t ≤ v`, `#B = v`). -/
theorem designOffDiagBlock_mul_allOnesMatrix {V : Type*} [Fintype V] (Y : Type*) {t v k l : ℕ}
    {B : Finset (Finset V)} (ht : 2 ≤ t) (htv : t ≤ v) (hB : B.IsTDesign t v k l)
    (hsym : #B = v) :
    designOffDiagBlock V B t v k l * allOnesMatrix B Y = 0 := by
  have hr := symmetric_replication_eq_blockSize ht htv hB hsym
  rw [designOffDiagBlock_def, Matrix.smul_mul, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul,
    allOnesMatrix_mul_allOnesMatrix, Fintype.card_coe, hsym,
    incidenceMatrix_mul_allOnesMatrix Y hB (by omega) htv, hr]
  simp only [smul_smul, neg_mul, ← add_smul, mul_comm (v : ℝ) (k : ℝ), neg_add_cancel, zero_smul,
    smul_zero]

/-- Transposed left all-ones annihilation `Mᵀ * J_{V, X} = 0`. -/
theorem designOffDiagBlock_transpose_mul_allOnesMatrix {V : Type*} [Fintype V] (X : Type*)
    {t v k l : ℕ} {B : Finset (Finset V)} (hB : B.IsTDesign t v k l) :
    (designOffDiagBlock V B t v k l)ᵀ * allOnesMatrix V X = 0 := by
  have h := congrArg Matrix.transpose (allOnesMatrix_mul_designOffDiagBlock X hB)
  simpa only [Matrix.transpose_mul, allOnesMatrix_transpose, Matrix.transpose_zero] using h

/-- Transposed right all-ones annihilation `J_{Y, B} * Mᵀ = 0` for any symmetric `t`-design
(`2 ≤ t ≤ v`, `#B = v`). -/
theorem allOnesMatrix_mul_designOffDiagBlock_transpose {V : Type*} [Fintype V] (Y : Type*)
    {t v k l : ℕ} {B : Finset (Finset V)} (ht : 2 ≤ t) (htv : t ≤ v) (hB : B.IsTDesign t v k l)
    (hsym : #B = v) :
    allOnesMatrix Y B * (designOffDiagBlock V B t v k l)ᵀ = 0 := by
  have h := congrArg Matrix.transpose (designOffDiagBlock_mul_allOnesMatrix Y ht htv hB hsym)
  simpa only [Matrix.transpose_mul, allOnesMatrix_transpose, Matrix.transpose_zero] using h

private lemma gram_rhs_eq_smul_one_add_smul_allOnes {X : Type*} [DecidableEq X]
    {V : Type*} [Fintype V] {t v k l : ℕ} {B : Finset (Finset V)}
    (ht : 2 ≤ t) (htv : t ≤ v) (hB : B.IsTDesign t v k l) (hsym : #B = v) :
    ((designReplication t v k l : ℝ) - (designPairCount t v k l : ℝ)) • projOrthAllOnes X v +
        ((k : ℝ) ^ 2 / (v : ℝ)) • allOnesMatrix X X =
      ((k : ℝ) - (designPairCount t v k l : ℝ)) • (1 : Matrix X X ℝ) +
        (designPairCount t v k l : ℝ) • allOnesMatrix X X := by
  have hr := symmetric_replication_eq_blockSize ht htv hB hsym
  have hv3 := (symmetric_two_le_blockSize ht htv hB hsym).2
  have hv_ne : (v : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsq := (symmetric_sq_sub_eq ht htv hB hsym).1
  rw [hr] at hsq ⊢
  rw [projOrthAllOnes_def, smul_sub, smul_smul, sub_add_eq_add_sub, add_comm,
    add_sub_right_comm, ← sub_smul]
  have hcoef : (k : ℝ) ^ 2 / (v : ℝ) -
      ((k : ℝ) - (designPairCount t v k l : ℝ)) * (v : ℝ)⁻¹ =
      (designPairCount t v k l : ℝ) := by field_simp; linarith
  rw [hcoef, add_comm]

/-- Block-intersection Gram identity `Nᵀ * N = (r - λ_2) • (I - v⁻¹ J) + (k^2 / v) • J` for a
symmetric `t`-design (`2 ≤ t ≤ v`, `#B = v`). -/
theorem incidenceMatrix_transpose_mul_incidenceMatrix {V : Type*} [Fintype V] [DecidableEq V]
    {t v k l : ℕ} {B : Finset (Finset V)} (ht : 2 ≤ t) (htv : t ≤ v) (hB : B.IsTDesign t v k l)
    (hsym : #B = v) :
    (designIncidenceMatrix V B)ᵀ * designIncidenceMatrix V B =
      ((designReplication t v k l : ℝ) - (designPairCount t v k l : ℝ)) • projOrthAllOnes B v +
        ((k : ℝ) ^ 2 / (v : ℝ)) • allOnesMatrix B B := by
  rw [gram_rhs_eq_smul_one_add_smul_allOnes ht htv hB hsym]
  have hSymBIBD := symmetric_isSymmetricBIBD ht htv hB hsym
  rw [← designPairCount_def] at hSymBIBD
  have hkv := symmetric_blockSize_lt_card_ground ht htv hB hsym
  ext β₁ β₂
  rw [designIncidenceMatrix_def, Configuration.incidenceMatrix_transpose_mul_apply,
    Finset.blockInterCount_blockSubtype_eq_card_inter]
  rcases eq_or_ne β₁ β₂ with rfl | hne
  · simp [hB.card_block β₁.2]
  · rw [hSymBIBD.card_inter_eq hkv β₁.2 β₂.2 (Subtype.coe_ne_coe.mpr hne)]; simp [hne]

/-- Point-pair Gram identity `N * Nᵀ = (r - λ_2) • (I - v⁻¹ J) + (k^2 / v) • J` for a symmetric
`t`-design (`2 ≤ t ≤ v`, `#B = v`). -/
theorem incidenceMatrix_mul_incidenceMatrix_transpose {V : Type*} [Fintype V] [DecidableEq V]
    {t v k l : ℕ} {B : Finset (Finset V)} (ht : 2 ≤ t) (htv : t ≤ v) (hB : B.IsTDesign t v k l)
    (hsym : #B = v) :
    designIncidenceMatrix V B * (designIncidenceMatrix V B)ᵀ =
      ((designReplication t v k l : ℝ) - (designPairCount t v k l : ℝ)) • projOrthAllOnes V v +
        ((k : ℝ) ^ 2 / (v : ℝ)) • allOnesMatrix V V := by
  rw [gram_rhs_eq_smul_one_add_smul_allOnes ht htv hB hsym]
  have hSymBIBD := symmetric_isSymmetricBIBD ht htv hB hsym
  have : Configuration.IsBlockDesign V B k (designPairCount t v k l) :=
    hSymBIBD.isBIBD.configurationIsBlockDesign
  have : Configuration.IsPointRegular V B k :=
    (hSymBIBD.configurationIsSymmetricConfig (by omega : 2 ≤ v)).toIsPointRegular
  rw [designIncidenceMatrix_def,
    Configuration.incidenceMatrix_mul_transpose_eq ℝ V B (r := k) (m := designPairCount t v k l),
    allOnesMatrix_def]

private lemma offDiagBlock_sq_aux {X : Type*} [DecidableEq X] (v k lam : ℕ) (hv : (v : ℝ) ≠ 0)
    (hdiff : 0 < (k : ℝ) - (lam : ℝ)) :
    let s : ℝ := (v : ℝ) * Real.sqrt ((k : ℝ) - (lam : ℝ))
    (s⁻¹ * s⁻¹ * -(k : ℝ) * -(k : ℝ) * (v : ℝ)) • allOnesMatrix X X +
      (s⁻¹ * s⁻¹ * -(k : ℝ) * (v : ℝ) * (k : ℝ)) • allOnesMatrix X X +
      ((s⁻¹ * s⁻¹ * (v : ℝ) * -(k : ℝ) * (k : ℝ)) • allOnesMatrix X X +
        ((s⁻¹ * s⁻¹ * (v : ℝ) * (v : ℝ) * ((k : ℝ) - (lam : ℝ))) • projOrthAllOnes X v +
          (s⁻¹ * s⁻¹ * (v : ℝ) * (v : ℝ) * ((k : ℝ) ^ 2 / (v : ℝ))) • allOnesMatrix X X)) =
      projOrthAllOnes X v := by
  intro s
  have hsqrt_sq : Real.sqrt ((k : ℝ) - (lam : ℝ)) ^ 2 = (k : ℝ) - (lam : ℝ) :=
    Real.sq_sqrt hdiff.le
  have hdiff_ne : (k : ℝ) - (lam : ℝ) ≠ 0 := hdiff.ne'
  have hs_sq : s * s = (v : ℝ) ^ 2 * ((k : ℝ) - (lam : ℝ)) := by
    dsimp [s]; rw [← sq, mul_pow, hsqrt_sq]
  have hP : s⁻¹ * s⁻¹ * (v : ℝ) * (v : ℝ) * ((k : ℝ) - (lam : ℝ)) = 1 := by
    rw [mul_assoc (s⁻¹ * s⁻¹), mul_assoc (s⁻¹ * s⁻¹), ← mul_inv, hs_sq]; field_simp
  have hJ : s⁻¹ * s⁻¹ * -(k : ℝ) * -(k : ℝ) * (v : ℝ) +
      s⁻¹ * s⁻¹ * -(k : ℝ) * (v : ℝ) * (k : ℝ) +
      s⁻¹ * s⁻¹ * (v : ℝ) * -(k : ℝ) * (k : ℝ) +
      s⁻¹ * s⁻¹ * (v : ℝ) * (v : ℝ) * ((k : ℝ) ^ 2 / (v : ℝ)) = 0 := by
    field_simp; ring
  rw [hP, one_smul]
  have hrearr : ∀ a b c d e : Matrix X X ℝ, (a + b) + (c + (d + e)) = d + (a + b + c + e) :=
    fun a b c d e ↦ by abel
  rw [hrearr, ← add_smul, ← add_smul, ← add_smul, hJ, zero_smul, add_zero]

/-- Normalized Gram identity `M * Mᵀ = I_V - v⁻¹ J_V` for a symmetric `t`-design
(`2 ≤ t ≤ v`, `#B = v`). -/
theorem designOffDiagBlock_mul_transpose {V : Type*} [Fintype V] [DecidableEq V] {t v k l : ℕ}
    {B : Finset (Finset V)} (ht : 2 ≤ t) (htv : t ≤ v) (hB : B.IsTDesign t v k l)
    (hsym : #B = v) :
    designOffDiagBlock V B t v k l * (designOffDiagBlock V B t v k l)ᵀ = projOrthAllOnes V v := by
  have hr := symmetric_replication_eq_blockSize ht htv hB hsym
  have hv3 := (symmetric_two_le_blockSize ht htv hB hsym).2
  have hv_ne : (v : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hdiff_pos := symmetric_sub_pairCount_pos ht htv hB hsym
  rw [designOffDiagBlock_def, Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_smul,
    Matrix.transpose_smul, allOnesMatrix_transpose, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
    allOnesMatrix_mul_allOnesMatrix, Fintype.card_coe, hsym,
    allOnesMatrix_mul_incidenceMatrix_transpose V hB (by omega) htv,
    incidenceMatrix_mul_allOnesMatrix V hB (by omega) htv,
    incidenceMatrix_mul_incidenceMatrix_transpose ht htv hB hsym]
  simp only [smul_add, smul_smul, hr, ← mul_assoc]
  exact offDiagBlock_sq_aux (X := V) v k (designPairCount t v k l) hv_ne
    (by simpa [hr] using hdiff_pos)

/-- Normalized transposed Gram identity `Mᵀ * M = I_B - v⁻¹ J_B` for a symmetric `t`-design
(`2 ≤ t ≤ v`, `#B = v`). -/
theorem designOffDiagBlock_transpose_mul {V : Type*} [Fintype V] [DecidableEq V] {t v k l : ℕ}
    {B : Finset (Finset V)} (ht : 2 ≤ t) (htv : t ≤ v) (hB : B.IsTDesign t v k l)
    (hsym : #B = v) :
    (designOffDiagBlock V B t v k l)ᵀ * designOffDiagBlock V B t v k l = projOrthAllOnes B v := by
  have hr := symmetric_replication_eq_blockSize ht htv hB hsym
  have hv3 := (symmetric_two_le_blockSize ht htv hB hsym).2
  have hv_ne : (v : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hdiff_pos := symmetric_sub_pairCount_pos ht htv hB hsym
  rw [designOffDiagBlock_def, Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_smul,
    Matrix.transpose_smul, allOnesMatrix_transpose, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
    allOnesMatrix_mul_allOnesMatrix, hB.card_ground, allOnesMatrix_mul_incidenceMatrix B hB,
    incidenceMatrix_transpose_mul_allOnesMatrix B hB,
    incidenceMatrix_transpose_mul_incidenceMatrix ht htv hB hsym]
  simp only [smul_add, smul_smul, hr, ← mul_assoc]
  exact offDiagBlock_sq_aux (X := B) v k (designPairCount t v k l) hv_ne
    (by simpa [hr] using hdiff_pos)

end BlockMatrixIdentities

/-! ### 3. Spectral Idempotents, Completeness, Spectral Decomposition, and Quantum Walk -/

section SpectralDecompositionTheorem

/-- The four distinct real eigenvalues of the Levi incidence graph of a symmetric `t`-design,
ordered strictly from highest to lowest: `![k, √(r - λ_2), -√(r - λ_2), -k]`. -/
noncomputable def designEigenvalue (t v k l : ℕ) : Fin 4 → ℝ :=
  ![(k : ℝ),
    Real.sqrt ((designReplication t v k l : ℝ) - (designPairCount t v k l : ℝ)),
    -Real.sqrt ((designReplication t v k l : ℝ) - (designPairCount t v k l : ℝ)),
    -(k : ℝ)]

/-- Definitional unfolding of `designEigenvalue`. -/
theorem designEigenvalue_def (t v k l : ℕ) :
    designEigenvalue t v k l =
      ![(k : ℝ),
        Real.sqrt ((designReplication t v k l : ℝ) - (designPairCount t v k l : ℝ)),
        -Real.sqrt ((designReplication t v k l : ℝ) - (designPairCount t v k l : ℝ)),
        -(k : ℝ)] := by rfl

/-- Highest eigenvalue `designEigenvalue t v k l 0 = k`. -/
@[simp, grind =]
theorem designEigenvalue_zero (t v k l : ℕ) : designEigenvalue t v k l 0 = (k : ℝ) := by rfl

/-- Second highest eigenvalue `designEigenvalue t v k l 1 = √(r - λ_2)`. -/
@[simp, grind =]
theorem designEigenvalue_one (t v k l : ℕ) :
    designEigenvalue t v k l 1 =
      Real.sqrt ((designReplication t v k l : ℝ) - (designPairCount t v k l : ℝ)) := by rfl

/-- Second lowest eigenvalue `designEigenvalue t v k l 2 = -√(r - λ_2)`. -/
@[simp, grind =]
theorem designEigenvalue_two (t v k l : ℕ) :
    designEigenvalue t v k l 2 =
      -Real.sqrt ((designReplication t v k l : ℝ) - (designPairCount t v k l : ℝ)) := by rfl

/-- Lowest eigenvalue `designEigenvalue t v k l 3 = -k`. -/
@[simp, grind =]
theorem designEigenvalue_three (t v k l : ℕ) : designEigenvalue t v k l 3 = -(k : ℝ) := by rfl

private lemma fin4_cases {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3)
    (i : Fin 4) : P i := by
  rcases i with ⟨_ | _ | _ | _ | n, hn⟩
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · omega

/-- For any symmetric `t`-design (`2 ≤ t ≤ v`, `#B = v`), the four eigenvalues in
`designEigenvalue t v k l` are strictly decreasing: `k > √(r - λ_2) > -√(r - λ_2) > -k`. -/
theorem strictAnti_designEigenvalue {V : Type*} [Fintype V] {t v k l : ℕ}
    {B : Finset (Finset V)} (ht : 2 ≤ t) (htv : t ≤ v) (hB : B.IsTDesign t v k l)
    (hsym : #B = v) :
    StrictAnti (designEigenvalue t v k l) := by
  have hk2 := (symmetric_two_le_blockSize ht htv hB hsym).1
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrt_pos := Real.sqrt_pos.mpr (symmetric_sub_pairCount_pos ht htv hB hsym)
  have hsqrt_lt := (symmetric_sq_sub_eq ht htv hB hsym).2.2
  intro a b hab
  induction a using fin4_cases <;> induction b using fin4_cases <;>
    (try exact absurd hab (by decide)) <;> simp only [designEigenvalue_zero, designEigenvalue_one,
      designEigenvalue_two, designEigenvalue_three]
  · exact hsqrt_lt
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith

/-- In particular, `designEigenvalue t v k l` is injective (all four eigenvalues are distinct). -/
theorem injective_designEigenvalue {V : Type*} [Fintype V] {t v k l : ℕ}
    {B : Finset (Finset V)} (ht : 2 ≤ t) (htv : t ≤ v) (hB : B.IsTDesign t v k l)
    (hsym : #B = v) :
    Function.Injective (designEigenvalue t v k l) :=
  (strictAnti_designEigenvalue ht htv hB hsym).injective

/-- Spectral projector `E_k = (2v)⁻¹ • fromBlocks J J J J` onto the `k`-eigenspace. -/
noncomputable def projTop (V : Type*) (B : Finset (Finset V)) (v : ℕ) :
    Matrix (V ⊕ B) (V ⊕ B) ℝ :=
  (2 * (v : ℝ))⁻¹ • Matrix.fromBlocks
    (allOnesMatrix V V) (allOnesMatrix V B) (allOnesMatrix B V) (allOnesMatrix B B)

/-- Definitional unfolding of `projTop`. -/
theorem projTop_def (V : Type*) (B : Finset (Finset V)) (v : ℕ) :
    projTop V B v = (2 * (v : ℝ))⁻¹ • Matrix.fromBlocks
      (allOnesMatrix V V) (allOnesMatrix V B) (allOnesMatrix B V) (allOnesMatrix B B) := by rfl

@[simp, grind =]
theorem projTop_apply_inl_inl (V : Type*) (B : Finset (Finset V)) (v : ℕ) (p₁ p₂ : V) :
    projTop V B v (Sum.inl p₁) (Sum.inl p₂) = (2 * (v : ℝ))⁻¹ := by simp [projTop_def]

@[simp, grind =]
theorem projTop_apply_inl_inr (V : Type*) (B : Finset (Finset V)) (v : ℕ) (p : V) (β : B) :
    projTop V B v (Sum.inl p) (Sum.inr β) = (2 * (v : ℝ))⁻¹ := by simp [projTop_def]

@[simp, grind =]
theorem projTop_apply_inr_inl (V : Type*) (B : Finset (Finset V)) (v : ℕ) (β : B) (p : V) :
    projTop V B v (Sum.inr β) (Sum.inl p) = (2 * (v : ℝ))⁻¹ := by simp [projTop_def]

@[simp, grind =]
theorem projTop_apply_inr_inr (V : Type*) (B : Finset (Finset V)) (v : ℕ) (β₁ β₂ : B) :
    projTop V B v (Sum.inr β₁) (Sum.inr β₂) = (2 * (v : ℝ))⁻¹ := by simp [projTop_def]

/-- Spectral projector `E_{√(r - λ_2)} = 2⁻¹ • fromBlocks (I - v⁻¹ J) M Mᵀ (I - v⁻¹ J)`. -/
noncomputable def projMid (V : Type*) [DecidableEq V] (B : Finset (Finset V)) (t v k l : ℕ) :
    Matrix (V ⊕ B) (V ⊕ B) ℝ :=
  (2 : ℝ)⁻¹ • Matrix.fromBlocks (projOrthAllOnes V v) (designOffDiagBlock V B t v k l)
    (designOffDiagBlock V B t v k l)ᵀ (projOrthAllOnes B v)

/-- Definitional unfolding of `projMid`. -/
theorem projMid_def (V : Type*) [DecidableEq V] (B : Finset (Finset V)) (t v k l : ℕ) :
    projMid V B t v k l = (2 : ℝ)⁻¹ • Matrix.fromBlocks (projOrthAllOnes V v)
      (designOffDiagBlock V B t v k l) (designOffDiagBlock V B t v k l)ᵀ
      (projOrthAllOnes B v) := by rfl

@[simp, grind =]
theorem projMid_apply_inl_inl (V : Type*) [DecidableEq V] (B : Finset (Finset V)) (t v k l : ℕ)
    (p₁ p₂ : V) :
    projMid V B t v k l (Sum.inl p₁) (Sum.inl p₂) =
      (2 : ℝ)⁻¹ * projOrthAllOnes V v p₁ p₂ := by simp [projMid_def]

@[simp, grind =]
theorem projMid_apply_inl_inr (V : Type*) [DecidableEq V] (B : Finset (Finset V)) (t v k l : ℕ)
    (p : V) (β : B) :
    projMid V B t v k l (Sum.inl p) (Sum.inr β) =
      (2 : ℝ)⁻¹ * designOffDiagBlock V B t v k l p β := by simp [projMid_def]

@[simp, grind =]
theorem projMid_apply_inr_inl (V : Type*) [DecidableEq V] (B : Finset (Finset V)) (t v k l : ℕ)
    (β : B) (p : V) :
    projMid V B t v k l (Sum.inr β) (Sum.inl p) =
      (2 : ℝ)⁻¹ * designOffDiagBlock V B t v k l p β := by simp [projMid_def]

@[simp, grind =]
theorem projMid_apply_inr_inr (V : Type*) [DecidableEq V] (B : Finset (Finset V)) (t v k l : ℕ)
    (β₁ β₂ : B) :
    projMid V B t v k l (Sum.inr β₁) (Sum.inr β₂) =
      (2 : ℝ)⁻¹ * projOrthAllOnes B v β₁ β₂ := by simp [projMid_def]

/-- Spectral projector `E_{-√(r - λ_2)} = 2⁻¹ • fromBlocks (I - v⁻¹ J) (-M) (-Mᵀ) (I - v⁻¹ J)`. -/
noncomputable def projNegMid (V : Type*) [DecidableEq V] (B : Finset (Finset V)) (t v k l : ℕ) :
    Matrix (V ⊕ B) (V ⊕ B) ℝ :=
  (2 : ℝ)⁻¹ • Matrix.fromBlocks (projOrthAllOnes V v) (-designOffDiagBlock V B t v k l)
    (-(designOffDiagBlock V B t v k l)ᵀ) (projOrthAllOnes B v)

/-- Definitional unfolding of `projNegMid`. -/
theorem projNegMid_def (V : Type*) [DecidableEq V] (B : Finset (Finset V)) (t v k l : ℕ) :
    projNegMid V B t v k l = (2 : ℝ)⁻¹ • Matrix.fromBlocks (projOrthAllOnes V v)
      (-designOffDiagBlock V B t v k l) (-(designOffDiagBlock V B t v k l)ᵀ)
      (projOrthAllOnes B v) := by rfl

@[simp, grind =]
theorem projNegMid_apply_inl_inl (V : Type*) [DecidableEq V] (B : Finset (Finset V))
    (t v k l : ℕ) (p₁ p₂ : V) :
    projNegMid V B t v k l (Sum.inl p₁) (Sum.inl p₂) =
      (2 : ℝ)⁻¹ * projOrthAllOnes V v p₁ p₂ := by simp [projNegMid_def]

@[simp, grind =]
theorem projNegMid_apply_inl_inr (V : Type*) [DecidableEq V] (B : Finset (Finset V))
    (t v k l : ℕ) (p : V) (β : B) :
    projNegMid V B t v k l (Sum.inl p) (Sum.inr β) =
      -(2 : ℝ)⁻¹ * designOffDiagBlock V B t v k l p β := by simp [projNegMid_def]

@[simp, grind =]
theorem projNegMid_apply_inr_inl (V : Type*) [DecidableEq V] (B : Finset (Finset V))
    (t v k l : ℕ) (β : B) (p : V) :
    projNegMid V B t v k l (Sum.inr β) (Sum.inl p) =
      -(2 : ℝ)⁻¹ * designOffDiagBlock V B t v k l p β := by simp [projNegMid_def]

@[simp, grind =]
theorem projNegMid_apply_inr_inr (V : Type*) [DecidableEq V] (B : Finset (Finset V))
    (t v k l : ℕ) (β₁ β₂ : B) :
    projNegMid V B t v k l (Sum.inr β₁) (Sum.inr β₂) =
      (2 : ℝ)⁻¹ * projOrthAllOnes B v β₁ β₂ := by simp [projNegMid_def]

/-- Spectral projector `E_{-k} = (2v)⁻¹ • fromBlocks J (-J) (-J) J` onto the `(-k)`-eigenspace. -/
noncomputable def projNegTop (V : Type*) (B : Finset (Finset V)) (v : ℕ) :
    Matrix (V ⊕ B) (V ⊕ B) ℝ :=
  (2 * (v : ℝ))⁻¹ • Matrix.fromBlocks
    (allOnesMatrix V V) (-allOnesMatrix V B) (-allOnesMatrix B V) (allOnesMatrix B B)

/-- Definitional unfolding of `projNegTop`. -/
theorem projNegTop_def (V : Type*) (B : Finset (Finset V)) (v : ℕ) :
    projNegTop V B v = (2 * (v : ℝ))⁻¹ • Matrix.fromBlocks
      (allOnesMatrix V V) (-allOnesMatrix V B) (-allOnesMatrix B V) (allOnesMatrix B B) := by rfl

@[simp, grind =]
theorem projNegTop_apply_inl_inl (V : Type*) (B : Finset (Finset V)) (v : ℕ) (p₁ p₂ : V) :
    projNegTop V B v (Sum.inl p₁) (Sum.inl p₂) = (2 * (v : ℝ))⁻¹ := by simp [projNegTop_def]

@[simp, grind =]
theorem projNegTop_apply_inl_inr (V : Type*) (B : Finset (Finset V)) (v : ℕ) (p : V) (β : B) :
    projNegTop V B v (Sum.inl p) (Sum.inr β) = -(2 * (v : ℝ))⁻¹ := by simp [projNegTop_def]

@[simp, grind =]
theorem projNegTop_apply_inr_inl (V : Type*) (B : Finset (Finset V)) (v : ℕ) (β : B) (p : V) :
    projNegTop V B v (Sum.inr β) (Sum.inl p) = -(2 * (v : ℝ))⁻¹ := by simp [projNegTop_def]

@[simp, grind =]
theorem projNegTop_apply_inr_inr (V : Type*) (B : Finset (Finset V)) (v : ℕ) (β₁ β₂ : B) :
    projNegTop V B v (Sum.inr β₁) (Sum.inr β₂) = (2 * (v : ℝ))⁻¹ := by simp [projNegTop_def]

/-- The four orthogonal spectral projectors indexed by `Fin 4` matching `designEigenvalue`. -/
noncomputable def designSpectralProj (V : Type*) [DecidableEq V] (B : Finset (Finset V))
    (t v k l : ℕ) : Fin 4 → Matrix (V ⊕ B) (V ⊕ B) ℝ
  | 0 => projTop V B v
  | 1 => projMid V B t v k l
  | 2 => projNegMid V B t v k l
  | 3 => projNegTop V B v

@[simp, grind =]
theorem designSpectralProj_zero (V : Type*) [DecidableEq V] (B : Finset (Finset V))
    (t v k l : ℕ) : designSpectralProj V B t v k l 0 = projTop V B v := by rfl

@[simp, grind =]
theorem designSpectralProj_one (V : Type*) [DecidableEq V] (B : Finset (Finset V))
    (t v k l : ℕ) : designSpectralProj V B t v k l 1 = projMid V B t v k l := by rfl

@[simp, grind =]
theorem designSpectralProj_two (V : Type*) [DecidableEq V] (B : Finset (Finset V))
    (t v k l : ℕ) : designSpectralProj V B t v k l 2 = projNegMid V B t v k l := by rfl

@[simp, grind =]
theorem designSpectralProj_three (V : Type*) [DecidableEq V] (B : Finset (Finset V))
    (t v k l : ℕ) : designSpectralProj V B t v k l 3 = projNegTop V B v := by rfl

/-- Each spectral projector `designSpectralProj V B t v k l i` is symmetric. -/
theorem designSpectralProj_transpose {V : Type*} [DecidableEq V] (B : Finset (Finset V))
    (t v k l : ℕ) (i : Fin 4) :
    (designSpectralProj V B t v k l i)ᵀ = designSpectralProj V B t v k l i := by
  fin_cases i <;>
    simp [projTop_def, projMid_def, projNegMid_def, projNegTop_def, Matrix.fromBlocks_transpose]

/-- Each spectral projector `designSpectralProj V B t v k l i` satisfies `Matrix.IsSymm`. -/
theorem designSpectralProj_isSymm {V : Type*} [DecidableEq V] (B : Finset (Finset V))
    (t v k l : ℕ) (i : Fin 4) :
    (designSpectralProj V B t v k l i).IsSymm :=
  designSpectralProj_transpose B t v k l i

private lemma projOrthAllOnes_mul_designOffDiagBlock {V : Type*} [Fintype V] [DecidableEq V]
    {t v k l : ℕ} {B : Finset (Finset V)} (hB : B.IsTDesign t v k l) :
    projOrthAllOnes V v * designOffDiagBlock V B t v k l = designOffDiagBlock V B t v k l := by
  rw [projOrthAllOnes_def, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul,
    allOnesMatrix_mul_designOffDiagBlock V hB, smul_zero, sub_zero]

private lemma designOffDiagBlock_mul_projOrthAllOnes {V : Type*} [Fintype V] [DecidableEq V]
    {t v k l : ℕ} {B : Finset (Finset V)} (ht : 2 ≤ t) (htv : t ≤ v) (hB : B.IsTDesign t v k l)
    (hsym : #B = v) :
    designOffDiagBlock V B t v k l * projOrthAllOnes B v = designOffDiagBlock V B t v k l := by
  rw [projOrthAllOnes_def, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul,
    designOffDiagBlock_mul_allOnesMatrix B ht htv hB hsym, smul_zero, sub_zero]

private lemma designOffDiagBlock_transpose_mul_projOrthAllOnes {V : Type*} [Fintype V]
    [DecidableEq V] {t v k l : ℕ} {B : Finset (Finset V)} (hB : B.IsTDesign t v k l) :
    (designOffDiagBlock V B t v k l)ᵀ * projOrthAllOnes V v =
      (designOffDiagBlock V B t v k l)ᵀ := by
  have h := congrArg Matrix.transpose (projOrthAllOnes_mul_designOffDiagBlock hB)
  simpa only [Matrix.transpose_mul, projOrthAllOnes_transpose] using h

private lemma projOrthAllOnes_mul_designOffDiagBlock_transpose {V : Type*} [Fintype V]
    [DecidableEq V] {t v k l : ℕ} {B : Finset (Finset V)} (ht : 2 ≤ t) (htv : t ≤ v)
    (hB : B.IsTDesign t v k l) (hsym : #B = v) :
    projOrthAllOnes B v * (designOffDiagBlock V B t v k l)ᵀ =
      (designOffDiagBlock V B t v k l)ᵀ := by
  have h := congrArg Matrix.transpose (designOffDiagBlock_mul_projOrthAllOnes ht htv hB hsym)
  simpa only [Matrix.transpose_mul, projOrthAllOnes_transpose] using h

private lemma inv_two_mul_sq_mul {v : ℝ} (hv : v ≠ 0) :
    (2 * v)⁻¹ * (2 * v)⁻¹ * (2 * v) = (2 * v)⁻¹ := by field_simp

/-- Idempotency of the spectral projectors: `E_i * E_i = E_i` for every `i : Fin 4`. -/
theorem designSpectralProj_mul_self {V : Type*} [Fintype V] [DecidableEq V] {t v k l : ℕ}
    {B : Finset (Finset V)} (ht : 2 ≤ t) (htv : t ≤ v) (hB : B.IsTDesign t v k l)
    (hsym : #B = v) (i : Fin 4) :
    designSpectralProj V B t v k l i * designSpectralProj V B t v k l i =
      designSpectralProj V B t v k l i := by
  have hv3 := (symmetric_two_le_blockSize ht htv hB hsym).2
  have hv_ne : (v : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcardV : Fintype.card V = v := hB.card_ground
  have hcardB : Fintype.card B = v := (Fintype.card_coe B).trans hsym
  have hsqV := projOrthAllOnes_sq hcardV
  have hsqB := projOrthAllOnes_sq hcardB
  have hMMt := designOffDiagBlock_mul_transpose ht htv hB hsym
  have hMtM := designOffDiagBlock_transpose_mul ht htv hB hsym
  have hPM := projOrthAllOnes_mul_designOffDiagBlock hB
  have hMP := designOffDiagBlock_mul_projOrthAllOnes ht htv hB hsym
  have hMtP := designOffDiagBlock_transpose_mul_projOrthAllOnes hB
  have hPMt := projOrthAllOnes_mul_designOffDiagBlock_transpose ht htv hB hsym
  induction i using fin4_cases
  · rw [designSpectralProj_zero, projTop_def, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Matrix.fromBlocks_multiply]
    simp only [allOnesMatrix_mul_allOnesMatrix, hcardV, hcardB, ← two_smul ℝ, smul_smul]
    rw [← Matrix.fromBlocks_smul, smul_smul, inv_two_mul_sq_mul hv_ne]
  · rw [designSpectralProj_one, projMid_def, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Matrix.fromBlocks_multiply, hsqV, hsqB, hMMt, hMtM, hPM, hMP, hMtP, hPMt]
    simp only [← two_smul ℝ, ← Matrix.fromBlocks_smul, smul_smul]
    norm_num
  · rw [designSpectralProj_two, projNegMid_def, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Matrix.fromBlocks_multiply]
    simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, hsqV, hsqB, hMMt, hMtM, hPM, hMP, hMtP,
      hPMt, ← two_smul ℝ, ← Matrix.fromBlocks_smul, smul_smul]
    norm_num
  · rw [designSpectralProj_three, projNegTop_def, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Matrix.fromBlocks_multiply]
    simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, allOnesMatrix_mul_allOnesMatrix, hcardV,
      hcardB, ← two_smul ℝ, ← smul_neg, smul_smul]
    rw [← Matrix.fromBlocks_smul, smul_smul, inv_two_mul_sq_mul hv_ne]

private lemma mul_eq_zero_of_symm_mul_eq_zero {W : Type*} [Fintype W] {A B : Matrix W W ℝ}
    (hA : Aᵀ = A) (hB : Bᵀ = B) (hAB : A * B = 0) : B * A = 0 := by
  have h := congrArg Matrix.transpose hAB
  rwa [Matrix.transpose_mul, hA, hB, Matrix.transpose_zero] at h

/-- Mutual orthogonality of the spectral projectors: `E_i * E_j = 0` for all distinct `i ≠ j` in
`Fin 4`. -/
theorem designSpectralProj_mul_of_ne {V : Type*} [Fintype V] [DecidableEq V] {t v k l : ℕ}
    {B : Finset (Finset V)} (ht : 2 ≤ t) (htv : t ≤ v) (hB : B.IsTDesign t v k l)
    (hsym : #B = v) {i₁ i₂ : Fin 4} (hne : i₁ ≠ i₂) :
    designSpectralProj V B t v k l i₁ * designSpectralProj V B t v k l i₂ = 0 := by
  have hcardV : Fintype.card V = v := hB.card_ground
  have hcardB : Fintype.card B = v := (Fintype.card_coe B).trans hsym
  have hsqV := projOrthAllOnes_sq hcardV
  have hsqB := projOrthAllOnes_sq hcardB
  have hMMt := designOffDiagBlock_mul_transpose ht htv hB hsym
  have hMtM := designOffDiagBlock_transpose_mul ht htv hB hsym
  have hPM := projOrthAllOnes_mul_designOffDiagBlock hB
  have hMP := designOffDiagBlock_mul_projOrthAllOnes ht htv hB hsym
  have hMtP := designOffDiagBlock_transpose_mul_projOrthAllOnes hB
  have hPMt := projOrthAllOnes_mul_designOffDiagBlock_transpose ht htv hB hsym
  have hsymm : ∀ i, (designSpectralProj V B t v k l i)ᵀ = designSpectralProj V B t v k l i :=
    designSpectralProj_transpose B t v k l
  have h01 : projTop V B v * projMid V B t v k l = 0 := by
    rw [projTop_def, projMid_def, Matrix.smul_mul, Matrix.mul_smul, Matrix.fromBlocks_multiply]
    simp only [allOnesMatrix_mul_projOrthAllOnes hcardV, allOnesMatrix_mul_projOrthAllOnes hcardB,
      allOnesMatrix_mul_designOffDiagBlock_transpose _ ht htv hB hsym,
      allOnesMatrix_mul_designOffDiagBlock _ hB, add_zero, Matrix.fromBlocks_zero, smul_zero]
  have h02 : projTop V B v * projNegMid V B t v k l = 0 := by
    rw [projTop_def, projNegMid_def, Matrix.smul_mul, Matrix.mul_smul, Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_neg, allOnesMatrix_mul_projOrthAllOnes hcardV,
      allOnesMatrix_mul_projOrthAllOnes hcardB,
      allOnesMatrix_mul_designOffDiagBlock_transpose _ ht htv hB hsym,
      allOnesMatrix_mul_designOffDiagBlock _ hB, neg_zero, add_zero,
      Matrix.fromBlocks_zero, smul_zero]
  have h03 : projTop V B v * projNegTop V B v = 0 := by
    rw [projTop_def, projNegTop_def, Matrix.smul_mul, Matrix.mul_smul, Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_neg, allOnesMatrix_mul_allOnesMatrix, hcardV, hcardB,
      add_neg_cancel, neg_add_cancel, Matrix.fromBlocks_zero, smul_zero]
  have h12 : projMid V B t v k l * projNegMid V B t v k l = 0 := by
    rw [projMid_def, projNegMid_def, Matrix.smul_mul, Matrix.mul_smul, Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_neg, hsqV, hsqB, hMMt, hMtM, hPM, hMP, hMtP, hPMt,
      add_neg_cancel, neg_add_cancel, Matrix.fromBlocks_zero, smul_zero]
  have h13 : projMid V B t v k l * projNegTop V B v = 0 := by
    rw [projMid_def, projNegTop_def, Matrix.smul_mul, Matrix.mul_smul, Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_neg, projOrthAllOnes_mul_allOnesMatrix hcardV,
      projOrthAllOnes_mul_allOnesMatrix hcardB,
      designOffDiagBlock_mul_allOnesMatrix _ ht htv hB hsym,
      designOffDiagBlock_transpose_mul_allOnesMatrix _ hB, neg_zero, add_zero,
      Matrix.fromBlocks_zero, smul_zero]
  have h23 : projNegMid V B t v k l * projNegTop V B v = 0 := by
    rw [projNegMid_def, projNegTop_def, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.fromBlocks_multiply]
    simp only [Matrix.neg_mul, Matrix.mul_neg, projOrthAllOnes_mul_allOnesMatrix hcardV,
      projOrthAllOnes_mul_allOnesMatrix hcardB,
      designOffDiagBlock_mul_allOnesMatrix _ ht htv hB hsym,
      designOffDiagBlock_transpose_mul_allOnesMatrix _ hB, neg_zero, add_zero,
      Matrix.fromBlocks_zero, smul_zero]
  induction i₁ using fin4_cases <;> induction i₂ using fin4_cases <;>
    first
    | exact absurd rfl hne
    | exact h01 | exact h02 | exact h03 | exact h12 | exact h13 | exact h23
    | exact mul_eq_zero_of_symm_mul_eq_zero (hsymm 0) (hsymm 1) h01
    | exact mul_eq_zero_of_symm_mul_eq_zero (hsymm 0) (hsymm 2) h02
    | exact mul_eq_zero_of_symm_mul_eq_zero (hsymm 0) (hsymm 3) h03
    | exact mul_eq_zero_of_symm_mul_eq_zero (hsymm 1) (hsymm 2) h12
    | exact mul_eq_zero_of_symm_mul_eq_zero (hsymm 1) (hsymm 3) h13
    | exact mul_eq_zero_of_symm_mul_eq_zero (hsymm 2) (hsymm 3) h23

/-- Completeness of the spectral projectors: `∑ i : Fin 4, E_i = 1`. -/
theorem sum_designSpectralProj_eq_one {V : Type*} [Fintype V] [DecidableEq V] {t v k l : ℕ}
    {B : Finset (Finset V)} (ht : 2 ≤ t) (htv : t ≤ v) (hB : B.IsTDesign t v k l)
    (hsym : #B = v) :
    ∑ i : Fin 4, designSpectralProj V B t v k l i = 1 := by
  have hv3 := (symmetric_two_le_blockSize ht htv hB hsym).2
  have hv_ne : (v : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Fin.sum_univ_four]
  simp only [designSpectralProj_zero, designSpectralProj_one, designSpectralProj_two,
    designSpectralProj_three]
  have htop : projTop V B v + projNegTop V B v =
      Matrix.fromBlocks ((v : ℝ)⁻¹ • allOnesMatrix V V) 0 0 ((v : ℝ)⁻¹ • allOnesMatrix B B) := by
    rw [projTop_def, projNegTop_def, ← smul_add, Matrix.fromBlocks_add, Matrix.fromBlocks_smul]
    simp only [add_neg_cancel, smul_zero, ← two_smul ℝ, smul_smul]
    have hs : (2 * (v : ℝ))⁻¹ * 2 = (v : ℝ)⁻¹ := by field_simp
    rw [hs]
  have hmid : projMid V B t v k l + projNegMid V B t v k l =
      Matrix.fromBlocks (projOrthAllOnes V v) 0 0 (projOrthAllOnes B v) := by
    rw [projMid_def, projNegMid_def, ← smul_add, Matrix.fromBlocks_add, Matrix.fromBlocks_smul]
    simp only [add_neg_cancel, smul_zero, ← two_smul ℝ, smul_smul]
    norm_num
  rw [show projTop V B v + projMid V B t v k l + projNegMid V B t v k l + projNegTop V B v =
      (projTop V B v + projNegTop V B v) + (projMid V B t v k l + projNegMid V B t v k l) by abel,
    htop, hmid, Matrix.fromBlocks_add, projOrthAllOnes_def, projOrthAllOnes_def]
  simp [Matrix.fromBlocks_one]

/-- Spectral decomposition of the Levi adjacency matrix `A`:
`A = k E_k + √(r - λ_2) E_{√(r - λ_2)} + (-√(r - λ_2)) E_{-√(r - λ_2)} + (-k) E_{-k}`. -/
theorem adjMatrix_designLeviGraph_eq_sum_smul {V : Type*} [Fintype V] [DecidableEq V]
    {t v k l : ℕ} {B : Finset (Finset V)} (ht : 2 ≤ t) (htv : t ≤ v)
    (hB : B.IsTDesign t v k l) (hsym : #B = v) :
    (designLeviGraph V B).adjMatrix ℝ =
      ∑ i : Fin 4, designEigenvalue t v k l i • designSpectralProj V B t v k l i := by
  have hv3 := (symmetric_two_le_blockSize ht htv hB hsym).2
  have hv_ne : (v : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hdiff_pos := symmetric_sub_pairCount_pos ht htv hB hsym
  have hsqrt_ne :
      Real.sqrt ((designReplication t v k l : ℝ) - (designPairCount t v k l : ℝ)) ≠ 0 :=
    (Real.sqrt_pos.mpr hdiff_pos).ne'
  rw [Fin.sum_univ_four, adjMatrix_designLeviGraph_eq_fromBlocks]
  simp only [designEigenvalue_zero, designEigenvalue_one, designEigenvalue_two,
    designEigenvalue_three, designSpectralProj_zero, designSpectralProj_one,
    designSpectralProj_two, designSpectralProj_three]
  set s : ℝ := Real.sqrt ((designReplication t v k l : ℝ) - (designPairCount t v k l : ℝ))
  have htop : (k : ℝ) • projTop V B v + (-(k : ℝ)) • projNegTop V B v =
      Matrix.fromBlocks 0 (((k : ℝ) / (v : ℝ)) • allOnesMatrix V B)
        (((k : ℝ) / (v : ℝ)) • allOnesMatrix B V) 0 := by
    rw [projTop_def, projNegTop_def, smul_smul, smul_smul, Matrix.fromBlocks_smul,
      Matrix.fromBlocks_smul, Matrix.fromBlocks_add]
    simp only [neg_mul, neg_smul, add_neg_cancel, smul_neg, neg_neg, ← two_smul ℝ, smul_smul]
    have hc : (2 : ℝ) * ((k : ℝ) * (2 * (v : ℝ))⁻¹) = (k : ℝ) / (v : ℝ) := by field_simp
    rw [hc]
  have hmid : s • projMid V B t v k l + (-s) • projNegMid V B t v k l =
      Matrix.fromBlocks 0 ((-(k : ℝ) / (v : ℝ)) • allOnesMatrix V B + designIncidenceMatrix V B)
        ((-(k : ℝ) / (v : ℝ)) • allOnesMatrix B V + (designIncidenceMatrix V B)ᵀ) 0 := by
    have hM : (2 : ℝ) • (s * (2 : ℝ)⁻¹) • designOffDiagBlock V B t v k l =
        (-(k : ℝ) / (v : ℝ)) • allOnesMatrix V B + designIncidenceMatrix V B := by
      rw [smul_smul, show (2 : ℝ) * (s * (2 : ℝ)⁻¹) = s by ring, designOffDiagBlock_def, smul_smul,
        show s * ((v : ℝ) * s)⁻¹ = (v : ℝ)⁻¹ by field_simp, smul_add,
        smul_smul, smul_smul, inv_mul_cancel₀ hv_ne, one_smul]
      congr 1; ext p β; simp only [Matrix.smul_apply, smul_eq_mul]; ring
    have hMt : (2 : ℝ) • (s * (2 : ℝ)⁻¹) • (designOffDiagBlock V B t v k l)ᵀ =
        (-(k : ℝ) / (v : ℝ)) • allOnesMatrix B V + (designIncidenceMatrix V B)ᵀ := by
      have h := congrArg Matrix.transpose hM
      simpa only [Matrix.transpose_smul, Matrix.transpose_add, allOnesMatrix_transpose] using h
    rw [projMid_def, projNegMid_def, smul_smul, smul_smul, Matrix.fromBlocks_smul,
      Matrix.fromBlocks_smul, Matrix.fromBlocks_add]
    simp only [neg_mul, neg_smul, add_neg_cancel, smul_neg, neg_neg, ← two_smul ℝ]
    rw [hM, hMt]
  symm
  rw [show (k : ℝ) • projTop V B v + s • projMid V B t v k l + (-s) • projNegMid V B t v k l +
      (-(k : ℝ)) • projNegTop V B v =
      ((k : ℝ) • projTop V B v + (-(k : ℝ)) • projNegTop V B v) +
        (s • projMid V B t v k l + (-s) • projNegMid V B t v k l) by abel,
    htop, hmid, Matrix.fromBlocks_add, add_zero, zero_add]
  congr 1 <;> rw [← add_assoc, ← add_smul, neg_div, add_neg_cancel, zero_smul, zero_add]

private lemma designSpectralProj_mul_adjMatrix {V : Type*} [Fintype V] [DecidableEq V]
    {t v k l : ℕ} {B : Finset (Finset V)} (ht : 2 ≤ t) (htv : t ≤ v)
    (hB : B.IsTDesign t v k l) (hsym : #B = v) (i : Fin 4) :
    designSpectralProj V B t v k l i * (designLeviGraph V B).adjMatrix ℝ =
      designEigenvalue t v k l i • designSpectralProj V B t v k l i := by
  rw [adjMatrix_designLeviGraph_eq_sum_smul ht htv hB hsym, Matrix.mul_sum]
  rw [Finset.sum_eq_single i]
  · rw [Matrix.mul_smul, designSpectralProj_mul_self ht htv hB hsym i]
  · intro j _ hne
    rw [Matrix.mul_smul, designSpectralProj_mul_of_ne ht htv hB hsym hne.symm, smul_zero]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma adjMatrix_mul_designSpectralProj {V : Type*} [Fintype V] [DecidableEq V]
    {t v k l : ℕ} {B : Finset (Finset V)} (ht : 2 ≤ t) (htv : t ≤ v)
    (hB : B.IsTDesign t v k l) (hsym : #B = v) (i : Fin 4) :
    (designLeviGraph V B).adjMatrix ℝ * designSpectralProj V B t v k l i =
      designEigenvalue t v k l i • designSpectralProj V B t v k l i := by
  have h := congrArg Matrix.transpose (designSpectralProj_mul_adjMatrix ht htv hB hsym i)
  simpa only [Matrix.transpose_mul, SimpleGraph.transpose_adjMatrix,
    designSpectralProj_transpose, Matrix.transpose_smul] using h

private lemma designSpectralProj_mulVec_eigenvector_eq_zero {V : Type*} [Fintype V] [DecidableEq V]
    {t v k l : ℕ} {B : Finset (Finset V)} (ht : 2 ≤ t) (htv : t ≤ v)
    (hB : B.IsTDesign t v k l) (hsym : #B = v) {θ : ℝ} {z : V ⊕ B → ℝ}
    (hz : (designLeviGraph V B).adjMatrix ℝ *ᵥ z = θ • z) {j : Fin 4}
    (hne : designEigenvalue t v k l j ≠ θ) :
    designSpectralProj V B t v k l j *ᵥ z = 0 := by
  have h1 : designEigenvalue t v k l j • (designSpectralProj V B t v k l j *ᵥ z) =
      θ • (designSpectralProj V B t v k l j *ᵥ z) := by
    rw [← Matrix.smul_mulVec, ← designSpectralProj_mul_adjMatrix ht htv hB hsym j,
      ← Matrix.mulVec_mulVec, hz, Matrix.mulVec_smul]
  have h2 : (designEigenvalue t v k l j - θ) • (designSpectralProj V B t v k l j *ᵥ z) = 0 := by
    rw [sub_smul, h1, sub_self]
  exact (smul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr hne)

/-- Bridge to `SimpleGraph.spectralProj`: for each `i : Fin 4`, the orthogonal spectral
projection `(designLeviGraph V B).spectralProj (designEigenvalue t v k l i)` coincides with
`designSpectralProj V B t v k l i`. -/
theorem spectralProj_designLeviGraph_eq {V : Type*} [Fintype V] [DecidableEq V]
    {t v k l : ℕ} {B : Finset (Finset V)} (ht : 2 ≤ t) (htv : t ≤ v)
    (hB : B.IsTDesign t v k l) (hsym : #B = v) (i : Fin 4) :
    (designLeviGraph V B).spectralProj (designEigenvalue t v k l i) =
      designSpectralProj V B t v k l i := by
  let G := designLeviGraph V B
  let P := designSpectralProj V B t v k l
  let μ := designEigenvalue t v k l
  have hinj := injective_designEigenvalue ht htv hB hsym
  have hcol : ∀ u : V ⊕ B, G.spectralProj (μ i) *ᵥ Pi.single u 1 = P i *ᵥ Pi.single u 1 := by
    intro u
    refine G.spectralProj_mulVec_eq_of_eigenvector ?_ ?_
    · rw [Matrix.mulVec_mulVec, adjMatrix_mul_designSpectralProj ht htv hB hsym i,
        Matrix.smul_mulVec]
    · intro z hz
      have hz_proj : z = P i *ᵥ z := by
        calc z = (1 : Matrix (V ⊕ B) (V ⊕ B) ℝ) *ᵥ z := (Matrix.one_mulVec z).symm
          _ = (∑ j : Fin 4, P j) *ᵥ z := by rw [sum_designSpectralProj_eq_one ht htv hB hsym]
          _ = ∑ j : Fin 4, P j *ᵥ z := Matrix.sum_mulVec Finset.univ P z
          _ = P i *ᵥ z := Finset.sum_eq_single i
              (fun j _ hne ↦ designSpectralProj_mulVec_eigenvector_eq_zero ht htv hB hsym hz
                (hinj.ne hne))
              (fun hi ↦ absurd (Finset.mem_univ i) hi)
      rw [hz_proj, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        designSpectralProj_transpose, Matrix.mulVec_sub, Matrix.mulVec_mulVec,
        designSpectralProj_mul_self ht htv hB hsym i, sub_self, zero_dotProduct]
  ext u w
  have h := congrFun (hcol w) u
  simpa only [Matrix.mulVec_single_one, Matrix.col_apply] using h

/-- For every real scalar `θ ∉ Set.range (designEigenvalue t v k l)`, the orthogonal spectral
projection `(designLeviGraph V B).spectralProj θ` vanishes identically. -/
theorem spectralProj_designLeviGraph_eq_zero_of_notMem_range {V : Type*} [Fintype V] [DecidableEq V]
    {t v k l : ℕ} {B : Finset (Finset V)} (ht : 2 ≤ t) (htv : t ≤ v)
    (hB : B.IsTDesign t v k l) (hsym : #B = v) {θ : ℝ}
    (hθ : θ ∉ Set.range (designEigenvalue t v k l)) :
    (designLeviGraph V B).spectralProj θ = 0 := by
  let G := designLeviGraph V B
  let P := designSpectralProj V B t v k l
  have hcol : ∀ u : V ⊕ B, G.spectralProj θ *ᵥ Pi.single u 1 = 0 := by
    intro u
    refine G.spectralProj_mulVec_eq_of_eigenvector (by simp) fun z hz ↦ ?_
    have hz_zero : z = 0 := by
      calc z = (1 : Matrix (V ⊕ B) (V ⊕ B) ℝ) *ᵥ z := (Matrix.one_mulVec z).symm
        _ = (∑ j : Fin 4, P j) *ᵥ z := by rw [sum_designSpectralProj_eq_one ht htv hB hsym]
        _ = ∑ j : Fin 4, P j *ᵥ z := Matrix.sum_mulVec Finset.univ P z
        _ = 0 := Finset.sum_eq_zero fun j _ ↦
            designSpectralProj_mulVec_eigenvector_eq_zero ht htv hB hsym hz
              (fun heq ↦ hθ ⟨j, heq⟩)
    rw [hz_zero, dotProduct_zero]
  ext u w
  have h := congrFun (hcol w) u
  simpa only [Matrix.mulVec_single_one, Matrix.col_apply, Pi.zero_apply, Matrix.zero_apply] using h

private lemma trace_fromBlocks {X Y : Type*} [Fintype X] [Fintype Y]
    (A : Matrix X X ℝ) (B₁ : Matrix X Y ℝ) (C : Matrix Y X ℝ) (D : Matrix Y Y ℝ) :
    (Matrix.fromBlocks A B₁ C D).trace = A.trace + D.trace := by simp [Matrix.trace]

private lemma trace_projOrthAllOnes {X : Type*} [Fintype X] [DecidableEq X] {v : ℕ}
    (hcard : Fintype.card X = v) (hv : 0 < v) :
    (projOrthAllOnes X v).trace = ((v - 1 : ℕ) : ℝ) := by
  have hv_ne : (v : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hv.ne'
  rw [projOrthAllOnes_def, Matrix.trace_sub, Matrix.trace_one, Matrix.trace_smul, Matrix.trace]
  simp only [Matrix.diag_apply, allOnesMatrix_apply, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one, hcard, smul_eq_mul, inv_mul_cancel₀ hv_ne]
  rw [Nat.cast_sub hv]; simp

private lemma trace_designSpectralProj {V : Type*} [Fintype V] [DecidableEq V] {t v k l : ℕ}
    {B : Finset (Finset V)} (ht : 2 ≤ t) (htv : t ≤ v) (hB : B.IsTDesign t v k l)
    (hsym : #B = v) (i : Fin 4) :
    (designSpectralProj V B t v k l i).trace =
      ![(1 : ℝ), ((v - 1 : ℕ) : ℝ), ((v - 1 : ℕ) : ℝ), (1 : ℝ)] i := by
  have hv3 := (symmetric_two_le_blockSize ht htv hB hsym).2
  have hv_ne : (v : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcardV : Fintype.card V = v := hB.card_ground
  have hcardB : Fintype.card B = v := (Fintype.card_coe B).trans hsym
  have htrJV : (allOnesMatrix V V).trace = (v : ℝ) := by simp [Matrix.trace, hcardV]
  have htrJB : (allOnesMatrix B B).trace = (v : ℝ) := by simp [Matrix.trace, hsym]
  have htrPV := trace_projOrthAllOnes hcardV (by omega)
  have htrPB := trace_projOrthAllOnes hcardB (by omega)
  induction i using fin4_cases
  · change (designSpectralProj V B t v k l 0).trace = (1 : ℝ)
    rw [designSpectralProj_zero, projTop_def, Matrix.trace_smul, trace_fromBlocks, htrJV, htrJB]
    simp only [smul_eq_mul]; field_simp; ring
  · change (designSpectralProj V B t v k l 1).trace = ((v - 1 : ℕ) : ℝ)
    rw [designSpectralProj_one, projMid_def, Matrix.trace_smul, trace_fromBlocks, htrPV, htrPB]
    simp only [smul_eq_mul]; ring
  · change (designSpectralProj V B t v k l 2).trace = ((v - 1 : ℕ) : ℝ)
    rw [designSpectralProj_two, projNegMid_def, Matrix.trace_smul, trace_fromBlocks, htrPV, htrPB]
    simp only [smul_eq_mul]; ring
  · change (designSpectralProj V B t v k l 3).trace = (1 : ℝ)
    rw [designSpectralProj_three, projNegTop_def, Matrix.trace_smul, trace_fromBlocks, htrJV, htrJB]
    simp only [smul_eq_mul]; field_simp; ring

private lemma eigenvalueMultiplicity_designLeviGraph_eq_trace {V : Type*} [Fintype V]
    [DecidableEq V] (B : Finset (Finset V)) (θ : ℝ) :
    ((designLeviGraph V B).eigenvalueMultiplicity θ : ℝ) =
      ((designLeviGraph V B).spectralProj θ).trace := by
  rw [(designLeviGraph V B).trace_spectralProj_eq_count_roots θ,
    (designLeviGraph V B).roots_charpoly_adjMatrix_real,
    ← (designLeviGraph V B).spectrumMultiset_eq_map_adjEigenvalues,
    (designLeviGraph V B).count_spectrumMultiset_eq_eigenvalueMultiplicity]

private lemma eigenvalueMultiplicity_designLeviGraph_at {V : Type*} [Fintype V] [DecidableEq V]
    {t v k l : ℕ} {B : Finset (Finset V)} (ht : 2 ≤ t) (htv : t ≤ v)
    (hB : B.IsTDesign t v k l) (hsym : #B = v) (i : Fin 4) :
    (designLeviGraph V B).eigenvalueMultiplicity (designEigenvalue t v k l i) =
      ![1, v - 1, v - 1, 1] i := by
  have h := eigenvalueMultiplicity_designLeviGraph_eq_trace B (designEigenvalue t v k l i)
  rw [spectralProj_designLeviGraph_eq ht htv hB hsym i,
    trace_designSpectralProj ht htv hB hsym i] at h
  apply Nat.cast_injective (R := ℝ)
  induction i using fin4_cases <;> simpa using h

/-- The highest eigenvalue `k` of `designLeviGraph V B` has multiplicity `1`. -/
theorem eigenvalueMultiplicity_designLeviGraph_zero {V : Type*} [Fintype V] [DecidableEq V]
    {t v k l : ℕ} {B : Finset (Finset V)} (ht : 2 ≤ t) (htv : t ≤ v)
    (hB : B.IsTDesign t v k l) (hsym : #B = v) :
    (designLeviGraph V B).eigenvalueMultiplicity (designEigenvalue t v k l 0) =
      1 := eigenvalueMultiplicity_designLeviGraph_at ht htv hB hsym 0

/-- The eigenvalue `√(r - λ_2)` of `designLeviGraph V B` has multiplicity `v - 1`. -/
theorem eigenvalueMultiplicity_designLeviGraph_one {V : Type*} [Fintype V] [DecidableEq V]
    {t v k l : ℕ} {B : Finset (Finset V)} (ht : 2 ≤ t) (htv : t ≤ v)
    (hB : B.IsTDesign t v k l) (hsym : #B = v) :
    (designLeviGraph V B).eigenvalueMultiplicity (designEigenvalue t v k l 1) =
      v - 1 := eigenvalueMultiplicity_designLeviGraph_at ht htv hB hsym 1

/-- The eigenvalue `-√(r - λ_2)` of `designLeviGraph V B` has multiplicity `v - 1`. -/
theorem eigenvalueMultiplicity_designLeviGraph_two {V : Type*} [Fintype V] [DecidableEq V]
    {t v k l : ℕ} {B : Finset (Finset V)} (ht : 2 ≤ t) (htv : t ≤ v)
    (hB : B.IsTDesign t v k l) (hsym : #B = v) :
    (designLeviGraph V B).eigenvalueMultiplicity (designEigenvalue t v k l 2) =
      v - 1 := eigenvalueMultiplicity_designLeviGraph_at ht htv hB hsym 2

/-- The lowest eigenvalue `-k` of `designLeviGraph V B` has multiplicity `1`. -/
theorem eigenvalueMultiplicity_designLeviGraph_three {V : Type*} [Fintype V] [DecidableEq V]
    {t v k l : ℕ} {B : Finset (Finset V)} (ht : 2 ≤ t) (htv : t ≤ v)
    (hB : B.IsTDesign t v k l) (hsym : #B = v) :
    (designLeviGraph V B).eigenvalueMultiplicity (designEigenvalue t v k l 3) =
      1 := eigenvalueMultiplicity_designLeviGraph_at ht htv hB hsym 3

/-- Full eigenvalue characterization: a real number `θ` belongs to
`(designLeviGraph V B).spectrumMultiset` iff `θ ∈ Set.range (designEigenvalue t v k l)`. -/
theorem mem_spectrumMultiset_designLeviGraph_iff {V : Type*} [Fintype V] [DecidableEq V]
    {t v k l : ℕ} {B : Finset (Finset V)} (ht : 2 ≤ t) (htv : t ≤ v)
    (hB : B.IsTDesign t v k l) (hsym : #B = v) (θ : ℝ) :
    θ ∈ (designLeviGraph V B).spectrumMultiset ↔ θ ∈ Set.range (designEigenvalue t v k l) := by
  have hv3 := (symmetric_two_le_blockSize ht htv hB hsym).2
  rw [(designLeviGraph V B).mem_spectrumMultiset_iff_pos_eigenvalueMultiplicity]
  constructor
  · intro hpos
    by_contra hnot
    have htr := eigenvalueMultiplicity_designLeviGraph_eq_trace B θ
    rw [spectralProj_designLeviGraph_eq_zero_of_notMem_range ht htv hB hsym hnot,
      Matrix.trace_zero] at htr
    have hzero : (designLeviGraph V B).eigenvalueMultiplicity θ = 0 :=
      Nat.cast_injective (R := ℝ) (by simpa using htr)
    omega
  · rintro ⟨i, rfl⟩
    rw [eigenvalueMultiplicity_designLeviGraph_at ht htv hB hsym i]
    induction i using fin4_cases <;> simp <;> omega

/-- Spectral decomposition of the continuous-time quantum walk on `designLeviGraph V B`:
`U(τ) = ∑ i : Fin 4, exp (i τ μ_i) • (E_i).map ℝ→ℂ`. -/
theorem quantumWalk_designLeviGraph_eq {V : Type*} [Fintype V] [DecidableEq V]
    {t v k l : ℕ} {B : Finset (Finset V)} (ht : 2 ≤ t) (htv : t ≤ v)
    (hB : B.IsTDesign t v k l) (hsym : #B = v) (τ : ℝ) :
    (designLeviGraph V B).quantumWalk τ =
      ∑ i : Fin 4,
        Complex.exp (Complex.I * (τ : ℂ) * (designEigenvalue t v k l i : ℂ)) •
          (designSpectralProj V B t v k l i).map Complex.ofRealHom := by
  rw [(designLeviGraph V B).quantumWalk_eq_sum_spectralProj τ]
  have hfin : (designLeviGraph V B).spectrumMultiset.toFinset =
      Finset.univ.image (designEigenvalue t v k l) := by
    ext θ
    rw [Multiset.mem_toFinset, mem_spectrumMultiset_designLeviGraph_iff ht htv hB hsym]
    simp [Set.mem_range]
  rw [hfin, Finset.sum_image (fun i _ j _ hij ↦ injective_designEigenvalue ht htv hB hsym hij)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [spectralProj_designLeviGraph_eq ht htv hB hsym i]

end SpectralDecompositionTheorem

end Papers.arxiv_2310_14141

end
