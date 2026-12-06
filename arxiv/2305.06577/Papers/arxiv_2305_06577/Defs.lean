module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Byrne, Lawrence Ong, Parastoo
   Sadeghi, Badri N. Vellambi, "Preferential Pliable Index Coding", arXiv:2305.06577 (v1),
   https://arxiv.org/abs/2305.06577v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.IndexCoding.Pliable
public import PaperLib.Optimization.Multiobjective.Basic
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Formulation of Preferential Pliable Index Coding (PPICOD)

This module formalizes Section II and the bipartite graph carrier
from Section III-A of Byrne–Ong–Sadeghi–Vellambi, *Preferential Pliable Index Coding*
(`arXiv:2305.06577v1`):

1. **Preference matrix and side information** (`PPICODProblem`, `PPICODProblem.prefVector`,
   `PPICODProblem.sideInfo`, `PPICODProblem.unknownMessages`, `PPICODProblem.prefRank`,
   `PPICODProblem.HasPositiveRanks`, `PPICODProblem.ofSideInfo`): Definition 1 representing an
   $n$-receiver, $m$-message PPICOD instance via an $n \times m$ matrix
   $\boldsymbol{P} = [P_{i,j}]_{n \times m}$ with entries in $\mathbb{R} \cup \{\infty\}$
   (`WithTop ℝ`), where $P_{i,j} = \infty$ if $j \in H_i$ and $P_{i,j} < \infty$ if
   $j \in [1:m] \setminus H_i$, with $H_i \subsetneq [1:m]$ for every receiver $i$.
2. **Decoding choices, general codes, and linear codes** (`PPICODProblem.IsValidDecodingChoice`,
   `PPICODProblem.ValidDecodingChoice`, `PPICODProblem.card_validDecodingChoice`,
   `PPICODProblem.GeneralCode`, `PPICODProblem.LinearPPICODCode`,
   `PPICODProblem.CanDecodeMessage`, `PPICODProblem.canDecodeMessage_iff_exists_vecMul`):
   encoding functions $\mathsf{E} : \mathbb{F}_q^m \to \mathbb{F}_q^\ell$, linear encodings
   $\mathsf{E}(\boldsymbol{X}) = \boldsymbol{A}\boldsymbol{X}$ for
   $\boldsymbol{A} \in \mathbb{F}_q^{\ell \times m}$, decoding choices
   $D : [1:n] \to [1:m]$ with $D(i) \in [1:m] \setminus H_i$, receiver decoding functions
   $\mathsf{G}_i : \mathbb{F}_q^\ell \times \mathbb{F}_q^{|H_i|} \to \mathbb{F}_q$ satisfying
   $\mathsf{G}_i(\mathsf{E}(\boldsymbol{X}), X_{H_i}) = X_{D(i)}$, and the linear-algebraic
   row-combination characterization of decodability over a field.
3. **Overall satisfaction metric, dominance, feasible region, and Pareto boundary**
   (`PPICODProblem.satisfactionMetric`, `PPICODProblem.maxSatisfactionMetric`,
   `PPICODProblem.IsAchievable`, `PPICODProblem.IsGenAchievable`,
   `PPICODProblem.IsAchievableLength`, `PPICODProblem.IsAchievableSatisfaction`,
   `PPICODProblem.IsGenAchievableSatisfaction`,
   `PPICODProblem.feasibleRegion`, `PPICODProblem.genFeasibleRegion`, `Dominates`,
   `paretoBoundary`, `PPICODProblem.paretoRegion`, `PPICODProblem.minAchievableLength`,
   `PPICODProblem.minAchievableSatisfaction`): Equations (4)–(5), Remark 1, equivalence of
   `Dominates` with the strict product order on $\mathbb{N} \times \mathbb{R}$, equivalence of
   `paretoBoundary` with `Multiobjective.IsEfficient`, and finiteness of the achievable
   satisfaction set.
4. **Specializations to Pliable Index Coding and Classical Index Coding** (Remark 2:
   `PPICODProblem.pliableProblem`, `PPICODProblem.satisfactionMetric_pliableProblem`,
   `PPICODProblem.isPliableEncoding_image_sideInfo_iff`,
   `PPICODProblem.indexCodingProblem`,
   `PPICODProblem.satisfactionMetric_indexCodingProblem_eq_iff`,
   `PPICODProblem.toGenIndexCoding`, `PPICODProblem.isIndexEncoding_toGenIndexCoding_iff`):
   setting $P_{i,j} = 1$ for $j \notin H_i$ recovers pliable index coding with constant
   satisfaction $s = n$, while setting $P_{i,d_i} = 1$ and $P_{i,j} = n + 1$ for
   $j \notin H_i \cup \{d_i\}$ recovers classical index coding at $s = n$.
5. **Weighted bipartite PPICOD graph** (`PPICODGraph`, `PPICODProblem.toBipartiteGraph`):
   Section III-A weighted bipartite representation $G = (\mathbb{U}, [1:m], E, w)$.

## Main declarations

- `Papers.arxiv_2305_06577.PPICODProblem`
- `Papers.arxiv_2305_06577.PPICODProblem.sideInfo`
- `Papers.arxiv_2305_06577.PPICODProblem.unknownMessages`
- `Papers.arxiv_2305_06577.PPICODProblem.prefRank`
- `Papers.arxiv_2305_06577.PPICODProblem.IsValidDecodingChoice`
- `Papers.arxiv_2305_06577.PPICODProblem.ValidDecodingChoice`
- `Papers.arxiv_2305_06577.PPICODProblem.card_validDecodingChoice`
- `Papers.arxiv_2305_06577.PPICODProblem.GeneralCode`
- `Papers.arxiv_2305_06577.PPICODProblem.LinearPPICODCode`
- `Papers.arxiv_2305_06577.PPICODProblem.CanDecodeMessage`
- `Papers.arxiv_2305_06577.PPICODProblem.canDecodeMessage_iff_exists_vecMul`
- `Papers.arxiv_2305_06577.PPICODProblem.satisfactionMetric`
- `Papers.arxiv_2305_06577.PPICODProblem.IsAchievable`
- `Papers.arxiv_2305_06577.PPICODProblem.feasibleRegion`
- `Papers.arxiv_2305_06577.Dominates`
- `Papers.arxiv_2305_06577.paretoBoundary`
- `Papers.arxiv_2305_06577.PPICODProblem.paretoRegion`
- `Papers.arxiv_2305_06577.PPICODProblem.minAchievableLength`
- `Papers.arxiv_2305_06577.PPICODProblem.minAchievableSatisfaction`
- `Papers.arxiv_2305_06577.PPICODProblem.pliableProblem`
- `Papers.arxiv_2305_06577.PPICODProblem.indexCodingProblem`
- `Papers.arxiv_2305_06577.PPICODGraph`
- `Papers.arxiv_2305_06577.PPICODProblem.toBipartiteGraph`

## Source correspondence

- `PPICOD-ISIT-extended.tex` (`arXiv:2305.06577v1`), Section II
  (, lines 198–287) and Section III-A (lines 353–357):
  - Definition 1 (lines 210–231): `PPICODProblem`, `PPICODProblem.prefVector`,
    `PPICODProblem.sideInfo`, `PPICODProblem.unknownMessages`, `PPICODProblem.prefRank`
  - Remark 1 (lines 233–235): `PPICODProblem.satisfactionMetric_lt_of_prefRank_lt`
  - Equations (2)–(3) and linear encoding formulation (lines 238–256):
    `PPICODProblem.IsValidDecodingChoice`, `PPICODProblem.GeneralCode`,
    `PPICODProblem.LinearPPICODCode`, `PPICODProblem.CanDecodeMessage`,
    `PPICODProblem.canDecodeMessage_iff_exists_vecMul`
  - Equation (4) (, lines 257–262):
    `PPICODProblem.satisfactionMetric`, `PPICODProblem.maxSatisfactionMetric`,
    `PPICODProblem.IsAchievable`, `PPICODProblem.IsAchievableLength`,
    `PPICODProblem.IsAchievableSatisfaction`, `PPICODProblem.IsGenAchievableSatisfaction`
  - Equation (5) and Pareto boundary (lines 262–276):
    `Dominates`, `paretoBoundary`, `PPICODProblem.feasibleRegion`,
    `PPICODProblem.paretoRegion`, `PPICODProblem.minAchievableLength`,
    `PPICODProblem.minAchievableSatisfaction`
  - Remark 2 (lines 280–286): `PPICODProblem.pliableProblem`,
    `PPICODProblem.satisfactionMetric_pliableProblem`,
    `PPICODProblem.isPliableEncoding_image_sideInfo_iff`, `PPICODProblem.indexCodingProblem`,
    `PPICODProblem.satisfactionMetric_indexCodingProblem_eq_iff`,
    `PPICODProblem.isIndexEncoding_toGenIndexCoding_iff`
  - Bipartite graph carrier (lines 353–357): `PPICODGraph`, `PPICODProblem.toBipartiteGraph`

## Formalization Notes

None in Section II.
-/

public section

namespace Papers.arxiv_2305_06577

open Finset Function Matrix

/-! ### 1. Preference Matrix and Side Information (Definition 1) -/

/-- A **Preferential Pliable Index Coding (PPICOD)** problem instance with `n` receivers and `m`
messages (Definition 1), characterized by an `n × m` preference matrix
`P : Matrix (Fin n) (Fin m) (WithTop ℝ)` with entries in `ℝ ∪ {∞}`, where `P i j = ⊤` (`∞`) if
message `j` belongs to receiver `i`'s side information `H_i`, and `P i j < ⊤` is receiver `i`'s
finite preference rank for message `j ∈ [1:m] \ H_i`. The standing condition `H_i ⊂ [1:m]` is
encoded by requiring at least one finite entry `P i j ≠ ⊤` in every row `i`. -/
@[ext]
structure PPICODProblem (n m : ℕ) where
  /-- The `n × m` preference matrix `P_{i,j} ∈ ℝ ∪ {∞}`. -/
  P : Matrix (Fin n) (Fin m) (WithTop ℝ)
  /-- For every receiver `i`, `H_i ⊂ [1:m]`, so at least one message `j` has finite rank
  `P i j ≠ ⊤`. -/
  exists_unknown : ∀ i : Fin n, ∃ j : Fin m, P i j ≠ ⊤

namespace PPICODProblem

variable {n m : ℕ} (prob : PPICODProblem n m)

/-- The `i`-th row of the preference matrix `P`, referred to as the **preference vector** of
receiver `i` (Definition 1). -/
def prefVector (i : Fin n) : Fin m → WithTop ℝ :=
  prob.P i

/-- Definitional unfolding of `PPICODProblem.prefVector`. -/
lemma prefVector_def (i : Fin n) : prob.prefVector i = prob.P i := by rw [prefVector]

/-- Evaluation of `PPICODProblem.prefVector` at message `j`. -/
@[simp, grind =]
theorem prefVector_apply (i : Fin n) (j : Fin m) :
    prob.prefVector i j = prob.P i j := by rw [prefVector]

/-- Receiver `i`'s **side information** set `H_i = {j ∈ [1:m] | P_{i,j} = ∞}`. -/
noncomputable def sideInfo (i : Fin n) : Finset (Fin m) :=
  have := Classical.decEq (WithTop ℝ)
  univ.filter fun j ↦ prob.P i j = ⊤

/-- Receiver `i`'s set of **unknown messages** `[1:m] \ H_i = {j ∈ [1:m] | P_{i,j} ≠ ∞}`. -/
noncomputable def unknownMessages (i : Fin n) : Finset (Fin m) :=
  univ \ prob.sideInfo i

/-- Membership in receiver `i`'s side information `H_i` holds iff `P_{i,j} = ∞`. -/
@[simp, grind =]
theorem mem_sideInfo_iff {i : Fin n} {j : Fin m} :
    j ∈ prob.sideInfo i ↔ prob.P i j = ⊤ := by
  classical
  simp [sideInfo]

/-- Non-membership in receiver `i`'s side information `H_i` holds iff `P_{i,j} ≠ ∞`. -/
theorem notMem_sideInfo_iff {i : Fin n} {j : Fin m} :
    j ∉ prob.sideInfo i ↔ prob.P i j ≠ ⊤ :=
  prob.mem_sideInfo_iff.not

/-- Membership in `prob.unknownMessages i` (`[1:m] \ H_i`) holds iff `j ∉ H_i`. -/
@[simp, grind =]
theorem mem_unknownMessages_iff {i : Fin n} {j : Fin m} :
    j ∈ prob.unknownMessages i ↔ j ∉ prob.sideInfo i := by
  simp [unknownMessages]

/-- Membership in `prob.unknownMessages i` holds iff `P_{i,j} ≠ ∞`. -/
theorem mem_unknownMessages_iff_ne_top {i : Fin n} {j : Fin m} :
    j ∈ prob.unknownMessages i ↔ prob.P i j ≠ ⊤ := by
  rw [mem_unknownMessages_iff, notMem_sideInfo_iff]

/-- Every receiver `i` has at least one unknown message (`[1:m] \ H_i` is nonempty). -/
theorem unknownMessages_nonempty (i : Fin n) : (prob.unknownMessages i).Nonempty := by
  obtain ⟨j, hj⟩ := prob.exists_unknown i
  exact ⟨j, prob.mem_unknownMessages_iff_ne_top.mpr hj⟩

/-- Receiver `i`'s side information is a strict subset of `[1:m]` (`H_i ⊂neq [1:m]`). -/
theorem sideInfo_ssubset_univ (i : Fin n) : prob.sideInfo i ⊂ univ := by
  rw [ssubset_iff_subset_ne]
  refine ⟨subset_univ _, fun h ↦ ?_⟩
  obtain ⟨j, hj⟩ := prob.exists_unknown i
  have hmem : j ∈ prob.sideInfo i := h.symm ▸ mem_univ j
  exact hj (prob.mem_sideInfo_iff.mp hmem)

/-- The cardinality of receiver `i`'s side information is strictly less than `m`. -/
theorem card_sideInfo_lt (i : Fin n) : (prob.sideInfo i).card < m := by
  simpa using card_lt_card (prob.sideInfo_ssubset_univ i)

/-- The number of unknown messages for receiver `i` equals `m - |H_i|`. -/
@[simp]
theorem card_unknownMessages (i : Fin n) :
    (prob.unknownMessages i).card = m - (prob.sideInfo i).card := by
  rw [unknownMessages, card_sdiff, inter_univ, card_univ, Fintype.card_fin]

/-- Receiver `i`'s finite real preference rank `P_{i,j} ∈ ℝ` for message `j` (defaulting to `0`
when `P_{i,j} = ∞`). -/
noncomputable def prefRank (i : Fin n) (j : Fin m) : ℝ :=
  (prob.P i j).untopD 0

/-- Definitional unfolding of `PPICODProblem.prefRank`. -/
lemma prefRank_def (i : Fin n) (j : Fin m) :
    prob.prefRank i j = (prob.P i j).untopD 0 := by rw [prefRank]

/-- For any unknown message `j ∉ H_i`, coercing `prob.prefRank i j` to `WithTop ℝ` recovers
`prob.P i j`. -/
@[simp]
theorem coe_prefRank_of_notMem_sideInfo {i : Fin n} {j : Fin m} (hj : j ∉ prob.sideInfo i) :
    (prob.prefRank i j : WithTop ℝ) = prob.P i j := by
  rw [prefRank_def]
  have hne : prob.P i j ≠ ⊤ := prob.notMem_sideInfo_iff.mp hj
  cases h : prob.P i j with
  | top => exact absurd h hne
  | coe r => rfl

/-- A PPICOD problem has **positive preference ranks** if `P_{i,j} ∈ ℝ⁺` (`0 < P_{i,j}`) for all
unknown messages `j ∈ [1:m] \ H_i` (as required by the bipartite edge weight function
`w : E → ℝ⁺` in Section III-A). -/
@[expose] def HasPositiveRanks : Prop :=
  ∀ (i : Fin n) (j : Fin m), j ∉ prob.sideInfo i → 0 < prob.prefRank i j

/-- Definitional unfolding of `PPICODProblem.HasPositiveRanks`. -/
lemma hasPositiveRanks_def :
    prob.HasPositiveRanks =
      ∀ (i : Fin n) (j : Fin m), j ∉ prob.sideInfo i → 0 < prob.prefRank i j := rfl

/-- Logical characterization of `PPICODProblem.HasPositiveRanks`. -/
@[simp, grind =]
theorem hasPositiveRanks_iff :
    prob.HasPositiveRanks ↔
      ∀ (i : Fin n) (j : Fin m), j ∉ prob.sideInfo i → 0 < prob.prefRank i j := .rfl

/-- Construct a `PPICODProblem n m` from explicit side-information sets `H : Fin n → Finset (Fin m)`
satisfying `H i ⊂ univ` and finite real preference ranks `rank : Fin n → Fin m → ℝ`. -/
noncomputable def ofSideInfo (H : Fin n → Finset (Fin m)) (hH : ∀ i : Fin n, H i ⊂ univ)
    (rank : Fin n → Fin m → ℝ) : PPICODProblem n m where
  P i j := if j ∈ H i then ⊤ else (rank i j : WithTop ℝ)
  exists_unknown i := by
    obtain ⟨j, _, hj⟩ := exists_of_ssubset (hH i)
    exact ⟨j, by simp [hj]⟩

@[simp]
theorem ofSideInfo_P (H : Fin n → Finset (Fin m)) (hH : ∀ i : Fin n, H i ⊂ univ)
    (rank : Fin n → Fin m → ℝ) (i : Fin n) (j : Fin m) :
    (ofSideInfo H hH rank).P i j = if j ∈ H i then ⊤ else (rank i j : WithTop ℝ) := by
  simp [ofSideInfo]

@[simp]
theorem sideInfo_ofSideInfo (H : Fin n → Finset (Fin m)) (hH : ∀ i : Fin n, H i ⊂ univ)
    (rank : Fin n → Fin m → ℝ) (i : Fin n) :
    (ofSideInfo H hH rank).sideInfo i = H i := by
  ext j
  simp

@[simp]
theorem unknownMessages_ofSideInfo (H : Fin n → Finset (Fin m)) (hH : ∀ i : Fin n, H i ⊂ univ)
    (rank : Fin n → Fin m → ℝ) (i : Fin n) :
    (ofSideInfo H hH rank).unknownMessages i = univ \ H i := by
  ext j
  simp

@[simp]
theorem prefRank_ofSideInfo_of_notMem (H : Fin n → Finset (Fin m)) (hH : ∀ i : Fin n, H i ⊂ univ)
    (rank : Fin n → Fin m → ℝ) {i : Fin n} {j : Fin m} (hj : j ∉ H i) :
    (ofSideInfo H hH rank).prefRank i j = rank i j := by
  simp [prefRank_def, hj]

/-! ### 2. Decoding Choices, General Codes, and Linear Codes -/

/-- A decoding choice `D : Fin n → Fin m` is **valid** for `prob` (Equation 2) if every receiver
`i` decodes an unknown message `D(i) ∈ [1:m] \ H_i`. -/
@[expose] def IsValidDecodingChoice (D : Fin n → Fin m) : Prop :=
  ∀ i : Fin n, D i ∉ prob.sideInfo i

/-- Definitional unfolding of `PPICODProblem.IsValidDecodingChoice`. -/
lemma isValidDecodingChoice_def (D : Fin n → Fin m) :
    prob.IsValidDecodingChoice D = ∀ i : Fin n, D i ∉ prob.sideInfo i := rfl

/-- Logical characterization of `PPICODProblem.IsValidDecodingChoice`. -/
@[simp, grind =]
theorem isValidDecodingChoice_iff {D : Fin n → Fin m} :
    prob.IsValidDecodingChoice D ↔ ∀ i : Fin n, D i ∉ prob.sideInfo i := .rfl

/-- Characterization of `IsValidDecodingChoice` via membership in `unknownMessages`. -/
theorem isValidDecodingChoice_iff_mem_unknownMessages {D : Fin n → Fin m} :
    prob.IsValidDecodingChoice D ↔ ∀ i : Fin n, D i ∈ prob.unknownMessages i := by
  simp

/-- The type of all valid decoding choices `D : [1:n] → [1:m]` with `D(i) ∈ [1:m] \ H_i`. -/
@[expose] def ValidDecodingChoice : Type :=
  {D : Fin n → Fin m // prob.IsValidDecodingChoice D}

/-- Every PPICOD problem admits at least one valid decoding choice. -/
theorem exists_isValidDecodingChoice : ∃ D : Fin n → Fin m, prob.IsValidDecodingChoice D := by
  choose D hD using fun i ↦ prob.unknownMessages_nonempty i
  exact ⟨D, fun i ↦ prob.mem_unknownMessages_iff.mp (hD i)⟩

noncomputable instance instInhabitedValidDecodingChoice : Inhabited prob.ValidDecodingChoice :=
  ⟨⟨Classical.choose prob.exists_isValidDecodingChoice,
    Classical.choose_spec prob.exists_isValidDecodingChoice⟩⟩

noncomputable instance instFintypeValidDecodingChoice : Fintype prob.ValidDecodingChoice := by
  classical
  unfold ValidDecodingChoice
  infer_instance

/-- equivalence between `prob.ValidDecodingChoice` and the dependent product
`∀ i : Fin n, prob.unknownMessages i`. -/
def validDecodingChoiceEquivPi :
    prob.ValidDecodingChoice ≃ ∀ i : Fin n, prob.unknownMessages i where
  toFun D i := ⟨D.1 i, prob.mem_unknownMessages_iff.mpr (D.2 i)⟩
  invFun f := ⟨fun i ↦ (f i).1, fun i ↦ prob.mem_unknownMessages_iff.mp (f i).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The number of valid decoding choices is `∏_{i ∈ [1:n]} (m - |H_i|)` (Section III-B.1, line 398).
-/
theorem card_validDecodingChoice :
    Fintype.card prob.ValidDecodingChoice = ∏ i : Fin n, (m - (prob.sideInfo i).card) := by
  classical
  rw [Fintype.card_congr prob.validDecodingChoiceEquivPi, Fintype.card_pi]
  refine prod_congr rfl fun i _ ↦ ?_
  rw [Fintype.card_coe, prob.card_unknownMessages]

/-- Restriction of a message vector `x : Fin m → F` to receiver `i`'s side information `H_i`
($X_{H_i}$). -/
@[expose] def restrictSideInfo {F : Type*} (i : Fin n) (x : Fin m → F) : prob.sideInfo i → F :=
  fun j ↦ x j.1

/-- Evaluation of `PPICODProblem.restrictSideInfo`. -/
@[simp, grind =]
theorem restrictSideInfo_apply {F : Type*} (i : Fin n) (x : Fin m → F) (j : prob.sideInfo i) :
    prob.restrictSideInfo i x j = x j.1 := rfl

/-- A **general PPICOD code** of length `ℓ` over alphabet `F` (Section II, lines 238–252),
consisting of an encoding function `E : F^m → F^ℓ`, a valid decoding choice `D : [1:n] → [1:m]`,
and receiver decoding functions `G_i : F^ℓ × F^{|H_i|} → F` recovering `X_{D(i)}`. -/
structure GeneralCode (F : Type*) (ℓ : ℕ) where
  /-- Encoding function of the sender `E : F^m → F^ℓ`. -/
  encode : (Fin m → F) → (Fin ℓ → F)
  /-- Decoding choice `D : [1:n] → [1:m]`. -/
  decodeChoice : Fin n → Fin m
  /-- Each receiver `i` decodes an unknown message `D(i) ∈ [1:m] \ H_i` (Equation 2). -/
  validChoice : prob.IsValidDecodingChoice decodeChoice
  /-- For each receiver `i`, a decoding function `G_i : F^ℓ → F^{|H_i|} → F`. -/
  decode : ∀ i : Fin n, (Fin ℓ → F) → (prob.sideInfo i → F) → F
  /-- Decoding correctness `G_i(E(X), X_{H_i}) = X_{D(i)}` for all `i` and `X` (Equation 3). -/
  decode_correct : ∀ (i : Fin n) (x : Fin m → F),
    decode i (encode x) (prob.restrictSideInfo i x) = x (decodeChoice i)

/-- A **linear PPICOD code** of length `ℓ` over `F` (Section II, line 254), where the sender's
encoding function is linear of the form `E(X) = A *ᵥ X` for a matrix `A ∈ F^{ℓ × m}`. -/
structure LinearPPICODCode (F : Type*) [Semiring F] (ℓ : ℕ) where
  /-- The `ℓ × m` encoding matrix `A`. -/
  A : Matrix (Fin ℓ) (Fin m) F
  /-- Decoding choice `D : [1:n] → [1:m]`. -/
  decodeChoice : Fin n → Fin m
  /-- Each receiver `i` decodes an unknown message `D(i) ∈ [1:m] \ H_i` (Equation 2). -/
  validChoice : prob.IsValidDecodingChoice decodeChoice
  /-- For each receiver `i`, a decoding function `G_i : F^ℓ → F^{|H_i|} → F`. -/
  decode : ∀ i : Fin n, (Fin ℓ → F) → (prob.sideInfo i → F) → F
  /-- Decoding correctness `G_i(A X, X_{H_i}) = X_{D(i)}` for all `i` and `X` (Equation 3). -/
  decode_correct : ∀ (i : Fin n) (x : Fin m → F),
    decode i (A.mulVec x) (prob.restrictSideInfo i x) = x (decodeChoice i)

/-- Every linear PPICOD code defines a general PPICOD code of the same length and decoding choice.
-/
@[expose] def LinearPPICODCode.toGeneralCode {F : Type*} [Semiring F] {ℓ : ℕ}
    (C : prob.LinearPPICODCode F ℓ) : prob.GeneralCode F ℓ where
  encode := C.A.mulVec
  decodeChoice := C.decodeChoice
  validChoice := C.validChoice
  decode := C.decode
  decode_correct := C.decode_correct

@[simp]
theorem LinearPPICODCode.toGeneralCode_decodeChoice {F : Type*} [Semiring F] {ℓ : ℕ}
    (C : prob.LinearPPICODCode F ℓ) : C.toGeneralCode.decodeChoice = C.decodeChoice := rfl

/-- Receiver `i` **can decode** unknown message `j ∉ H_i` from the linear broadcast `A *ᵥ X` if
there exists a decoding function `G : F^ℓ → F^{|H_i|} → F` recovering `X_j` for all `X ∈ F^m`. -/
@[expose] def CanDecodeMessage {F : Type*} [Semiring F] {ℓ : ℕ} (A : Matrix (Fin ℓ) (Fin m) F)
    (i : Fin n) (j : Fin m) : Prop :=
  j ∉ prob.sideInfo i ∧
    ∃ G : (Fin ℓ → F) → (prob.sideInfo i → F) → F,
      ∀ x : Fin m → F, G (A.mulVec x) (prob.restrictSideInfo i x) = x j

/-- Definitional unfolding of `PPICODProblem.CanDecodeMessage`. -/
lemma canDecodeMessage_def {F : Type*} [Semiring F] {ℓ : ℕ} (A : Matrix (Fin ℓ) (Fin m) F)
    (i : Fin n) (j : Fin m) :
    prob.CanDecodeMessage A i j =
      (j ∉ prob.sideInfo i ∧
        ∃ G : (Fin ℓ → F) → (prob.sideInfo i → F) → F,
          ∀ x : Fin m → F, G (A.mulVec x) (prob.restrictSideInfo i x) = x j) := rfl

/-- In any linear PPICOD code `C`, each receiver `i` can decode its assigned message
`C.decodeChoice i`. -/
theorem LinearPPICODCode.canDecodeMessage {F : Type*} [Semiring F] {ℓ : ℕ}
    (C : prob.LinearPPICODCode F ℓ) (i : Fin n) :
    prob.CanDecodeMessage C.A i (C.decodeChoice i) :=
  ⟨C.validChoice i, C.decode i, C.decode_correct i⟩

/-- Conversely, an encoding matrix `A` and a family of decodable messages `D(i)` for each receiver
`i` assemble into a `LinearPPICODCode`. -/
@[expose] noncomputable def LinearPPICODCode.ofCanDecode {F : Type*} [Semiring F] {ℓ : ℕ}
    (A : Matrix (Fin ℓ) (Fin m) F) (D : Fin n → Fin m)
    (hD : ∀ i : Fin n, prob.CanDecodeMessage A i (D i)) :
    prob.LinearPPICODCode F ℓ where
  A := A
  decodeChoice := D
  validChoice i := (hD i).1
  decode i := Classical.choose (hD i).2
  decode_correct i := Classical.choose_spec (hD i).2

@[simp]
theorem LinearPPICODCode.ofCanDecode_A {F : Type*} [Semiring F] {ℓ : ℕ}
    (A : Matrix (Fin ℓ) (Fin m) F) (D : Fin n → Fin m)
    (hD : ∀ i : Fin n, prob.CanDecodeMessage A i (D i)) :
    (LinearPPICODCode.ofCanDecode prob A D hD).A = A := rfl

@[simp]
theorem LinearPPICODCode.ofCanDecode_decodeChoice {F : Type*} [Semiring F] {ℓ : ℕ}
    (A : Matrix (Fin ℓ) (Fin m) F) (D : Fin n → Fin m)
    (hD : ∀ i : Fin n, prob.CanDecodeMessage A i (D i)) :
    (LinearPPICODCode.ofCanDecode prob A D hD).decodeChoice = D := rfl

/-- **Linear decodability criterion** (Appendix D, lines 712–717): over a field `F`, receiver `i`
can decode message `j` from the linear broadcast `A *ᵥ X` and side information `X_{H_i}` if and
only if `j ∉ H_i` and there exists a row combination `b : Fin ℓ → F` such that `(A.vecMul b) j = 1`
and `(A.vecMul b) k = 0` for all `k ∈ ([1:m] \ H_i) \ {j}`. -/
theorem canDecodeMessage_iff_exists_vecMul {F : Type*} [Field F] {ℓ : ℕ}
    (A : Matrix (Fin ℓ) (Fin m) F) (i : Fin n) (j : Fin m) :
    prob.CanDecodeMessage A i j ↔
      j ∉ prob.sideInfo i ∧
        ∃ b : Fin ℓ → F, (A.vecMul b) j = 1 ∧
          ∀ k ∉ prob.sideInfo i, k ≠ j → (A.vecMul b) k = 0 := by
  classical
  refine and_congr_right fun hj ↦ ⟨fun ⟨G, hG⟩ ↦ ?_, fun ⟨b, hbj, hbk⟩ ↦ ?_⟩
  · have hker : ∀ z : Fin m → F, A.mulVec z = 0 →
        (∀ k ∈ prob.sideInfo i, z k = 0) → z j = 0 := by
      intro z hz hside
      have hres : prob.restrictSideInfo i z = prob.restrictSideInfo i 0 := by
        ext ⟨k, hk⟩
        exact hside k hk
      have h1 := hG z
      have h0 := hG 0
      rw [Matrix.mulVec_zero] at h0
      rw [hz, hres, h0] at h1
      exact h1.symm
    let U : Submodule F (Fin m → F) :=
      { carrier := {z : Fin m → F | ∀ k ∈ prob.sideInfo i, z k = 0}
        add_mem' := fun ha hb k hk ↦ by simp [ha k hk, hb k hk]
        zero_mem' := fun _ _ ↦ rfl
        smul_mem' := fun c _ ha k hk ↦ by simp [ha k hk] }
    let Φ : U →ₗ[F] (Fin ℓ → F) := (Matrix.mulVecLin A).comp U.subtype
    let lam : U →ₗ[F] F := (LinearMap.proj j).comp U.subtype
    have hker_le : LinearMap.ker Φ ≤ LinearMap.ker lam := by
      intro u hu
      exact hker u.1 hu u.2
    let φQ : (U ⧸ LinearMap.ker Φ) →ₗ[F] F := (LinearMap.ker Φ).liftQ lam hker_le
    let φR : Module.Dual F (LinearMap.range Φ) :=
      φQ.comp Φ.quotKerEquivRange.symm.toLinearMap
    let ψ : Module.Dual F (Fin ℓ → F) := Subspace.dualLift (LinearMap.range Φ) φR
    have hψ : ∀ u : U, ψ (Φ u) = u.1 j := by
      intro u
      have h1 : ψ (Φ u) = φR ⟨Φ u, LinearMap.mem_range_self Φ u⟩ :=
        Subspace.dualLift_of_mem (LinearMap.mem_range_self Φ u)
      rw [h1]
      dsimp only [φR, φQ, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
      rw [LinearMap.quotKerEquivRange_symm_apply_image Φ u (LinearMap.mem_range_self Φ u)]
      rfl
    let b : Fin ℓ → F := fun r ↦ ψ (Pi.single r 1)
    have hψ_eq : ∀ y : Fin ℓ → F, ψ y = dotProduct b y := by
      intro y
      conv_lhs => rw [← Finset.univ_sum_single y]
      rw [map_sum]
      simp only [dotProduct, b]
      refine sum_congr rfl fun r _ ↦ ?_
      have hsmul : Pi.single r (y r) = y r • (Pi.single r (1 : F) : Fin ℓ → F) := by
        ext s
        simp [Pi.single_apply]
      rw [hsmul, map_smul, smul_eq_mul, mul_comm]
    have hunit : ∀ (k : Fin m), k ∉ prob.sideInfo i →
        (A.vecMul b) k = (Pi.single k (1 : F) : Fin m → F) j := by
      intro k hk
      have hkU : (Pi.single k (1 : F) : Fin m → F) ∈ U := by
        intro s hs
        have hne : s ≠ k := fun h ↦ hk (h ▸ hs)
        simp [Pi.single_eq_of_ne hne]
      have heval := hψ ⟨Pi.single k 1, hkU⟩
      dsimp only [Φ, LinearMap.comp_apply, Submodule.coe_subtype,
        Matrix.mulVecLin_apply] at heval
      rw [hψ_eq, Matrix.dotProduct_mulVec] at heval
      simpa using heval
    refine ⟨b, ?_, fun k hk hne ↦ ?_⟩
    · simpa using hunit j hj
    · simpa [Pi.single_eq_of_ne (Ne.symm hne)] using hunit k hk
  · refine ⟨fun y s ↦ dotProduct b y - ∑ k : prob.sideInfo i, (A.vecMul b) k.1 * s k,
      fun x ↦ ?_⟩
    dsimp only [restrictSideInfo]
    rw [Matrix.dotProduct_mulVec]
    have hsplit : dotProduct (A.vecMul b) x =
        (∑ k ∈ prob.unknownMessages i, (A.vecMul b) k * x k) +
          (∑ k ∈ prob.sideInfo i, (A.vecMul b) k * x k) := by
      simp only [dotProduct, unknownMessages]
      exact (sum_sdiff (subset_univ (prob.sideInfo i))).symm
    have hcoe : (∑ k : prob.sideInfo i, (A.vecMul b) k.1 * x k.1) =
        ∑ k ∈ prob.sideInfo i, (A.vecMul b) k * x k :=
      sum_coe_sort (prob.sideInfo i) (fun k ↦ (A.vecMul b) k * x k)
    have hunk : (∑ k ∈ prob.unknownMessages i, (A.vecMul b) k * x k) = x j := by
      rw [sum_eq_single j]
      · simp [hbj]
      · intro k hk hne
        rw [hbk k (prob.mem_unknownMessages_iff.mp hk) hne, zero_mul]
      · intro hnot
        exact absurd (prob.mem_unknownMessages_iff.mpr hj) hnot
    rw [hsplit, hcoe, hunk, add_sub_cancel_right]

/-! ### 3. Overall Satisfaction Metric, Dominance, Feasible Region, and Pareto Boundary -/

/-- The **overall satisfaction metric** `s = ∑_{i=1}^n P_{i, D(i)}` of a decoding choice `D`
(Equation 4, ). Better overall satisfaction corresponds to smaller
`s`. -/
@[expose] noncomputable def satisfactionMetric (D : Fin n → Fin m) : ℝ :=
  ∑ i : Fin n, prob.prefRank i (D i)

/-- Definitional unfolding of `PPICODProblem.satisfactionMetric`. -/
lemma satisfactionMetric_def (D : Fin n → Fin m) :
    prob.satisfactionMetric D = ∑ i : Fin n, prob.prefRank i (D i) := by
  rw [satisfactionMetric]

/-- **Remark 1** (lines 233–235): if receiver `i₀` switches to a more preferred message with a
strictly lower preference rank `P_{i₀, D₁(i₀)} < P_{i₀, D₂(i₀)}` while all other receivers have
preference ranks at most `P_{i, D₂(i)}`, the overall satisfaction metric strictly improves
(`s(D₁) < s(D₂)`). -/
theorem satisfactionMetric_lt_of_prefRank_lt {D₁ D₂ : Fin n → Fin m}
    (hle : ∀ i : Fin n, prob.prefRank i (D₁ i) ≤ prob.prefRank i (D₂ i))
    {i₀ : Fin n} (hlt : prob.prefRank i₀ (D₁ i₀) < prob.prefRank i₀ (D₂ i₀)) :
    prob.satisfactionMetric D₁ < prob.satisfactionMetric D₂ :=
  sum_lt_sum (fun i _ ↦ hle i) ⟨i₀, mem_univ i₀, hlt⟩

/-- The **fairness (min-max) satisfaction metric** `max_i P_{i, D(i)}` mentioned in Footnote 1
(defaulting to `0` when `n = 0`). -/
noncomputable def maxSatisfactionMetric (D : Fin n → Fin m) : ℝ :=
  if h : (univ : Finset (Fin n)).Nonempty then
    univ.sup' h fun i ↦ prob.prefRank i (D i)
  else 0

/-- For every receiver `i`, `P_{i, D(i)} ≤ prob.maxSatisfactionMetric D`. -/
theorem prefRank_le_maxSatisfactionMetric (D : Fin n → Fin m) (i : Fin n) :
    prob.prefRank i (D i) ≤ prob.maxSatisfactionMetric D := by
  have hne : (univ : Finset (Fin n)).Nonempty := ⟨i, mem_univ i⟩
  simp only [maxSatisfactionMetric, dite_eq_left hne]
  exact le_sup' (fun k ↦ prob.prefRank k (D k)) (mem_univ i)

/-- A code length–satisfaction pair `(ℓ, s)` is **achievable** (via a linear code over `F`,
Section II lines 254–261) if there exists a linear PPICOD code of length `ℓ` whose decoding choice
achieves overall satisfaction metric `s`. -/
@[expose] def IsAchievable (F : Type*) [Semiring F] (ℓ : ℕ) (s : ℝ) : Prop :=
  ∃ C : prob.LinearPPICODCode F ℓ, prob.satisfactionMetric C.decodeChoice = s

/-- Definitional unfolding of `PPICODProblem.IsAchievable`. -/
lemma isAchievable_def (F : Type*) [Semiring F] (ℓ : ℕ) (s : ℝ) :
    prob.IsAchievable F ℓ s =
      (∃ C : prob.LinearPPICODCode F ℓ, prob.satisfactionMetric C.decodeChoice = s) := rfl

/-- A code length–satisfaction pair `(ℓ, s)` is **generally achievable** (without restricting to
linear encoding functions, Section III-B line 428) if there exists a `GeneralCode` of length `ℓ`
with overall satisfaction metric `s`. -/
@[expose] def IsGenAchievable (F : Type*) (ℓ : ℕ) (s : ℝ) : Prop :=
  ∃ C : prob.GeneralCode F ℓ, prob.satisfactionMetric C.decodeChoice = s

/-- Definitional unfolding of `PPICODProblem.IsGenAchievable`. -/
lemma isGenAchievable_def (F : Type*) (ℓ : ℕ) (s : ℝ) :
    prob.IsGenAchievable F ℓ s =
      (∃ C : prob.GeneralCode F ℓ, prob.satisfactionMetric C.decodeChoice = s) := rfl

/-- Every linearly achievable pair `(ℓ, s)` is generally achievable. -/
theorem IsAchievable.isGenAchievable {F : Type*} [Semiring F] {ℓ : ℕ} {s : ℝ}
    (h : prob.IsAchievable F ℓ s) : prob.IsGenAchievable F ℓ s := by
  obtain ⟨C, rfl⟩ := h
  exact ⟨C.toGeneralCode, rfl⟩

/-- A code length `ℓ` is **achievable** over `F` if `(ℓ, s)` is achievable for some `s`
(Section II, line 262). -/
@[expose] def IsAchievableLength (F : Type*) [Semiring F] (ℓ : ℕ) : Prop :=
  ∃ s : ℝ, prob.IsAchievable F ℓ s

/-- A satisfaction metric `s` is **achievable** over `F` if `(ℓ, s)` is achievable for some code
length `ℓ` (Section II, line 262). -/
@[expose] def IsAchievableSatisfaction (F : Type*) [Semiring F] (s : ℝ) : Prop :=
  ∃ ℓ : ℕ, prob.IsAchievable F ℓ s

/-- A satisfaction metric `s` is achievable over `F` if and only if `s = prob.satisfactionMetric D`
for some valid decoding choice `D`. -/
theorem isAchievableSatisfaction_iff_exists_validDecodingChoice {F : Type*} [Semiring F]
    {s : ℝ} :
    prob.IsAchievableSatisfaction F s ↔
      ∃ D : Fin n → Fin m, prob.IsValidDecodingChoice D ∧ prob.satisfactionMetric D = s := by
  constructor
  · rintro ⟨ℓ, C, rfl⟩
    exact ⟨C.decodeChoice, C.validChoice, rfl⟩
  · rintro ⟨D, hD, rfl⟩
    refine ⟨m, ⟨1, D, hD, fun i y _ ↦ y (D i), fun i x ↦ ?_⟩, rfl⟩
    simp

/-- A satisfaction metric `s` is **generally achievable** over `F` if `(ℓ, s)` is generally
achievable for some code length `ℓ` (Section III-B, line 428). -/
@[expose] def IsGenAchievableSatisfaction (F : Type*) (s : ℝ) : Prop :=
  ∃ ℓ : ℕ, prob.IsGenAchievable F ℓ s

/-- A satisfaction metric `s` is generally achievable over `F` if and only if
`s = prob.satisfactionMetric D` for some valid decoding choice `D`. -/
theorem isGenAchievableSatisfaction_iff_exists_validDecodingChoice {F : Type*} {s : ℝ} :
    prob.IsGenAchievableSatisfaction F s ↔
      ∃ D : Fin n → Fin m, prob.IsValidDecodingChoice D ∧ prob.satisfactionMetric D = s := by
  constructor
  · rintro ⟨ℓ, C, rfl⟩
    exact ⟨C.decodeChoice, C.validChoice, rfl⟩
  · rintro ⟨D, hD, rfl⟩
    exact ⟨m, ⟨id, D, hD, fun i y _ ↦ y (D i), fun _ _ ↦ rfl⟩, rfl⟩

/-- The **feasible region** `ℛ` (`feasibleRegion`), defined as the set of all achievable `(ℓ, s)`
pairs over all linear codes (Section II, line 274). -/
@[expose] def feasibleRegion (F : Type*) [Semiring F] : Set (ℕ × ℝ) :=
  {p : ℕ × ℝ | prob.IsAchievable F p.1 p.2}

/-- Membership in `prob.feasibleRegion F`. -/
@[simp, grind =]
theorem mem_feasibleRegion_iff {F : Type*} [Semiring F] {p : ℕ × ℝ} :
    p ∈ prob.feasibleRegion F ↔ prob.IsAchievable F p.1 p.2 := .rfl

/-- The **general feasible region** `ℛ_gen` over all (not necessarily linear) codes. -/
@[expose] def genFeasibleRegion (F : Type*) : Set (ℕ × ℝ) :=
  {p : ℕ × ℝ | prob.IsGenAchievable F p.1 p.2}

/-- Membership in `prob.genFeasibleRegion F`. -/
@[simp, grind =]
theorem mem_genFeasibleRegion_iff {F : Type*} {p : ℕ × ℝ} :
    p ∈ prob.genFeasibleRegion F ↔ prob.IsGenAchievable F p.1 p.2 := .rfl

/-- The set of all satisfaction metrics achievable by valid decoding choices of `prob` is finite. -/
noncomputable def achievableSatisfactionFinset : Finset ℝ :=
  have := Classical.decEq ℝ
  univ.image fun D : prob.ValidDecodingChoice ↦ prob.satisfactionMetric D.1

/-- Membership in `prob.achievableSatisfactionFinset`. -/
@[simp]
theorem mem_achievableSatisfactionFinset_iff {s : ℝ} :
    s ∈ prob.achievableSatisfactionFinset ↔
      ∃ D : Fin n → Fin m, prob.IsValidDecodingChoice D ∧ prob.satisfactionMetric D = s := by
  classical
  simp only [achievableSatisfactionFinset, mem_image, mem_univ, true_and]
  exact ⟨fun ⟨D, hD⟩ ↦ ⟨D.1, D.2, hD⟩, fun ⟨D, hD, hs⟩ ↦ ⟨⟨D, hD⟩, hs⟩⟩

/-- Every pair `(ℓ, s) ∈ prob.feasibleRegion F` has `s ∈ prob.achievableSatisfactionFinset`. -/
theorem snd_mem_achievableSatisfactionFinset_of_mem_feasibleRegion {F : Type*} [Semiring F]
    {p : ℕ × ℝ} (hp : p ∈ prob.feasibleRegion F) :
    p.2 ∈ prob.achievableSatisfactionFinset := by
  obtain ⟨C, hs⟩ := hp
  exact prob.mem_achievableSatisfactionFinset_iff.mpr ⟨C.decodeChoice, C.validChoice, hs⟩

/-- Every pair `(ℓ, s) ∈ prob.genFeasibleRegion F` has `s ∈ prob.achievableSatisfactionFinset`. -/
theorem snd_mem_achievableSatisfactionFinset_of_mem_genFeasibleRegion {F : Type*}
    {p : ℕ × ℝ} (hp : p ∈ prob.genFeasibleRegion F) :
    p.2 ∈ prob.achievableSatisfactionFinset := by
  obtain ⟨C, hs⟩ := hp
  exact prob.mem_achievableSatisfactionFinset_iff.mpr ⟨C.decodeChoice, C.validChoice, hs⟩

end PPICODProblem

/-! ### 4. Pareto Dominance and Pareto Boundary (`𝒯^*`, `ℛ^*`, `ℓ^*`, `s^*`) -/

/-- A point `p = (ℓ₁, s₁)` **dominates** `q = (ℓ₂, s₂)` (Equation 5, lines 262–266) if and only if
`ℓ₁ ≤ ℓ₂` and `s₁ ≤ s₂` with at least one strict inequality. -/
@[expose] def Dominates (p q : ℕ × ℝ) : Prop :=
  p.1 ≤ q.1 ∧ p.2 ≤ q.2 ∧ (p.1 < q.1 ∨ p.2 < q.2)

/-- Definitional unfolding of `Dominates`. -/
lemma dominates_def (p q : ℕ × ℝ) :
    Dominates p q = (p.1 ≤ q.1 ∧ p.2 ≤ q.2 ∧ (p.1 < q.1 ∨ p.2 < q.2)) := rfl

/-- Logical characterization of `Dominates`. -/
@[simp, grind =]
theorem dominates_iff {p q : ℕ × ℝ} :
    Dominates p q ↔ p.1 ≤ q.1 ∧ p.2 ≤ q.2 ∧ (p.1 < q.1 ∨ p.2 < q.2) := .rfl

/-- `Dominates p q` coincides with the strict product order `p < q` on `ℕ × ℝ`. -/
theorem dominates_iff_lt {p q : ℕ × ℝ} :
    Dominates p q ↔ p < q := by
  rw [dominates_iff, Prod.lt_iff]
  constructor
  · rintro ⟨h1, h2, hlt | hlt⟩
    · exact Or.inl ⟨hlt, h2⟩
    · exact Or.inr ⟨h1, hlt⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨h1.le, h2, Or.inl h1⟩
    · exact ⟨h1, h2.le, Or.inr h2⟩

/-- `Dominates` is irreflexive. -/
theorem Dominates.irrefl (p : ℕ × ℝ) : ¬ Dominates p p := by
  rw [dominates_iff_lt]
  exact lt_irrefl p

/-- `Dominates` is asymmetric. -/
theorem Dominates.asymm {p q : ℕ × ℝ} (h : Dominates p q) : ¬ Dominates q p := by
  rw [dominates_iff_lt] at h ⊢
  exact lt_asymm h

/-- `Dominates` is transitive. -/
theorem Dominates.trans {p q r : ℕ × ℝ} (hpq : Dominates p q) (hqr : Dominates q r) :
    Dominates p r := by
  rw [dominates_iff_lt] at hpq hqr ⊢
  exact hpq.trans hqr

/-- The **Pareto boundary** `𝒯^*` (`paretoBoundary T`) of a set `T ⊆ ℕ × ℝ` of code
length–satisfaction pairs is the set of all non-dominated points in `T` (Section II, line 267). -/
@[expose] def paretoBoundary (T : Set (ℕ × ℝ)) : Set (ℕ × ℝ) :=
  {p ∈ T | ∀ q ∈ T, ¬ Dominates q p}

/-- Definitional unfolding of `paretoBoundary`. -/
lemma paretoBoundary_def (T : Set (ℕ × ℝ)) :
    paretoBoundary T = {p ∈ T | ∀ q ∈ T, ¬ Dominates q p} := rfl

/-- Membership in `paretoBoundary T`. -/
@[simp, grind =]
theorem mem_paretoBoundary_iff {T : Set (ℕ × ℝ)} {p : ℕ × ℝ} :
    p ∈ paretoBoundary T ↔ p ∈ T ∧ ∀ q ∈ T, ¬ Dominates q p := .rfl

/-- Every point on the Pareto boundary `paretoBoundary T` belongs to `T`. -/
theorem paretoBoundary_subset (T : Set (ℕ × ℝ)) : paretoBoundary T ⊆ T :=
  fun _ hp ↦ hp.1

/-- Bridge to `Multiobjective.IsEfficient` (`PaperLib.Optimization.Multiobjective.Basic`):
a point `p` belongs to `paretoBoundary T` if and only if `p` is Pareto efficient on `T` with
respect to the bi-objective map `fun x : ℕ × ℝ ↦ ![((x.1 : ℕ) : ℝ), x.2]`. -/
theorem mem_paretoBoundary_iff_isEfficient {T : Set (ℕ × ℝ)} {p : ℕ × ℝ} :
    p ∈ paretoBoundary T ↔
      Multiobjective.IsEfficient T (fun x : ℕ × ℝ ↦ ![(x.1 : ℝ), x.2]) p := by
  rw [mem_paretoBoundary_iff, Multiobjective.isEfficient_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun q _ ↦ not_congr ?_
  rw [dominates_iff, Pi.lt_def, Pi.le_def, Fin.forall_fin_two, Fin.exists_fin_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_le, Nat.cast_lt]
  tauto

namespace PPICODProblem

variable {n m : ℕ} (prob : PPICODProblem n m)

/-- The **Pareto boundary** `ℛ^*` (`paretoRegion`) of the feasible region `ℛ` of `prob` over `F`
(Section II, line 275). -/
@[expose] def paretoRegion (F : Type*) [Semiring F] : Set (ℕ × ℝ) :=
  paretoBoundary (prob.feasibleRegion F)

/-- Definitional unfolding of `PPICODProblem.paretoRegion`. -/
lemma paretoRegion_def (F : Type*) [Semiring F] :
    prob.paretoRegion F = paretoBoundary (prob.feasibleRegion F) := rfl

/-- The **Pareto boundary** `ℛ_gen^*` of the general feasible region `ℛ_gen` over `F`. -/
@[expose] def genParetoRegion (F : Type*) : Set (ℕ × ℝ) :=
  paretoBoundary (prob.genFeasibleRegion F)

/-- Minimum achievable code length `ℓ^*` over `ℛ^*` (Section II, line 275). -/
@[expose] noncomputable def minAchievableLength (F : Type*) [Semiring F] : ℕ :=
  sInf (Prod.fst '' prob.paretoRegion F)

/-- Minimum achievable satisfaction metric `s^*` over `ℛ^*` (Section II, line 275). -/
@[expose] noncomputable def minAchievableSatisfaction (F : Type*) [Semiring F] : ℝ :=
  sInf (Prod.snd '' prob.paretoRegion F)

/-! ### 5. Remark 2: Specializations to Pliable Index Coding and Classical Index Coding -/

/-- **Remark 2(1)** (lines 281–283): specialization of PPICOD to **pliable index coding (PICOD)**
by setting `P_{i,j} = 1` for all `i ∈ [1:n]` and `j ∈ [1:m] \ H_i`. -/
noncomputable def pliableProblem (H : Fin n → Finset (Fin m)) (hH : ∀ i : Fin n, H i ⊂ univ) :
    PPICODProblem n m :=
  ofSideInfo H hH (fun _ _ ↦ 1)

/-- In the pliable index coding specialization `pliableProblem`, every valid decoding choice `D`
has constant overall satisfaction metric `s = n`. -/
theorem satisfactionMetric_pliableProblem (H : Fin n → Finset (Fin m))
    (hH : ∀ i : Fin n, H i ⊂ univ) {D : Fin n → Fin m}
    (hD : (pliableProblem H hH).IsValidDecodingChoice D) :
    (pliableProblem H hH).satisfactionMetric D = (n : ℝ) := by
  rw [satisfactionMetric_def]
  have h1 : ∀ i : Fin n, (pliableProblem H hH).prefRank i (D i) = 1 := by
    intro i
    have hi : D i ∉ H i := by
      have := hD i
      rwa [pliableProblem, sideInfo_ofSideInfo] at this
    exact prefRank_ofSideInfo_of_notMem H hH (fun _ _ ↦ 1) hi
  simp [h1]

/-- **Remark 2(2)** (lines 284–285): specialization of PPICOD to **classical index coding (ICOD)**
for a prescribed wanted message map `d : Fin n → Fin m` with `d i ∉ H i`, by setting
`P_{i, d_i} = 1` and `P_{i, j} = n + 1` for all `j ∈ [1:m] \ (H_i ∪ {d_i})`. -/
noncomputable def indexCodingProblem (H : Fin n → Finset (Fin m)) (d : Fin n → Fin m)
    (hd : ∀ i : Fin n, d i ∉ H i) : PPICODProblem n m :=
  have hH : ∀ i : Fin n, H i ⊂ univ := fun i ↦
    Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ _, fun h ↦ hd i (h.symm ▸ mem_univ (d i))⟩
  have := Classical.decEq (Fin m)
  ofSideInfo H hH (fun i j ↦ if j = d i then 1 else (n : ℝ) + 1)

@[simp]
theorem sideInfo_indexCodingProblem (H : Fin n → Finset (Fin m)) (d : Fin n → Fin m)
    (hd : ∀ i : Fin n, d i ∉ H i) (i : Fin n) :
    (indexCodingProblem H d hd).sideInfo i = H i :=
  sideInfo_ofSideInfo H
    (fun i ↦ Finset.ssubset_iff_subset_ne.mpr
      ⟨subset_univ _, fun h ↦ hd i (h.symm ▸ mem_univ (d i))⟩)
    _ i

/-- In `indexCodingProblem H d hd`, every valid decoding choice `D` satisfies
`prob.prefRank i (D i) ≥ 1`, with equality iff `D i = d i`. -/
theorem one_le_prefRank_indexCodingProblem (H : Fin n → Finset (Fin m)) (d : Fin n → Fin m)
    (hd : ∀ i : Fin n, d i ∉ H i) {D : Fin n → Fin m}
    (hD : (indexCodingProblem H d hd).IsValidDecodingChoice D) (i : Fin n) :
    1 ≤ (indexCodingProblem H d hd).prefRank i (D i) := by
  have hi : D i ∉ H i := by
    have := hD i
    rwa [indexCodingProblem, sideInfo_ofSideInfo] at this
  rw [indexCodingProblem, prefRank_ofSideInfo_of_notMem _ _ _ hi]
  split_ifs
  · exact le_rfl
  · linarith

/-- **Remark 2(2) Characterization**: in `indexCodingProblem H d hd`, a valid decoding choice `D`
achieves overall satisfaction metric `s = n` if and only if `D = d` (every receiver decodes its
uniquely wanted message `d_i`). -/
theorem satisfactionMetric_indexCodingProblem_eq_iff (H : Fin n → Finset (Fin m))
    (d : Fin n → Fin m) (hd : ∀ i : Fin n, d i ∉ H i) {D : Fin n → Fin m}
    (hD : (indexCodingProblem H d hd).IsValidDecodingChoice D) :
    (indexCodingProblem H d hd).satisfactionMetric D = (n : ℝ) ↔ D = d := by
  classical
  constructor
  · intro hs
    funext i
    by_contra hne
    have hle : ∀ k : Fin n, (1 : ℝ) ≤ (indexCodingProblem H d hd).prefRank k (D k) :=
      one_le_prefRank_indexCodingProblem H d hd hD
    have hlt : (1 : ℝ) < (indexCodingProblem H d hd).prefRank i (D i) := by
      have hi : D i ∉ H i := by
        have := hD i
        rwa [indexCodingProblem, sideInfo_ofSideInfo] at this
      rw [indexCodingProblem, prefRank_ofSideInfo_of_notMem _ _ _ hi, ite_eq_right hne]
      have : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Fin.pos i)
      linarith
    have hsum : (n : ℝ) < (indexCodingProblem H d hd).satisfactionMetric D := by
      calc (n : ℝ) = ∑ _k : Fin n, (1 : ℝ) := by simp
        _ < ∑ k : Fin n, (indexCodingProblem H d hd).prefRank k (D k) :=
          sum_lt_sum (fun k _ ↦ hle k) ⟨i, mem_univ i, hlt⟩
    linarith
  · intro hDd
    subst hDd
    rw [satisfactionMetric_def]
    have h1 : ∀ i : Fin n, (indexCodingProblem H D hd).prefRank i (D i) = 1 := by
      intro i
      rw [indexCodingProblem, prefRank_ofSideInfo_of_notMem _ _ _ (hd i), ite_eq_left rfl]
    simp [h1]

/-- Restriction of a PPICOD problem `prob` to a fixed valid decoding choice `D` yields a canonical
`InformationTheory.GenIndexCoding m n` instance
(`PaperLib.InformationTheory.IndexCoding.Generalized`) with `m` message symbols and `n`
receivers. -/
@[expose] noncomputable def toGenIndexCoding (D : Fin n → Fin m) :
    InformationTheory.GenIndexCoding m n where
  req := D
  side := prob.sideInfo

/-- When `D` is a valid decoding choice for `prob`, the associated generalized index coding
instance `prob.toGenIndexCoding D` is loopless (`D(i) ∉ H_i`). -/
theorem isLoopless_toGenIndexCoding {D : Fin n → Fin m} (hD : prob.IsValidDecodingChoice D) :
    (prob.toGenIndexCoding D).IsLoopless :=
  hD

/-- **Remark 2(1) Canonical Bridge**: an encoding `encode : (Fin m → F) → (Fin ℓ → F)` is a
pliable index encoding (`InformationTheory.IsPliableEncoding`) for the receiver side-information
family `univ.image H` if and only if it extends to a `GeneralCode` for `pliableProblem H hH`. -/
theorem isPliableEncoding_image_sideInfo_iff {F : Type*} {ℓ : ℕ}
    (H : Fin n → Finset (Fin m)) (hH : ∀ i : Fin n, H i ⊂ univ)
    (encode : (Fin m → F) → (Fin ℓ → F)) :
    InformationTheory.IsPliableEncoding (univ.image H) encode ↔
      ∃ C : (pliableProblem H hH).GeneralCode F ℓ, C.encode = encode := by
  classical
  rw [InformationTheory.isPliableEncoding_iff]
  constructor
  · intro h
    have hex : ∀ i : Fin n, ∃ (d : Fin m)
        (dec : (Fin ℓ → F) → ((pliableProblem H hH).sideInfo i → F) → F),
        d ∉ (pliableProblem H hH).sideInfo i ∧
          ∀ x : Fin m → F, dec (encode x) ((pliableProblem H hH).restrictSideInfo i x) = x d := by
      intro i
      obtain ⟨d, dec, hd, hdec⟩ := h (H i) (mem_image_of_mem H (mem_univ i))
      have hsi : (pliableProblem H hH).sideInfo i = H i := sideInfo_ofSideInfo H hH _ i
      refine ⟨d, fun y s ↦ dec (y, fun j : H i ↦ s ⟨j.1, hsi.symm ▸ j.2⟩), hsi ▸ hd, fun x ↦ ?_⟩
      exact hdec x
    choose D dec hD hdec using hex
    exact ⟨⟨encode, D, hD, dec, hdec⟩, rfl⟩
  · rintro ⟨C, rfl⟩ S hS
    obtain ⟨i, _, rfl⟩ := mem_image.mp hS
    have hsi : (pliableProblem H hH).sideInfo i = H i := sideInfo_ofSideInfo H hH _ i
    refine ⟨C.decodeChoice i,
      fun p ↦ C.decode i p.1 (fun j ↦ p.2 ⟨j.1, hsi ▸ j.2⟩), hsi ▸ C.validChoice i, fun x ↦ ?_⟩
    exact C.decode_correct i x

/-- **Remark 2(2) Canonical Bridge**: for any valid decoding choice `D`, an encoding
`encode : (Fin m → F) → (Fin ℓ → F)` is a generalized index encoding
(`InformationTheory.GenIndexCoding.IsIndexEncoding`) for `prob.toGenIndexCoding D` if and only if
it extends to a `GeneralCode` for `prob` with decoding choice `D`. -/
theorem isIndexEncoding_toGenIndexCoding_iff {F : Type*} {ℓ : ℕ}
    (encode : (Fin m → F) → (Fin ℓ → F)) {D : Fin n → Fin m}
    (hD : prob.IsValidDecodingChoice D) :
    (prob.toGenIndexCoding D).IsIndexEncoding encode ↔
      ∃ C : prob.GeneralCode F ℓ, C.encode = encode ∧ C.decodeChoice = D := by
  rw [InformationTheory.GenIndexCoding.isIndexEncoding_iff]
  constructor
  · intro h
    choose dec hdec using h
    refine ⟨⟨encode, D, hD, fun i y s ↦ dec i (y, fun j ↦ s ⟨j.1, j.2⟩), fun i x ↦ ?_⟩, rfl, rfl⟩
    exact hdec i x
  · rintro ⟨C, rfl, rfl⟩ i
    exact ⟨fun p ↦ C.decode i p.1 (fun j ↦ p.2 ⟨j.1, j.2⟩), fun x ↦ C.decode_correct i x⟩

end PPICODProblem

/-! ### 6. Weighted Bipartite Graph Carrier (Section III-A) -/

/-- A **PPICOD graph** `G = (𝕌, [1:m], E, w)` (Section III-A, lines 353–357), representing a
bipartite graph between the receiver set `𝕌 = Fin n` and the message set `[1:m] = Fin m` with edge
set `edges ⊆ Fin n × Fin m` and edge weight map `weight : Fin n × Fin m → ℝ`. -/
@[ext]
structure PPICODGraph (n m : ℕ) where
  /-- The bipartite edge set `E ⊆ 𝕌 × [1:m]`. -/
  edges : Finset (Fin n × Fin m)
  /-- The edge weight function `w : 𝕌 × [1:m] → ℝ`. -/
  weight : Fin n × Fin m → ℝ

namespace PPICODProblem

variable {n m : ℕ} (prob : PPICODProblem n m)

/-- **Bipartite Graph Representation** (Section III-A, Equation 8, lines 353–357): the weighted
bipartite graph `G = (𝕌, [1:m], E, w)` associated with `prob`, with edge set
`E = {(r_u, v) : u ∈ [1:n], v ∈ [1:m] \ H_u}` and weight `w(r_u, v) = P_{u, v}`. -/
noncomputable def toBipartiteGraph : PPICODGraph n m where
  edges :=
    have := Classical.decEq (Fin m)
    univ.filter fun e : Fin n × Fin m ↦ e.2 ∉ prob.sideInfo e.1
  weight e := prob.prefRank e.1 e.2

/-- Membership in the edge set `E` of `prob.toBipartiteGraph` (Equation 8). -/
@[simp, grind =] theorem mem_edges_toBipartiteGraph_iff {e : Fin n × Fin m} :
    e ∈ prob.toBipartiteGraph.edges ↔ e.2 ∉ prob.sideInfo e.1 := by
  classical simp [toBipartiteGraph]

/-- Evaluation of the weight function `w(r_u, v) = P_{u, v}` on `prob.toBipartiteGraph`. -/
@[simp, grind =] theorem weight_toBipartiteGraph (e : Fin n × Fin m) :
    prob.toBipartiteGraph.weight e = prob.prefRank e.1 e.2 := by simp [toBipartiteGraph]

/-- When `prob.HasPositiveRanks` holds, every edge `e ∈ E` of `prob.toBipartiteGraph` has strictly
positive weight `w(e) ∈ ℝ⁺` (Section III-A, line 357). -/
theorem weight_toBipartiteGraph_pos (hpos : prob.HasPositiveRanks) {e : Fin n × Fin m}
    (he : e ∈ prob.toBipartiteGraph.edges) : 0 < prob.toBipartiteGraph.weight e :=
  hpos e.1 e.2 (prob.mem_edges_toBipartiteGraph_iff.mp he)

end PPICODProblem

end Papers.arxiv_2305_06577
