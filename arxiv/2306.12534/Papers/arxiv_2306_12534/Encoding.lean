module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xi Chen, Binghui Peng, "Memory-Query
   Tradeoffs for Randomized Convex Optimization", arXiv:2306.12534v1,
   https://arxiv.org/abs/2306.12534v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_12534.Defs

import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# Hierarchical Encoding Algorithm, Size Upper Bound, Row Deletion, and RLI Existence

This module formalizes Algorithm 1 and the first half of Section 4.3 (`main.tex:1192-1453`) of
Xi Chen and Binghui Peng, *Memory-Query Tradeoffs for Randomized Convex Optimization*
(`arXiv:2306.12534`):

- `sSum`, `alphaLevel`, and `submatrixOfFinset` (row-index submatrices immune to duplicate rows).
- Algorithm \ref{algo:encode} (`main.tex:1263-1285`): `orthSubmatrices`, `validSubmatrices`,
  `encodedBlock`, `encodedLevelSet`, and `encodedSet`.
- `card_encodedLevelSet_le` (Lemma `main.tex:1325-1344`) and `card_encodedSet_le`
  (Lemma \ref{lem:upper-size}, `main.tex:1312-1315`): $|\mathcal{A}| \le |\mathrm{SignMatrix}| / d$.
- `exists_delete_rows_large_cover` (Lemma \ref{lem:delete}, `main.tex:1366-1406`): deleting
  `t` row indices retains at least a $(1 - 10 n / d)^t$ fraction of any subset of orthogonal
  entries.
- `exists_rli_in_separated_set` (Lemma \ref{lem:exist}, `main.tex:1420-1452`): any sufficiently
  large `α`-separated set of unit vectors contains an `(α / 4)`-RLI sequence of length `L`.
-/

public section

noncomputable section

open Real Set
open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_2306_12534

/-! ### 1. Level Parameters and Row-Index Submatrices -/

/-- Partial sum $s_{\le h} = \sum_{i = 1}^{h} s_i$ excluding $s_0$ (`main.tex:1217`). -/
def sSum (sStep : ℕ → ℕ) (h : ℕ) : ℕ :=
  ∑ i ∈ Finset.range h, sStep (i + 1)

/-- `sSum` at level `0` is `0`. -/
@[simp]
theorem sSum_zero (sStep : ℕ → ℕ) : sSum sStep 0 = 0 := by
  simp [sSum]

/-- Recurrence `sSum sStep (h + 1) = sSum sStep h + sStep (h + 1)`. -/
theorem sSum_succ (sStep : ℕ → ℕ) (h : ℕ) :
    sSum sStep (h + 1) = sSum sStep h + sStep (h + 1) := by
  simp [sSum, Finset.sum_range_succ]

/-- Doubly exponentially decreasing cover radius $\alpha_h = d^{-8^{h+1}}$ (`main.tex:1221`). -/
def alphaLevel (d h : ℕ) : ℝ :=
  (1 / (d : ℝ)) ^ (8 ^ (h + 1))

/-- At level `0`, `alphaLevel d 0 = 1 / d^8`. -/
theorem alphaLevel_zero (d : ℕ) : alphaLevel d 0 = 1 / (d : ℝ) ^ 8 := by
  simp [alphaLevel]

/-- Recurrence `alphaLevel d (h + 1) = (alphaLevel d h) ^ 8`. -/
theorem alphaLevel_succ (d h : ℕ) : alphaLevel d (h + 1) = (alphaLevel d h) ^ 8 := by
  unfold alphaLevel
  rw [← pow_mul, pow_succ]

/-- `alphaLevel d h > 0` whenever `1 ≤ d`. -/
theorem alphaLevel_pos {d : ℕ} (hd : 1 ≤ d) (h : ℕ) : 0 < alphaLevel d h := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  unfold alphaLevel
  positivity

/-- `alphaLevel d h ≤ 1` whenever `1 ≤ d`. -/
theorem alphaLevel_le_one {d : ℕ} (hd : 1 ≤ d) (h : ℕ) : alphaLevel d h ≤ 1 := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  unfold alphaLevel
  exact pow_le_one₀ (by positivity) (div_le_one_of_le₀ hd1 (by positivity))

/-- Submatrix of `A : SignMatrix m d` indexed by a `Finset` of row indices `I ⊆ Fin m`. -/
def submatrixOfFinset {m d : ℕ} (A : SignMatrix m d) (I : Finset (Fin m)) :
    SignMatrix I.card d :=
  submatrixRows A (I.orderEmbOfFin rfl)

/-- For `I = Finset.univ`, `submatrixOfFinset A I` coincides with `A` up to `Fintype.card_fin`. -/
theorem row_mem_range_orderEmbOfFin {m : ℕ} (I : Finset (Fin m)) {i : Fin m} :
    (∃ idx : Fin I.card, I.orderEmbOfFin rfl idx = i) ↔ i ∈ I := by
  constructor
  · rintro ⟨idx, rfl⟩
    exact Finset.orderEmbOfFin_mem I rfl idx
  · intro hi
    refine ⟨(I.orderIsoOfFin rfl).symm ⟨i, hi⟩, ?_⟩
    exact congrArg Subtype.val ((I.orderIsoOfFin rfl).apply_symm_apply ⟨i, hi⟩)

/-- `matMulInfNorm` on `submatrixOfFinset A I` checks all row indices `i ∈ I`. -/
theorem matMulInfNorm_submatrixOfFinset_le_iff {m d : ℕ} (A : SignMatrix m d)
    (I : Finset (Fin m)) (x : EuclideanSpace ℝ (Fin d)) {ξ : ℝ} (hξ : 0 ≤ ξ) :
    matMulInfNorm (submatrixOfFinset A I) x ≤ ξ ↔ ∀ i ∈ I, |⟪rowVec A i, x⟫_ℝ| ≤ ξ := by
  rw [matMulInfNorm_le_iff _ _ hξ]
  constructor
  · intro h i hi
    obtain ⟨idx, rfl⟩ := (row_mem_range_orderEmbOfFin I).mpr hi
    have hidx := h idx
    simpa only [rowVec_eq_rademacher, submatrixOfFinset, submatrixRows_apply] using hidx
  · intro h idx
    have hi := h (I.orderEmbOfFin rfl idx) (Finset.orderEmbOfFin_mem I rfl idx)
    simpa only [rowVec_eq_rademacher, submatrixOfFinset, submatrixRows_apply] using hi

/-- Membership in `answerTable` of `submatrixOfFinset A I` is characterized directly by row
indices in `I`. -/
theorem mem_answerTable_submatrixOfFinset_iff {d k n m : ℕ} (P : DetCOVGProtocol d k n)
    (M : Fin (d * k) → Bool) (A : SignMatrix m d) (I : Finset (Fin m))
    (V : Finset (Fin d → Bool)) {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ answerTable P M (submatrixOfFinset A I) V ↔
      ∃ v ∈ V, ∃ R : Fin n → Option (Fin d → Bool),
        (∀ j : Fin n, ∀ r, R j = some r → ∃ i ∈ I, A i = r) ∧ P.bobOut M v R = x := by
  rw [mem_answerTable_iff]
  constructor
  · rintro ⟨v, hv, R, hR, hx⟩
    rw [validRowTuple_iff] at hR
    refine ⟨v, hv, R, fun j r hr => ?_, hx⟩
    obtain ⟨idx, hidx⟩ := hR j r hr
    exact ⟨I.orderEmbOfFin rfl idx, Finset.orderEmbOfFin_mem I rfl idx,
      by simpa only [submatrixOfFinset, submatrixRows_apply] using hidx⟩
  · rintro ⟨v, hv, R, hR, hx⟩
    refine ⟨v, hv, R, ?_, hx⟩
    rw [validRowTuple_iff]
    intro j r hr
    obtain ⟨i, hi, hAi⟩ := hR j r hr
    obtain ⟨idx, rfl⟩ := (row_mem_range_orderEmbOfFin I).mpr hi
    exact ⟨idx, by simpa only [submatrixOfFinset, submatrixRows_apply] using hAi⟩

/-- `orthEntries` of `submatrixOfFinset A Finset.univ` equals `orthEntries` of `A`. -/
theorem orthEntries_submatrixOfFinset_univ {d k n m : ℕ} (P : DetCOVGProtocol d k n)
    {ξ' : ℝ} (hξ' : 0 ≤ ξ') (M : Fin (d * k) → Bool) (A : SignMatrix m d)
    (V : Finset (Fin d → Bool)) :
    orthEntries P ξ' M (submatrixOfFinset A Finset.univ) V = orthEntries P ξ' M A V := by
  ext x
  rw [mem_orthEntries_iff, mem_orthEntries_iff, mem_answerTable_submatrixOfFinset_iff,
    mem_answerTable_iff, matMulInfNorm_submatrixOfFinset_le_iff A Finset.univ x hξ',
    matMulInfNorm_le_iff A x hξ']
  simp only [Finset.mem_univ, true_and, forall_true_left, validRowTuple_iff]

/-- If `I₁` and `I₂` have the same elements (`I₁ = I₂`), `orthEntries` of `submatrixRows` along
`orderEmbOfFin` matches `submatrixOfFinset`. -/
theorem orthEntries_submatrixRows_orderEmb {d k n m m' : ℕ} (P : DetCOVGProtocol d k n)
    (ξ' : ℝ) (M : Fin (d * k) → Bool) (A : SignMatrix m d)
    (I : Finset (Fin m)) (hI : I.card = m') (V : Finset (Fin d → Bool)) :
    orthEntries P ξ' M (submatrixRows A (I.orderEmbOfFin hI)) V =
      orthEntries P ξ' M (submatrixOfFinset A I) V := by
  subst hI
  rfl

/-! ### 2. Algorithm 1 (`algo:encode`): Hierarchical Encoding Definitions -/

/-- The set $\mathcal{I}_{h, \mathbf{x}_1, \dots, \mathbf{x}_L}$ of `s_h × d` sign matrices
whose rows are `ξ'`-orthogonal to all `x i` (`main.tex:1273`). -/
def orthSubmatrices {d s_h L : ℕ} (ξ' : ℝ) (x : Fin L → EuclideanSpace ℝ (Fin d)) :
    Finset (SignMatrix s_h d) :=
  let _ : DecidablePred (fun B : SignMatrix s_h d => ∀ i : Fin L, matMulInfNorm B (x i) ≤ ξ') :=
    Classical.decPred _
  Finset.univ.filter fun B : SignMatrix s_h d => ∀ i : Fin L, matMulInfNorm B (x i) ≤ ξ'

/-- Membership characterization for `orthSubmatrices`. -/
theorem mem_orthSubmatrices_iff {d s_h L : ℕ} (ξ' : ℝ) (x : Fin L → EuclideanSpace ℝ (Fin d))
    {B : SignMatrix s_h d} :
    B ∈ orthSubmatrices ξ' x ↔ ∀ i : Fin L, matMulInfNorm B (x i) ≤ ξ' := by
  classical
  simp [orthSubmatrices]

/-- The candidate submatrix set $\mathcal{S}_{\mathbf{M}, P_h, \mathbf{A}_{h,1}}$
(`main.tex:1270-1276`): union of `orthSubmatrices ξ' x` over all `γ`-RLI sequences of length `L`
in `orthEntries P ξ' M A₁ V`. -/
def validSubmatrices {d k n m₁ : ℕ} (s_h L : ℕ) (P : DetCOVGProtocol d k n) (ξ' γ : ℝ)
    (V : Finset (Fin d → Bool)) (M : Fin (d * k) → Bool) (A₁ : SignMatrix m₁ d) :
    Finset (SignMatrix s_h d) :=
  let _ : DecidablePred (fun B : SignMatrix s_h d =>
    ∃ x : Fin L → EuclideanSpace ℝ (Fin d),
      (∀ i : Fin L, x i ∈ orthEntries P ξ' M A₁ V) ∧
      IsRLI γ x ∧ ∀ i : Fin L, matMulInfNorm B (x i) ≤ ξ') := Classical.decPred _
  Finset.univ.filter fun B : SignMatrix s_h d =>
    ∃ x : Fin L → EuclideanSpace ℝ (Fin d),
      (∀ i : Fin L, x i ∈ orthEntries P ξ' M A₁ V) ∧
      IsRLI γ x ∧ ∀ i : Fin L, matMulInfNorm B (x i) ≤ ξ'

/-- Membership characterization for `validSubmatrices`. -/
theorem mem_validSubmatrices_iff {d k n m₁ : ℕ} (s_h L : ℕ) (P : DetCOVGProtocol d k n)
    (ξ' γ : ℝ) (V : Finset (Fin d → Bool)) (M : Fin (d * k) → Bool) (A₁ : SignMatrix m₁ d)
    {B : SignMatrix s_h d} :
    B ∈ validSubmatrices s_h L P ξ' γ V M A₁ ↔
      ∃ x : Fin L → EuclideanSpace ℝ (Fin d),
        (∀ i : Fin L, x i ∈ orthEntries P ξ' M A₁ V) ∧
        IsRLI γ x ∧ ∀ i : Fin L, matMulInfNorm B (x i) ≤ ξ' := by
  classical
  simp [validSubmatrices]

/-- The block of full sign matrices $\mathcal{J}_{\mathbf{M}, P_h, \mathbf{A}_{h,1}}$
reassembled from `A₁`, `A₂ ∈ validSubmatrices`, and arbitrary `A₃` (`main.tex:1277`). -/
def encodedBlock {d k n m₁ s_h m₃ : ℕ} (L : ℕ) (P : DetCOVGProtocol d k n) (ξ' γ : ℝ)
    (V : Finset (Fin d → Bool)) (M : Fin (d * k) → Bool)
    (part : RowPartition (d / 2) m₁ s_h m₃) (A₁ : SignMatrix m₁ d) :
    Finset (SignMatrix (d / 2) d) :=
  ((validSubmatrices s_h L P ξ' γ V M A₁) ×ˢ (Finset.univ : Finset (SignMatrix m₃ d))).image
    fun p => part.reassemble A₁ p.1 p.2

/-- The set $\mathcal{A}_{h+1}$ of full sign matrices encoded at level `h + 1`
(0-indexed by `h`, `main.tex:1268-1282`), keeping only blocks satisfying
`|\mathcal{S}| \cdot 2^{2kd} \le 2^{s_{h+1} d}` (i.e. $|\mathcal{S}| \le \Gamma_{h+1}$). -/
def encodedLevelSet {d k n : ℕ} (sStep : ℕ → ℕ) (L : ℕ) (P : DetCOVGProtocol d k n)
    (ξ' : ℝ) (V : Finset (Fin d → Bool)) (h : ℕ) : Finset (SignMatrix (d / 2) d) :=
  let m₁ := d / 2 - sSum sStep (h + 1)
  let s_h := sStep (h + 1)
  let m₃ := sSum sStep h
  let γ := alphaLevel d h / 4
  let triples := (Finset.univ : Finset ((Fin (d * k) → Bool) ×
      RowPartition (d / 2) m₁ s_h m₃ × SignMatrix m₁ d)).filter fun t =>
    (validSubmatrices s_h L P ξ' γ V t.1 t.2.2).card * 2 ^ (2 * k * d) ≤ 2 ^ (s_h * d)
  triples.biUnion fun t => encodedBlock L P ξ' γ V t.1 t.2.1 t.2.2

/-- The full encoded matrix set $\mathcal{A} = \bigcup_{h = 0}^{H - 1} \mathcal{A}_{h+1}$
(`main.tex:1283`). -/
def encodedSet {d k n : ℕ} (H : ℕ) (sStep : ℕ → ℕ) (L : ℕ) (P : DetCOVGProtocol d k n)
    (ξ' : ℝ) (V : Finset (Fin d → Bool)) : Finset (SignMatrix (d / 2) d) :=
  (Finset.range H).biUnion fun h => encodedLevelSet sStep L P ξ' V h

/-- Any reassembled matrix with `A₂ ∈ validSubmatrices` belongs to `encodedBlock`. -/
theorem mem_encodedBlock_of_mem {d k n m₁ s_h m₃ : ℕ} {L : ℕ} {P : DetCOVGProtocol d k n}
    {ξ' γ : ℝ} {V : Finset (Fin d → Bool)} {M : Fin (d * k) → Bool}
    {part : RowPartition (d / 2) m₁ s_h m₃} {A₁ : SignMatrix m₁ d}
    {A₂ : SignMatrix s_h d} (hA₂ : A₂ ∈ validSubmatrices s_h L P ξ' γ V M A₁)
    (A₃ : SignMatrix m₃ d) :
    part.reassemble A₁ A₂ A₃ ∈ encodedBlock L P ξ' γ V M part A₁ := by
  unfold encodedBlock
  exact Finset.mem_image.mpr ⟨(A₂, A₃), Finset.mem_product.mpr ⟨hA₂, Finset.mem_univ A₃⟩, rfl⟩

/-- Any matrix in an `encodedBlock` whose `validSubmatrices` passes the threshold belongs to
`encodedLevelSet`. -/
theorem mem_encodedLevelSet_of_mem_block {d k n : ℕ} {sStep : ℕ → ℕ} {L : ℕ}
    {P : DetCOVGProtocol d k n} {ξ' : ℝ} {V : Finset (Fin d → Bool)} {h : ℕ}
    {M : Fin (d * k) → Bool}
    {part : RowPartition (d / 2) (d / 2 - sSum sStep (h + 1)) (sStep (h + 1)) (sSum sStep h)}
    {A₁ : SignMatrix (d / 2 - sSum sStep (h + 1)) d}
    (hthresh : (validSubmatrices (sStep (h + 1)) L P ξ' (alphaLevel d h / 4) V M A₁).card *
      2 ^ (2 * k * d) ≤ 2 ^ (sStep (h + 1) * d))
    {A : SignMatrix (d / 2) d}
    (hA : A ∈ encodedBlock L P ξ' (alphaLevel d h / 4) V M part A₁) :
    A ∈ encodedLevelSet sStep L P ξ' V h := by
  unfold encodedLevelSet
  refine Finset.mem_biUnion.mpr ⟨(M, part, A₁), ?_, hA⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hthresh⟩

/-- Membership in any level `h < H` implies membership in `encodedSet`. -/
theorem mem_encodedSet_of_mem_level {d k n : ℕ} {H : ℕ} {sStep : ℕ → ℕ} {L : ℕ}
    {P : DetCOVGProtocol d k n} {ξ' : ℝ} {V : Finset (Fin d → Bool)} {h : ℕ} (hh : h < H)
    {A : SignMatrix (d / 2) d} (hA : A ∈ encodedLevelSet sStep L P ξ' V h) :
    A ∈ encodedSet H sStep L P ξ' V := by
  unfold encodedSet
  exact Finset.mem_biUnion.mpr ⟨h, Finset.mem_range.mpr hh, hA⟩

/-! ### 3. Lemma 4.11 (`lem:upper-size`): Cardinality Upper Bound on `encodedSet` -/

/-- **Level-wise Upper Bound (`main.tex:1325-1344`)**: when `sSum sStep (h + 1) ≤ d / 2` and
`3 ≤ k`, the `h`-th encoded level set has size at most `|SignMatrix (d / 2) d| / d^2`. -/
theorem card_encodedLevelSet_le {d k n : ℕ} (hd : 1 ≤ d) (hk : 3 ≤ k)
    (sStep : ℕ → ℕ) (L : ℕ) (P : DetCOVGProtocol d k n)
    (ξ' : ℝ) (V : Finset (Fin d → Bool)) (h : ℕ)
    (hsum : sSum sStep (h + 1) ≤ d / 2) :
    ((encodedLevelSet sStep L P ξ' V h).card : ℝ) ≤
      (Fintype.card (SignMatrix (d / 2) d) : ℝ) / (d : ℝ) ^ 2 := by
  set m₁ := d / 2 - sSum sStep (h + 1)
  set s_h := sStep (h + 1)
  set m₃ := sSum sStep h
  set γ := alphaLevel d h / 4
  have hrow_sum : m₁ + s_h + m₃ = d / 2 := by
    have hrec := sSum_succ sStep h
    omega
  set triples := (Finset.univ : Finset ((Fin (d * k) → Bool) ×
      RowPartition (d / 2) m₁ s_h m₃ × SignMatrix m₁ d)).filter fun t =>
    (validSubmatrices s_h L P ξ' γ V t.1 t.2.2).card * 2 ^ (2 * k * d) ≤ 2 ^ (s_h * d)
  have hcard_sign : ∀ m : ℕ, Fintype.card (SignMatrix m d) = 2 ^ (m * d) := fun m =>
    card_signMatrix m d
  have hpart_le : Fintype.card (RowPartition (d / 2) m₁ s_h m₃) ≤ 2 ^ d := by
    calc
      Fintype.card (RowPartition (d / 2) m₁ s_h m₃)
          ≤ 3 ^ (d / 2) := RowPartition.card_le_three_pow
      _ ≤ 4 ^ (d / 2) := Nat.pow_le_pow_left (by norm_num) _
      _ = (2 ^ 2) ^ (d / 2) := by norm_num
      _ = 2 ^ (2 * (d / 2)) := (pow_mul 2 2 (d / 2)).symm
      _ ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) (by omega)
  have htriples_card : triples.card ≤ 2 ^ (d * k) * 2 ^ d * 2 ^ (m₁ * d) := by
    calc
      triples.card
          ≤ Fintype.card ((Fin (d * k) → Bool) ×
              RowPartition (d / 2) m₁ s_h m₃ × SignMatrix m₁ d) := by
            exact (Finset.card_filter_le _ _).trans_eq Finset.card_univ
      _ = 2 ^ (d * k) * (Fintype.card (RowPartition (d / 2) m₁ s_h m₃) * 2 ^ (m₁ * d)) := by
            simp [Fintype.card_prod, hcard_sign]
      _ ≤ 2 ^ (d * k) * (2 ^ d * 2 ^ (m₁ * d)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hpart_le)
      _ = 2 ^ (d * k) * 2 ^ d * 2 ^ (m₁ * d) := by ring
  have hnat_bound : (encodedLevelSet sStep L P ξ' V h).card * 2 ^ (2 * k * d) ≤
      2 ^ (d * k) * 2 ^ d * 2 ^ ((d / 2) * d) := by
    have hbi : (encodedLevelSet sStep L P ξ' V h).card ≤
        ∑ t ∈ triples, (encodedBlock L P ξ' γ V t.1 t.2.1 t.2.2).card :=
      Finset.card_biUnion_le
    calc
      (encodedLevelSet sStep L P ξ' V h).card * 2 ^ (2 * k * d)
          ≤ (∑ t ∈ triples, (encodedBlock L P ξ' γ V t.1 t.2.1 t.2.2).card) * 2 ^ (2 * k * d) :=
            Nat.mul_le_mul_right _ hbi
      _ = ∑ t ∈ triples, (encodedBlock L P ξ' γ V t.1 t.2.1 t.2.2).card * 2 ^ (2 * k * d) :=
            Finset.sum_mul _ _ _
      _ ≤ ∑ _t ∈ triples, 2 ^ (s_h * d) * 2 ^ (m₃ * d) := by
            refine Finset.sum_le_sum fun t ht => ?_
            have hthresh : (validSubmatrices s_h L P ξ' γ V t.1 t.2.2).card * 2 ^ (2 * k * d) ≤
                2 ^ (s_h * d) := (Finset.mem_filter.mp ht).2
            have hblk : (encodedBlock L P ξ' γ V t.1 t.2.1 t.2.2).card ≤
                (validSubmatrices s_h L P ξ' γ V t.1 t.2.2).card * 2 ^ (m₃ * d) := by
              unfold encodedBlock
              calc
                (((validSubmatrices s_h L P ξ' γ V t.1 t.2.2) ×ˢ
                    (Finset.univ : Finset (SignMatrix m₃ d))).image _).card
                    ≤ ((validSubmatrices s_h L P ξ' γ V t.1 t.2.2) ×ˢ
                        (Finset.univ : Finset (SignMatrix m₃ d))).card := Finset.card_image_le
                _ = (validSubmatrices s_h L P ξ' γ V t.1 t.2.2).card * 2 ^ (m₃ * d) := by
                      rw [Finset.card_product, Finset.card_univ, hcard_sign]
            calc
              (encodedBlock L P ξ' γ V t.1 t.2.1 t.2.2).card * 2 ^ (2 * k * d)
                  ≤ ((validSubmatrices s_h L P ξ' γ V t.1 t.2.2).card * 2 ^ (m₃ * d)) *
                      2 ^ (2 * k * d) := Nat.mul_le_mul_right _ hblk
              _ = ((validSubmatrices s_h L P ξ' γ V t.1 t.2.2).card * 2 ^ (2 * k * d)) *
                    2 ^ (m₃ * d) := by ring
              _ ≤ 2 ^ (s_h * d) * 2 ^ (m₃ * d) := Nat.mul_le_mul_right _ hthresh
      _ = triples.card * (2 ^ (s_h * d) * 2 ^ (m₃ * d)) := by
            rw [Finset.sum_const, smul_eq_mul]
      _ ≤ (2 ^ (d * k) * 2 ^ d * 2 ^ (m₁ * d)) * (2 ^ (s_h * d) * 2 ^ (m₃ * d)) :=
            Nat.mul_le_mul_right _ htriples_card
      _ = 2 ^ (d * k) * 2 ^ d * (2 ^ (m₁ * d) * 2 ^ (s_h * d) * 2 ^ (m₃ * d)) := by ring
      _ = 2 ^ (d * k) * 2 ^ d * 2 ^ ((d / 2) * d) := by
            congr 1
            rw [← pow_add, ← pow_add]
            congr 1
            calc
              m₁ * d + s_h * d + m₃ * d = (m₁ + s_h + m₃) * d := by ring
              _ = (d / 2) * d := by rw [hrow_sum]
  -- Cancel `2 ^ (d * k)` and use `d ^ 2 * 2 ^ d ≤ 2 ^ (3 * d) ≤ 2 ^ (k * d)`.
  have hcancel : (encodedLevelSet sStep L P ξ' V h).card * 2 ^ (k * d) ≤
      2 ^ d * 2 ^ ((d / 2) * d) := by
    have hpos : 0 < 2 ^ (d * k) := by positivity
    refine Nat.le_of_mul_le_mul_left ?_ hpos
    have hlhs : 2 ^ (d * k) * ((encodedLevelSet sStep L P ξ' V h).card * 2 ^ (k * d)) =
        (encodedLevelSet sStep L P ξ' V h).card * 2 ^ (2 * k * d) := by
      have h2 : 2 ^ (d * k) * 2 ^ (k * d) = 2 ^ (2 * k * d) := by
        rw [← pow_add]; congr 1; ring
      calc
        2 ^ (d * k) * ((encodedLevelSet sStep L P ξ' V h).card * 2 ^ (k * d))
            = (encodedLevelSet sStep L P ξ' V h).card * (2 ^ (d * k) * 2 ^ (k * d)) := by ring
        _ = (encodedLevelSet sStep L P ξ' V h).card * 2 ^ (2 * k * d) := by rw [h2]
    rw [hlhs]
    simpa [mul_assoc] using hnat_bound
  have hd2_le : d ^ 2 * 2 ^ d ≤ 2 ^ (k * d) := by
    have hlt : d < 2 ^ d := Nat.lt_two_pow_self
    have hsq : d ^ 2 ≤ 2 ^ (2 * d) := by
      calc
        d ^ 2 ≤ (2 ^ d) ^ 2 := Nat.pow_le_pow_left hlt.le 2
        _ = 2 ^ (2 * d) := by rw [← pow_mul, mul_comm]
    calc
      d ^ 2 * 2 ^ d ≤ 2 ^ (2 * d) * 2 ^ d := Nat.mul_le_mul_right _ hsq
      _ = 2 ^ (3 * d) := by rw [← pow_add]; congr 1; ring
      _ ≤ 2 ^ (k * d) := Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right d hk)
  have hfinal_nat : (encodedLevelSet sStep L P ξ' V h).card * d ^ 2 ≤
      Fintype.card (SignMatrix (d / 2) d) := by
    rw [hcard_sign]
    have h2d_pos : 0 < 2 ^ d := by positivity
    refine Nat.le_of_mul_le_mul_right ?_ h2d_pos
    calc
      (encodedLevelSet sStep L P ξ' V h).card * d ^ 2 * 2 ^ d
          = (encodedLevelSet sStep L P ξ' V h).card * (d ^ 2 * 2 ^ d) := by ring
      _ ≤ (encodedLevelSet sStep L P ξ' V h).card * 2 ^ (k * d) := Nat.mul_le_mul_left _ hd2_le
      _ ≤ 2 ^ d * 2 ^ ((d / 2) * d) := hcancel
      _ = 2 ^ ((d / 2) * d) * 2 ^ d := mul_comm _ _
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  rw [le_div_iff₀ (sq_pos_of_pos hd_pos)]
  exact_mod_cast hfinal_nat

/-- **Lemma \ref{lem:upper-size} (`main.tex:1312-1315`)**: if `H ≤ d`, `3 ≤ k`, and
`sSum sStep H ≤ d / 2`, then `|encodedSet| ≤ |SignMatrix (d / 2) d| / d`. -/
theorem card_encodedSet_le {d k n : ℕ} (hd : 1 ≤ d) (hk : 3 ≤ k)
    (H : ℕ) (hHd : H ≤ d) (sStep : ℕ → ℕ) (hsumH : sSum sStep H ≤ d / 2)
    (L : ℕ) (P : DetCOVGProtocol d k n) (ξ' : ℝ) (V : Finset (Fin d → Bool)) :
    ((encodedSet H sStep L P ξ' V).card : ℝ) ≤
      (Fintype.card (SignMatrix (d / 2) d) : ℝ) / (d : ℝ) := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  have hsum_mono : ∀ h < H, sSum sStep (h + 1) ≤ d / 2 := by
    intro h hh
    have hle : sSum sStep (h + 1) ≤ sSum sStep H :=
      Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
    exact hle.trans hsumH
  have hbi : ((encodedSet H sStep L P ξ' V).card : ℝ) ≤
      ∑ h ∈ Finset.range H, ((encodedLevelSet sStep L P ξ' V h).card : ℝ) := by
    exact_mod_cast (Finset.card_biUnion_le (s := Finset.range H)
      (t := fun h => encodedLevelSet sStep L P ξ' V h))
  calc
    ((encodedSet H sStep L P ξ' V).card : ℝ)
        ≤ ∑ h ∈ Finset.range H, ((encodedLevelSet sStep L P ξ' V h).card : ℝ) := hbi
    _ ≤ ∑ _h ∈ Finset.range H, (Fintype.card (SignMatrix (d / 2) d) : ℝ) / (d : ℝ) ^ 2 := by
          refine Finset.sum_le_sum fun h hh => ?_
          exact card_encodedLevelSet_le hd hk sStep L P ξ' V h
            (hsum_mono h (Finset.mem_range.mp hh))
    _ = (H : ℝ) * ((Fintype.card (SignMatrix (d / 2) d) : ℝ) / (d : ℝ) ^ 2) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ (d : ℝ) * ((Fintype.card (SignMatrix (d / 2) d) : ℝ) / (d : ℝ) ^ 2) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact_mod_cast hHd
    _ = (Fintype.card (SignMatrix (d / 2) d) : ℝ) / (d : ℝ) := by
          field_simp [hd_pos.ne']

/-! ### 4. Lemma 4.13 (`lem:delete`): Deleting Rows Preserves Orthogonal Cover Entries -/

/-- Single-row deletion step (`main.tex:1383-1406`): for any row-index subset `I` with
`d / 10 ≤ I.card`, deleting a suitable row index `r ∈ I` retains at least a `(1 - 10 n / d)`
fraction of `orthEntries (submatrixOfFinset A I) ∩ N_cov`. -/
private lemma exists_erase_one_row {d k n : ℕ} (hd : 1 ≤ d) (P : DetCOVGProtocol d k n)
    {ξ' : ℝ} (hξ' : 0 ≤ ξ') (M : Fin (d * k) → Bool) (A : SignMatrix (d / 2) d)
    (V : Finset (Fin d → Bool)) (N_cov : Finset (EuclideanSpace ℝ (Fin d)))
    (I : Finset (Fin (d / 2))) (hI_lb : (d : ℝ) / 10 ≤ (I.card : ℝ)) :
    ∃ r ∈ I,
      (1 - 10 * (n : ℝ) / (d : ℝ)) *
        ((orthEntries P ξ' M (submatrixOfFinset A I) V ∩ N_cov).card : ℝ) ≤
        ((orthEntries P ξ' M (submatrixOfFinset A (I.erase r)) V ∩ N_cov).card : ℝ) := by
  classical
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  have hI_pos_r : (0 : ℝ) < I.card := lt_of_lt_of_le (by positivity) hI_lb
  have hI_ne : I.Nonempty := Finset.card_pos.mp (by exact_mod_cast hI_pos_r)
  let S : Finset (Fin (d / 2)) → Finset (EuclideanSpace ℝ (Fin d)) := fun J =>
    orthEntries P ξ' M (submatrixOfFinset A J) V ∩ N_cov
  -- Double counting: each `x ∈ S I` survives at least `I.card - n` row-index deletions.
  have hdouble : ((I.card : ℝ) - (n : ℝ)) * ((S I).card : ℝ) ≤
      ∑ r ∈ I, ((S (I.erase r)).card : ℝ) := by
    have heach : ∀ x ∈ S I,
        (I.card : ℝ) - (n : ℝ) ≤ ∑ r ∈ I, (if x ∈ S (I.erase r) then (1 : ℝ) else 0) := by
      intro x hx
      have hx_orth : x ∈ orthEntries P ξ' M (submatrixOfFinset A I) V := (Finset.mem_inter.mp hx).1
      have hx_cov : x ∈ N_cov := (Finset.mem_inter.mp hx).2
      rw [mem_orthEntries_iff, mem_answerTable_submatrixOfFinset_iff,
        matMulInfNorm_submatrixOfFinset_le_iff A I x hξ'] at hx_orth
      obtain ⟨⟨v, hv, R, hR, hbob⟩, hAx⟩ := hx_orth
      -- Collect at most `n` row indices in `I` witnessing all `some` entries of `R`.
      let used : Finset (Fin (d / 2)) :=
        (Finset.univ : Finset (Fin n)).biUnion fun j =>
          match h : R j with
          | none => ∅
          | some row => {Classical.choose (hR j row h)}
      have hused_card : used.card ≤ n := by
        calc
          used.card ≤ ∑ j : Fin n,
              (match h : R j with
                | none => (∅ : Finset (Fin (d / 2)))
                | some row => {Classical.choose (hR j row h)}).card := Finset.card_biUnion_le
          _ ≤ ∑ _j : Fin n, 1 := by
                refine Finset.sum_le_sum fun j _ => ?_
                split <;> simp
          _ = n := by simp
      have hsurv : ∀ r ∈ I \ used, x ∈ S (I.erase r) := by
        intro r hr
        have hrI : r ∈ I := (Finset.mem_sdiff.mp hr).1
        have hr_not : r ∉ used := (Finset.mem_sdiff.mp hr).2
        refine Finset.mem_inter.mpr ⟨?_, hx_cov⟩
        rw [mem_orthEntries_iff, mem_answerTable_submatrixOfFinset_iff,
          matMulInfNorm_submatrixOfFinset_le_iff A (I.erase r) x hξ']
        refine ⟨⟨v, hv, R, fun j row hj => ?_, hbob⟩,
          fun i hi => hAx i (Finset.mem_of_mem_erase hi)⟩
        let idx := Classical.choose (hR j row hj)
        have hspec := Classical.choose_spec (hR j row hj)
        have hidx_used : idx ∈ used := by
          refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, ?_⟩
          split
          · next h => rw [hj] at h; cases h
          · next row' h =>
              have hreq : row' = row := Option.some.inj (h.symm.trans hj)
              subst hreq
              exact Finset.mem_singleton.mpr rfl
        have hne : idx ≠ r := fun heq => hr_not (heq ▸ hidx_used)
        exact ⟨idx, Finset.mem_erase.mpr ⟨hne, hspec.1⟩, hspec.2⟩
      have hsum_ge : ((I \ used).card : ℝ) ≤
          ∑ r ∈ I, (if x ∈ S (I.erase r) then (1 : ℝ) else 0) := by
        calc
          ((I \ used).card : ℝ) = ∑ _r ∈ I \ used, (1 : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_one]
          _ = ∑ r ∈ I \ used, (if x ∈ S (I.erase r) then (1 : ℝ) else 0) :=
            Finset.sum_congr rfl fun r hr => by simp [hsurv r hr]
          _ ≤ ∑ r ∈ I, (if x ∈ S (I.erase r) then (1 : ℝ) else 0) :=
            Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun _ _ _ => by
              split_ifs <;> norm_num
      have hcard_sdiff : (I.card : ℝ) - (n : ℝ) ≤ ((I \ used).card : ℝ) := by
        have h1 : I.card ≤ (I \ used).card + used.card := by
          have := Finset.card_sdiff_add_card_inter I used
          have hinter : (I ∩ used).card ≤ used.card := Finset.card_le_card Finset.inter_subset_right
          omega
        have h2 : I.card ≤ (I \ used).card + n := h1.trans (Nat.add_le_add_left hused_card _)
        have h2r : (I.card : ℝ) ≤ ((I \ used).card : ℝ) + (n : ℝ) := by exact_mod_cast h2
        linarith
      exact hcard_sdiff.trans hsum_ge
    calc
      ((I.card : ℝ) - (n : ℝ)) * ((S I).card : ℝ)
          = ∑ _x ∈ S I, ((I.card : ℝ) - (n : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ x ∈ S I, ∑ r ∈ I, (if x ∈ S (I.erase r) then (1 : ℝ) else 0) :=
            Finset.sum_le_sum heach
      _ = ∑ r ∈ I, ∑ x ∈ S I, (if x ∈ S (I.erase r) then (1 : ℝ) else 0) :=
            Finset.sum_comm
      _ ≤ ∑ r ∈ I, ((S (I.erase r)).card : ℝ) := by
            refine Finset.sum_le_sum fun r _ => ?_
            have hfilt : ∑ x ∈ S I, (if x ∈ S (I.erase r) then (1 : ℝ) else 0) =
                (((S I).filter fun x => x ∈ S (I.erase r)).card : ℝ) := by
              rw [Finset.sum_boole]
            rw [hfilt]
            exact_mod_cast Finset.card_le_card (fun x hx => (Finset.mem_filter.mp hx).2)
  -- Pick `r ∈ I` maximizing `(S (I.erase r)).card`.
  obtain ⟨r₀, hr₀, hmax⟩ := Finset.exists_max_image I (fun r => (S (I.erase r)).card) hI_ne
  refine ⟨r₀, hr₀, ?_⟩
  have hsum_ub : ∑ r ∈ I, ((S (I.erase r)).card : ℝ) ≤
      (I.card : ℝ) * ((S (I.erase r₀)).card : ℝ) := by
    calc
      ∑ r ∈ I, ((S (I.erase r)).card : ℝ)
          ≤ ∑ _r ∈ I, ((S (I.erase r₀)).card : ℝ) :=
            Finset.sum_le_sum fun r hr => Nat.cast_le.mpr (hmax r hr)
      _ = (I.card : ℝ) * ((S (I.erase r₀)).card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hratio : 1 - 10 * (n : ℝ) / (d : ℝ) ≤ ((I.card : ℝ) - (n : ℝ)) / (I.card : ℝ) := by
    have hdiv : (n : ℝ) / (I.card : ℝ) ≤ 10 * (n : ℝ) / (d : ℝ) := by
      rw [div_le_div_iff₀ hI_pos_r hd_pos]
      nlinarith
    rw [sub_div, div_self hI_pos_r.ne']
    linarith
  have hle_div : (((I.card : ℝ) - (n : ℝ)) / (I.card : ℝ)) * ((S I).card : ℝ) ≤
      ((S (I.erase r₀)).card : ℝ) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hI_pos_r]
    linarith
  exact (mul_le_mul_of_nonneg_right hratio (Nat.cast_nonneg _)).trans hle_div

/-- **Lemma \ref{lem:delete} (`main.tex:1366-1406`)**: given `I ⊆ Fin (d / 2)` and a deletion
count `t` such that `(d : ℝ) / 10 ≤ ((I.card - t : ℕ) : ℝ)` and `10 * n ≤ d`, there exists a
sub-index set `J ⊆ I` of cardinality `I.card - t` retaining at least a `(1 - 10 n / d) ^ t`
fraction of `orthEntries P ξ' M (submatrixOfFinset A I) V ∩ N_cov`. -/
theorem exists_delete_rows_large_cover {d k n : ℕ} (hd : 1 ≤ d) (hn : 10 * n ≤ d)
    (P : DetCOVGProtocol d k n) {ξ' : ℝ} (hξ' : 0 ≤ ξ') (M : Fin (d * k) → Bool)
    (A : SignMatrix (d / 2) d) (V : Finset (Fin d → Bool))
    (N_cov : Finset (EuclideanSpace ℝ (Fin d)))
    (I : Finset (Fin (d / 2))) (t : ℕ) (ht : t ≤ I.card)
    (hrem : (d : ℝ) / 10 ≤ ((I.card - t : ℕ) : ℝ)) :
    ∃ J : Finset (Fin (d / 2)), J ⊆ I ∧ J.card = I.card - t ∧
      (1 - 10 * (n : ℝ) / (d : ℝ)) ^ t *
        ((orthEntries P ξ' M (submatrixOfFinset A I) V ∩ N_cov).card : ℝ) ≤
        ((orthEntries P ξ' M (submatrixOfFinset A J) V ∩ N_cov).card : ℝ) := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  have hfac_nonneg : 0 ≤ 1 - 10 * (n : ℝ) / (d : ℝ) := by
    have h10n : 10 * (n : ℝ) ≤ (d : ℝ) := by exact_mod_cast hn
    rw [sub_nonneg, div_le_one hd_pos]
    exact h10n
  induction t with
  | zero =>
      exact ⟨I, Finset.Subset.rfl, by simp, by simp⟩
  | succ t ih =>
      have ht' : t ≤ I.card := by omega
      have hrem' : (d : ℝ) / 10 ≤ ((I.card - t : ℕ) : ℝ) := by
        have hle : I.card - (t + 1) ≤ I.card - t := by omega
        exact hrem.trans (Nat.cast_le.mpr hle)
      obtain ⟨J, hJI, hJcard, hJbound⟩ := ih ht' hrem'
      have hJlb : (d : ℝ) / 10 ≤ (J.card : ℝ) := hJcard ▸ hrem'
      obtain ⟨r, hrJ, hstep⟩ := exists_erase_one_row hd P hξ' M A V N_cov J hJlb
      refine ⟨J.erase r, (Finset.erase_subset r J).trans hJI, ?_, ?_⟩
      · rw [Finset.card_erase_of_mem hrJ, hJcard]; omega
      · rw [pow_succ']
        calc
          (1 - 10 * (n : ℝ) / (d : ℝ)) * (1 - 10 * (n : ℝ) / (d : ℝ)) ^ t *
              ((orthEntries P ξ' M (submatrixOfFinset A I) V ∩ N_cov).card : ℝ)
              = (1 - 10 * (n : ℝ) / (d : ℝ)) *
                  ((1 - 10 * (n : ℝ) / (d : ℝ)) ^ t *
                    ((orthEntries P ξ' M (submatrixOfFinset A I) V ∩ N_cov).card : ℝ)) := by ring
          _ ≤ (1 - 10 * (n : ℝ) / (d : ℝ)) *
                ((orthEntries P ξ' M (submatrixOfFinset A J) V ∩ N_cov).card : ℝ) :=
              mul_le_mul_of_nonneg_left hJbound hfac_nonneg
          _ ≤ ((orthEntries P ξ' M (submatrixOfFinset A (J.erase r)) V ∩ N_cov).card : ℝ) := hstep

/-! ### 5. Lemma 4.14 (`lem:exist`): Existence of an `(α / 4)`-RLI Sequence -/

/-- **Lemma \ref{lem:exist} (`main.tex:1420-1452`)**: if `X` is a finite `α`-separated set of unit
vectors in `ℝ^d` (`0 < α`), and there exists a grid step `η ∈ (0, 1 / 2]` such that
`√L * η ≤ α / 2` and `(4 / η) ^ L < |X|`, then `X` contains an `(α / 4)`-RLI sequence of length
`L`. -/
theorem exists_rli_in_separated_set {d L : ℕ}
    (X : Finset (EuclideanSpace ℝ (Fin d))) {α η : ℝ}
    (hunit : ∀ x ∈ X, ‖x‖ = 1) (hsep : IsAlphaSeparated X α)
    (hη_pos : 0 < η) (hη_half : η ≤ 1 / 2)
    (hstep : Real.sqrt L * η ≤ α / 2)
    (hcard : (4 / η) ^ L < (X.card : ℝ)) :
    ∃ y : Fin L → EuclideanSpace ℝ (Fin d), (∀ i : Fin L, y i ∈ X) ∧ IsRLI (α / 4) y := by
  classical
  by_contra hnone
  let HasRLI : ℕ → Prop := fun m =>
    ∃ y : Fin m → EuclideanSpace ℝ (Fin d), (∀ i : Fin m, y i ∈ X) ∧ IsRLI (α / 4) y
  have h0 : HasRLI 0 := by
    refine ⟨Fin.elim0, fun i => Fin.elim0 i, ?_⟩
    rw [isRLI_iff]
    exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  -- Choose the maximum `m < L` admitting an `(α / 4)`-RLI sequence in `X`.
  set m := Nat.findGreatest HasRLI L
  have hm_le : m ≤ L := Nat.findGreatest_le L
  have hm_has : HasRLI m := Nat.findGreatest_spec (Nat.zero_le L) h0
  have hm_lt : m < L := lt_of_le_of_ne hm_le fun heq => hnone (heq ▸ hm_has)
  have hm_max : ¬ HasRLI (m + 1) := fun hsucc => by
    have hge : m + 1 ≤ m := Nat.le_findGreatest (by omega : m + 1 ≤ L) hsucc
    omega
  obtain ⟨y, hyX, hyRLI⟩ := hm_has
  -- Every `x ∈ X` has residual `< α / 4` orthogonal to `W = span(y)`.
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin d)) := Submodule.span ℝ (Set.range y)
  have hres_lt : ∀ x ∈ X, ‖x - W.starProjection x‖ < α / 4 := by
    intro x hx
    by_contra hge
    have hge' : α / 4 ≤ ‖x - W.starProjection x‖ := not_lt.mp hge
    apply hm_max
    let y' : Fin (m + 1) → EuclideanSpace ℝ (Fin d) := Fin.snoc y x
    refine ⟨y', fun j => ?_, ?_⟩
    · refine Fin.lastCases ?_ (fun i => ?_) j
      · simpa [y'] using hx
      · simpa [y'] using hyX i
    · rw [isRLI_iff]
      constructor
      · intro j
        refine Fin.lastCases ?_ (fun i => ?_) j
        · simpa [y'] using hunit x hx
        · simpa [y'] using ((isRLI_iff.mp hyRLI).1 i)
      · intro j
        refine Fin.lastCases ?_ (fun i => ?_) j
        · have hspan_last : prefixSpan y' (Fin.last m) = W := by
            rw [prefixSpan_eq_span]
            congr 1
            ext z
            simp only [Set.mem_range, Subtype.exists]
            constructor
            · rintro ⟨k, hk, rfl⟩
              refine ⟨⟨k.1, hk⟩, ?_⟩
              have hcast : k = (⟨k.1, hk⟩ : Fin m).castSucc := Fin.ext rfl
              have h := congrArg (Fin.snoc y x) hcast
              rw [Fin.snoc_castSucc] at h
              exact h.symm
            · rintro ⟨i, rfl⟩
              exact ⟨i.castSucc, i.2, by simp [y']⟩
          rw [hspan_last]
          simpa [y'] using hge'
        · have hspan_cast : prefixSpan y' i.castSucc = prefixSpan y i := by
            rw [prefixSpan_eq_span, prefixSpan_eq_span]
            congr 1
            ext z
            simp only [Set.mem_range, Subtype.exists]
            constructor
            · rintro ⟨k, hk, rfl⟩
              have hk' : k.1 < m := lt_trans hk i.2
              refine ⟨⟨k.1, hk'⟩, hk, ?_⟩
              have hcast : k = (⟨k.1, hk'⟩ : Fin m).castSucc := Fin.ext rfl
              have h := congrArg (Fin.snoc y x) hcast
              rw [Fin.snoc_castSucc] at h
              exact h.symm
            · rintro ⟨k, hk, rfl⟩
              exact ⟨k.castSucc, hk, by simp [y']⟩
          rw [hspan_cast]
          simpa [y'] using ((isRLI_iff.mp hyRLI).2 i)
  -- Take an orthonormal basis `bW` of `W` of size `r = finrank ℝ W ≤ m < L`.
  set r := Module.finrank ℝ W
  have hr_le : r ≤ m := by
    have h1 := finrank_span_le_card (R := ℝ) (Set.range y)
    have h2 : (Set.range y).toFinset.card ≤ m := by
      rw [Set.toFinset_range]
      exact Finset.card_image_le.trans (by simp)
    simpa [r, W] using h1.trans h2
  let bW : OrthonormalBasis (Fin r) ℝ W := stdOrthonormalBasis ℝ W
  -- Coordinate quantization map `q : X → (Fin r → Finset.Icc (-M) M)` with `M = ⌈1 / η⌉₊`.
  let M : ℕ := Nat.ceil (1 / η)
  let box : Finset ℤ := Finset.Icc (-(M : ℤ)) (M : ℤ)
  let grid : Finset (Fin r → ℤ) := Fintype.piFinset fun _ : Fin r => box
  let q : EuclideanSpace ℝ (Fin d) → (Fin r → ℤ) := fun x j =>
    ⌊⟪(bW j : EuclideanSpace ℝ (Fin d)), x⟫_ℝ / η⌋
  have hmaps : ∀ x ∈ X, q x ∈ grid := by
    intro x hx
    rw [Fintype.mem_piFinset]
    intro j
    rw [Finset.mem_Icc]
    have hnorm_b : ‖(bW j : EuclideanSpace ℝ (Fin d))‖ = 1 := bW.orthonormal.1 j
    have habs : |⟪(bW j : EuclideanSpace ℝ (Fin d)), x⟫_ℝ| ≤ 1 := by
      calc
        |⟪(bW j : EuclideanSpace ℝ (Fin d)), x⟫_ℝ|
            ≤ ‖(bW j : EuclideanSpace ℝ (Fin d))‖ * ‖x‖ := abs_real_inner_le_norm _ _
        _ = 1 * 1 := by rw [hnorm_b, hunit x hx]
        _ = 1 := one_mul 1
    have hM_ge : 1 / η ≤ (M : ℝ) := Nat.le_ceil (1 / η)
    have hdiv_ub : ⟪(bW j : EuclideanSpace ℝ (Fin d)), x⟫_ℝ / η ≤ (M : ℝ) := by
      calc
        ⟪(bW j : EuclideanSpace ℝ (Fin d)), x⟫_ℝ / η ≤ 1 / η :=
          div_le_div_of_nonneg_right (abs_le.mp habs).2 hη_pos.le
        _ ≤ (M : ℝ) := hM_ge
    have hdiv_lb : -(M : ℝ) ≤ ⟪(bW j : EuclideanSpace ℝ (Fin d)), x⟫_ℝ / η := by
      calc
        -(M : ℝ) ≤ -(1 / η) := neg_le_neg hM_ge
        _ = (-1) / η := by ring
        _ ≤ ⟪(bW j : EuclideanSpace ℝ (Fin d)), x⟫_ℝ / η :=
          div_le_div_of_nonneg_right (abs_le.mp habs).1 hη_pos.le
    constructor
    · exact Int.le_floor.mpr (by exact_mod_cast hdiv_lb)
    · exact Int.floor_le_iff.mpr (by
        have : (M : ℝ) < ((M : ℤ) : ℝ) + 1 := by push_cast; linarith
        exact hdiv_ub.trans_lt this)
  have hgrid_card : (grid.card : ℝ) < (X.card : ℝ) := by
    have hbox_le : (box.card : ℝ) ≤ 4 / η := by
      have hcard_box : box.card = 2 * M + 1 := by
        simp only [box, Int.card_Icc]
        omega
      rw [hcard_box]
      push_cast
      have hM_lt : (M : ℝ) < 1 / η + 1 := Nat.ceil_lt_add_one (by positivity)
      have h2inv : 4 ≤ 2 / η := by
        rw [le_div_iff₀ hη_pos]
        linarith
      have h2a : 2 * (1 / η) = 2 / η := by ring
      have h4a : 4 / η = 2 * (2 / η) := by ring
      linarith
    have h4_ge1 : (1 : ℝ) ≤ 4 / η := by
      rw [one_le_div hη_pos]
      linarith
    have hgrid_eq : grid.card = box.card ^ r := by
      simp [grid, Fintype.card_piFinset]
    rw [hgrid_eq, Nat.cast_pow]
    calc
      (box.card : ℝ) ^ r ≤ (4 / η) ^ r := pow_le_pow_left₀ (Nat.cast_nonneg _) hbox_le r
      _ ≤ (4 / η) ^ L := pow_le_pow_right₀ h4_ge1 (by omega)
      _ < (X.card : ℝ) := hcard
  have hgrid_lt_nat : grid.card < X.card := by exact_mod_cast hgrid_card
  obtain ⟨x₁, hx₁, x₂, hx₂, hne, hq_eq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hgrid_lt_nat hmaps
  -- Bound `‖x₁ - x₂‖ < α`, contradicting `IsAlphaSeparated X α`.
  have hproj_diff : ‖W.starProjection (x₁ - x₂)‖ ≤ Real.sqrt L * η := by
    let w : W := ⟨W.starProjection (x₁ - x₂), Submodule.starProjection_apply_mem W _⟩
    have hsq : ‖W.starProjection (x₁ - x₂)‖ ^ 2 =
        ∑ j : Fin r, ⟪(bW j : EuclideanSpace ℝ (Fin d)), x₁ - x₂⟫_ℝ ^ 2 := by
      have hnw : ‖W.starProjection (x₁ - x₂)‖ = ‖bW.repr w‖ := (bW.repr.norm_map w).symm
      rw [hnw, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Real.norm_eq_abs, sq_abs, bW.repr_apply_apply w j]
      congr 1
      change ⟪(bW j : EuclideanSpace ℝ (Fin d)), W.starProjection (x₁ - x₂)⟫_ℝ = _
      rw [← Submodule.inner_starProjection_left_eq_right,
        Submodule.starProjection_eq_self_iff.mpr (Submodule.coe_mem (bW j))]
    have hcoord : ∀ j : Fin r, ⟪(bW j : EuclideanSpace ℝ (Fin d)), x₁ - x₂⟫_ℝ ^ 2 ≤ η ^ 2 := by
      intro j
      have hqj : ⌊⟪(bW j : EuclideanSpace ℝ (Fin d)), x₁⟫_ℝ / η⌋ =
          ⌊⟪(bW j : EuclideanSpace ℝ (Fin d)), x₂⟫_ℝ / η⌋ := congrFun hq_eq j
      have h1a := Int.floor_le (⟪(bW j : EuclideanSpace ℝ (Fin d)), x₁⟫_ℝ / η)
      have h1b := Int.lt_floor_add_one (⟪(bW j : EuclideanSpace ℝ (Fin d)), x₁⟫_ℝ / η)
      have h2a := Int.floor_le (⟪(bW j : EuclideanSpace ℝ (Fin d)), x₂⟫_ℝ / η)
      have h2b := Int.lt_floor_add_one (⟪(bW j : EuclideanSpace ℝ (Fin d)), x₂⟫_ℝ / η)
      rw [hqj] at h1a h1b
      have hdiff_div : |⟪(bW j : EuclideanSpace ℝ (Fin d)), x₁ - x₂⟫_ℝ / η| ≤ 1 := by
        rw [inner_sub_right, sub_div, abs_le]
        constructor <;> linarith
      have habs : |⟪(bW j : EuclideanSpace ℝ (Fin d)), x₁ - x₂⟫_ℝ| ≤ η := by
        rw [abs_div, abs_of_pos hη_pos, div_le_one hη_pos] at hdiff_div
        exact hdiff_div
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    have hsq_le : ‖W.starProjection (x₁ - x₂)‖ ^ 2 ≤ (Real.sqrt L * η) ^ 2 := by
      rw [hsq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg L)]
      calc
        ∑ j : Fin r, ⟪(bW j : EuclideanSpace ℝ (Fin d)), x₁ - x₂⟫_ℝ ^ 2
            ≤ ∑ _j : Fin r, η ^ 2 := Finset.sum_le_sum fun j _ => hcoord j
        _ = (r : ℝ) * η ^ 2 := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ (L : ℝ) * η ^ 2 :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : r ≤ L)) (sq_nonneg η)
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq_le
  have hdist_lt : ‖x₁ - x₂‖ < α := by
    have hdecomp : x₁ - x₂ =
        W.starProjection (x₁ - x₂) + ((x₁ - W.starProjection x₁) - (x₂ - W.starProjection x₂)) := by
      rw [map_sub]
      abel
    calc
      ‖x₁ - x₂‖
          ≤ ‖W.starProjection (x₁ - x₂)‖ +
              ‖(x₁ - W.starProjection x₁) - (x₂ - W.starProjection x₂)‖ := by
            conv_lhs => rw [hdecomp]
            exact norm_add_le _ _
      _ ≤ ‖W.starProjection (x₁ - x₂)‖ +
            (‖x₁ - W.starProjection x₁‖ + ‖x₂ - W.starProjection x₂‖) := by
            linarith [norm_sub_le (x₁ - W.starProjection x₁) (x₂ - W.starProjection x₂)]
      _ < Real.sqrt L * η + (α / 4 + α / 4) := by
            linarith [hproj_diff, hres_lt x₁ hx₁, hres_lt x₂ hx₂]
      _ ≤ α := by linarith
  have hdist_ge : α ≤ ‖x₁ - x₂‖ := (isAlphaSeparated_iff X α).mp hsep x₁ hx₁ x₂ hx₂ hne
  linarith

end Papers.arxiv_2306_12534
