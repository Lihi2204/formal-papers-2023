module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoine Aspeel, Jakob Nylof, Jing Shuang
   Li, Necmiye Ozay, "A Low Rank Approach to Minimize Sensor-to-Actuator Communication in Finite
   Horizon Output Feedback", arXiv:2311.08998 (v1), https://arxiv.org/abs/2311.08998v1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_08998.Defs

import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Causal Factorization Algorithm and Rank-Minimization Reformulation

This module formalizes Remark 2, Algorithm 1 (`\ref{algo:causalFactorization}`), Theorem 1
(`\ref{thm:causal_factorization}`), the diagonal scaling non-uniqueness remark, the Algorithm 1
match on Example 1 (`\ref{example:minimizing_messages}`), and Corollary 1 (`\ref{thm:min_rank_K}`,
`\eqref{eq:min_rank_K}`) of Aspeel, Nylof, Li, and Ozay (*A Low Rank Approach to Minimize
Sensor-to-Actuator Communication in Finite Horizon Output Feedback*, `arXiv:2311.08998v1`):

1. **Zero-order hold equivalence (`Remark 2`)**:
   `zeroOrderHold_of_decoder_const` proves that holding decoder weights constant across an
   inter-transmission interval $t_k \le t < t_{k+1}$ makes the control input constant
   ($u_t = u_{t_k}$).
2. **Row-prefix ranks and pivot indices (`Algorithm 1`)**:
   `prefixRowSubmatrix`, `prefixRowRank`, and `causalPivotIndex` formalize the sequential row-rank
   profile $r_l = \mathrm{rank}(\mathbf{K}_{1:l,:})$ and first rank-jump pivot rows
   $c_k = \min\{l \mid r_l = k\}$.
3. **Constructive causal factorization (`Algorithm 1` & `Theorem 1`)**:
   `causalEncoder`, `causalDecoder`, and `causalTransmissionTime` construct a causal factorization
   of band $\mathrm{rank}\mathbf{K}$ for every $(n_u, n_y)$-block-lower-triangular matrix
   $\mathbf{K}$ (`causalFactorization_spec`, `exists_causalFactorization_rank`), yielding the
   band characterization `admitsCausalFactorization_iff_rank_le`.
4. **Non-uniqueness and motivating example match**:
   `isCausalFactorization_diagonal_scaling` proves invariance under invertible diagonal scaling
   $(\mathbf{D}\Lambda^{-1}, \Lambda\mathbf{E})$, and `exampleGainMatrix_algorithm_match`
   verifies that Algorithm 1 recovers the rank-$2$ factorization of `exampleGainMatrix` with
   transmission times $t_1 = 0, t_2 = 2$.
5. **Minimum-rank linear controller reformulation (`Corollary 1`, `\eqref{eq:min_rank_K}`)**:
   `causalEncoderDecoder`, `safeEncoderDecoderOfController`,
   `admitsSafeEncoderDecoder_iff_exists_rank_le`, and `minMessageCount_eq_sInf_rank` establish
   exact equivalence between `Problem \ref{prob:encoderDecoder}` and rank minimization over
   block-lower-triangular safe linear feedback matrices.

## Main declarations

- `Papers.arxiv_2311_08998.zeroOrderHold_of_decoder_const`.
- `Papers.arxiv_2311_08998.prefixRowSubmatrix`,
  `Papers.arxiv_2311_08998.prefixRowRank`,
  `Papers.arxiv_2311_08998.prefixRowRank_zero`,
  `Papers.arxiv_2311_08998.prefixRowRank_total`,
  `Papers.arxiv_2311_08998.prefixRowRank_mono`,
  `Papers.arxiv_2311_08998.prefixRowRank_succ_le`,
  `Papers.arxiv_2311_08998.prefixRowRank_succ_eq_iff`,
  `Papers.arxiv_2311_08998.causalPivotIndex`.
- `Papers.arxiv_2311_08998.causalEncoder`,
  `Papers.arxiv_2311_08998.linearIndependent_causalEncoder_row`,
  `Papers.arxiv_2311_08998.span_causalEncoder_prefix_eq_span_prefixRowSubmatrix`,
  `Papers.arxiv_2311_08998.causalDecoder`,
  `Papers.arxiv_2311_08998.causalTransmissionTime`,
  `Papers.arxiv_2311_08998.causalFactorization_spec`,
  `Papers.arxiv_2311_08998.exists_causalFactorization_rank`,
  `Papers.arxiv_2311_08998.admitsCausalFactorization_iff_rank_le`.
- `Papers.arxiv_2311_08998.isCausalFactorization_diagonal_scaling`,
  `Papers.arxiv_2311_08998.exampleGainMatrix_algorithm_match`.
- `Papers.arxiv_2311_08998.causalEncoderDecoder`,
  `Papers.arxiv_2311_08998.safeEncoderDecoderOfController`,
  `Papers.arxiv_2311_08998.admitsSafeEncoderDecoder_iff_exists_rank_le`,
  `Papers.arxiv_2311_08998.minMessageCount_eq_sInf_rank`.

## Source correspondence

Corresponds to `root_arxiv.tex` (`arXiv:2311.08998v1`), Section 2
(`Remark 2`) and Section 3.1 (`Theorem \ref{thm:causal_factorization}`,
`Algorithm \ref{algo:causalFactorization}`, diagonal scaling non-uniqueness, and
`Corollary \ref{thm:min_rank_K}`, `\eqref{eq:min_rank_K}`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2311_08998

open Matrix

/-! ### 1. Zero-order hold equivalence (`Remark 2`) -/

section ZeroOrderHold

variable {T n_u n_y r : ℕ}

/-- Zero-order hold property (`Remark 2`): if `ed` has monotone transmission times and its
decoder weights satisfy $d_{(t, l)} = d_{(t_k, l)}$ for all $l \le k$ at a time $t$ between
$t_k$ and the next transmission time, then the control input stays constant ($u_t = u_{t_k}$) for
every output trajectory `y`. -/
theorem zeroOrderHold_of_decoder_const (ed : EncoderDecoder T n_u n_y r)
    (hmono : Monotone ed.t) (k : Fin r) (t : Fin (T + 1)) (hkt : ed.t k ≤ t)
    (hnext : ∀ k' : Fin r, k < k' → t < ed.t k')
    (hd : ∀ l : Fin r, l ≤ k → ed.d t l = ed.d (ed.t k) l)
    (y : Fin (T + 1) → Fin n_y → ℝ) :
    ed.controlInput y t = ed.controlInput y (ed.t k) := by
  simp only [EncoderDecoder.controlInput_apply]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  by_cases hlk : l ≤ k
  · have hlt_k : ed.t l ≤ ed.t k := hmono hlk
    have hlt_t : ed.t l ≤ t := hlt_k.trans hkt
    simp [hlt_t, hlt_k, hd l hlk]
  · have hkl : k < l := lt_of_not_ge hlk
    have htl : t < ed.t l := hnext l hkl
    have htkl : ed.t k < ed.t l := lt_of_le_of_lt hkt htl
    simp [not_le.mpr htl, not_le.mpr htkl]

end ZeroOrderHold

/-! ### 2. Row-prefix submatrices, prefix ranks, and pivot indices (`Algorithm 1`) -/

section PrefixRankAndPivots

variable {T n_u n_y : ℕ}

/-- First `l` rows of `K` ordered lexicographically by `(t, i) : Fin (T + 1) × Fin n_u` via
`finProdFinEquiv`. -/
@[expose] def prefixRowSubmatrix (K : Matrix (Fin (T + 1) × Fin n_u) (Fin (T + 1) × Fin n_y) ℝ)
    (l : ℕ) (hl : l ≤ (T + 1) * n_u) :
    Matrix (Fin l) (Fin (T + 1) × Fin n_y) ℝ :=
  K.submatrix (fun j : Fin l ↦ finProdFinEquiv.symm (Fin.castLE hl j)) id

/-- Definitional unfolding of `prefixRowSubmatrix`. -/
lemma prefixRowSubmatrix_def (K : Matrix (Fin (T + 1) × Fin n_u) (Fin (T + 1) × Fin n_y) ℝ)
    (l : ℕ) (hl : l ≤ (T + 1) * n_u) :
    prefixRowSubmatrix K l hl =
      K.submatrix (fun j : Fin l ↦ finProdFinEquiv.symm (Fin.castLE hl j)) id :=
  rfl

/-- Entry evaluation of `prefixRowSubmatrix`. -/
@[simp, grind =]
lemma prefixRowSubmatrix_apply (K : Matrix (Fin (T + 1) × Fin n_u) (Fin (T + 1) × Fin n_y) ℝ)
    (l : ℕ) (hl : l ≤ (T + 1) * n_u) (j : Fin l) (q : Fin (T + 1) × Fin n_y) :
    prefixRowSubmatrix K l hl j q = K (finProdFinEquiv.symm (Fin.castLE hl j)) q :=
  rfl

/-- Row evaluation of `prefixRowSubmatrix`. -/
@[simp]
lemma prefixRowSubmatrix_row (K : Matrix (Fin (T + 1) × Fin n_u) (Fin (T + 1) × Fin n_y) ℝ)
    (l : ℕ) (hl : l ≤ (T + 1) * n_u) (j : Fin l) :
    (prefixRowSubmatrix K l hl).row j = K.row (finProdFinEquiv.symm (Fin.castLE hl j)) :=
  rfl

/-- Rank $r_l = \mathrm{rank}(\mathbf{K}_{1:l,:})$ of the first `min l ((T + 1) * n_u)` rows
of `K` (`Algorithm 1`, line 2). -/
@[expose] noncomputable def prefixRowRank
    (K : Matrix (Fin (T + 1) × Fin n_u) (Fin (T + 1) × Fin n_y) ℝ)
    (l : ℕ) : ℕ :=
  (prefixRowSubmatrix K (min l ((T + 1) * n_u)) (Nat.min_le_right _ _)).rank

/-- Definitional unfolding of `prefixRowRank`. -/
lemma prefixRowRank_def (K : Matrix (Fin (T + 1) × Fin n_u) (Fin (T + 1) × Fin n_y) ℝ)
    (l : ℕ) :
    prefixRowRank K l =
      (prefixRowSubmatrix K (min l ((T + 1) * n_u)) (Nat.min_le_right _ _)).rank :=
  rfl

/-- For `l ≤ (T + 1) * n_u`, `prefixRowRank K l` equals `(prefixRowSubmatrix K l hl).rank`. -/
theorem prefixRowRank_eq_rank_of_le
    (K : Matrix (Fin (T + 1) × Fin n_u) (Fin (T + 1) × Fin n_y) ℝ)
    {l : ℕ} (hl : l ≤ (T + 1) * n_u) :
    prefixRowRank K l = (prefixRowSubmatrix K l hl).rank := by
  have hmin : min l ((T + 1) * n_u) = l := Nat.min_eq_left hl
  have hsub : prefixRowSubmatrix K (min l ((T + 1) * n_u)) (Nat.min_le_right _ _) =
      (prefixRowSubmatrix K l hl).submatrix (finCongr hmin) (Equiv.refl _) := by
    ext j q
    rfl
  rw [prefixRowRank_def, hsub, Matrix.rank_submatrix]

/-- The empty row prefix has rank `0`. -/
theorem prefixRowRank_zero (K : Matrix (Fin (T + 1) × Fin n_u) (Fin (T + 1) × Fin n_y) ℝ) :
    prefixRowRank K 0 = 0 := by
  rw [prefixRowRank_eq_rank_of_le K (Nat.zero_le _)]
  exact le_antisymm ((Matrix.rank_le_card_height _).trans (by simp)) (Nat.zero_le _)

/-- The full row prefix of length `(T + 1) * n_u` has rank equal to `K.rank`. -/
theorem prefixRowRank_total (K : Matrix (Fin (T + 1) × Fin n_u) (Fin (T + 1) × Fin n_y) ℝ) :
    prefixRowRank K ((T + 1) * n_u) = K.rank := by
  rw [prefixRowRank_eq_rank_of_le K (le_refl _)]
  have hsub : prefixRowSubmatrix K ((T + 1) * n_u) (le_refl _) =
      K.submatrix finProdFinEquiv.symm (Equiv.refl _) := by
    ext j q
    rfl
  rw [hsub, Matrix.rank_submatrix]

private noncomputable def prefixRowSpan
    (K : Matrix (Fin (T + 1) × Fin n_u) (Fin (T + 1) × Fin n_y) ℝ)
    (l : ℕ) : Submodule ℝ ((Fin (T + 1) × Fin n_y) → ℝ) :=
  Submodule.span ℝ
    (Set.range (prefixRowSubmatrix K (min l ((T + 1) * n_u)) (Nat.min_le_right _ _)).row)

private lemma prefixRowSpan_eq_of_le
    (K : Matrix (Fin (T + 1) × Fin n_u) (Fin (T + 1) × Fin n_y) ℝ)
    {l : ℕ} (hl : l ≤ (T + 1) * n_u) :
    prefixRowSpan K l = Submodule.span ℝ (Set.range (prefixRowSubmatrix K l hl).row) := by
  have hmin : min l ((T + 1) * n_u) = l := Nat.min_eq_left hl
  refine congrArg (Submodule.span ℝ) (Set.ext fun v ↦ ?_)
  constructor
  · rintro ⟨j, rfl⟩
    exact ⟨finCongr hmin j, rfl⟩
  · rintro ⟨j, rfl⟩
    exact ⟨(finCongr hmin).symm j, rfl⟩

private lemma prefixRowRank_eq_finrank_prefixRowSpan
    (K : Matrix (Fin (T + 1) × Fin n_u) (Fin (T + 1) × Fin n_y) ℝ) (l : ℕ) :
    prefixRowRank K l = Module.finrank ℝ (prefixRowSpan K l) := by
  rw [prefixRowRank_def, prefixRowSpan, Matrix.rank_eq_finrank_span_row]

private lemma mem_prefixRowSpan_of_lt
    (K : Matrix (Fin (T + 1) × Fin n_u) (Fin (T + 1) × Fin n_y) ℝ)
    {l : ℕ} (j : Fin ((T + 1) * n_u)) (hjl : j.val < l) :
    K.row (finProdFinEquiv.symm j) ∈ prefixRowSpan K l := by
  apply Submodule.subset_span
  refine ⟨⟨j.val, lt_min hjl j.isLt⟩, ?_⟩
  ext q
  rfl

private lemma prefixRowSpan_mono
    (K : Matrix (Fin (T + 1) × Fin n_u) (Fin (T + 1) × Fin n_y) ℝ) :
    Monotone (prefixRowSpan K) := by
  intro a b hab
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨j, rfl⟩
  simp only [prefixRowSubmatrix_row]
  exact mem_prefixRowSpan_of_lt K (Fin.castLE (Nat.min_le_right _ _) j)
    (lt_of_lt_of_le (lt_of_lt_of_le j.isLt (Nat.min_le_left _ _)) hab)

private lemma prefixRowSpan_succ_eq
    (K : Matrix (Fin (T + 1) × Fin n_u) (Fin (T + 1) × Fin n_y) ℝ)
    {l : ℕ} (hl : l < (T + 1) * n_u) :
    prefixRowSpan K (l + 1) =
      prefixRowSpan K l ⊔ Submodule.span ℝ {K.row (finProdFinEquiv.symm ⟨l, hl⟩)} := by
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨j, rfl⟩
    simp only [prefixRowSubmatrix_row, SetLike.mem_coe]
    have hj_lt : j.val < l + 1 := lt_of_lt_of_le j.isLt (Nat.min_le_left _ _)
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj_lt with hlt | heq
    · exact Submodule.mem_sup_left
        (mem_prefixRowSpan_of_lt K (Fin.castLE (Nat.min_le_right _ _) j) hlt)
    · apply Submodule.mem_sup_right
      apply Submodule.subset_span
      have hfin : Fin.castLE (Nat.min_le_right (l + 1) ((T + 1) * n_u)) j = ⟨l, hl⟩ :=
        Fin.ext heq
      simp [hfin]
  · refine sup_le (prefixRowSpan_mono K (Nat.le_succ l)) ?_
    rw [Submodule.span_singleton_le_iff_mem]
    exact mem_prefixRowSpan_of_lt K ⟨l, hl⟩ (Nat.lt_succ_self l)

/-- Row-prefix rank is monotone in the prefix length `l`. -/
theorem prefixRowRank_mono
    (K : Matrix (Fin (T + 1) × Fin n_u) (Fin (T + 1) × Fin n_y) ℝ) :
    Monotone (prefixRowRank K) := by
  intro a b hab
  rw [prefixRowRank_eq_finrank_prefixRowSpan, prefixRowRank_eq_finrank_prefixRowSpan]
  exact Submodule.finrank_mono (prefixRowSpan_mono K hab)

/-- Every row prefix of `K` has rank at most `K.rank`. -/
theorem prefixRowRank_le_rank
    (K : Matrix (Fin (T + 1) × Fin n_u) (Fin (T + 1) × Fin n_y) ℝ) (l : ℕ) :
    prefixRowRank K l ≤ K.rank := by
  have hmin : min l ((T + 1) * n_u) ≤ (T + 1) * n_u := Nat.min_le_right _ _
  have heq : prefixRowRank K l = prefixRowRank K (min l ((T + 1) * n_u)) := by
    rw [prefixRowRank_eq_rank_of_le K hmin]
    rfl
  rw [heq]
  exact (prefixRowRank_mono K hmin).trans_eq (prefixRowRank_total K)

/-- Adding a single row increases `prefixRowRank` by at most `1`. -/
theorem prefixRowRank_succ_le
    (K : Matrix (Fin (T + 1) × Fin n_u) (Fin (T + 1) × Fin n_y) ℝ) (l : ℕ) :
    prefixRowRank K (l + 1) ≤ prefixRowRank K l + 1 := by
  by_cases hl : l < (T + 1) * n_u
  · rw [prefixRowRank_eq_finrank_prefixRowSpan, prefixRowRank_eq_finrank_prefixRowSpan,
      prefixRowSpan_succ_eq K hl]
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq
      (prefixRowSpan K l) (Submodule.span ℝ {K.row (finProdFinEquiv.symm ⟨l, hl⟩)})
    have hline : Module.finrank ℝ
        (Submodule.span ℝ {K.row (finProdFinEquiv.symm ⟨l, hl⟩)}) ≤ 1 := by
      by_cases hv : K.row (finProdFinEquiv.symm ⟨l, hl⟩) = 0
      · rw [hv, Submodule.span_zero_singleton, finrank_bot]
        exact Nat.zero_le 1
      · exact (finrank_span_singleton hv).le
    omega
  · calc prefixRowRank K (l + 1)
        ≤ K.rank := prefixRowRank_le_rank K (l + 1)
      _ = prefixRowRank K ((T + 1) * n_u) := (prefixRowRank_total K).symm
      _ ≤ prefixRowRank K l := prefixRowRank_mono K (not_lt.mp hl)
      _ ≤ prefixRowRank K l + 1 := Nat.le_succ _

/-- Rank step characterization (`Algorithm 1`): at row `l < (T + 1) * n_u`, `prefixRowRank`
increases by `1` if and only if row `l` is outside the span of rows `< l`, and stays unchanged if
and only if row `l` lies in the span of rows `< l`. -/
theorem prefixRowRank_succ_eq_iff
    (K : Matrix (Fin (T + 1) × Fin n_u) (Fin (T + 1) × Fin n_y) ℝ)
    {l : ℕ} (hl : l < (T + 1) * n_u) :
    (prefixRowRank K (l + 1) = prefixRowRank K l + 1 ↔
        K.row (finProdFinEquiv.symm ⟨l, hl⟩) ∉
          Submodule.span ℝ (Set.range (prefixRowSubmatrix K l hl.le).row)) ∧
      (prefixRowRank K (l + 1) = prefixRowRank K l ↔
        K.row (finProdFinEquiv.symm ⟨l, hl⟩) ∈
          Submodule.span ℝ (Set.range (prefixRowSubmatrix K l hl.le).row)) := by
  rw [← prefixRowSpan_eq_of_le K hl.le]
  set S := prefixRowSpan K l
  set v := K.row (finProdFinEquiv.symm ⟨l, hl⟩)
  have hsucc : prefixRowSpan K (l + 1) = S ⊔ Submodule.span ℝ {v} :=
    prefixRowSpan_succ_eq K hl
  have hmem_iff : prefixRowRank K (l + 1) = prefixRowRank K l ↔ v ∈ S := by
    constructor
    · intro heq
      by_contra hnot
      have hlt_sub : S < S ⊔ Submodule.span ℝ {v} := by
        refine lt_of_le_of_ne le_sup_left ?_
        intro hsup_eq
        have hv_mem : v ∈ S ⊔ Submodule.span ℝ {v} :=
          Submodule.mem_sup_right (Submodule.mem_span_singleton_self v)
        rw [← hsup_eq] at hv_mem
        exact hnot hv_mem
      have hlt_rank : prefixRowRank K l < prefixRowRank K (l + 1) := by
        rw [prefixRowRank_eq_finrank_prefixRowSpan, prefixRowRank_eq_finrank_prefixRowSpan, hsucc]
        exact Submodule.finrank_lt_finrank_of_lt hlt_sub
      omega
    · intro hv
      have hsup_eq : S ⊔ Submodule.span ℝ {v} = S :=
        sup_of_le_left ((Submodule.span_singleton_le_iff_mem v S).mpr hv)
      rw [prefixRowRank_eq_finrank_prefixRowSpan, prefixRowRank_eq_finrank_prefixRowSpan, hsucc,
        hsup_eq]
  refine ⟨?_, hmem_iff⟩
  constructor
  · intro heq hv
    have heq0 := hmem_iff.mpr hv
    omega
  · intro hnot
    have hle := prefixRowRank_succ_le K l
    have hge := prefixRowRank_mono K (Nat.le_add_right l 1)
    have hne : prefixRowRank K (l + 1) ≠ prefixRowRank K l := fun h ↦ hnot (hmem_iff.mp h)
    omega

private lemma exists_prefixRowRank_eq
    (K : Matrix (Fin (T + 1) × Fin n_u) (Fin (T + 1) × Fin n_y) ℝ) :
    ∀ (m : ℕ) {y : ℕ}, y ≤ prefixRowRank K m → ∃ j ≤ m, prefixRowRank K j = y
  | 0, y, hy => by
    rw [prefixRowRank_zero] at hy
    have hy0 : y = 0 := Nat.le_zero.mp hy
    exact ⟨0, le_refl 0, by rw [prefixRowRank_zero, hy0]⟩
  | m + 1, y, hy => by
    have hstep := prefixRowRank_succ_le K m
    by_cases hym : y ≤ prefixRowRank K m
    · rcases exists_prefixRowRank_eq K m hym with ⟨j, hjm, hj⟩
      exact ⟨j, le_trans hjm (Nat.le_succ m), hj⟩
    · have hy_eq : y = prefixRowRank K (m + 1) := by omega
      exact ⟨m + 1, le_refl (m + 1), hy_eq.symm⟩

/-- Every rank level `k.val + 1 ≤ K.rank` is attained by `prefixRowRank K (l + 1)` for some `l`.
-/
theorem exists_prefixRowRank_succ_eq
    (K : Matrix (Fin (T + 1) × Fin n_u) (Fin (T + 1) × Fin n_y) ℝ)
    (k : Fin K.rank) :
    ∃ l : ℕ, prefixRowRank K (l + 1) = k.val + 1 := by
  have hk : k.val + 1 ≤ prefixRowRank K ((T + 1) * n_u) := by
    rw [prefixRowRank_total]
    exact k.isLt
  rcases exists_prefixRowRank_eq K ((T + 1) * n_u) hk with ⟨j, _, hj⟩
  cases j with
  | zero =>
    rw [prefixRowRank_zero] at hj
    omega
  | succ l => exact ⟨l, hj⟩

/-- The minimal witness `Nat.find (exists_prefixRowRank_succ_eq K k)` is strictly less than
`(T + 1) * n_u`. -/
lemma causalPivotIndex_lt
    (K : Matrix (Fin (T + 1) × Fin n_u) (Fin (T + 1) × Fin n_y) ℝ)
    (k : Fin K.rank) :
    Nat.find (exists_prefixRowRank_succ_eq K k) < (T + 1) * n_u := by
  have hk : k.val + 1 ≤ prefixRowRank K ((T + 1) * n_u) := by
    rw [prefixRowRank_total]
    exact k.isLt
  rcases exists_prefixRowRank_eq K ((T + 1) * n_u) hk with ⟨j, hj_le, hj_eq⟩
  cases j with
  | zero =>
    rw [prefixRowRank_zero] at hj_eq
    omega
  | succ l =>
    exact lt_of_le_of_lt (Nat.find_min' (exists_prefixRowRank_succ_eq K k) hj_eq)
      (Nat.lt_of_succ_le hj_le)

/-- Pivot row index $c_k = \min \{ l \mid r_{l+1} = k + 1 \}$ of the $(k+1)$-st linearly
independent row of `K` (`Algorithm 1`, line 6). -/
@[expose] noncomputable def causalPivotIndex
    (K : Matrix (Fin (T + 1) × Fin n_u) (Fin (T + 1) × Fin n_y) ℝ)
    (k : Fin K.rank) : Fin ((T + 1) * n_u) :=
  ⟨Nat.find (exists_prefixRowRank_succ_eq K k), causalPivotIndex_lt K k⟩

/-- Definitional unfolding of `causalPivotIndex`. -/
lemma causalPivotIndex_def
    (K : Matrix (Fin (T + 1) × Fin n_u) (Fin (T + 1) × Fin n_y) ℝ)
    (k : Fin K.rank) :
    causalPivotIndex K k =
      ⟨Nat.find (exists_prefixRowRank_succ_eq K k), causalPivotIndex_lt K k⟩ :=
  rfl

/-- Value of `causalPivotIndex` as a `Nat.find` minimum. -/
@[simp, grind =]
lemma causalPivotIndex_val
    (K : Matrix (Fin (T + 1) × Fin n_u) (Fin (T + 1) × Fin n_y) ℝ)
    (k : Fin K.rank) :
    (causalPivotIndex K k).val = Nat.find (exists_prefixRowRank_succ_eq K k) :=
  rfl

/-- Including the $k$-th pivot row raises `prefixRowRank` to `k.val + 1`. -/
theorem prefixRowRank_causalPivotIndex_succ
    (K : Matrix (Fin (T + 1) × Fin n_u) (Fin (T + 1) × Fin n_y) ℝ)
    (k : Fin K.rank) :
    prefixRowRank K ((causalPivotIndex K k).val + 1) = k.val + 1 :=
  Nat.find_spec (exists_prefixRowRank_succ_eq K k)

/-- Immediately before the $k$-th pivot row, `prefixRowRank` equals `k.val`. -/
theorem prefixRowRank_causalPivotIndex
    (K : Matrix (Fin (T + 1) × Fin n_u) (Fin (T + 1) × Fin n_y) ℝ)
    (k : Fin K.rank) :
    prefixRowRank K (causalPivotIndex K k).val = k.val := by
  have hsucc := prefixRowRank_causalPivotIndex_succ K k
  have hstep := prefixRowRank_succ_le K (causalPivotIndex K k).val
  have hlt : prefixRowRank K (causalPivotIndex K k).val < k.val + 1 := by
    cases hck : (causalPivotIndex K k).val with
    | zero =>
      rw [prefixRowRank_zero]
      omega
    | succ m =>
      have hm_lt : m < Nat.find (exists_prefixRowRank_succ_eq K k) := by
        rw [← causalPivotIndex_val, hck]
        exact Nat.lt_succ_self m
      have hne : prefixRowRank K (m + 1) ≠ k.val + 1 :=
        Nat.find_min (exists_prefixRowRank_succ_eq K k) hm_lt
      have hle : prefixRowRank K (m + 1) ≤ k.val + 1 := by
        rw [← hsucc, hck]
        exact prefixRowRank_mono K (Nat.le_succ (m + 1))
      omega
  omega

/-- The pivot row indices $c_0 < c_1 < \dots < c_{r-1}$ are strictly increasing. -/
theorem strictMono_causalPivotIndex
    (K : Matrix (Fin (T + 1) × Fin n_u) (Fin (T + 1) × Fin n_y) ℝ) :
    StrictMono (causalPivotIndex K) := by
  intro k₁ k₂ hlt
  rw [Fin.lt_def]
  by_contra hge
  have hle : (causalPivotIndex K k₂).val + 1 ≤ (causalPivotIndex K k₁).val + 1 := by
    have : (causalPivotIndex K k₂).val ≤ (causalPivotIndex K k₁).val := not_lt.mp hge
    omega
  have hrank := prefixRowRank_mono K hle
  rw [prefixRowRank_causalPivotIndex_succ, prefixRowRank_causalPivotIndex_succ] at hrank
  have hk : k₁.val < k₂.val := hlt
  omega

/-- Every pivot index $c_k$ with $k < r_l$ lies strictly before $l$. -/
theorem causalPivotIndex_lt_of_lt_prefixRowRank
    (K : Matrix (Fin (T + 1) × Fin n_u) (Fin (T + 1) × Fin n_y) ℝ)
    {l : ℕ} {k : Fin K.rank} (hk : k.val < prefixRowRank K l) :
    (causalPivotIndex K k).val < l := by
  by_contra hge
  have hle : l ≤ (causalPivotIndex K k).val := not_lt.mp hge
  have hrank := prefixRowRank_mono K hle
  rw [prefixRowRank_causalPivotIndex] at hrank
  omega

end PrefixRankAndPivots

/-! ### 3. Causal encoder, causal decoder, and Theorem 1 (`Algorithm 1` & `Theorem 1`) -/

section CausalFactorizationConstruction

variable {T n_u n_y r : ℕ}

/-- Encoder matrix $\mathbf{E} \in \mathbb{R}^{\mathrm{rank}\mathbf{K} \times (T+1)n_y}$
extracted from the pivot rows $\mathbf{E}_{k,:} = \mathbf{K}_{c_k,:}$ (`Algorithm 1`, line 7). -/
@[expose] noncomputable def causalEncoder
    (K : Matrix (Fin (T + 1) × Fin n_u) (Fin (T + 1) × Fin n_y) ℝ) :
    Matrix (Fin K.rank) (Fin (T + 1) × Fin n_y) ℝ :=
  K.submatrix (fun k : Fin K.rank ↦ finProdFinEquiv.symm (causalPivotIndex K k)) id

/-- Definitional unfolding of `causalEncoder`. -/
lemma causalEncoder_def
    (K : Matrix (Fin (T + 1) × Fin n_u) (Fin (T + 1) × Fin n_y) ℝ) :
    causalEncoder K =
      K.submatrix (fun k : Fin K.rank ↦ finProdFinEquiv.symm (causalPivotIndex K k)) id :=
  rfl

/-- Entry evaluation of `causalEncoder`. -/
@[simp, grind =]
lemma causalEncoder_apply
    (K : Matrix (Fin (T + 1) × Fin n_u) (Fin (T + 1) × Fin n_y) ℝ)
    (k : Fin K.rank) (q : Fin (T + 1) × Fin n_y) :
    causalEncoder K k q = K (finProdFinEquiv.symm (causalPivotIndex K k)) q :=
  rfl

/-- Row evaluation of `causalEncoder`. -/
@[simp]
lemma causalEncoder_row
    (K : Matrix (Fin (T + 1) × Fin n_u) (Fin (T + 1) × Fin n_y) ℝ)
    (k : Fin K.rank) :
    (causalEncoder K).row k = K.row (finProdFinEquiv.symm (causalPivotIndex K k)) :=
  rfl

/-- The rows of `causalEncoder K` are linearly independent over `ℝ`. -/
theorem linearIndependent_causalEncoder_row
    (K : Matrix (Fin (T + 1) × Fin n_u) (Fin (T + 1) × Fin n_y) ℝ) :
    LinearIndependent ℝ (causalEncoder K).row := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  by_contra hne
  push Not at hne
  let S : Finset (Fin K.rank) := Finset.univ.filter fun k ↦ c k ≠ 0
  have hS : S.Nonempty := by
    rcases hne with ⟨k, hk⟩
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩
  let k₀ : Fin K.rank := S.max' hS
  have hk₀_mem : k₀ ∈ S := Finset.max'_mem S hS
  have hck₀ : c k₀ ≠ 0 := (Finset.mem_filter.mp hk₀_mem).2
  have hsplit : ∑ k : Fin K.rank, c k • (causalEncoder K).row k =
      c k₀ • (causalEncoder K).row k₀ +
        ∑ k ∈ Finset.univ.erase k₀, c k • (causalEncoder K).row k :=
    (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k₀)).symm
  rw [hsplit] at hc
  have hrow_eq : (causalEncoder K).row k₀ =
      -(c k₀)⁻¹ • ∑ k ∈ Finset.univ.erase k₀, c k • (causalEncoder K).row k := by
    have h1 : c k₀ • (causalEncoder K).row k₀ =
        -(∑ k ∈ Finset.univ.erase k₀, c k • (causalEncoder K).row k) :=
      eq_neg_of_add_eq_zero_left hc
    calc (causalEncoder K).row k₀
        = (c k₀)⁻¹ • (c k₀ • (causalEncoder K).row k₀) := by
          rw [smul_smul, inv_mul_cancel₀ hck₀, one_smul]
      _ = (c k₀)⁻¹ • -(∑ k ∈ Finset.univ.erase k₀, c k • (causalEncoder K).row k) := by
          rw [h1]
      _ = -(c k₀)⁻¹ • ∑ k ∈ Finset.univ.erase k₀, c k • (causalEncoder K).row k := by
          rw [smul_neg, neg_smul]
  have hmem_span : (causalEncoder K).row k₀ ∈ prefixRowSpan K (causalPivotIndex K k₀).val := by
    rw [hrow_eq]
    refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun k hk ↦ ?_)
    by_cases hck : c k = 0
    · simp [hck]
    · have hkS : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hck⟩
      have hle : k ≤ k₀ := Finset.le_max' S k hkS
      have hne_k : k ≠ k₀ := (Finset.mem_erase.mp hk).1
      have hlt_k : k < k₀ := lt_of_le_of_ne hle hne_k
      have hlt_piv : (causalPivotIndex K k).val < (causalPivotIndex K k₀).val :=
        strictMono_causalPivotIndex K hlt_k
      exact Submodule.smul_mem _ _ (mem_prefixRowSpan_of_lt K (causalPivotIndex K k) hlt_piv)
  have hnot_mem : (causalEncoder K).row k₀ ∉ prefixRowSpan K (causalPivotIndex K k₀).val := by
    rw [prefixRowSpan_eq_of_le K (causalPivotIndex K k₀).isLt.le]
    have hstep : prefixRowRank K ((causalPivotIndex K k₀).val + 1) =
        prefixRowRank K (causalPivotIndex K k₀).val + 1 := by
      rw [prefixRowRank_causalPivotIndex_succ, prefixRowRank_causalPivotIndex]
    exact (prefixRowRank_succ_eq_iff K (causalPivotIndex K k₀).isLt).1.mp hstep
  exact hnot_mem hmem_span

/-- Subspace identity (`root_arxiv.tex:287-293`): for every `l ≤ (T + 1) * n_u`, the first
`prefixRowRank K l` rows of `causalEncoder K` span the exact same subspace as the first `l` rows
of `K`. -/
theorem span_causalEncoder_prefix_eq_span_prefixRowSubmatrix
    (K : Matrix (Fin (T + 1) × Fin n_u) (Fin (T + 1) × Fin n_y) ℝ)
    {l : ℕ} (hl : l ≤ (T + 1) * n_u) :
    Submodule.span ℝ (Set.range (fun k : Fin (prefixRowRank K l) ↦
      (causalEncoder K).row (Fin.castLE (prefixRowRank_le_rank K l) k))) =
    Submodule.span ℝ (Set.range (prefixRowSubmatrix K l hl).row) := by
  rw [← prefixRowSpan_eq_of_le K hl]
  set E_pref := Submodule.span ℝ (Set.range (fun k : Fin (prefixRowRank K l) ↦
    (causalEncoder K).row (Fin.castLE (prefixRowRank_le_rank K l) k)))
  have hle_sub : E_pref ≤ prefixRowSpan K l := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨k, rfl⟩
    simp only [causalEncoder_row, SetLike.mem_coe]
    exact mem_prefixRowSpan_of_lt K _ (causalPivotIndex_lt_of_lt_prefixRowRank K k.isLt)
  have hli_pref : LinearIndependent ℝ (fun k : Fin (prefixRowRank K l) ↦
      (causalEncoder K).row (Fin.castLE (prefixRowRank_le_rank K l) k)) :=
    (linearIndependent_causalEncoder_row K).comp _ (Fin.castLE_injective _)
  have hfinrank_eq : Module.finrank ℝ E_pref = Module.finrank ℝ (prefixRowSpan K l) := by
    rw [finrank_span_eq_card hli_pref, Fintype.card_fin, prefixRowRank_eq_finrank_prefixRowSpan]
  exact Submodule.eq_of_le_of_finrank_eq hle_sub hfinrank_eq

/-- Existence of linear reconstruction coefficients expressing row `p` of `K` as a linear
combination of the first `prefixRowRank K ((finProdFinEquiv p).val + 1)` rows of
`causalEncoder K` (`Algorithm 1`, line 9). -/
theorem exists_causalRowCoeffs
    (K : Matrix (Fin (T + 1) × Fin n_u) (Fin (T + 1) × Fin n_y) ℝ)
    (p : Fin (T + 1) × Fin n_u) :
    ∃ c : Fin (prefixRowRank K ((finProdFinEquiv p).val + 1)) → ℝ,
      ∑ j : Fin (prefixRowRank K ((finProdFinEquiv p).val + 1)),
        c j • (causalEncoder K).row
          (Fin.castLE (prefixRowRank_le_rank K ((finProdFinEquiv p).val + 1)) j) = K.row p := by
  set idx := finProdFinEquiv p
  have hl : idx.val + 1 ≤ (T + 1) * n_u := idx.isLt
  have hrow_mem :
      K.row p ∈ Submodule.span ℝ (Set.range (prefixRowSubmatrix K (idx.val + 1) hl).row) := by
    apply Submodule.subset_span
    refine ⟨⟨idx.val, Nat.lt_succ_self idx.val⟩, ?_⟩
    simp only [prefixRowSubmatrix_row]
    have hidx_eq : Fin.castLE hl ⟨idx.val, Nat.lt_succ_self idx.val⟩ = idx := Fin.ext rfl
    rw [hidx_eq]
    simp [idx]
  rw [← span_causalEncoder_prefix_eq_span_prefixRowSubmatrix K hl] at hrow_mem
  exact (Submodule.mem_span_range_iff_exists_fun ℝ).mp hrow_mem

/-- Decoder matrix $\mathbf{D} \in \mathbb{R}^{(T+1)n_u \times \mathrm{rank}\mathbf{K}}$
reconstructing each row `l` of `K` from the first `prefixRowRank K (l + 1)` rows of
`causalEncoder K` and padding remaining entries with `0` (`Algorithm 1`, lines 9–11). -/
@[expose] noncomputable def causalDecoder
    (K : Matrix (Fin (T + 1) × Fin n_u) (Fin (T + 1) × Fin n_y) ℝ) :
    Matrix (Fin (T + 1) × Fin n_u) (Fin K.rank) ℝ :=
  Matrix.of fun p k ↦
    if hk : k.val < prefixRowRank K ((finProdFinEquiv p).val + 1) then
      Classical.choose (exists_causalRowCoeffs K p) ⟨k.val, hk⟩
    else 0

/-- Definitional unfolding of `causalDecoder`. -/
lemma causalDecoder_def
    (K : Matrix (Fin (T + 1) × Fin n_u) (Fin (T + 1) × Fin n_y) ℝ) :
    causalDecoder K = Matrix.of fun p k ↦
      if hk : k.val < prefixRowRank K ((finProdFinEquiv p).val + 1) then
        Classical.choose (exists_causalRowCoeffs K p) ⟨k.val, hk⟩
      else 0 :=
  rfl

/-- Entry evaluation of `causalDecoder`. -/
@[simp, grind =]
lemma causalDecoder_apply
    (K : Matrix (Fin (T + 1) × Fin n_u) (Fin (T + 1) × Fin n_y) ℝ)
    (p : Fin (T + 1) × Fin n_u) (k : Fin K.rank) :
    causalDecoder K p k =
      if hk : k.val < prefixRowRank K ((finProdFinEquiv p).val + 1) then
        Classical.choose (exists_causalRowCoeffs K p) ⟨k.val, hk⟩
      else 0 :=
  rfl

/-- Exact matrix factorization $\mathbf{K} = \mathbf{D} \mathbf{E}$ produced by `Algorithm 1`. -/
theorem eq_causalDecoder_mul_causalEncoder
    (K : Matrix (Fin (T + 1) × Fin n_u) (Fin (T + 1) × Fin n_y) ℝ) :
    K = causalDecoder K * causalEncoder K := by
  ext p q
  rw [Matrix.mul_apply]
  have hspec := congrFun (Classical.choose_spec (exists_causalRowCoeffs K p)) q
  simp only [Finset.sum_apply, Pi.smul_apply, row_apply, smul_eq_mul] at hspec
  rw [← hspec]
  symm
  set rl := prefixRowRank K ((finProdFinEquiv p).val + 1)
  have hrl : rl ≤ K.rank := prefixRowRank_le_rank K _
  have hfilter :
      ∑ k : Fin K.rank, causalDecoder K p k * causalEncoder K k q =
      ∑ k ∈ Finset.univ.filter (fun k : Fin K.rank ↦ k.val < rl),
        causalDecoder K p k * causalEncoder K k q := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun k _ hk ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    rw [causalDecoder_apply, dite_eq_right_iff.mpr (fun h ↦ absurd h hk), zero_mul]
  rw [hfilter]
  symm
  refine Finset.sum_bij (fun (j : Fin rl) _ ↦ Fin.castLE hrl j) ?_ ?_ ?_ ?_
  · intro j _
    simp
  · intro j₁ _ j₂ _ h
    exact Fin.castLE_injective hrl h
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    exact ⟨⟨k.val, hk⟩, Finset.mem_univ _, Fin.ext rfl⟩
  · intro j _
    rw [causalDecoder_apply]
    split_ifs with h
    · rfl
    · exact absurd j.isLt h

/-- Transmission time $t_k \in \{0, \dots, T\}$ of the $(k+1)$-st message in `Algorithm 1`, given
by the block time index of pivot row `causalPivotIndex K k`. -/
@[expose] noncomputable def causalTransmissionTime
    (K : Matrix (Fin (T + 1) × Fin n_u) (Fin (T + 1) × Fin n_y) ℝ)
    (k : Fin K.rank) : Fin (T + 1) :=
  (finProdFinEquiv.symm (causalPivotIndex K k)).1

/-- Definitional unfolding of `causalTransmissionTime`. -/
lemma causalTransmissionTime_def
    (K : Matrix (Fin (T + 1) × Fin n_u) (Fin (T + 1) × Fin n_y) ℝ)
    (k : Fin K.rank) :
    causalTransmissionTime K k = (finProdFinEquiv.symm (causalPivotIndex K k)).1 :=
  rfl

/-- Evaluation of `causalTransmissionTime`. -/
@[simp, grind =]
lemma causalTransmissionTime_apply
    (K : Matrix (Fin (T + 1) × Fin n_u) (Fin (T + 1) × Fin n_y) ℝ)
    (k : Fin K.rank) :
    causalTransmissionTime K k = (finProdFinEquiv.symm (causalPivotIndex K k)).1 :=
  rfl

/-- The transmission times $t_0 \le t_1 \le \dots \le t_{r-1}$ produced by `Algorithm 1` are
monotone. -/
theorem monotone_causalTransmissionTime
    (K : Matrix (Fin (T + 1) × Fin n_u) (Fin (T + 1) × Fin n_y) ℝ) :
    Monotone (causalTransmissionTime K) := by
  intro k₁ k₂ hk
  have hpiv : (causalPivotIndex K k₁).val ≤ (causalPivotIndex K k₂).val :=
    (strictMono_causalPivotIndex K).monotone hk
  set p₁ := finProdFinEquiv.symm (causalPivotIndex K k₁)
  set p₂ := finProdFinEquiv.symm (causalPivotIndex K k₂)
  have hval₁ : (causalPivotIndex K k₁).val = p₁.2.val + n_u * p₁.1.val := by
    have h := congrArg Fin.val (finProdFinEquiv.apply_symm_apply (causalPivotIndex K k₁))
    simpa [p₁] using h.symm
  have hval₂ : (causalPivotIndex K k₂).val = p₂.2.val + n_u * p₂.1.val := by
    have h := congrArg Fin.val (finProdFinEquiv.apply_symm_apply (causalPivotIndex K k₂))
    simpa [p₂] using h.symm
  rw [hval₁, hval₂] at hpiv
  rw [causalTransmissionTime_apply, causalTransmissionTime_apply]
  change p₁.1 ≤ p₂.1
  rw [Fin.le_def]
  by_contra hlt
  have hp₂_lt : p₂.1.val + 1 ≤ p₁.1.val := not_le.mp hlt
  have hmul : (p₂.1.val + 1) * n_u ≤ p₁.1.val * n_u := Nat.mul_le_mul_right n_u hp₂_lt
  have hp₂_i := p₂.2.isLt
  nlinarith

/-- When `K` is `(n_u, n_y)`-block-lower-triangular, `(causalDecoder K, causalEncoder K)` satisfies
`IsCausalEncoderDecoder (causalTransmissionTime K)`. -/
theorem isCausalEncoderDecoder_causalDecoder_causalEncoder
    {K : Matrix (Fin (T + 1) × Fin n_u) (Fin (T + 1) × Fin n_y) ℝ}
    (hK : K.IsBlockLowerTriangular) :
    IsCausalEncoderDecoder (causalTransmissionTime K) (causalDecoder K) (causalEncoder K) := by
  refine ⟨fun k τ j hlt ↦ ?_, fun k t' i hlt ↦ ?_⟩
  · rw [causalEncoder_apply]
    exact hK (causalTransmissionTime K k) τ
      (finProdFinEquiv.symm (causalPivotIndex K k)).2 j hlt
  · rw [causalDecoder_apply]
    have hle_piv : (finProdFinEquiv (t', i)).val + 1 ≤ (causalPivotIndex K k).val := by
      set p_k := finProdFinEquiv.symm (causalPivotIndex K k)
      have hval_k : (causalPivotIndex K k).val = p_k.2.val + n_u * p_k.1.val := by
        have h := congrArg Fin.val (finProdFinEquiv.apply_symm_apply (causalPivotIndex K k))
        simpa [p_k] using h.symm
      have htk : t'.val + 1 ≤ p_k.1.val := hlt
      have hi : i.val < n_u := i.isLt
      change i.val + n_u * t'.val + 1 ≤ (causalPivotIndex K k).val
      rw [hval_k]
      nlinarith
    have hrank_le : prefixRowRank K ((finProdFinEquiv (t', i)).val + 1) ≤ k.val := by
      calc prefixRowRank K ((finProdFinEquiv (t', i)).val + 1)
          ≤ prefixRowRank K (causalPivotIndex K k).val := prefixRowRank_mono K hle_piv
        _ = k.val := prefixRowRank_causalPivotIndex K k
    exact dite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hrank_le)

/-- Complete specification of `Algorithm 1` (`Theorem \ref{thm:causal_factorization}`): for any
`(n_u, n_y)`-block-lower-triangular matrix `K`, `causalTransmissionTime K`, `causalDecoder K`, and
`causalEncoder K` yield a valid causal factorization of `K` with band `K.rank`. -/
theorem causalFactorization_spec
    {K : Matrix (Fin (T + 1) × Fin n_u) (Fin (T + 1) × Fin n_y) ℝ}
    (hK : K.IsBlockLowerTriangular) :
    Monotone (causalTransmissionTime K) ∧
      IsCausalEncoderDecoder (causalTransmissionTime K) (causalDecoder K) (causalEncoder K) ∧
      K = causalDecoder K * causalEncoder K ∧
      IsCausalFactorization K K.rank (causalDecoder K) (causalEncoder K) := by
  have hmono := monotone_causalTransmissionTime K
  have hcausal := isCausalEncoderDecoder_causalDecoder_causalEncoder hK
  have hDE := eq_causalDecoder_mul_causalEncoder K
  exact ⟨hmono, hcausal, hDE, hK, hDE, causalTransmissionTime K, hmono, hcausal⟩

/-- Existence of a causal factorization with band equal to `K.rank`
(`Theorem \ref{thm:causal_factorization}`). -/
theorem exists_causalFactorization_rank
    {K : Matrix (Fin (T + 1) × Fin n_u) (Fin (T + 1) × Fin n_y) ℝ}
    (hK : K.IsBlockLowerTriangular) :
    AdmitsCausalFactorization K K.rank :=
  ⟨causalDecoder K, causalEncoder K, (causalFactorization_spec hK).2.2.2⟩

/-- Band-rank equivalence (`Theorem \ref{thm:causal_factorization}` &
`Corollary \ref{thm:min_rank_K}`): an `(n_u, n_y)`-block-lower-triangular matrix `K` admits a
causal factorization with band `r` if and only if `K.rank ≤ r`. -/
theorem admitsCausalFactorization_iff_rank_le
    {K : Matrix (Fin (T + 1) × Fin n_u) (Fin (T + 1) × Fin n_y) ℝ}
    (hK : K.IsBlockLowerTriangular) :
    AdmitsCausalFactorization K r ↔ K.rank ≤ r := by
  constructor
  · rintro ⟨D, E, _, hDE, _⟩
    rw [hDE]
    exact (Matrix.rank_mul_le_right D E).trans ((Matrix.rank_le_card_height E).trans (by simp))
  · intro hr
    let D : Matrix (Fin (T + 1) × Fin n_u) (Fin r) ℝ :=
      Matrix.of fun p k ↦ if hk : k.val < K.rank then causalDecoder K p ⟨k.val, hk⟩ else 0
    let E : Matrix (Fin r) (Fin (T + 1) × Fin n_y) ℝ :=
      Matrix.of fun k q ↦ if hk : k.val < K.rank then causalEncoder K ⟨k.val, hk⟩ q else 0
    let sched : Fin r → Fin (T + 1) :=
      fun k ↦ if hk : k.val < K.rank then causalTransmissionTime K ⟨k.val, hk⟩
        else ⟨T, Nat.lt_succ_self T⟩
    have hDE : K = D * E := by
      rw [eq_causalDecoder_mul_causalEncoder K]
      ext p q
      simp only [Matrix.mul_apply, D, E, Matrix.of_apply]
      have hfilter :
          ∑ k : Fin r,
            (if hk : k.val < K.rank then causalDecoder K p ⟨k.val, hk⟩ else 0) *
              (if hk : k.val < K.rank then causalEncoder K ⟨k.val, hk⟩ q else 0) =
          ∑ k ∈ Finset.univ.filter (fun k : Fin r ↦ k.val < K.rank),
            (if hk : k.val < K.rank then causalDecoder K p ⟨k.val, hk⟩ else 0) *
              (if hk : k.val < K.rank then causalEncoder K ⟨k.val, hk⟩ q else 0) := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun k _ hk ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
        simp [hk]
      rw [hfilter]
      refine Finset.sum_bij (fun (j : Fin K.rank) _ ↦ Fin.castLE hr j) ?_ ?_ ?_ ?_
      · intro j _
        simp
      · intro j₁ _ j₂ _ h
        exact Fin.castLE_injective hr h
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
        exact ⟨⟨k.val, hk⟩, Finset.mem_univ _, Fin.ext rfl⟩
      · intro j _
        split_ifs with h
        · rfl
        · exact absurd j.isLt h
    have hmono : Monotone sched := by
      intro k₁ k₂ hk
      simp only [sched]
      split_ifs with h₁ h₂ h₂
      · exact monotone_causalTransmissionTime K (Fin.le_def.mpr hk)
      · exact Fin.le_iff_val_le_val.mpr (Nat.lt_succ_iff.mp (causalTransmissionTime K _).isLt)
      · exfalso
        exact h₁ (lt_of_le_of_lt hk h₂)
      · exact le_refl _
    have hcausal : IsCausalEncoderDecoder sched D E := by
      have hc₀ := isCausalEncoderDecoder_causalDecoder_causalEncoder hK
      refine ⟨fun k τ j hlt ↦ ?_, fun k t' i hlt ↦ ?_⟩
      · simp only [E, Matrix.of_apply]
        split_ifs with hk
        · simp only [sched, hk, ↓reduceDIte] at hlt
          exact hc₀.1 ⟨k.val, hk⟩ τ j hlt
        · rfl
      · simp only [D, Matrix.of_apply]
        split_ifs with hk
        · simp only [sched, hk, ↓reduceDIte] at hlt
          exact hc₀.2 ⟨k.val, hk⟩ t' i hlt
        · rfl
    exact ⟨D, E, hK, hDE, sched, hmono, hcausal⟩

end CausalFactorizationConstruction

/-! ### 4. Non-uniqueness and motivating example match -/

section NonUniquenessAndExample

variable {T n_u n_y r : ℕ}

/-- Non-uniqueness of causal factorizations (`root_arxiv.tex:325`): for any causal factorization
`(D, E)` of `K` and any diagonal scaling `d : Fin r → ℝ` with all entries nonzero, the rescaled
pair `(D * diagonal (fun k ↦ (d k)⁻¹), diagonal d * E)` is also a causal factorization of `K`
with the same transmission schedule. -/
theorem isCausalFactorization_diagonal_scaling
    {K : Matrix (Fin (T + 1) × Fin n_u) (Fin (T + 1) × Fin n_y) ℝ}
    {D : Matrix (Fin (T + 1) × Fin n_u) (Fin r) ℝ}
    {E : Matrix (Fin r) (Fin (T + 1) × Fin n_y) ℝ}
    (hcf : IsCausalFactorization K r D E)
    (d : Fin r → ℝ) (hd : ∀ k : Fin r, d k ≠ 0) :
    IsCausalFactorization K r
      (D * Matrix.diagonal (fun k ↦ (d k)⁻¹)) (Matrix.diagonal d * E) := by
  rcases hcf with ⟨hK, hDE, t, hmono, hcausal⟩
  have hdiag : Matrix.diagonal (fun k ↦ (d k)⁻¹ * d k) = (1 : Matrix (Fin r) (Fin r) ℝ) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [inv_mul_cancel₀ (hd i)]
    · simp [hij]
  have hDE' : K = (D * Matrix.diagonal (fun k ↦ (d k)⁻¹)) * (Matrix.diagonal d * E) := by
    calc K = D * E := hDE
      _ = D * ((1 : Matrix (Fin r) (Fin r) ℝ) * E) := by rw [Matrix.one_mul]
      _ = D * (Matrix.diagonal (fun k ↦ (d k)⁻¹ * d k) * E) := by rw [hdiag]
      _ = D * ((Matrix.diagonal (fun k ↦ (d k)⁻¹) * Matrix.diagonal d) * E) := by
        rw [Matrix.diagonal_mul_diagonal]
      _ = (D * Matrix.diagonal (fun k ↦ (d k)⁻¹)) * (Matrix.diagonal d * E) := by
        simp only [Matrix.mul_assoc]
  refine ⟨hK, hDE', t, hmono, fun k τ j hlt ↦ ?_, fun k t' i hlt ↦ ?_⟩
  · rw [Matrix.mul_apply, Finset.sum_eq_single k]
    · simp [hcausal.1 k τ j hlt]
    · intro b _ hbk
      simp [Ne.symm hbk]
    · intro hk
      exact absurd (Finset.mem_univ k) hk
  · rw [Matrix.mul_apply, Finset.sum_eq_single k]
    · simp [hcausal.2 k t' i hlt]
    · intro b _ hbk
      simp [hbk]
    · intro hk
      exact absurd (Finset.mem_univ k) hk

/-- Algorithm 1 applied to `exampleGainMatrix` (`Example \ref{example:minimizing_messages}`,
`root_arxiv.tex:325`) produces a rank-$2$ causal factorization with transmission times
$t_1 = 0, t_2 = 2$ and matches `(exampleDecoderMatrix, exampleEncoderMatrix)` entrywise. -/
theorem exampleGainMatrix_algorithm_match :
    ∃ hr : exampleGainMatrix.rank = 2,
      IsCausalFactorization exampleGainMatrix exampleGainMatrix.rank
        (causalDecoder exampleGainMatrix) (causalEncoder exampleGainMatrix) ∧
      causalTransmissionTime exampleGainMatrix ⟨0, by omega⟩ = 0 ∧
      causalTransmissionTime exampleGainMatrix ⟨1, by omega⟩ = 2 ∧
      (∀ (k : Fin 2) (q : Fin 4 × Fin 1),
        causalEncoder exampleGainMatrix ⟨k.val, hr.symm ▸ k.isLt⟩ q =
          exampleEncoderMatrix k q) ∧
      (∀ (p : Fin 4 × Fin 1) (k : Fin 2),
        causalDecoder exampleGainMatrix p ⟨k.val, hr.symm ▸ k.isLt⟩ =
          exampleDecoderMatrix p k) := by
  have hex := example_minimizing_messages
  have hK : exampleGainMatrix.IsBlockLowerTriangular := hex.1
  have hr : exampleGainMatrix.rank = 2 := hex.2.2.1
  have hcf := (causalFactorization_spec hK).2.2.2
  have hsymm0 : finProdFinEquiv.symm (⟨0, by omega⟩ : Fin (4 * 1)) = (0, 0) :=
    finProdFinEquiv.symm_apply_eq.mpr rfl
  have hsymm1 : finProdFinEquiv.symm (⟨1, by omega⟩ : Fin (4 * 1)) = (1, 0) :=
    finProdFinEquiv.symm_apply_eq.mpr rfl
  have hsymm2 : finProdFinEquiv.symm (⟨2, by omega⟩ : Fin (4 * 1)) = (2, 0) :=
    finProdFinEquiv.symm_apply_eq.mpr rfl
  have hrow0_ne : exampleGainMatrix.row (0, 0) ≠ 0 := by
    intro h0
    have h := congrFun h0 (0, 0)
    have hk00 : exampleGainMatrix (0, 0) (0, 0) = 5 := rfl
    simp only [row_apply, Pi.zero_apply, hk00] at h
    norm_num at h
  have hpr1 : prefixRowRank exampleGainMatrix 1 = 1 := by
    have h0 := prefixRowRank_zero exampleGainMatrix
    have h1 : prefixRowRank exampleGainMatrix 1 = prefixRowRank exampleGainMatrix 0 + 1 := by
      refine (prefixRowRank_succ_eq_iff exampleGainMatrix (l := 0) (by omega)).1.mpr ?_
      intro hmem
      have hsub_empty : Submodule.span ℝ
          (Set.range (prefixRowSubmatrix exampleGainMatrix 0 (by omega)).row) = ⊥ := by
        rw [Submodule.eq_bot_iff]
        intro x hx
        refine Submodule.span_induction (fun _ ⟨j, _⟩ ↦ Fin.elim0 j) rfl
          (fun _ _ _ _ ha hb ↦ by rw [ha, hb, add_zero])
          (fun a _ _ ha ↦ by rw [ha, smul_zero]) hx
      rw [hsub_empty, Submodule.mem_bot] at hmem
      exact hrow0_ne hmem
    omega
  have hpr2 : prefixRowRank exampleGainMatrix 2 = 1 := by
    have h2 : prefixRowRank exampleGainMatrix 2 = prefixRowRank exampleGainMatrix 1 := by
      refine (prefixRowRank_succ_eq_iff exampleGainMatrix (l := 1) (by omega)).2.mpr ?_
      have hrow1 : exampleGainMatrix.row (finProdFinEquiv.symm ⟨1, by omega⟩) =
          (2 : ℝ) • (prefixRowSubmatrix exampleGainMatrix 1 (by omega)).row 0 := by
        ext ⟨τ, j⟩
        rw [hsymm1]
        simp only [prefixRowSubmatrix_row, Fin.castLE_zero]
        have hzero : (0 : Fin (4 * 1)) = ⟨0, by omega⟩ := rfl
        rw [hzero, hsymm0]
        simp only [row_apply, Pi.smul_apply, smul_eq_mul]
        fin_cases j
        fin_cases τ
        · change exampleGainMatrix (1, 0) (0, 0) = 2 * exampleGainMatrix (0, 0) (0, 0)
          have h10 : exampleGainMatrix (1, 0) (0, 0) = 10 := rfl
          have h00 : exampleGainMatrix (0, 0) (0, 0) = 5 := rfl
          rw [h10, h00]
          norm_num
        · change exampleGainMatrix (1, 0) (1, 0) = 2 * exampleGainMatrix (0, 0) (1, 0)
          have h11 : exampleGainMatrix (1, 0) (1, 0) = 0 := rfl
          have h01 : exampleGainMatrix (0, 0) (1, 0) = 0 := rfl
          rw [h11, h01]
          norm_num
        · change exampleGainMatrix (1, 0) (2, 0) = 2 * exampleGainMatrix (0, 0) (2, 0)
          have h12 : exampleGainMatrix (1, 0) (2, 0) = 0 := rfl
          have h02 : exampleGainMatrix (0, 0) (2, 0) = 0 := rfl
          rw [h12, h02]
          norm_num
        · change exampleGainMatrix (1, 0) (3, 0) = 2 * exampleGainMatrix (0, 0) (3, 0)
          have h13 : exampleGainMatrix (1, 0) (3, 0) = 0 := rfl
          have h03 : exampleGainMatrix (0, 0) (3, 0) = 0 := rfl
          rw [h13, h03]
          norm_num
      rw [hrow1]
      exact Submodule.smul_mem _ 2 (Submodule.subset_span ⟨0, rfl⟩)
    omega
  have hpr3 : prefixRowRank exampleGainMatrix 3 = 2 := by
    have h3 : prefixRowRank exampleGainMatrix 3 = prefixRowRank exampleGainMatrix 2 + 1 := by
      refine (prefixRowRank_succ_eq_iff exampleGainMatrix (l := 2) (by omega)).1.mpr ?_
      intro hmem
      rw [Submodule.mem_span_range_iff_exists_fun] at hmem
      rcases hmem with ⟨c, hc⟩
      have hc1 := congrFun hc (1, 0)
      simp only [Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply, prefixRowSubmatrix_row,
        row_apply, smul_eq_mul] at hc1
      have hcast0 : (Fin.castLE (by omega) (0 : Fin 2) : Fin (4 * 1)) = ⟨0, by omega⟩ := rfl
      have hcast1 : (Fin.castLE (by omega) (1 : Fin 2) : Fin (4 * 1)) = ⟨1, by omega⟩ := rfl
      rw [hcast0, hcast1, hsymm0, hsymm1, hsymm2] at hc1
      have ha0 : exampleGainMatrix (0, 0) (1, 0) = 0 := rfl
      have ha1 : exampleGainMatrix (1, 0) (1, 0) = 0 := rfl
      have hb : exampleGainMatrix (2, 0) (1, 0) = 3 := rfl
      rw [ha0, ha1, hb] at hc1
      linarith
    omega
  have hpr4 : prefixRowRank exampleGainMatrix 4 = 2 := by
    calc prefixRowRank exampleGainMatrix 4
        = prefixRowRank exampleGainMatrix ((3 + 1) * 1) := rfl
      _ = exampleGainMatrix.rank := prefixRowRank_total exampleGainMatrix
      _ = 2 := hr
  have hpiv0 : (causalPivotIndex exampleGainMatrix ⟨0, by omega⟩).val = 0 := by
    rw [causalPivotIndex_val, Nat.find_eq_iff]
    refine ⟨hpr1, fun m hm ↦ ?_⟩
    omega
  have hpiv1 : (causalPivotIndex exampleGainMatrix ⟨1, by omega⟩).val = 2 := by
    rw [causalPivotIndex_val, Nat.find_eq_iff]
    refine ⟨hpr3, fun m hm ↦ ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hm0 | rfl
    · rcases Nat.lt_one_iff.mp hm0 with rfl
      rw [hpr1]
      norm_num
    · rw [hpr2]
      norm_num
  have ht0 : causalTransmissionTime exampleGainMatrix ⟨0, by omega⟩ = 0 := by
    rw [causalTransmissionTime_apply]
    have hp : causalPivotIndex exampleGainMatrix ⟨0, by omega⟩ = ⟨0, by omega⟩ :=
      Fin.ext hpiv0
    rw [hp, hsymm0]
  have ht1 : causalTransmissionTime exampleGainMatrix ⟨1, by omega⟩ = 2 := by
    rw [causalTransmissionTime_apply]
    have hp : causalPivotIndex exampleGainMatrix ⟨1, by omega⟩ = ⟨2, by omega⟩ :=
      Fin.ext hpiv1
    rw [hp, hsymm2]
  have hE_eq : ∀ (k : Fin 2) (q : Fin 4 × Fin 1),
      causalEncoder exampleGainMatrix ⟨k.val, hr.symm ▸ k.isLt⟩ q =
        exampleEncoderMatrix k q := by
    intro k ⟨τ, j⟩
    fin_cases j
    fin_cases k
    · have hp : causalPivotIndex exampleGainMatrix ⟨0, hr.symm ▸ (by omega : 0 < 2)⟩ =
          ⟨0, by omega⟩ := Fin.ext hpiv0
      rw [causalEncoder_apply, hp, hsymm0]
      fin_cases τ <;> rfl
    · have hp : causalPivotIndex exampleGainMatrix ⟨1, hr.symm ▸ (by omega : 1 < 2)⟩ =
          ⟨2, by omega⟩ := Fin.ext hpiv1
      rw [causalEncoder_apply, hp, hsymm2]
      fin_cases τ <;> rfl
  have hD_eq : ∀ (p : Fin 4 × Fin 1) (k : Fin 2),
      causalDecoder exampleGainMatrix p ⟨k.val, hr.symm ▸ k.isLt⟩ =
        exampleDecoderMatrix p k := by
    have hmul := eq_causalDecoder_mul_causalEncoder exampleGainMatrix
    intro ⟨t, i⟩ k
    fin_cases i
    have hrow_eq : ∀ τ : Fin 4,
        exampleGainMatrix (t, 0) (τ, 0) =
          causalDecoder exampleGainMatrix (t, 0) ⟨0, hr.symm ▸ (by omega : 0 < 2)⟩ *
            exampleEncoderMatrix 0 (τ, 0) +
          causalDecoder exampleGainMatrix (t, 0) ⟨1, hr.symm ▸ (by omega : 1 < 2)⟩ *
            exampleEncoderMatrix 1 (τ, 0) := by
      intro τ
      have hentry := congrFun (congrFun hmul (t, 0)) (τ, 0)
      rw [Matrix.mul_apply] at hentry
      have hsum :
          ∑ m : Fin exampleGainMatrix.rank,
            causalDecoder exampleGainMatrix (t, 0) m * causalEncoder exampleGainMatrix m (τ, 0) =
          ∑ m : Fin 2,
            causalDecoder exampleGainMatrix (t, 0) ⟨m.val, hr.symm ▸ m.isLt⟩ *
              causalEncoder exampleGainMatrix ⟨m.val, hr.symm ▸ m.isLt⟩ (τ, 0) :=
        Finset.sum_nbij'
          (fun (m : Fin exampleGainMatrix.rank) ↦ ⟨m.val, hr ▸ m.isLt⟩)
          (fun (m : Fin 2) ↦ ⟨m.val, hr.symm ▸ m.isLt⟩)
          (fun _ _ ↦ Finset.mem_univ _) (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ ↦ Fin.ext rfl) (fun _ _ ↦ Fin.ext rfl) (fun _ _ ↦ rfl)
      rw [hsum, Fin.sum_univ_two, hE_eq 0 (τ, 0), hE_eq 1 (τ, 0)] at hentry
      exact hentry
    have h0 := hrow_eq 0
    have h1 := hrow_eq 1
    have he00 : exampleEncoderMatrix 0 (0, 0) = 5 := rfl
    have he10 : exampleEncoderMatrix 1 (0, 0) = 0 := rfl
    have he01 : exampleEncoderMatrix 0 (1, 0) = 0 := rfl
    have he11 : exampleEncoderMatrix 1 (1, 0) = 3 := rfl
    rw [he00, he10] at h0
    rw [he01, he11] at h1
    have hfin1 : (0 : Fin 1) = ⟨0, by omega⟩ := rfl
    rw [hfin1] at h0 h1
    fin_cases t
    · dsimp only at h0 h1 ⊢
      have hk00 : exampleGainMatrix (⟨0, by omega⟩, ⟨0, by omega⟩) (0, ⟨0, by omega⟩) = 5 := rfl
      have hd1 : causalDecoder exampleGainMatrix (⟨0, by omega⟩, ⟨0, by omega⟩)
          ⟨1, hr.symm ▸ (by omega : 1 < 2)⟩ = 0 := by
        rw [causalDecoder_apply]
        exact dite_eq_right_iff.mpr fun h ↦ by
          change 1 < prefixRowRank exampleGainMatrix 1 at h
          rw [hpr1] at h
          omega
      rw [hk00, hd1] at h0
      fin_cases k
      · dsimp only at h0 ⊢
        have hd0 : exampleDecoderMatrix (⟨0, by omega⟩, ⟨0, by omega⟩) ⟨0, by omega⟩ = 1 := rfl
        rw [hd0]
        linarith
      · dsimp only at hd1 ⊢
        have hd0 : exampleDecoderMatrix (⟨0, by omega⟩, ⟨0, by omega⟩) ⟨1, by omega⟩ = 0 := rfl
        rw [hd0, hd1]
    · dsimp only at h0 h1 ⊢
      have hk10 : exampleGainMatrix (⟨1, by omega⟩, ⟨0, by omega⟩) (0, ⟨0, by omega⟩) = 10 := rfl
      have hd1 : causalDecoder exampleGainMatrix (⟨1, by omega⟩, ⟨0, by omega⟩)
          ⟨1, hr.symm ▸ (by omega : 1 < 2)⟩ = 0 := by
        rw [causalDecoder_apply]
        exact dite_eq_right_iff.mpr fun h ↦ by
          change 1 < prefixRowRank exampleGainMatrix 2 at h
          rw [hpr2] at h
          omega
      rw [hk10, hd1] at h0
      fin_cases k
      · dsimp only at h0 ⊢
        have hd0 : exampleDecoderMatrix (⟨1, by omega⟩, ⟨0, by omega⟩) ⟨0, by omega⟩ = 2 := rfl
        rw [hd0]
        linarith
      · dsimp only at hd1 ⊢
        have hd0 : exampleDecoderMatrix (⟨1, by omega⟩, ⟨0, by omega⟩) ⟨1, by omega⟩ = 0 := rfl
        rw [hd0, hd1]
    · dsimp only at h0 h1 ⊢
      have hk20 : exampleGainMatrix (⟨2, by omega⟩, ⟨0, by omega⟩) (0, ⟨0, by omega⟩) = 0 := rfl
      have hk21 : exampleGainMatrix (⟨2, by omega⟩, ⟨0, by omega⟩) (1, ⟨0, by omega⟩) = 3 := rfl
      rw [hk20] at h0
      rw [hk21] at h1
      fin_cases k
      · dsimp only at h0 h1 ⊢
        have hd0 : exampleDecoderMatrix (⟨2, by omega⟩, ⟨0, by omega⟩) ⟨0, by omega⟩ = 0 := rfl
        rw [hd0]
        linarith
      · dsimp only at h0 h1 ⊢
        have hd0 : exampleDecoderMatrix (⟨2, by omega⟩, ⟨0, by omega⟩) ⟨1, by omega⟩ = 1 := rfl
        rw [hd0]
        linarith
    · dsimp only at h0 h1 ⊢
      have hk30 : exampleGainMatrix (⟨3, by omega⟩, ⟨0, by omega⟩) (0, ⟨0, by omega⟩) = 15 := rfl
      have hk31 : exampleGainMatrix (⟨3, by omega⟩, ⟨0, by omega⟩) (1, ⟨0, by omega⟩) = 6 := rfl
      rw [hk30] at h0
      rw [hk31] at h1
      fin_cases k
      · dsimp only at h0 h1 ⊢
        have hd0 : exampleDecoderMatrix (⟨3, by omega⟩, ⟨0, by omega⟩) ⟨0, by omega⟩ = 3 := rfl
        rw [hd0]
        linarith
      · dsimp only at h0 h1 ⊢
        have hd0 : exampleDecoderMatrix (⟨3, by omega⟩, ⟨0, by omega⟩) ⟨1, by omega⟩ = 2 := rfl
        rw [hd0]
        linarith
  exact ⟨hr, hcf, ht0, ht1, hE_eq, hD_eq⟩

end NonUniquenessAndExample

/-! ### 5. Minimum-rank linear controller reformulation (`Corollary 1`, `\eqref{eq:min_rank_K}`) -/

section MinRankReformulation

variable {T n_x n_u n_y r : ℕ}

/-- Explicit causal `EncoderDecoder` controller of message count `K.rank` constructed by
`Algorithm 1` from `K`. -/
@[expose] noncomputable def causalEncoderDecoder
    (K : Matrix (Fin (T + 1) × Fin n_u) (Fin (T + 1) × Fin n_y) ℝ) :
    EncoderDecoder T n_u n_y K.rank where
  t := causalTransmissionTime K
  e := fun k τ j ↦ causalEncoder K k (τ, j)
  d := fun t' k i ↦ causalDecoder K (t', i) k

/-- Definitional unfolding of `causalEncoderDecoder`. -/
lemma causalEncoderDecoder_def
    (K : Matrix (Fin (T + 1) × Fin n_u) (Fin (T + 1) × Fin n_y) ℝ) :
    causalEncoderDecoder K =
      ⟨causalTransmissionTime K, fun k τ j ↦ causalEncoder K k (τ, j),
        fun t' k i ↦ causalDecoder K (t', i) k⟩ :=
  rfl

/-- Transmission schedule of `causalEncoderDecoder`. -/
@[simp, grind =]
lemma causalEncoderDecoder_t
    (K : Matrix (Fin (T + 1) × Fin n_u) (Fin (T + 1) × Fin n_y) ℝ) :
    (causalEncoderDecoder K).t = causalTransmissionTime K :=
  rfl

/-- Encoder weights of `causalEncoderDecoder`. -/
@[simp, grind =]
lemma causalEncoderDecoder_e
    (K : Matrix (Fin (T + 1) × Fin n_u) (Fin (T + 1) × Fin n_y) ℝ) :
    (causalEncoderDecoder K).e = fun k τ j ↦ causalEncoder K k (τ, j) :=
  rfl

/-- Decoder weights of `causalEncoderDecoder`. -/
@[simp, grind =]
lemma causalEncoderDecoder_d
    (K : Matrix (Fin (T + 1) × Fin n_u) (Fin (T + 1) × Fin n_y) ℝ) :
    (causalEncoderDecoder K).d = fun t' k i ↦ causalDecoder K (t', i) k :=
  rfl

/-- When `K` is `(n_u, n_y)`-block-lower-triangular, the decoder matrix of
`causalEncoderDecoder K` equals `causalDecoder K`. -/
theorem causalEncoderDecoder_decoderMatrix
    {K : Matrix (Fin (T + 1) × Fin n_u) (Fin (T + 1) × Fin n_y) ℝ}
    (hK : K.IsBlockLowerTriangular) :
    (causalEncoderDecoder K).decoderMatrix = causalDecoder K := by
  have hcausal := isCausalEncoderDecoder_causalDecoder_causalEncoder hK
  ext ⟨t', i⟩ k
  by_cases h : causalTransmissionTime K k ≤ t'
  · simp only [EncoderDecoder.decoderMatrix_apply, causalEncoderDecoder_t, causalEncoderDecoder_d,
      h, ↓reduceIte]
  · simp only [EncoderDecoder.decoderMatrix_apply, causalEncoderDecoder_t, h, ↓reduceIte]
    exact (hcausal.2 k t' i (lt_of_not_ge h)).symm

/-- When `K` is `(n_u, n_y)`-block-lower-triangular, the encoder matrix of
`causalEncoderDecoder K` equals `causalEncoder K`. -/
theorem causalEncoderDecoder_encoderMatrix
    {K : Matrix (Fin (T + 1) × Fin n_u) (Fin (T + 1) × Fin n_y) ℝ}
    (hK : K.IsBlockLowerTriangular) :
    (causalEncoderDecoder K).encoderMatrix = causalEncoder K := by
  have hcausal := isCausalEncoderDecoder_causalDecoder_causalEncoder hK
  ext k ⟨τ, j⟩
  by_cases h : τ ≤ causalTransmissionTime K k
  · simp only [EncoderDecoder.encoderMatrix_apply, causalEncoderDecoder_t, causalEncoderDecoder_e,
      h, ↓reduceIte]
  · simp only [EncoderDecoder.encoderMatrix_apply, causalEncoderDecoder_t, h, ↓reduceIte]
    exact (hcausal.1 k τ j (lt_of_not_ge h)).symm

/-- Explicit safe encoder-decoder controller of message count `K.rank` derived from any safe
block-lower-triangular linear output-feedback controller `K` (`Corollary \ref{thm:min_rank_K}`). -/
theorem safeEncoderDecoderOfController (sys : LtvPlant T n_x n_u n_y)
    (X : Fin (T + 1) → Set (Fin n_x → ℝ)) (W : Fin T → Set (Fin n_x → ℝ))
    (V : Fin T → Set (Fin n_y → ℝ)) (U : Fin T → Set (Fin n_u → ℝ))
    {K : Matrix (Fin (T + 1) × Fin n_u) (Fin (T + 1) × Fin n_y) ℝ}
    (hK : AdmitsSafeLinearController sys X W V U K) :
    (causalEncoderDecoder K).IsSafe sys X W V U := by
  rcases hK with ⟨hK_tri, hK_safe⟩
  have hprod :
      (causalEncoderDecoder K).decoderMatrix * (causalEncoderDecoder K).encoderMatrix = K := by
    rw [causalEncoderDecoder_decoderMatrix hK_tri, causalEncoderDecoder_encoderMatrix hK_tri,
      ← eq_causalDecoder_mul_causalEncoder K]
  rw [EncoderDecoder.isSafe_iff, causalEncoderDecoder_t, hprod]
  exact ⟨monotone_causalTransmissionTime K, hK_safe⟩

/-- Feasibility equivalence (`Corollary \ref{thm:min_rank_K}`): a safe encoder-decoder controller
with `r` messages exists if and only if there exists a safe block-lower-triangular linear
output-feedback controller `K` with `K.rank ≤ r`. -/
theorem admitsSafeEncoderDecoder_iff_exists_rank_le (sys : LtvPlant T n_x n_u n_y)
    (X : Fin (T + 1) → Set (Fin n_x → ℝ)) (W : Fin T → Set (Fin n_x → ℝ))
    (V : Fin T → Set (Fin n_y → ℝ)) (U : Fin T → Set (Fin n_u → ℝ)) (r : ℕ) :
    AdmitsSafeEncoderDecoder sys X W V U r ↔
      ∃ K, AdmitsSafeLinearController sys X W V U K ∧ K.rank ≤ r := by
  constructor
  · rintro ⟨ed, _, hsafe⟩
    refine ⟨ed.decoderMatrix * ed.encoderMatrix, ⟨ed.isBlockLowerTriangular_mul, hsafe⟩, ?_⟩
    exact (Matrix.rank_mul_le_right _ _).trans
      ((Matrix.rank_le_card_height ed.encoderMatrix).trans (by simp))
  · rintro ⟨K, ⟨hK_tri, hK_safe⟩, hr⟩
    rcases (admitsCausalFactorization_iff_rank_le hK_tri).mpr hr with
      ⟨D, E, _, hDE, t, hmono, hcausal⟩
    rcases exists_encoderDecoder_of_isCausal t D E hcausal with ⟨ed, ht, hD, hE, _⟩
    refine ⟨ed, ?_⟩
    rw [EncoderDecoder.isSafe_iff, ht, hD, hE, ← hDE]
    exact ⟨hmono, hK_safe⟩

/-- Rank-minimization reformulation (`Corollary \ref{thm:min_rank_K}`, `\eqref{eq:min_rank_K}`):
the minimum number of sensor-to-actuator messages equals the infimum of `K.rank` over all safe
block-lower-triangular linear output-feedback controllers `K`. -/
theorem minMessageCount_eq_sInf_rank (sys : LtvPlant T n_x n_u n_y)
    (X : Fin (T + 1) → Set (Fin n_x → ℝ)) (W : Fin T → Set (Fin n_x → ℝ))
    (V : Fin T → Set (Fin n_y → ℝ)) (U : Fin T → Set (Fin n_u → ℝ)) :
    minMessageCount sys X W V U =
      sInf {r : ℕ | ∃ K, AdmitsSafeLinearController sys X W V U K ∧ K.rank = r} := by
  let S₁ : Set ℕ := {r : ℕ | AdmitsSafeEncoderDecoder sys X W V U r}
  let S₂ : Set ℕ := {r : ℕ | ∃ K, AdmitsSafeLinearController sys X W V U K ∧ K.rank = r}
  have hsub : S₂ ⊆ S₁ := by
    rintro r ⟨K, hK, rfl⟩
    exact (admitsSafeEncoderDecoder_iff_exists_rank_le sys X W V U K.rank).mpr ⟨K, hK, le_refl _⟩
  rw [minMessageCount_def]
  change sInf S₁ = sInf S₂
  apply le_antisymm
  · by_cases hS₂ : S₂.Nonempty
    · exact csInf_le_csInf (OrderBot.bddBelow S₁) hS₂ hsub
    · rw [Set.not_nonempty_iff_eq_empty] at hS₂
      have hS₁ : S₁ = ∅ := by
        rw [Set.eq_empty_iff_forall_notMem]
        intro r hr
        rcases (admitsSafeEncoderDecoder_iff_exists_rank_le sys X W V U r).mp hr with
          ⟨K, hK, _⟩
        have hmem : K.rank ∈ S₂ := ⟨K, hK, rfl⟩
        rw [hS₂] at hmem
        exact hmem
      rw [hS₁, hS₂]
  · by_cases hS₁ : S₁.Nonempty
    · have hmem₁ : sInf S₁ ∈ S₁ := Nat.sInf_mem hS₁
      rcases (admitsSafeEncoderDecoder_iff_exists_rank_le sys X W V U (sInf S₁)).mp hmem₁ with
        ⟨K, hK, hr⟩
      exact le_trans (Nat.sInf_le ⟨K, hK, rfl⟩) hr
    · rw [Set.not_nonempty_iff_eq_empty] at hS₁
      have hS₂ : S₂ = ∅ := Set.eq_empty_of_subset hsub hS₁
      rw [hS₁, hS₂]

end MinRankReformulation

end Papers.arxiv_2311_08998
