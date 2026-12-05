module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Liu, David Walmsley, James Xue,
   "Ultra hypercyclicity and its connections to mixing properties", arXiv:2312.02899,
   https://arxiv.org/abs/2312.02899. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SequenceSpace.UnilateralShift.Basic

/-!
# Concrete Weight Sequence Constructions for Ultra and Strong Hypercyclicity

Formalization of the two explicit weight sequences constructed in Martin Liu, David Walmsley,
and James Xue, *Ultra hypercyclicity and its connections to mixing properties* (`arXiv:2312.02899`),
for separating ultra hypercyclicity from topological mixing and strong hypercyclicity from ultra
hypercyclicity among surjective unilateral weighted backward shifts on `C₀(ℕ, 𝕜)` and
`ℓ^p(ℕ, 𝕜)`:

1. The block-constructed weight sequence `blockWeight` with cumulative block lengths
   `blockCumLen`, witnessing `M_1^{s_{2k}} = 1`, `M_1^{s_{2k+1}} = 2^{k+1}`, and
   `⨅ q : ℕ × ℕ, M_{q.1 + 1}^{s_{2 q.2 + 1}} = 2⁻¹`.
2. The dyadic-recursive weight sequence `dyadicWeight` with `aSeq`, product-scaling identities,
   lower/upper bounds verifying the sufficient condition for strong hypercyclicity with
   `a = 1 / 4` and `f ε = (4 * √ε)⁻¹`, and the shift-square identity refuting ultra hypercyclicity
   and mixing.

## Main declarations

* `Papers.arxiv_2312_02899.blockCumLen`, `Papers.arxiv_2312_02899.blockList`,
  `Papers.arxiv_2312_02899.blockWeight`, `Papers.arxiv_2312_02899.blockWeight_mem`,
  `Papers.arxiv_2312_02899.blockProd_blockWeight_cumLen_even`,
  `Papers.arxiv_2312_02899.blockProd_blockWeight_cumLen_odd`,
  `Papers.arxiv_2312_02899.half_le_blockProd_blockWeight_cumLen_odd`,
  `Papers.arxiv_2312_02899.blockProd_blockWeight_attains_half`,
  `Papers.arxiv_2312_02899.iInf_blockProd_blockWeight_eq_half`.
* `Papers.arxiv_2312_02899.dyadicWeight`, `Papers.arxiv_2312_02899.dyadicWeight_mem`,
  `Papers.arxiv_2312_02899.dyadicWeight_two_mul_sub_one_mul`,
  `Papers.arxiv_2312_02899.inv_blockProd_dyadicWeight_eq_odd`,
  `Papers.arxiv_2312_02899.inv_blockProd_dyadicWeight_eq_even`,
  `Papers.arxiv_2312_02899.blockProd_dyadicWeight_four_mul`,
  `Papers.arxiv_2312_02899.blockProd_dyadicWeight_four_pow`,
  `Papers.arxiv_2312_02899.aSeq`,
  `Papers.arxiv_2312_02899.blockProd_dyadicWeight_one_aSeq`,
  `Papers.arxiv_2312_02899.four_inv_pow_le_blockProd_dyadicWeight_aSeq`,
  `Papers.arxiv_2312_02899.dyadicWeight_sufficient_SH`,
  `Papers.arxiv_2312_02899.blockProd_dyadicWeight_shift_sq`,
  `Papers.arxiv_2312_02899.not_tendsto_blockProd_dyadicWeight`,
  `Papers.arxiv_2312_02899.not_pos_iInf_blockProd_dyadicWeight`,
  `Papers.arxiv_2312_02899.not_exists_pos_nat_dyadic_pow_between_sqrt`.

## Source correspondence

* `main.tex` (`arXiv:2312.02899`, 2025-11-19):
  - Block-constructed weights: proof of `\label{ultra hyp example}` (`main.tex:319-336`).
  - Dyadic-recursive weights: proof of `\label{diamond example}` (`main.tex:465-524`), including
    `\label{twoinverse}`, `\label{mtwoinverse1}`, `\label{mtwoinverse2}`, `\label{mfourinverse}`,
    `\label{lengthtwo}`, `\label{fact1}`, `\label{fact2}`.
-/

@[expose] public section

open Filter Topology
open scoped BigOperators

namespace Papers.arxiv_2312_02899

open SequenceSpace

/-! ### Section 1: Block-Constructed Weight Sequence -/

section BlockWeight

/-- Cumulative length `s_m = ∑ i ∈ Icc 1 m, |b_i|` of the first `m` blocks in the
block-constructed weight sequence. -/
def blockCumLen : ℕ → ℕ
  | 0 => 0
  | m + 1 =>
    blockCumLen m +
      if (m + 1) % 2 = 1 then (m + 1) / 2 + 1
      else ((m + 1) / 2) * (blockCumLen m + 1)

/-- The `n`-th block `b_n` of the block-constructed weight sequence (`b_0 = []`), where odd blocks
`b_{2k+1}` consist of `k + 1` copies of `2` and even blocks `b_{2k}` (`k ≥ 1`) consist of `k`
copies of `s_{2k-1}` ones followed by `2⁻¹`. -/
noncomputable def blockList : ℕ → List ℝ
  | 0 => []
  | n + 1 =>
    if (n + 1) % 2 = 1 then
      List.replicate ((n + 1) / 2 + 1) (2 : ℝ)
    else
      (List.replicate ((n + 1) / 2)
        (List.replicate (blockCumLen n) (1 : ℝ) ++ [(2⁻¹ : ℝ)])).flatten

@[simp, grind =] theorem blockCumLen_zero : blockCumLen 0 = 0 := rfl

@[simp, grind =] theorem blockList_zero : blockList 0 = [] := rfl

@[simp, grind =] theorem blockList_two_mul_add_one (k : ℕ) :
    blockList (2 * k + 1) = List.replicate (k + 1) (2 : ℝ) := by
  have hmod : (2 * k + 1) % 2 = 1 := by omega
  have hdiv : (2 * k + 1) / 2 = k := by omega
  rw [blockList]
  simp only [hmod, ↓reduceIte, hdiv]

/-- Block `2 * k` (`1 ≤ k`) consists of `k` copies of `blockCumLen (2 * k - 1)` ones followed
by `2⁻¹`. -/
theorem blockList_two_mul {k : ℕ} (hk : 1 ≤ k) :
    blockList (2 * k) =
      (List.replicate k
        (List.replicate (blockCumLen (2 * k - 1)) (1 : ℝ) ++ [(2⁻¹ : ℝ)])).flatten := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have h2 : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
  have hmod : ((2 * m + 1) + 1) % 2 ≠ 1 := by omega
  have hdiv : ((2 * m + 1) + 1) / 2 = m + 1 := by omega
  have hsub : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
  rw [h2, blockList]
  simp only [hmod, ↓reduceIte, hdiv]
  rw [← h2, hsub]

/-- Length of odd block `blockList (2 * k + 1)`. -/
theorem length_blockList_two_mul_add_one (k : ℕ) :
    (blockList (2 * k + 1)).length = k + 1 := by
  rw [blockList_two_mul_add_one, List.length_replicate]

/-- Length of even block `blockList (2 * k)` for `1 ≤ k`. -/
theorem length_blockList_two_mul {k : ℕ} (hk : 1 ≤ k) :
    (blockList (2 * k)).length = k * (blockCumLen (2 * k - 1) + 1) := by
  rw [blockList_two_mul hk, List.length_flatten, List.map_replicate, List.sum_replicate,
    smul_eq_mul, List.length_append, List.length_replicate, List.length_singleton]

/-- One-step recurrence `blockCumLen (m + 1) = blockCumLen m + (blockList (m + 1)).length`. -/
theorem blockCumLen_succ_eq_add_length (m : ℕ) :
    blockCumLen (m + 1) = blockCumLen m + (blockList (m + 1)).length := by
  rw [blockCumLen, blockList]
  split_ifs with hmod
  · rw [List.length_replicate]
  · rw [List.length_flatten, List.map_replicate, List.sum_replicate, smul_eq_mul,
      List.length_append, List.length_replicate, List.length_singleton]

/-- Characterization of `blockCumLen m` as `∑ i ∈ Finset.Icc 1 m, (blockList i).length`. -/
theorem blockCumLen_def (m : ℕ) :
    blockCumLen m = ∑ i ∈ Finset.Icc 1 m, (blockList i).length := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [blockCumLen_succ_eq_add_length, ih, Finset.sum_Icc_succ_top (Nat.le_add_left 1 m)]

@[simp, grind =] theorem blockCumLen_one : blockCumLen 1 = 1 := rfl

@[simp, grind =] theorem blockCumLen_two_mul_add_one (k : ℕ) :
    blockCumLen (2 * k + 1) = blockCumLen (2 * k) + (k + 1) := by
  rw [blockCumLen_succ_eq_add_length, length_blockList_two_mul_add_one]

/-- Cumulative length formula at even indices `2 * k` (`1 ≤ k`). -/
theorem blockCumLen_two_mul {k : ℕ} (hk : 1 ≤ k) :
    blockCumLen (2 * k) =
      blockCumLen (2 * k - 1) + k * (blockCumLen (2 * k - 1) + 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have h2 : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
  have hsub : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
  rw [h2, blockCumLen_succ_eq_add_length, ← h2, length_blockList_two_mul hk, hsub]

/-- Every block `blockList m` with `1 ≤ m` has length at least `1`. -/
theorem length_blockList_pos {m : ℕ} (hm : 1 ≤ m) : 1 ≤ (blockList m).length := by
  rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
  · have hk : 1 ≤ k := by omega
    rw [length_blockList_two_mul hk]
    exact Nat.mul_pos hk (Nat.succ_pos _)
  · rw [length_blockList_two_mul_add_one]
    exact Nat.succ_pos _

/-- `blockCumLen` is strictly monotone on `ℕ`. -/
theorem blockCumLen_strictMono : StrictMono blockCumLen :=
  strictMono_nat_of_lt_succ fun m ↦ by
    rw [blockCumLen_succ_eq_add_length]
    exact Nat.lt_add_of_pos_right (length_blockList_pos (Nat.succ_pos m))

/-- Lower bound `m ≤ blockCumLen m` for all `m : ℕ`. -/
theorem le_blockCumLen (m : ℕ) : m ≤ blockCumLen m :=
  blockCumLen_strictMono.id_le m

/-- Concatenation of the first `m` blocks `blockList 1 ++ ... ++ blockList m`. -/
noncomputable def blockPrefix : ℕ → List ℝ
  | 0 => []
  | m + 1 => blockPrefix m ++ blockList (m + 1)

@[simp, grind =] theorem blockPrefix_zero : blockPrefix 0 = [] := rfl

@[simp, grind =] theorem blockPrefix_succ (m : ℕ) :
    blockPrefix (m + 1) = blockPrefix m ++ blockList (m + 1) := rfl

@[simp, grind =] theorem length_blockPrefix (m : ℕ) :
    (blockPrefix m).length = blockCumLen m := by
  induction m with
  | zero => simp
  | succ m ih => rw [blockPrefix_succ, List.length_append, ih, blockCumLen_succ_eq_add_length]

private theorem getElem?_blockPrefix_of_lt {m n : ℕ} (hmn : n < blockCumLen m) :
    (blockPrefix m)[n]? = (blockPrefix (n + 1))[n]? := by
  have hn_lt : n < blockCumLen (n + 1) := lt_of_lt_of_le (Nat.lt_succ_self n) (le_blockCumLen _)
  have hprefix : ∀ a b : ℕ, a ≤ b → ∃ rest, blockPrefix b = blockPrefix a ++ rest := by
    intro a b hab
    induction hab with
    | refl => exact ⟨[], by simp⟩
    | step _ ih =>
      obtain ⟨r, hr⟩ := ih
      exact ⟨r ++ blockList _, by rw [blockPrefix_succ, hr, List.append_assoc]⟩
  rcases le_total m (n + 1) with hm | hn
  · obtain ⟨rest, hr⟩ := hprefix m (n + 1) hm
    rw [hr, List.getElem?_append_left (by rw [length_blockPrefix]; exact hmn)]
  · obtain ⟨rest, hr⟩ := hprefix (n + 1) m hn
    rw [hr, List.getElem?_append_left (by rw [length_blockPrefix]; exact hn_lt)]

/-- Block-constructed weight sequence (`0 ↦ 1`, and for `n ≥ 1`, the `(n - 1)`-st entry of the
concatenated block stream `blockList 1 ++ blockList 2 ++ ...`). -/
noncomputable def blockWeight : ℕ → ℝ
  | 0 => 1
  | n + 1 => (blockPrefix (n + 1))[n]?.getD 1

@[simp, grind =] theorem blockWeight_zero : blockWeight 0 = 1 := rfl

private theorem getElem?_blockPrefix_eq_some {m n : ℕ} (hn : n < blockCumLen m) :
    (blockPrefix m)[n]? = some (blockWeight (n + 1)) := by
  have hlen : n < (blockPrefix (n + 1)).length := by
    rw [length_blockPrefix]
    exact lt_of_lt_of_le (Nat.lt_succ_self n) (le_blockCumLen _)
  have hx : (blockPrefix (n + 1))[n]? = some (blockPrefix (n + 1))[n] :=
    List.getElem?_eq_getElem hlen
  have hget := getElem?_blockPrefix_of_lt hn
  rw [hget, hx]
  congr 1
  rw [blockWeight, hx, Option.getD_some]

private theorem getElem?_blockList_eq_some {m t : ℕ} (ht1 : blockCumLen (m - 1) < t)
    (ht2 : t ≤ blockCumLen m) :
    (blockList m)[t - 1 - blockCumLen (m - 1)]? = some (blockWeight t) := by
  have hm : 1 ≤ m := by
    by_contra hm0
    have hm' : m = 0 := by omega
    subst hm'
    simp only [blockCumLen_zero] at ht2
    omega
  have ht_pos : 1 ≤ t := lt_of_le_of_lt (Nat.zero_le _) ht1
  have ht_eq : t = (t - 1) + 1 := (Nat.sub_add_cancel ht_pos).symm
  have hsucc : m = (m - 1) + 1 := (Nat.sub_add_cancel hm).symm
  have hp : blockPrefix m = blockPrefix (m - 1) ++ blockList m := by
    conv_lhs => rw [hsucc, blockPrefix_succ, ← hsucc]
  have hlen_prev : (blockPrefix (m - 1)).length ≤ t - 1 := by
    rw [length_blockPrefix]; omega
  have hget := getElem?_blockPrefix_eq_some (m := m) (n := t - 1) (by omega)
  rw [← ht_eq, hp, List.getElem?_append_right hlen_prev, length_blockPrefix] at hget
  exact hget

private theorem blockWeight_eq_of_getElem?_blockList {m t : ℕ} (ht1 : blockCumLen (m - 1) < t)
    (ht2 : t ≤ blockCumLen m) {x : ℝ}
    (hx : (blockList m)[t - 1 - blockCumLen (m - 1)]? = some x) :
    blockWeight t = x :=
  Option.some.inj ((getElem?_blockList_eq_some ht1 ht2).symm.trans hx)

private theorem exists_block_bounds {t : ℕ} (ht : 1 ≤ t) :
    ∃ m : ℕ, 1 ≤ m ∧ blockCumLen (m - 1) < t ∧ t ≤ blockCumLen m := by
  classical
  have hex : ∃ m : ℕ, t ≤ blockCumLen m := ⟨t, le_blockCumLen t⟩
  let m := Nat.find hex
  have hm_le : t ≤ blockCumLen m := Nat.find_spec hex
  have hm_pos : 1 ≤ m := by
    by_contra h0
    have hm0 : m = 0 := by omega
    rw [hm0, blockCumLen_zero] at hm_le
    omega
  refine ⟨m, hm_pos, ?_, hm_le⟩
  exact Nat.lt_of_not_ge (Nat.find_min hex (Nat.sub_lt hm_pos Nat.one_pos))

private theorem mem_blockList_iff {m : ℕ} (hm : 1 ≤ m) {x : ℝ} :
    x ∈ blockList m → x = 2⁻¹ ∨ x = 1 ∨ x = 2 := by
  rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
  · have hk : 1 ≤ k := by omega
    rw [blockList_two_mul hk, List.mem_flatten]
    rintro ⟨l, hl, hx⟩
    rw [List.mem_replicate] at hl
    rcases hl with ⟨_, rfl⟩
    rw [List.mem_append, List.mem_replicate, List.mem_singleton] at hx
    rcases hx with ⟨_, rfl⟩ | rfl
    · right; left; rfl
    · left; rfl
  · rw [blockList_two_mul_add_one, List.mem_replicate]
    rintro ⟨_, rfl⟩
    right; right; rfl

/-- Every entry `blockWeight n` (`1 ≤ n`) equals `2⁻¹`, `1`, or `2`. -/
theorem blockWeight_mem {n : ℕ} (hn : 1 ≤ n) :
    blockWeight n = 2⁻¹ ∨ blockWeight n = 1 ∨ blockWeight n = 2 := by
  obtain ⟨m, hm, ht1, ht2⟩ := exists_block_bounds hn
  exact mem_blockList_iff hm (List.mem_of_getElem? (getElem?_blockList_eq_some ht1 ht2))

/-- Every entry `blockWeight (n + 1)` is at least `2⁻¹`. -/
theorem half_le_blockWeight (n : ℕ) : (2⁻¹ : ℝ) ≤ blockWeight (n + 1) := by
  rcases blockWeight_mem (Nat.succ_pos n) with h | h | h <;> rw [h] <;> norm_num

/-- Every entry `blockWeight (n + 1)` is positive. -/
theorem blockWeight_pos (n : ℕ) : 0 < blockWeight (n + 1) :=
  lt_of_lt_of_le (by norm_num) (half_le_blockWeight n)

/-- Every entry `blockWeight (n + 1)` is at most `2`. -/
theorem blockWeight_le_two (n : ℕ) : blockWeight (n + 1) ≤ 2 := by
  rcases blockWeight_mem (Nat.succ_pos n) with h | h | h <;> rw [h] <;> norm_num

/-- `blockWeight` is bounded above by `2`. -/
theorem bddAbove_blockWeight : BddAbove (Set.range fun n : ℕ ↦ blockWeight (n + 1)) :=
  ⟨2, Set.forall_mem_range.mpr blockWeight_le_two⟩

/-- `⨅ n, blockWeight (n + 1)` is strictly positive (at least `2⁻¹`). -/
theorem pos_iInf_blockWeight : 0 < ⨅ n : ℕ, blockWeight (n + 1) :=
  lt_of_lt_of_le (by norm_num) (le_ciInf half_le_blockWeight)

private theorem blockProd_eq_list_prod {w : ℕ → ℝ} {offset : ℕ} {L : List ℝ}
    (h : ∀ r : ℕ, r < L.length → L[r]? = some (w (offset + r))) :
    blockProd w offset L.length = L.prod := by
  induction L generalizing offset with
  | nil => simp
  | cons a L' ih =>
    rw [List.length_cons, blockProd_succ', List.prod_cons]
    have h0 : some a = some (w (offset + 0)) := h 0 (Nat.succ_pos _)
    rw [add_zero] at h0
    rw [← Option.some.inj h0, ih fun r hr ↦ by
      have hr' := h (r + 1) (Nat.succ_lt_succ hr)
      simpa only [List.getElem?_cons_succ, add_assoc, add_comm 1 r] using hr']

private theorem blockProd_blockWeight_block (m : ℕ) :
    blockProd blockWeight (blockCumLen m + 1) (blockList (m + 1)).length =
      (blockList (m + 1)).prod := by
  refine blockProd_eq_list_prod fun r hr ↦ ?_
  have ht1 : blockCumLen m < blockCumLen m + 1 + r := by omega
  have ht2 : blockCumLen m + 1 + r ≤ blockCumLen (m + 1) := by
    rw [blockCumLen_succ_eq_add_length]; omega
  have hget := getElem?_blockList_eq_some (m := m + 1) (t := blockCumLen m + 1 + r)
    (by simpa only [Nat.succ_sub_one] using ht1) ht2
  have hidx : blockCumLen m + 1 + r - 1 - blockCumLen (m + 1 - 1) = r := by
    rw [Nat.succ_sub_one]; omega
  rw [hidx] at hget
  exact hget

private theorem prod_blockList_two_mul_add_one (k : ℕ) :
    (blockList (2 * k + 1)).prod = (2 : ℝ) ^ (k + 1) := by
  rw [blockList_two_mul_add_one, List.prod_replicate]

private theorem prod_blockList_two_mul {k : ℕ} (hk : 1 ≤ k) :
    (blockList (2 * k)).prod = (2⁻¹ : ℝ) ^ k := by
  rw [blockList_two_mul hk, List.prod_flatten, List.map_replicate, List.prod_replicate]
  simp only [List.prod_append, List.prod_replicate, one_pow, one_mul, List.prod_cons,
    List.prod_nil, mul_one]

/-- Cumulative weight product across the first `2 * k` blocks equals `1`. -/
theorem blockProd_blockWeight_cumLen_even (k : ℕ) :
    blockProd blockWeight 1 (blockCumLen (2 * k)) = 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : blockCumLen (2 * (k + 1)) =
        blockCumLen (2 * k) + (blockList (2 * k + 1)).length +
          (blockList (2 * k + 2)).length := by
      have hm1 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
      rw [hm1, blockCumLen_succ_eq_add_length, blockCumLen_succ_eq_add_length, add_assoc]
    rw [h1, blockProd_add, blockProd_add, ih, one_mul]
    have hb1 := blockProd_blockWeight_block (2 * k)
    have hb2 := blockProd_blockWeight_block (2 * k + 1)
    rw [show 1 + blockCumLen (2 * k) = blockCumLen (2 * k) + 1 by omega, hb1]
    rw [show 1 + (blockCumLen (2 * k) + (blockList (2 * k + 1)).length) =
        blockCumLen (2 * k + 1) + 1 by
      rw [blockCumLen_succ_eq_add_length]; omega,
      show 2 * k + 2 = (2 * k + 1) + 1 by omega, hb2]
    rw [prod_blockList_two_mul_add_one, show 2 * k + 1 + 1 = 2 * (k + 1) by omega,
      prod_blockList_two_mul (Nat.succ_pos k), ← mul_pow]
    norm_num

/-- `blockProd blockWeight 1 n` equals `1` infinitely often, so it does not tend to `+∞`. -/
theorem not_tendsto_blockProd_blockWeight :
    ¬ Tendsto (fun n : ℕ ↦ blockProd blockWeight 1 n) atTop atTop := by
  intro ht
  obtain ⟨N, hN⟩ := eventually_atTop.mp (ht.eventually (eventually_gt_atTop (1 : ℝ)))
  have hle : N ≤ blockCumLen (2 * N) :=
    le_trans (by omega) (le_blockCumLen (2 * N))
  have h1 := hN (blockCumLen (2 * N)) hle
  rw [blockProd_blockWeight_cumLen_even] at h1
  exact lt_irrefl 1 h1

/-- Cumulative weight product across the first `2 * k + 1` blocks equals `2 ^ (k + 1)`. -/
theorem blockProd_blockWeight_cumLen_odd (k : ℕ) :
    blockProd blockWeight 1 (blockCumLen (2 * k + 1)) = (2 : ℝ) ^ (k + 1) := by
  rw [blockCumLen_succ_eq_add_length, blockProd_add, blockProd_blockWeight_cumLen_even, one_mul,
    add_comm 1 (blockCumLen (2 * k)), blockProd_blockWeight_block, prod_blockList_two_mul_add_one]

/-- Along `n_k = blockCumLen (2 * k + 1)`, `blockProd blockWeight 1 n_k` tends to `+∞`. -/
theorem tendsto_blockProd_blockWeight_cumLen_odd :
    Tendsto (fun k : ℕ ↦ blockProd blockWeight 1 (blockCumLen (2 * k + 1))) atTop atTop := by
  simp_rw [blockProd_blockWeight_cumLen_odd]
  exact (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).comp
    (tendsto_add_atTop_nat 1)

private theorem getElem?_replicate_flatten {α : Type*} (k : ℕ) (C : List α) {p : ℕ}
    (hp : p < k * C.length) :
    (List.replicate k C).flatten[p]? = C[p % C.length]? := by
  induction k generalizing p with
  | zero => simp at hp
  | succ k ih =>
    rw [List.replicate_succ, List.flatten_cons]
    by_cases hpc : p < C.length
    · rw [List.getElem?_append_left hpc, Nat.mod_eq_of_lt hpc]
    · have hc_le : C.length ≤ p := Nat.le_of_not_lt hpc
      have hc_pos : 0 < C.length := Nat.lt_of_not_ge fun hc0 ↦ by
        have hc' : C.length = 0 := by omega
        simp [hc'] at hp
      have hp' : p - C.length < k * C.length := by
        rw [Nat.succ_mul] at hp; omega
      rw [List.getElem?_append_right hc_le, ih hp']
      have hsub : p = (p - C.length) + C.length := (Nat.sub_add_cancel hc_le).symm
      conv_rhs => rw [hsub, Nat.add_mod_right]

private theorem blockWeight_eq_one_before_half {t : ℕ} (ht : 1 ≤ t) (hw : blockWeight t = 2⁻¹) :
    ∃ j : ℕ, 1 ≤ j ∧ blockCumLen (2 * j - 1) < t ∧ t ≤ blockCumLen (2 * j) ∧
      ∀ d : ℕ, 1 ≤ d → d ≤ blockCumLen (2 * j - 1) → blockWeight (t - d) = 1 := by
  obtain ⟨m, hm, ht1, ht2⟩ := exists_block_bounds ht
  rcases Nat.even_or_odd' m with ⟨j, rfl | rfl⟩
  · have hj : 1 ≤ j := by omega
    refine ⟨j, hj, ht1, ht2, fun d hd1 hd2 ↦ ?_⟩
    set s := blockCumLen (2 * j - 1)
    let C : List ℝ := List.replicate s (1 : ℝ) ++ [(2⁻¹ : ℝ)]
    have hC_len : C.length = s + 1 := by simp [C]
    have hp_lt : t - 1 - s < j * C.length := by
      rw [hC_len, ← length_blockList_two_mul hj]
      have hsub : blockCumLen (2 * j) = s + (blockList (2 * j)).length := by
        have h2 : 2 * j = (2 * j - 1) + 1 := by omega
        conv_lhs => rw [h2, blockCumLen_succ_eq_add_length, ← h2]
      omega
    have hwt := getElem?_blockList_eq_some ht1 ht2
    rw [hw, blockList_two_mul hj, getElem?_replicate_flatten j C hp_lt, hC_len] at hwt
    have hmod_eq : (t - 1 - s) % (s + 1) = s := by
      by_contra hne
      have hlt : (t - 1 - s) % (s + 1) < s + 1 := Nat.mod_lt _ (Nat.succ_pos s)
      have hlt_s : (t - 1 - s) % (s + 1) < s := by omega
      have hC1 : C[(t - 1 - s) % (s + 1)]? = some (1 : ℝ) := by
        dsimp only [C]
        rw [List.getElem?_append_left (by rw [List.length_replicate]; exact hlt_s),
          List.getElem?_replicate]
        simp only [hlt_s, ↓reduceIte]
      rw [hC1] at hwt
      norm_num at hwt
    have hs_le : s ≤ t - 1 - s := by
      calc s = (t - 1 - s) % (s + 1) := hmod_eq.symm
        _ ≤ t - 1 - s := Nat.mod_le _ _
    have ht_sub1 : blockCumLen (2 * j - 1) < t - d := by change s < t - d; omega
    have ht_sub2 : t - d ≤ blockCumLen (2 * j) := by omega
    refine blockWeight_eq_of_getElem?_blockList ht_sub1 ht_sub2 ?_
    rw [blockList_two_mul hj, getElem?_replicate_flatten j C (by
      change t - d - 1 - s < j * C.length; omega)]
    have hq := Nat.div_add_mod (t - 1 - s) (s + 1)
    rw [hmod_eq] at hq
    have hsub_idx : t - d - 1 - s = (s + 1) * ((t - 1 - s) / (s + 1)) + (s - d) := by omega
    change C[(t - d - 1 - s) % C.length]? = some 1
    rw [hC_len, hsub_idx, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    dsimp only [C]
    rw [List.getElem?_append_left (by simp only [List.length_replicate]; omega),
      List.getElem?_replicate]
    simp only [show s - d < s by omega, ↓reduceIte]
  · have hwt := getElem?_blockList_eq_some ht1 ht2
    rw [hw, blockList_two_mul_add_one] at hwt
    have hsub : 2 * j + 1 - 1 = 2 * j := by omega
    rw [hsub] at hwt
    have hlt : t - 1 - blockCumLen (2 * j) < j + 1 := by
      have h2 : blockCumLen (2 * j + 1) = blockCumLen (2 * j) + (j + 1) :=
        blockCumLen_two_mul_add_one j
      omega
    rw [List.getElem?_replicate] at hwt
    simp only [hlt, ↓reduceIte] at hwt
    norm_num at hwt

private theorem blockWeight_half_gap {k t₁ t₂ : ℕ} (hk : blockCumLen (2 * k) < t₁) (ht : t₁ < t₂)
    (hw₁ : blockWeight t₁ = 2⁻¹) (hw₂ : blockWeight t₂ = 2⁻¹) :
    blockCumLen (2 * k + 1) < t₂ - t₁ := by
  obtain ⟨j, hj, _, ht2_le, hbefore⟩ := blockWeight_eq_one_before_half (by omega) hw₂
  have hj_gt : k < j := by
    by_contra hle
    have hc : blockCumLen (2 * j) ≤ blockCumLen (2 * k) :=
      blockCumLen_strictMono.monotone (by omega)
    omega
  have hlen_le : blockCumLen (2 * k + 1) ≤ blockCumLen (2 * j - 1) :=
    blockCumLen_strictMono.monotone (by omega)
  by_contra hgap
  have hd1 : 1 ≤ t₂ - t₁ := by omega
  have hd2 : t₂ - t₁ ≤ blockCumLen (2 * j - 1) := by omega
  have h1 := hbefore (t₂ - t₁) hd1 hd2
  rw [show t₂ - (t₂ - t₁) = t₁ by omega, hw₁] at h1
  norm_num at h1

private theorem half_le_blockProd_of_unique_half {k i : ℕ} (hik : blockCumLen (2 * k) < i + 1) :
    (2⁻¹ : ℝ) ≤ blockProd blockWeight (i + 1) (blockCumLen (2 * k + 1)) := by
  classical
  let n := blockCumLen (2 * k + 1)
  by_cases hex : ∃ r ∈ Finset.range n, blockWeight (i + 1 + r) = 2⁻¹
  · obtain ⟨r₀, hr₀_mem, hr₀_eq⟩ := hex
    have hr₀_lt : r₀ < blockCumLen (2 * k + 1) := Finset.mem_range.mp hr₀_mem
    have hrest : ∀ r ∈ (Finset.range n).erase r₀, 1 ≤ blockWeight (i + 1 + r) := by
      intro r hr
      have hr_ne : r ≠ r₀ := (Finset.mem_erase.mp hr).1
      have hr_lt : r < blockCumLen (2 * k + 1) := Finset.mem_range.mp (Finset.mem_erase.mp hr).2
      have hne_half : blockWeight (i + 1 + r) ≠ 2⁻¹ := by
        intro hw_r
        rcases lt_or_gt_of_ne hr_ne with hlt | hlt
        · have hgap := blockWeight_half_gap (k := k) (t₁ := i + 1 + r) (t₂ := i + 1 + r₀)
            (by omega) (by omega) hw_r hr₀_eq
          omega
        · have hgap := blockWeight_half_gap (k := k) (t₁ := i + 1 + r₀) (t₂ := i + 1 + r)
            (by omega) (by omega) hr₀_eq hw_r
          omega
      rcases blockWeight_mem (n := i + 1 + r) (by omega) with h | h | h
      · exact absurd h hne_half
      · rw [h]
      · rw [h]; norm_num
    rw [blockProd_def, ← Finset.mul_prod_erase (Finset.range n) _ hr₀_mem, hr₀_eq]
    have hprod_ge : 1 ≤ ∏ r ∈ (Finset.range n).erase r₀, blockWeight (i + 1 + r) := by
      refine Finset.prod_induction _ (fun x ↦ (1 : ℝ) ≤ x)
        (fun _ _ ha hb ↦ by nlinarith) le_rfl hrest
    nlinarith
  · push Not at hex
    have hge1 : ∀ r < n, (1 : ℝ) ≤ blockWeight (i + 1 + r) := by
      intro r hr
      have hne := hex r (Finset.mem_range.mpr hr)
      rcases blockWeight_mem (n := i + 1 + r) (by omega) with h | h | h
      · exact absurd h hne
      · rw [h]
      · rw [h]; norm_num
    have h1 := pow_le_blockProd (w := blockWeight) (i := i + 1) (j := n) (δ := 1)
      (by norm_num) hge1
    rw [one_pow] at h1
    linarith

private theorem half_pow_le_prod_drop_even {s j d : ℕ} :
    (2⁻¹ : ℝ) ^ j ≤
      ((List.replicate j (List.replicate s (1 : ℝ) ++ [(2⁻¹ : ℝ)])).flatten.drop d).prod := by
  induction j generalizing d with
  | zero => simp
  | succ j ih =>
    let C : List ℝ := List.replicate s (1 : ℝ) ++ [(2⁻¹ : ℝ)]
    rw [List.replicate_succ, List.flatten_cons, List.drop_append, List.prod_append, pow_succ']
    have hC_drop : (2⁻¹ : ℝ) ≤ (C.drop d).prod := by
      by_cases hds : d ≤ s
      · have hsplit : C.drop d = List.replicate (s - d) (1 : ℝ) ++ [(2⁻¹ : ℝ)] := by
          simp only [C, List.drop_append, List.drop_replicate, List.length_replicate]
          have hsub : d - s = 0 := by omega
          rw [hsub, List.drop_zero]
        rw [hsplit, List.prod_append, List.prod_replicate, one_pow, one_mul, List.prod_cons,
          List.prod_nil, mul_one]
      · have hlen : C.length ≤ d := by simp [C]; omega
        rw [List.drop_of_length_le hlen, List.prod_nil]
        norm_num
    have hC_nonneg : 0 ≤ (C.drop d).prod := le_trans (by norm_num) hC_drop
    exact mul_le_mul hC_drop (ih (d := d - C.length)) (by positivity) hC_nonneg

private theorem two_le_blockProd_even_odd_pair (r : ℕ) (hr : 1 ≤ r) :
    blockProd blockWeight (blockCumLen (2 * r - 1) + 1)
        ((blockList (2 * r)).length + (blockList (2 * r + 1)).length) = 2 := by
  have h1 : blockCumLen (2 * r - 1) + 1 + (blockList (2 * r)).length = blockCumLen (2 * r) + 1 := by
    have h2 : 2 * r = (2 * r - 1) + 1 := by omega
    have hs : blockCumLen (2 * r) = blockCumLen (2 * r - 1) + (blockList (2 * r)).length := by
      conv_lhs => rw [h2, blockCumLen_succ_eq_add_length, ← h2]
    omega
  rw [blockProd_add, h1]
  have hb1 := blockProd_blockWeight_block (2 * r - 1)
  have h2r : (2 * r - 1) + 1 = 2 * r := by omega
  rw [h2r] at hb1
  have hb2 := blockProd_blockWeight_block (2 * r)
  rw [hb1, hb2, prod_blockList_two_mul hr, prod_blockList_two_mul_add_one, pow_succ]
  have hpow : (2⁻¹ : ℝ) ^ r * (2 : ℝ) ^ r = 1 := by
    rw [← mul_pow]; norm_num
  linarith

private theorem one_le_blockProd_from_odd (a k : ℕ) (hak : a ≤ k) :
    1 ≤ blockProd blockWeight (blockCumLen (2 * a + 1) + 1)
      (blockCumLen (2 * k + 1) - blockCumLen (2 * a + 1)) := by
  induction k with
  | zero =>
    have ha0 : a = 0 := by omega
    subst ha0
    simp
  | succ k ih =>
    rcases eq_or_lt_of_le hak with rfl | hlt
    · simp
    · have hak' : a ≤ k := by omega
      have hc1 : blockCumLen (2 * a + 1) ≤ blockCumLen (2 * k + 1) :=
        blockCumLen_strictMono.monotone (by omega)
      have hc2 : blockCumLen (2 * k + 1) ≤ blockCumLen (2 * (k + 1) + 1) :=
        blockCumLen_strictMono.monotone (by omega)
      have hlen_pair : blockCumLen (2 * (k + 1) + 1) =
          blockCumLen (2 * k + 1) +
            ((blockList (2 * (k + 1))).length + (blockList (2 * (k + 1) + 1)).length) := by
        have hm1 : 2 * (k + 1) + 1 = (2 * (k + 1)) + 1 := by omega
        have hm2 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
        rw [hm1, blockCumLen_succ_eq_add_length, hm2, blockCumLen_succ_eq_add_length]
        omega
      have hsplit : blockCumLen (2 * (k + 1) + 1) - blockCumLen (2 * a + 1) =
          (blockCumLen (2 * k + 1) - blockCumLen (2 * a + 1)) +
            ((blockList (2 * (k + 1))).length + (blockList (2 * (k + 1) + 1)).length) := by
        omega
      rw [hsplit, blockProd_add]
      have hadd : blockCumLen (2 * a + 1) + 1 +
          (blockCumLen (2 * k + 1) - blockCumLen (2 * a + 1)) = blockCumLen (2 * k + 1) + 1 := by
        omega
      rw [hadd, show 2 * k + 1 = 2 * (k + 1) - 1 by omega,
        two_le_blockProd_even_odd_pair (k + 1) (Nat.succ_pos k)]
      have hih := ih hak'
      rw [show 2 * k + 1 = 2 * (k + 1) - 1 by omega] at hih
      linarith

private theorem prod_from_even_ge_pow {j k : ℕ} (hjk : j ≤ k) :
    (2 : ℝ) ^ (j + 1) ≤ blockProd blockWeight (blockCumLen (2 * j) + 1)
      (blockCumLen (2 * k + 1) - blockCumLen (2 * j)) := by
  have hc1 : blockCumLen (2 * j + 1) ≤ blockCumLen (2 * k + 1) :=
    blockCumLen_strictMono.monotone (by omega)
  have hsplit : blockCumLen (2 * k + 1) - blockCumLen (2 * j) =
      (blockList (2 * j + 1)).length + (blockCumLen (2 * k + 1) - blockCumLen (2 * j + 1)) := by
    have hm : blockCumLen (2 * j + 1) = blockCumLen (2 * j) + (blockList (2 * j + 1)).length :=
      blockCumLen_succ_eq_add_length (2 * j)
    omega
  rw [hsplit, blockProd_add, blockProd_blockWeight_block, prod_blockList_two_mul_add_one]
  have hadd : blockCumLen (2 * j) + 1 + (blockList (2 * j + 1)).length =
      blockCumLen (2 * j + 1) + 1 := by
    rw [blockCumLen_succ_eq_add_length]; omega
  rw [hadd]
  have htail := one_le_blockProd_from_odd j k hjk
  have hpow_nonneg : (0 : ℝ) ≤ (2 : ℝ) ^ (j + 1) := by positivity
  calc (2 : ℝ) ^ (j + 1) = (2 : ℝ) ^ (j + 1) * 1 := (mul_one _).symm
    _ ≤ (2 : ℝ) ^ (j + 1) * blockProd blockWeight (blockCumLen (2 * j + 1) + 1)
        (blockCumLen (2 * k + 1) - blockCumLen (2 * j + 1)) :=
      mul_le_mul_of_nonneg_left htail hpow_nonneg

private theorem blockProd_tail_blockList_eq_drop {m i : ℕ} (ht1 : blockCumLen (m - 1) < i + 1)
    (ht2 : i + 1 ≤ blockCumLen m) :
    blockProd blockWeight (i + 1) (blockCumLen m - i) =
      ((blockList m).drop (i - blockCumLen (m - 1))).prod := by
  have hm : 1 ≤ m := by
    by_contra hm0
    have hm' : m = 0 := by omega
    subst hm'
    simp only [blockCumLen_zero] at ht2
    omega
  have hlen_m : blockCumLen m = blockCumLen (m - 1) + (blockList m).length := by
    have hm1 : m = (m - 1) + 1 := (Nat.sub_add_cancel hm).symm
    conv_lhs => rw [hm1, blockCumLen_succ_eq_add_length, ← hm1]
  have hdrop_len : ((blockList m).drop (i - blockCumLen (m - 1))).length = blockCumLen m - i := by
    rw [List.length_drop]; omega
  rw [← hdrop_len]
  refine blockProd_eq_list_prod fun r hr ↦ ?_
  rw [List.length_drop] at hr
  rw [List.getElem?_drop]
  have ht1' : blockCumLen (m - 1) < i + 1 + r := by omega
  have ht2' : i + 1 + r ≤ blockCumLen m := by omega
  have hget := getElem?_blockList_eq_some ht1' ht2'
  have hidx : i + 1 + r - 1 - blockCumLen (m - 1) = i - blockCumLen (m - 1) + r := by omega
  rw [← hidx]
  exact hget

private theorem blockWeight_even_succ_head (k : ℕ) {d : ℕ}
    (hd : d ≤ blockCumLen (2 * k + 1)) :
    blockWeight (blockCumLen (2 * k + 1) + 1 + d) =
      if d < blockCumLen (2 * k + 1) then 1 else 2⁻¹ := by
  let s := blockCumLen (2 * k + 1)
  have ht1 : blockCumLen (2 * (k + 1) - 1) < s + 1 + d := by
    rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega]; omega
  have ht2 : s + 1 + d ≤ blockCumLen (2 * (k + 1)) := by
    rw [blockCumLen_two_mul (Nat.succ_pos k), show 2 * (k + 1) - 1 = 2 * k + 1 by omega]
    have hm : 1 * (s + 1) ≤ (k + 1) * (s + 1) :=
      Nat.mul_le_mul_right (s + 1) (Nat.succ_pos k)
    change s + 1 + d ≤ s + (k + 1) * (s + 1)
    omega
  have hget := getElem?_blockList_eq_some ht1 ht2
  let C : List ℝ := List.replicate s (1 : ℝ) ++ [(2⁻¹ : ℝ)]
  have hC_len : C.length = s + 1 := by simp [C]
  have hlt_flat : s + 1 + d - 1 - blockCumLen (2 * (k + 1) - 1) < (k + 1) * C.length := by
    have hsub1 : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
    rw [hsub1, hC_len]
    have hsub2 : s + 1 + d - 1 - blockCumLen (2 * k + 1) = d := by
      change s + 1 + d - 1 - s = d
      omega
    rw [hsub2]
    have hm : 1 * (s + 1) ≤ (k + 1) * (s + 1) :=
      Nat.mul_le_mul_right (s + 1) (Nat.succ_pos k)
    omega
  rw [blockList_two_mul (Nat.succ_pos k), show 2 * (k + 1) - 1 = 2 * k + 1 by omega] at hget
  change (List.replicate (k + 1) C).flatten[s + 1 + d - 1 - s]? =
    some (blockWeight (s + 1 + d)) at hget
  rw [getElem?_replicate_flatten (k + 1) C (by
    have hsub1 : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
    rwa [hsub1] at hlt_flat)] at hget
  have hidx : s + 1 + d - 1 - s = d := by omega
  rw [hidx, hC_len, Nat.mod_eq_of_lt (by omega)] at hget
  split_ifs with hds
  · dsimp only [C] at hget
    have hds' : d < s := hds
    rw [List.getElem?_append_left (by rw [List.length_replicate]; exact hds'),
      List.getElem?_replicate] at hget
    simp only [hds', ↓reduceIte] at hget
    exact (Option.some.inj hget).symm
  · have hds_eq : d = s := by omega
    subst hds_eq
    dsimp only [C] at hget
    rw [List.getElem?_append_right (by rw [List.length_replicate]), List.length_replicate,
      Nat.sub_self] at hget
    exact (Option.some.inj hget).symm

private theorem two_le_blockProd_blockWeight_cumLen_odd_of_le {i k : ℕ}
    (hik : i + 1 ≤ blockCumLen (2 * k)) :
    (2 : ℝ) ≤ blockProd blockWeight (i + 1) (blockCumLen (2 * k + 1)) := by
  have hk_pos : 1 ≤ k := by
    by_contra hk0
    have hk' : k = 0 := by omega
    rw [hk', mul_zero, blockCumLen_zero] at hik
    omega
  have hlt_odd : blockCumLen (2 * k) < blockCumLen (2 * k + 1) :=
    blockCumLen_strictMono (by omega)
  have hsplit_head : blockCumLen (2 * k + 1) = (blockCumLen (2 * k + 1) - i) + i := by omega
  have hones_tail : blockProd blockWeight (blockCumLen (2 * k + 1) + 1) i = 1 := by
    have hL : blockProd blockWeight (blockCumLen (2 * k + 1) + 1) i =
        (List.replicate i (1 : ℝ)).prod := by
      conv_lhs => rw [← List.length_replicate (n := i) (a := (1 : ℝ))]
      refine blockProd_eq_list_prod fun r hr ↦ ?_
      rw [List.length_replicate] at hr
      have hw := blockWeight_even_succ_head k (d := r) (by omega)
      simp only [show r < blockCumLen (2 * k + 1) by omega, ↓reduceIte] at hw
      rw [List.getElem?_replicate, hw]
      simp only [hr, ↓reduceIte]
    rw [hL, List.prod_replicate, one_pow]
  conv_rhs => rw [hsplit_head]
  rw [blockProd_add, show i + 1 + (blockCumLen (2 * k + 1) - i) = blockCumLen (2 * k + 1) + 1 by
    omega, hones_tail, mul_one]
  obtain ⟨m, hm, ht1, ht2⟩ := exists_block_bounds (Nat.succ_pos i)
  have hm_le : m ≤ 2 * k := by
    by_contra hm_gt
    have hc : blockCumLen (2 * k) ≤ blockCumLen (m - 1) :=
      blockCumLen_strictMono.monotone (by omega)
    omega
  have hc_m : blockCumLen m ≤ blockCumLen (2 * k + 1) :=
    blockCumLen_strictMono.monotone (by omega)
  have hsplit_m : blockCumLen (2 * k + 1) - i =
      (blockCumLen m - i) + (blockCumLen (2 * k + 1) - blockCumLen m) := by omega
  rw [hsplit_m, blockProd_add, show i + 1 + (blockCumLen m - i) = blockCumLen m + 1 by omega]
  rcases Nat.even_or_odd' m with ⟨j, rfl | rfl⟩
  · have hj : 1 ≤ j := by omega
    have hjk : j ≤ k := by omega
    rw [blockProd_tail_blockList_eq_drop ht1 ht2, blockList_two_mul hj]
    have hdrop_ge : (2⁻¹ : ℝ) ^ j ≤
        ((List.replicate j (List.replicate (blockCumLen (2 * j - 1)) (1 : ℝ) ++
          [(2⁻¹ : ℝ)])).flatten.drop (i - blockCumLen (2 * j - 1))).prod :=
      half_pow_le_prod_drop_even
    have htail_ge : (2 : ℝ) ^ (j + 1) ≤
        blockProd blockWeight (blockCumLen (2 * j) + 1)
          (blockCumLen (2 * k + 1) - blockCumLen (2 * j)) :=
      prod_from_even_ge_pow hjk
    have hprod_eq : (2⁻¹ : ℝ) ^ j * (2 : ℝ) ^ (j + 1) = 2 := by
      rw [pow_succ, ← mul_assoc, ← mul_pow]
      norm_num
    calc (2 : ℝ) = (2⁻¹ : ℝ) ^ j * (2 : ℝ) ^ (j + 1) := hprod_eq.symm
      _ ≤ _ := mul_le_mul hdrop_ge htail_ge (by positivity) (le_trans (by positivity) hdrop_ge)
  · have hjk : j ≤ k := by omega
    rw [blockProd_tail_blockList_eq_drop ht1 ht2, blockList_two_mul_add_one,
      show 2 * j + 1 - 1 = 2 * j by omega, List.drop_replicate, List.prod_replicate]
    have hexp : 1 ≤ j + 1 - (i - blockCumLen (2 * j)) := by
      have hsub : blockCumLen (2 * j + 1) = blockCumLen (2 * j) + (j + 1) :=
        blockCumLen_two_mul_add_one j
      omega
    have hfirst : (2 : ℝ) ≤ (2 : ℝ) ^ (j + 1 - (i - blockCumLen (2 * j))) := by
      calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
        _ ≤ (2 : ℝ) ^ (j + 1 - (i - blockCumLen (2 * j))) :=
          pow_le_pow_right₀ (by norm_num) hexp
    have htail := one_le_blockProd_from_odd j k hjk
    calc (2 : ℝ) = 2 * 1 := (mul_one 2).symm
      _ ≤ _ := mul_le_mul hfirst htail (by positivity) (by norm_num)

/-- Every `blockCumLen (2 * k + 1)`-fold consecutive weight product in `blockWeight` starting at
`i + 1` is at least `2⁻¹`. -/
theorem half_le_blockProd_blockWeight_cumLen_odd (i k : ℕ) :
    (2⁻¹ : ℝ) ≤ blockProd blockWeight (i + 1) (blockCumLen (2 * k + 1)) := by
  by_cases hik : blockCumLen (2 * k) < i + 1
  · exact half_le_blockProd_of_unique_half hik
  · exact le_trans (by norm_num)
      (two_le_blockProd_blockWeight_cumLen_odd_of_le (Nat.le_of_not_lt hik))

/-- The joint infimum `⨅ q : ℕ × ℕ, blockProd blockWeight (q.1 + 1) (blockCumLen (2 * q.2 + 1))`
is strictly positive. -/
theorem pos_iInf_blockProd_blockWeight_cumLen_odd :
    0 < ⨅ q : ℕ × ℕ, blockProd blockWeight (q.1 + 1) (blockCumLen (2 * q.2 + 1)) :=
  lt_of_lt_of_le (by norm_num) (le_ciInf fun q ↦ half_le_blockProd_blockWeight_cumLen_odd q.1 q.2)

/-- Erratum witness for the strict-infimum claim on `blockWeight`: for every `k : ℕ`, the
`blockCumLen (2 * k + 1)`-fold weight product starting at `blockCumLen (2 * k + 1) + 2` equals
`2⁻¹`. -/
theorem blockProd_blockWeight_attains_half (k : ℕ) :
    blockProd blockWeight (blockCumLen (2 * k + 1) + 2) (blockCumLen (2 * k + 1)) = 2⁻¹ := by
  let s := blockCumLen (2 * k + 1)
  have hs_pos : 1 ≤ s := Nat.succ_le_of_lt (blockCumLen_strictMono (Nat.succ_pos _))
  have hs_eq : s = (s - 1) + 1 := (Nat.sub_add_cancel hs_pos).symm
  have hones : blockProd blockWeight (s + 2) (s - 1) = 1 := by
    have hL : blockProd blockWeight (s + 2) (s - 1) = (List.replicate (s - 1) (1 : ℝ)).prod := by
      conv_lhs => arg 3; rw [← List.length_replicate (n := s - 1) (a := (1 : ℝ))]
      refine blockProd_eq_list_prod fun r hr ↦ ?_
      rw [List.length_replicate] at hr
      have hw := blockWeight_even_succ_head k (d := r + 1) (by omega)
      simp only [show r + 1 < blockCumLen (2 * k + 1) by change r + 1 < s; omega, ↓reduceIte] at hw
      rw [show s + 2 + r = blockCumLen (2 * k + 1) + 1 + (r + 1) by
          change s + 2 + r = s + 1 + (r + 1); omega,
        hw, List.getElem?_replicate]
      simp only [hr, ↓reduceIte]
    rw [hL, List.prod_replicate, one_pow]
  have hlast : blockWeight (s + 2 + (s - 1)) = 2⁻¹ := by
    have hw := blockWeight_even_succ_head k (d := s) le_rfl
    have hnot : ¬ blockCumLen (2 * k + 1) < blockCumLen (2 * k + 1) := lt_irrefl _
    simp only [show s = blockCumLen (2 * k + 1) from rfl, hnot, ↓reduceIte] at hw
    rwa [show s + 2 + (s - 1) = blockCumLen (2 * k + 1) + 1 + s by
      change s + 2 + (s - 1) = s + 1 + s; omega]
  change blockProd blockWeight (s + 2) s = 2⁻¹
  conv_lhs => arg 3; rw [hs_eq]
  rw [blockProd_succ, hones, one_mul, hlast]

/-- The exact joint infimum
`⨅ q : ℕ × ℕ, blockProd blockWeight (q.1 + 1) (blockCumLen (2 * q.2 + 1))` equals `2⁻¹`. -/
theorem iInf_blockProd_blockWeight_eq_half :
    (⨅ q : ℕ × ℕ, blockProd blockWeight (q.1 + 1) (blockCumLen (2 * q.2 + 1))) = 2⁻¹ := by
  refine le_antisymm ?_ (le_ciInf fun q ↦ half_le_blockProd_blockWeight_cumLen_odd q.1 q.2)
  have hbdd : BddBelow (Set.range fun q : ℕ × ℕ ↦
      blockProd blockWeight (q.1 + 1) (blockCumLen (2 * q.2 + 1))) :=
    ⟨2⁻¹, Set.forall_mem_range.mpr fun q ↦ half_le_blockProd_blockWeight_cumLen_odd q.1 q.2⟩
  have hle := ciInf_le hbdd (blockCumLen 1 + 1, 0)
  simpa only [mul_zero, zero_add, blockProd_blockWeight_attains_half 0] using hle

/-- Refutation of the strict lower bound `2⁻¹ < ⨅ q, M_{q.1+1}^{n_{q.2}}` on `blockWeight`. -/
theorem not_half_lt_iInf_blockProd_blockWeight :
    ¬ (2⁻¹ < ⨅ q : ℕ × ℕ, blockProd blockWeight (q.1 + 1) (blockCumLen (2 * q.2 + 1))) := by
  rw [iInf_blockProd_blockWeight_eq_half]
  exact lt_irrefl _

end BlockWeight

/-! ### Section 2: Dyadic-Recursive Weight Sequence -/

section DyadicWeight

/-- Dyadic-recursive weight sequence (`0 ↦ 1`, odd `n ↦ 2`, even `n ↦ (2 * w (n / 2))⁻¹`). -/
noncomputable def dyadicWeight : ℕ → ℝ
  | 0 => 1
  | n + 1 => if (n + 1) % 2 = 1 then 2 else (2 * dyadicWeight ((n + 1) / 2))⁻¹

@[simp, grind =] theorem dyadicWeight_zero : dyadicWeight 0 = 1 := by
  rw [dyadicWeight]

@[simp, grind =] theorem dyadicWeight_odd (k : ℕ) : dyadicWeight (2 * k + 1) = 2 := by
  rw [dyadicWeight]
  simp only [show (2 * k + 1) % 2 = 1 by omega, ↓reduceIte]

/-- Even-index recurrence `dyadicWeight (2 * k) = (2 * dyadicWeight k)⁻¹` for `1 ≤ k`. -/
theorem dyadicWeight_two_mul {k : ℕ} (hk : 1 ≤ k) :
    dyadicWeight (2 * k) = (2 * dyadicWeight k)⁻¹ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have h2 : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
  have hmod : ((2 * m + 1) + 1) % 2 ≠ 1 := by omega
  have hdiv : ((2 * m + 1) + 1) / 2 = m + 1 := by omega
  rw [h2, dyadicWeight]
  simp only [hmod, ↓reduceIte, hdiv]

/-- Every entry `dyadicWeight n` (`1 ≤ n`) equals `2` or `4⁻¹`. -/
theorem dyadicWeight_mem {n : ℕ} (hn : 1 ≤ n) :
    dyadicWeight n = 2 ∨ dyadicWeight n = 4⁻¹ := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · have hk : 1 ≤ k := by omega
      have hlt : k < 2 * k := by omega
      rw [dyadicWeight_two_mul hk]
      rcases ih k hlt hk with hk2 | hk4
      · right; rw [hk2]; norm_num
      · left; rw [hk4]; norm_num
    · left; exact dyadicWeight_odd k

/-- Every entry `dyadicWeight (n + 1)` is at least `4⁻¹`. -/
theorem four_inv_le_dyadicWeight (n : ℕ) : (4⁻¹ : ℝ) ≤ dyadicWeight (n + 1) := by
  rcases dyadicWeight_mem (Nat.succ_pos n) with h | h
  · rw [h]; norm_num
  · rw [h]

/-- Every entry `dyadicWeight (n + 1)` is positive. -/
theorem dyadicWeight_pos (n : ℕ) : 0 < dyadicWeight (n + 1) :=
  lt_of_lt_of_le (by norm_num) (four_inv_le_dyadicWeight n)

/-- Every entry `dyadicWeight (n + 1)` is at most `2`. -/
theorem dyadicWeight_le_two (n : ℕ) : dyadicWeight (n + 1) ≤ 2 := by
  rcases dyadicWeight_mem (Nat.succ_pos n) with h | h
  · rw [h]
  · rw [h]; norm_num

/-- `dyadicWeight` is bounded above by `2`. -/
theorem bddAbove_dyadicWeight : BddAbove (Set.range fun n : ℕ ↦ dyadicWeight (n + 1)) :=
  ⟨2, Set.forall_mem_range.mpr dyadicWeight_le_two⟩

/-- `⨅ n, dyadicWeight (n + 1)` is strictly positive (at least `4⁻¹`). -/
theorem pos_iInf_dyadicWeight : 0 < ⨅ n : ℕ, dyadicWeight (n + 1) :=
  lt_of_lt_of_le (by norm_num) (le_ciInf four_inv_le_dyadicWeight)

/-- Pairwise reciprocal identity `w_{2i-1} * w_{2i} = w_i⁻¹` for `1 ≤ i`. -/
theorem dyadicWeight_two_mul_sub_one_mul {i : ℕ} (hi : 1 ≤ i) :
    dyadicWeight (2 * i - 1) * dyadicWeight (2 * i) = (dyadicWeight i)⁻¹ := by
  have hodd : 2 * i - 1 = 2 * (i - 1) + 1 := by omega
  have hpos : 0 < dyadicWeight i := by
    simpa only [Nat.sub_add_cancel hi] using dyadicWeight_pos (i - 1)
  have hne : dyadicWeight i ≠ 0 := hpos.ne'
  rw [hodd, dyadicWeight_odd, dyadicWeight_two_mul hi]
  field_simp [hne]

/-- Odd-index doubling identity `(M_i^k)⁻¹ = M_{2i-1}^{2k}` for `1 ≤ i, 1 ≤ k`. -/
theorem inv_blockProd_dyadicWeight_eq_odd {i k : ℕ} (hi : 1 ≤ i) (hk : 1 ≤ k) :
    (blockProd dyadicWeight i k)⁻¹ = blockProd dyadicWeight (2 * i - 1) (2 * k) := by
  have hgen : ∀ m : ℕ, 1 ≤ m → ∀ t : ℕ, 1 ≤ t →
      (blockProd dyadicWeight t m)⁻¹ = blockProd dyadicWeight (2 * t - 1) (2 * m) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base =>
      intro t ht
      rw [blockProd_one, show 2 * 1 = 1 + 1 from rfl, blockProd_succ, blockProd_one,
        show 2 * t - 1 + 1 = 2 * t by omega]
      exact (dyadicWeight_two_mul_sub_one_mul ht).symm
    | succ m hm ih =>
      intro t ht
      rw [blockProd_succ, mul_inv, ih t ht, show 2 * (m + 1) = 2 * m + (1 + 1) by omega,
        blockProd_add, blockProd_succ, blockProd_one,
        show 2 * t - 1 + 2 * m = 2 * (t + m) - 1 by omega,
        show 2 * (t + m) - 1 + 1 = 2 * (t + m) by omega,
        dyadicWeight_two_mul_sub_one_mul (by omega)]
  exact hgen k hk i hi

/-- Even-index doubling identity `(M_i^k)⁻¹ = M_{2i}^{2k}` for `1 ≤ i, 1 ≤ k`. -/
theorem inv_blockProd_dyadicWeight_eq_even {i k : ℕ} (hi : 1 ≤ i) (hk : 1 ≤ k) :
    (blockProd dyadicWeight i k)⁻¹ = blockProd dyadicWeight (2 * i) (2 * k) := by
  rw [inv_blockProd_dyadicWeight_eq_odd hi hk]
  have h2k : 2 * k = (2 * k - 1) + 1 := by omega
  have hleft : blockProd dyadicWeight (2 * i - 1) (2 * k) =
      2 * blockProd dyadicWeight (2 * i) (2 * k - 1) := by
    conv_lhs => rw [h2k]
    rw [blockProd_succ', show 2 * i - 1 = 2 * (i - 1) + 1 by omega, dyadicWeight_odd,
      show 2 * (i - 1) + 1 + 1 = 2 * i by omega]
  have hright : blockProd dyadicWeight (2 * i) (2 * k) =
      blockProd dyadicWeight (2 * i) (2 * k - 1) * 2 := by
    conv_lhs => rw [h2k]
    rw [blockProd_succ, show 2 * i + (2 * k - 1) = 2 * (i + k - 1) + 1 by omega,
      dyadicWeight_odd]
  rw [hleft, hright, mul_comm]

private theorem blockProd_dyadicWeight_two_sub {i k a : ℕ} (hi : 1 ≤ i) (hk : 1 ≤ k) (ha : a ≤ 1) :
    (blockProd dyadicWeight i k)⁻¹ = blockProd dyadicWeight (2 * i - a) (2 * k) := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ha with rfl | rfl
  · simpa only [Nat.sub_zero] using inv_blockProd_dyadicWeight_eq_even hi hk
  · exact inv_blockProd_dyadicWeight_eq_odd hi hk

/-- Four-fold block-product invariance `M_i^k = M_{4i-b}^{4k}` for `1 ≤ i`, `1 ≤ k`, and
`b ∈ {0, 1, 2, 3}`. -/
theorem blockProd_dyadicWeight_four_mul {i k b : ℕ} (hi : 1 ≤ i) (hk : 1 ≤ k)
    (hb : b ∈ ({0, 1, 2, 3} : Set ℕ)) :
    blockProd dyadicWeight i k = blockProd dyadicWeight (4 * i - b) (4 * k) := by
  have hb3 : b ≤ 3 := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hb
    omega
  let a : ℕ := b / 2
  let c : ℕ := b % 2
  have ha : a ≤ 1 := by omega
  have hc : c ≤ 1 := by omega
  have h1 := blockProd_dyadicWeight_two_sub hi hk ha
  have h2 := blockProd_dyadicWeight_two_sub (i := 2 * i - a) (k := 2 * k) (by omega) (by omega) hc
  have heq :
      blockProd dyadicWeight i k = blockProd dyadicWeight (2 * (2 * i - a) - c) (2 * (2 * k)) := by
    calc blockProd dyadicWeight i k = ((blockProd dyadicWeight i k)⁻¹)⁻¹ := (inv_inv _).symm
      _ = (blockProd dyadicWeight (2 * i - a) (2 * k))⁻¹ := congrArg Inv.inv h1
      _ = blockProd dyadicWeight (2 * (2 * i - a) - c) (2 * (2 * k)) := h2
  have hidx : 2 * (2 * i - a) - c = 4 * i - b := by omega
  have hlen : 2 * (2 * k) = 4 * k := by omega
  rwa [hidx, hlen] at heq

/-- Iterated four-fold block-product invariance `M_j^{4^m k} = M_i^k` for `1 ≤ i`, `1 ≤ k`, and
`4^m (i - 1) + 1 ≤ j ≤ 4^m i`. -/
theorem blockProd_dyadicWeight_four_pow {m i k j : ℕ} (hi : 1 ≤ i) (hk : 1 ≤ k)
    (hj1 : 4 ^ m * (i - 1) + 1 ≤ j) (hj2 : j ≤ 4 ^ m * i) :
    blockProd dyadicWeight j (4 ^ m * k) = blockProd dyadicWeight i k := by
  induction m generalizing j with
  | zero =>
    have hj_eq : j = i := by
      simp only [pow_zero, one_mul] at hj1 hj2
      omega
    subst hj_eq
    simp
  | succ m ih =>
    let j' : ℕ := (j + 3) / 4
    let b : ℕ := 4 * j' - j
    have hj'_lo : 4 ^ m * (i - 1) + 1 ≤ j' := by
      rw [pow_succ', mul_assoc] at hj1
      omega
    have hj'_hi : j' ≤ 4 ^ m * i := by
      rw [pow_succ', mul_assoc] at hj2
      omega
    have hj'_pos : 1 ≤ j' := by omega
    have hb : b ∈ ({0, 1, 2, 3} : Set ℕ) := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      omega
    have hj_eq : 4 * j' - b = j := by omega
    have hk_pos : 1 ≤ 4 ^ m * k := Nat.mul_pos (pow_pos (by norm_num) m) hk
    have hstep := blockProd_dyadicWeight_four_mul hj'_pos hk_pos hb
    rw [hj_eq, show 4 * (4 ^ m * k) = 4 ^ (m + 1) * k by rw [pow_succ']; ring] at hstep
    rw [← hstep, ih hj'_lo hj'_hi]

/-- Recursive length sequence `a_0 = 1`, `a_{k+1} = 4 a_k + 1` witnessing large prefix weight
products for `dyadicWeight`. -/
def aSeq : ℕ → ℕ
  | 0 => 1
  | k + 1 => 4 * aSeq k + 1

@[simp, grind =] theorem aSeq_zero : aSeq 0 = 1 := rfl

@[simp, grind =] theorem aSeq_succ (k : ℕ) : aSeq (k + 1) = 4 * aSeq k + 1 := rfl

/-- Positivity lower bound `1 ≤ aSeq k` for all `k : ℕ`. -/
theorem one_le_aSeq (k : ℕ) : 1 ≤ aSeq k := by
  induction k with
  | zero => simp
  | succ k ih => rw [aSeq_succ]; omega

/-- Exact prefix weight product `M_1^{aSeq k} = 2^{k+1}` for `dyadicWeight`. -/
theorem blockProd_dyadicWeight_one_aSeq (k : ℕ) :
    blockProd dyadicWeight 1 (aSeq k) = (2 : ℝ) ^ (k + 1) := by
  induction k with
  | zero =>
    have h1 : dyadicWeight 1 = 2 := dyadicWeight_odd 0
    rw [aSeq_zero, blockProd_one, h1, zero_add, pow_one]
  | succ k ih =>
    rw [aSeq_succ, blockProd_succ, show 1 + 4 * aSeq k = 2 * (2 * aSeq k) + 1 by omega,
      dyadicWeight_odd]
    have hfour := blockProd_dyadicWeight_four_mul (i := 1) (k := aSeq k) (b := 3)
      le_rfl (one_le_aSeq k) (by simp)
    rw [show 4 * 1 - 3 = 1 by omega] at hfour
    rw [← hfour, ih]
    ring

/-- Uniform lower bound `4^{-(k+1)} ≤ M_i^{aSeq k}` for all `1 ≤ i`. -/
theorem four_inv_pow_le_blockProd_dyadicWeight_aSeq (k : ℕ) {i : ℕ} (hi : 1 ≤ i) :
    (4 : ℝ) ^ (-(k + 1 : ℤ)) ≤ blockProd dyadicWeight i (aSeq k) := by
  induction k generalizing i with
  | zero =>
    rw [aSeq_zero, blockProd_one]
    have h4 : (4 : ℝ) ^ (-((0 : ℕ) + 1 : ℤ)) = (4⁻¹ : ℝ) := by norm_num
    rw [h4]
    simpa only [Nat.sub_add_cancel hi] using four_inv_le_dyadicWeight (i - 1)
  | succ k ih =>
    rw [aSeq_succ, blockProd_succ]
    let j : ℕ := (i + 3) / 4
    let b : ℕ := 4 * j - i
    have hj_pos : 1 ≤ j := by omega
    have hb : b ∈ ({0, 1, 2, 3} : Set ℕ) := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      omega
    have hfour := blockProd_dyadicWeight_four_mul hj_pos (one_le_aSeq k) hb
    rw [show 4 * j - b = i by omega] at hfour
    have h1 := ih hj_pos
    have h2 : (4⁻¹ : ℝ) ≤ dyadicWeight (i + 4 * aSeq k) := by
      simpa only [show i + 4 * aSeq k - 1 + 1 = i + 4 * aSeq k by omega] using
        four_inv_le_dyadicWeight (i + 4 * aSeq k - 1)
    have hpow : (4 : ℝ) ^ (-((k + 1 : ℕ) + 1 : ℤ)) = (4 : ℝ) ^ (-(k + 1 : ℤ)) * (4⁻¹ : ℝ) := by
      have hz : (-((k + 1 : ℕ) + 1 : ℤ)) = -(k + 1 : ℤ) + (-1 : ℤ) := by omega
      rw [hz, zpow_add₀ (by norm_num), show (4 : ℝ) ^ (-1 : ℤ) = 4⁻¹ by norm_num]
    rw [hpow, ← hfour]
    exact mul_le_mul h1 h2 (by norm_num) (le_trans (by positivity) h1)

/-- Verification of the sufficient condition for strong hypercyclicity on `dyadicWeight` with
`a = 1 / 4` and `f ε = (4 * √ε)⁻¹`. -/
theorem dyadicWeight_sufficient_SH :
    let f : ℝ → ℝ := fun ε ↦ (4 * Real.sqrt ε)⁻¹
    Tendsto f (nhdsWithin 0 (Set.Ioi 0)) atTop ∧
      (∀ ε ∈ Set.Ioo (0 : ℝ) (1 / 4), 0 < f ε) ∧
      (∀ ε ∈ Set.Ioo (0 : ℝ) (1 / 4), ∀ N : ℕ, ∃ n : ℕ, 0 < n ∧
        (∀ i : ℕ, 1 ≤ i → i ≤ N → f ε < blockProd dyadicWeight i n) ∧
        (∀ i : ℕ, 1 ≤ i → ε < blockProd dyadicWeight i n)) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · have hsqrt : Tendsto Real.sqrt (nhdsWithin (0 : ℝ) (Set.Ioi 0))
        (nhdsWithin (0 : ℝ) (Set.Ioi 0)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, eventually_mem_nhdsWithin.mono fun _ hx ↦
        Real.sqrt_pos.mpr hx⟩
      have h0 := (Real.continuous_sqrt.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      rwa [Real.sqrt_zero] at h0
    have h4 : Tendsto (fun ε : ℝ ↦ 4 * Real.sqrt ε) (nhdsWithin (0 : ℝ) (Set.Ioi 0))
        (nhdsWithin (0 : ℝ) (Set.Ioi 0)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, eventually_mem_nhdsWithin.mono fun _ hx ↦
        mul_pos (by norm_num) (Real.sqrt_pos.mpr hx)⟩
      have h0 : Tendsto (fun ε : ℝ ↦ 4 * Real.sqrt ε) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (4 * 0)) :=
        tendsto_const_nhds.mul (tendsto_nhdsWithin_iff.mp hsqrt).1
      rwa [mul_zero] at h0
    exact tendsto_inv_nhdsGT_zero.comp h4
  · intro ε hε
    exact inv_pos.mpr (mul_pos (by norm_num) (Real.sqrt_pos.mpr hε.1))
  · intro ε hε N
    classical
    have hex : ∃ m : ℕ, (4 : ℝ) ^ (-(m + 1 : ℤ)) ≤ ε := by
      obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hε.1 (by norm_num : (4⁻¹ : ℝ) < 1)
      refine ⟨m, ?_⟩
      have hpow : (4 : ℝ) ^ (-(m + 1 : ℤ)) = (4⁻¹ : ℝ) ^ (m + 1) := by
        rw [show -(m + 1 : ℤ) = -((m + 1 : ℕ) : ℤ) by push_cast; ring,
          zpow_neg, zpow_natCast, inv_pow]
      rw [hpow, pow_succ]
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 4⁻¹) m]
    let m₀ := Nat.find hex
    have hm₀_spec : (4 : ℝ) ^ (-(m₀ + 1 : ℤ)) ≤ ε := Nat.find_spec hex
    have hm₀_ne : m₀ ≠ 0 := by
      intro hm0
      rw [hm0, Nat.cast_zero, zero_add] at hm₀_spec
      norm_num at hm₀_spec
      linarith [hε.2]
    obtain ⟨k, hk_eq⟩ := Nat.exists_eq_add_of_le' (Nat.pos_of_ne_zero hm₀_ne)
    have hk_lo : (4 : ℝ) ^ (-(k + 2 : ℤ)) ≤ ε := by
      simpa only [hk_eq, Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two] using hm₀_spec
    have hk_hi : ε < (4 : ℝ) ^ (-(k + 1 : ℤ)) := by
      by_contra hle
      have hnot := Nat.find_min hex (m := k) (by omega)
      exact hnot (not_lt.mp hle)
    have h4N : N ≤ 4 ^ N := by
      have hgen : ∀ t : ℕ, t ≤ 4 ^ t := by
        intro t
        induction t with
        | zero => simp
        | succ t ih =>
          rw [pow_succ]
          have hpos : 1 ≤ 4 ^ t := Nat.one_le_pow t 4 (by norm_num)
          omega
      exact hgen N
    refine ⟨4 ^ N * aSeq k, Nat.mul_pos (pow_pos (by norm_num) N) (one_le_aSeq k), ?_, ?_⟩
    · intro i hi1 hiN
      have hprod := blockProd_dyadicWeight_four_pow (m := N) (i := 1) (k := aSeq k) (j := i)
        le_rfl (one_le_aSeq k) (by simp only [Nat.sub_self, mul_zero, zero_add]; exact hi1)
        (by simpa only [mul_one] using hiN.trans h4N)
      rw [hprod, blockProd_dyadicWeight_one_aSeq]
      have h2sq : (4 : ℝ) ^ (-(k + 2 : ℤ)) = ((2 : ℝ) ^ (-(k + 2 : ℤ))) ^ 2 := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℤ) by norm_num, ← zpow_mul, mul_comm (2 : ℤ), zpow_mul,
          zpow_two, ← sq]
      have hsqrt_le : (2 : ℝ) ^ (-(k + 2 : ℤ)) ≤ Real.sqrt ε := by
        rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (-(k + 2 : ℤ)))]
        exact Real.sqrt_le_sqrt (h2sq ▸ hk_lo)
      have h4sqrt : (2 : ℝ) ^ (-(k : ℤ)) ≤ 4 * Real.sqrt ε := by
        have hmul : (4 : ℝ) * (2 : ℝ) ^ (-(k + 2 : ℤ)) = (2 : ℝ) ^ (-(k : ℤ)) := by
          rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]
          congr 1; omega
        rw [← hmul]
        exact mul_le_mul_of_nonneg_left hsqrt_le (by norm_num)
      have hinv : (4 * Real.sqrt ε)⁻¹ ≤ (2 : ℝ) ^ k := by
        have hpos_2k : (0 : ℝ) < (2 : ℝ) ^ (-(k : ℤ)) := by positivity
        have hinv1 := inv_anti₀ hpos_2k h4sqrt
        rwa [← zpow_neg, neg_neg, zpow_natCast] at hinv1
      have hlt_pow : (2 : ℝ) ^ k < (2 : ℝ) ^ (k + 1) := by
        rw [pow_succ]
        linarith [pow_pos (by norm_num : (0 : ℝ) < 2) k]
      exact lt_of_le_of_lt hinv hlt_pow
    · intro i hi1
      let q : ℕ := (i - 1) / 4 ^ N
      let r : ℕ := (i - 1) % 4 ^ N
      let j : ℕ := q + 1
      have h4pos : 0 < 4 ^ N := pow_pos (by norm_num) N
      have hdiv_mod : 4 ^ N * q + r = i - 1 := Nat.div_add_mod (i - 1) (4 ^ N)
      have hmod_lt : r < 4 ^ N := Nat.mod_lt (i - 1) h4pos
      have hj1 : 4 ^ N * (j - 1) + 1 ≤ i := by
        have hq' : j - 1 = q := Nat.add_sub_cancel q 1
        rw [hq']
        omega
      have hj2 : i ≤ 4 ^ N * j := by
        have hq' : 4 ^ N * j = 4 ^ N * q + 4 ^ N := by
          change 4 ^ N * (q + 1) = 4 ^ N * q + 4 ^ N
          rw [mul_add, mul_one]
        omega
      have hprod := blockProd_dyadicWeight_four_pow (m := N) (i := j) (k := aSeq k) (j := i)
        (Nat.succ_pos q) (one_le_aSeq k) hj1 hj2
      rw [hprod]
      exact lt_of_lt_of_le hk_hi (four_inv_pow_le_blockProd_dyadicWeight_aSeq k (Nat.succ_pos q))

/-- Doubling identity `M_1^{2n} = (M_1^n)⁻¹` for `dyadicWeight` (`1 ≤ n`). -/
theorem blockProd_dyadicWeight_one_two_mul {n : ℕ} (hn : 1 ≤ n) :
    blockProd dyadicWeight 1 (2 * n) = (blockProd dyadicWeight 1 n)⁻¹ := by
  simpa only [Nat.mul_one, show 2 - 1 = 1 by omega] using
    (inv_blockProd_dyadicWeight_eq_odd (i := 1) (k := n) le_rfl hn).symm

/-- Shift-square identity `M_{n+1}^n = ((M_1^n) ^ 2)⁻¹` for `dyadicWeight` (`1 ≤ n`). -/
theorem blockProd_dyadicWeight_shift_sq {n : ℕ} (hn : 1 ≤ n) :
    blockProd dyadicWeight (n + 1) n = ((blockProd dyadicWeight 1 n) ^ 2)⁻¹ := by
  have hne : blockProd dyadicWeight 1 n ≠ 0 :=
    blockProd_ne_zero fun r _ ↦ by
      simpa only [add_comm 1 r] using (dyadicWeight_pos r).ne'
  have h2n := blockProd_dyadicWeight_one_two_mul hn
  rw [two_mul, blockProd_add, add_comm 1 n] at h2n
  calc blockProd dyadicWeight (n + 1) n
      = (blockProd dyadicWeight 1 n)⁻¹ *
          (blockProd dyadicWeight 1 n * blockProd dyadicWeight (n + 1) n) := by
        rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]
    _ = (blockProd dyadicWeight 1 n)⁻¹ * (blockProd dyadicWeight 1 n)⁻¹ := by rw [h2n]
    _ = ((blockProd dyadicWeight 1 n) ^ 2)⁻¹ := by rw [sq, mul_inv]

/-- `blockProd dyadicWeight 1 n` does not tend to `+∞` as `n → ∞`. -/
theorem not_tendsto_blockProd_dyadicWeight :
    ¬ Tendsto (fun n : ℕ ↦ blockProd dyadicWeight 1 n) atTop atTop := by
  intro ht
  obtain ⟨N, hN⟩ := eventually_atTop.mp (ht.eventually (eventually_gt_atTop (1 : ℝ)))
  let M := max N 1
  have hM1 : 1 ≤ M := le_max_right N 1
  have hMN : N ≤ M := le_max_left N 1
  have hM2N : N ≤ 2 * M := by omega
  have hgt1 : 1 < blockProd dyadicWeight 1 M := hN M hMN
  have hgt2 : 1 < blockProd dyadicWeight 1 (2 * M) := hN (2 * M) hM2N
  rw [blockProd_dyadicWeight_one_two_mul hM1] at hgt2
  have hinv_lt : (blockProd dyadicWeight 1 M)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hgt1
  linarith

/-- No subsequence `(n_k)` with `M_1^{n_k} → +∞` satisfies `0 < ⨅ q, M_{q.1+1}^{n_{q.2}}` for
`dyadicWeight`. -/
theorem not_pos_iInf_blockProd_dyadicWeight (n : ℕ → ℕ)
    (hn : Tendsto (fun k : ℕ ↦ blockProd dyadicWeight 1 (n k)) atTop atTop) :
    ¬ 0 < ⨅ q : ℕ × ℕ, blockProd dyadicWeight (q.1 + 1) (n q.2) := by
  intro hpos
  set δ := ⨅ q : ℕ × ℕ, blockProd dyadicWeight (q.1 + 1) (n q.2)
  have hbdd : BddBelow (Set.range fun q : ℕ × ℕ ↦ blockProd dyadicWeight (q.1 + 1) (n q.2)) :=
    ⟨0, Set.forall_mem_range.mpr fun q ↦
      (blockProd_pos fun r _ ↦ by
        simpa only [add_assoc, add_comm 1 r] using dyadicWeight_pos (q.1 + r)).le⟩
  obtain ⟨K, hK⟩ := eventually_atTop.mp
    (hn.eventually (eventually_gt_atTop (max 1 (Real.sqrt δ⁻¹))))
  have h1_lt : 1 < blockProd dyadicWeight 1 (n K) := lt_of_le_of_lt (le_max_left _ _) (hK K le_rfl)
  have hsqrt_lt : Real.sqrt δ⁻¹ < blockProd dyadicWeight 1 (n K) :=
    lt_of_le_of_lt (le_max_right _ _) (hK K le_rfl)
  have hnK_pos : 1 ≤ n K := by
    by_contra h0
    have hn0 : n K = 0 := by omega
    rw [hn0, blockProd_zero] at h1_lt
    exact lt_irrefl 1 h1_lt
  have hsq : δ⁻¹ < (blockProd dyadicWeight 1 (n K)) ^ 2 := by
    have hlt2 := sq_lt_sq' (by linarith [Real.sqrt_nonneg δ⁻¹]) hsqrt_lt
    rwa [Real.sq_sqrt (inv_nonneg.mpr hpos.le)] at hlt2
  have hinv_lt : ((blockProd dyadicWeight 1 (n K)) ^ 2)⁻¹ < δ := by
    simpa only [inv_inv] using inv_strictAnti₀ (inv_pos.mpr hpos) hsq
  have hle_iInf := ciInf_le hbdd (n K, K)
  rw [blockProd_dyadicWeight_shift_sq hnK_pos] at hle_iInf
  exact (lt_of_le_of_lt hle_iInf hinv_lt).false

/-- Erratum witness for the dyadic index choice in `main.tex:514`: `8⁻¹ ∈ (0, 1/4)`, yet there
exists no positive integer `k` with `2^(k - 1) ≤ (4 * √(8⁻¹))⁻¹ < 2^k`. -/
theorem not_exists_pos_nat_dyadic_pow_between_sqrt :
    (8⁻¹ : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 4) ∧
      ¬ ∃ k : ℕ, 1 ≤ k ∧ (2 : ℝ) ^ (k - 1) ≤ (4 * Real.sqrt (8⁻¹ : ℝ))⁻¹ ∧
        (4 * Real.sqrt (8⁻¹ : ℝ))⁻¹ < (2 : ℝ) ^ k := by
  refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
  rintro ⟨k, hk, hlo, _⟩
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (k - 1) := one_le_pow₀ (by norm_num)
  have hinv : (1 : ℝ) ≤ (4 * Real.sqrt (8⁻¹ : ℝ))⁻¹ := h1.trans hlo
  have hpos : 0 < 4 * Real.sqrt (8⁻¹ : ℝ) := mul_pos (by norm_num) (Real.sqrt_pos.mpr (by norm_num))
  have hle1 : 4 * Real.sqrt (8⁻¹ : ℝ) ≤ 1 := (one_le_inv₀ hpos).mp hinv
  have hsq : (4 * Real.sqrt (8⁻¹ : ℝ)) ^ 2 ≤ 1 ^ 2 :=
    sq_le_sq' (by linarith [hpos.le]) hle1
  rw [mul_pow, Real.sq_sqrt (by norm_num)] at hsq
  norm_num at hsq

end DyadicWeight

end Papers.arxiv_2312_02899
