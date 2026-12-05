module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noga Alon, "On bipartite coverings of
   graphs and multigraphs", arXiv:2307.16784, https://arxiv.org/abs/2307.16784v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_16784.Defs
public import PaperLib.InformationTheory.Coding.SpherePacking

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FinCases
import TauCeti.InformationTheory.Coding.Binary.Basic
import TauCeti.InformationTheory.Coding.Elementary.Basic
import TauCeti.InformationTheory.Hamming

/-!
# Codeword-Matrix Coverings, Parity-Check Bounds, and Small-Multiplicity Gilbert–Varshamov Bounds

Formalization of the codeword-matrix bipartite covering construction (`cap(n, λ) ≤ n · k(n, λ)`),
exact power-of-two Hansel tightness (`cap(2^k, 1) = 2^k · k`), the single parity-check upper bound
for `λ = 2`, and the small-multiplicity Gilbert–Varshamov upper bound for `2 ≤ λ ≤ 0.5 log₂ n`
(together with the `n = 5, λ = 1` boundary counterexample) from Noga Alon, *On bipartite coverings
of graphs and multigraphs* (`arXiv:2307.16784v1`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2307_16784.exists_isCompleteMultigraphBipartiteCover_of_code` and
  `Papers.arxiv_2307_16784.minCoverCapacity_le_mul_minBinaryCodeLength`: constructing a `λ`-fold
  complete bipartite covering of `K_n^λ` of capacity `n * k` from `n` codewords of a length-`k`
  binary code of pairwise Hamming distance at least `λ`, yielding `cap(n, λ) ≤ n · k(n, λ)`.
- `Papers.arxiv_2307_16784.minCoverCapacity_pow_two_one`: exact Hansel tightness on powers of two,
  `cap(2^k, 1) = 2^k · k`.
- `Papers.arxiv_2307_16784.minCoverCapacity_two_le_mul_ceil_logb_add_one`: single parity-check
  code bound `cap(n, 2) ≤ n (⌈log₂ n⌉ + 1) < n (log₂ n + 2)` for all `2 ≤ n`.
- `Papers.arxiv_2307_16784.hammingBallVolume_two_le_exp_mul_div_pow` and
  `Papers.arxiv_2307_16784.minCoverCapacity_le_of_le_half_logb`: binomial Hamming-ball bound
  `V_2(k, t) ≤ (e k / t)^t` and Gilbert–Varshamov upper bound
  `cap(n, λ) ≤ n (log₂ n + (λ - 1) (log₂ (log₂ n / (λ - 1)) + 4))` for `2 ≤ λ ≤ 0.5 log₂ n`.
- `Papers.arxiv_2307_16784.minCoverCapacity_five_one` and
  `Papers.arxiv_2307_16784.not_minCoverCapacity_five_one_le_five_mul_logb_five`: exact value
  `cap(5, 1) = 12` and counterexample showing that the `λ ≤ 0.5 log₂ n` Gilbert–Varshamov formula
  requires `2 ≤ λ` (`1 ≤ 0.5 log₂ 5` while `12 > 5 log₂ 5`).

## Source correspondence

- `main.tex`, lines 88–90: `minCoverCapacity_pow_two_one`.
- `main.tex`, Theorem 1.2, lines 132–138 and
  Section 2.2, lines 301–310: `exists_isCompleteMultigraphBipartiteCover_of_code`,
  `minCoverCapacity_le_mul_minBinaryCodeLength`.
- `main.tex`, Theorem 1.2 item (1), lines 140–142 and 314–316:
  `minBinaryCodeLength_two_le_ceil_logb_add_one`, `minCoverCapacity_two_le_mul_ceil_logb_add_one`.
- `main.tex`, Theorem 1.2 item (2), lines 143–146 and 317–326:
  `hammingBallVolume_two_le_exp_mul_div_pow`, `minCoverCapacity_le_of_le_half_logb`.

## Formalization Notes

- Theorem 1.2 item (2) (`main.tex`, lines 143–146,
  `arXiv:2307.16784v1`) omits the lower bound `λ ≥ 2`: at `n = 5` and `λ = 1`, `1 ≤ 0.5 log₂ 5`
  holds, whereas `cap(5, 1) = 12 > 5 log₂ 5` (`minCoverCapacity_five_one`,
  `not_minCoverCapacity_five_one_le_five_mul_logb_five`), and `log₂ n / (λ - 1)` has denominator
  `λ - 1 = 0`. With `2 ≤ λ`, `λ ≤ 0.5 log₂ n` implies `4 ≤ log₂ n` (`16 ≤ n`) and the bound holds
  unconditionally (`minCoverCapacity_le_of_le_half_logb`). See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2307_16784

open Finset

/-! ### 1. Codeword Matrix Construction and Power-of-Two Tightness -/

private lemma zmod_two_eq_zero_or_one (z : ZMod 2) : z = 0 ∨ z = 1 := by
  fin_cases z
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Given a binary code `C ⊆ Fin k → ZMod 2` of cardinality at least `n` and pairwise Hamming
distance at least `lam`, selecting `n` distinct codewords as columns of a `k × n` binary matrix and
partitioning each row `i` into `{j | a_{i, j} = 0}` and `{j | a_{i, j} = 1}` produces a `lam`-fold
complete bipartite covering of `K_n^lam` of exact capacity `n * k`. -/
theorem exists_isCompleteMultigraphBipartiteCover_of_code {k n lam : ℕ}
    {C : Set (Fin k → ZMod 2)} (hcard : n ≤ Nat.card C)
    (hdist : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → lam ≤ hammingDist x y) :
    ∃ H : Fin k → (⊤ : SimpleGraph (Fin n)).Subgraph,
      IsCompleteMultigraphBipartiteCover (Fin n) lam H ∧ coverCapacity H = n * k := by
  classical
  let _ : Fintype C := Fintype.ofFinite C
  have hcard' : n ≤ Fintype.card C := by
    rwa [← Nat.card_eq_fintype_card]
  let eC : Fin (Fintype.card C) ≃ C := (Fintype.equivFin C).symm
  let cw : Fin n → (Fin k → ZMod 2) := fun j ↦ (eC (Fin.castLE hcard' j)).1
  have hcw_mem : ∀ j : Fin n, cw j ∈ C := fun j ↦ (eC (Fin.castLE hcard' j)).2
  have hcw_inj : Function.Injective cw := by
    intro j₁ j₂ h
    exact Fin.castLE_injective hcard' (eC.injective (Subtype.ext h))
  let L : Fin k → Set (Fin n) := fun i ↦ {j : Fin n | cw j i = 0}
  let R : Fin k → Set (Fin n) := fun i ↦ {j : Fin n | cw j i = 1}
  have hdisj : ∀ i : Fin k, Disjoint (L i) (R i) := by
    intro i
    rw [Set.disjoint_left]
    intro j hj0 hj1
    have h01 : (0 : ZMod 2) = 1 := hj0.symm.trans hj1
    exact zero_ne_one h01
  let H : Fin k → (⊤ : SimpleGraph (Fin n)).Subgraph :=
    fun i ↦ completeBipartiteSubgraph (L i) (R i) (hdisj i)
  refine ⟨H, ?_, ?_⟩
  · rw [isCompleteMultigraphBipartiteCover_iff]
    refine ⟨fun i ↦ isBipartite_coe_completeBipartiteSubgraph (L i) (R i) (hdisj i),
      fun u v huv ↦ ?_⟩
    have hcwu_ne : cw u ≠ cw v := fun h ↦ huv (hcw_inj h)
    have hset : {i : Fin k | (H i).Adj u v} =
        ((Finset.univ.filter fun i : Fin k ↦ cw u i ≠ cw v i) : Set (Fin k)) := by
      ext i
      simp only [H, completeBipartiteSubgraph_adj, L, R, Finset.mem_coe, Finset.mem_filter,
        Finset.mem_univ, true_and]
      change ((cw u i = 0 ∧ cw v i = 1) ∨ (cw v i = 0 ∧ cw u i = 1)) ↔ cw u i ≠ cw v i
      rcases zmod_two_eq_zero_or_one (cw u i) with hu | hu <;>
        rcases zmod_two_eq_zero_or_one (cw v i) with hv | hv <;>
        simp [hu, hv]
    rw [hset, Set.ncard_coe_finset]
    exact hdist (cw u) (hcw_mem u) (cw v) (hcw_mem v) hcwu_ne
  · rw [coverCapacity_def]
    have hverts : ∀ i : Fin k, (H i).verts = Set.univ := by
      intro i
      ext j
      simp only [H, completeBipartiteSubgraph_verts, Set.mem_union, L, R, Set.mem_univ, iff_true]
      exact zmod_two_eq_zero_or_one (cw j i)
    have hsum : ∑ i : Fin k, (H i).verts.ncard = ∑ _i : Fin k, n := by
      refine sum_congr rfl fun i _ ↦ ?_
      rw [hverts i, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
    rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]

/-- For all `n` and `lam`, the minimum capacity of a `lam`-fold bipartite covering of `K_n^lam` is
at most `n` times the minimum length `minBinaryCodeLength n lam` of a binary error-correcting code
with at least `n` codewords and pairwise Hamming distance at least `lam`. -/
theorem minCoverCapacity_le_mul_minBinaryCodeLength (n lam : ℕ) :
    minCoverCapacity n lam ≤ n * minBinaryCodeLength n lam := by
  obtain ⟨C, hcard, hdist⟩ := exists_binaryCode_eq_minBinaryCodeLength n lam
  obtain ⟨H, hH, hcap⟩ := exists_isCompleteMultigraphBipartiteCover_of_code hcard hdist
  exact (minCoverCapacity_le_coverCapacity (Fintype.card_fin n) hH).trans_eq hcap

private lemma one_add_div_two_le_two_zpow (z : ℤ) : 1 + (z : ℝ) / 2 ≤ (2 : ℝ) ^ z := by
  by_cases hz0 : 0 ≤ z
  · lift z to ℕ using hz0
    have hnat : (1 : ℝ) + (z : ℝ) ≤ (2 : ℝ) ^ z := by
      induction z with
      | zero => simp
      | succ d ih =>
        push_cast
        have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ d := one_le_pow₀ (by norm_num)
        linarith [pow_succ (2 : ℝ) d]
    rw [zpow_natCast, Int.cast_natCast]
    have hnonneg : (0 : ℝ) ≤ (z : ℝ) := Nat.cast_nonneg z
    linarith
  · by_cases hz1 : z = -1
    · subst hz1
      norm_num
    · have hz2 : z ≤ -2 := by omega
      have hz2' : (z : ℝ) ≤ -2 := by exact_mod_cast hz2
      have hnonpos : 1 + (z : ℝ) / 2 ≤ 0 := by linarith
      exact hnonpos.trans (zpow_nonneg (by norm_num) z)

private lemma exists_memDegree_sum_two_zpow_neg_le_one {V ι : Type*} [Fintype V] [Fintype ι]
    {H : ι → (⊤ : SimpleGraph V).Subgraph} (hH : IsCompleteMultigraphBipartiteCover V 1 H) :
    ∃ x : V → ℕ, coverCapacity H = ∑ v : V, x v ∧
      ∑ v : V, (2 : ℝ) ^ (-(x v : ℤ)) ≤ 1 := by
  have hcov_sub : IsBipartiteSubgraphCover (⊤ : SimpleGraph V) H :=
    isCompleteMultigraphBipartiteCover_one_iff.mp hH
  obtain ⟨L, R, hcov, -, hcap⟩ := exists_bipartiteCover_of_isBipartiteSubgraphCover hcov_sub
  refine ⟨fun v ↦ SimpleGraph.bipartiteCoverMemDegree L R v, hcap, ?_⟩
  refine (Finset.sum_le_sum fun v _ ↦ ?_).trans
    (SimpleGraph.sum_two_pow_neg_bipartiteCoverDegree_top_le_one L R hcov)
  dsimp only
  have hdeg : (⊤ : SimpleGraph V).bipartiteCoverDegree L R v ≤
      SimpleGraph.bipartiteCoverMemDegree L R v :=
    SimpleGraph.bipartiteCoverDegree_le_bipartiteCoverMemDegree (⊤ : SimpleGraph V) L R v
  exact zpow_le_zpow_right₀ (by norm_num) (neg_le_neg (Nat.cast_le.mpr hdeg))

/-- Exactness of Hansel's bound when the number of vertices is a power of two: for every `k : ℕ`,
`minCoverCapacity (2 ^ k) 1 = 2 ^ k * k`. -/
theorem minCoverCapacity_pow_two_one (k : ℕ) :
    minCoverCapacity (2 ^ k) 1 = 2 ^ k * k := by
  apply le_antisymm
  · have hk : minBinaryCodeLength (2 ^ k) 1 ≤ k := by
      let C : Set (Fin k → ZMod 2) := Set.univ
      have hcard : 2 ^ k ≤ Nat.card C := by
        rw [Nat.card_coe_set_eq, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_pi]
        simp
      have hdist : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → 1 ≤ hammingDist x y := by
        intro x _ y _ hxy
        exact hammingDist_pos.mpr hxy
      simpa using minBinaryCodeLength_le_of_code hcard hdist
    exact (minCoverCapacity_le_mul_minBinaryCodeLength (2 ^ k) 1).trans
      (Nat.mul_le_mul_left (2 ^ k) hk)
  · rw [le_minCoverCapacity_iff]
    intro m H hH
    obtain ⟨x, hcap, hkraft⟩ := exists_memDegree_sum_two_zpow_neg_le_one hH
    have hmul : ∑ v : Fin (2 ^ k), (2 : ℝ) ^ ((k : ℤ) - (x v : ℤ)) ≤ (2 : ℝ) ^ k := by
      have hrew : ∑ v : Fin (2 ^ k), (2 : ℝ) ^ ((k : ℤ) - (x v : ℤ)) =
          (2 : ℝ) ^ k * ∑ v : Fin (2 ^ k), (2 : ℝ) ^ (-(x v : ℤ)) := by
        rw [Finset.mul_sum]
        refine sum_congr rfl fun v _ ↦ ?_
        rw [sub_eq_add_neg, zpow_add₀ (by norm_num), zpow_natCast]
      rw [hrew]
      exact mul_le_of_le_one_right (by positivity) hkraft
    have hsec : ∑ v : Fin (2 ^ k), (1 + ((k : ℝ) - (x v : ℝ)) / 2) ≤
        ∑ v : Fin (2 ^ k), (2 : ℝ) ^ ((k : ℤ) - (x v : ℤ)) := by
      refine Finset.sum_le_sum fun v _ ↦ ?_
      simpa using one_add_div_two_le_two_zpow ((k : ℤ) - (x v : ℤ))
    have hlhs : ∑ v : Fin (2 ^ k), (1 + ((k : ℝ) - (x v : ℝ)) / 2) =
        (2 : ℝ) ^ k + ((2 : ℝ) ^ k * (k : ℝ) - ∑ v : Fin (2 ^ k), (x v : ℝ)) / 2 := by
      have hsplit : ∀ v : Fin (2 ^ k),
          1 + ((k : ℝ) - (x v : ℝ)) / 2 = (1 + (k : ℝ) / 2) - (x v : ℝ) * (1 / 2) :=
        fun _ ↦ by ring
      simp only [hsplit, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, ← Finset.sum_mul]
      ring
    have hreal : (2 : ℝ) ^ k * (k : ℝ) ≤ (coverCapacity H : ℝ) := by
      rw [hcap, Nat.cast_sum]
      linarith [hsec.trans hmul]
    exact_mod_cast hreal

/-! ### 2. Single Parity-Check Upper Bound for Multiplicity `λ = 2` -/

/-- For `2 ≤ n`, the single parity-check code of length `⌈log₂ n⌉ + 1` has at least `n` codewords of
even Hamming weight, witnessing `minBinaryCodeLength n 2 ≤ ⌈log₂ n⌉₊ + 1`. -/
theorem minBinaryCodeLength_two_le_ceil_logb_add_one {n : ℕ} (hn : 2 ≤ n) :
    minBinaryCodeLength n 2 ≤ ⌈Real.logb 2 (n : ℝ)⌉₊ + 1 := by
  let m : ℕ := ⌈Real.logb 2 (n : ℝ)⌉₊
  let k : ℕ := m + 1
  let Csub : TauCeti.LinearCode (ZMod 2) (Fin k) := TauCeti.singleParityCheckCode (ZMod 2) (Fin k)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog_le : Real.logb 2 (n : ℝ) ≤ (m : ℝ) := Nat.le_ceil (Real.logb 2 (n : ℝ))
  have hn_le_pow : n ≤ 2 ^ m := by
    have hrpow : (n : ℝ) ≤ ((2 ^ m : ℕ) : ℝ) := by
      calc
        (n : ℝ) = (2 : ℝ) ^ Real.logb 2 (n : ℝ) :=
          (Real.rpow_logb (by norm_num) (by norm_num) hn_pos).symm
        _ ≤ (2 : ℝ) ^ (m : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hlog_le
        _ = ((2 ^ m : ℕ) : ℝ) := by norm_cast
    exact_mod_cast hrpow
  have hcard : n ≤ Nat.card (Csub : Set (Fin k → ZMod 2)) := by
    have hspc : Nat.card Csub = 2 ^ m := by
      rw [TauCeti.natCard_singleParityCheckCode]
      simp [k]
    exact hn_le_pow.trans_eq hspc.symm
  have heven_code : TauCeti.BinaryCode.IsEven Csub :=
    TauCeti.BinaryCode.isEven_iff_le_singleParityCheckCode.mpr le_rfl
  have hdist : ∀ x ∈ (Csub : Set (Fin k → ZMod 2)), ∀ y ∈ (Csub : Set (Fin k → ZMod 2)),
      x ≠ y → 2 ≤ hammingDist x y := by
    intro x hx y hy hxy
    rw [TauCeti.hammingDist_eq_hammingNorm_sub]
    have hsub_mem : x - y ∈ Csub := Csub.sub_mem hx hy
    have heven : Even (hammingNorm (x - y)) :=
      (TauCeti.BinaryCode.isEven_iff.mp heven_code) (x - y) hsub_mem
    have hpos : 0 < hammingNorm (x - y) := hammingNorm_pos_iff.mpr (sub_ne_zero.mpr hxy)
    rcases heven with ⟨w, hw⟩
    omega
  simpa [k, m] using minBinaryCodeLength_le_of_code hcard hdist

/-- For every `2 ≤ n`, the minimum capacity of a `2`-fold bipartite covering of `K_n^2` satisfies
`cap(n, 2) ≤ n (⌈log₂ n⌉ + 1) < n (log₂ n + 2)`. -/
theorem minCoverCapacity_two_le_mul_ceil_logb_add_one {n : ℕ} (hn : 2 ≤ n) :
    (minCoverCapacity n 2 : ℝ) ≤ (n : ℝ) * ((⌈Real.logb 2 (n : ℝ)⌉ : ℝ) + 1) ∧
      (n : ℝ) * ((⌈Real.logb 2 (n : ℝ)⌉ : ℝ) + 1) < (n : ℝ) * (Real.logb 2 (n : ℝ) + 2) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog_nonneg : 0 ≤ Real.logb 2 (n : ℝ) :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ n))
  have hceil_eq : ((⌈Real.logb 2 (n : ℝ)⌉₊ : ℕ) : ℝ) = (⌈Real.logb 2 (n : ℝ)⌉ : ℝ) := by
    have hle1 : ⌈Real.logb 2 (n : ℝ)⌉ ≤ (⌈Real.logb 2 (n : ℝ)⌉₊ : ℤ) := by
      refine Int.ceil_le.mpr ?_
      rw [Int.cast_natCast]
      exact Nat.le_ceil _
    have hle2 : (⌈Real.logb 2 (n : ℝ)⌉₊ : ℤ) ≤ ⌈Real.logb 2 (n : ℝ)⌉ := by
      obtain ⟨a, ha⟩ := Int.eq_ofNat_of_zero_le (Int.ceil_nonneg hlog_nonneg)
      rw [ha]
      have ha_le : Real.logb 2 (n : ℝ) ≤ (a : ℝ) := by
        simpa [ha] using Int.le_ceil (Real.logb 2 (n : ℝ))
      exact Nat.cast_le.mpr (Nat.ceil_le.mpr ha_le)
    exact_mod_cast le_antisymm hle2 hle1
  constructor
  · have hnat : minCoverCapacity n 2 ≤ n * (⌈Real.logb 2 (n : ℝ)⌉₊ + 1) :=
      (minCoverCapacity_le_mul_minBinaryCodeLength n 2).trans
        (Nat.mul_le_mul_left n (minBinaryCodeLength_two_le_ceil_logb_add_one hn))
    have hreal : (minCoverCapacity n 2 : ℝ) ≤
        (n : ℝ) * (((⌈Real.logb 2 (n : ℝ)⌉₊ : ℕ) : ℝ) + 1) := by
      exact_mod_cast hnat
    rwa [hceil_eq] at hreal
  · refine mul_lt_mul_of_pos_left ?_ hn_pos
    linarith [Int.ceil_lt_add_one (Real.logb 2 (n : ℝ))]

/-! ### 3. Gilbert–Varshamov Upper Bound for `2 ≤ λ ≤ 0.5 log₂ n` and `λ = 1` Counterexample -/

/-- Binary Hamming-ball volume bound `V_2(k, t) = ∑_{i = 0}^t C(k, i) ≤ (e k / t)^t` for all
`1 ≤ t ≤ k`. -/
theorem hammingBallVolume_two_le_exp_mul_div_pow {k t : ℕ} (ht : 1 ≤ t) (htk : t ≤ k) :
    (TauCeti.hammingBallVolume 2 k t : ℝ) ≤ (Real.exp 1 * (k : ℝ) / (t : ℝ)) ^ t := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := by positivity
  have hk_pos : (0 : ℝ) < (k : ℝ) := by
    have h1k : 1 ≤ k := ht.trans htk
    positivity
  set x : ℝ := (t : ℝ) / (k : ℝ)
  have hx_pos : 0 < x := div_pos ht_pos hk_pos
  have hx_le_one : x ≤ 1 := (div_le_one hk_pos).mpr (by exact_mod_cast htk)
  have hvol_eq : (TauCeti.hammingBallVolume 2 k t : ℝ) =
      ∑ j ∈ Finset.range (t + 1), (k.choose j : ℝ) := by
    rw [TauCeti.hammingBallVolume_def]
    norm_num
  have hsum_le : x ^ t * (TauCeti.hammingBallVolume 2 k t : ℝ) ≤ (Real.exp 1) ^ t := by
    rw [hvol_eq, Finset.mul_sum]
    calc
      ∑ j ∈ Finset.range (t + 1), x ^ t * (k.choose j : ℝ)
          ≤ ∑ j ∈ Finset.range (t + 1), (k.choose j : ℝ) * x ^ j := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            have hjt : j ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
            have hpow : x ^ t ≤ x ^ j := pow_le_pow_of_le_one hx_pos.le hx_le_one hjt
            linarith [mul_le_mul_of_nonneg_right hpow (Nat.cast_nonneg (k.choose j))]
      _ ≤ ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * x ^ j := by
            refine Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.range_mono (Nat.succ_le_succ htk)) fun j _ _ ↦ by positivity
      _ = (x + 1) ^ k := by
            rw [add_pow]
            refine sum_congr rfl fun j _ ↦ ?_
            ring
      _ ≤ (Real.exp x) ^ k := pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp x) k
      _ = (Real.exp 1) ^ t := by
            rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
            congr 1
            dsimp [x]
            field_simp [hk_pos.ne']
  have hinv_pos : 0 < ((k : ℝ) / (t : ℝ)) ^ t := by positivity
  have hmul := mul_le_mul_of_nonneg_left hsum_le hinv_pos.le
  have hlhs : ((k : ℝ) / (t : ℝ)) ^ t * (x ^ t * (TauCeti.hammingBallVolume 2 k t : ℝ)) =
      (TauCeti.hammingBallVolume 2 k t : ℝ) := by
    have hx_inv : ((k : ℝ) / (t : ℝ)) * x = 1 := by
      dsimp [x]
      field_simp [ht_pos.ne', hk_pos.ne']
    calc
      ((k : ℝ) / (t : ℝ)) ^ t * (x ^ t * (TauCeti.hammingBallVolume 2 k t : ℝ))
          = (((k : ℝ) / (t : ℝ)) * x) ^ t * (TauCeti.hammingBallVolume 2 k t : ℝ) := by
            rw [mul_pow, mul_assoc]
      _ = (TauCeti.hammingBallVolume 2 k t : ℝ) := by rw [hx_inv, one_pow, one_mul]
  have hrhs : ((k : ℝ) / (t : ℝ)) ^ t * (Real.exp 1) ^ t =
      (Real.exp 1 * (k : ℝ) / (t : ℝ)) ^ t := by
    rw [← mul_pow]
    congr 1
    ring
  linarith

private lemma logb_two_add_four_div_le {u : ℝ} (hu : 2 ≤ u) :
    (Real.logb 2 u + 4) / u ≤ 5 / 2 := by
  have hu_pos : 0 < u := by linarith
  have hln2_gt : 0.6931471803 < Real.log 2 := Real.log_two_gt_d9
  have hln2_pos : 0 < Real.log 2 := by linarith
  have hlog_half : Real.log (u / 2) ≤ u / 2 - 1 :=
    Real.log_le_sub_one_of_pos (by linarith)
  have hlogb_u : Real.logb 2 u ≤ 1 + (u / 2 - 1) / Real.log 2 := by
    have hsplit : Real.log u = Real.log 2 + Real.log (u / 2) := by
      have heq : u = 2 * (u / 2) := by ring
      conv_lhs => rw [heq]
      exact Real.log_mul two_ne_zero (by positivity)
    rw [Real.logb, hsplit, add_div, div_self hln2_pos.ne']
    exact add_le_add_right (div_le_div_of_nonneg_right hlog_half hln2_pos.le) 1
  have hcoef_pos : 0 < 5 - 1 / Real.log 2 := by
    have hinv_lt : 1 / Real.log 2 < 2 := by
      rw [div_lt_iff₀ hln2_pos]
      linarith
    linarith
  have hdiv_u : (5 - 1 / Real.log 2) / u ≤ (5 - 1 / Real.log 2) / 2 :=
    div_le_div_of_nonneg_left hcoef_pos.le (by norm_num) hu
  calc
    (Real.logb 2 u + 4) / u
        ≤ (5 + (u / 2 - 1) / Real.log 2) / u := by
          refine div_le_div_of_nonneg_right ?_ hu_pos.le
          linarith
    _ = (5 - 1 / Real.log 2) / u + 1 / (2 * Real.log 2) := by
          field_simp [hu_pos.ne', hln2_pos.ne']
          ring
    _ ≤ (5 - 1 / Real.log 2) / 2 + 1 / (2 * Real.log 2) := by linarith
    _ = 5 / 2 := by
          field_simp [hln2_pos.ne']
          ring

/-- For all `2 ≤ lam` and `(lam : ℝ) ≤ 0.5 * Real.logb 2 n`, the Gilbert–Varshamov bound yields
`cap(n, lam) ≤ n (log₂ n + (lam - 1) (log₂ (log₂ n / (lam - 1)) + 4))`. -/
theorem minCoverCapacity_le_of_le_half_logb {n lam : ℕ} (hlam : 2 ≤ lam)
    (hle : (lam : ℝ) ≤ 0.5 * Real.logb 2 (n : ℝ)) :
    (minCoverCapacity n lam : ℝ) ≤
      (n : ℝ) * (Real.logb 2 (n : ℝ) + ((lam : ℝ) - 1) *
        (Real.logb 2 (Real.logb 2 (n : ℝ) / ((lam : ℝ) - 1)) + 4)) := by
  set L : ℝ := Real.logb 2 (n : ℝ)
  have hlam_real : (2 : ℝ) ≤ (lam : ℝ) := by exact_mod_cast hlam
  have hL4 : 4 ≤ L := by linarith
  have hn2 : 2 ≤ n := by
    have hL4' : 4 ≤ Real.logb 2 (n : ℝ) := hL4
    rcases n with _ | _ | n
    · simp at hL4'; linarith
    · simp at hL4'; linarith
    · omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  rcases eq_or_lt_of_le hlam with rfl | hlam3
  · obtain ⟨h1, h2⟩ := minCoverCapacity_two_le_mul_ceil_logb_add_one hn2
    have hlogL_nonneg : 0 ≤ Real.logb 2 L := Real.logb_nonneg (by norm_num) (by linarith)
    have hrhs : (n : ℝ) * (L + 2) ≤
        (n : ℝ) * (L + ((2 : ℕ) - 1 : ℝ) * (Real.logb 2 (L / ((2 : ℕ) - 1 : ℝ)) + 4)) := by
      refine mul_le_mul_of_nonneg_left ?_ hn_pos.le
      norm_num
      linarith
    exact (h1.trans h2.le).trans hrhs
  · let t : ℕ := lam - 1
    have ht2 : 2 ≤ t := by omega
    have ht1 : 1 ≤ t := by omega
    have ht_eq : ((t : ℕ) : ℝ) = (lam : ℝ) - 1 := by
      dsimp [t]
      rw [Nat.cast_sub (by omega : 1 ≤ lam), Nat.cast_one]
    have ht_pos : (0 : ℝ) < (t : ℝ) := by positivity
    have hL_ge : 2 * ((t : ℝ) + 1) ≤ L := by linarith [ht_eq]
    set u : ℝ := L / (t : ℝ)
    have hu2 : 2 ≤ u := by
      rw [le_div_iff₀ ht_pos]
      linarith
    have hu_pos : 0 < u := by linarith
    have hlog_u_nonneg : 0 ≤ Real.logb 2 u := Real.logb_nonneg (by norm_num) (by linarith)
    set B : ℝ := L + (t : ℝ) * (Real.logb 2 u + 4)
    have hB_ge : 6 * (t : ℝ) + 2 ≤ B := by
      have hmul : 4 * (t : ℝ) ≤ (t : ℝ) * (Real.logb 2 u + 4) := by
        nlinarith
      linarith
    let k : ℕ := ⌊B⌋₊
    have hk_le_B : (k : ℝ) ≤ B := Nat.floor_le (by linarith)
    have hB_sub_lt_k : B - 1 < (k : ℝ) := Nat.sub_one_lt_floor B
    have htk : t ≤ k := by
      have htk_real : (t : ℝ) < (k : ℝ) := by linarith
      exact_mod_cast htk_real.le
    obtain ⟨C, -, hsep, -, hgilb⟩ :=
      TauCeti.exists_code_gilbert_bound (ι := Fin k) (α := ZMod 2) (d := lam) (by omega)
    have hgilb' : 2 ^ k ≤ Nat.card C * TauCeti.hammingBallVolume 2 k t := by
      simpa [t] using hgilb
    have hkt_le : (k : ℝ) / (t : ℝ) ≤ (7 / 2) * u := by
      have hkB_div : (k : ℝ) / (t : ℝ) ≤ u * (1 + (Real.logb 2 u + 4) / u) := by
        have hB_div : B / (t : ℝ) = u * (1 + (Real.logb 2 u + 4) / u) := by
          dsimp [B, u]
          field_simp [ht_pos.ne', hu_pos.ne']
        exact (div_le_div_of_nonneg_right hk_le_B ht_pos.le).trans_eq hB_div
      have hfrac : 1 + (Real.logb 2 u + 4) / u ≤ 7 / 2 := by
        linarith [logb_two_add_four_div_le hu2]
      exact hkB_div.trans (by nlinarith)
    have hexp_le : 7 / 2 * Real.exp 1 ≤ (2 : ℝ) ^ ((7 : ℝ) / 2) := by
      have hsq : (7 / 2 * Real.exp 1) ^ 2 < ((2 : ℝ) ^ ((7 : ℝ) / 2)) ^ 2 := by
        rw [← Real.rpow_mul_natCast (by norm_num)]
        norm_num
        nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
      exact (lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq).le
    have hbase_le : Real.exp 1 * (k : ℝ) / (t : ℝ) ≤ (2 : ℝ) ^ (Real.logb 2 u + 7 / 2) := by
      have hu_rpow : u = (2 : ℝ) ^ Real.logb 2 u :=
        (Real.rpow_logb (by norm_num) (by norm_num) hu_pos).symm
      calc
        Real.exp 1 * (k : ℝ) / (t : ℝ)
            = Real.exp 1 * ((k : ℝ) / (t : ℝ)) := by ring
        _ ≤ Real.exp 1 * ((7 / 2) * u) :=
            mul_le_mul_of_nonneg_left hkt_le (Real.exp_pos 1).le
        _ = (7 / 2 * Real.exp 1) * u := by ring
        _ ≤ (2 : ℝ) ^ ((7 : ℝ) / 2) * (2 : ℝ) ^ Real.logb 2 u := by
            rw [← hu_rpow]
            exact mul_le_mul_of_nonneg_right hexp_le hu_pos.le
        _ = (2 : ℝ) ^ (Real.logb 2 u + 7 / 2) := by
            rw [← Real.rpow_add (by norm_num), add_comm]
    have hpow_le : (n : ℝ) * (Real.exp 1 * (k : ℝ) / (t : ℝ)) ^ t ≤ (2 : ℝ) ^ k := by
      have hn_rpow : (n : ℝ) = (2 : ℝ) ^ L :=
        (Real.rpow_logb (by norm_num) (by norm_num) hn_pos).symm
      have ht_real2 : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht2
      have hexp_bound : L + (t : ℝ) * (Real.logb 2 u + 7 / 2) ≤ (k : ℝ) := by
        have hB_rel : L + (t : ℝ) * (Real.logb 2 u + 7 / 2) = B - (t : ℝ) / 2 := by
          dsimp [B]
          ring
        linarith
      calc
        (n : ℝ) * (Real.exp 1 * (k : ℝ) / (t : ℝ)) ^ t
            ≤ (2 : ℝ) ^ L * ((2 : ℝ) ^ (Real.logb 2 u + 7 / 2)) ^ t := by
              rw [← hn_rpow]
              exact mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (by positivity) hbase_le t) hn_pos.le
        _ = (2 : ℝ) ^ (L + (t : ℝ) * (Real.logb 2 u + 7 / 2)) := by
              rw [← Real.rpow_mul_natCast (by norm_num), ← Real.rpow_add (by norm_num),
                mul_comm (Real.logb 2 u + 7 / 2) (t : ℝ)]
        _ ≤ (2 : ℝ) ^ (k : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_bound
        _ = (2 : ℝ) ^ k := Real.rpow_natCast 2 k
    have hn_le_card : n ≤ Nat.card C := by
      have hvol_le := hammingBallVolume_two_le_exp_mul_div_pow ht1 htk
      have hgilb_real : (2 : ℝ) ^ k ≤
          (Nat.card C : ℝ) * (Real.exp 1 * (k : ℝ) / (t : ℝ)) ^ t := by
        have h1 : (2 : ℝ) ^ k ≤
            (Nat.card C : ℝ) * (TauCeti.hammingBallVolume 2 k t : ℝ) := by
          exact_mod_cast hgilb'
        exact h1.trans (mul_le_mul_of_nonneg_left hvol_le (Nat.cast_nonneg _))
      have hk_pos : (0 : ℝ) < (k : ℝ) := by
        have h1k : 1 ≤ k := ht1.trans htk
        positivity
      have hfac_pos : 0 < (Real.exp 1 * (k : ℝ) / (t : ℝ)) ^ t := by positivity
      have hn_real : (n : ℝ) ≤ (Nat.card C : ℝ) :=
        le_of_mul_le_mul_right (hpow_le.trans hgilb_real) hfac_pos
      exact_mod_cast hn_real
    have hk_code : minBinaryCodeLength n lam ≤ k := by
      simpa using minBinaryCodeLength_le_of_code hn_le_card hsep
    have hcap_nat : minCoverCapacity n lam ≤ n * k :=
      (minCoverCapacity_le_mul_minBinaryCodeLength n lam).trans (Nat.mul_le_mul_left n hk_code)
    have hcap_real : (minCoverCapacity n lam : ℝ) ≤ (n : ℝ) * (k : ℝ) := by
      exact_mod_cast hcap_nat
    have hB_eq : B = L + ((lam : ℝ) - 1) * (Real.logb 2 (L / ((lam : ℝ) - 1)) + 4) := by
      dsimp [B, u]
      rw [ht_eq]
    exact hcap_real.trans ((mul_le_mul_of_nonneg_left hk_le_B hn_pos.le).trans_eq (by rw [hB_eq]))

private def fiveCoverLeft : Fin 4 → Finset (Fin 5)
  | 0 => {0, 1}
  | 1 => {0}
  | 2 => {2}
  | 3 => {3}

private def fiveCoverRight : Fin 4 → Finset (Fin 5)
  | 0 => {2, 3, 4}
  | 1 => {1}
  | 2 => {3, 4}
  | 3 => {4}

/-- Exact minimum capacity `cap(5, 1) = 12` of a bipartite covering of `K_5`. -/
theorem minCoverCapacity_five_one : minCoverCapacity 5 1 = 12 := by
  apply le_antisymm
  · have hdisj : ∀ i : Fin 4, Disjoint (fiveCoverLeft i : Set (Fin 5))
        (fiveCoverRight i : Set (Fin 5)) := by
      intro i
      rw [Finset.disjoint_coe]
      fin_cases i <;> decide
    let H : Fin 4 → (⊤ : SimpleGraph (Fin 5)).Subgraph :=
      fun i ↦ completeBipartiteSubgraph (fiveCoverLeft i) (fiveCoverRight i) (hdisj i)
    have hcov : IsCompleteMultigraphBipartiteCover (Fin 5) 1 H := by
      rw [isCompleteMultigraphBipartiteCover_one_iff, isBipartiteSubgraphCover_iff]
      refine ⟨fun i ↦ isBipartite_coe_completeBipartiteSubgraph _ _ (hdisj i),
        fun u v huv ↦ ?_⟩
      rw [SimpleGraph.top_adj] at huv
      have hex_all : ∀ a b : Fin 5, a ≠ b →
          ∃ i : Fin 4, (a ∈ fiveCoverLeft i ∧ b ∈ fiveCoverRight i) ∨
            (b ∈ fiveCoverLeft i ∧ a ∈ fiveCoverRight i) := by
        decide
      obtain ⟨i, hi⟩ := hex_all u v huv
      exact ⟨i, by simpa [H] using hi⟩
    have hcap : coverCapacity H = 12 := by
      rw [coverCapacity_def]
      have hcard : ∀ i : Fin 4, (H i).verts.ncard = #(fiveCoverLeft i ∪ fiveCoverRight i) := by
        intro i
        dsimp only [H]
        rw [completeBipartiteSubgraph_verts, ← Finset.coe_union, Set.ncard_coe_finset]
      simp_rw [hcard]
      decide
    exact (minCoverCapacity_le_coverCapacity (Fintype.card_fin 5) hcov).trans_eq hcap
  · rw [le_minCoverCapacity_iff]
    intro m H hH
    obtain ⟨x, hcap, hkraft⟩ := exists_memDegree_sum_two_zpow_neg_le_one hH
    have hmul : ∑ v : Fin 5, (2 : ℝ) ^ ((2 : ℤ) - (x v : ℤ)) ≤ 4 := by
      have hrew : ∑ v : Fin 5, (2 : ℝ) ^ ((2 : ℤ) - (x v : ℤ)) =
          4 * ∑ v : Fin 5, (2 : ℝ) ^ (-(x v : ℤ)) := by
        rw [Finset.mul_sum]
        refine sum_congr rfl fun v _ ↦ ?_
        rw [sub_eq_add_neg, zpow_add₀ (by norm_num)]
        norm_num
      rw [hrew]
      linarith
    have hsec : ∑ v : Fin 5, (1 + (2 - (x v : ℝ)) / 2) ≤
        ∑ v : Fin 5, (2 : ℝ) ^ ((2 : ℤ) - (x v : ℤ)) := by
      refine Finset.sum_le_sum fun v _ ↦ ?_
      simpa using one_add_div_two_le_two_zpow ((2 : ℤ) - (x v : ℤ))
    have hlhs : ∑ v : Fin 5, (1 + (2 - (x v : ℝ)) / 2) =
        10 - (∑ v : Fin 5, (x v : ℝ)) / 2 := by
      have hsplit : ∀ v : Fin 5, 1 + (2 - (x v : ℝ)) / 2 = 2 - (x v : ℝ) * (1 / 2) :=
        fun _ ↦ by ring
      simp only [hsplit, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_mul]
      ring
    have hreal : (12 : ℝ) ≤ (coverCapacity H : ℝ) := by
      rw [hcap, Nat.cast_sum]
      linarith [hsec.trans hmul]
    exact_mod_cast hreal

/-- Counterexample at `n = 5, lam = 1` showing that `minCoverCapacity_le_of_le_half_logb` cannot
omit `2 ≤ lam`: the hypothesis `1 ≤ 0.5 * log₂ 5` holds, while `cap(5, 1) = 12 > 5 log₂ 5`. -/
theorem not_minCoverCapacity_five_one_le_five_mul_logb_five :
    (1 : ℝ) ≤ 0.5 * Real.logb 2 (5 : ℝ) ∧
      ¬ ((minCoverCapacity 5 1 : ℝ) ≤ 5 * Real.logb 2 (5 : ℝ)) := by
  have hln2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  constructor
  · have hlog45 : 2 * Real.log 2 ≤ Real.log 5 := by
      have h4 : (2 : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ (2 : ℕ)) := by
        rw [Real.log_pow]
        norm_num
      rw [h4]
      exact Real.log_le_log (by norm_num) (by norm_num)
    have hlogb : 2 ≤ Real.logb 2 (5 : ℝ) := by
      rw [Real.logb, le_div_iff₀ hln2_pos]
      exact hlog45
    linarith
  · rw [minCoverCapacity_five_one]
    push Not
    have hpow_lt : 5 * Real.log 5 < 12 * Real.log 2 := by
      have h5 : (5 : ℝ) * Real.log 5 = Real.log ((5 : ℝ) ^ (5 : ℕ)) := by
        rw [Real.log_pow]
        norm_num
      have h2 : (12 : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ (12 : ℕ)) := by
        rw [Real.log_pow]
        norm_num
      rw [h5, h2]
      exact Real.log_lt_log (by norm_num) (by norm_num)
    rw [Real.logb]
    have hdiv : 5 * (Real.log 5 / Real.log 2) < 12 := by
      rw [mul_div_assoc', div_lt_iff₀ hln2_pos]
      exact hpow_lt
    exact_mod_cast hdiv

end Papers.arxiv_2307_16784
