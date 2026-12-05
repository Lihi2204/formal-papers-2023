module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John S. Caughman, Ari J. Herman, Taiyo S.
   Terada, "The girth, odd girth, distance function, and diameter of generalized Johnson
   graphs", arXiv:2304.02864, https://arxiv.org/abs/2304.02864, DOI:
   https://doi.org/10.1016/j.disc.2017.08.022. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Papers.arxiv_2304_02864.Distance

/-!
# Diameter of Generalized Johnson Graphs

This module establishes the extended diameter (`SimpleGraph.ediam`) and natural-number diameter
(`SimpleGraph.diam`) of generalized Johnson graphs `SimpleGraph.generalizedJohnsonGraph V k i`
under the global parameter assumptions `i < k`, `2 * k ≤ Fintype.card V`, and
`¬ (Fintype.card V = 2 * k ∧ i = 0)`, letting `Δ = Fintype.card V - 2 * k + 2 * i`. Since
`Papers.arxiv_2304_02864.connected_generalizedJohnsonGraph` holds throughout this parameter
regime, the extended diameter is finite and `SimpleGraph.diam` agrees with `SimpleGraph.ediam`
without falling back to the disconnected default `0`.

1. **Classical Johnson case (`k = i + 1`)**: `(generalizedJohnsonGraph V k i).ediam = k` and
   `(generalizedJohnsonGraph V k i).diam = k`.
2. **Large-overlap maximization (`i + 1 < k`)**: both `IsGreatest` over `Set.Icc (i + 1) k` and
   `Finset.sup'` over `Finset.Icc (i + 1) k` of
   `min (2 * ((k - x) ⌈/⌉ Δ)) (2 * ((x - i) ⌈/⌉ Δ) + 1)` equal `(k - i - 1) ⌈/⌉ Δ + 1`.
3. **Kneser specialization (`i = 0`)**: for `0 < k`, `2 * k ≤ Fintype.card V`, and
   `Fintype.card V ≠ 2 * k`, both `generalizedJohnsonGraph V k 0` and `kneserGraph V k` have
   diameter `(k - 1) ⌈/⌉ (Fintype.card V - 2 * k) + 1`.
4. **General diameter formula**: the unified three-branch formula for `ediam` and `diam` of
   `generalizedJohnsonGraph V k i` across all parameters satisfying the global assumptions.

## Main declarations

- `Papers.arxiv_2304_02864.ediam_generalizedJohnsonGraph_of_succ`
- `Papers.arxiv_2304_02864.diam_generalizedJohnsonGraph_of_succ`
- `Papers.arxiv_2304_02864.isGreatest_maxDistExpr_generalizedJohnsonGraph`
- `Papers.arxiv_2304_02864.sup'_Icc_maxDistExpr_generalizedJohnsonGraph`
- `Papers.arxiv_2304_02864.ediam_generalizedJohnsonGraph_zero`
- `Papers.arxiv_2304_02864.diam_generalizedJohnsonGraph_zero`
- `Papers.arxiv_2304_02864.ediam_kneserGraph`
- `Papers.arxiv_2304_02864.diam_kneserGraph`
- `Papers.arxiv_2304_02864.ediam_generalizedJohnsonGraph`
- `Papers.arxiv_2304_02864.diam_generalizedJohnsonGraph`

## Source correspondence

Corresponds to `arXiv:2304.02864` (*The girth, odd girth, distance function, and diameter of
generalized Johnson graphs* by J. S. Caughman, A. J. Herman, and T. S. Terada),
`main.tex` (lines 388–473):
- Corollary `\label{johnson}` (lines 394–401):
  `Papers.arxiv_2304_02864.ediam_generalizedJohnsonGraph_of_succ`,
  `Papers.arxiv_2304_02864.diam_generalizedJohnsonGraph_of_succ`.
- Lemma `\label{max-lem}` (lines 407–427):
  `Papers.arxiv_2304_02864.isGreatest_maxDistExpr_generalizedJohnsonGraph`,
  `Papers.arxiv_2304_02864.sup'_Icc_maxDistExpr_generalizedJohnsonGraph`.
- Corollary `\label{kneser}` (lines 433–441):
  `Papers.arxiv_2304_02864.ediam_generalizedJohnsonGraph_zero`,
  `Papers.arxiv_2304_02864.diam_generalizedJohnsonGraph_zero`,
  `Papers.arxiv_2304_02864.ediam_kneserGraph`,
  `Papers.arxiv_2304_02864.diam_kneserGraph`.
- General diameter theorem (lines 447–472):
  `Papers.arxiv_2304_02864.ediam_generalizedJohnsonGraph`,
  `Papers.arxiv_2304_02864.diam_generalizedJohnsonGraph`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2304_02864

open SimpleGraph Finset

section Helpers

private lemma ceilDiv_mono_left {a b d : ℕ} (h : a ≤ b) : a ⌈/⌉ d ≤ b ⌈/⌉ d := by
  rw [Nat.ceilDiv_eq_add_pred_div, Nat.ceilDiv_eq_add_pred_div]
  exact Nat.div_le_div_right (by omega)

private lemma ceilDiv_eq_add_one {q r d : ℕ} (hr1 : 1 ≤ r) (hrd : r ≤ d) :
    (q * d + r) ⌈/⌉ d = q + 1 := by
  have hd : 0 < d := by omega
  refine le_antisymm ?_ ?_
  · rw [ceilDiv_le_iff_le_mul hd, Nat.mul_add, Nat.mul_one, Nat.mul_comm d q]
    omega
  · by_contra hlt
    have hle : (q * d + r) ⌈/⌉ d ≤ q := by omega
    rw [ceilDiv_le_iff_le_mul hd, Nat.mul_comm] at hle
    omega

private lemma one_le_ceilDiv {m d : ℕ} (hm : 0 < m) (hd : 0 < d) : 1 ≤ m ⌈/⌉ d := by
  by_contra h
  have h0 : m ⌈/⌉ d ≤ 0 := by omega
  rw [ceilDiv_le_iff_le_mul hd, mul_zero] at h0
  omega

private lemma two_le_ceilDiv {m d : ℕ} (hdm : d < m) (hd : 0 < d) : 2 ≤ m ⌈/⌉ d := by
  by_contra h
  have h1 : m ⌈/⌉ d ≤ 1 := by omega
  rw [ceilDiv_le_iff_le_mul hd, mul_one] at h1
  omega

private lemma exists_pair_card_inter_eq {V : Type*} [Fintype V] [DecidableEq V] {k x : ℕ}
    (hxk : x ≤ k) (h2k : 2 * k ≤ Fintype.card V) :
    ∃ A B : {s : Finset V // s.card = k}, (A.1 ∩ B.1).card = x := by
  obtain ⟨A⟩ := gjVertices_nonempty (V := V) h2k
  obtain ⟨B, hAB⟩ := exists_finset_card_inter_eq hxk (by omega) A
  exact ⟨A, B, hAB⟩

private lemma diam_eq_of_ediam_eq {V : Type*} [Fintype V] [DecidableEq V] {k i : ℕ}
    (hik : i < k) (h2k : 2 * k ≤ Fintype.card V)
    (hne : ¬ (Fintype.card V = 2 * k ∧ i = 0)) {d : ℕ}
    (hediam : (generalizedJohnsonGraph V k i).ediam = (d : ℕ∞)) :
    (generalizedJohnsonGraph V k i).diam = d := by
  have : Nonempty {s : Finset V // s.card = k} := gjVertices_nonempty h2k
  have hne_top : (generalizedJohnsonGraph V k i).ediam ≠ ⊤ :=
    connected_iff_ediam_ne_top.mp (connected_generalizedJohnsonGraph hik h2k hne)
  have hcast : ((generalizedJohnsonGraph V k i).diam : ℕ∞) = (d : ℕ∞) :=
    (natCast_diam_eq_ediam_iff.mpr hne_top).trans hediam
  exact ENat.natCast_inj.mp hcast

end Helpers

/-! ### 1. Classical Johnson Case (`k = i + 1`) -/

section JohnsonDiameter

variable {V : Type*} [Fintype V] [DecidableEq V] {k i : ℕ}

/-- Extended diameter of the classical Johnson graph `generalizedJohnsonGraph V k i` when
`k = i + 1`, under `i < k`, `2 * k ≤ Fintype.card V`, and
`¬ (Fintype.card V = 2 * k ∧ i = 0)`. -/
theorem ediam_generalizedJohnsonGraph_of_succ (hik : i < k) (h2k : 2 * k ≤ Fintype.card V)
    (hne : ¬ (Fintype.card V = 2 * k ∧ i = 0)) (hki : k = i + 1) :
    (generalizedJohnsonGraph V k i).ediam = (k : ℕ∞) := by
  refine le_antisymm (ediam_le_of_edist_le fun A B ↦ ?_) ?_
  · rw [edist_generalizedJohnsonGraph hik h2k hne A B]
    have hx_le : (A.1 ∩ B.1).card ≤ k :=
      (Finset.card_le_card Finset.inter_subset_left).trans_eq A.2
    split_ifs with h1 h2
    · exfalso; omega
    · rw [show k - i = 1 by omega, ceilDiv_one]
      exact_mod_cast Nat.sub_le k _
    · rcases eq_or_lt_of_le (not_lt.mp h2) with heq | hlt
      · have h0 : (A.1 ∩ B.1).card - i = 0 := by omega
        rw [h0, zero_ceilDiv]
        exact_mod_cast (min_le_right _ _).trans (by omega : 2 * 0 + 1 ≤ k)
      · have h0 : k - (A.1 ∩ B.1).card = 0 := by omega
        rw [h0, zero_ceilDiv]
        exact_mod_cast (min_le_left _ _).trans (by omega : 2 * 0 ≤ k)
  · obtain ⟨A, B, hAB⟩ := exists_pair_card_inter_eq (V := V) (Nat.zero_le k) h2k
    have hed : (generalizedJohnsonGraph V k i).edist A B = (k : ℕ∞) := by
      rw [edist_generalizedJohnsonGraph hik h2k hne A B, hAB]
      split_ifs with h1 h2
      · exfalso; omega
      · rw [show k - i = 1 by omega, show k - 0 = k by omega, ceilDiv_one]
      · have h0 : 0 - i = 0 := by omega
        have hk1 : k = 1 := by omega
        have hΔ : 0 < Fintype.card V - 2 * k + 2 * i := gjParamDelta_pos h2k hne
        have h1le : 1 ≤ (k - 0) ⌈/⌉ (Fintype.card V - 2 * k + 2 * i) :=
          one_le_ceilDiv (by omega) hΔ
        rw [h0, zero_ceilDiv]
        congr 1
        omega
    exact hed ▸ edist_le_ediam

/-- Graph diameter of the classical Johnson graph `generalizedJohnsonGraph V k i` when
`k = i + 1`, under `i < k`, `2 * k ≤ Fintype.card V`, and
`¬ (Fintype.card V = 2 * k ∧ i = 0)`. -/
theorem diam_generalizedJohnsonGraph_of_succ (hik : i < k) (h2k : 2 * k ≤ Fintype.card V)
    (hne : ¬ (Fintype.card V = 2 * k ∧ i = 0)) (hki : k = i + 1) :
    (generalizedJohnsonGraph V k i).diam = k :=
  diam_eq_of_ediam_eq hik h2k hne (ediam_generalizedJohnsonGraph_of_succ hik h2k hne hki)

end JohnsonDiameter

/-! ### 2. Large-Overlap Maximization (`i + 1 < k`) -/

section MaxDistExpr

variable {V : Type*} [Fintype V] {k i : ℕ}

/-- When `i + 1 < k`, `2 * k ≤ Fintype.card V`, and `¬ (Fintype.card V = 2 * k ∧ i = 0)`, the
large-overlap distance expression attains its maximum value `(k - i - 1) ⌈/⌉ Δ + 1` over
`Set.Icc (i + 1) k`, where `Δ = Fintype.card V - 2 * k + 2 * i`. -/
theorem isGreatest_maxDistExpr_generalizedJohnsonGraph (hi1k : i + 1 < k)
    (h2k : 2 * k ≤ Fintype.card V) (hne : ¬ (Fintype.card V = 2 * k ∧ i = 0)) :
    IsGreatest ((fun x ↦
      min (2 * ((k - x) ⌈/⌉ (Fintype.card V - 2 * k + 2 * i)))
        (2 * ((x - i) ⌈/⌉ (Fintype.card V - 2 * k + 2 * i)) + 1)) '' Set.Icc (i + 1) k)
      ((k - i - 1) ⌈/⌉ (Fintype.card V - 2 * k + 2 * i) + 1) := by
  set Δ := Fintype.card V - 2 * k + 2 * i
  have hΔ : 0 < Δ := gjParamDelta_pos h2k hne
  set t := (k - i - 2) / Δ
  set q := t / 2
  set ε := t % 2
  set m := k - i - 1 - t * Δ
  have ht_eq : 2 * q + ε = t := Nat.div_add_mod t 2
  have hε : ε = 0 ∨ ε = 1 := by omega
  have hdiv : t * Δ + (k - i - 2) % Δ = k - i - 2 := by
    rw [Nat.mul_comm]
    exact Nat.div_add_mod _ _
  have hrem : (k - i - 2) % Δ < Δ := Nat.mod_lt _ hΔ
  have hm1 : 1 ≤ m := by omega
  have hmΔ : m ≤ Δ := by omega
  have h2qΔ : (2 * q + ε) * Δ = q * Δ + q * Δ + ε * Δ := by
    rw [Nat.add_mul, Nat.two_mul, Nat.add_mul]
  have hk_eq : k = i + 1 + (q * Δ + q * Δ + ε * Δ + m) := by
    rw [← h2qΔ, ht_eq]
    omega
  have htarget : (k - i - 1) ⌈/⌉ Δ + 1 = 2 * q + ε + 2 := by
    have hsub : k - i - 1 = t * Δ + m := by omega
    rw [hsub, ceilDiv_eq_add_one hm1 hmΔ, ← ht_eq]
  rw [htarget]
  refine ⟨⟨q * Δ + i + 1 + ε * (m - 1), ?_, ?_⟩, ?_⟩
  · simp only [Set.mem_Icc]
    rcases hε with hε0 | hε1
    · rw [hε0, zero_mul, add_zero]
      rw [hε0, zero_mul, add_zero] at hk_eq
      constructor <;> omega
    · rw [hε1, one_mul]
      rw [hε1, one_mul] at hk_eq
      constructor <;> omega
  · dsimp only
    rcases hε with hε0 | hε1
    · rw [hε0, zero_mul, add_zero] at hk_eq ⊢
      have hkx : k - (q * Δ + i + 1) = q * Δ + m := by omega
      have hxi : q * Δ + i + 1 - i = q * Δ + 1 := by omega
      rw [hkx, hxi, ceilDiv_eq_add_one hm1 hmΔ, ceilDiv_eq_add_one (by omega) hΔ]
      omega
    · rw [hε1, one_mul] at hk_eq ⊢
      have hkx : k - (q * Δ + i + 1 + (m - 1)) = (q + 1) * Δ + 1 := by
        rw [Nat.add_mul, Nat.one_mul]
        omega
      have hxi : q * Δ + i + 1 + (m - 1) - i = q * Δ + m := by omega
      rw [hkx, hxi, ceilDiv_eq_add_one (by omega) hΔ, ceilDiv_eq_add_one hm1 hmΔ]
      omega
  · rintro _ ⟨x, hx, rfl⟩
    simp only [Set.mem_Icc] at hx
    by_cases hx0 : x ≤ (q + ε) * Δ + i
    · have hle : (x - i) ⌈/⌉ Δ ≤ q + ε := by
        rw [ceilDiv_le_iff_le_mul hΔ, Nat.mul_comm]
        omega
      exact (min_le_right _ _).trans (by omega)
    · have hqεΔ : (q + ε) * Δ = q * Δ + ε * Δ := Nat.add_mul q ε Δ
      have hle : (k - x) ⌈/⌉ Δ ≤ q + 1 := by
        rw [ceilDiv_le_iff_le_mul hΔ, Nat.mul_comm, Nat.add_mul, Nat.one_mul]
        omega
      exact (min_le_left _ _).trans (by omega)

/-- `Finset.sup'` form of the large-overlap maximization lemma on `Finset.Icc (i + 1) k` when
`i + 1 < k`, `2 * k ≤ Fintype.card V`, and `¬ (Fintype.card V = 2 * k ∧ i = 0)`. -/
theorem sup'_Icc_maxDistExpr_generalizedJohnsonGraph (hi1k : i + 1 < k)
    (h2k : 2 * k ≤ Fintype.card V) (hne : ¬ (Fintype.card V = 2 * k ∧ i = 0)) :
    (Finset.Icc (i + 1) k).sup' (Finset.nonempty_Icc.mpr (by omega)) (fun x ↦
      min (2 * ((k - x) ⌈/⌉ (Fintype.card V - 2 * k + 2 * i)))
        (2 * ((x - i) ⌈/⌉ (Fintype.card V - 2 * k + 2 * i)) + 1)) =
      (k - i - 1) ⌈/⌉ (Fintype.card V - 2 * k + 2 * i) + 1 := by
  have hG := isGreatest_maxDistExpr_generalizedJohnsonGraph (V := V) hi1k h2k hne
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le _ _ fun x hx ↦ ?_
    exact hG.2 ⟨x, Finset.mem_Icc.mp hx, rfl⟩
  · obtain ⟨x, hx, hfx⟩ := hG.1
    exact hfx ▸ Finset.le_sup' (fun x ↦
      min (2 * ((k - x) ⌈/⌉ (Fintype.card V - 2 * k + 2 * i)))
        (2 * ((x - i) ⌈/⌉ (Fintype.card V - 2 * k + 2 * i)) + 1)) (Finset.mem_Icc.mpr hx)

end MaxDistExpr

/-! ### 3. Kneser Specialization (`i = 0`) -/

section KneserDiameter

private lemma edist_generalizedJohnsonGraph_le_of_i_le {V : Type*} [Fintype V] [DecidableEq V]
    {k i : ℕ} (hi1k : i + 1 < k) (h2k : 2 * k ≤ Fintype.card V)
    (hne : ¬ (Fintype.card V = 2 * k ∧ i = 0)) {A B : {s : Finset V // s.card = k}}
    (hle : i ≤ (A.1 ∩ B.1).card) :
    (generalizedJohnsonGraph V k i).edist A B ≤
      (((k - i - 1) ⌈/⌉ (Fintype.card V - 2 * k + 2 * i) + 1 : ℕ) : ℕ∞) := by
  have hik : i < k := by omega
  rcases eq_or_lt_of_le hle with heq | hlt
  · have hadj : (generalizedJohnsonGraph V k i).Adj A B :=
      (generalizedJohnsonGraph_adj_iff_of_ne (by omega : k ≠ i) A B).mpr heq.symm
    rw [edist_eq_one_iff_adj.mpr hadj]
    exact_mod_cast (by omega : 1 ≤ (k - i - 1) ⌈/⌉ (Fintype.card V - 2 * k + 2 * i) + 1)
  · have hx_le : (A.1 ∩ B.1).card ≤ k :=
      (Finset.card_le_card Finset.inter_subset_left).trans_eq A.2
    have hmem : (A.1 ∩ B.1).card ∈ Set.Icc (i + 1) k := ⟨hlt, hx_le⟩
    have hmax := (isGreatest_maxDistExpr_generalizedJohnsonGraph (V := V) hi1k h2k hne).2
      ⟨_, hmem, rfl⟩
    rw [edist_generalizedJohnsonGraph_of_lt_inter hik h2k hne hlt]
    exact Nat.cast_le.mpr hmax

private lemma exists_edist_eq_maxDistExpr {V : Type*} [Fintype V] [DecidableEq V]
    {k i : ℕ} (hi1k : i + 1 < k) (h2k : 2 * k ≤ Fintype.card V)
    (hne : ¬ (Fintype.card V = 2 * k ∧ i = 0)) :
    ∃ A B : {s : Finset V // s.card = k},
      (generalizedJohnsonGraph V k i).edist A B =
        (((k - i - 1) ⌈/⌉ (Fintype.card V - 2 * k + 2 * i) + 1 : ℕ) : ℕ∞) := by
  obtain ⟨x, hx, hfx⟩ := (isGreatest_maxDistExpr_generalizedJohnsonGraph (V := V) hi1k h2k hne).1
  simp only [Set.mem_Icc] at hx
  obtain ⟨A, B, hAB⟩ := exists_pair_card_inter_eq (V := V) hx.2 h2k
  refine ⟨A, B, ?_⟩
  rw [edist_generalizedJohnsonGraph_of_lt_inter (by omega) h2k hne
      (by omega : i < (A.1 ∩ B.1).card), hAB]
  exact congrArg Nat.cast hfx

/-- Extended diameter of `generalizedJohnsonGraph V k 0` for `0 < k`, `2 * k ≤ Fintype.card V`,
and `Fintype.card V ≠ 2 * k`. -/
theorem ediam_generalizedJohnsonGraph_zero {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    (hk : 0 < k) (h2k : 2 * k ≤ Fintype.card V) (hne : Fintype.card V ≠ 2 * k) :
    (generalizedJohnsonGraph V k 0).ediam =
      (((k - 1) ⌈/⌉ (Fintype.card V - 2 * k) + 1 : ℕ) : ℕ∞) := by
  have hne' : ¬ (Fintype.card V = 2 * k ∧ 0 = 0) := fun h ↦ hne h.1
  by_cases hk1 : k = 1
  · subst hk1
    rw [ediam_generalizedJohnsonGraph_of_succ hk h2k hne' rfl]
    simp
  · have hi1k : 0 + 1 < k := by omega
    have hΔ : Fintype.card V - 2 * k + 2 * 0 = Fintype.card V - 2 * k := by omega
    have hk1' : k - 0 - 1 = k - 1 := by omega
    refine le_antisymm (ediam_le_of_edist_le fun A B ↦ ?_) ?_
    · have hle := edist_generalizedJohnsonGraph_le_of_i_le (V := V) hi1k h2k hne'
        (Nat.zero_le (A.1 ∩ B.1).card)
      simpa only [hΔ, hk1'] using hle
    · obtain ⟨A, B, hAB⟩ := exists_edist_eq_maxDistExpr (V := V) hi1k h2k hne'
      simp only [hΔ, hk1'] at hAB
      exact hAB ▸ edist_le_ediam

/-- Graph diameter of `generalizedJohnsonGraph V k 0` for `0 < k`, `2 * k ≤ Fintype.card V`,
and `Fintype.card V ≠ 2 * k`. -/
theorem diam_generalizedJohnsonGraph_zero {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    (hk : 0 < k) (h2k : 2 * k ≤ Fintype.card V) (hne : Fintype.card V ≠ 2 * k) :
    (generalizedJohnsonGraph V k 0).diam = (k - 1) ⌈/⌉ (Fintype.card V - 2 * k) + 1 :=
  diam_eq_of_ediam_eq hk h2k (fun h ↦ hne h.1)
    (ediam_generalizedJohnsonGraph_zero hk h2k hne)

/-- Extended diameter of the Kneser graph `kneserGraph V k` for `0 < k`,
`2 * k ≤ Fintype.card V`, and `Fintype.card V ≠ 2 * k`. -/
theorem ediam_kneserGraph {V : Type*} [Fintype V] {k : ℕ}
    (hk : 0 < k) (h2k : 2 * k ≤ Fintype.card V) (hne : Fintype.card V ≠ 2 * k) :
    (kneserGraph V k).ediam = (((k - 1) ⌈/⌉ (Fintype.card V - 2 * k) + 1 : ℕ) : ℕ∞) := by
  classical
  rw [← generalizedJohnsonGraph_zero_right V k]
  exact ediam_generalizedJohnsonGraph_zero hk h2k hne

/-- Graph diameter of the Kneser graph `kneserGraph V k` for `0 < k`, `2 * k ≤ Fintype.card V`,
and `Fintype.card V ≠ 2 * k`. -/
theorem diam_kneserGraph {V : Type*} [Fintype V] {k : ℕ}
    (hk : 0 < k) (h2k : 2 * k ≤ Fintype.card V) (hne : Fintype.card V ≠ 2 * k) :
    (kneserGraph V k).diam = (k - 1) ⌈/⌉ (Fintype.card V - 2 * k) + 1 := by
  classical
  rw [← generalizedJohnsonGraph_zero_right V k]
  exact diam_generalizedJohnsonGraph_zero hk h2k hne

end KneserDiameter

/-! ### 4. General Diameter Formula -/

section DiameterTheorem

variable {V : Type*} [Fintype V] [DecidableEq V] {k i : ℕ}

private lemma edist_le_ceilDiv_k_sub_of_inter_lt (hik : i < k) (h2k : 2 * k ≤ Fintype.card V)
    (hne : ¬ (Fintype.card V = 2 * k ∧ i = 0)) {A B : {s : Finset V // s.card = k}}
    (hlt : (A.1 ∩ B.1).card < i)
    (hge : (k : ℤ) - ↑(Fintype.card V - 2 * k + 2 * i) ≤ ((A.1 ∩ B.1).card : ℤ)) :
    (generalizedJohnsonGraph V k i).edist A B ≤ ((k ⌈/⌉ (k - i) : ℕ) : ℕ∞) := by
  rw [edist_generalizedJohnsonGraph hik h2k hne A B]
  have hnot : ¬ ((A.1 ∩ B.1).card : ℤ) <
      min (i : ℤ) ((k : ℤ) - ↑(Fintype.card V - 2 * k + 2 * i)) := by omega
  rw [ite_eq_right hnot, ite_eq_left hlt]
  exact Nat.cast_le.mpr (ceilDiv_mono_left (Nat.sub_le k _))

/-- General extended-diameter formula for `generalizedJohnsonGraph V k i` under `i < k`,
`2 * k ≤ Fintype.card V`, and `¬ (Fintype.card V = 2 * k ∧ i = 0)`. -/
theorem ediam_generalizedJohnsonGraph (hik : i < k) (h2k : 2 * k ≤ Fintype.card V)
    (hne : ¬ (Fintype.card V = 2 * k ∧ i = 0)) :
    (generalizedJohnsonGraph V k i).ediam =
      if Fintype.card V < 3 * (k - i) - 1 ∨ i = 0 then
        (((k - i - 1) ⌈/⌉ (Fintype.card V - 2 * k + 2 * i) + 1 : ℕ) : ℕ∞)
      else if Fintype.card V < 3 * k - 2 * i then 3
      else ((k ⌈/⌉ (k - i) : ℕ) : ℕ∞) := by
  by_cases hi0 : i = 0
  · subst hi0
    simp only [or_true, ↓reduceIte, Nat.sub_zero, mul_zero, add_zero]
    exact ediam_generalizedJohnsonGraph_zero hik h2k (fun h ↦ hne ⟨h, rfl⟩)
  · by_cases hki : k = i + 1
    · have hn1 : ¬ (Fintype.card V < 3 * (k - i) - 1 ∨ i = 0) := by omega
      have hn2 : ¬ Fintype.card V < 3 * k - 2 * i := by omega
      rw [ite_eq_right hn1, ite_eq_right hn2, show k - i = 1 by omega, ceilDiv_one]
      exact ediam_generalizedJohnsonGraph_of_succ hik h2k hne hki
    · have hi1k : i + 1 < k := by omega
      set Δ := Fintype.card V - 2 * k + 2 * i
      have hΔ : 0 < Δ := gjParamDelta_pos h2k hne
      by_cases hc1 : Fintype.card V < 3 * (k - i) - 1
      · rw [ite_eq_left (Or.inl hc1)]
        have h3_le : 3 ≤ (k - i - 1) ⌈/⌉ Δ + 1 := by
          have h2le : 2 ≤ (k - i - 1) ⌈/⌉ Δ := two_le_ceilDiv (by omega) hΔ
          omega
        have hk_le : k ⌈/⌉ (k - i) ≤ 2 := by
          rw [ceilDiv_le_iff_le_mul (by omega)]
          omega
        refine le_antisymm (ediam_le_of_edist_le fun A B ↦ ?_) ?_
        · by_cases hlt : (A.1 ∩ B.1).card < i
          · by_cases hltΔ : ((A.1 ∩ B.1).card : ℤ) < (k : ℤ) - ↑Δ
            · rw [edist_generalizedJohnsonGraph_of_inter_lt hik h2k hne hlt, ite_eq_left hltΔ]
              exact_mod_cast h3_le
            · have hle := edist_le_ceilDiv_k_sub_of_inter_lt hik h2k hne hlt (not_lt.mp hltΔ)
              exact hle.trans (by exact_mod_cast (by omega : k ⌈/⌉ (k - i) ≤ (k - i - 1) ⌈/⌉ Δ + 1))
          · exact edist_generalizedJohnsonGraph_le_of_i_le hi1k h2k hne (not_lt.mp hlt)
        · obtain ⟨A, B, hAB⟩ := exists_edist_eq_maxDistExpr (V := V) hi1k h2k hne
          exact hAB ▸ edist_le_ediam
      · have hn1 : ¬ (Fintype.card V < 3 * (k - i) - 1 ∨ i = 0) := by omega
        rw [ite_eq_right hn1]
        have hce1 : (k - i - 1) ⌈/⌉ Δ + 1 ≤ 2 := by
          have hle1 : (k - i - 1) ⌈/⌉ Δ ≤ 1 := by
            rw [ceilDiv_le_iff_le_mul hΔ, mul_one]
            omega
          omega
        by_cases hc2 : Fintype.card V < 3 * k - 2 * i
        · rw [ite_eq_left hc2]
          have hk_le : k ⌈/⌉ (k - i) ≤ 2 := by
            rw [ceilDiv_le_iff_le_mul (by omega)]
            omega
          refine le_antisymm (ediam_le_of_edist_le fun A B ↦ ?_) ?_
          · by_cases hlt : (A.1 ∩ B.1).card < i
            · by_cases hltΔ : ((A.1 ∩ B.1).card : ℤ) < (k : ℤ) - ↑Δ
              · rw [edist_generalizedJohnsonGraph_of_inter_lt hik h2k hne hlt, ite_eq_left hltΔ]
              · have hle := edist_le_ceilDiv_k_sub_of_inter_lt hik h2k hne hlt (not_lt.mp hltΔ)
                exact hle.trans (by exact_mod_cast (by omega : k ⌈/⌉ (k - i) ≤ 3))
            · have hle := edist_generalizedJohnsonGraph_le_of_i_le hi1k h2k hne (not_lt.mp hlt)
              exact hle.trans (by exact_mod_cast (by omega : (k - i - 1) ⌈/⌉ Δ + 1 ≤ 3))
          · obtain ⟨A, B, hAB⟩ := exists_pair_card_inter_eq (V := V) (Nat.zero_le k) h2k
            have hed : (generalizedJohnsonGraph V k i).edist A B = 3 := by
              rw [edist_generalizedJohnsonGraph_of_inter_lt hik h2k hne
                  (by omega : (A.1 ∩ B.1).card < i), ite_eq_left (by omega)]
            exact hed ▸ edist_le_ediam
        · rw [ite_eq_right hc2]
          have h2le : 2 ≤ k ⌈/⌉ (k - i) := two_le_ceilDiv (by omega) (by omega)
          refine le_antisymm (ediam_le_of_edist_le fun A B ↦ ?_) ?_
          · by_cases hlt : (A.1 ∩ B.1).card < i
            · exact edist_le_ceilDiv_k_sub_of_inter_lt hik h2k hne hlt (by omega)
            · have hle := edist_generalizedJohnsonGraph_le_of_i_le hi1k h2k hne (not_lt.mp hlt)
              exact hle.trans (by exact_mod_cast (by omega : (k - i - 1) ⌈/⌉ Δ + 1 ≤ k ⌈/⌉ (k - i)))
          · obtain ⟨A, B, hAB⟩ := exists_pair_card_inter_eq (V := V) (Nat.zero_le k) h2k
            have hed : (generalizedJohnsonGraph V k i).edist A B = ((k ⌈/⌉ (k - i) : ℕ) : ℕ∞) := by
              rw [edist_generalizedJohnsonGraph_of_inter_lt hik h2k hne
                  (by omega : (A.1 ∩ B.1).card < i), ite_eq_right (by omega), hAB, Nat.sub_zero]
            exact hed ▸ edist_le_ediam

/-- General graph diameter formula for `generalizedJohnsonGraph V k i` under `i < k`,
`2 * k ≤ Fintype.card V`, and `¬ (Fintype.card V = 2 * k ∧ i = 0)`. -/
theorem diam_generalizedJohnsonGraph (hik : i < k) (h2k : 2 * k ≤ Fintype.card V)
    (hne : ¬ (Fintype.card V = 2 * k ∧ i = 0)) :
    (generalizedJohnsonGraph V k i).diam =
      if Fintype.card V < 3 * (k - i) - 1 ∨ i = 0 then
        (k - i - 1) ⌈/⌉ (Fintype.card V - 2 * k + 2 * i) + 1
      else if Fintype.card V < 3 * k - 2 * i then 3
      else k ⌈/⌉ (k - i) := by
  have hed : (generalizedJohnsonGraph V k i).ediam =
      ((if Fintype.card V < 3 * (k - i) - 1 ∨ i = 0 then
          (k - i - 1) ⌈/⌉ (Fintype.card V - 2 * k + 2 * i) + 1
        else if Fintype.card V < 3 * k - 2 * i then 3
        else k ⌈/⌉ (k - i) : ℕ) : ℕ∞) := by
    rw [ediam_generalizedJohnsonGraph hik h2k hne]
    split_ifs <;> simp
  exact diam_eq_of_ediam_eq hik h2k hne hed

end DiameterTheorem

end Papers.arxiv_2304_02864
