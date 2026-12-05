module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan Gomez, Haily Martinez, Mrinal K.
   Roychowdhury, Alexis Salazar, Daniel J. Vallez, "Quantization for a set of discrete
   distributions on the set of natural numbers", arXiv:2305.02372,
   https://arxiv.org/abs/2305.02372. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_02372.Defs

/-!
# General Dyadic-Tail Optimal `n`-Means Classification (`arXiv:2305.02372`)

Establishes the dyadic-tail optimal `n`-means classification (`tail_dyadic_optimal_classification`)
and converse candidate optimality (`isOptimalNMeans_dyadicTailCandidates`) used in Theorem 1.3
(`\label{main}`), Section 4, and Proposition 5.1 (`\label{prop51}`).

## Main declarations

- `Papers.arxiv_2305_02372.tail_dyadic_optimal_classification`: Complete classification of
  optimal sets of `n`-means and exact quantization error `(4 / 3) * 2⁻¹ ^ (n - 1)` whenever
  `n ≥ k + 2`, `p j = 2⁻¹ ^ j` for `j ≥ k`, and the first `n - 3` optimal quantizers are
  `1, ..., n - 3`.
- `Papers.arxiv_2305_02372.isOptimalNMeans_dyadicTailCandidates`: Converse optimality of both
  candidate cutpoint sets `dyadicTailCutpointsA n` and `dyadicTailCutpointsB n`.

## Source correspondence

- `main.tex`, proof engine for Theorem 1.3 (`\label{main}`,
  lines 331–365).
-/

public section

namespace Papers.arxiv_2305_02372

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

private lemma dyadicTailCutpointsA_zero {n : ℕ} (hn : 3 ≤ n) :
    dyadicTailCutpointsA n ⟨0, by omega⟩ = 1 :=
  dyadicTailCutpointsA_le (by dsimp only; omega)

private lemma dyadicTailCutpointsA_strictMono {n : ℕ} (hn : 3 ≤ n) :
    StrictMono (dyadicTailCutpointsA n) := by
  intro i j hij
  simp only [dyadicTailCutpointsA_def]
  split_ifs <;> simp only [Fin.lt_def] at hij ⊢ <;> omega

private lemma dyadicTailCutpointsA_error {p : ℕ → ℝ} {k n : ℕ} (hk : 1 ≤ k)
    (hdy : ∀ j : ℕ, k ≤ j → p j = (2 : ℝ)⁻¹ ^ j) (hn : k + 2 ≤ n) :
    natCutpointError p n (dyadicTailCutpointsA n) = (4 / 3 : ℝ) * (2 : ℝ)⁻¹ ^ (n - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  rw [natCutpointError_eq (by omega : 1 ≤ m + 3)]
  have hsplit : (∑ i : Fin (m + 3 - 1),
      natIntervalEr p (dyadicTailCutpointsA (m + 3) ⟨i.1, by omega⟩)
        (dyadicTailCutpointsA (m + 3) ⟨i.1 + 1, by omega⟩ - 1)) =
      (∑ r : Fin (m + 1),
        natIntervalEr p (dyadicTailCutpointsA (m + 3) ⟨r.1, by omega⟩)
          (dyadicTailCutpointsA (m + 3) ⟨r.1 + 1, by omega⟩ - 1)) +
        natIntervalEr p (dyadicTailCutpointsA (m + 3) ⟨m + 1, by omega⟩)
          (dyadicTailCutpointsA (m + 3) ⟨m + 2, by omega⟩ - 1) :=
    Fin.sum_univ_castSucc (n := m + 1)
      (fun i : Fin ((m + 1) + 1) ↦
        natIntervalEr p (dyadicTailCutpointsA (m + 3) ⟨i.1, by omega⟩)
          (dyadicTailCutpointsA (m + 3) ⟨i.1 + 1, by omega⟩ - 1))
  rw [hsplit]
  have hzeros : (∑ r : Fin (m + 1),
      natIntervalEr p (dyadicTailCutpointsA (m + 3) ⟨r.1, by omega⟩)
        (dyadicTailCutpointsA (m + 3) ⟨r.1 + 1, by omega⟩ - 1)) = 0 := by
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    have hr_lt : r.1 < m + 1 := r.2
    have h1 : dyadicTailCutpointsA (m + 3) ⟨r.1, by omega⟩ = r.1 + 1 :=
      dyadicTailCutpointsA_le (by dsimp only; omega)
    have h2 : dyadicTailCutpointsA (m + 3) ⟨r.1 + 1, by omega⟩ = r.1 + 2 :=
      dyadicTailCutpointsA_le (by dsimp only; omega)
    rw [h1, h2, show r.1 + 2 - 1 = r.1 + 1 by omega, natIntervalEr_self]
  have ha1 : dyadicTailCutpointsA (m + 3) ⟨m + 1, by omega⟩ = m + 2 :=
    dyadicTailCutpointsA_le (by dsimp only; omega)
  have ha2 : dyadicTailCutpointsA (m + 3) ⟨m + 2, by omega⟩ = m + 4 :=
    dyadicTailCutpointsA_gt (by dsimp only; omega)
  have ha3 :
      dyadicTailCutpointsA (m + 3) ⟨m + 3 - 1, Nat.sub_lt (by omega) zero_lt_one⟩ = m + 4 :=
    dyadicTailCutpointsA_gt (by dsimp only; omega)
  rw [hzeros, zero_add, ha1, ha2, ha3,
    show m + 4 - 1 = (m + 2) + 1 by omega,
    show m + 3 - 1 = m + 2 by omega,
    natIntervalEr_pair_dyadic hdy (by omega : k ≤ m + 2),
    natTailEr_dyadic hdy (by omega : k ≤ m + 4),
    show m + 4 = (m + 2) + 2 by omega, pow_add]
  norm_num
  ring

private lemma dyadicTailCutpointsA_sep {p : ℕ → ℝ} (hp : IsPosNatPMF p) {k n : ℕ} (hk : 1 ≤ k)
    (hdy : ∀ j : ℕ, k ≤ j → p j = (2 : ℝ)⁻¹ ^ j) (hn : k + 2 ≤ n) :
    ∀ (i : Fin n) (hi : i.1 + 1 < n),
      ((dyadicTailCutpointsA n ⟨i.1 + 1, hi⟩ - 1 : ℕ) : ℝ) ≤
        (natCutpointMeans p n (dyadicTailCutpointsA n) i +
          natCutpointMeans p n (dyadicTailCutpointsA n) ⟨i.1 + 1, hi⟩) / 2 ∧
      (natCutpointMeans p n (dyadicTailCutpointsA n) i +
          natCutpointMeans p n (dyadicTailCutpointsA n) ⟨i.1 + 1, hi⟩) / 2 ≤
        (dyadicTailCutpointsA n ⟨i.1 + 1, hi⟩ : ℝ) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  intro i hi
  by_cases hi2 : i.1 ≤ m
  · have hci : dyadicTailCutpointsA (m + 3) i = i.1 + 1 :=
      dyadicTailCutpointsA_le (by omega)
    have hci1 : dyadicTailCutpointsA (m + 3) ⟨i.1 + 1, hi⟩ = i.1 + 2 :=
      dyadicTailCutpointsA_le (by dsimp only; omega)
    have hmi : natCutpointMeans p (m + 3) (dyadicTailCutpointsA (m + 3)) i = (i.1 + 1 : ℝ) := by
      rw [natCutpointMeans_of_lt _ hi, hci, hci1, show i.1 + 2 - 1 = i.1 + 1 by omega,
        natIntervalAv_self hp (by omega)]
      push_cast; ring
    have hmi1 : (i.1 + 2 : ℝ) ≤
          natCutpointMeans p (m + 3) (dyadicTailCutpointsA (m + 3)) ⟨i.1 + 1, hi⟩ ∧
        natCutpointMeans p (m + 3) (dyadicTailCutpointsA (m + 3)) ⟨i.1 + 1, hi⟩ ≤
          (i.1 + 3 : ℝ) := by
      by_cases hi3 : (⟨i.1 + 1, hi⟩ : Fin (m + 3)).1 + 1 < m + 3
      · rw [natCutpointMeans_of_lt _ hi3]
        have hi2_lt : i.1 + 2 < m + 3 := by simp only at hi3; omega
        have hfin : (⟨(⟨i.1 + 1, hi⟩ : Fin (m + 3)).1 + 1, hi3⟩ : Fin (m + 3)) =
            ⟨i.1 + 2, hi2_lt⟩ := Fin.ext rfl
        rw [hci1, hfin]
        by_cases him_lt : i.1 < m
        · have hci2 : dyadicTailCutpointsA (m + 3) ⟨i.1 + 2, hi2_lt⟩ = i.1 + 3 :=
            dyadicTailCutpointsA_le (by dsimp only; omega)
          have hsub : i.1 + 3 - 1 = i.1 + 2 := rfl
          rw [hci2, hsub, natIntervalAv_self hp (Nat.le_add_left 1 _)]
          push_cast; exact ⟨by linarith, by linarith⟩
        · have him_eq : i.1 = m := by omega
          have hcast : (i.1 : ℝ) = (m : ℝ) := by exact_mod_cast him_eq
          have hci2 : dyadicTailCutpointsA (m + 3) ⟨i.1 + 2, hi2_lt⟩ = m + 4 :=
            dyadicTailCutpointsA_gt (by dsimp only; omega)
          have hsub : m + 4 - 1 = (m + 2) + 1 := by omega
          rw [hci2, hsub, show i.1 + 2 = m + 2 by omega,
            natIntervalAv_pair_dyadic hdy (by omega : k ≤ m + 2)]
          push_cast; exact ⟨by linarith, by linarith⟩
      · have hnot : ¬ ((⟨i.1 + 1, hi⟩ : Fin (m + 3)).1 + 1 < m + 3) := hi3
        rw [natCutpointMeans_def, dite_eq_right hnot, hci1]
        have hlt := natTailAv_gt hp (i.1 + 2)
          (hp.summable_mul_natCast_of_sq (summable_mul_sq_of_eventually_dyadic hdy))
        have heq_n : i.1 + 2 = m + 3 := by simp only at hi3; omega
        have heq_r : (i.1 : ℝ) + 2 = (m : ℝ) + 3 := by exact_mod_cast heq_n
        have hdy_val : natTailAv p (i.1 + 2) = (i.1 + 3 : ℝ) := by
          rw [heq_n, natTailAv_dyadic hdy (by omega : k ≤ m + 3)]
          push_cast; linarith
        push_cast at hlt ⊢
        exact ⟨hlt.le, hdy_val.le⟩
    rw [hci1, hmi]
    push_cast
    exact ⟨by linarith [hmi1.1], by linarith [hmi1.2]⟩
  · have hi_eq : i.1 = m + 1 := by omega
    have hci : dyadicTailCutpointsA (m + 3) i = m + 2 := by
      rw [dyadicTailCutpointsA_le (by omega), hi_eq]
    have hci1 : dyadicTailCutpointsA (m + 3) ⟨i.1 + 1, hi⟩ = m + 4 :=
      dyadicTailCutpointsA_gt (by dsimp only; omega)
    have hmi : natCutpointMeans p (m + 3) (dyadicTailCutpointsA (m + 3)) i =
        (m + 2 : ℝ) + 1 / 3 := by
      rw [natCutpointMeans_of_lt _ hi, hci, hci1, show m + 4 - 1 = (m + 2) + 1 by omega,
        natIntervalAv_pair_dyadic hdy (by omega : k ≤ m + 2)]
      push_cast; ring
    have hnot : ¬ (i.1 + 1 + 1 < m + 3) := by omega
    have hmi1 : natCutpointMeans p (m + 3) (dyadicTailCutpointsA (m + 3)) ⟨i.1 + 1, hi⟩ =
        (m + 5 : ℝ) := by
      rw [natCutpointMeans_def, dite_eq_right hnot, hci1,
        natTailAv_dyadic hdy (by omega : k ≤ m + 4)]
      push_cast; ring
    rw [hci1, hmi, hmi1, show m + 4 - 1 = m + 3 by omega]
    push_cast
    exact ⟨by linarith, by linarith⟩

private lemma dyadicTailCutpointsB_zero {n : ℕ} (hn : 3 ≤ n) :
    dyadicTailCutpointsB n ⟨0, by omega⟩ = 1 :=
  dyadicTailCutpointsB_le (by dsimp only; omega)

private lemma dyadicTailCutpointsB_strictMono {n : ℕ} (hn : 3 ≤ n) :
    StrictMono (dyadicTailCutpointsB n) := by
  intro i j hij
  simp only [dyadicTailCutpointsB_def]
  split_ifs <;> simp only [Fin.lt_def] at hij ⊢ <;> omega

private lemma dyadicTailCutpointsB_error {p : ℕ → ℝ} {k n : ℕ} (hk : 1 ≤ k)
    (hdy : ∀ j : ℕ, k ≤ j → p j = (2 : ℝ)⁻¹ ^ j) (hn : k + 2 ≤ n) :
    natCutpointError p n (dyadicTailCutpointsB n) = (4 / 3 : ℝ) * (2 : ℝ)⁻¹ ^ (n - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  rw [natCutpointError_eq (by omega : 1 ≤ m + 3)]
  have hsplit : (∑ i : Fin (m + 3 - 1),
      natIntervalEr p (dyadicTailCutpointsB (m + 3) ⟨i.1, by omega⟩)
        (dyadicTailCutpointsB (m + 3) ⟨i.1 + 1, by omega⟩ - 1)) =
      (∑ r : Fin m,
        natIntervalEr p (dyadicTailCutpointsB (m + 3) ⟨r.1, by omega⟩)
          (dyadicTailCutpointsB (m + 3) ⟨r.1 + 1, by omega⟩ - 1)) +
        natIntervalEr p (dyadicTailCutpointsB (m + 3) ⟨m, by omega⟩)
          (dyadicTailCutpointsB (m + 3) ⟨m + 1, by omega⟩ - 1) +
        natIntervalEr p (dyadicTailCutpointsB (m + 3) ⟨m + 1, by omega⟩)
          (dyadicTailCutpointsB (m + 3) ⟨m + 2, by omega⟩ - 1) := by
    let g : Fin ((m + 1) + 1) → ℝ := fun i ↦
      natIntervalEr p (dyadicTailCutpointsB (m + 3) ⟨i.1, by omega⟩)
        (dyadicTailCutpointsB (m + 3) ⟨i.1 + 1, by omega⟩ - 1)
    change (∑ i : Fin ((m + 1) + 1), g i) =
      (∑ r : Fin m, g r.castSucc.castSucc) + g (Fin.last m).castSucc + g (Fin.last (m + 1))
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  rw [hsplit]
  have hzeros : (∑ r : Fin m,
      natIntervalEr p (dyadicTailCutpointsB (m + 3) ⟨r.1, by omega⟩)
        (dyadicTailCutpointsB (m + 3) ⟨r.1 + 1, by omega⟩ - 1)) = 0 := by
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    have hr_lt : r.1 < m := r.2
    have h1 : dyadicTailCutpointsB (m + 3) ⟨r.1, by omega⟩ = r.1 + 1 :=
      dyadicTailCutpointsB_le (by dsimp only; omega)
    have h2 : dyadicTailCutpointsB (m + 3) ⟨r.1 + 1, by omega⟩ = r.1 + 2 :=
      dyadicTailCutpointsB_le (by dsimp only; omega)
    rw [h1, h2, show r.1 + 2 - 1 = r.1 + 1 by omega, natIntervalEr_self]
  have hb0 : dyadicTailCutpointsB (m + 3) ⟨m, by omega⟩ = m + 1 :=
    dyadicTailCutpointsB_le (by dsimp only; omega)
  have hb1 : dyadicTailCutpointsB (m + 3) ⟨m + 1, by omega⟩ = m + 3 :=
    dyadicTailCutpointsB_mid (by omega) (by dsimp only; omega)
  have hb2 : dyadicTailCutpointsB (m + 3) ⟨m + 2, by omega⟩ = m + 5 :=
    dyadicTailCutpointsB_gt (by dsimp only; omega) (by dsimp only; omega)
  have hb3 :
      dyadicTailCutpointsB (m + 3) ⟨m + 3 - 1, Nat.sub_lt (by omega) zero_lt_one⟩ = m + 5 :=
    dyadicTailCutpointsB_gt (by dsimp only; omega) (by dsimp only; omega)
  rw [hzeros, zero_add, hb0, hb1, hb2, hb3,
    show m + 3 - 1 = (m + 1) + 1 by omega,
    show m + 5 - 1 = (m + 3) + 1 by omega,
    natIntervalEr_pair_dyadic hdy (by omega : k ≤ m + 1),
    natIntervalEr_pair_dyadic hdy (by omega : k ≤ m + 3),
    natTailEr_dyadic hdy (by omega : k ≤ m + 5),
    show m + 3 = (m + 1) + 2 by omega,
    show (m + 1) + 2 + 2 = (m + 1) + 4 by omega,
    pow_add, pow_add, pow_add]
  norm_num
  ring

private lemma dyadicTailCutpointsB_sep {p : ℕ → ℝ} (hp : IsPosNatPMF p) {k n : ℕ} (hk : 1 ≤ k)
    (hdy : ∀ j : ℕ, k ≤ j → p j = (2 : ℝ)⁻¹ ^ j) (hn : k + 2 ≤ n) :
    ∀ (i : Fin n) (hi : i.1 + 1 < n),
      ((dyadicTailCutpointsB n ⟨i.1 + 1, hi⟩ - 1 : ℕ) : ℝ) ≤
        (natCutpointMeans p n (dyadicTailCutpointsB n) i +
          natCutpointMeans p n (dyadicTailCutpointsB n) ⟨i.1 + 1, hi⟩) / 2 ∧
      (natCutpointMeans p n (dyadicTailCutpointsB n) i +
          natCutpointMeans p n (dyadicTailCutpointsB n) ⟨i.1 + 1, hi⟩) / 2 ≤
        (dyadicTailCutpointsB n ⟨i.1 + 1, hi⟩ : ℝ) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  intro i hi
  by_cases hi3 : i.1 + 1 ≤ m
  · have hci : dyadicTailCutpointsB (m + 3) i = i.1 + 1 :=
      dyadicTailCutpointsB_le (by omega)
    have hci1 : dyadicTailCutpointsB (m + 3) ⟨i.1 + 1, hi⟩ = i.1 + 2 :=
      dyadicTailCutpointsB_le (by dsimp only; omega)
    have hi2_lt : (⟨i.1 + 1, hi⟩ : Fin (m + 3)).1 + 1 < m + 3 := by simp only; omega
    have hi2_nat : i.1 + 2 < m + 3 := by simp only at hi2_lt; omega
    have hfin : (⟨(⟨i.1 + 1, hi⟩ : Fin (m + 3)).1 + 1, hi2_lt⟩ : Fin (m + 3)) =
        ⟨i.1 + 2, hi2_nat⟩ := Fin.ext rfl
    have hmi : natCutpointMeans p (m + 3) (dyadicTailCutpointsB (m + 3)) i = (i.1 + 1 : ℝ) := by
      rw [natCutpointMeans_of_lt _ hi, hci, hci1, show i.1 + 2 - 1 = i.1 + 1 by omega,
        natIntervalAv_self hp (by omega)]
      push_cast; ring
    have hmi1 : (i.1 + 2 : ℝ) ≤
          natCutpointMeans p (m + 3) (dyadicTailCutpointsB (m + 3)) ⟨i.1 + 1, hi⟩ ∧
        natCutpointMeans p (m + 3) (dyadicTailCutpointsB (m + 3)) ⟨i.1 + 1, hi⟩ ≤
          (i.1 + 3 : ℝ) := by
      rw [natCutpointMeans_of_lt _ hi2_lt, hci1, hfin]
      by_cases hi3_lt : i.1 + 1 < m
      · have hci2 : dyadicTailCutpointsB (m + 3) ⟨i.1 + 2, hi2_nat⟩ = i.1 + 3 :=
          dyadicTailCutpointsB_le (by dsimp only; omega)
        have hsub : i.1 + 3 - 1 = i.1 + 2 := rfl
        rw [hci2, hsub, natIntervalAv_self hp (Nat.le_add_left 1 _)]
        push_cast; exact ⟨by linarith, by linarith⟩
      · have hi3_eq : i.1 + 1 = m := by omega
        have hcast : (i.1 : ℝ) + 1 = (m : ℝ) := by exact_mod_cast hi3_eq
        have hci2 : dyadicTailCutpointsB (m + 3) ⟨i.1 + 2, hi2_nat⟩ = m + 3 :=
          dyadicTailCutpointsB_mid (by omega) (by dsimp only; omega)
        have hsub : m + 3 - 1 = (m + 1) + 1 := by omega
        rw [hci2, hsub, show i.1 + 2 = m + 1 by omega,
          natIntervalAv_pair_dyadic hdy (by omega : k ≤ m + 1)]
        push_cast; exact ⟨by linarith, by linarith⟩
    rw [hci1, hmi]
    push_cast
    exact ⟨by linarith [hmi1.1], by linarith [hmi1.2]⟩
  · by_cases hi2 : i.1 = m
    · have hci : dyadicTailCutpointsB (m + 3) i = m + 1 := by
        rw [dyadicTailCutpointsB_le (by omega), hi2]
      have hci1 : dyadicTailCutpointsB (m + 3) ⟨i.1 + 1, hi⟩ = m + 3 :=
        dyadicTailCutpointsB_mid (by omega) (by dsimp only; omega)
      have hi2_lt : (⟨i.1 + 1, hi⟩ : Fin (m + 3)).1 + 1 < m + 3 := by simp only; omega
      have hi2_nat : i.1 + 2 < m + 3 := by simp only at hi2_lt; omega
      have hfin : (⟨(⟨i.1 + 1, hi⟩ : Fin (m + 3)).1 + 1, hi2_lt⟩ : Fin (m + 3)) =
          ⟨i.1 + 2, hi2_nat⟩ := Fin.ext rfl
      have hci2 : dyadicTailCutpointsB (m + 3) ⟨i.1 + 2, hi2_nat⟩ = m + 5 :=
        dyadicTailCutpointsB_gt (by dsimp only; omega) (by dsimp only; omega)
      have hmi : natCutpointMeans p (m + 3) (dyadicTailCutpointsB (m + 3)) i =
          (m + 1 : ℝ) + 1 / 3 := by
        rw [natCutpointMeans_of_lt _ hi, hci, hci1, show m + 3 - 1 = (m + 1) + 1 by omega,
          natIntervalAv_pair_dyadic hdy (by omega : k ≤ m + 1)]
        push_cast; ring
      have hmi1 : natCutpointMeans p (m + 3) (dyadicTailCutpointsB (m + 3)) ⟨i.1 + 1, hi⟩ =
          (m + 3 : ℝ) + 1 / 3 := by
        rw [natCutpointMeans_of_lt _ hi2_lt, hci1, hfin, hci2,
          show m + 5 - 1 = (m + 3) + 1 by omega,
          natIntervalAv_pair_dyadic hdy (by omega : k ≤ m + 3)]
        push_cast; ring
      rw [hci1, hmi, hmi1, show m + 3 - 1 = m + 2 by omega]
      push_cast
      exact ⟨by linarith, by linarith⟩
    · have hi_eq : i.1 = m + 1 := by omega
      have hci : dyadicTailCutpointsB (m + 3) i = m + 3 :=
        dyadicTailCutpointsB_mid (by omega) (by omega)
      have hci1 : dyadicTailCutpointsB (m + 3) ⟨i.1 + 1, hi⟩ = m + 5 :=
        dyadicTailCutpointsB_gt (by dsimp only; omega) (by dsimp only; omega)
      have hmi : natCutpointMeans p (m + 3) (dyadicTailCutpointsB (m + 3)) i =
          (m + 3 : ℝ) + 1 / 3 := by
        rw [natCutpointMeans_of_lt _ hi, hci, hci1, show m + 5 - 1 = (m + 3) + 1 by omega,
          natIntervalAv_pair_dyadic hdy (by omega : k ≤ m + 3)]
        push_cast; ring
      have hnot : ¬ ((⟨i.1 + 1, hi⟩ : Fin (m + 3)).1 + 1 < m + 3) := by simp only; omega
      have hmi1 : natCutpointMeans p (m + 3) (dyadicTailCutpointsB (m + 3)) ⟨i.1 + 1, hi⟩ =
          (m + 6 : ℝ) := by
        rw [natCutpointMeans_def, dite_eq_right hnot, hci1,
          natTailAv_dyadic hdy (by omega : k ≤ m + 5)]
        push_cast; ring
      rw [hci1, hmi, hmi1, show m + 5 - 1 = m + 4 by omega]
      push_cast
      exact ⟨by linarith, by linarith⟩

/-- General dyadic-tail optimal `n`-means classification: for any positive natural-number PMF `p`
with `p j = 2⁻¹ ^ j` for `j ≥ k` and `n ≥ k + 2`, the upper bound
`quantizationError n (natPosMeasure p) ≤ (4 / 3) * 2⁻¹ ^ (n - 1)` holds; both candidate cutpoint
sets `dyadicTailCutpointsA n` and `dyadicTailCutpointsB n` achieve distortion error
`(4 / 3) * 2⁻¹ ^ (n - 1)`; and if an optimal set of `n`-means `α` has strictly increasing
enumeration `a` satisfying `a i = i + 1` for `i < n - 3`, then `quantizationError` equals
`(4 / 3) * 2⁻¹ ^ (n - 1)` and `(a (n - 3), a (n - 2), a (n - 1))` equals either
`(n - 2, natIntervalAv p (n - 1) n, natTailAv p (n + 1))` or
`(natIntervalAv p (n - 2) (n - 1), natIntervalAv p n (n + 1), natTailAv p (n + 2))`. -/
theorem tail_dyadic_optimal_classification {p : ℕ → ℝ} (hp : IsPosNatPMF p) {k n : ℕ}
    (hk : 1 ≤ k) (hdy : ∀ j : ℕ, k ≤ j → p j = (2 : ℝ)⁻¹ ^ j) (hn : k + 2 ≤ n) :
    quantizationError n (natPosMeasure p) ≤ (4 / 3 : ℝ) * (2 : ℝ)⁻¹ ^ (n - 1) ∧
      (∀ {α : Finset ℝ} {a : Fin n → ℝ},
        IsOptimalNMeans n (natPosMeasure p) α →
        StrictMono a →
        Finset.univ.image a = α →
        (∀ i : Fin n, i.1 < n - 3 → a i = (i.1 + 1 : ℝ)) →
        quantizationError n (natPosMeasure p) = (4 / 3 : ℝ) * (2 : ℝ)⁻¹ ^ (n - 1) ∧
          ((a ⟨n - 3, by omega⟩ = (n - 2 : ℝ) ∧
              a ⟨n - 2, by omega⟩ = natIntervalAv p (n - 1) n ∧
              a ⟨n - 1, by omega⟩ = natTailAv p (n + 1)) ∨
            (a ⟨n - 3, by omega⟩ = natIntervalAv p (n - 2) (n - 1) ∧
              a ⟨n - 2, by omega⟩ = natIntervalAv p n (n + 1) ∧
              a ⟨n - 1, by omega⟩ = natTailAv p (n + 2))) ∧
          (α = Finset.univ.image (natCutpointMeans p n (dyadicTailCutpointsA n)) ∨
            α = Finset.univ.image (natCutpointMeans p n (dyadicTailCutpointsB n)))) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  simp only [Nat.add_sub_cancel]
  have hkm : k ≤ m + 1 := by omega
  have hsq := summable_mul_sq_of_eventually_dyadic hdy
  have hub : quantizationError (m + 3) (natPosMeasure p) ≤ (4 / 3 : ℝ) * (2 : ℝ)⁻¹ ^ (m + 2) := by
    have herr := dyadicTailCutpointsA_error hk hdy hn
    rw [show m + 3 - 1 = m + 2 by omega] at herr
    rw [← herr]
    exact quantizationError_le_natCutpointError hp hsq (by omega : 1 ≤ m + 3)
      (dyadicTailCutpointsA_zero (by omega)) (dyadicTailCutpointsA_strictMono (by omega))
  refine ⟨hub, fun {α a} hopt ha hα hpref ↦ ?_⟩
  obtain ⟨c, ⟨hc0, hc_strict, _, _, hmeans_block, hmeans_tail, _, hq_eq, _⟩, _⟩ :=
    exists_cutpoints_of_isOptimalNMeans_natPosMeasure hp hsq (by omega : 1 ≤ m + 3) hopt ha hα
  have hc_pref : ∀ i : Fin (m + 3), i.1 ≤ m → c i = i.1 + 1 :=
    cutpoints_prefix_singleton_of_means hp (by omega : 1 ≤ m + 3) hc0 hc_strict
      (fun i hi ↦ (hmeans_block i hi).1) hpref
  have hpow_pos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ (m + 2) := by positivity
  obtain ⟨u, hu_def⟩ : ∃ u, c ⟨m + 1, by omega⟩ = u := ⟨_, rfl⟩
  obtain ⟨v, hv_def⟩ : ∃ v, c ⟨m + 2, by omega⟩ = v := ⟨_, rfl⟩
  have hc_m : c ⟨m, by omega⟩ = m + 1 := hc_pref ⟨m, by omega⟩ le_rfl
  have hc_err_expand : natCutpointError p (m + 3) c =
      natIntervalEr p (m + 1) (u - 1) + natIntervalEr p u (v - 1) + natTailEr p v := by
    rw [natCutpointError_eq (by omega : 1 ≤ m + 3)]
    have hsplit : (∑ i : Fin (m + 3 - 1),
        natIntervalEr p (c ⟨i.1, by omega⟩) (c ⟨i.1 + 1, by omega⟩ - 1)) =
        (∑ r : Fin m,
          natIntervalEr p (c ⟨r.1, by omega⟩) (c ⟨r.1 + 1, by omega⟩ - 1)) +
          natIntervalEr p (c ⟨m, by omega⟩) (c ⟨m + 1, by omega⟩ - 1) +
          natIntervalEr p (c ⟨m + 1, by omega⟩) (c ⟨m + 2, by omega⟩ - 1) := by
      let g : Fin ((m + 1) + 1) → ℝ := fun i ↦
        natIntervalEr p (c ⟨i.1, by omega⟩) (c ⟨i.1 + 1, by omega⟩ - 1)
      change (∑ i : Fin ((m + 1) + 1), g i) =
        (∑ r : Fin m, g r.castSucc.castSucc) + g (Fin.last m).castSucc + g (Fin.last (m + 1))
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    have hzeros : (∑ r : Fin m,
        natIntervalEr p (c ⟨r.1, by omega⟩) (c ⟨r.1 + 1, by omega⟩ - 1)) = 0 := by
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      have hr_lt : r.1 < m := r.2
      rw [hc_pref ⟨r.1, by omega⟩ (by simp only; omega),
        hc_pref ⟨r.1 + 1, by omega⟩ (by simp only; omega),
        show r.1 + 1 + 1 - 1 = r.1 + 1 by omega, natIntervalEr_self]
    have hlast_idx : (⟨m + 3 - 1, Nat.sub_lt (by omega : 1 ≤ m + 3) zero_lt_one⟩ :
        Fin (m + 3)) = ⟨m + 2, by omega⟩ := rfl
    rw [hsplit, hzeros, zero_add, hc_m, hlast_idx, hu_def, hv_def]
  have hu_ge : m + 2 ≤ u := by
    have hlt := hc_strict (show (⟨m, by omega⟩ : Fin (m + 3)) < ⟨m + 1, by omega⟩ from
      Fin.lt_def.2 (by simp))
    rw [hc_m, hu_def] at hlt; omega
  have huv : u < v := by
    have hlt := hc_strict (show (⟨m + 1, by omega⟩ : Fin (m + 3)) < ⟨m + 2, by omega⟩ from
      Fin.lt_def.2 (by simp))
    rwa [hu_def, hv_def] at hlt
  have hu_le : u ≤ m + 3 := by
    by_contra hgt
    have hmono := natIntervalEr_mono hp (by omega : 1 ≤ m + 1) le_rfl
      (by omega : m + 1 ≤ m + 3) (by omega : m + 3 ≤ u - 1)
    rw [natIntervalEr_triple_dyadic hdy hkm] at hmono
    have hnonneg2 : 0 ≤ natIntervalEr p u (v - 1) := natIntervalEr_nonneg hp u (v - 1)
    have hnonneg3 : 0 ≤ natTailEr p v := natTailEr_nonneg hp v
    nlinarith
  have huv_cases : (u = m + 2 ∧ v = m + 4) ∨ (u = m + 3 ∧ v = m + 5) := by
    rcases (show u = m + 2 ∨ u = m + 3 by omega) with hu1 | hu2
    · refine Or.inl ⟨hu1, ?_⟩
      have hv_ne_3 : v ≠ m + 3 := by
        intro hv_eq
        rw [hu1, hv_eq, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega,
          natIntervalEr_self, natIntervalEr_self, natTailEr_dyadic hdy (by omega : k ≤ m + 3),
          pow_succ] at hc_err_expand
        nlinarith
      have hv_ne_5 : v ≠ m + 5 := by
        intro hv_eq
        rw [hu1, hv_eq, show m + 2 - 1 = m + 1 by omega, show m + 5 - 1 = m + 4 by omega,
          natIntervalEr_self, natIntervalEr_triple_dyadic hdy (by omega : k ≤ m + 2),
          natTailEr_dyadic hdy (by omega : k ≤ m + 5),
          show m + 5 = (m + 2) + 3 by omega,
          pow_succ (2 : ℝ)⁻¹ (m + 2), pow_add (2 : ℝ)⁻¹ (m + 2) 3] at hc_err_expand
        nlinarith
      have hv_le_5 : v ≤ m + 5 := by
        by_contra hgt
        have hce := hc_err_expand
        rw [hu1] at hce
        have hmono := natIntervalEr_mono hp (by omega : 1 ≤ m + 2) le_rfl
          (by omega : m + 2 ≤ m + 5) (by omega : m + 5 ≤ v - 1)
        rw [natIntervalEr_quad_dyadic hdy (by omega : k ≤ m + 2),
          pow_add (2 : ℝ)⁻¹ (m + 2) 2] at hmono
        have hnonneg1 : 0 ≤ natIntervalEr p (m + 1) (m + 2 - 1) := natIntervalEr_nonneg hp _ _
        have hnonneg3 : 0 ≤ natTailEr p v := natTailEr_nonneg hp v
        nlinarith
      omega
    · refine Or.inr ⟨hu2, ?_⟩
      have hpow1 : (2 : ℝ)⁻¹ ^ (m + 1) = 2 * (2 : ℝ)⁻¹ ^ (m + 2) := by
        rw [show m + 2 = (m + 1) + 1 by omega, pow_succ]; ring
      have hv_ne_4 : v ≠ m + 4 := by
        intro hv_eq
        rw [hu2, hv_eq, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega,
          natIntervalEr_pair_dyadic hdy hkm, natIntervalEr_self,
          natTailEr_dyadic hdy (by omega : k ≤ m + 4),
          show m + 4 = (m + 2) + 2 by omega, pow_add (2 : ℝ)⁻¹ (m + 2) 2,
          hpow1] at hc_err_expand
        nlinarith
      have hv_ne_6 : v ≠ m + 6 := by
        intro hv_eq
        rw [hu2, hv_eq, show m + 3 - 1 = m + 2 by omega, show m + 6 - 1 = m + 5 by omega,
          natIntervalEr_pair_dyadic hdy hkm,
          natIntervalEr_triple_dyadic hdy (by omega : k ≤ m + 3),
          natTailEr_dyadic hdy (by omega : k ≤ m + 6),
          show m + 3 + 1 = (m + 2) + 2 by omega,
          show m + 6 = (m + 2) + 4 by omega,
          pow_add (2 : ℝ)⁻¹ (m + 2) 2, pow_add (2 : ℝ)⁻¹ (m + 2) 4, hpow1] at hc_err_expand
        nlinarith
      have hv_le_6 : v ≤ m + 6 := by
        by_contra hgt
        have hce := hc_err_expand
        rw [hu2] at hce
        have hmono := natIntervalEr_mono hp (by omega : 1 ≤ m + 3) le_rfl
          (by omega : m + 3 ≤ m + 6) (by omega : m + 6 ≤ v - 1)
        rw [natIntervalEr_quad_dyadic hdy (by omega : k ≤ m + 3),
          show m + 3 + 2 = (m + 2) + 3 by omega,
          pow_add (2 : ℝ)⁻¹ (m + 2) 3] at hmono
        have hpair : natIntervalEr p (m + 1) (m + 3 - 1) = (2 : ℝ)⁻¹ ^ (m + 1) / 3 := by
          rw [show m + 3 - 1 = m + 2 by omega, natIntervalEr_pair_dyadic hdy hkm]
        rw [hpow1] at hpair
        have hnonneg3 : 0 ≤ natTailEr p v := natTailEr_nonneg hp v
        nlinarith
      omega
  rcases huv_cases with ⟨hu1, hv1⟩ | ⟨hu2, hv2⟩
  · have hc_eq_A : c = dyadicTailCutpointsA (m + 3) := by
      ext i
      simp only [dyadicTailCutpointsA_def]
      rw [show m + 3 - 2 = m + 1 by omega]
      split_ifs with hi1
      · by_cases him : i.1 ≤ m
        · exact hc_pref i him
        · have hi_eq : i = ⟨m + 1, by omega⟩ := Fin.ext (by simp; omega)
          rw [hi_eq, hu_def, hu1]
      · have hi_eq : i = ⟨m + 2, by omega⟩ := Fin.ext (by simp; omega)
        rw [hi_eq]
        exact hv_def.trans hv1
    have hq_val : quantizationError (m + 3) (natPosMeasure p) =
        (4 / 3 : ℝ) * (2 : ℝ)⁻¹ ^ (m + 2) := by
      have herr := dyadicTailCutpointsA_error hk hdy hn
      rw [show m + 3 - 1 = m + 2 by omega] at herr
      rw [hq_eq, hc_eq_A, herr]
    have ha_m : a ⟨m, by omega⟩ = (m + 1 : ℝ) := by
      rw [(hmeans_block ⟨m, by omega⟩ (by simp)).1, hc_m, hu_def, hu1,
        show m + 2 - 1 = m + 1 by omega, natIntervalAv_self hp (by omega)]
      push_cast; ring
    have ha_m1 : a ⟨m + 1, by omega⟩ = natIntervalAv p (m + 2) (m + 3) := by
      rw [(hmeans_block ⟨m + 1, by omega⟩ (by simp)).1, hu_def, hu1, hv_def, hv1,
        show m + 4 - 1 = m + 3 by omega]
    have ha_m2 : a ⟨m + 2, by omega⟩ = natTailAv p (m + 4) := by
      have hlast : (⟨m + 3 - 1, Nat.sub_lt (by omega : 1 ≤ m + 3) zero_lt_one⟩ :
          Fin (m + 3)) = ⟨m + 2, by omega⟩ := rfl
      rw [← hlast, hmeans_tail, hlast, hv_def, hv1]
    have hset_eq : α =
        Finset.univ.image (natCutpointMeans p (m + 3) (dyadicTailCutpointsA (m + 3))) := by
      rw [← hα]
      congr 1
      ext i
      by_cases hi : i.1 + 1 < m + 3
      · rw [(hmeans_block i hi).1, natCutpointMeans_of_lt _ hi]
        exact congrArg₂ (natIntervalAv p) (congrFun hc_eq_A i)
          (congrArg (· - 1) (congrFun hc_eq_A ⟨i.1 + 1, hi⟩))
      · have hi_eq : i = ⟨m + 3 - 1, Nat.sub_lt (by omega : 1 ≤ m + 3) zero_lt_one⟩ :=
          Fin.ext (by simp; omega)
        rw [hi_eq, hmeans_tail, natCutpointMeans_last (by omega : 1 ≤ m + 3)]
        exact congrArg (natTailAv p) (congrFun hc_eq_A _)
    refine ⟨hq_val, Or.inl ⟨?_, ha_m1, ha_m2⟩, Or.inl hset_eq⟩
    rw [ha_m]; push_cast; ring
  · have hc_eq_B : c = dyadicTailCutpointsB (m + 3) := by
      ext i
      simp only [dyadicTailCutpointsB_def]
      rw [show m + 3 - 2 = m + 1 by omega]
      split_ifs with hi1 hi2
      · exact hc_pref i hi1
      · have hi_eq : i = ⟨m + 1, by omega⟩ := Fin.ext (by simp; omega)
        rw [hi_eq]
        exact hu_def.trans hu2
      · have hi_eq : i = ⟨m + 2, by omega⟩ := Fin.ext (by simp; omega)
        rw [hi_eq]
        exact hv_def.trans hv2
    have hq_val : quantizationError (m + 3) (natPosMeasure p) =
        (4 / 3 : ℝ) * (2 : ℝ)⁻¹ ^ (m + 2) := by
      have herr := dyadicTailCutpointsB_error hk hdy hn
      rw [show m + 3 - 1 = m + 2 by omega] at herr
      rw [hq_eq, hc_eq_B, herr]
    have ha_m : a ⟨m, by omega⟩ = natIntervalAv p (m + 1) (m + 2) := by
      rw [(hmeans_block ⟨m, by omega⟩ (by simp)).1, hc_m, hu_def, hu2,
        show m + 3 - 1 = m + 2 by omega]
    have ha_m1 : a ⟨m + 1, by omega⟩ = natIntervalAv p (m + 3) (m + 4) := by
      rw [(hmeans_block ⟨m + 1, by omega⟩ (by simp)).1, hu_def, hu2, hv_def, hv2,
        show m + 5 - 1 = m + 4 by omega]
    have ha_m2 : a ⟨m + 2, by omega⟩ = natTailAv p (m + 5) := by
      have hlast : (⟨m + 3 - 1, Nat.sub_lt (by omega : 1 ≤ m + 3) zero_lt_one⟩ :
          Fin (m + 3)) = ⟨m + 2, by omega⟩ := rfl
      rw [← hlast, hmeans_tail, hlast, hv_def, hv2]
    have hset_eq : α =
        Finset.univ.image (natCutpointMeans p (m + 3) (dyadicTailCutpointsB (m + 3))) := by
      rw [← hα]
      congr 1
      ext i
      by_cases hi : i.1 + 1 < m + 3
      · rw [(hmeans_block i hi).1, natCutpointMeans_of_lt _ hi]
        exact congrArg₂ (natIntervalAv p) (congrFun hc_eq_B i)
          (congrArg (· - 1) (congrFun hc_eq_B ⟨i.1 + 1, hi⟩))
      · have hi_eq : i = ⟨m + 3 - 1, Nat.sub_lt (by omega : 1 ≤ m + 3) zero_lt_one⟩ :=
          Fin.ext (by simp; omega)
        rw [hi_eq, hmeans_tail, natCutpointMeans_last (by omega : 1 ≤ m + 3)]
        exact congrArg (natTailAv p) (congrFun hc_eq_B _)
    exact ⟨hq_val, Or.inr ⟨ha_m, ha_m1, ha_m2⟩, Or.inr hset_eq⟩

/-- Converse optimality for the two dyadic-tail candidate sets: whenever `1 ≤ k`, `n ≥ k + 2`,
and `quantizationError n (natPosMeasure p) = (4 / 3) * 2⁻¹ ^ (n - 1)`, both
`Finset.univ.image (natCutpointMeans p n (dyadicTailCutpointsA n))` and
`Finset.univ.image (natCutpointMeans p n (dyadicTailCutpointsB n))` are optimal sets of
`n`-means. -/
theorem isOptimalNMeans_dyadicTailCandidates {p : ℕ → ℝ} (hp : IsPosNatPMF p) {k n : ℕ}
    (hk : 1 ≤ k) (hdy : ∀ j : ℕ, k ≤ j → p j = (2 : ℝ)⁻¹ ^ j) (hn : k + 2 ≤ n)
    (hq : quantizationError n (natPosMeasure p) = (4 / 3 : ℝ) * (2 : ℝ)⁻¹ ^ (n - 1)) :
    IsOptimalNMeans n (natPosMeasure p)
        (Finset.univ.image (natCutpointMeans p n (dyadicTailCutpointsA n))) ∧
      IsOptimalNMeans n (natPosMeasure p)
        (Finset.univ.image (natCutpointMeans p n (dyadicTailCutpointsB n))) := by
  have hsq := summable_mul_sq_of_eventually_dyadic hdy
  refine ⟨isOptimalNMeans_natCutpointMeans hp hsq (by omega : 1 ≤ n)
      (dyadicTailCutpointsA_zero (by omega)) (dyadicTailCutpointsA_strictMono (by omega))
      (dyadicTailCutpointsA_sep hp hk hdy hn)
      (hq.trans (dyadicTailCutpointsA_error hk hdy hn).symm),
    isOptimalNMeans_natCutpointMeans hp hsq (by omega : 1 ≤ n)
      (dyadicTailCutpointsB_zero (by omega)) (dyadicTailCutpointsB_strictMono (by omega))
      (dyadicTailCutpointsB_sep hp hk hdy hn)
      (hq.trans (dyadicTailCutpointsB_error hk hdy hn).symm)⟩

end Papers.arxiv_2305_02372
