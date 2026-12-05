module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ira W. Herbst, Jesper Møller, Anne Marie Svane,
"The asymptotic distribution of the remainder in a certain base-β expansion",
arXiv:2312.09652, https://arxiv.org/abs/2312.09652.
Original paper copyright (c) 2023 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2312_09652.Defs

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Admissible Block Partitions and Fibonacci Counts at the Golden Ratio

Formalization of Section 2 of Herbst, Møller, and Svane (2023):
the lexicographic order on $\Omega_n$, endpoints and successor blocks (Lemma `\ref{l:2a}`),
the disjoint partition of $[0, 1)$ by $\{I_{n, J} : J \in \Omega_n\}$, the Fibonacci counts
$N_1(n) = b_n$, $N_0(n) = b_{n+1}$, $N(n) = b_{n+2}$ and Binet's formula (Lemma `\ref{l:3}`),
and the affine action of $T_\varphi^n$ on each partition interval $I_{n, J}$.

## Main declarations

- **Lexicographic order and successor block**: `blockLexLt`, `blockLexLt_def`, `blockLexLt_iff`,
  `blockLexLt_irrefl`, `blockLexLt_trans`, `blockLexLt_trichotomous`, `extendIndexSet`,
  `nextGoldenBlock`, `nextGoldenBlock_mem_omegaFinset`, `blockLexLt_nextGoldenBlock`,
  `nextGoldenBlock_minimal`.
- **Lemma 2.1 and interval partition**: `blockEndpoint_maxBlock_add_length`,
  `maxBlock_isGreatest`, `blockEndpoint_nextGoldenBlock`, `blockLexLt_iff_blockEndpoint_lt`,
  `injOn_blockEndpoint`, `blockInterval_subset_Ico`, `pairwiseDisjoint_blockInterval`,
  `biUnion_blockInterval_eq_Ico`, `sum_volume_real_blockInterval`.
- **Lemma 2.2 and Binet asymptotics**: `fib_eq_goldenRatio`,
  `omegaSubCount_one_eq_fib`, `omegaSubCount_zero_eq_fib`, `omegaCount_eq_fib`,
  `abs_inv_pow_mul_omegaCount_sub`, `abs_inv_pow_mul_omegaSubCount_zero_sub`.
- **Iterate of $T_\varphi$ on block intervals**: `iterate_betaMap_eq_on_blockInterval`,
  `Ico_subset_inter_preimage_iterate_betaMap_Iic`, `inter_preimage_iterate_betaMap_Iic_subset_Icc`.

## Source correspondence (`main.tex`)

- `\label{l:2a}`, `\label{e:J'}`: `blockEndpoint_maxBlock_add_length`,
  `maxBlock_isGreatest`, `blockEndpoint_nextGoldenBlock`, `blockLexLt_iff_blockEndpoint_lt`,
  `injOn_blockEndpoint`, `blockInterval_subset_Ico`, `pairwiseDisjoint_blockInterval`,
  `biUnion_blockInterval_eq_Ico`.
- `\label{l:3}`, `\label{e:fib}`: `fib_eq_goldenRatio`,
  `omegaSubCount_one_eq_fib`, `omegaSubCount_zero_eq_fib`, `omegaCount_eq_fib`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2312_09652

open MeasureTheory Set
open scoped BigOperators

section GoldenAlgebra

private lemma goldenRatio_inv_eq_sub_one : Real.goldenRatio⁻¹ = Real.goldenRatio - 1 :=
  inv_eq_of_mul_eq_one_right <| by
    calc Real.goldenRatio * (Real.goldenRatio - 1)
        = Real.goldenRatio ^ 2 - Real.goldenRatio := by ring
      _ = 1 := by rw [Real.goldenRatio_sq]; ring

private lemma goldenRatio_inv_pos : 0 < Real.goldenRatio⁻¹ := inv_pos.mpr Real.goldenRatio_pos

private lemma goldenRatio_inv_lt_one : Real.goldenRatio⁻¹ < 1 :=
  inv_lt_one_of_one_lt₀ Real.one_lt_goldenRatio

private lemma one_lt_two_mul_goldenRatio_inv : 1 < 2 * Real.goldenRatio⁻¹ := by
  have hlt2 : Real.goldenRatio < 2 := Real.goldenRatio_lt_two
  have h1 : (1 : ℝ) = Real.goldenRatio * Real.goldenRatio⁻¹ :=
    (mul_inv_cancel₀ Real.goldenRatio_ne_zero).symm
  nlinarith [goldenRatio_inv_pos]

private lemma goldenRatio_inv_sq_add_inv : Real.goldenRatio⁻¹ ^ 2 + Real.goldenRatio⁻¹ = 1 := by
  rw [goldenRatio_inv_eq_sub_one]
  calc (Real.goldenRatio - 1) ^ 2 + (Real.goldenRatio - 1)
      = Real.goldenRatio ^ 2 - Real.goldenRatio := by ring
    _ = 1 := by rw [Real.goldenRatio_sq]; ring

private lemma goldenRatio_inv_pow_add_succ (k : ℕ) :
    Real.goldenRatio⁻¹ ^ (k + 2) + Real.goldenRatio⁻¹ ^ (k + 1) = Real.goldenRatio⁻¹ ^ k := by
  have hsq := goldenRatio_inv_sq_add_inv
  generalize Real.goldenRatio⁻¹ = r at hsq ⊢
  calc r ^ (k + 2) + r ^ (k + 1) = r ^ k * (r ^ 2 + r) := by ring
    _ = r ^ k := by rw [hsq, mul_one]

private lemma sum_goldenRatio_inv_even_step (a m : ℕ) :
    ∑ r ∈ Finset.range m, Real.goldenRatio⁻¹ ^ (a + 1 + 2 * r) =
      Real.goldenRatio⁻¹ ^ a - Real.goldenRatio⁻¹ ^ (a + 2 * m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    have hstep : Real.goldenRatio⁻¹ ^ (a + 2 * (m + 1)) +
        Real.goldenRatio⁻¹ ^ (a + 1 + 2 * m) = Real.goldenRatio⁻¹ ^ (a + 2 * m) := by
      simpa [Nat.add_assoc, Nat.mul_add, Nat.add_comm, Nat.add_left_comm] using
        goldenRatio_inv_pow_add_succ (a + 2 * m)
    linarith

private lemma goldenConj_eq_neg_inv : Real.goldenConj = -Real.goldenRatio⁻¹ := by
  rw [Real.goldenConj, goldenRatio_inv_eq_sub_one, Real.goldenRatio]
  ring

end GoldenAlgebra

section LexicographicOrder

/-- Strict lexicographic order $J \prec J'$ on length-$n$ natural-number words. -/
def blockLexLt (n : ℕ) (J J' : Fin n → ℕ) : Prop :=
  ∃ i : Fin n, (∀ k : Fin n, k < i → J k = J' k) ∧ J i < J' i

lemma blockLexLt_def (n : ℕ) (J J' : Fin n → ℕ) :
    blockLexLt n J J' = ∃ i : Fin n, (∀ k : Fin n, k < i → J k = J' k) ∧ J i < J' i := rfl

lemma blockLexLt_iff {n : ℕ} {J J' : Fin n → ℕ} :
    blockLexLt n J J' ↔ ∃ i : Fin n, (∀ k : Fin n, k < i → J k = J' k) ∧ J i < J' i := .rfl

lemma blockLexLt_irrefl (n : ℕ) (J : Fin n → ℕ) : ¬ blockLexLt n J J := by
  rintro ⟨i, _, hlt⟩; exact Nat.lt_irrefl _ hlt

lemma blockLexLt_trans {n : ℕ} {J₁ J₂ J₃ : Fin n → ℕ}
    (h12 : blockLexLt n J₁ J₂) (h23 : blockLexLt n J₂ J₃) : blockLexLt n J₁ J₃ := by
  rcases h12 with ⟨i₁, heq1, hlt1⟩
  rcases h23 with ⟨i₂, heq2, hlt2⟩
  rcases lt_trichotomy i₁ i₂ with hi | rfl | hi
  · refine ⟨i₁, fun k hk ↦ (heq1 k hk).trans (heq2 k (hk.trans hi)), ?_⟩
    rw [← heq2 i₁ hi]; exact hlt1
  · exact ⟨i₁, fun k hk ↦ (heq1 k hk).trans (heq2 k hk), hlt1.trans hlt2⟩
  · refine ⟨i₂, fun k hk ↦ (heq1 k (hk.trans hi)).trans (heq2 k hk), ?_⟩
    rw [heq1 i₂ hi]; exact hlt2

lemma blockLexLt_trichotomous (n : ℕ) (J J' : Fin n → ℕ) :
    blockLexLt n J J' ∨ J = J' ∨ blockLexLt n J' J := by
  by_cases h : J = J'
  · exact .inr (.inl h)
  · have hex : ∃ i : Fin n, J i ≠ J' i := by
      by_contra hall; push Not at hall; exact h (funext hall)
    classical
    let i₀ := Finset.min' (Finset.univ.filter fun i : Fin n ↦ J i ≠ J' i)
      (by rcases hex with ⟨i, hi⟩; exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩)
    have hi₀_mem : i₀ ∈ Finset.univ.filter fun i : Fin n ↦ J i ≠ J' i := Finset.min'_mem _ _
    have hi₀_ne : J i₀ ≠ J' i₀ := (Finset.mem_filter.mp hi₀_mem).2
    have hmin : ∀ k : Fin n, k < i₀ → J k = J' k := by
      intro k hk; by_contra hne
      have hk_mem : k ∈ Finset.univ.filter fun i : Fin n ↦ J i ≠ J' i :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
      exact not_le.mpr hk (Finset.min'_le _ k hk_mem)
    rcases lt_or_gt_of_ne hi₀_ne with hlt | hgt
    · exact .inl ⟨i₀, hmin, hlt⟩
    · exact .inr (.inr ⟨i₀, fun k hk ↦ (hmin k hk).symm, hgt⟩)

private noncomputable def rightEndpoint (n : ℕ) (J : Fin n → ℕ) : ℝ :=
  if hn : 0 < n then
    let jn : ℝ := (J ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ : ℝ)
    blockEndpoint n J + jn * Real.goldenRatio⁻¹ ^ (n + 1) + (1 - jn) * Real.goldenRatio⁻¹ ^ n
  else 1

private lemma blockInterval_eq_Ico_rightEndpoint (n : ℕ) (J : Fin n → ℕ) :
    blockInterval n J = Set.Ico (blockEndpoint n J) (rightEndpoint n J) := by
  rw [blockInterval_def, rightEndpoint]
  split_ifs with hn
  · rfl
  · have hn0 : n = 0 := Nat.eq_zero_of_not_pos hn
    subst hn0; simp [blockEndpoint_def]

private lemma blockEndpoint_lt_rightEndpoint {n : ℕ} {J : Fin n → ℕ} (hJ : J ∈ omegaFinset n) :
    blockEndpoint n J < rightEndpoint n J := by
  rw [rightEndpoint]
  split_ifs with hn
  · dsimp only
    rcases (mem_omegaFinset_iff.mp hJ).1 ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ with h0 | h1
    · rw [h0]; simp only [Nat.cast_zero, zero_mul, sub_zero, one_mul, add_zero]
      exact lt_add_of_pos_right _ (pow_pos goldenRatio_inv_pos n)
    · rw [h1]; simp only [Nat.cast_one, one_mul, sub_self, zero_mul, add_zero]
      exact lt_add_of_pos_right _ (pow_pos goldenRatio_inv_pos (n + 1))
  · have hn0 : n = 0 := Nat.eq_zero_of_not_pos hn
    subst hn0; simp [blockEndpoint_def]

private lemma rightEndpoint_le_one :
    ∀ (n : ℕ) (J : Fin n → ℕ), J ∈ omegaFinset n → rightEndpoint n J ≤ 1
  | 0, _, _ => by simp [rightEndpoint]
  | 1, J, hJ => by
    rw [rightEndpoint, dite_eq_left Nat.zero_lt_one]
    dsimp only
    rw [blockEndpoint_def, Fin.sum_univ_one]
    have hidx : (⟨1 - 1, Nat.sub_lt Nat.zero_lt_one zero_lt_one⟩ : Fin 1) = 0 := rfl
    rw [hidx]
    rcases (mem_omegaFinset_iff.mp hJ).1 0 with h0 | h1
    · rw [h0]; simp only [Fin.val_zero, zero_add, Nat.cast_zero, zero_mul, sub_zero, one_mul,
        add_zero, pow_one]
      exact goldenRatio_inv_lt_one.le
    · rw [h1]; simp only [Fin.val_zero, zero_add, Nat.cast_one, one_mul, pow_one, sub_self,
        zero_mul, add_zero]
      have hsq := goldenRatio_inv_sq_add_inv
      linarith
  | m + 2, J, hJ => by
    let J' : Fin (m + 1) → ℕ := fun i ↦ J i.castSucc
    have hJ' : J' ∈ omegaFinset (m + 1) := by
      rw [mem_omegaFinset_iff, isGoldenBlock_iff] at hJ ⊢
      exact ⟨fun i ↦ hJ.1 i.castSucc, fun i j hij ↦
        hJ.2 i.castSucc j.castSucc (congrArg Nat.succ hij |> Nat.succ.inj)⟩
    have ih := rightEndpoint_le_one (m + 1) J' hJ'
    rw [rightEndpoint, dite_eq_left (Nat.zero_lt_succ m)] at ih
    rw [rightEndpoint, dite_eq_left (Nat.zero_lt_succ (m + 1))]
    dsimp only at ih ⊢
    rw [blockEndpoint_succ]
    dsimp only [J'] at ih
    have hidx1 : (⟨m + 1 - 1, Nat.sub_lt (Nat.zero_lt_succ m) zero_lt_one⟩ : Fin (m + 1)).castSucc =
        ⟨m, by omega⟩ := rfl
    have hidx2 : (⟨m + 2 - 1, Nat.sub_lt (Nat.zero_lt_succ (m + 1)) zero_lt_one⟩ : Fin (m + 2)) =
        Fin.last (m + 1) := rfl
    rw [hidx1] at ih
    rw [hidx2]
    rcases (mem_omegaFinset_iff.mp hJ).1 ⟨m, by omega⟩ with hm0 | hm1
    · rw [hm0] at ih
      simp only [Nat.cast_zero, zero_mul, sub_zero, one_mul, add_zero] at ih
      rcases (mem_omegaFinset_iff.mp hJ).1 (Fin.last (m + 1)) with hl0 | hl1
      · rw [hl0]
        simp only [Nat.cast_zero, zero_mul, add_zero, sub_zero, one_mul]
        have hpow : Real.goldenRatio⁻¹ ^ (m + 2) ≤ Real.goldenRatio⁻¹ ^ (m + 1) :=
          pow_le_pow_of_le_one goldenRatio_inv_pos.le goldenRatio_inv_lt_one.le (Nat.le_succ _)
        linarith
      · rw [hl1]
        simp only [Nat.cast_one, one_mul, sub_self, zero_mul, add_zero]
        have hstep := goldenRatio_inv_pow_add_succ (m + 1)
        linarith
    · have hadj := (mem_omegaFinset_iff.mp hJ).2 ⟨m, by omega⟩ (Fin.last (m + 1)) rfl
      rw [hm1, one_mul] at hadj
      rw [hm1] at ih
      simp only [Nat.cast_one, one_mul, sub_self, zero_mul, add_zero] at ih
      rw [hadj]
      simp only [Nat.cast_zero, zero_mul, add_zero, sub_zero, one_mul]
      linarith

/-- Equation `\eqref{e:lnhatJ}` of Lemma `\ref{l:2a}`: the maximal block $\hat J \in \Omega_n$
reaches right endpoint $1$. -/
theorem blockEndpoint_maxBlock_add_length {n : ℕ} (hn : 1 ≤ n) :
    blockEndpoint n (maxBlock n) +
      (maxBlock n ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ : ℝ) * Real.goldenRatio⁻¹ ^ (n + 1) +
      (1 - (maxBlock n ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ : ℝ)) * Real.goldenRatio⁻¹ ^ n = 1 := by
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hlast : maxBlock (m + m) ⟨m + m - 1, Nat.sub_lt hn zero_lt_one⟩ = 0 := by
      rw [maxBlock_apply]; exact ite_eq_right (by dsimp; omega)
    have hsum : blockEndpoint (m + m) (maxBlock (m + m)) = 1 - Real.goldenRatio⁻¹ ^ (m + m) := by
      rw [blockEndpoint_def]
      have hsplit : ∑ i : Fin (m + m), (maxBlock (m + m) i : ℝ) * Real.goldenRatio⁻¹ ^ (i.1 + 1) =
          ∑ r ∈ Finset.range m, Real.goldenRatio⁻¹ ^ (1 + 2 * r) := by
        rw [← Fin.sum_univ_eq_sum_range]
        have hfilt : ∑ i : Fin (m + m),
            (maxBlock (m + m) i : ℝ) * Real.goldenRatio⁻¹ ^ (i.1 + 1) =
            ∑ i ∈ Finset.univ.filter (fun i : Fin (m + m) ↦ i.1 % 2 = 0),
              (maxBlock (m + m) i : ℝ) * Real.goldenRatio⁻¹ ^ (i.1 + 1) := by
          symm
          refine Finset.sum_filter_of_ne fun i _ hi ↦ ?_
          by_contra hodd
          apply hi
          rw [maxBlock_apply, ite_eq_right hodd]
          simp
        rw [hfilt]
        refine Finset.sum_bij
          (fun (i : Fin (m + m)) _ ↦ (⟨i.1 / 2, by have := i.2; omega⟩ : Fin m))
          (fun _ _ ↦ Finset.mem_univ _)
          (fun i₁ hi₁ i₂ hi₂ h ↦ by
            have he1 := (Finset.mem_filter.mp hi₁).2
            have he2 := (Finset.mem_filter.mp hi₂).2
            have hv := congrArg Fin.val h; dsimp at hv
            exact Fin.ext (by omega))
          (fun r _ ↦ ⟨⟨2 * r.1, by have := r.2; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
            Fin.ext (by dsimp; omega)⟩)
          (fun i hi ↦ by
            have hev := (Finset.mem_filter.mp hi).2
            rw [maxBlock_apply, ite_eq_left hev]
            simp only [Nat.cast_one, one_mul]
            congr 1; omega)
      rw [hsplit, sum_goldenRatio_inv_even_step 0 m]
      simp [two_mul]
    rw [hsum, hlast]; simp
  · have hlast : maxBlock (2 * m + 1) ⟨2 * m + 1 - 1, Nat.sub_lt hn zero_lt_one⟩ = 1 := by
      rw [maxBlock_apply]; exact ite_eq_left (by dsimp; omega)
    have hsum : blockEndpoint (2 * m + 1) (maxBlock (2 * m + 1)) =
        1 - Real.goldenRatio⁻¹ ^ (2 * m + 2) := by
      rw [blockEndpoint_def]
      have hsplit : ∑ i : Fin (2 * m + 1),
          (maxBlock (2 * m + 1) i : ℝ) * Real.goldenRatio⁻¹ ^ (i.1 + 1) =
          ∑ r ∈ Finset.range (m + 1), Real.goldenRatio⁻¹ ^ (1 + 2 * r) := by
        rw [← Fin.sum_univ_eq_sum_range]
        have hfilt : ∑ i : Fin (2 * m + 1),
            (maxBlock (2 * m + 1) i : ℝ) * Real.goldenRatio⁻¹ ^ (i.1 + 1) =
            ∑ i ∈ Finset.univ.filter (fun i : Fin (2 * m + 1) ↦ i.1 % 2 = 0),
              (maxBlock (2 * m + 1) i : ℝ) * Real.goldenRatio⁻¹ ^ (i.1 + 1) := by
          symm
          refine Finset.sum_filter_of_ne fun i _ hi ↦ ?_
          by_contra hodd
          apply hi
          rw [maxBlock_apply, ite_eq_right hodd]
          simp
        rw [hfilt]
        refine Finset.sum_bij
          (fun (i : Fin (2 * m + 1)) _ ↦ (⟨i.1 / 2, by have := i.2; omega⟩ : Fin (m + 1)))
          (fun _ _ ↦ Finset.mem_univ _)
          (fun i₁ hi₁ i₂ hi₂ h ↦ by
            have he1 := (Finset.mem_filter.mp hi₁).2
            have he2 := (Finset.mem_filter.mp hi₂).2
            have hv := congrArg Fin.val h; dsimp at hv
            exact Fin.ext (by omega))
          (fun r _ ↦ ⟨⟨2 * r.1, by have := r.2; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
            Fin.ext (by dsimp; omega)⟩)
          (fun i hi ↦ by
            have hev := (Finset.mem_filter.mp hi).2
            rw [maxBlock_apply, ite_eq_left hev]
            simp only [Nat.cast_one, one_mul]
            congr 1; omega)
      rw [hsplit, sum_goldenRatio_inv_even_step 0 (m + 1)]
      simp [Nat.mul_add]
    rw [hsum, hlast]; simp

private lemma rightEndpoint_maxBlock (n : ℕ) : rightEndpoint n (maxBlock n) = 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [rightEndpoint]
  · rw [rightEndpoint, dite_eq_left hn]
    exact blockEndpoint_maxBlock_add_length hn

private lemma rightEndpoint_le_blockEndpoint_of_blockLexLt :
    ∀ {n : ℕ} {J J' : Fin n → ℕ},
      J ∈ omegaFinset n → J' ∈ omegaFinset n → blockLexLt n J J' →
      rightEndpoint n J ≤ blockEndpoint n J'
  | 0, _, _, _, _, ⟨i, _, _⟩ => Fin.elim0 i
  | m + 1, J, J', hJ, hJ', ⟨i, heq, hlt⟩ => by
    rcases eq_or_ne i 0 with rfl | hi0
    · have hJ0 : J 0 = 0 := by
        rcases (mem_omegaFinset_iff.mp hJ).1 0 with h0 | h1
        · exact h0
        · rcases (mem_omegaFinset_iff.mp hJ').1 0 with h'0 | h'1 <;> omega
      have hJ'0 : J' 0 = 1 := by
        rcases (mem_omegaFinset_iff.mp hJ').1 0 with h'0 | h'1 <;> omega
      let Jtail : Fin m → ℕ := fun r ↦ J r.succ
      have hJtail : Jtail ∈ omegaFinset m := by
        rw [mem_omegaFinset_iff, isGoldenBlock_iff] at hJ ⊢
        exact ⟨fun r ↦ hJ.1 r.succ, fun r₁ r₂ hr ↦
          hJ.2 r₁.succ r₂.succ (congrArg Nat.succ hr)⟩
      have htail_le : rightEndpoint m Jtail ≤ 1 := rightEndpoint_le_one m Jtail hJtail
      have hscale : rightEndpoint (m + 1) J = Real.goldenRatio⁻¹ * rightEndpoint m Jtail := by
        rcases Nat.eq_zero_or_pos m with rfl | hm
        · rw [rightEndpoint, dite_eq_left Nat.zero_lt_one,
            rightEndpoint, dite_eq_right (Nat.lt_irrefl 0),
            blockEndpoint_def, Fin.sum_univ_one]
          have hidx : (⟨0 + 1 - 1, Nat.sub_lt Nat.zero_lt_one zero_lt_one⟩ : Fin 1) = 0 := rfl
          dsimp only
          rw [hidx, hJ0]
          simp [pow_one]
        · rw [rightEndpoint, dite_eq_left (Nat.zero_lt_succ m), rightEndpoint, dite_eq_left hm]
          have hsum : blockEndpoint (m + 1) J = Real.goldenRatio⁻¹ * blockEndpoint m Jtail := by
            rw [blockEndpoint_def, Fin.sum_univ_succ, hJ0, blockEndpoint_def, Finset.mul_sum]
            simp only [Fin.val_zero, zero_add, Nat.cast_zero, zero_mul, Fin.val_succ, Jtail]
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            rw [pow_succ']; ring
          have hlast_eq : (⟨m + 1 - 1, Nat.sub_lt (Nat.zero_lt_succ m) zero_lt_one⟩ : Fin (m + 1)) =
              (⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ : Fin m).succ :=
            Fin.ext (by dsimp; omega)
          dsimp only
          rw [hsum, hlast_eq]
          dsimp only [Jtail]
          rw [pow_succ', pow_succ']
          ring
      have hJ'_ge : Real.goldenRatio⁻¹ ≤ blockEndpoint (m + 1) J' := by
        rw [blockEndpoint_def, Fin.sum_univ_succ, hJ'0]
        simp only [Fin.val_zero, zero_add, Nat.cast_one, one_mul, pow_one]
        exact le_add_of_nonneg_right (Finset.sum_nonneg fun r _ ↦
          mul_nonneg (Nat.cast_nonneg _) (pow_nonneg goldenRatio_inv_pos.le _))
      calc rightEndpoint (m + 1) J
          = Real.goldenRatio⁻¹ * rightEndpoint m Jtail := hscale
        _ ≤ Real.goldenRatio⁻¹ * 1 := mul_le_mul_of_nonneg_left htail_le goldenRatio_inv_pos.le
        _ = Real.goldenRatio⁻¹ := mul_one _
        _ ≤ blockEndpoint (m + 1) J' := hJ'_ge
    · have hi_ne : i.1 ≠ 0 := fun h ↦ hi0 (Fin.ext h)
      obtain ⟨i', rfl⟩ : ∃ i' : Fin m, i = i'.succ :=
        ⟨⟨i.1 - 1, by have := i.2; omega⟩, Fin.ext (by dsimp; omega)⟩
      let Jtail : Fin m → ℕ := fun r ↦ J r.succ
      let J'tail : Fin m → ℕ := fun r ↦ J' r.succ
      have hJtail : Jtail ∈ omegaFinset m := by
        rw [mem_omegaFinset_iff, isGoldenBlock_iff] at hJ ⊢
        exact ⟨fun r ↦ hJ.1 r.succ, fun r₁ r₂ hr ↦
          hJ.2 r₁.succ r₂.succ (congrArg Nat.succ hr)⟩
      have hJ'tail : J'tail ∈ omegaFinset m := by
        rw [mem_omegaFinset_iff, isGoldenBlock_iff] at hJ' ⊢
        exact ⟨fun r ↦ hJ'.1 r.succ, fun r₁ r₂ hr ↦
          hJ'.2 r₁.succ r₂.succ (congrArg Nat.succ hr)⟩
      have hlex_tail : blockLexLt m Jtail J'tail :=
        ⟨i', fun r hr ↦ heq r.succ (Fin.succ_lt_succ_iff.mpr hr), hlt⟩
      have ih := rightEndpoint_le_blockEndpoint_of_blockLexLt hJtail hJ'tail hlex_tail
      have h0 : J 0 = J' 0 := heq 0 (Fin.succ_pos i')
      have hm : 0 < m := Fin.pos i'
      rw [rightEndpoint, dite_eq_left (Nat.zero_lt_succ m)]
      rw [rightEndpoint, dite_eq_left hm] at ih
      have hsum1 : blockEndpoint (m + 1) J =
          (J 0 : ℝ) * Real.goldenRatio⁻¹ + Real.goldenRatio⁻¹ * blockEndpoint m Jtail := by
        rw [blockEndpoint_def, Fin.sum_univ_succ, blockEndpoint_def, Finset.mul_sum]
        simp only [Fin.val_zero, zero_add, pow_one, Fin.val_succ, Jtail]
        congr 1; refine Finset.sum_congr rfl fun r _ ↦ ?_; rw [pow_succ']; ring
      have hsum2 : blockEndpoint (m + 1) J' =
          (J' 0 : ℝ) * Real.goldenRatio⁻¹ + Real.goldenRatio⁻¹ * blockEndpoint m J'tail := by
        rw [blockEndpoint_def, Fin.sum_univ_succ, blockEndpoint_def, Finset.mul_sum]
        simp only [Fin.val_zero, zero_add, pow_one, Fin.val_succ, J'tail]
        congr 1; refine Finset.sum_congr rfl fun r _ ↦ ?_; rw [pow_succ']; ring
      let lastIdx : Fin (m + 1) := (⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ : Fin m).succ
      have hlast_eq : (⟨m + 1 - 1, Nat.sub_lt (Nat.zero_lt_succ m) zero_lt_one⟩ : Fin (m + 1)) =
          lastIdx := Fin.ext (by dsimp [lastIdx]; omega)
      dsimp only at ih ⊢
      rw [hsum1, hsum2, h0, hlast_eq]
      dsimp only [Jtail]
      have hleft : (J' 0 : ℝ) * Real.goldenRatio⁻¹ +
          Real.goldenRatio⁻¹ * blockEndpoint m Jtail +
          (J lastIdx : ℝ) * Real.goldenRatio⁻¹ ^ (m + 1 + 1) +
          (1 - (J lastIdx : ℝ)) * Real.goldenRatio⁻¹ ^ (m + 1) =
          (J' 0 : ℝ) * Real.goldenRatio⁻¹ +
            Real.goldenRatio⁻¹ * (blockEndpoint m Jtail +
              (J lastIdx : ℝ) * Real.goldenRatio⁻¹ ^ (m + 1) +
              (1 - (J lastIdx : ℝ)) * Real.goldenRatio⁻¹ ^ m) := by
        rw [pow_succ' _ (m + 1), pow_succ' _ m]; ring
      rw [hleft]
      gcongr

/-- Under the lexicographic order on $\Omega_n$, `maxBlock n` is the strict greatest element. -/
theorem maxBlock_isGreatest {n : ℕ} {J : Fin n → ℕ} (hJ : J ∈ omegaFinset n)
    (hne : J ≠ maxBlock n) : blockLexLt n J (maxBlock n) := by
  rcases blockLexLt_trichotomous n J (maxBlock n) with hlt | rfl | hgt
  · exact hlt
  · exact absurd rfl hne
  · exfalso
    have h1 := rightEndpoint_le_blockEndpoint_of_blockLexLt (maxBlock_mem_omegaFinset n) hJ hgt
    have h2 := rightEndpoint_maxBlock n
    have h3 := blockEndpoint_lt_rightEndpoint hJ
    have h4 := rightEndpoint_le_one n J hJ
    linarith

/-- Order isomorphism between $(\Omega_n, \prec)$ and $(L_{n, \Omega_n}, <)$ (Section 2,
`main.tex:142`). -/
theorem blockLexLt_iff_blockEndpoint_lt {n : ℕ} {J J' : Fin n → ℕ}
    (hJ : J ∈ omegaFinset n) (hJ' : J' ∈ omegaFinset n) :
    blockLexLt n J J' ↔ blockEndpoint n J < blockEndpoint n J' := by
  refine ⟨fun hlt ↦ (blockEndpoint_lt_rightEndpoint hJ).trans_le
    (rightEndpoint_le_blockEndpoint_of_blockLexLt hJ hJ' hlt), fun hlt ↦ ?_⟩
  rcases blockLexLt_trichotomous n J J' with h | rfl | h
  · exact h
  · exact absurd hlt (lt_irrefl _)
  · exfalso
    have h1 := rightEndpoint_le_blockEndpoint_of_blockLexLt hJ' hJ h
    have h2 := blockEndpoint_lt_rightEndpoint hJ'
    linarith

/-- Injectivity of the left-endpoint map $J \mapsto L_{n, J}$ on $\Omega_n$. -/
theorem injOn_blockEndpoint (n : ℕ) : Set.InjOn (blockEndpoint n) (omegaFinset n) := by
  intro J hJ J' hJ' heq
  rcases blockLexLt_trichotomous n J J' with h | rfl | h
  · exact absurd ((blockLexLt_iff_blockEndpoint_lt hJ hJ').mp h) (by rw [heq]; exact lt_irrefl _)
  · rfl
  · exact absurd ((blockLexLt_iff_blockEndpoint_lt hJ' hJ).mp h) (by rw [heq]; exact lt_irrefl _)

/-- Positions $i \in \mathrm{Fin}\,n$ where $J_i = 0$ and the preceding digit (if any) is $0$. -/
def extendIndexSet (n : ℕ) (J : Fin n → ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n ↦ J i = 0 ∧ ∀ (hi : 0 < i.1), J ⟨i.1 - 1, by omega⟩ = 0

private lemma extendIndexSet_nonempty {n : ℕ} {J : Fin n → ℕ} (hJ : J ∈ omegaFinset n)
    (hlt : blockLexLt n J (maxBlock n)) : (extendIndexSet n J).Nonempty := by
  rcases hlt with ⟨i, heq, hlti⟩
  have hJi : J i = 0 := by
    rcases (mem_omegaFinset_iff.mp hJ).1 i with h0 | h1
    · exact h0
    · have : maxBlock n i ≤ 1 := by rw [maxBlock_apply]; split_ifs <;> decide
      omega
  refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hJi, fun hi ↦ ?_⟩⟩
  have hprev : J ⟨i.1 - 1, by omega⟩ = maxBlock n ⟨i.1 - 1, by omega⟩ :=
    heq ⟨i.1 - 1, by omega⟩ (Fin.mk_lt_mk.mpr (by omega))
  have hmi : maxBlock n i = 1 := by
    have : maxBlock n i ≤ 1 := by rw [maxBlock_apply]; split_ifs <;> decide
    omega
  have hi_even : i.1 % 2 = 0 := by
    by_contra hodd; rw [maxBlock_apply, ite_eq_right hodd] at hmi; omega
  rw [hprev, maxBlock_apply]
  exact ite_eq_right (by dsimp; omega)

/-- The immediate lexicographic successor $J'$ of $J \in \Omega_n$ ($J \prec \hat J$), obtained by
incrementing the rightmost extendable zero of $J$ to $1$ and zeroing all subsequent digits. -/
noncomputable def nextGoldenBlock (n : ℕ) (J : Fin n → ℕ) : Fin n → ℕ :=
  if h : (extendIndexSet n J).Nonempty then
    let k := (extendIndexSet n J).max' h
    fun i ↦ if i < k then J i else if i = k then 1 else 0
  else maxBlock n

lemma nextGoldenBlock_mem_omegaFinset {n : ℕ} {J : Fin n → ℕ} (hJ : J ∈ omegaFinset n)
    (hlt : blockLexLt n J (maxBlock n)) : nextGoldenBlock n J ∈ omegaFinset n := by
  have hne := extendIndexSet_nonempty hJ hlt
  rw [nextGoldenBlock, dite_eq_left hne]
  set k := (extendIndexSet n J).max' hne
  have hk_spec := Finset.mem_filter.mp (Finset.max'_mem (extendIndexSet n J) hne)
  rw [mem_omegaFinset_iff, isGoldenBlock_iff]
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · split_ifs
    · exact (mem_omegaFinset_iff.mp hJ).1 i
    · exact .inr rfl
    · exact .inl rfl
  · by_cases hjk : j < k
    · have hik : i < k := (Fin.mk_lt_mk.mpr (by omega)).trans hjk
      rw [ite_eq_left hik, ite_eq_left hjk]
      exact (mem_omegaFinset_iff.mp hJ).2 i j hij
    · by_cases hjeq : j = k
      · have hik : i < k := hjeq ▸ Fin.mk_lt_mk.mpr (by omega)
        rw [ite_eq_left hik, ite_eq_right hjk, ite_eq_left hjeq]
        have hi0 : J i = 0 := by
          have := hk_spec.2.2 (by omega)
          convert this using 2; ext; dsimp; omega
        rw [hi0, zero_mul]
      · have hgt : k < j := lt_of_le_of_ne (not_lt.mp hjk) (Ne.symm hjeq)
        rw [ite_eq_right (not_lt.mpr hgt.le), ite_eq_right hjeq, mul_zero]

lemma blockLexLt_nextGoldenBlock {n : ℕ} {J : Fin n → ℕ} (hJ : J ∈ omegaFinset n)
    (hlt : blockLexLt n J (maxBlock n)) : blockLexLt n J (nextGoldenBlock n J) := by
  have hne := extendIndexSet_nonempty hJ hlt
  rw [nextGoldenBlock, dite_eq_left hne]
  set k := (extendIndexSet n J).max' hne
  have hk_spec := Finset.mem_filter.mp (Finset.max'_mem (extendIndexSet n J) hne)
  refine ⟨k, fun i hi ↦ ?_, ?_⟩
  · dsimp only; rw [ite_eq_left hi]
  · dsimp only; rw [ite_eq_right (lt_irrefl k), ite_eq_left rfl, hk_spec.2.1]; exact Nat.zero_lt_one

private lemma digit_after_max_extendIndex_aux {n : ℕ} {J : Fin n → ℕ} (hJ : J ∈ omegaFinset n)
    {k : Fin n} (hk_max : ∀ i ∈ extendIndexSet n J, i ≤ k) (hk0 : J k = 0) :
    ∀ (d : ℕ) (hbound : k.1 + (d + 1) < n),
      J ⟨k.1 + (d + 1), hbound⟩ = if (d + 1) % 2 = 0 then 0 else 1
  | 0, hbound => by
    have hnotmem : (⟨k.1 + 1, hbound⟩ : Fin n) ∉ extendIndexSet n J := fun hm ↦
      not_le.mpr (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k.1)) (hk_max _ hm)
    rw [extendIndexSet, Finset.mem_filter] at hnotmem
    rcases (mem_omegaFinset_iff.mp hJ).1 ⟨k.1 + 1, hbound⟩ with h0 | h1
    · exfalso; apply hnotmem; refine ⟨Finset.mem_univ _, h0, fun _ ↦ ?_⟩
      convert hk0 using 2; exact Fin.ext (by dsimp only; omega)
    · exact h1
  | d + 1, hbound => by
    have hprev := digit_after_max_extendIndex_aux hJ hk_max hk0 d (by omega)
    rcases Nat.even_or_odd (d + 1) with ⟨r, hr⟩ | ⟨r, hr⟩
    · have hmod : (d + 1) % 2 = 0 := by omega
      rw [ite_eq_left hmod] at hprev
      have hnotmem : (⟨k.1 + (d + 2), hbound⟩ : Fin n) ∉ extendIndexSet n J := fun hm ↦
        not_le.mpr (Fin.mk_lt_mk.mpr (by omega)) (hk_max _ hm)
      rw [extendIndexSet, Finset.mem_filter] at hnotmem
      rcases (mem_omegaFinset_iff.mp hJ).1 ⟨k.1 + (d + 2), hbound⟩ with h0 | h1
      · exfalso; apply hnotmem; refine ⟨Finset.mem_univ _, h0, fun _ ↦ ?_⟩
        convert hprev using 2; exact Fin.ext (by dsimp only; omega)
      · have hmod2 : (d + 2) % 2 ≠ 0 := by omega
        rw [ite_eq_right hmod2]; exact h1
    · have hmod : (d + 1) % 2 ≠ 0 := by omega
      rw [ite_eq_right hmod] at hprev
      have hadj := (mem_omegaFinset_iff.mp hJ).2 ⟨k.1 + (d + 1), by omega⟩
        ⟨k.1 + (d + 2), hbound⟩ (by dsimp; omega)
      rw [hprev, one_mul] at hadj
      have hmod2 : (d + 2) % 2 = 0 := by omega
      rw [ite_eq_left hmod2]; exact hadj

private lemma digit_after_max_extendIndex {n : ℕ} {J : Fin n → ℕ} (hJ : J ∈ omegaFinset n)
    (hne : (extendIndexSet n J).Nonempty) {i : Fin n}
    (hgt : (extendIndexSet n J).max' hne < i) :
    J i = if (i.1 - ((extendIndexSet n J).max' hne).1) % 2 = 0 then 0 else 1 := by
  have hk0 : J ((extendIndexSet n J).max' hne) = 0 :=
    (Finset.mem_filter.mp (Finset.max'_mem (extendIndexSet n J) hne)).2.1
  have hk_max : ∀ j ∈ extendIndexSet n J, j ≤ (extendIndexSet n J).max' hne :=
    fun j hj ↦ Finset.le_max' _ j hj
  generalize (extendIndexSet n J).max' hne = k at hgt hk0 hk_max ⊢
  have hklt_i : k.1 < i.1 := hgt
  obtain ⟨d, hd⟩ : ∃ d : ℕ, i.1 = k.1 + (d + 1) := ⟨i.1 - k.1 - 1, by omega⟩
  have hfin : i = ⟨k.1 + (d + 1), hd ▸ i.2⟩ := Fin.ext hd
  rw [hfin, digit_after_max_extendIndex_aux hJ hk_max hk0 d (hd ▸ i.2)]
  dsimp only
  simp only [Nat.add_sub_cancel_left]

/-- Equation `\eqref{e:J'}` of Lemma `\ref{l:2a}`: for $J \in \Omega_n$ with $J \prec \hat J$, the
left endpoint of the successor block $J'$ equals the right endpoint of $I_{n, J}$ and is $< 1$. -/
theorem blockEndpoint_nextGoldenBlock {n : ℕ} (hn : 1 ≤ n) {J : Fin n → ℕ}
    (hJ : J ∈ omegaFinset n) (hlt : blockLexLt n J (maxBlock n)) :
    blockEndpoint n (nextGoldenBlock n J) =
      blockEndpoint n J +
        (J ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ : ℝ) * Real.goldenRatio⁻¹ ^ (n + 1) +
        (1 - (J ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ : ℝ)) * Real.goldenRatio⁻¹ ^ n ∧
      blockEndpoint n (nextGoldenBlock n J) < 1 := by
  have hne := extendIndexSet_nonempty hJ hlt
  have hk_lt : ((extendIndexSet n J).max' hne).1 < n := ((extendIndexSet n J).max' hne).2
  have hk0 : J ((extendIndexSet n J).max' hne) = 0 :=
    (Finset.mem_filter.mp (Finset.max'_mem (extendIndexSet n J) hne)).2.1
  have hJ'_eq : ∀ i : Fin n, nextGoldenBlock n J i =
      if i < (extendIndexSet n J).max' hne then J i
      else if i = (extendIndexSet n J).max' hne then 1 else 0 := by
    intro i; rw [nextGoldenBlock, dite_eq_left hne]
  have hdigit : ∀ {i : Fin n}, (extendIndexSet n J).max' hne < i →
      J i = if (i.1 - ((extendIndexSet n J).max' hne).1) % 2 = 0 then 0 else 1 :=
    fun hki ↦ digit_after_max_extendIndex hJ hne hki
  generalize (extendIndexSet n J).max' hne = k at hk_lt hk0 hJ'_eq hdigit
  have hdiff : blockEndpoint n (nextGoldenBlock n J) - blockEndpoint n J =
      Real.goldenRatio⁻¹ ^ (k.1 + 1) -
        ∑ i ∈ Finset.univ.filter fun i : Fin n ↦ k < i,
          (J i : ℝ) * Real.goldenRatio⁻¹ ^ (i.1 + 1) := by
    rw [blockEndpoint_def, blockEndpoint_def, ← Finset.sum_sub_distrib]
    have hsplit : ∀ i : Fin n,
        ((nextGoldenBlock n J i : ℝ) * Real.goldenRatio⁻¹ ^ (i.1 + 1) -
          (J i : ℝ) * Real.goldenRatio⁻¹ ^ (i.1 + 1)) =
        (if i = k then Real.goldenRatio⁻¹ ^ (k.1 + 1) else 0) -
          (if k < i then (J i : ℝ) * Real.goldenRatio⁻¹ ^ (i.1 + 1) else 0) := by
      intro i
      rw [hJ'_eq i]
      rcases lt_trichotomy i k with hik | rfl | hki
      · simp [hik, ne_of_lt hik, not_lt.mpr hik.le]
      · simp [hk0]
      · simp [not_lt.mpr hki.le, ne_of_gt hki, hki]
    simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ,
      ite_eq_left trivial, Finset.sum_ite]
    simp
  have htail_eq :
      (∑ i ∈ Finset.univ.filter fun i : Fin n ↦ k < i,
        (J i : ℝ) * Real.goldenRatio⁻¹ ^ (i.1 + 1)) +
      (J ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ : ℝ) * Real.goldenRatio⁻¹ ^ (n + 1) +
      (1 - (J ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ : ℝ)) * Real.goldenRatio⁻¹ ^ n =
      Real.goldenRatio⁻¹ ^ (k.1 + 1) := by
    rcases Nat.even_or_odd (n - 1 - k.1) with ⟨m, hm⟩ | ⟨m, hm⟩
    · have hm' : n - 1 - k.1 = m + m := hm
      have hlast : J ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ = 0 := by
        rcases eq_or_lt_of_le (Nat.le_sub_one_of_lt hk_lt) with hkeq | hklt
        · have : (⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ : Fin n) = k := Fin.ext hkeq.symm
          rw [this]; exact hk0
        · rw [hdigit (Fin.mk_lt_mk.mpr hklt)]
          exact ite_eq_left (by dsimp only; omega)
      have hsum_tail :
          ∑ i ∈ Finset.univ.filter fun i : Fin n ↦ k < i,
            (J i : ℝ) * Real.goldenRatio⁻¹ ^ (i.1 + 1) =
          ∑ r ∈ Finset.range m, Real.goldenRatio⁻¹ ^ (k.1 + 2 + 2 * r) := by
        rw [← Fin.sum_univ_eq_sum_range]
        have hfilt :
            ∑ i ∈ Finset.univ.filter fun i : Fin n ↦ k < i,
              (J i : ℝ) * Real.goldenRatio⁻¹ ^ (i.1 + 1) =
            ∑ i ∈ (Finset.univ.filter fun i : Fin n ↦ k < i).filter
              (fun i : Fin n ↦ (i.1 - k.1) % 2 ≠ 0),
              (J i : ℝ) * Real.goldenRatio⁻¹ ^ (i.1 + 1) := by
          symm
          refine Finset.sum_filter_of_ne fun i hi hnz hnotodd ↦ hnz ?_
          have hki := (Finset.mem_filter.mp hi).2
          have hev : (i.1 - k.1) % 2 = 0 := by omega
          rw [hdigit hki, ite_eq_left hev]
          simp
        rw [hfilt]
        refine Finset.sum_bij
          (fun (i : Fin n) hi ↦ (⟨(i.1 - k.1 - 1) / 2, by
            have hki : k.1 < i.1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
            have hi2 := i.2
            omega⟩ : Fin m))
          (fun _ _ ↦ Finset.mem_univ _)
          (fun i₁ hi₁ i₂ hi₂ h ↦ by
            have hki1 : k.1 < i₁.1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hi₁).1).2
            have hki2 : k.1 < i₂.1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hi₂).1).2
            have ho1 := (Finset.mem_filter.mp hi₁).2
            have ho2 := (Finset.mem_filter.mp hi₂).2
            have hv := congrArg Fin.val h; dsimp only at hv
            exact Fin.ext (by omega))
          (fun r _ ↦ ⟨⟨k.1 + 1 + 2 * r.1, by have := r.2; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, Fin.mk_lt_mk.mpr (by omega)⟩, by dsimp only; omega⟩,
            Fin.ext (by dsimp only; omega)⟩)
          (fun i hi ↦ by
            have hki : k.1 < i.1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
            have ho := (Finset.mem_filter.mp hi).2
            rw [hdigit hki, ite_eq_right ho]
            simp only [Nat.cast_one, one_mul]
            congr 1; omega)
      rw [hsum_tail, sum_goldenRatio_inv_even_step (k.1 + 1) m, hlast]
      simp only [Nat.cast_zero, zero_mul, add_zero, sub_zero, one_mul]
      have hexp : k.1 + 1 + 2 * m = n := by omega
      rw [hexp, sub_add_cancel]
    · have hm' : n - 1 - k.1 = 2 * m + 1 := hm
      have hklt : k.1 < n - 1 := by omega
      have hlast : J ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ = 1 := by
        rw [hdigit (Fin.mk_lt_mk.mpr hklt), ite_eq_right (by dsimp only; omega)]
      have hsum_tail :
          ∑ i ∈ Finset.univ.filter fun i : Fin n ↦ k < i,
            (J i : ℝ) * Real.goldenRatio⁻¹ ^ (i.1 + 1) =
          ∑ r ∈ Finset.range (m + 1), Real.goldenRatio⁻¹ ^ (k.1 + 2 + 2 * r) := by
        rw [← Fin.sum_univ_eq_sum_range]
        have hfilt :
            ∑ i ∈ Finset.univ.filter fun i : Fin n ↦ k < i,
              (J i : ℝ) * Real.goldenRatio⁻¹ ^ (i.1 + 1) =
            ∑ i ∈ (Finset.univ.filter fun i : Fin n ↦ k < i).filter
              (fun i : Fin n ↦ (i.1 - k.1) % 2 ≠ 0),
              (J i : ℝ) * Real.goldenRatio⁻¹ ^ (i.1 + 1) := by
          symm
          refine Finset.sum_filter_of_ne fun i hi hnz hnotodd ↦ hnz ?_
          have hki := (Finset.mem_filter.mp hi).2
          have hev : (i.1 - k.1) % 2 = 0 := by omega
          rw [hdigit hki, ite_eq_left hev]
          simp
        rw [hfilt]
        refine Finset.sum_bij
          (fun (i : Fin n) hi ↦ (⟨(i.1 - k.1 - 1) / 2, by
            have hki : k.1 < i.1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
            have hi2 := i.2
            omega⟩ : Fin (m + 1)))
          (fun _ _ ↦ Finset.mem_univ _)
          (fun i₁ hi₁ i₂ hi₂ h ↦ by
            have hki1 : k.1 < i₁.1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hi₁).1).2
            have hki2 : k.1 < i₂.1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hi₂).1).2
            have ho1 := (Finset.mem_filter.mp hi₁).2
            have ho2 := (Finset.mem_filter.mp hi₂).2
            have hv := congrArg Fin.val h; dsimp only at hv
            exact Fin.ext (by omega))
          (fun r _ ↦ ⟨⟨k.1 + 1 + 2 * r.1, by have := r.2; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, Fin.mk_lt_mk.mpr (by omega)⟩, by dsimp only; omega⟩,
            Fin.ext (by dsimp only; omega)⟩)
          (fun i hi ↦ by
            have hki : k.1 < i.1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
            have ho := (Finset.mem_filter.mp hi).2
            rw [hdigit hki, ite_eq_right ho]
            simp only [Nat.cast_one, one_mul]
            congr 1; omega)
      rw [hsum_tail, sum_goldenRatio_inv_even_step (k.1 + 1) (m + 1), hlast]
      simp only [Nat.cast_one, one_mul, sub_self, zero_mul, add_zero]
      have hexp : k.1 + 1 + 2 * (m + 1) = n + 1 := by omega
      rw [hexp, sub_add_cancel]
  have heq_main : blockEndpoint n (nextGoldenBlock n J) =
      blockEndpoint n J +
        (J ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ : ℝ) * Real.goldenRatio⁻¹ ^ (n + 1) +
        (1 - (J ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ : ℝ)) * Real.goldenRatio⁻¹ ^ n := by
    linarith
  refine ⟨heq_main, ?_⟩
  have hmem' := nextGoldenBlock_mem_omegaFinset hJ hlt
  exact (blockEndpoint_lt_rightEndpoint hmem').trans_le (rightEndpoint_le_one n _ hmem')

/-- `nextGoldenBlock n J` is the smallest element $J' \in \Omega_n$ with $J \prec J'$. -/
theorem nextGoldenBlock_minimal {n : ℕ} (hn : 1 ≤ n) {J K : Fin n → ℕ}
    (hJ : J ∈ omegaFinset n) (hlt : blockLexLt n J (maxBlock n))
    (hK : K ∈ omegaFinset n) (hJK : blockLexLt n J K) :
    nextGoldenBlock n J = K ∨ blockLexLt n (nextGoldenBlock n J) K := by
  rcases blockLexLt_trichotomous n (nextGoldenBlock n J) K with h | rfl | h
  · exact .inr h
  · exact .inl rfl
  · exfalso
    have hmem' := nextGoldenBlock_mem_omegaFinset hJ hlt
    have h1 := rightEndpoint_le_blockEndpoint_of_blockLexLt hK hmem' h
    have h2 := blockEndpoint_lt_rightEndpoint hK
    have h3 := rightEndpoint_le_blockEndpoint_of_blockLexLt hJ hK hJK
    have h4 := (blockEndpoint_nextGoldenBlock hn hJ hlt).1
    rw [rightEndpoint, dite_eq_left (by omega : 0 < n)] at h3
    dsimp only at h3
    linarith

end LexicographicOrder

section IntervalPartition

/-- Every block interval $I_{n, J}$ ($J \in \Omega_n$) is a subset of $[0, 1)$. -/
theorem blockInterval_subset_Ico {n : ℕ} {J : Fin n → ℕ} (hJ : J ∈ omegaFinset n) :
    blockInterval n J ⊆ Set.Ico 0 1 := by
  rw [blockInterval_eq_Ico_rightEndpoint]
  exact Set.Ico_subset_Ico (blockEndpoint_nonneg n J) (rightEndpoint_le_one n J hJ)

/-- The intervals $\{I_{n, J} : J \in \Omega_n\}$ are pairwise disjoint. -/
theorem pairwiseDisjoint_blockInterval (n : ℕ) :
    (omegaFinset n : Set (Fin n → ℕ)).PairwiseDisjoint (blockInterval n) := by
  intro J hJ J' hJ' hne
  change Disjoint (blockInterval n J) (blockInterval n J')
  rw [blockInterval_eq_Ico_rightEndpoint, blockInterval_eq_Ico_rightEndpoint, Set.disjoint_left]
  intro x hx hx'
  rcases blockLexLt_trichotomous n J J' with hlt | rfl | hgt
  · have hle := rightEndpoint_le_blockEndpoint_of_blockLexLt hJ hJ' hlt
    linarith [hx.2, hx'.1]
  · exact absurd rfl hne
  · have hle := rightEndpoint_le_blockEndpoint_of_blockLexLt hJ' hJ hgt
    linarith [hx'.2, hx.1]

private def appendDigit {n : ℕ} (J : Fin n → ℕ) (d : ℕ) : Fin (n + 1) → ℕ :=
  Fin.snoc J d

private lemma appendDigit_last {n : ℕ} (J : Fin n → ℕ) (d : ℕ) :
    appendDigit J d ⟨n + 1 - 1, Nat.sub_lt (Nat.zero_lt_succ n) zero_lt_one⟩ = d := by
  have hfl : (⟨n + 1 - 1, Nat.sub_lt (Nat.zero_lt_succ n) zero_lt_one⟩ : Fin (n + 1)) =
      Fin.last n := Fin.ext (Nat.add_sub_cancel n 1)
  rw [appendDigit, hfl, Fin.snoc_last]

private lemma appendDigit_mem_omegaFinset {n : ℕ} {J : Fin n → ℕ} (hJ : J ∈ omegaFinset n)
    {d : ℕ} (hd : d = 0 ∨ d = 1)
    (hadj : ∀ (hn : 0 < n), J ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ * d = 0) :
    appendDigit J d ∈ omegaFinset (n + 1) := by
  rw [mem_omegaFinset_iff, isGoldenBlock_iff] at hJ ⊢
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · refine Fin.lastCases ?_ (fun i' ↦ ?_) i
    · simpa [appendDigit] using hd
    · simpa [appendDigit] using hJ.1 i'
  · revert hij
    refine Fin.lastCases ?_ (fun j' ↦ ?_) j <;> intro hij
    · rw [Fin.val_last] at hij
      obtain ⟨i', rfl⟩ : ∃ i' : Fin n, i = i'.castSucc :=
        ⟨⟨i.1, by omega⟩, Fin.ext rfl⟩
      rw [Fin.val_castSucc] at hij
      have hi'_lt : i'.1 < n := i'.2
      have hn : 0 < n := by omega
      have hi'_last : i' = ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ :=
        Fin.ext (by dsimp only; omega)
      simp only [appendDigit, Fin.snoc_castSucc, Fin.snoc_last, hi'_last]
      exact hadj hn
    · rw [Fin.val_castSucc] at hij
      obtain ⟨i', rfl⟩ : ∃ i' : Fin n, i = i'.castSucc :=
        ⟨⟨i.1, by omega⟩, Fin.ext rfl⟩
      rw [Fin.val_castSucc] at hij
      simp only [appendDigit, Fin.snoc_castSucc]
      exact hJ.2 i' j' hij

private lemma blockInterval_appendDigit_zero {n : ℕ} (hn : 0 < n) {J : Fin n → ℕ}
    (hlast : J ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ = 1) :
    blockInterval (n + 1) (appendDigit J 0) = blockInterval n J := by
  rw [blockInterval_eq_Ico_of_last_one hn hlast,
    blockInterval_eq_Ico_of_last_zero (Nat.zero_lt_succ n) (appendDigit_last J 0)]
  have hend : blockEndpoint (n + 1) (appendDigit J 0) = blockEndpoint n J := by
    rw [blockEndpoint_succ]; simp [appendDigit]
  rw [hend]

private lemma blockInterval_appendDigit_split {n : ℕ} {J : Fin n → ℕ}
    (hlast : ∀ (hn : 0 < n), J ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ = 0) :
    blockInterval (n + 1) (appendDigit J 0) ∪ blockInterval (n + 1) (appendDigit J 1) =
      blockInterval n J := by
  have hend0 : blockEndpoint (n + 1) (appendDigit J 0) = blockEndpoint n J := by
    rw [blockEndpoint_succ]; simp [appendDigit]
  have hend1 : blockEndpoint (n + 1) (appendDigit J 1) =
      blockEndpoint n J + Real.goldenRatio⁻¹ ^ (n + 1) := by
    rw [blockEndpoint_succ]; simp [appendDigit]
  rw [blockInterval_eq_Ico_of_last_zero (Nat.zero_lt_succ n) (appendDigit_last J 0),
    blockInterval_eq_Ico_of_last_one (Nat.zero_lt_succ n) (appendDigit_last J 1),
    hend0, hend1]
  simp only [Nat.succ_eq_add_one]
  have hico : Set.Ico (blockEndpoint n J) (blockEndpoint n J + Real.goldenRatio⁻¹ ^ (n + 1)) ∪
      Set.Ico (blockEndpoint n J + Real.goldenRatio⁻¹ ^ (n + 1))
        (blockEndpoint n J + Real.goldenRatio⁻¹ ^ (n + 1) + Real.goldenRatio⁻¹ ^ (n + 1 + 1)) =
      Set.Ico (blockEndpoint n J)
        (blockEndpoint n J + Real.goldenRatio⁻¹ ^ (n + 1) + Real.goldenRatio⁻¹ ^ (n + 1 + 1)) :=
    Set.Ico_union_Ico_eq_Ico
      (le_add_of_nonneg_right (pow_nonneg goldenRatio_inv_pos.le _))
      (by linarith [pow_nonneg goldenRatio_inv_pos.le (n + 1 + 1)])
  rw [hico]
  have hadd : blockEndpoint n J + Real.goldenRatio⁻¹ ^ (n + 1) + Real.goldenRatio⁻¹ ^ (n + 1 + 1) =
      blockEndpoint n J + Real.goldenRatio⁻¹ ^ n := by
    linarith [goldenRatio_inv_pow_add_succ n]
  rw [hadd]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [blockInterval_def, blockEndpoint_def]
  · rw [blockInterval_eq_Ico_of_last_zero hn (hlast hn)]

/-- The intervals $\{I_{n, J} : J \in \Omega_n\}$ partition $[0, 1)$. -/
theorem biUnion_blockInterval_eq_Ico (n : ℕ) :
    (⋃ J ∈ omegaFinset n, blockInterval n J) = Set.Ico 0 1 := by
  refine Set.Subset.antisymm (Set.iUnion₂_subset fun _ hJ ↦ blockInterval_subset_Ico hJ) ?_
  induction n with
  | zero =>
    intro x hx
    refine Set.mem_iUnion₂.mpr ⟨fun i ↦ Fin.elim0 i, ?_, by simpa [blockInterval_def] using hx⟩
    rw [mem_omegaFinset_iff, isGoldenBlock_iff]
    exact ⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
  | succ n ih =>
    intro x hx
    obtain ⟨J, hJ, hxJ⟩ := Set.mem_iUnion₂.mp (ih hx)
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have h0 : appendDigit J 0 ∈ omegaFinset 1 :=
        appendDigit_mem_omegaFinset hJ (.inl rfl) (fun h ↦ absurd h (Nat.lt_irrefl 0))
      have h1 : appendDigit J 1 ∈ omegaFinset 1 :=
        appendDigit_mem_omegaFinset hJ (.inr rfl) (fun h ↦ absurd h (Nat.lt_irrefl 0))
      rw [← blockInterval_appendDigit_split (fun h ↦ absurd h (Nat.lt_irrefl 0))] at hxJ
      rcases hxJ with hx0 | hx1
      · exact Set.mem_iUnion₂.mpr ⟨appendDigit J 0, h0, hx0⟩
      · exact Set.mem_iUnion₂.mpr ⟨appendDigit J 1, h1, hx1⟩
    · rcases (mem_omegaFinset_iff.mp hJ).1 ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ with hlast | hlast
      · have h0 : appendDigit J 0 ∈ omegaFinset (n + 1) :=
          appendDigit_mem_omegaFinset hJ (.inl rfl) (fun _ ↦ by simp)
        have h1 : appendDigit J 1 ∈ omegaFinset (n + 1) :=
          appendDigit_mem_omegaFinset hJ (.inr rfl) (fun _ ↦ by simp [hlast])
        rw [← blockInterval_appendDigit_split (fun _ ↦ hlast)] at hxJ
        rcases hxJ with hx0 | hx1
        · exact Set.mem_iUnion₂.mpr ⟨appendDigit J 0, h0, hx0⟩
        · exact Set.mem_iUnion₂.mpr ⟨appendDigit J 1, h1, hx1⟩
      · have h0 : appendDigit J 0 ∈ omegaFinset (n + 1) :=
          appendDigit_mem_omegaFinset hJ (.inl rfl) (fun _ ↦ by simp)
        rw [← blockInterval_appendDigit_zero hn hlast] at hxJ
        exact Set.mem_iUnion₂.mpr ⟨appendDigit J 0, h0, hxJ⟩

/-- The sum of Lebesgue lengths of $I_{n, J}$ over $J \in \Omega_n$ equals $1$. -/
theorem sum_volume_real_blockInterval (n : ℕ) :
    ∑ J ∈ omegaFinset n, volume.real (blockInterval n J) = 1 := by
  have hmeas : ∀ J ∈ omegaFinset n, MeasurableSet (blockInterval n J) :=
    fun J _ ↦ measurableSet_blockInterval n J
  have hfin : ∀ J ∈ omegaFinset n, volume (blockInterval n J) ≠ ⊤ := fun J hJ ↦
    ne_top_of_le_ne_top measure_Ico_lt_top.ne (measure_mono (blockInterval_subset_Ico hJ))
  rw [← measureReal_biUnion_finset (pairwiseDisjoint_blockInterval n) hmeas hfin,
    biUnion_blockInterval_eq_Ico, Real.volume_real_Ico]
  norm_num

end IntervalPartition

section FibonacciCounts

/-- Equation `\eqref{e:bn}`: Binet's formula $b_n = (\beta^n - (-\beta)^{-n}) / \sqrt{5}$. -/
theorem fib_eq_goldenRatio (n : ℕ) :
    (Nat.fib n : ℝ) = (Real.goldenRatio ^ n - (-Real.goldenRatio)⁻¹ ^ n) / √5 := by
  rw [Real.coe_fib_eq, goldenConj_eq_neg_inv, neg_inv]

private lemma omegaCount_zero : omegaCount 0 = 1 := by
  rw [omegaCount_def]
  have huniv : omegaFinset 0 = {fun i : Fin 0 ↦ Fin.elim0 i} := by
    ext J
    simp only [mem_omegaFinset_iff, isGoldenBlock_iff, Finset.mem_singleton]
    exact ⟨fun _ ↦ funext fun i ↦ Fin.elim0 i, fun _ ↦ ⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩⟩
  rw [huniv, Finset.card_singleton]

private lemma omegaSubCount_one_one : omegaSubCount 1 1 = 1 := by
  rw [omegaSubCount_def]
  have heq : omegaSubFinset 1 1 = {fun _ : Fin 1 ↦ 1} := by
    ext J
    rw [mem_omegaSubFinset_iff Nat.zero_lt_one, mem_omegaFinset_iff, isGoldenBlock_iff,
      Finset.mem_singleton]
    refine ⟨fun ⟨_, hlast⟩ ↦ funext fun i ↦ by fin_cases i; exact hlast, fun hJ ↦ ?_⟩
    subst hJ
    exact ⟨⟨fun _ ↦ .inr rfl, fun i j hij ↦ by fin_cases i; fin_cases j; simp at hij⟩, rfl⟩
  rw [heq, Finset.card_singleton]

private lemma omegaSubCount_one_zero : omegaSubCount 1 0 = 1 := by
  rw [omegaSubCount_def]
  have heq : omegaSubFinset 1 0 = {fun _ : Fin 1 ↦ 0} := by
    ext J
    rw [mem_omegaSubFinset_iff Nat.zero_lt_one, mem_omegaFinset_iff, isGoldenBlock_iff,
      Finset.mem_singleton]
    refine ⟨fun ⟨_, hlast⟩ ↦ funext fun i ↦ by fin_cases i; exact hlast, fun hJ ↦ ?_⟩
    subst hJ
    exact ⟨⟨fun _ ↦ .inl rfl, fun i j hij ↦ by fin_cases i; fin_cases j; simp at hij⟩, rfl⟩
  rw [heq, Finset.card_singleton]

private lemma omegaSubCount_succ_zero {n : ℕ} (_hn : 1 ≤ n) :
    omegaSubCount (n + 1) 0 = omegaCount n := by
  rw [omegaSubCount_def, omegaCount_def]
  refine Finset.card_bij (fun J _ i ↦ J i.castSucc)
    (fun J hJ ↦ ?_)
    (fun J₁ hJ₁ J₂ hJ₂ heq ↦ ?_)
    (fun J' hJ' ↦ ?_)
  · rw [mem_omegaSubFinset_iff (Nat.zero_lt_succ n), mem_omegaFinset_iff, isGoldenBlock_iff] at hJ
    rw [mem_omegaFinset_iff, isGoldenBlock_iff]
    exact ⟨fun i ↦ hJ.1.1 i.castSucc, fun i j hij ↦
      hJ.1.2 i.castSucc j.castSucc (congrArg Nat.succ hij |> Nat.succ.inj)⟩
  · rw [mem_omegaSubFinset_iff (Nat.zero_lt_succ n)] at hJ₁ hJ₂
    ext i
    refine Fin.lastCases ?_ (fun i' ↦ congrFun heq i') i
    exact hJ₁.2.trans hJ₂.2.symm
  · refine ⟨appendDigit J' 0, ?_, by ext i; simp [appendDigit]⟩
    rw [mem_omegaSubFinset_iff (Nat.zero_lt_succ n)]
    exact ⟨appendDigit_mem_omegaFinset hJ' (.inl rfl) (fun _ ↦ by simp), appendDigit_last J' 0⟩

private lemma omegaSubCount_succ_one {n : ℕ} (hn : 1 ≤ n) :
    omegaSubCount (n + 1) 1 = omegaSubCount n 0 := by
  rw [omegaSubCount_def, omegaSubCount_def]
  refine Finset.card_bij (fun J _ i ↦ J i.castSucc)
    (fun J hJ ↦ ?_)
    (fun J₁ hJ₁ J₂ hJ₂ heq ↦ ?_)
    (fun J' hJ' ↦ ?_)
  · rw [mem_omegaSubFinset_iff (Nat.zero_lt_succ n), mem_omegaFinset_iff, isGoldenBlock_iff] at hJ
    rw [mem_omegaSubFinset_iff hn, mem_omegaFinset_iff, isGoldenBlock_iff]
    refine ⟨⟨fun i ↦ hJ.1.1 i.castSucc, fun i j hij ↦
      hJ.1.2 i.castSucc j.castSucc (congrArg Nat.succ hij |> Nat.succ.inj)⟩, ?_⟩
    have hadj := hJ.1.2 ⟨n - 1, by omega⟩ (Fin.last n) (by dsimp; omega)
    have hlast : J (Fin.last n) = 1 := hJ.2
    rw [hlast, mul_one] at hadj
    exact hadj
  · rw [mem_omegaSubFinset_iff (Nat.zero_lt_succ n)] at hJ₁ hJ₂
    ext i
    refine Fin.lastCases ?_ (fun i' ↦ congrFun heq i') i
    exact hJ₁.2.trans hJ₂.2.symm
  · rw [mem_omegaSubFinset_iff hn] at hJ'
    refine ⟨appendDigit J' 1, ?_, by ext i; simp [appendDigit]⟩
    rw [mem_omegaSubFinset_iff (Nat.zero_lt_succ n)]
    exact ⟨appendDigit_mem_omegaFinset hJ'.1 (.inr rfl) (fun _ ↦ by simp [hJ'.2]),
      appendDigit_last J' 1⟩

/-- Equation `\eqref{e:fib}` of Lemma `\ref{l:3}`: $N_1(n) = b_n$ for $n \ge 1$. -/
theorem omegaSubCount_one_eq_fib {n : ℕ} (hn : 1 ≤ n) : omegaSubCount n 1 = Nat.fib n := by
  induction n using Nat.twoStepInduction with
  | zero => omega
  | one => exact omegaSubCount_one_one
  | more k ih1 ih2 =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [omegaSubCount_succ_one Nat.zero_lt_one, omegaSubCount_one_zero]; rfl
    · have h1 : omegaSubCount (k + 2) 1 = omegaSubCount (k + 1) 0 :=
        omegaSubCount_succ_one (by omega)
      have h2 := omegaSubCount_succ_zero hk
      have h3 := omegaCount_eq_add hk
      have h4 : omegaSubCount (k + 1) 1 = omegaSubCount k 0 := omegaSubCount_succ_one hk
      have h5 := ih2 (by omega)
      have h6 := ih1 hk
      rw [h1, h2, h3, ← h4, h5, h6, Nat.fib_add_two, Nat.add_comm]

/-- Equation `\eqref{e:fib}` of Lemma `\ref{l:3}`: $N_0(n) = b_{n+1}$ for $n \ge 1$. -/
theorem omegaSubCount_zero_eq_fib {n : ℕ} (hn : 1 ≤ n) : omegaSubCount n 0 = Nat.fib (n + 1) := by
  rw [← omegaSubCount_succ_one hn, omegaSubCount_one_eq_fib (by omega)]

/-- Equation `\eqref{e:fib}` of Lemma `\ref{l:3}`: $N(n) = b_{n+2}$ for all $n$. -/
theorem omegaCount_eq_fib (n : ℕ) : omegaCount n = Nat.fib (n + 2) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact omegaCount_zero
  · rw [omegaCount_eq_add hn, omegaSubCount_zero_eq_fib hn, omegaSubCount_one_eq_fib hn,
      Nat.fib_add_two]
    omega

/-- Binet remainder bound for $N(k) = |\Omega_k|$ used in `\eqref{gn1}`:
$|\varphi^{-k} N(k) - (\varphi + 1) / \sqrt{5}| \le \varphi^{-(2k+2)} / \sqrt{5}$. -/
theorem abs_inv_pow_mul_omegaCount_sub (k : ℕ) :
    |Real.goldenRatio⁻¹ ^ k * (omegaCount k : ℝ) - (Real.goldenRatio + 1) / √5| ≤
      Real.goldenRatio⁻¹ ^ (2 * k + 2) / √5 := by
  rw [omegaCount_eq_fib, fib_eq_goldenRatio]
  have h1 : Real.goldenRatio⁻¹ ^ k * Real.goldenRatio ^ (k + 2) = Real.goldenRatio + 1 := by
    have hprod : Real.goldenRatio⁻¹ * Real.goldenRatio = 1 :=
      inv_mul_cancel₀ Real.goldenRatio_ne_zero
    have hsq : Real.goldenRatio ^ 2 = Real.goldenRatio + 1 := Real.goldenRatio_sq
    generalize Real.goldenRatio = φ at hprod hsq ⊢
    calc φ⁻¹ ^ k * φ ^ (k + 2) = (φ⁻¹ * φ) ^ k * φ ^ 2 := by ring
      _ = φ + 1 := by rw [hprod, one_pow, one_mul, hsq]
  have h2 : (-Real.goldenRatio)⁻¹ = -Real.goldenRatio⁻¹ := neg_inv.symm
  have h3 : Real.goldenRatio⁻¹ ^ k * (-Real.goldenRatio⁻¹) ^ (k + 2) =
      (-1 : ℝ) ^ (k + 2) * Real.goldenRatio⁻¹ ^ (2 * k + 2) := by
    have hexp : k + (k + 2) = 2 * k + 2 := by omega
    generalize Real.goldenRatio⁻¹ = r
    calc r ^ k * (-r) ^ (k + 2) = (-1 : ℝ) ^ (k + 2) * (r ^ k * r ^ (k + 2)) := by ring
      _ = (-1 : ℝ) ^ (k + 2) * r ^ (2 * k + 2) := by rw [← pow_add, hexp]
  have hdiff : Real.goldenRatio⁻¹ ^ k *
      ((Real.goldenRatio ^ (k + 2) - (-Real.goldenRatio)⁻¹ ^ (k + 2)) / √5) -
      (Real.goldenRatio + 1) / √5 =
      -((-1 : ℝ) ^ (k + 2) * Real.goldenRatio⁻¹ ^ (2 * k + 2)) / √5 := by
    rw [h2, mul_div_assoc', mul_sub, h1, h3]
    ring
  rw [hdiff, abs_div, abs_neg, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_pos (pow_pos goldenRatio_inv_pos _), abs_of_pos (Real.sqrt_pos.mpr (by norm_num))]

/-- Binet remainder bound for $N_0(k) = |\Omega_{k, 0}|$ used in `\eqref{gn2}`:
$|\varphi^{-k} N_0(k) - \varphi / \sqrt{5}| \le \varphi^{-(2k+1)} / \sqrt{5}$ for $k \ge 1$. -/
theorem abs_inv_pow_mul_omegaSubCount_zero_sub {k : ℕ} (hk : 1 ≤ k) :
    |Real.goldenRatio⁻¹ ^ k * (omegaSubCount k 0 : ℝ) - Real.goldenRatio / √5| ≤
      Real.goldenRatio⁻¹ ^ (2 * k + 1) / √5 := by
  rw [omegaSubCount_zero_eq_fib hk, fib_eq_goldenRatio]
  have h1 : Real.goldenRatio⁻¹ ^ k * Real.goldenRatio ^ (k + 1) = Real.goldenRatio := by
    have hprod : Real.goldenRatio⁻¹ * Real.goldenRatio = 1 :=
      inv_mul_cancel₀ Real.goldenRatio_ne_zero
    generalize Real.goldenRatio = φ at hprod ⊢
    calc φ⁻¹ ^ k * φ ^ (k + 1) = (φ⁻¹ * φ) ^ k * φ := by ring
      _ = φ := by rw [hprod, one_pow, one_mul]
  have h2 : (-Real.goldenRatio)⁻¹ = -Real.goldenRatio⁻¹ := neg_inv.symm
  have h3 : Real.goldenRatio⁻¹ ^ k * (-Real.goldenRatio⁻¹) ^ (k + 1) =
      (-1 : ℝ) ^ (k + 1) * Real.goldenRatio⁻¹ ^ (2 * k + 1) := by
    have hexp : k + (k + 1) = 2 * k + 1 := by omega
    generalize Real.goldenRatio⁻¹ = r
    calc r ^ k * (-r) ^ (k + 1) = (-1 : ℝ) ^ (k + 1) * (r ^ k * r ^ (k + 1)) := by ring
      _ = (-1 : ℝ) ^ (k + 1) * r ^ (2 * k + 1) := by rw [← pow_add, hexp]
  have hdiff : Real.goldenRatio⁻¹ ^ k *
      ((Real.goldenRatio ^ (k + 1) - (-Real.goldenRatio)⁻¹ ^ (k + 1)) / √5) -
      Real.goldenRatio / √5 =
      -((-1 : ℝ) ^ (k + 1) * Real.goldenRatio⁻¹ ^ (2 * k + 1)) / √5 := by
    rw [h2, mul_div_assoc', mul_sub, h1, h3]
    ring
  rw [hdiff, abs_div, abs_neg, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_pos (pow_pos goldenRatio_inv_pos _), abs_of_pos (Real.sqrt_pos.mpr (by norm_num))]

end FibonacciCounts

section IterateAction

private lemma betaMap_eq_of_Ico {d : ℕ} {x : ℝ}
    (hx0 : (d : ℝ) * Real.goldenRatio⁻¹ ≤ x)
    (hx1 : x < ((d : ℝ) + 1) * Real.goldenRatio⁻¹) :
    Dynamics.betaMap Real.goldenRatio x = Real.goldenRatio * x - (d : ℝ) := by
  rw [Dynamics.betaMap_apply, Int.fract]
  have hlo : (d : ℝ) ≤ Real.goldenRatio * x := by
    have hprod : Real.goldenRatio * Real.goldenRatio⁻¹ = 1 :=
      mul_inv_cancel₀ Real.goldenRatio_ne_zero
    calc (d : ℝ) = (d : ℝ) * (Real.goldenRatio * Real.goldenRatio⁻¹) := by rw [hprod, mul_one]
      _ = Real.goldenRatio * ((d : ℝ) * Real.goldenRatio⁻¹) := by ring
      _ ≤ Real.goldenRatio * x := mul_le_mul_of_nonneg_left hx0 Real.goldenRatio_pos.le
  have hhi : Real.goldenRatio * x < (d : ℝ) + 1 := by
    have hprod : Real.goldenRatio * Real.goldenRatio⁻¹ = 1 :=
      mul_inv_cancel₀ Real.goldenRatio_ne_zero
    calc Real.goldenRatio * x < Real.goldenRatio * (((d : ℝ) + 1) * Real.goldenRatio⁻¹) :=
          mul_lt_mul_of_pos_left hx1 Real.goldenRatio_pos
      _ = ((d : ℝ) + 1) * (Real.goldenRatio * Real.goldenRatio⁻¹) := by ring
      _ = (d : ℝ) + 1 := by rw [hprod, mul_one]
  have hfl : ⌊Real.goldenRatio * x⌋ = (d : ℤ) :=
    Int.floor_eq_iff.mpr ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩
  rw [hfl, Int.cast_natCast]

/-- On $I_{n, J}$ ($J \in \Omega_n$), the $n$-th iterate $T_\varphi^n$ acts affinely via
$T_\varphi^n(y) = \varphi^n (y - L_{n, J})$. -/
theorem iterate_betaMap_eq_on_blockInterval :
    ∀ {n : ℕ} {J : Fin n → ℕ}, J ∈ omegaFinset n →
      ∀ y ∈ blockInterval n J,
        (Dynamics.betaMap Real.goldenRatio)^[n] y = Real.goldenRatio ^ n * (y - blockEndpoint n J)
  | 0, _, _, y, _ => by simp [blockEndpoint_def]
  | 1, J, hJ, y, hy => by
    rw [Function.iterate_one, blockEndpoint_def, Fin.sum_univ_one]
    simp only [Fin.val_zero, zero_add, pow_one]
    have hidx : (⟨1 - 1, Nat.sub_lt Nat.zero_lt_one zero_lt_one⟩ : Fin 1) = 0 := rfl
    rcases (mem_omegaFinset_iff.mp hJ).1 0 with h0 | h1
    · have h0' : J ⟨1 - 1, Nat.sub_lt Nat.zero_lt_one zero_lt_one⟩ = 0 := hidx ▸ h0
      rw [blockInterval_eq_Ico_of_last_zero Nat.zero_lt_one h0', blockEndpoint_def,
        Fin.sum_univ_one, h0] at hy
      simp only [Fin.val_zero, zero_add, Nat.cast_zero, zero_mul, pow_one, zero_add] at hy ⊢
      rw [h0]
      simp only [Nat.cast_zero, zero_mul, sub_zero]
      have hres := betaMap_eq_of_Ico (d := 0) (by simpa using hy.1) (by simpa using hy.2)
      simpa using hres
    · have h1' : J ⟨1 - 1, Nat.sub_lt Nat.zero_lt_one zero_lt_one⟩ = 1 := hidx ▸ h1
      rw [blockInterval_eq_Ico_of_last_one Nat.zero_lt_one h1', blockEndpoint_def,
        Fin.sum_univ_one, h1] at hy
      simp only [Fin.val_zero, zero_add, Nat.cast_one, one_mul, pow_one] at hy ⊢
      have hhi : y < ((1 : ℕ) + 1) * Real.goldenRatio⁻¹ := by
        have hlen : Real.goldenRatio⁻¹ + Real.goldenRatio⁻¹ ^ 2 = 1 := by
          linarith [goldenRatio_inv_sq_add_inv]
        have hlt2 := one_lt_two_mul_goldenRatio_inv
        have hy2 := hy.2
        rw [Nat.cast_one]
        linarith
      rw [h1]
      simp only [Nat.cast_one, one_mul]
      have hres := betaMap_eq_of_Ico (d := 1) (by simpa using hy.1) hhi
      rw [Nat.cast_one] at hres
      rw [hres]
      calc Real.goldenRatio * y - 1
          = Real.goldenRatio * (y - Real.goldenRatio⁻¹) := by
              rw [mul_sub, mul_inv_cancel₀ Real.goldenRatio_ne_zero]
  | m + 2, J, hJ, y, hy => by
    let J' : Fin (m + 1) → ℕ := fun i ↦ J i.castSucc
    have hJ' : J' ∈ omegaFinset (m + 1) := by
      rw [mem_omegaFinset_iff, isGoldenBlock_iff] at hJ ⊢
      exact ⟨fun i ↦ hJ.1 i.castSucc, fun i j hij ↦
        hJ.2 i.castSucc j.castSucc (congrArg Nat.succ hij |> Nat.succ.inj)⟩
    have hyJ' : y ∈ blockInterval (m + 1) J' := by
      rcases (mem_omegaFinset_iff.mp hJ).1 ⟨m, by omega⟩ with hm0 | hm1
      · have hJ'last : J' ⟨m + 1 - 1, Nat.sub_lt (Nat.zero_lt_succ m) zero_lt_one⟩ = 0 := hm0
        rw [← blockInterval_appendDigit_split (n := m + 1) (J := J') (fun _ ↦ hJ'last)]
        have hJeither : J = appendDigit J' 0 ∨ J = appendDigit J' 1 := by
          rcases (mem_omegaFinset_iff.mp hJ).1 (Fin.last (m + 1)) with hl0 | hl1
          · exact .inl (funext fun i ↦ Fin.lastCases (by simp [appendDigit, hl0])
              (fun i' ↦ by simp [appendDigit, J']) i)
          · exact .inr (funext fun i ↦ Fin.lastCases (by simp [appendDigit, hl1])
              (fun i' ↦ by simp [appendDigit, J']) i)
        rcases hJeither with h0 | h1
        · exact .inl (h0 ▸ hy)
        · exact .inr (h1 ▸ hy)
      · have hadj := (mem_omegaFinset_iff.mp hJ).2 ⟨m, by omega⟩ (Fin.last (m + 1)) rfl
        rw [hm1, one_mul] at hadj
        have hJeither : J = appendDigit J' 0 := funext fun i ↦
          Fin.lastCases (by simp [appendDigit, hadj]) (fun i' ↦ by simp [appendDigit, J']) i
        have hJ'last : J' ⟨m + 1 - 1, Nat.sub_lt (Nat.zero_lt_succ m) zero_lt_one⟩ = 1 := hm1
        rw [hJeither, blockInterval_appendDigit_zero (Nat.zero_lt_succ m) hJ'last] at hy
        exact hy
    have ih := iterate_betaMap_eq_on_blockInterval hJ' y hyJ'
    rw [Function.iterate_succ_apply', ih]
    have hend : blockEndpoint (m + 2) J =
        blockEndpoint (m + 1) J' +
          (J (Fin.last (m + 1)) : ℝ) * Real.goldenRatio⁻¹ ^ (m + 2) := blockEndpoint_succ (m + 1) J
    have hmul_pow : Real.goldenRatio ^ (m + 1) * Real.goldenRatio⁻¹ ^ (m + 2) =
        Real.goldenRatio⁻¹ := by
      have hprod : Real.goldenRatio * Real.goldenRatio⁻¹ = 1 :=
        mul_inv_cancel₀ Real.goldenRatio_ne_zero
      generalize Real.goldenRatio = φ at hprod ⊢
      calc φ ^ (m + 1) * φ⁻¹ ^ (m + 2) = (φ * φ⁻¹) ^ (m + 1) * φ⁻¹ := by ring
        _ = φ⁻¹ := by rw [hprod, one_pow, one_mul]
    have hmul_pow' : Real.goldenRatio ^ (m + 1) * Real.goldenRatio⁻¹ ^ (m + 3) =
        Real.goldenRatio⁻¹ ^ 2 := by
      have hprod : Real.goldenRatio * Real.goldenRatio⁻¹ = 1 :=
        mul_inv_cancel₀ Real.goldenRatio_ne_zero
      generalize Real.goldenRatio = φ at hprod ⊢
      calc φ ^ (m + 1) * φ⁻¹ ^ (m + 3) = (φ * φ⁻¹) ^ (m + 1) * φ⁻¹ ^ 2 := by ring
        _ = φ⁻¹ ^ 2 := by rw [hprod, one_pow, one_mul]
    have hsub : Real.goldenRatio ^ (m + 1) * (y - blockEndpoint (m + 1) J') ∈
        Ico ((J (Fin.last (m + 1)) : ℝ) * Real.goldenRatio⁻¹)
          (((J (Fin.last (m + 1)) : ℝ) + 1) * Real.goldenRatio⁻¹) := by
      rcases (mem_omegaFinset_iff.mp hJ).1 (Fin.last (m + 1)) with hl0 | hl1
      · have hl0' : J ⟨m + 2 - 1, Nat.sub_lt (Nat.zero_lt_succ (m + 1)) zero_lt_one⟩ = 0 := hl0
        rw [blockInterval_eq_Ico_of_last_zero (Nat.zero_lt_succ (m + 1)) hl0', hend] at hy
        rw [hl0] at hy ⊢
        simp only [Nat.cast_zero, zero_mul, add_zero] at hy ⊢
        have hy2 : y - blockEndpoint (m + 1) J' < Real.goldenRatio⁻¹ ^ (m + 2) := by
          have hlt' := hy.2; rw [Nat.succ_eq_add_one] at hlt'; linarith
        refine ⟨mul_nonneg (pow_nonneg Real.goldenRatio_pos.le _) (sub_nonneg.mpr hy.1), ?_⟩
        calc Real.goldenRatio ^ (m + 1) * (y - blockEndpoint (m + 1) J')
            < Real.goldenRatio ^ (m + 1) * Real.goldenRatio⁻¹ ^ (m + 2) :=
              mul_lt_mul_of_pos_left hy2 (pow_pos Real.goldenRatio_pos _)
          _ = Real.goldenRatio⁻¹ := hmul_pow
          _ = (0 + 1) * Real.goldenRatio⁻¹ := by ring
      · have hl1' : J ⟨m + 2 - 1, Nat.sub_lt (Nat.zero_lt_succ (m + 1)) zero_lt_one⟩ = 1 := hl1
        rw [blockInterval_eq_Ico_of_last_one (Nat.zero_lt_succ (m + 1)) hl1', hend] at hy
        rw [hl1] at hy ⊢
        simp only [Nat.cast_one, one_mul] at hy ⊢
        refine ⟨?_, ?_⟩
        · calc Real.goldenRatio⁻¹ = Real.goldenRatio ^ (m + 1) * Real.goldenRatio⁻¹ ^ (m + 2) :=
                hmul_pow.symm
            _ ≤ Real.goldenRatio ^ (m + 1) * (y - blockEndpoint (m + 1) J') :=
                mul_le_mul_of_nonneg_left (by linarith [hy.1])
                  (pow_nonneg Real.goldenRatio_pos.le _)
        · have hy2 : y - blockEndpoint (m + 1) J' <
              Real.goldenRatio⁻¹ ^ (m + 2) + Real.goldenRatio⁻¹ ^ (m + 3) := by
            have hlt' := hy.2
            have hexp : (m + 1).succ + 1 = m + 3 := by omega
            rw [hexp] at hlt'
            linarith
          have hlt2 := one_lt_two_mul_goldenRatio_inv
          calc Real.goldenRatio ^ (m + 1) * (y - blockEndpoint (m + 1) J')
              < Real.goldenRatio ^ (m + 1) *
                  (Real.goldenRatio⁻¹ ^ (m + 2) + Real.goldenRatio⁻¹ ^ (m + 3)) :=
                mul_lt_mul_of_pos_left hy2 (pow_pos Real.goldenRatio_pos _)
            _ = Real.goldenRatio⁻¹ + Real.goldenRatio⁻¹ ^ 2 := by rw [mul_add, hmul_pow, hmul_pow']
            _ = 1 := by linarith [goldenRatio_inv_sq_add_inv]
            _ < (1 + 1) * Real.goldenRatio⁻¹ := by linarith
    rw [betaMap_eq_of_Ico hsub.1 hsub.2, hend]
    have hmul_pow2 : Real.goldenRatio ^ (m + 2) * Real.goldenRatio⁻¹ ^ (m + 2) = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ Real.goldenRatio_ne_zero, one_pow]
    set d : ℝ := (J (Fin.last (m + 1)) : ℝ)
    set z : ℝ := y - blockEndpoint (m + 1) J'
    calc Real.goldenRatio * (Real.goldenRatio ^ (m + 1) * z) - d
        = Real.goldenRatio ^ (m + 2) * z -
            d * (Real.goldenRatio ^ (m + 2) * Real.goldenRatio⁻¹ ^ (m + 2)) := by
          rw [hmul_pow2]; ring
      _ = Real.goldenRatio ^ (m + 2) * (z - d * Real.goldenRatio⁻¹ ^ (m + 2)) := by ring
      _ = Real.goldenRatio ^ (m + 2) *
            (y - (blockEndpoint (m + 1) J' + d * Real.goldenRatio⁻¹ ^ (m + 2))) := by
          dsimp only [z]; ring

/-- Lower half-open sub-interval contained in $\{y \in I_{n, J} \mid T_\varphi^n(y) \le x\}$
for $n \ge 1$, $J \in \Omega_n$, and $x \in \mathbb{R}$. -/
theorem Ico_subset_inter_preimage_iterate_betaMap_Iic {n : ℕ} (hn : 1 ≤ n) {J : Fin n → ℕ}
    (hJ : J ∈ omegaFinset n) (x : ℝ) :
    Set.Ico (blockEndpoint n J)
        (blockEndpoint n J +
          min (x * Real.goldenRatio⁻¹ ^ n)
            ((J ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ : ℝ) * Real.goldenRatio⁻¹ ^ (n + 1) +
              (1 - (J ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ : ℝ)) * Real.goldenRatio⁻¹ ^ n)) ⊆
      blockInterval n J ∩ ((Dynamics.betaMap Real.goldenRatio)^[n]) ⁻¹' Set.Iic x := by
  intro y ⟨hy0, hylt⟩
  have hyI : y ∈ blockInterval n J := by
    rw [blockInterval_of_pos hn]
    refine ⟨hy0, ?_⟩
    linarith [min_le_right (x * Real.goldenRatio⁻¹ ^ n)
      ((J ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ : ℝ) * Real.goldenRatio⁻¹ ^ (n + 1) +
        (1 - (J ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ : ℝ)) * Real.goldenRatio⁻¹ ^ n)]
  refine ⟨hyI, ?_⟩
  rw [Set.mem_preimage, Set.mem_Iic, iterate_betaMap_eq_on_blockInterval hJ y hyI]
  have hle : y - blockEndpoint n J ≤ x * Real.goldenRatio⁻¹ ^ n := by
    linarith [min_le_left (x * Real.goldenRatio⁻¹ ^ n)
      ((J ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ : ℝ) * Real.goldenRatio⁻¹ ^ (n + 1) +
        (1 - (J ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ : ℝ)) * Real.goldenRatio⁻¹ ^ n)]
  calc Real.goldenRatio ^ n * (y - blockEndpoint n J)
      ≤ Real.goldenRatio ^ n * (x * Real.goldenRatio⁻¹ ^ n) :=
        mul_le_mul_of_nonneg_left hle (pow_nonneg Real.goldenRatio_pos.le n)
    _ = x * (Real.goldenRatio * Real.goldenRatio⁻¹) ^ n := by
        have hprod : Real.goldenRatio * Real.goldenRatio⁻¹ = 1 :=
          mul_inv_cancel₀ Real.goldenRatio_ne_zero
        generalize Real.goldenRatio = φ at hprod ⊢
        ring
    _ = x := by rw [mul_inv_cancel₀ Real.goldenRatio_ne_zero, one_pow, mul_one]

/-- Upper closed sub-interval containing $\{y \in I_{n, J} \mid T_\varphi^n(y) \le x\}$
for $n \ge 1$, $J \in \Omega_n$, and $x \in \mathbb{R}$. -/
theorem inter_preimage_iterate_betaMap_Iic_subset_Icc {n : ℕ} (hn : 1 ≤ n) {J : Fin n → ℕ}
    (hJ : J ∈ omegaFinset n) (x : ℝ) :
    blockInterval n J ∩ ((Dynamics.betaMap Real.goldenRatio)^[n]) ⁻¹' Set.Iic x ⊆
      Set.Icc (blockEndpoint n J)
        (blockEndpoint n J +
          min (x * Real.goldenRatio⁻¹ ^ n)
            ((J ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ : ℝ) * Real.goldenRatio⁻¹ ^ (n + 1) +
              (1 - (J ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ : ℝ)) * Real.goldenRatio⁻¹ ^ n)) := by
  intro y ⟨hyI, hyle⟩
  rw [Set.mem_preimage, Set.mem_Iic, iterate_betaMap_eq_on_blockInterval hJ y hyI] at hyle
  rw [blockInterval_of_pos hn] at hyI
  simp only [Set.mem_Ico] at hyI
  refine ⟨hyI.1, ?_⟩
  have hmul : y - blockEndpoint n J ≤ x * Real.goldenRatio⁻¹ ^ n := by
    calc y - blockEndpoint n J
        = (Real.goldenRatio ^ n * (y - blockEndpoint n J)) * Real.goldenRatio⁻¹ ^ n := by
            rw [mul_comm, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ Real.goldenRatio_ne_zero,
              one_pow, one_mul]
      _ ≤ x * Real.goldenRatio⁻¹ ^ n :=
            mul_le_mul_of_nonneg_right hyle (pow_nonneg goldenRatio_inv_pos.le n)
  rw [add_min]
  exact le_min (by linarith) (by linarith [hyI.2])

end IterateAction

end Papers.arxiv_2312_09652
