module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Danchev, Esther García, Miguel Gómez
   Lozano, "Decomposition of matrices into a sum of invertible matrices and matrices of fixed
   index", arXiv:2302.12751, https://arxiv.org/abs/2302.12751v1, DOI:
   https://doi.org/10.13001/ela.2023.7851. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_12751.BlockPerturbations

import Mathlib.Tactic.Linarith

/-!
# Nilpotent Perturbations of Nilpotent Companion Blocks (Proposition 2.5 & Example 2.6)

Constructive nilpotent perturbation $N_C \in M_n(F)$ of index at most $k$ ($k \ge 2$) making a
single nilpotent companion block $\sum_{i=1}^{t-1} e_{i+1,i}$ (type (iii), $2 \le t \le n$)
bordered by $r = n - t$ zero blocks of size $1$ (type (ii)) invertible after addition under the
sharp bound $r \le k - 2 + (t - 2)(k - 1)$, together with the counterexample at $(n, t, k) =
(3, 2, 2)$ to the misprinted bound $r \le k - 2 + (t - 1)(k - 1)$ and the worked $9 \times 9$
Example 2.6 from `arXiv:2302.12751v1` (`main.tex`, lines 366–522).

## Main declarations

- `Papers.arxiv_2302_12751.nilBlockPerturbation`,
  `Papers.arxiv_2302_12751.nilBlockPerturbation_pow_eq_zero`,
  `Papers.arxiv_2302_12751.isUnit_nilpotentSubdiagBlock_add_nilBlockPerturbation`,
  `Papers.arxiv_2302_12751.exists_pow_eq_zero_add_isUnit_nilpotentSubdiagBlock`:
  Proposition 2.5 under the sharp bound $r \le k - 2 + (t - 2)(k - 1) \iff
  \mathrm{rank}(C) \ge n / k$.
- `Papers.arxiv_2302_12751.not_exists_pow_eq_zero_add_isUnit_nilpotentSubdiagBlock_three_two`:
  counterexample at $(n, t, k) = (3, 2, 2)$ showing the misprinted $(t - 1)(k - 1)$ bound fails.
- `Papers.arxiv_2302_12751.example_nilB_nine_four`:
  Example 2.6 for $k = 4$, $n = 9$, and $t = 4$.

## Source correspondence

- Proposition 2.5 (`\label{nilB}`, `main.tex` lines 366–425):
  `nilBlockPerturbation`, `sub_le_pred_add_mul_pred_iff_div_le_rank_nilpotentSubdiagBlock`,
  `nilBlockPerturbation_pow_eq_zero`, `isUnit_nilpotentSubdiagBlock_add_nilBlockPerturbation`,
  `exists_pow_eq_zero_add_isUnit_nilpotentSubdiagBlock`,
  `exists_pow_eq_zero_add_isUnit_nilpotentSubdiagBlock_of_div_le_rank`,
  `not_exists_pow_eq_zero_add_isUnit_nilpotentSubdiagBlock_three_two`.
- Example 2.6 (`main.tex` lines 429–522): `example_nilB_nine_four`.

## Formalization Notes

In `arXiv:2302.12751v1`, Proposition 2.5 (`\label{nilB}`, `main.tex` line 367) prints the upper
bound $r \le k - 2 + (t - 1)(k - 1)$ instead of $r \le k - 2 + (t - 2)(k - 1)$ (as used in the
proof at line 378 and in Theorem 2.7 at line 548). At $(n, t, k) = (3, 2, 2)$, one has
$r = 1 \le 0 + 1 \cdot 1$ while $\mathrm{rank}(C) = 1 < 3 / 2$, and no $N_C$ with $N_C^2 = 0$
makes $C + N_C$ invertible (`not_exists_pow_eq_zero_add_isUnit_nilpotentSubdiagBlock_three_two`).
-/

public section

namespace Papers.arxiv_2302_12751

open Matrix

private lemma fin_mk_eq {n x y : ℕ} {hx : x < n} {hy : y < n} (h : x = y) :
    (⟨x, hx⟩ : Fin n) = ⟨y, hy⟩ :=
  Fin.ext h

/-! ### Proposition 2.5, bound counterexample, and Example 2.6 -/

section NilpotentBlockPerturbation

/-- The nilpotent perturbation $N_C \in M_n(F)$ from Proposition 2.5 for a size-$t$ nilpotent
block $\sum_{i=1}^{t-1} e_{i+1,i}$ bordered by $r = n - t$ zero blocks of size $1$. -/
def nilBlockPerturbation (F : Type*) [Ring F] (n t k : ℕ) : Matrix (Fin n) (Fin n) F :=
  let r := n - t
  if r < k - 2 then nilpotentBlockMatrix F n 1 t (r + 2)
  else
    let r' := r - (k - 2)
    let c := r' / (k - 1)
    let d := r' % (k - 1)
    nilpotentBlockMatrix F n 1 t k +
      (∑ j ∈ Finset.range c, nilpotentBlockMatrix F n (j + 2) (t + (j + 1) * (k - 1)) k) +
      if 0 < d then nilpotentBlockMatrix F n (c + 2) (t + (c + 1) * (k - 1)) (d + 1) else 0

theorem nilBlockPerturbation_def (F : Type*) [Ring F] (n t k : ℕ) :
    nilBlockPerturbation F n t k =
      let r := n - t
      if r < k - 2 then nilpotentBlockMatrix F n 1 t (r + 2)
      else
        let r' := r - (k - 2)
        let c := r' / (k - 1)
        let d := r' % (k - 1)
        nilpotentBlockMatrix F n 1 t k +
          (∑ j ∈ Finset.range c, nilpotentBlockMatrix F n (j + 2) (t + (j + 1) * (k - 1)) k) +
          if 0 < d then
            nilpotentBlockMatrix F n (c + 2) (t + (c + 1) * (k - 1)) (d + 1)
          else 0 := by
  rfl

/-- Corrected rank equivalence in Proposition 2.5: for $2 \le k$ and $2 \le t \le n$,
$n - t \le (k - 2) + (t - 2)(k - 1)$ if and only if
$n / k \le \mathrm{rank}(C)$ for $C = \mathrm{nilpotentSubdiagBlock}\ F\ n\ t$. -/
theorem sub_le_pred_add_mul_pred_iff_div_le_rank_nilpotentSubdiagBlock {F : Type*} [Field F]
    {n t k : ℕ} (hk : 2 ≤ k) (ht2 : 2 ≤ t) (htn : t ≤ n) :
    n - t ≤ (k - 2) + (t - 2) * (k - 1) ↔
      (n : ℚ) / (k : ℚ) ≤ ((nilpotentSubdiagBlock F n t).rank : ℚ) := by
  rw [div_le_cast_rank_iff (Nat.one_le_of_lt hk), rank_nilpotentSubdiagBlock F htn]
  have htk : (t - 1) * k = t + (k - 2) + (t - 2) * (k - 1) := by
    have h1 : t = (t - 2) + 2 := by omega
    have h2 : t - 1 = (t - 2) + 1 := by omega
    have h3 : k = (k - 2) + 2 := by omega
    rw [h2, h3]
    calc ((t - 2) + 1) * ((k - 2) + 2)
        = ((t - 2) + 2) + (k - 2) + (t - 2) * ((k - 2) + 1) := by ring
      _ = t + (k - 2) + (t - 2) * ((k - 2) + 1) := by rw [← h1]
  have hcomm : k * (t - 1) = (t - 1) * k := Nat.mul_comm k (t - 1)
  omega

/-- Under the sharp bound of Proposition 2.5, `(nilBlockPerturbation F n t k) ^ k = 0`. -/
theorem nilBlockPerturbation_pow_eq_zero (F : Type*) [Ring F] {n t k : ℕ}
    (hk : 2 ≤ k) (ht2 : 2 ≤ t) (htn : t ≤ n) (hr : n - t ≤ (k - 2) + (t - 2) * (k - 1)) :
    nilBlockPerturbation F n t k ^ k = 0 := by
  rw [nilBlockPerturbation_def]
  dsimp only
  set r := n - t with hr_def
  by_cases hlt : r < k - 2
  · rw [ite_eq_left hlt]
    have hpow := nilpotentBlockMatrix_pow_eq_zero F (n := n) (k := r + 2) (r := 1) (s := t)
      (by omega) le_rfl (by omega) (by omega)
    have hk_eq : k = (r + 2) + (k - (r + 2)) := by omega
    calc nilpotentBlockMatrix F n 1 t (r + 2) ^ k
        = nilpotentBlockMatrix F n 1 t (r + 2) ^ ((r + 2) + (k - (r + 2))) := by rw [← hk_eq]
      _ = 0 := by rw [pow_add, hpow, zero_mul]
  · rw [ite_eq_right hlt]
    set r' := r - (k - 2) with hr'_def
    set c := r' / (k - 1) with hc_def
    set d := r' % (k - 1) with hd_def
    have hk1 : 1 ≤ k - 1 := by omega
    have hdiv : c * (k - 1) + d = r' := Nat.div_add_mod' r' (k - 1)
    have hdlt : d < k - 1 := Nat.mod_lt r' hk1
    have hc_le : c ≤ t - 2 := by
      have : c * (k - 1) ≤ (t - 2) * (k - 1) := by omega
      exact Nat.le_of_mul_le_mul_right this hk1
    have hcd_le : 0 < d → c + 1 ≤ t - 2 := fun hd0 ↦ by
      by_contra hgt
      have h1 : (t - 2) * (k - 1) ≤ c * (k - 1) := Nat.mul_le_mul_right (k - 1) (by omega)
      omega
    set m : ℕ := if 0 < d then c + 2 else c + 1 with hm_def
    let term : ℕ → Matrix (Fin n) (Fin n) F := fun j ↦
      if j = 0 then nilpotentBlockMatrix F n 1 t k
      else if j ≤ c then nilpotentBlockMatrix F n (j + 1) (t + j * (k - 1)) k
      else nilpotentBlockMatrix F n (c + 2) (t + (c + 1) * (k - 1)) (d + 1)
    have hsum_eq :
        nilpotentBlockMatrix F n 1 t k +
          (∑ j ∈ Finset.range c, nilpotentBlockMatrix F n (j + 2) (t + (j + 1) * (k - 1)) k) +
          (if 0 < d then nilpotentBlockMatrix F n (c + 2) (t + (c + 1) * (k - 1)) (d + 1) else 0) =
            ∑ j ∈ Finset.range m, term j := by
      have hshift :
          (∑ j ∈ Finset.range c, nilpotentBlockMatrix F n (j + 2) (t + (j + 1) * (k - 1)) k) =
            ∑ j : Fin c, term (j.1 + 1) := by
        rw [← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hj := j.2
        simp [term, show j.1 + 1 ≤ c by omega]
      have hsplit : ∑ j ∈ Finset.range (c + 1), term j =
          nilpotentBlockMatrix F n 1 t k + ∑ j : Fin c, term (j.1 + 1) := by
        rw [← Fin.sum_univ_eq_sum_range, Fin.sum_univ_succ]
        simp [term]
      by_cases hd0 : 0 < d
      · simp only [hm_def, hd0, ↓reduceIte, Finset.sum_range_succ, hshift, hsplit]
        have hlast : term (c + 1) =
            nilpotentBlockMatrix F n (c + 2) (t + (c + 1) * (k - 1)) (d + 1) := by
          dsimp only [term]
          rw [ite_eq_right (Nat.succ_ne_zero c), ite_eq_right (Nat.not_succ_le_self c)]
        rw [hlast]
      · simp only [hm_def, hd0, ↓reduceIte, add_zero, hshift, hsplit]
    rw [hsum_eq]
    refine sum_pow_eq_zero_of_pairwise_mul_eq_zero (Finset.range m) term (Nat.one_le_of_lt hk) ?_ ?_
    · intro j₁ hj₁ j₂ hj₂ hne
      rw [Finset.mem_range] at hj₁ hj₂
      have hsup (j : ℕ) (hjm : j < m) :
          ∃ k' s', 2 ≤ k' ∧
            term j = nilpotentBlockMatrix F n (j + 1) s' k' ∧
            nilpotentBlockSupport (j + 1) s' k' ⊆
              {j + 1} ∪ {x : ℕ | t + j * (k - 1) ≤ x ∧ x ≤ t + (j + 1) * (k - 1) - 1} := by
        by_cases hj0 : j = 0
        · subst hj0
          refine ⟨k, t, hk, by simp [term], ?_⟩
          intro x hx
          rw [mem_nilpotentBlockSupport] at hx
          rcases hx with rfl | ⟨hx1, hx2⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨by omega, by omega⟩
        · by_cases hjc : j ≤ c
          · refine ⟨k, t + j * (k - 1), hk, by simp [term, hj0, hjc], ?_⟩
            intro x hx
            rw [mem_nilpotentBlockSupport] at hx
            rcases hx with rfl | ⟨hx1, hx2⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨hx1, by
                have : (j + 1) * (k - 1) = j * (k - 1) + (k - 1) := by ring
                omega⟩
          · have hd0 : 0 < d := by rw [hm_def] at hjm; split_ifs at hjm with h <;> omega
            have hj_eq : j = c + 1 := by rw [hm_def, ite_eq_left hd0] at hjm; omega
            have hterm : term j =
                nilpotentBlockMatrix F n (j + 1) (t + (c + 1) * (k - 1)) (d + 1) := by
              simp [term, hj_eq]
            refine ⟨d + 1, t + (c + 1) * (k - 1), by omega, hterm, ?_⟩
            intro x hx
            rw [mem_nilpotentBlockSupport] at hx
            rw [hj_eq] at hx ⊢
            rcases hx with rfl | ⟨hx1, hx2⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨hx1, by
                have : (c + 1 + 1) * (k - 1) = (c + 1) * (k - 1) + (k - 1) := by ring
                omega⟩
      obtain ⟨k₁, s₁, hk₁, hterm₁, hsub₁⟩ := hsup j₁ hj₁
      obtain ⟨k₂, s₂, hk₂', hterm₂, hsub₂⟩ := hsup j₂ hj₂
      rw [hterm₁, hterm₂]
      refine nilpotentBlockMatrix_mul_eq_zero_of_disjoint F n hk₁ hk₂' ?_
      rw [Set.disjoint_left]
      intro x hx₁ hx₂
      have hx₁' := hsub₁ hx₁
      have hx₂' := hsub₂ hx₂
      have hj₁_le : j₁ + 1 ≤ t - 1 := by
        by_cases hj₁c : j₁ ≤ c
        · omega
        · rw [hm_def] at hj₁
          have hd0 : 0 < d := by split_ifs at hj₁ with h <;> omega
          rw [ite_eq_left hd0] at hj₁
          have := hcd_le hd0; omega
      have hj₂_le : j₂ + 1 ≤ t - 1 := by
        by_cases hj₂c : j₂ ≤ c
        · omega
        · rw [hm_def] at hj₂
          have hd0 : 0 < d := by split_ifs at hj₂ with h <;> omega
          rw [ite_eq_left hd0] at hj₂
          have := hcd_le hd0; omega
      rcases hx₁' with rfl | ⟨ha1, ha2⟩ <;> rcases hx₂' with h2 | ⟨hb1, hb2⟩
      · rw [Set.mem_singleton_iff] at h2; exact hne (by omega)
      · omega
      · rw [Set.mem_singleton_iff] at h2; omega
      · have hlt_or : j₁ + 1 ≤ j₂ ∨ j₂ + 1 ≤ j₁ := by omega
        rcases hlt_or with h12 | h21
        · have hmul : (j₁ + 1) * (k - 1) ≤ j₂ * (k - 1) := Nat.mul_le_mul_right (k - 1) h12
          omega
        · have hmul : (j₂ + 1) * (k - 1) ≤ j₁ * (k - 1) := Nat.mul_le_mul_right (k - 1) h21
          omega
    · intro j hj
      rw [Finset.mem_range] at hj
      by_cases hj0 : j = 0
      · subst hj0
        simp only [term, ↓reduceIte]
        exact nilpotentBlockMatrix_pow_eq_zero F hk le_rfl (by omega) (by omega)
      · by_cases hjc : j ≤ c
        · simp only [term, hj0, hjc, ↓reduceIte]
          have hmul : (j + 1) * (k - 1) ≤ (c + 1) * (k - 1) :=
            Nat.mul_le_mul_right (k - 1) (by omega)
          have hstep : (c + 1) * (k - 1) = c * (k - 1) + (k - 1) := by ring
          have hj_mul : j * (k - 1) ≤ c * (k - 1) := Nat.mul_le_mul_right (k - 1) hjc
          have hc_mul : c * (k - 1) ≤ (t - 2) * (k - 1) := Nat.mul_le_mul_right (k - 1) hc_le
          have ht_step : (t - 1) * (k - 1) = (t - 2) * (k - 1) + (k - 1) := by
            have ht_eq : t - 1 = (t - 2) + 1 := by omega
            rw [ht_eq]; ring
          exact nilpotentBlockMatrix_pow_eq_zero F hk (by omega) (by omega) (by omega)
        · simp only [term, hj0, hjc, ↓reduceIte]
          have hd0 : 0 < d := by rw [hm_def] at hj; split_ifs at hj with h <;> omega
          have hj_eq : j = c + 1 := by rw [hm_def, ite_eq_left hd0] at hj; omega
          have hcd := hcd_le hd0
          have hstep : (c + 1) * (k - 1) = c * (k - 1) + (k - 1) := by ring
          have hpow_d := nilpotentBlockMatrix_pow_eq_zero F (n := n) (k := d + 1) (r := c + 2)
            (s := t + (c + 1) * (k - 1)) (by omega) (by omega) (by omega) (by omega)
          have hk_eq : k = (d + 1) + (k - (d + 1)) := by omega
          calc nilpotentBlockMatrix F n (c + 2) (t + (c + 1) * (k - 1)) (d + 1) ^ k
              = nilpotentBlockMatrix F n (c + 2) (t + (c + 1) * (k - 1)) (d + 1) ^
                  ((d + 1) + (k - (d + 1))) := by rw [← hk_eq]
            _ = 0 := by rw [pow_add, hpow_d, zero_mul]

/-- Under the sharp bound of Proposition 2.5,
`nilpotentSubdiagBlock F n t + nilBlockPerturbation F n t k` is invertible. -/
theorem isUnit_nilpotentSubdiagBlock_add_nilBlockPerturbation {F : Type*} [Field F]
    {n t k : ℕ} (hk : 2 ≤ k) (ht2 : 2 ≤ t) (htn : t ≤ n)
    (hr : n - t ≤ (k - 2) + (t - 2) * (k - 1)) :
    IsUnit (nilpotentSubdiagBlock F n t + nilBlockPerturbation F n t k) := by
  refine isUnit_of_mulVec_eq_zero_imp fun v hv ↦ ?_
  have hsubdiag (a : Fin n) :
      (nilpotentSubdiagBlock F n t *ᵥ v) a =
        if h : 1 ≤ a.1 ∧ a.1 < t then v ⟨a.1 - 1, by omega⟩ else 0 := by
    rw [Matrix.mulVec, dotProduct]
    by_cases ha : 1 ≤ a.1 ∧ a.1 < t
    · rw [dite_eq_left ha, Finset.sum_eq_single ⟨a.1 - 1, by omega⟩]
      · rw [nilpotentSubdiagBlock_apply]
        have hb : a.1 - 1 + 1 < t ∧ a.1 = a.1 - 1 + 1 := ⟨by omega, by omega⟩
        rw [ite_eq_left_iff.mpr fun hn ↦ absurd hb hn, one_mul]
      · intro b _ hb
        rw [nilpotentSubdiagBlock_apply,
          ite_eq_right_iff.mpr fun ⟨_, hab⟩ ↦ False.elim (hb (Fin.ext (by dsimp; omega))),
          zero_mul]
      · exact fun hmem ↦ False.elim (hmem (Finset.mem_univ _))
    · rw [dite_eq_right ha]
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      rw [nilpotentSubdiagBlock_apply,
        ite_eq_right_iff.mpr fun ⟨hbt, hab⟩ ↦ False.elim (ha ⟨by omega, by omega⟩), zero_mul]
  set r := n - t with hr_def
  by_cases hlt : r < k - 2
  · have hpert : nilBlockPerturbation F n t k = nilpotentBlockMatrix F n 1 t (r + 2) := by
      rw [nilBlockPerturbation_def]; dsimp only; rw [← hr_def, ite_eq_left hlt]
    have hv_apply (a : Fin n) :
        (nilpotentSubdiagBlock F n t *ᵥ v) a +
          (nilpotentBlockMatrix F n 1 t (r + 2) *ᵥ v) a = 0 := by
      have ha0 := congrFun hv a
      rw [hpert, Matrix.add_mulVec, Pi.add_apply, Pi.zero_apply] at ha0
      exact ha0
    have hv_head (i : ℕ) (hi : i < t - 2) : v ⟨i, by omega⟩ = 0 := by
      let a : Fin n := ⟨i + 1, by omega⟩
      have ha0 := hv_apply a
      have ha_sub : 1 ≤ a.1 ∧ a.1 < t := by dsimp [a]; omega
      rw [hsubdiag, dite_eq_left ha_sub,
        nilpotentBlockMatrix_mulVec_apply (by omega) le_rfl (by omega) (by omega) (by omega)] at ha0
      have h1 : ¬ a.1 + 1 = 1 := by dsimp [a]; omega
      have h2 : ¬ a.1 + 1 = t := by dsimp [a]; omega
      have h3 : ¬ (t + 1 ≤ a.1 + 1 ∧ a.1 + 1 ≤ t + (r + 2) - 2) := by dsimp [a]; omega
      simp only [h1, h2, h3, ↓reduceIte, add_zero] at ha0
      exact ha0
    have hv_tail (i : ℕ) (hi : i < r) : v ⟨t - 1 + i, by omega⟩ = 0 := by
      let a : Fin n := ⟨t + i, by omega⟩
      have ha0 := hv_apply a
      rw [hsubdiag, dite_eq_right (by dsimp [a]; omega), zero_add,
        nilpotentBlockMatrix_mulVec_apply (by omega) le_rfl (by omega) (by omega) (by omega)] at ha0
      have h1 : ¬ a.1 + 1 = 1 := by dsimp [a]; omega
      have h2 : ¬ a.1 + 1 = t := by dsimp [a]; omega
      have h3 : t + 1 ≤ a.1 + 1 ∧ a.1 + 1 ≤ t + (r + 2) - 2 := by dsimp [a]; omega
      simp only [h1, h2, h3, ↓reduceIte, zero_add] at ha0
      have hidx : (⟨a.1 - 1, by omega⟩ : Fin n) = ⟨t - 1 + i, by omega⟩ :=
        fin_mk_eq (by dsimp [a]; omega)
      rwa [hidx] at ha0
    have hvn_rel : v ⟨n - 1, by omega⟩ = v ⟨0, by omega⟩ := by
      let a : Fin n := ⟨0, by omega⟩
      have ha0 := hv_apply a
      rw [hsubdiag, dite_eq_right (by dsimp [a]; omega), zero_add,
        nilpotentBlockMatrix_mulVec_apply (by omega) le_rfl (by omega) (by omega) (by omega)] at ha0
      have h1 : a.1 + 1 = 1 := rfl
      have h2 : ¬ a.1 + 1 = t := by dsimp [a]; omega
      have h3 : ¬ (t + 1 ≤ a.1 + 1 ∧ a.1 + 1 ≤ t + (r + 2) - 2) := by dsimp [a]; omega
      rw [ite_eq_left h1, ite_eq_right h2, ite_eq_right h3, add_zero, add_zero] at ha0
      have hidx1 : (⟨1 - 1, by omega⟩ : Fin n) = ⟨0, by omega⟩ := rfl
      have hidx2 : (⟨t + (r + 2) - 3, by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ :=
        fin_mk_eq (by omega)
      rw [hidx1, hidx2] at ha0
      exact (sub_eq_zero.mp ha0).symm
    have hvt2 : v ⟨t - 2, by omega⟩ = 0 := by
      let a : Fin n := ⟨t - 1, by omega⟩
      have ha0 := hv_apply a
      have ha_sub : 1 ≤ a.1 ∧ a.1 < t := by dsimp [a]; omega
      rw [hsubdiag, dite_eq_left ha_sub,
        nilpotentBlockMatrix_mulVec_apply (by omega) le_rfl (by omega) (by omega) (by omega)] at ha0
      have h1 : ¬ a.1 + 1 = 1 := by dsimp [a]; omega
      have h2 : a.1 + 1 = t := by dsimp [a]; omega
      have h3 : ¬ (t + 1 ≤ a.1 + 1 ∧ a.1 + 1 ≤ t + (r + 2) - 2) := by dsimp [a]; omega
      rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right h3, zero_add, add_zero] at ha0
      have hsum0 :
          (∑ i : Fin (r + 2 - 1), v ⟨t + i.1 - 1, by have := i.2; omega⟩) =
            v ⟨0, by omega⟩ := by
        have hr1 : r + 2 - 1 = r + 1 := by omega
        rw [← Equiv.sum_comp (finCongr hr1.symm)
          (fun i : Fin (r + 2 - 1) ↦ v ⟨t + i.1 - 1, by have := i.2; omega⟩),
          Fin.sum_univ_castSucc, Finset.sum_eq_zero, zero_add]
        · have hidx : (⟨t + (finCongr hr1.symm (Fin.last r)).1 - 1, by
            have := (finCongr hr1.symm (Fin.last r)).2; omega⟩ : Fin n) = ⟨n - 1, by omega⟩ :=
            fin_mk_eq (by dsimp [finCongr]; omega)
          rw [hidx, hvn_rel]
        · intro i _
          have hi := i.2
          have hidx : (⟨t + (finCongr hr1.symm i.castSucc).1 - 1, by
            have := (finCongr hr1.symm i.castSucc).2; omega⟩ : Fin n) =
              ⟨t - 1 + i.1, by omega⟩ :=
            fin_mk_eq (by dsimp [finCongr]; omega)
          rw [hidx, hv_tail i.1 hi]
      have hidx : (⟨a.1 - 1, by omega⟩ : Fin n) = ⟨t - 2, by omega⟩ :=
        fin_mk_eq (by dsimp [a]; omega)
      have h0eq : (⟨1 - 1, by omega⟩ : Fin n) = ⟨0, by omega⟩ := rfl
      rw [hidx, h0eq, hsum0, sub_self, add_zero] at ha0
      exact ha0
    have hv0 : v ⟨0, by omega⟩ = 0 := by
      by_cases ht2' : t = 2
      · have hidx : (⟨0, by omega⟩ : Fin n) = ⟨t - 2, by omega⟩ := fin_mk_eq (by omega)
        rw [hidx, hvt2]
      · exact hv_head 0 (by omega)
    have hvn : v ⟨n - 1, by omega⟩ = 0 := hvn_rel.trans hv0
    ext a
    have ha_lt := a.2
    rw [Pi.zero_apply]
    by_cases ha1 : a.1 < t - 2
    · exact hv_head a.1 ha1
    · by_cases ha2 : a.1 = t - 2
      · have ha_eq : a = ⟨t - 2, by omega⟩ := Fin.ext ha2
        rw [ha_eq, hvt2]
      · by_cases ha3 : a.1 < n - 1
        · have ha_eq : a = ⟨t - 1 + (a.1 - (t - 1)), by omega⟩ := Fin.ext (by dsimp; omega)
          rw [ha_eq]
          exact hv_tail (a.1 - (t - 1)) (by omega)
        · have ha_eq : a = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [ha_eq, hvn]
  · set r' := r - (k - 2) with hr'_def
    set c := r' / (k - 1) with hc_def
    set d := r' % (k - 1) with hd_def
    have hk1 : 1 ≤ k - 1 := by omega
    have hdiv : c * (k - 1) + d = r' := Nat.div_add_mod' r' (k - 1)
    have hdlt : d < k - 1 := Nat.mod_lt r' hk1
    have hc_le : c ≤ t - 2 :=
      Nat.le_of_mul_le_mul_right (by omega : c * (k - 1) ≤ (t - 2) * (k - 1)) hk1
    have hcd_le : 0 < d → c + 1 ≤ t - 2 := fun hd0 ↦ by
      by_contra hgt
      have h1 : (t - 2) * (k - 1) ≤ c * (k - 1) := Nat.mul_le_mul_right (k - 1) (by omega)
      omega
    set m : ℕ := if 0 < d then c + 1 else c with hm_def
    have hm_le : m ≤ t - 2 := by
      rw [hm_def]; split_ifs with hd0
      · exact hcd_le hd0
      · exact hc_le
    let blkLen : ℕ → ℕ := fun j ↦ if j < c then k - 1 else d
    let blkStart : ℕ → ℕ := fun j ↦ t + (j + 1) * (k - 1)
    have hblk_pos (j : ℕ) (hjm : j < m) : 1 ≤ blkLen j := by
      dsimp [blkLen]; rw [hm_def] at hjm
      split_ifs at hjm ⊢ with hjc hd0 <;> omega
    have hblk_end (j : ℕ) (hjm : j < m) : blkStart j + blkLen j - 1 ≤ n := by
      dsimp [blkStart, blkLen]; rw [hm_def] at hjm
      by_cases hjc : j < c
      · rw [ite_eq_left hjc]
        have hmul : (j + 1) * (k - 1) ≤ c * (k - 1) := Nat.mul_le_mul_right (k - 1) (by omega)
        omega
      · rw [ite_eq_right hjc]
        by_cases hd0 : 0 < d
        · rw [ite_eq_left hd0] at hjm
          have hj_eq : j = c := by omega
          have hstep : (c + 1) * (k - 1) = c * (k - 1) + (k - 1) := by ring
          subst hj_eq; omega
        · rw [ite_eq_right hd0] at hjm
          exact False.elim (hjc hjm)
    have hk_k1 : (k - 1) + 1 = k := Nat.sub_add_cancel (Nat.one_le_of_lt hk)
    have hpert_apply (a : Fin n) :
        (nilBlockPerturbation F n t k *ᵥ v) a =
          (nilpotentBlockMatrix F n 1 t k *ᵥ v) a +
            ∑ j ∈ Finset.range m,
              (nilpotentBlockMatrix F n (j + 2) (blkStart j) (blkLen j + 1) *ᵥ v) a := by
      rw [nilBlockPerturbation_def]
      dsimp only
      rw [← hr_def, ite_eq_right hlt, ← hr'_def, ← hc_def, ← hd_def]
      simp only [Matrix.add_mulVec, Matrix.sum_mulVec, Pi.add_apply, Finset.sum_apply, add_assoc]
      congr 1
      by_cases hd0 : 0 < d
      · simp only [hm_def, hd0, ↓reduceIte, Finset.sum_range_succ, blkLen, blkStart, lt_irrefl]
        congr 1
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [Finset.mem_range] at hj
        simp [hj, hk_k1]
      · simp only [hm_def, hd0, ↓reduceIte, Matrix.zero_mulVec, Pi.zero_apply, add_zero,
          blkLen, blkStart]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [Finset.mem_range] at hj
        simp [hj, hk_k1]
    have hblk_disj_top (a : Fin n) (ha_row : a.1 + 1 = 1 ∨ t ≤ a.1 + 1)
        (ha : a.1 + 1 ≤ t + k - 2) :
        (∑ j ∈ Finset.range m,
          (nilpotentBlockMatrix F n (j + 2) (blkStart j) (blkLen j + 1) *ᵥ v) a) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      rw [Finset.mem_range] at hj
      have hlen := hblk_pos j hj
      have hend := hblk_end j hj
      refine nilpotentBlockMatrix_mulVec_of_notMem (by omega) v a ?_
      rw [mem_nilpotentBlockSupport]
      dsimp [blkStart]
      have hk_p : t + k - 2 < t + (j + 1) * (k - 1) := by
        have hmul : k - 1 ≤ (j + 1) * (k - 1) := Nat.le_mul_of_pos_left (k - 1) (by omega)
        omega
      have := hm_le
      push Not
      refine ⟨by omega, fun h ↦ by omega⟩
    have h0_sub (i : ℕ) (hi : i < k - 2) : v ⟨t - 1 + i, by omega⟩ = 0 := by
      let a : Fin n := ⟨t + i, by omega⟩
      have ha0 := congrFun hv a
      rw [Matrix.add_mulVec, Pi.add_apply, Pi.zero_apply, hpert_apply, hsubdiag,
        dite_eq_right (by dsimp [a]; omega), zero_add,
        hblk_disj_top a (Or.inr (by dsimp [a]; omega)) (by dsimp [a]; omega),
        add_zero, nilpotentBlockMatrix_mulVec_apply hk le_rfl (by omega) (by omega) (by omega)]
        at ha0
      have h1 : ¬ a.1 + 1 = 1 := by dsimp [a]; omega
      have h2 : ¬ a.1 + 1 = t := by dsimp [a]; omega
      have h3 : t + 1 ≤ a.1 + 1 ∧ a.1 + 1 ≤ t + k - 2 := by dsimp [a]; omega
      simp only [h1, h2, h3, ↓reduceIte, zero_add] at ha0
      have hidx : (⟨a.1 - 1, by omega⟩ : Fin n) = ⟨t - 1 + i, by omega⟩ :=
        fin_mk_eq (by dsimp [a]; omega)
      rwa [hidx] at ha0
    have hvk0 : v ⟨t + k - 3, by omega⟩ = v ⟨0, by omega⟩ := by
      let a : Fin n := ⟨0, by omega⟩
      have ha0 := congrFun hv a
      rw [Matrix.add_mulVec, Pi.add_apply, Pi.zero_apply, hpert_apply, hsubdiag,
        dite_eq_right (by dsimp [a]; omega), zero_add,
        hblk_disj_top a (Or.inl rfl) (by dsimp [a]; omega),
        add_zero, nilpotentBlockMatrix_mulVec_apply hk le_rfl (by omega) (by omega) (by omega)]
        at ha0
      have h1 : a.1 + 1 = 1 := rfl
      have h2 : ¬ a.1 + 1 = t := by dsimp [a]; omega
      have h3 : ¬ (t + 1 ≤ a.1 + 1 ∧ a.1 + 1 ≤ t + k - 2) := by dsimp [a]; omega
      rw [ite_eq_left h1, ite_eq_right h2, ite_eq_right h3, add_zero, add_zero] at ha0
      have h0eq : (⟨1 - 1, by omega⟩ : Fin n) = ⟨0, by omega⟩ := rfl
      rw [h0eq] at ha0
      exact (sub_eq_zero.mp ha0).symm
    have hvt2 : v ⟨t - 2, by omega⟩ = 0 := by
      let a : Fin n := ⟨t - 1, by omega⟩
      have ha0 := congrFun hv a
      have ha_sub : 1 ≤ a.1 ∧ a.1 < t := by dsimp [a]; omega
      rw [Matrix.add_mulVec, Pi.add_apply, Pi.zero_apply, hpert_apply, hsubdiag,
        dite_eq_left ha_sub,
        hblk_disj_top a (Or.inr (by dsimp [a]; omega)) (by dsimp [a]; omega), add_zero,
        nilpotentBlockMatrix_mulVec_apply hk le_rfl (by omega) (by omega) (by omega)] at ha0
      have h1 : ¬ a.1 + 1 = 1 := by dsimp [a]; omega
      have h2 : a.1 + 1 = t := by dsimp [a]; omega
      have h3 : ¬ (t + 1 ≤ a.1 + 1 ∧ a.1 + 1 ≤ t + k - 2) := by dsimp [a]; omega
      rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right h3, zero_add, add_zero] at ha0
      have hsum_k :
          (∑ i : Fin (k - 1), v ⟨t + i.1 - 1, by have := i.2; omega⟩) = v ⟨0, by omega⟩ := by
        have hk1_eq : k - 1 = (k - 2) + 1 := by omega
        rw [← Equiv.sum_comp (finCongr hk1_eq.symm)
          (fun i : Fin (k - 1) ↦ v ⟨t + i.1 - 1, by have := i.2; omega⟩),
          Fin.sum_univ_castSucc, Finset.sum_eq_zero, zero_add]
        · have hidx : (⟨t + (finCongr hk1_eq.symm (Fin.last (k - 2))).1 - 1, by
            have := (finCongr hk1_eq.symm (Fin.last (k - 2))).2; omega⟩ : Fin n) =
              ⟨t + k - 3, by omega⟩ :=
            fin_mk_eq (by dsimp [finCongr]; omega)
          rw [hidx, hvk0]
        · intro i _
          have hi := i.2
          have hidx : (⟨t + (finCongr hk1_eq.symm i.castSucc).1 - 1, by
            have := (finCongr hk1_eq.symm i.castSucc).2; omega⟩ : Fin n) =
              ⟨t - 1 + i.1, by omega⟩ :=
            fin_mk_eq (by dsimp [finCongr]; omega)
          rw [hidx, h0_sub i.1 hi]
      have hidx : (⟨a.1 - 1, by omega⟩ : Fin n) = ⟨t - 2, by omega⟩ :=
        fin_mk_eq (by dsimp [a]; omega)
      have h0eq : (⟨1 - 1, by omega⟩ : Fin n) = ⟨0, by omega⟩ := rfl
      rw [hidx, h0eq, hsum_k, sub_self, add_zero] at ha0
      exact ha0
    have hblk_tail (j : ℕ) (hjm : j < m) :
        (∀ (l : ℕ) (hl : l < blkLen j - 1),
          v ⟨blkStart j + l - 1, by
            have := hblk_end j hjm; have := hblk_pos j hjm; dsimp [blkStart] at *; omega⟩ = 0) ∧
        v ⟨blkStart j + blkLen j - 2, by
          have := hblk_end j hjm; have := hblk_pos j hjm; dsimp [blkStart] at *; omega⟩ =
          v ⟨j + 1, by have := hm_le; omega⟩ := by
      have hlen := hblk_pos j hjm
      have hend := hblk_end j hjm
      have hsub (l : ℕ) (hl : l < blkLen j - 1) :
          v ⟨blkStart j + l - 1, by dsimp [blkStart] at *; omega⟩ = 0 := by
        let b' : Fin n := ⟨blkStart j + l, by dsimp [blkStart] at *; omega⟩
        have hb'0 := congrFun hv b'
        have hstart_ge : t + (k - 1) ≤ blkStart j := by
          dsimp [blkStart]
          have : 1 * (k - 1) ≤ (j + 1) * (k - 1) := Nat.mul_le_mul_right (k - 1) (by omega)
          omega
        rw [Matrix.add_mulVec, Pi.add_apply, Pi.zero_apply, hpert_apply, hsubdiag,
          dite_eq_right (by dsimp [b']; omega), zero_add,
          nilpotentBlockMatrix_mulVec_of_notMem hk v b'
            (by rw [mem_nilpotentBlockSupport]; dsimp [b']; omega),
          zero_add, Finset.sum_eq_single j] at hb'0
        · rw [nilpotentBlockMatrix_mulVec_apply (by omega) (by omega) (by omega)
            (by dsimp [blkStart]; omega) (by omega)] at hb'0
          have hf1 : ¬ b'.1 + 1 = j + 2 := by dsimp [b']; have := hm_le; omega
          have hf2 : ¬ b'.1 + 1 = blkStart j := by dsimp [b']; omega
          have hf3 : blkStart j + 1 ≤ b'.1 + 1 ∧
              b'.1 + 1 ≤ blkStart j + (blkLen j + 1) - 2 := by dsimp [b']; omega
          simp only [hf1, hf2, hf3, ↓reduceIte, zero_add] at hb'0
          exact hb'0
        · intro j' hj' hne'
          rw [Finset.mem_range] at hj'
          have hlen' := hblk_pos j' hj'
          have hend' := hblk_end j' hj'
          refine nilpotentBlockMatrix_mulVec_of_notMem (by omega) v b' ?_
          rw [mem_nilpotentBlockSupport]
          dsimp [b', blkStart]
          rcases Nat.lt_trichotomy j j' with h12 | rfl | h21
          · have : (j + 1 + 1) * (k - 1) ≤ (j' + 1) * (k - 1) :=
              Nat.mul_le_mul_right (k - 1) (by omega)
            have : (j + 1 + 1) * (k - 1) = (j + 1) * (k - 1) + (k - 1) := by ring
            have := hm_le; dsimp [blkLen] at hl; split_ifs at hl <;> omega
          · exact False.elim (hne' rfl)
          · have : (j' + 1 + 1) * (k - 1) ≤ (j + 1) * (k - 1) :=
              Nat.mul_le_mul_right (k - 1) (by omega)
            have : (j' + 1 + 1) * (k - 1) = (j' + 1) * (k - 1) + (k - 1) := by ring
            have := hm_le; dsimp [blkLen]; split_ifs <;> omega
        · intro hmem'; exact False.elim (hmem' (Finset.mem_range.mpr hjm))
      refine ⟨hsub, ?_⟩
      let b : Fin n := ⟨blkStart j - 1, by
        have := hlen; have := hend; dsimp [blkStart] at *; omega⟩
      have hb0 := congrFun hv b
      have hstart_ge : t + (k - 1) ≤ blkStart j := by
        dsimp [blkStart]
        have : 1 * (k - 1) ≤ (j + 1) * (k - 1) := Nat.mul_le_mul_right (k - 1) (by omega)
        omega
      rw [Matrix.add_mulVec, Pi.add_apply, Pi.zero_apply, hpert_apply, hsubdiag,
        dite_eq_right (by dsimp [b]; omega), zero_add,
        nilpotentBlockMatrix_mulVec_of_notMem hk v b
          (by rw [mem_nilpotentBlockSupport]; dsimp [b]; omega),
        zero_add, Finset.sum_eq_single j] at hb0
      · rw [nilpotentBlockMatrix_mulVec_apply (by omega) (by omega) (by omega)
          (by dsimp [blkStart]; omega) (by omega)] at hb0
        have hd1 : ¬ b.1 + 1 = j + 2 := by dsimp [b]; have := hm_le; omega
        have hd2 : b.1 + 1 = blkStart j := by dsimp [b]; omega
        have hd3 : ¬ (blkStart j + 1 ≤ b.1 + 1 ∧
            b.1 + 1 ≤ blkStart j + (blkLen j + 1) - 2) := by dsimp [b]; omega
        rw [ite_eq_right hd1, ite_eq_left hd2, ite_eq_right hd3, zero_add, add_zero] at hb0
        obtain ⟨m', hm'⟩ : ∃ m', blkLen j = m' + 1 := ⟨blkLen j - 1, (Nat.sub_add_cancel hlen).symm⟩
        have hsum_tail :
            (∑ l : Fin (blkLen j), v ⟨blkStart j + l.1 - 1, by
              have := l.2; have := hend; dsimp [blkStart] at *; omega⟩) =
              v ⟨blkStart j + blkLen j - 2, by
                have := hend; have := hlen; dsimp [blkStart] at *; omega⟩ := by
          rw [← Equiv.sum_comp (finCongr hm'.symm)
            (fun l : Fin (blkLen j) ↦ v ⟨blkStart j + l.1 - 1, by
              have := l.2; have := hend; dsimp [blkStart] at *; omega⟩),
            Fin.sum_univ_castSucc, Finset.sum_eq_zero, zero_add]
          · exact congrArg v (fin_mk_eq (by dsimp [blkStart]; omega))
          · intro l _
            exact hsub l.1 (by have := l.2; omega)
        have hidx : (⟨j + 2 - 1, by omega⟩ : Fin n) = ⟨j + 1, by have := hm_le; omega⟩ :=
          fin_mk_eq (by omega)
        calc v ⟨blkStart j + blkLen j - 2, by
              have := hend; have := hlen; dsimp [blkStart] at *; omega⟩
            = ∑ l : Fin (blkLen j), v ⟨blkStart j + l.1 - 1, by
                have := l.2; have := hend; dsimp [blkStart] at *; omega⟩ := hsum_tail.symm
          _ = v ⟨j + 2 - 1, by omega⟩ := (sub_eq_zero.mp hb0).symm
          _ = v ⟨j + 1, by have := hm_le; omega⟩ := congrArg v hidx
      · intro j' hj' hne'
        rw [Finset.mem_range] at hj'
        have hlen' := hblk_pos j' hj'
        have hend' := hblk_end j' hj'
        refine nilpotentBlockMatrix_mulVec_of_notMem (by omega) v b ?_
        rw [mem_nilpotentBlockSupport]
        dsimp [b, blkStart]
        rcases Nat.lt_trichotomy j j' with h12 | rfl | h21
        · have : (j + 1 + 1) * (k - 1) ≤ (j' + 1) * (k - 1) :=
            Nat.mul_le_mul_right (k - 1) (by omega)
          have : (j + 1 + 1) * (k - 1) = (j + 1) * (k - 1) + (k - 1) := by ring
          have := hm_le; omega
        · exact False.elim (hne' rfl)
        · have : (j' + 1 + 1) * (k - 1) ≤ (j + 1) * (k - 1) :=
            Nat.mul_le_mul_right (k - 1) (by omega)
          have : (j' + 1 + 1) * (k - 1) = (j' + 1) * (k - 1) + (k - 1) := by ring
          have := hm_le; dsimp [blkLen]; split_ifs <;> omega
      · intro hmem'; exact False.elim (hmem' (Finset.mem_range.mpr hjm))
    have hv_lt_t (i : ℕ) (hi : i < t - 1) : v ⟨i, by omega⟩ = 0 := by
      by_cases hi2 : i = t - 2
      · have hidx : (⟨i, by omega⟩ : Fin n) = ⟨t - 2, by omega⟩ := fin_mk_eq hi2
        rw [hidx, hvt2]
      · let a : Fin n := ⟨i + 1, by omega⟩
        have ha0 := congrFun hv a
        have ha_sub : 1 ≤ a.1 ∧ a.1 < t := by dsimp [a]; omega
        rw [Matrix.add_mulVec, Pi.add_apply, Pi.zero_apply, hpert_apply, hsubdiag,
          dite_eq_left ha_sub,
          nilpotentBlockMatrix_mulVec_apply hk le_rfl (by omega) (by omega) (by omega)] at ha0
        have h1 : ¬ a.1 + 1 = 1 := by dsimp [a]; omega
        have h2 : ¬ a.1 + 1 = t := by dsimp [a]; omega
        have h3 : ¬ (t + 1 ≤ a.1 + 1 ∧ a.1 + 1 ≤ t + k - 2) := by dsimp [a]; omega
        simp only [h1, h2, h3, ↓reduceIte, add_zero] at ha0
        have hsum_j :
            (∑ j ∈ Finset.range m,
              (nilpotentBlockMatrix F n (j + 2) (blkStart j) (blkLen j + 1) *ᵥ v) a) = 0 := by
          by_cases him : i < m
          · rw [Finset.sum_eq_single i]
            · have hlen := hblk_pos i him
              have hend := hblk_end i him
              rw [nilpotentBlockMatrix_mulVec_apply (by omega) (by omega) (by omega)
                (by dsimp [blkStart]; omega) (by omega)]
              have hb1 : i + 1 + 1 = i + 2 := rfl
              have hb2 : ¬ i + 1 + 1 = blkStart i := by dsimp [blkStart]; omega
              have hb3 : ¬ (blkStart i + 1 ≤ i + 1 + 1 ∧
                  i + 1 + 1 ≤ blkStart i + (blkLen i + 1) - 2) := by dsimp [blkStart]; omega
              rw [ite_eq_left hb1, ite_eq_right hb2, ite_eq_right hb3, add_zero, add_zero]
              have hidx1 : (⟨i + 2 - 1, by omega⟩ : Fin n) = ⟨i + 1, by omega⟩ :=
                fin_mk_eq (by omega)
              have hidx2 : (⟨blkStart i + (blkLen i + 1) - 3, by omega⟩ : Fin n) =
                  ⟨blkStart i + blkLen i - 2, by
                    have := hend; have := hlen; dsimp [blkStart] at *; omega⟩ :=
                fin_mk_eq (by omega)
              rw [hidx1, hidx2, (hblk_tail i him).2, sub_self]
            · intro j hj hne
              rw [Finset.mem_range] at hj
              have hlen := hblk_pos j hj
              refine nilpotentBlockMatrix_mulVec_of_notMem (by omega) v a ?_
              rw [mem_nilpotentBlockSupport]; dsimp [a, blkStart]
              have h1 : 1 * (k - 1) ≤ (j + 1) * (k - 1) := Nat.mul_le_mul_right (k - 1) (by omega)
              have h2 : 1 * (k - 1) = k - 1 := one_mul (k - 1)
              have := hm_le; omega
            · intro hmem; exact False.elim (hmem (Finset.mem_range.mpr him))
          · refine Finset.sum_eq_zero fun j hj ↦ ?_
            rw [Finset.mem_range] at hj
            have hlen := hblk_pos j hj
            refine nilpotentBlockMatrix_mulVec_of_notMem (by omega) v a ?_
            rw [mem_nilpotentBlockSupport]; dsimp [a, blkStart]
            have h1 : 1 * (k - 1) ≤ (j + 1) * (k - 1) := Nat.mul_le_mul_right (k - 1) (by omega)
            have h2 : 1 * (k - 1) = k - 1 := one_mul (k - 1)
            have := hm_le; omega
        have hidx : (⟨a.1 - 1, by omega⟩ : Fin n) = ⟨i, by omega⟩ := rfl
        rw [hsum_j, add_zero, add_zero, hidx] at ha0
        exact ha0
    ext a
    have ha_lt := a.2
    rw [Pi.zero_apply]
    by_cases hat1 : a.1 < t - 1
    · exact hv_lt_t a.1 hat1
    · by_cases hatk : a.1 < t + k - 2
      · by_cases hatk3 : a.1 = t + k - 3
        · have ha_eq : a = ⟨t + k - 3, by omega⟩ := Fin.ext hatk3
          rw [ha_eq, hvk0]
          exact hv_lt_t 0 (by omega)
        · have hk_eq : t + k - 3 = (t - 1) + (k - 2) := by omega
          have hlt_k2 : a.1 - (t - 1) < k - 2 := by omega
          have ha_eq : a = ⟨t - 1 + (a.1 - (t - 1)), by omega⟩ := Fin.ext (by dsimp; omega)
          rw [ha_eq]
          exact h0_sub (a.1 - (t - 1)) hlt_k2
      · have hblock_cover :
            ∃ j < m, blkStart j ≤ a.1 + 1 ∧ a.1 + 1 ≤ blkStart j + blkLen j - 1 := by
          set off := a.1 - (t + k - 2) with hoff_def
          have hoff_t : off + (t + k - 2) = a.1 := by omega
          have hoff_lt : off < r' := by omega
          set q' := off / (k - 1) with hq'_def
          have hq_div : q' * (k - 1) + off % (k - 1) = off := Nat.div_add_mod' off (k - 1)
          have hq_lt : off % (k - 1) < k - 1 := Nat.mod_lt off hk1
          by_cases hqc : q' < c
          · refine ⟨q', ?_, ?_, ?_⟩
            · rw [hm_def]; split_ifs <;> omega
            · dsimp [blkStart]; rw [← hoff_t, ← hq_div]
              have : (q' + 1) * (k - 1) = q' * (k - 1) + (k - 1) := by ring
              omega
            · dsimp [blkStart, blkLen]
              rw [ite_eq_left hqc, ← hoff_t, ← hq_div]
              have : (q' + 1) * (k - 1) = q' * (k - 1) + (k - 1) := by ring
              omega
          · have hq_eq : q' = c := by
              have h1 : q' * (k - 1) ≤ c * (k - 1) + d := by omega
              by_contra hne
              have h2 : (c + 1) * (k - 1) ≤ q' * (k - 1) :=
                Nat.mul_le_mul_right (k - 1) (by omega)
              have h3 : (c + 1) * (k - 1) = c * (k - 1) + (k - 1) := by ring
              omega
            rw [← hq_div, hq_eq] at hoff_lt
            have hd0 : 0 < d := by omega
            refine ⟨c, ?_, ?_, ?_⟩
            · rw [hm_def, ite_eq_left hd0]; omega
            · dsimp [blkStart]; rw [← hoff_t, ← hq_div, hq_eq]
              have : (c + 1) * (k - 1) = c * (k - 1) + (k - 1) := by ring
              omega
            · dsimp [blkStart, blkLen]
              rw [ite_eq_right (lt_irrefl c), ← hoff_t, ← hq_div, hq_eq]
              have : (c + 1) * (k - 1) = c * (k - 1) + (k - 1) := by ring
              omega
        obtain ⟨j, hjm, hs_le, he_le⟩ := hblock_cover
        have hlen := hblk_pos j hjm
        have hend := hblk_end j hjm
        by_cases hlast : a.1 + 1 = blkStart j + blkLen j - 1
        · have ha_eq : a = ⟨blkStart j + blkLen j - 2, by
            have := hend; have := hlen; dsimp [blkStart] at *; omega⟩ := fin_mk_eq (by omega)
          rw [ha_eq, (hblk_tail j hjm).2]
          exact hv_lt_t (j + 1) (by have := hm_le; omega)
        · have hsub := (hblk_tail j hjm).1 (a.1 + 1 - blkStart j) (by omega)
          have ha_eq : a = ⟨blkStart j + (a.1 + 1 - blkStart j) - 1, by
            have := hend; have := hlen; dsimp [blkStart] at *; omega⟩ := fin_mk_eq (by omega)
          rw [ha_eq, hsub]

/-- **Proposition 2.5** (`\label{nilB}`, repaired bound): let $F$ be a field, $k \ge 2$, and let
$C = \mathrm{nilpotentSubdiagBlock}\ F\ n\ t$ consist of a nilpotent block of type (iii) and size
$t$ ($2 \le t \le n$, hence $n \ge 2$) together with $r = n - t$ zero blocks of type (ii). If
$r \le k - 2 + (t - 2)(k - 1)$, then there exists a nilpotent matrix $N_C \in M_n(F)$ with
$N_C^k = 0$ such that $C + N_C$ is invertible. -/
theorem exists_pow_eq_zero_add_isUnit_nilpotentSubdiagBlock {F : Type*} [Field F]
    {n t k : ℕ} (hk : 2 ≤ k) (ht2 : 2 ≤ t) (htn : t ≤ n)
    (hr : n - t ≤ (k - 2) + (t - 2) * (k - 1)) :
    ∃ N_C : Matrix (Fin n) (Fin n) F,
      N_C ^ k = 0 ∧ IsUnit (nilpotentSubdiagBlock F n t + N_C) :=
  ⟨nilBlockPerturbation F n t k, nilBlockPerturbation_pow_eq_zero F hk ht2 htn hr,
    isUnit_nilpotentSubdiagBlock_add_nilBlockPerturbation hk ht2 htn hr⟩

/-- Rank-condition form of Proposition 2.5: when $\mathrm{rank}(C) = t - 1 \ge n / k$, there
exists $N_C \in M_n(F)$ with $N_C^k = 0$ such that $C + N_C$ is invertible. -/
theorem exists_pow_eq_zero_add_isUnit_nilpotentSubdiagBlock_of_div_le_rank {F : Type*} [Field F]
    {n t k : ℕ} (hk : 2 ≤ k) (ht2 : 2 ≤ t) (htn : t ≤ n)
    (hrank : (n : ℚ) / (k : ℚ) ≤ ((nilpotentSubdiagBlock F n t).rank : ℚ)) :
    ∃ N_C : Matrix (Fin n) (Fin n) F,
      N_C ^ k = 0 ∧ IsUnit (nilpotentSubdiagBlock F n t + N_C) :=
  exists_pow_eq_zero_add_isUnit_nilpotentSubdiagBlock hk ht2 htn
    ((sub_le_pred_add_mul_pred_iff_div_le_rank_nilpotentSubdiagBlock hk ht2 htn).mpr hrank)

/-- Counterexample to the misprinted bound $r \le k - 2 + (t - 1)(k - 1)$ in Proposition 2.5:
at $(n, t, k) = (3, 2, 2)$, one has $r = 1 \le 0 + 1 \cdot 1$, yet
$\mathrm{rank}(\mathrm{nilpotentSubdiagBlock}\ F\ 3\ 2) = 1 < 3 / 2$ and no $N_C \in M_3(F)$ with
$N_C^2 = 0$ makes $\mathrm{nilpotentSubdiagBlock}\ F\ 3\ 2 + N_C$ invertible. -/
theorem not_exists_pow_eq_zero_add_isUnit_nilpotentSubdiagBlock_three_two (F : Type*) [Field F] :
    (nilpotentSubdiagBlock F 3 2).rank = 1 ∧
      3 - 2 ≤ (2 - 2) + (2 - 1) * (2 - 1) ∧
      ¬ ∃ N_C : Matrix (Fin 3) (Fin 3) F,
          N_C ^ 2 = 0 ∧ IsUnit (nilpotentSubdiagBlock F 3 2 + N_C) := by
  have hrank : (nilpotentSubdiagBlock F 3 2).rank = 1 := by
    rw [rank_nilpotentSubdiagBlock F (by omega)]
  refine ⟨hrank, by omega, ?_⟩
  rintro ⟨N_C, hN2, hU⟩
  have hneg2 : (-N_C) ^ 2 = 0 := by rw [neg_pow_two, hN2]
  have heq : nilpotentSubdiagBlock F 3 2 = (nilpotentSubdiagBlock F 3 2 + N_C) + (-N_C) := by abel
  have hle := (rank_ge_div_of_eq_isUnit_add_pow_eq_zero (by omega) hU hneg2 heq).2
  omega

/-- **Example 2.6**: for $k = 4$, $n = 9$, $t = 4$, and
$C = \mathrm{nilpotentSubdiagBlock}\ F\ 9\ 4$, we have $N_C = N_{1,4,4} + N_{2,7,4}$,
$N_C^4 = 0$, and $C + N_C$ is invertible over any field $F$. -/
theorem example_nilB_nine_four (F : Type*) [Field F] :
    let C : Matrix (Fin 9) (Fin 9) F := nilpotentSubdiagBlock F 9 4
    let N_C : Matrix (Fin 9) (Fin 9) F := nilBlockPerturbation F 9 4 4
    C.rank = 3 ∧
      N_C = nilpotentBlockMatrix F 9 1 4 4 + nilpotentBlockMatrix F 9 2 7 4 ∧
      N_C ^ 4 = 0 ∧
      IsUnit (C + N_C) := by
  intro C N_C
  have hNC : N_C = nilpotentBlockMatrix F 9 1 4 4 + nilpotentBlockMatrix F 9 2 7 4 := by
    dsimp [N_C]
    rw [nilBlockPerturbation_def]
    simp
  refine ⟨rank_nilpotentSubdiagBlock F (by omega), hNC,
    nilBlockPerturbation_pow_eq_zero F (by omega) (by omega) (by omega) (by omega),
    isUnit_nilpotentSubdiagBlock_add_nilBlockPerturbation (by omega) (by omega) (by omega)
      (by omega)⟩

end NilpotentBlockPerturbation

end Papers.arxiv_2302_12751
