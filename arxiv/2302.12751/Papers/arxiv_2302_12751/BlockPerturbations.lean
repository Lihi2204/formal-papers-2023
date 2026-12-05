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

public import Papers.arxiv_2302_12751.NilpotentBlocks

import PaperLib.LinearAlgebra.Matrix.RationalCanonicalForm
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Linarith

/-!
# Nilpotent Perturbations of Invertible Companion Blocks (Proposition 2.3 & Example 2.4)

Constructive nilpotent perturbation $N_B \in M_n(F)$ of index at most $k$ making a single
invertible companion block $C(q(x))$ (type (i), $q(0) \ne 0$) bordered by $r = n - t$ zero blocks
of size $1$ (type (ii)) invertible after addition, together with the worked $9 \times 9$ Example 2.4
from `arXiv:2302.12751v1` (`main.tex`, lines 201–364).

## Main declarations

- `Papers.arxiv_2302_12751.invBlockPerturbation`,
  `Papers.arxiv_2302_12751.invBlockPerturbation_pow_eq_zero`,
  `Papers.arxiv_2302_12751.isUnit_companionWithZeroBlocks_add_invBlockPerturbation`,
  `Papers.arxiv_2302_12751.exists_pow_eq_zero_add_isUnit_companionWithZeroBlocks`:
  Proposition 2.3 and its equivalent rank condition $\mathrm{rank}(B) \ge n / k$.
- `Papers.arxiv_2302_12751.example_invB_nine_five`:
  Example 2.4 for $k = 5$, $n = 9$, and $q(x) = x^2 - x - 1$.

## Source correspondence

- Proposition 2.3 (`\label{invB}`, `main.tex` lines 201–266):
  `invBlockPerturbation`, `sub_le_mul_pred_iff_div_le_rank_companionWithZeroBlocks`,
  `invBlockPerturbation_pow_eq_zero`, `isUnit_companionWithZeroBlocks_add_invBlockPerturbation`,
  `exists_pow_eq_zero_add_isUnit_companionWithZeroBlocks`,
  `exists_pow_eq_zero_add_isUnit_companionWithZeroBlocks_of_div_le_rank`.
- Example 2.4 (`main.tex` lines 270–364): `example_invB_nine_five`.
-/

public section

namespace Papers.arxiv_2302_12751

open PaperLib Matrix Polynomial

/-! ### 1. Kernel criterion for invertibility and `nilpotentBlockMatrix` action on vectors -/

section KernelCriterion

private lemma fin_mk_eq {n x y : ℕ} {hx : x < n} {hy : y < n} (h : x = y) :
    (⟨x, hx⟩ : Fin n) = ⟨y, hy⟩ :=
  Fin.ext h

theorem isUnit_of_mulVec_eq_zero_imp {F : Type*} [Field F] {n : ℕ}
    {M : Matrix (Fin n) (Fin n) F} (hinj : ∀ v : Fin n → F, M *ᵥ v = 0 → v = 0) :
    IsUnit M := by
  refine Matrix.mulVec_injective_iff_isUnit.mp fun v w hvw ↦ ?_
  have hsub : M *ᵥ (v - w) = 0 := by rw [Matrix.mulVec_sub, hvw, sub_self]
  exact sub_eq_zero.mp (hinj (v - w) hsub)

theorem nilpotentBlockMatrix_mulVec_apply {F : Type*} [Ring F] {n r s k : ℕ}
    (hk : 2 ≤ k) (hr1 : 1 ≤ r) (hrn : r ≤ n) (hs1 : 1 ≤ s) (hsk : s + k - 2 ≤ n)
    (v : Fin n → F) (a : Fin n) :
    (nilpotentBlockMatrix F n r s k *ᵥ v) a =
      (if a.1 + 1 = r then v ⟨r - 1, by omega⟩ - v ⟨s + k - 3, by omega⟩ else 0) +
      (if a.1 + 1 = s then
        v ⟨r - 1, by omega⟩ - ∑ i : Fin (k - 1), v ⟨s + i.1 - 1, by have := i.2; omega⟩ else 0) +
      (if s + 1 ≤ a.1 + 1 ∧ a.1 + 1 ≤ s + k - 2 then v ⟨a.1 - 1, by omega⟩ else 0) := by
  rw [nilpotentBlockMatrix_def, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.sub_mulVec,
    Matrix.add_mulVec, Matrix.sum_mulVec, Matrix.sum_mulVec]
  simp only [Pi.add_apply, Pi.sub_apply, Finset.sum_apply]
  have hunit {i j : ℕ} (hi1 : 1 ≤ i) (hin : i ≤ n) (hj1 : 1 ≤ j) (hjn : j ≤ n) :
      (matUnit F n i j *ᵥ v) a = if a.1 + 1 = i then v ⟨j - 1, by omega⟩ else 0 := by
    rw [matUnit_mulVec hi1 hin hj1 hjn, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite,
      mul_one, mul_zero]
    by_cases ha : a.1 + 1 = i
    · have ha' : a = ⟨i - 1, by omega⟩ := fin_mk_eq (by omega)
      rw [ha']
      simp [show i - 1 + 1 = i by omega]
    · have ha' : a ≠ ⟨i - 1, by omega⟩ := fun h ↦
        ha (by have := congrArg Fin.val h; dsimp at this; omega)
      simp [ha, ha']
  rw [hunit hr1 hrn hr1 hrn, hunit hs1 (by omega) hr1 hrn,
    hunit hr1 hrn (by omega) hsk]
  have hs_sum :
      (∑ i ∈ Finset.range (k - 1), (matUnit F n s (s + i) *ᵥ v) a) =
        if a.1 + 1 = s then ∑ i : Fin (k - 1), v ⟨s + i.1 - 1, by have := i.2; omega⟩ else 0 := by
    by_cases ha : a.1 + 1 = s
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd ha h, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi := i.2
      rw [hunit hs1 (by omega) (by omega) (by omega), ite_eq_left_iff.mpr fun h ↦ absurd ha h]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h ha]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      rw [Finset.mem_range] at hi
      rw [hunit hs1 (by omega) (by omega) (by omega), ite_eq_right_iff.mpr fun h ↦ absurd h ha]
  have hsub_sum :
      (∑ i ∈ Finset.range (k - 2), (matUnit F n (s + i + 1) (s + i) *ᵥ v) a) =
        if s + 1 ≤ a.1 + 1 ∧ a.1 + 1 ≤ s + k - 2 then v ⟨a.1 - 1, by omega⟩ else 0 := by
    by_cases ha : s + 1 ≤ a.1 + 1 ∧ a.1 + 1 ≤ s + k - 2
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd ha h]
      let i₀ : ℕ := a.1 - s
      rw [Finset.sum_eq_single i₀]
      · rw [hunit (by omega) (by omega) (by omega) (by omega),
          ite_eq_left_iff.mpr (by dsimp [i₀]; omega)]
        congr 1
        exact fin_mk_eq (by dsimp [i₀]; omega)
      · intro i hi hne
        rw [Finset.mem_range] at hi
        rw [hunit (by omega) (by omega) (by omega) (by omega),
          ite_eq_right_iff.mpr (by dsimp [i₀] at hne; omega)]
      · intro hmem
        exact False.elim (hmem (Finset.mem_range.mpr (by dsimp [i₀]; omega)))
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h ha]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      rw [Finset.mem_range] at hi
      rw [hunit (by omega) (by omega) (by omega) (by omega), ite_eq_right_iff.mpr (by omega)]
  rw [hs_sum, hsub_sum]
  have hk23 : (⟨s + k - 2 - 1, by omega⟩ : Fin n) = ⟨s + k - 3, by omega⟩ := fin_mk_eq (by omega)
  rw [hk23]
  by_cases har : a.1 + 1 = r
  · by_cases has : a.1 + 1 = s
    · have hnot' : ¬ (s + 1 ≤ s ∧ s ≤ s + k - 2) := by omega
      have hrs : r = s := by omega
      simp only [har, hnot', hrs, ↓reduceIte, add_zero]
      abel
    · have hrs : r ≠ s := by omega
      by_cases hmid : s + 1 ≤ a.1 + 1 ∧ a.1 + 1 ≤ s + k - 2
      · simp only [har, hrs, ↓reduceIte]
        abel
      · simp only [har, hrs, ↓reduceIte, add_zero]
        abel
  · by_cases has : a.1 + 1 = s
    · have hnot' : ¬ (s + 1 ≤ s ∧ s ≤ s + k - 2) := by omega
      have hsr : s ≠ r := by omega
      simp only [has, hnot', hsr, ↓reduceIte, zero_add, add_zero]
      abel
    · by_cases hmid : s + 1 ≤ a.1 + 1 ∧ a.1 + 1 ≤ s + k - 2
      · simp only [har, has, hmid, ↓reduceIte]
        abel
      · simp only [har, has, hmid, ↓reduceIte, add_zero]
        abel

theorem nilpotentBlockMatrix_mulVec_of_notMem {F : Type*} [Ring F] {n r s k : ℕ}
    (hk : 2 ≤ k) (v : Fin n → F) (a : Fin n)
    (ha : a.1 + 1 ∉ nilpotentBlockSupport r s k) :
    (nilpotentBlockMatrix F n r s k *ᵥ v) a = 0 := by
  rw [Matrix.mulVec, dotProduct]
  refine Finset.sum_eq_zero fun b _ ↦ ?_
  rw [nilpotentBlockMatrix_apply_eq_zero_of_notMem hk (Or.inl ha), zero_mul]

end KernelCriterion

/-! ### 2. Proposition 2.3 and Example 2.4 -/

section InvertibleBlockPerturbation

/-- The nilpotent perturbation $N_B \in M_n(F)$ from Proposition 2.3 for a size-$t$ invertible
block bordered by $r = n - t$ zero blocks of size $1$ with nilpotency bound $k$. -/
def invBlockPerturbation (F : Type*) [Ring F] (n t k : ℕ) : Matrix (Fin n) (Fin n) F :=
  if k ≤ 1 ∨ n ≤ t then 0
  else
    let r := n - t
    let c := r / (k - 1)
    let d := r % (k - 1)
    (∑ j ∈ Finset.range c, nilpotentBlockMatrix F n (j + 1) (t + 1 + j * (k - 1)) k) +
      if 0 < d then nilpotentBlockMatrix F n (c + 1) (t + 1 + c * (k - 1)) (d + 1) else 0

theorem invBlockPerturbation_def (F : Type*) [Ring F] (n t k : ℕ) :
    invBlockPerturbation F n t k =
      if k ≤ 1 ∨ n ≤ t then 0
      else
        let r := n - t
        let c := r / (k - 1)
        let d := r % (k - 1)
        (∑ j ∈ Finset.range c, nilpotentBlockMatrix F n (j + 1) (t + 1 + j * (k - 1)) k) +
          if 0 < d then nilpotentBlockMatrix F n (c + 1) (t + 1 + c * (k - 1)) (d + 1) else 0 := by
  rfl

/-- Rank equivalence in Proposition 2.3: $n - t \le t (k - 1)$ if and only if
$n / k \le \mathrm{rank}(B)$ for $B = \mathrm{companionWithZeroBlocks}\ F\ n\ t\ q$ with
$1 \le t \le n$, $1 \le k$, and $q(0) \ne 0$. -/
theorem sub_le_mul_pred_iff_div_le_rank_companionWithZeroBlocks {F : Type*} [Field F]
    {n t k : ℕ} {q : F[X]} (hk : 1 ≤ k) (ht1 : 1 ≤ t) (htn : t ≤ n) (hq : q.coeff 0 ≠ 0) :
    n - t ≤ t * (k - 1) ↔
      (n : ℚ) / (k : ℚ) ≤ ((companionWithZeroBlocks F n t q).rank : ℚ) := by
  rw [div_le_cast_rank_iff hk, rank_companionWithZeroBlocks ht1 htn hq]
  have htk : k * t = t + t * (k - 1) := by
    calc k * t = t * (1 + (k - 1)) := by rw [Nat.mul_comm, Nat.add_sub_cancel' hk]
      _ = t + t * (k - 1) := by ring
  omega

/-- Under the hypotheses of Proposition 2.3, `(invBlockPerturbation F n t k) ^ k = 0`. -/
theorem invBlockPerturbation_pow_eq_zero (F : Type*) [Ring F] {n t k : ℕ}
    (hk : 1 ≤ k) (hr : n - t ≤ t * (k - 1)) :
    invBlockPerturbation F n t k ^ k = 0 := by
  rw [invBlockPerturbation_def]
  by_cases htriv : k ≤ 1 ∨ n ≤ t
  · rw [ite_eq_left htriv, zero_pow (Nat.one_le_iff_ne_zero.mp hk)]
  · rw [ite_eq_right htriv]
    push Not at htriv
    obtain ⟨hk2, htn_lt⟩ := htriv
    set r := n - t with hr_def
    set c := r / (k - 1) with hc_def
    set d := r % (k - 1) with hd_def
    have hk1 : 1 ≤ k - 1 := by omega
    have hdiv : c * (k - 1) + d = r := Nat.div_add_mod' r (k - 1)
    have hdlt : d < k - 1 := Nat.mod_lt r hk1
    have hc_le : c ≤ t := by
      have : c * (k - 1) ≤ t * (k - 1) := by omega
      exact Nat.le_of_mul_le_mul_right this hk1
    have hcd_le : 0 < d → c + 1 ≤ t := fun hd0 ↦ by
      by_contra hgt
      have h1 : t * (k - 1) ≤ c * (k - 1) := Nat.mul_le_mul_right (k - 1) (by omega)
      omega
    set m : ℕ := if 0 < d then c + 1 else c with hm_def
    let term : ℕ → Matrix (Fin n) (Fin n) F := fun j ↦
      if j < c then nilpotentBlockMatrix F n (j + 1) (t + 1 + j * (k - 1)) k
      else nilpotentBlockMatrix F n (c + 1) (t + 1 + c * (k - 1)) (d + 1)
    have hsum_eq :
        (∑ j ∈ Finset.range c, nilpotentBlockMatrix F n (j + 1) (t + 1 + j * (k - 1)) k) +
          (if 0 < d then nilpotentBlockMatrix F n (c + 1) (t + 1 + c * (k - 1)) (d + 1) else 0) =
            ∑ j ∈ Finset.range m, term j := by
      by_cases hd0 : 0 < d
      · simp only [hm_def, hd0, ↓reduceIte, Finset.sum_range_succ, term, lt_irrefl]
        congr 1
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [Finset.mem_range] at hj
        simp [hj]
      · simp only [hm_def, hd0, ↓reduceIte, add_zero, term]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [Finset.mem_range] at hj
        simp [hj]
    rw [hsum_eq]
    refine sum_pow_eq_zero_of_pairwise_mul_eq_zero (Finset.range m) term hk ?_ ?_
    · intro j₁ hj₁ j₂ hj₂ hne
      rw [Finset.mem_range] at hj₁ hj₂
      have hsup (j : ℕ) (hjm : j < m) :
          ∃ k' s', 2 ≤ k' ∧
            term j = nilpotentBlockMatrix F n (j + 1) s' k' ∧
            nilpotentBlockSupport (j + 1) s' k' ⊆
              {j + 1} ∪ {x : ℕ | t + 1 + j * (k - 1) ≤ x ∧ x ≤ t + (j + 1) * (k - 1)} := by
        by_cases hjc : j < c
        · refine ⟨k, t + 1 + j * (k - 1), hk2, by simp [term, hjc], ?_⟩
          intro x hx
          rw [mem_nilpotentBlockSupport] at hx
          rcases hx with rfl | ⟨hx1, hx2⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hx1, by
              have : (j + 1) * (k - 1) = j * (k - 1) + (k - 1) := by ring
              omega⟩
        · have hd0 : 0 < d := by rw [hm_def] at hjm; split_ifs at hjm with h <;> omega
          have hj_eq : j = c := by rw [hm_def, ite_eq_left hd0] at hjm; omega
          have hterm : term j = nilpotentBlockMatrix F n (j + 1) (t + 1 + c * (k - 1)) (d + 1) := by
            simp [term, hj_eq]
          refine ⟨d + 1, t + 1 + c * (k - 1), by omega, hterm, ?_⟩
          intro x hx
          rw [mem_nilpotentBlockSupport] at hx
          rw [hj_eq] at hx ⊢
          rcases hx with rfl | ⟨hx1, hx2⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hx1, by
              have : (c + 1) * (k - 1) = c * (k - 1) + (k - 1) := by ring
              omega⟩
      obtain ⟨k₁, s₁, hk₁, hterm₁, hsub₁⟩ := hsup j₁ hj₁
      obtain ⟨k₂, s₂, hk₂', hterm₂, hsub₂⟩ := hsup j₂ hj₂
      rw [hterm₁, hterm₂]
      refine nilpotentBlockMatrix_mul_eq_zero_of_disjoint F n hk₁ hk₂' ?_
      rw [Set.disjoint_left]
      intro x hx₁ hx₂
      have hx₁' := hsub₁ hx₁
      have hx₂' := hsub₂ hx₂
      have hj₁_le : j₁ + 1 ≤ t := by
        by_cases hj₁c : j₁ < c
        · omega
        · rw [hm_def] at hj₁
          have hd0 : 0 < d := by split_ifs at hj₁ with h <;> omega
          rw [ite_eq_left hd0] at hj₁
          have := hcd_le hd0; omega
      have hj₂_le : j₂ + 1 ≤ t := by
        by_cases hj₂c : j₂ < c
        · omega
        · rw [hm_def] at hj₂
          have hd0 : 0 < d := by split_ifs at hj₂ with h <;> omega
          rw [ite_eq_left hd0] at hj₂
          have := hcd_le hd0; omega
      rcases hx₁' with rfl | ⟨ha1, ha2⟩ <;> rcases hx₂' with h2 | ⟨hb1, hb2⟩
      · rw [Set.mem_singleton_iff] at h2; exact hne (by omega)
      · have h1 : 1 * (k - 1) ≤ (j₂ + 1) * (k - 1) := Nat.mul_le_mul_right (k - 1) (by omega)
        have h2' : 1 * (k - 1) = k - 1 := one_mul (k - 1)
        omega
      · rw [Set.mem_singleton_iff] at h2
        have h1 : 1 * (k - 1) ≤ (j₁ + 1) * (k - 1) := Nat.mul_le_mul_right (k - 1) (by omega)
        have h2' : 1 * (k - 1) = k - 1 := one_mul (k - 1)
        omega
      · have hlt_or : j₁ + 1 ≤ j₂ ∨ j₂ + 1 ≤ j₁ := by omega
        rcases hlt_or with h12 | h21
        · have hmul : (j₁ + 1) * (k - 1) ≤ j₂ * (k - 1) := Nat.mul_le_mul_right (k - 1) h12
          omega
        · have hmul : (j₂ + 1) * (k - 1) ≤ j₁ * (k - 1) := Nat.mul_le_mul_right (k - 1) h21
          omega
    · intro j hj
      rw [Finset.mem_range] at hj
      by_cases hjc : j < c
      · simp only [term, hjc, ↓reduceIte]
        have hmul : (j + 1) * (k - 1) ≤ c * (k - 1) := Nat.mul_le_mul_right (k - 1) (by omega)
        have hstep : (j + 1) * (k - 1) = j * (k - 1) + (k - 1) := by ring
        exact nilpotentBlockMatrix_pow_eq_zero F hk2 (by omega) (by omega) (by omega)
      · simp only [term, hjc, ↓reduceIte]
        have hd0 : 0 < d := by rw [hm_def] at hj; split_ifs at hj with h <;> omega
        have hj_eq : j = c := by rw [hm_def, ite_eq_left hd0] at hj; omega
        have hcd := hcd_le hd0
        have hpow_d := nilpotentBlockMatrix_pow_eq_zero F (n := n) (k := d + 1) (r := c + 1)
          (s := t + 1 + c * (k - 1)) (by omega) (by omega) (by omega) (by omega)
        have hk_eq : k = (d + 1) + (k - (d + 1)) := by omega
        calc nilpotentBlockMatrix F n (c + 1) (t + 1 + c * (k - 1)) (d + 1) ^ k
            = nilpotentBlockMatrix F n (c + 1) (t + 1 + c * (k - 1)) (d + 1) ^
                ((d + 1) + (k - (d + 1))) := by rw [← hk_eq]
          _ = 0 := by rw [pow_add, hpow_d, zero_mul]

/-- Under the hypotheses of Proposition 2.3,
`companionWithZeroBlocks F n t q + invBlockPerturbation F n t k` is invertible. -/
theorem isUnit_companionWithZeroBlocks_add_invBlockPerturbation {F : Type*} [Field F]
    {n t k : ℕ} {q : F[X]} (hk : 1 ≤ k) (ht1 : 1 ≤ t) (htn : t ≤ n) (hq : q.coeff 0 ≠ 0)
    (hr : n - t ≤ t * (k - 1)) :
    IsUnit (companionWithZeroBlocks F n t q + invBlockPerturbation F n t k) := by
  by_cases htriv : k ≤ 1 ∨ n ≤ t
  · have hnt : n = t := by
      rcases htriv with hk1 | hnt'
      · have : k - 1 = 0 := by omega
        rw [this, mul_zero] at hr; omega
      · omega
    subst hnt
    rw [invBlockPerturbation_def, ite_eq_left (Or.inr le_rfl), add_zero]
    have hcomp : companionWithZeroBlocks F n n q = Matrix.companion n q := by
      ext a b
      rw [companionWithZeroBlocks_def, topLeftBlock_apply_lt n _ a.2 b.2]
    rw [hcomp]
    obtain ⟨d, rfl⟩ : ∃ d, n = d + 1 := ⟨n - 1, (Nat.sub_add_cancel ht1).symm⟩
    exact isUnit_companion_of_coeff_zero_ne_zero hq
  · push Not at htriv
    obtain ⟨hk2, htn_lt⟩ := htriv
    set r := n - t with hr_def
    set c := r / (k - 1) with hc_def
    set d := r % (k - 1) with hd_def
    have hk1 : 1 ≤ k - 1 := by omega
    have hdiv : c * (k - 1) + d = r := Nat.div_add_mod' r (k - 1)
    have hdlt : d < k - 1 := Nat.mod_lt r hk1
    have hc_le : c ≤ t := by
      have : c * (k - 1) ≤ t * (k - 1) := by omega
      exact Nat.le_of_mul_le_mul_right this hk1
    have hcd_le : 0 < d → c + 1 ≤ t := fun hd0 ↦ by
      by_contra hgt
      have h1 : t * (k - 1) ≤ c * (k - 1) := Nat.mul_le_mul_right (k - 1) (by omega)
      omega
    set m : ℕ := if 0 < d then c + 1 else c with hm_def
    have hm_le : m ≤ t := by
      rw [hm_def]; split_ifs with hd0
      · exact hcd_le hd0
      · exact hc_le
    let blkLen : ℕ → ℕ := fun j ↦ if j < c then k - 1 else d
    let blkStart : ℕ → ℕ := fun j ↦ t + 1 + j * (k - 1)
    have hblk_pos (j : ℕ) (hjm : j < m) : 1 ≤ blkLen j := by
      dsimp [blkLen]; rw [hm_def] at hjm
      split_ifs at hjm ⊢ with hjc hd0 <;> omega
    have hblk_end (j : ℕ) (hjm : j < m) : blkStart j + blkLen j - 1 ≤ n := by
      dsimp [blkStart, blkLen]; rw [hm_def] at hjm
      by_cases hjc : j < c
      · rw [ite_eq_left hjc]
        have hmul : (j + 1) * (k - 1) ≤ c * (k - 1) := Nat.mul_le_mul_right (k - 1) (by omega)
        have hstep : (j + 1) * (k - 1) = j * (k - 1) + (k - 1) := by ring
        omega
      · rw [ite_eq_right hjc]
        by_cases hd0 : 0 < d
        · rw [ite_eq_left hd0] at hjm
          have hj_eq : j = c := by omega
          subst hj_eq; omega
        · rw [ite_eq_right hd0] at hjm
          exact False.elim (hjc hjm)
    have hk_k1 : (k - 1) + 1 = k := Nat.sub_add_cancel hk
    have hpert_apply (v : Fin n → F) (a : Fin n) :
        (invBlockPerturbation F n t k *ᵥ v) a =
          ∑ j ∈ Finset.range m,
            (nilpotentBlockMatrix F n (j + 1) (blkStart j) (blkLen j + 1) *ᵥ v) a := by
      have hnot : ¬ (k ≤ 1 ∨ n ≤ t) := by omega
      rw [invBlockPerturbation_def, ite_eq_right hnot]
      dsimp only
      rw [← hr_def, ← hc_def, ← hd_def]
      simp only [Matrix.add_mulVec, Matrix.sum_mulVec, Pi.add_apply, Finset.sum_apply]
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
    refine isUnit_of_mulVec_eq_zero_imp fun v hv ↦ ?_
    have hv_tail (j : ℕ) (hjm : j < m) :
        (∀ (i : ℕ) (hi : i < blkLen j - 1), v ⟨blkStart j + i - 1, by
          have := hblk_end j hjm; have := hblk_pos j hjm; dsimp [blkStart] at *; omega⟩ = 0) ∧
        v ⟨j, by have := hm_le; omega⟩ = v ⟨blkStart j + blkLen j - 2, by
          have := hblk_end j hjm; have := hblk_pos j hjm; dsimp [blkStart] at *; omega⟩ := by
      have hlen := hblk_pos j hjm
      have hend := hblk_end j hjm
      have hsub (i : ℕ) (hi : i < blkLen j - 1) :
          v ⟨blkStart j + i - 1, by dsimp [blkStart] at *; omega⟩ = 0 := by
        let a : Fin n := ⟨blkStart j + i, by dsimp [blkStart] at *; omega⟩
        have ha0 := congrFun hv a
        rw [Matrix.add_mulVec, Pi.add_apply, Pi.zero_apply, hpert_apply] at ha0
        have hcomp0 : (companionWithZeroBlocks F n t q *ᵥ v) a = 0 := by
          rw [Matrix.mulVec, dotProduct]
          refine Finset.sum_eq_zero fun b _ ↦ ?_
          rw [companionWithZeroBlocks_def,
            topLeftBlock_apply_ge_left n _ (by dsimp [a, blkStart]; omega), zero_mul]
        rw [hcomp0, zero_add, Finset.sum_eq_single j] at ha0
        · rw [nilpotentBlockMatrix_mulVec_apply (by omega) (by omega) (by omega)
            (by dsimp [blkStart]; omega) (by omega)] at ha0
          have h1 : ¬ a.1 + 1 = j + 1 := by dsimp [a, blkStart]; omega
          have h2 : ¬ a.1 + 1 = blkStart j := by dsimp [a]; omega
          have h3 : blkStart j + 1 ≤ a.1 + 1 ∧ a.1 + 1 ≤ blkStart j + (blkLen j + 1) - 2 := by
            dsimp [a]; omega
          simp only [h1, h2, h3, ↓reduceIte, zero_add] at ha0
          exact ha0
        · intro j' hj' hne
          rw [Finset.mem_range] at hj'
          have hlen' := hblk_pos j' hj'
          have hend' := hblk_end j' hj'
          refine nilpotentBlockMatrix_mulVec_of_notMem (by omega) v a ?_
          rw [mem_nilpotentBlockSupport]
          dsimp [a, blkStart]
          rcases Nat.lt_trichotomy j j' with hlt | rfl | hgt
          · have : (j + 1) * (k - 1) ≤ j' * (k - 1) := Nat.mul_le_mul_right (k - 1) hlt
            have : (j + 1) * (k - 1) = j * (k - 1) + (k - 1) := by ring
            have := hm_le; dsimp [blkLen] at hi; split_ifs at hi <;> omega
          · exact False.elim (hne rfl)
          · have : (j' + 1) * (k - 1) ≤ j * (k - 1) := Nat.mul_le_mul_right (k - 1) hgt
            have : (j' + 1) * (k - 1) = j' * (k - 1) + (k - 1) := by ring
            have := hm_le; dsimp [blkLen]; split_ifs <;> omega
        · intro hmem
          exact False.elim (hmem (Finset.mem_range.mpr hjm))
      refine ⟨hsub, ?_⟩
      let a : Fin n := ⟨blkStart j - 1, by
        have := hlen; have := hend; dsimp [blkStart] at *; omega⟩
      have ha0 := congrFun hv a
      rw [Matrix.add_mulVec, Pi.add_apply, Pi.zero_apply, hpert_apply] at ha0
      have hcomp0 : (companionWithZeroBlocks F n t q *ᵥ v) a = 0 := by
        rw [Matrix.mulVec, dotProduct]
        refine Finset.sum_eq_zero fun b _ ↦ ?_
        rw [companionWithZeroBlocks_def,
          topLeftBlock_apply_ge_left n _ (by dsimp [a, blkStart]; omega), zero_mul]
      rw [hcomp0, zero_add, Finset.sum_eq_single j] at ha0
      · rw [nilpotentBlockMatrix_mulVec_apply (by omega) (by omega) (by omega)
          (by dsimp [blkStart]; omega) (by omega)] at ha0
        have h1 : ¬ a.1 + 1 = j + 1 := by dsimp [a, blkStart]; omega
        have h2 : a.1 + 1 = blkStart j := by dsimp [a, blkStart]; omega
        have h3 : ¬ (blkStart j + 1 ≤ a.1 + 1 ∧ a.1 + 1 ≤ blkStart j + (blkLen j + 1) - 2) := by
          dsimp [a]; omega
        rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right h3, zero_add, add_zero] at ha0
        obtain ⟨m', hm'⟩ : ∃ m', blkLen j = m' + 1 := ⟨blkLen j - 1, (Nat.sub_add_cancel hlen).symm⟩
        have hsum_tail :
            (∑ i : Fin (blkLen j), v ⟨blkStart j + i.1 - 1, by
              have := i.2; have := hend; dsimp [blkStart] at *; omega⟩) =
              v ⟨blkStart j + blkLen j - 2, by
                have := hend; have := hlen; dsimp [blkStart] at *; omega⟩ := by
          rw [← Equiv.sum_comp (finCongr hm'.symm)
            (fun i : Fin (blkLen j) ↦ v ⟨blkStart j + i.1 - 1, by
              have := i.2; have := hend; dsimp [blkStart] at *; omega⟩),
            Fin.sum_univ_castSucc, Finset.sum_eq_zero, zero_add]
          · exact congrArg v (fin_mk_eq (by dsimp [blkStart]; omega))
          · intro i _
            exact hsub i.1 (by have := i.2; omega)
        have hidx : (⟨j + 1 - 1, by omega⟩ : Fin n) = ⟨j, by have := hm_le; omega⟩ :=
          fin_mk_eq (by omega)
        calc v ⟨j, by have := hm_le; omega⟩
            = v ⟨j + 1 - 1, by omega⟩ := congrArg v hidx.symm
          _ = ∑ i : Fin (blkLen j), v ⟨blkStart j + i.1 - 1, by
                have := i.2; have := hend; dsimp [blkStart] at *; omega⟩ :=
              sub_eq_zero.mp ha0
          _ = v ⟨blkStart j + blkLen j - 2, by
                have := hend; have := hlen; dsimp [blkStart] at *; omega⟩ := hsum_tail
      · intro j' hj' hne
        rw [Finset.mem_range] at hj'
        have hlen' := hblk_pos j' hj'
        have hend' := hblk_end j' hj'
        refine nilpotentBlockMatrix_mulVec_of_notMem (by omega) v a ?_
        rw [mem_nilpotentBlockSupport]
        dsimp [a, blkStart]
        rcases Nat.lt_trichotomy j j' with hlt | rfl | hgt
        · have : (j + 1) * (k - 1) ≤ j' * (k - 1) := Nat.mul_le_mul_right (k - 1) hlt
          have : (j + 1) * (k - 1) = j * (k - 1) + (k - 1) := by ring
          have := hm_le; omega
        · exact False.elim (hne rfl)
        · have : (j' + 1) * (k - 1) ≤ j * (k - 1) := Nat.mul_le_mul_right (k - 1) hgt
          have : (j' + 1) * (k - 1) = j' * (k - 1) + (k - 1) := by ring
          have := hm_le; dsimp [blkLen]; split_ifs <;> omega
      · intro hmem
        exact False.elim (hmem (Finset.mem_range.mpr hjm))
    let vTop : Fin t → F := fun i ↦ v ⟨i.1, by omega⟩
    have hvTop_zero : Matrix.companion t q *ᵥ vTop = 0 := by
      ext i
      have ha0 := congrFun hv ⟨i.1, by omega⟩
      rw [Matrix.add_mulVec, Pi.add_apply, Pi.zero_apply, hpert_apply] at ha0
      have hcomp_eq :
          (companionWithZeroBlocks F n t q *ᵥ v) ⟨i.1, by omega⟩ =
            (Matrix.companion t q *ᵥ vTop) i := by
        rw [Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct,
          ← Equiv.sum_comp (finCongr (Nat.add_sub_cancel' htn))
            (fun x : Fin n ↦ companionWithZeroBlocks F n t q ⟨i.1, by omega⟩ x * v x),
          Fin.sum_univ_add]
        have hright :
            (∑ b : Fin (n - t),
              companionWithZeroBlocks F n t q ⟨i.1, by omega⟩
                (finCongr (Nat.add_sub_cancel' htn) (Fin.natAdd t b)) *
              v (finCongr (Nat.add_sub_cancel' htn) (Fin.natAdd t b))) = 0 := by
          refine Finset.sum_eq_zero fun b _ ↦ ?_
          rw [companionWithZeroBlocks_def,
            topLeftBlock_apply_ge_right n _ _ (by simp), zero_mul]
        rw [hright, add_zero]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [companionWithZeroBlocks_def, topLeftBlock_apply_lt n _ i.2 b.2]
        rfl
      have hpert0 :
          (∑ j ∈ Finset.range m,
            (nilpotentBlockMatrix F n (j + 1) (blkStart j) (blkLen j + 1) *ᵥ v) ⟨i.1, by omega⟩) =
              0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        rw [Finset.mem_range] at hj
        have hlen := hblk_pos j hj
        have hend := hblk_end j hj
        rw [nilpotentBlockMatrix_mulVec_apply (by omega) (by omega) (by omega)
          (by dsimp [blkStart]; omega) (by omega)]
        have h2 : ¬ i.1 + 1 = blkStart j := by dsimp [blkStart]; omega
        have h3 : ¬ (blkStart j + 1 ≤ i.1 + 1 ∧ i.1 + 1 ≤ blkStart j + (blkLen j + 1) - 2) := by
          dsimp [blkStart]; omega
        simp only [h2, h3, ↓reduceIte, add_zero]
        by_cases h1 : i.1 + 1 = j + 1
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd h1 h]
          have hjeq : j = i.1 := by omega
          have hvj := (hv_tail j hj).2
          have hidx1 : (⟨j + 1 - 1, by omega⟩ : Fin n) = ⟨j, by omega⟩ := fin_mk_eq (by omega)
          have hidx2 : (⟨blkStart j + (blkLen j + 1) - 3, by omega⟩ : Fin n) =
              ⟨blkStart j + blkLen j - 2, by dsimp [blkStart] at *; omega⟩ :=
            fin_mk_eq (by omega)
          rw [hidx1, hidx2, hvj, sub_self]
        · exact ite_eq_right_iff.mpr fun h ↦ absurd h h1
      rw [hcomp_eq, hpert0, add_zero] at ha0
      exact ha0
    have hvTop_eq : vTop = 0 := by
      obtain ⟨d', hd'⟩ : ∃ d', t = d' + 1 := ⟨t - 1, (Nat.sub_add_cancel ht1).symm⟩
      subst hd'
      have hunitC : IsUnit (Matrix.companion (d' + 1) q) :=
        isUnit_companion_of_coeff_zero_ne_zero hq
      have hinj := Matrix.mulVec_injective_iff_isUnit.mpr hunitC
      exact hinj (hvTop_zero.trans (Matrix.mulVec_zero _).symm)
    ext a
    rw [Pi.zero_apply]
    by_cases hat : a.1 < t
    · exact congrFun hvTop_eq ⟨a.1, hat⟩
    · have har : a.1 - t < r := by omega
      have hblock_cover :
          ∃ j < m, blkStart j ≤ a.1 + 1 ∧ a.1 + 1 ≤ blkStart j + blkLen j - 1 := by
        set off := a.1 - t with hoff_def
        have hoff_t : off + t = a.1 := by omega
        set q' := off / (k - 1) with hq'_def
        have hq_div : q' * (k - 1) + off % (k - 1) = off := Nat.div_add_mod' off (k - 1)
        have hq_lt : off % (k - 1) < k - 1 := Nat.mod_lt off hk1
        by_cases hqc : q' < c
        · refine ⟨q', ?_, ?_, ?_⟩
          · rw [hm_def]; split_ifs <;> omega
          · dsimp [blkStart]; omega
          · dsimp [blkStart, blkLen]
            rw [ite_eq_left hqc]
            have : (q' + 1) * (k - 1) = q' * (k - 1) + (k - 1) := by ring
            omega
        · have hq_eq : q' = c := by
            have h1 : q' * (k - 1) ≤ c * (k - 1) + d := by omega
            by_contra hne
            have h2 : (c + 1) * (k - 1) ≤ q' * (k - 1) := Nat.mul_le_mul_right (k - 1) (by omega)
            have h3 : (c + 1) * (k - 1) = c * (k - 1) + (k - 1) := by ring
            omega
          rw [← hq_div, hq_eq] at har
          have hd0 : 0 < d := by omega
          refine ⟨c, ?_, ?_, ?_⟩
          · rw [hm_def, ite_eq_left hd0]; omega
          · dsimp [blkStart]; rw [← hoff_t, ← hq_div, hq_eq]; omega
          · dsimp [blkStart, blkLen]
            rw [ite_eq_right (lt_irrefl c), ← hoff_t, ← hq_div, hq_eq]
            have : (c + 1) * (k - 1) = c * (k - 1) + (k - 1) := by ring
            omega
      obtain ⟨j, hjm, hs_le, he_le⟩ := hblock_cover
      have hlen := hblk_pos j hjm
      have hend := hblk_end j hjm
      by_cases hlast : a.1 + 1 = blkStart j + blkLen j - 1
      · have hvj := (hv_tail j hjm).2
        have hv0 := congrFun hvTop_eq ⟨j, by have := hm_le; omega⟩
        dsimp [vTop] at hv0
        have ha_eq : a = ⟨blkStart j + blkLen j - 2, by dsimp [blkStart] at *; omega⟩ :=
          fin_mk_eq (by omega)
        rw [ha_eq, ← hvj, hv0]
      · have hsub := (hv_tail j hjm).1 (a.1 + 1 - blkStart j) (by omega)
        have ha_eq : a = ⟨blkStart j + (a.1 + 1 - blkStart j) - 1, by
          dsimp [blkStart] at *; omega⟩ := fin_mk_eq (by omega)
        rw [ha_eq, hsub]

/-- **Proposition 2.3**: let $F$ be a field, $k \ge 1$, and let $B \in M_n(F)$
consist of a single invertible companion block of type (i) and size $t$ ($1 \le t \le n$,
$q(0) \ne 0$) together with $r = n - t$ zero blocks of type (ii). If $r \le t (k - 1)$, then
there exists a nilpotent matrix $N_B \in M_n(F)$ with $N_B^k = 0$ such that $B + N_B$ is
invertible. (Specializes immediately to $n \ge 2$.) -/
theorem exists_pow_eq_zero_add_isUnit_companionWithZeroBlocks {F : Type*} [Field F]
    {n t k : ℕ} {q : F[X]} (hk : 1 ≤ k) (ht1 : 1 ≤ t) (htn : t ≤ n)
    (hq : q.coeff 0 ≠ 0) (hr : n - t ≤ t * (k - 1)) :
    ∃ N_B : Matrix (Fin n) (Fin n) F,
      N_B ^ k = 0 ∧ IsUnit (companionWithZeroBlocks F n t q + N_B) :=
  ⟨invBlockPerturbation F n t k, invBlockPerturbation_pow_eq_zero F hk hr,
    isUnit_companionWithZeroBlocks_add_invBlockPerturbation hk ht1 htn hq hr⟩

/-- Rank-condition form of Proposition 2.3: when $\mathrm{rank}(B) = t \ge n / k$, there exists
$N_B \in M_n(F)$ with $N_B^k = 0$ such that $B + N_B$ is invertible. -/
theorem exists_pow_eq_zero_add_isUnit_companionWithZeroBlocks_of_div_le_rank {F : Type*} [Field F]
    {n t k : ℕ} {q : F[X]} (hk : 1 ≤ k) (ht1 : 1 ≤ t) (htn : t ≤ n)
    (hq : q.coeff 0 ≠ 0)
    (hrank : (n : ℚ) / (k : ℚ) ≤ ((companionWithZeroBlocks F n t q).rank : ℚ)) :
    ∃ N_B : Matrix (Fin n) (Fin n) F,
      N_B ^ k = 0 ∧ IsUnit (companionWithZeroBlocks F n t q + N_B) :=
  exists_pow_eq_zero_add_isUnit_companionWithZeroBlocks hk ht1 htn hq
    ((sub_le_mul_pred_iff_div_le_rank_companionWithZeroBlocks hk ht1 htn hq).mpr hrank)

/-- **Example 2.4**: for $k = 5$, $n = 9$, $q(x) = x^2 - x - 1$, and
$B = \mathrm{companionWithZeroBlocks}\ F\ 9\ 2\ q$, we have $N_B = N_{1,3,5} + N_{2,7,4}$,
$N_B^5 = 0$, and $B + N_B$ is invertible over any field $F$. -/
theorem example_invB_nine_five (F : Type*) [Field F] :
    let q : F[X] := Polynomial.X ^ 2 - Polynomial.X - 1
    let B : Matrix (Fin 9) (Fin 9) F := companionWithZeroBlocks F 9 2 q
    let N_B : Matrix (Fin 9) (Fin 9) F := invBlockPerturbation F 9 2 5
    B.rank = 2 ∧
      N_B = nilpotentBlockMatrix F 9 1 3 5 + nilpotentBlockMatrix F 9 2 7 4 ∧
      N_B ^ 5 = 0 ∧
      IsUnit (B + N_B) := by
  intro q B N_B
  have hq0 : q.coeff 0 ≠ 0 := by simp [q]
  have hNB : N_B = nilpotentBlockMatrix F 9 1 3 5 + nilpotentBlockMatrix F 9 2 7 4 := by
    dsimp [N_B]
    rw [invBlockPerturbation_def]
    simp
  refine ⟨rank_companionWithZeroBlocks (by omega) (by omega) hq0, hNB,
    invBlockPerturbation_pow_eq_zero F (by omega) (by omega),
    isUnit_companionWithZeroBlocks_add_invBlockPerturbation (by omega) (by omega) (by omega)
      hq0 (by omega)⟩

end InvertibleBlockPerturbation

end Papers.arxiv_2302_12751
