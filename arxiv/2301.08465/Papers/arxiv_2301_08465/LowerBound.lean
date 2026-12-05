module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Colin Tang, "Hinged-rulers fold in
   $2-\Theta(\frac{1}{2^{n/4}})$", arXiv:2301.08465 (v1), https://arxiv.org/abs/2301.08465v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_08465.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Lower Bound on the Hinged-Ruler Fit

Explicit palindromic construction showing that for every `m ≥ 1`, there exists a sequence
`lowerSeq m ∈ [0, 1]^{4m - 1}` whose step-cover is at least `2 - 1 / (3 * 2^(m - 1) - 1)`,
together with the induced general-`n` lower bound for `n ≥ 3`.

## Main declarations

- `Papers.arxiv_2301_08465.lowerDelta`: the gap `δ = 1 / (3 * 2^(m - 1) - 1)`.
- `Papers.arxiv_2301_08465.lowerSeq`: the explicit `(4m - 1)`-term lower-bound sequence in
  `[0, 1]`.
- `Papers.arxiv_2301_08465.lowerSeq_four_eq`: verification of the `m = 4` example.
- `Papers.arxiv_2301_08465.lowerSeq_mem_unitCube`: membership `lowerSeq m ∈ unitCube (4 * m - 1)`.
- `Papers.arxiv_2301_08465.lowerSeq_symm`: palindromic symmetry of `lowerSeq m`.
- `Papers.arxiv_2301_08465.le_fit_four_mul_sub_one`: lower bound
  `2 - 1 / (3 * 2^(m - 1) - 1) ≤ fit (4 * m - 1)`.
- `Papers.arxiv_2301_08465.le_fit_of_ge_three`: general-`n` lower bound for `n ≥ 3`.

## Source correspondence

Formalizes Theorem 2 (, `stepcover.tex:93-95`) and its proof in Section 2
(`stepcover.tex:223-236`) of Colin Tang (`arXiv:2301.08465v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2301_08465

/-- The gap parameter `δ = 1 / (3 * 2^(m - 1) - 1)` in the lower-bound construction. -/
noncomputable def lowerDelta (m : ℕ) : ℝ :=
  1 / (3 * (2 : ℝ) ^ (m - 1) - 1)

theorem lowerDelta_def :
    lowerDelta = fun m : ℕ ↦ 1 / (3 * (2 : ℝ) ^ (m - 1) - 1) := by
  ext m
  simp only [lowerDelta]

theorem lowerDelta_apply (m : ℕ) :
    lowerDelta m = 1 / (3 * (2 : ℝ) ^ (m - 1) - 1) := by
  simp only [lowerDelta]

/-- The gap parameter `lowerDelta m` is strictly positive for every `m : ℕ`. -/
theorem lowerDelta_pos (m : ℕ) : 0 < lowerDelta m := by
  rw [lowerDelta_apply]
  have hp : (1 : ℝ) ≤ (2 : ℝ) ^ (m - 1) := one_le_pow₀ (by norm_num)
  exact div_pos one_pos (by linarith)

/-- The gap parameter `lowerDelta m` never exceeds `1 / 2`. -/
theorem lowerDelta_le_half (m : ℕ) : lowerDelta m ≤ 1 / 2 := by
  rw [lowerDelta_apply]
  have hp : (1 : ℝ) ≤ (2 : ℝ) ^ (m - 1) := one_le_pow₀ (by norm_num)
  exact one_div_le_one_div_of_le (by norm_num) (by linarith)

private lemma pow_mul_lowerDelta_le_half (m : ℕ) :
    (2 : ℝ) ^ (m - 1) * lowerDelta m ≤ 1 / 2 := by
  rw [lowerDelta_apply, mul_one_div]
  have hp : (1 : ℝ) ≤ (2 : ℝ) ^ (m - 1) := one_le_pow₀ (by norm_num)
  rw [div_le_div_iff₀ (by linarith) (by norm_num)]
  linarith

private lemma three_mul_pow_mul_lowerDelta_le_one {m d : ℕ} (hm : 2 ≤ m) (hd : d ≤ m - 2) :
    3 * (2 : ℝ) ^ d * lowerDelta m ≤ 1 := by
  rw [lowerDelta_apply, mul_one_div]
  have hp1 : (1 : ℝ) ≤ (2 : ℝ) ^ (m - 2) := one_le_pow₀ (by norm_num)
  have hp2 : (2 : ℝ) ^ d ≤ (2 : ℝ) ^ (m - 2) := pow_le_pow_right₀ (by norm_num) hd
  have hpow : (2 : ℝ) ^ (m - 1) = 2 * (2 : ℝ) ^ (m - 2) := by
    have hsub : m - 1 = (m - 2) + 1 := by omega
    rw [hsub, pow_succ']
  have hden : 0 < 3 * (2 : ℝ) ^ (m - 1) - 1 := by
    have hp : (1 : ℝ) ≤ (2 : ℝ) ^ (m - 1) := one_le_pow₀ (by norm_num)
    linarith
  rw [div_le_one hden]
  linarith

private lemma one_add_mul_lowerDelta (m : ℕ) :
    1 + (3 * (2 : ℝ) ^ (m - 1) - 2) * lowerDelta m = 2 - lowerDelta m := by
  rw [lowerDelta_apply]
  have hp : (1 : ℝ) ≤ (2 : ℝ) ^ (m - 1) := one_le_pow₀ (by norm_num)
  have hne : 3 * (2 : ℝ) ^ (m - 1) - 1 ≠ 0 := by linarith
  apply mul_right_cancel₀ hne
  have hdiv : (1 / (3 * (2 : ℝ) ^ (m - 1) - 1)) * (3 * (2 : ℝ) ^ (m - 1) - 1) = 1 :=
    one_div_mul_cancel hne
  calc
    (1 + (3 * (2 : ℝ) ^ (m - 1) - 2) * (1 / (3 * (2 : ℝ) ^ (m - 1) - 1))) *
        (3 * (2 : ℝ) ^ (m - 1) - 1)
      = (3 * (2 : ℝ) ^ (m - 1) - 1) + (3 * (2 : ℝ) ^ (m - 1) - 2) *
          ((1 / (3 * (2 : ℝ) ^ (m - 1) - 1)) * (3 * (2 : ℝ) ^ (m - 1) - 1)) := by ring
    _ = 2 * (3 * (2 : ℝ) ^ (m - 1) - 1) -
          (1 / (3 * (2 : ℝ) ^ (m - 1) - 1)) * (3 * (2 : ℝ) ^ (m - 1) - 1) := by
        rw [hdiv]
        ring
    _ = (2 - 1 / (3 * (2 : ℝ) ^ (m - 1) - 1)) * (3 * (2 : ℝ) ^ (m - 1) - 1) := by ring

/-- Explicit segment-length sequence `a ∈ [0, 1]^(4m - 1)` forcing folding range at least
`2 - lowerDelta m`. -/
noncomputable def lowerSeq (m : ℕ) (i : Fin (4 * m - 1)) : ℝ :=
  let idx : ℕ := (i : ℕ) + 1
  if idx % 2 = 1 then 1
  else 1 - (2 : ℝ) ^ min (idx / 2 - 1) (2 * m - 1 - idx / 2) * lowerDelta m

theorem lowerSeq_def (m : ℕ) :
    lowerSeq m = fun i : Fin (4 * m - 1) ↦
      let idx : ℕ := (i : ℕ) + 1
      if idx % 2 = 1 then 1
      else 1 - (2 : ℝ) ^ min (idx / 2 - 1) (2 * m - 1 - idx / 2) * lowerDelta m := by
  ext i
  simp only [lowerSeq]

theorem lowerSeq_apply (m : ℕ) (i : Fin (4 * m - 1)) :
    lowerSeq m i =
      let idx : ℕ := (i : ℕ) + 1
      if idx % 2 = 1 then 1
      else 1 - (2 : ℝ) ^ min (idx / 2 - 1) (2 * m - 1 - idx / 2) * lowerDelta m := by
  simp only [lowerSeq]

/-- At odd 1-based positions, `lowerSeq m` equals `1`. -/
theorem lowerSeq_of_odd_idx {m : ℕ} {i : Fin (4 * m - 1)} (hi : ((i : ℕ) + 1) % 2 = 1) :
    lowerSeq m i = 1 := by
  rw [lowerSeq_apply]
  simp [hi]

/-- At the central 1-based position `2 * m`, `lowerSeq m` equals `1 - 2^(m - 1) * lowerDelta m`. -/
theorem lowerSeq_mid {m : ℕ} {i : Fin (4 * m - 1)} (hi : (i : ℕ) + 1 = 2 * m) :
    lowerSeq m i = 1 - (2 : ℝ) ^ (m - 1) * lowerDelta m := by
  rw [lowerSeq_apply]
  have heven : ((i : ℕ) + 1) % 2 = 0 := by omega
  have hmin : min (((i : ℕ) + 1) / 2 - 1) (2 * m - 1 - ((i : ℕ) + 1) / 2) = m - 1 := by
    omega
  simp [heven, hmin]

/-- At even 1-based positions `2 ≤ idx ≤ 2 * m - 2`, `lowerSeq m` equals
`1 - 2^(idx / 2 - 1) * lowerDelta m`. -/
theorem lowerSeq_left {m : ℕ} {i : Fin (4 * m - 1)} (heven : ((i : ℕ) + 1) % 2 = 0)
    (hle : (i : ℕ) + 1 ≤ 2 * m - 2) :
    lowerSeq m i = 1 - (2 : ℝ) ^ (((i : ℕ) + 1) / 2 - 1) * lowerDelta m := by
  rw [lowerSeq_apply]
  have hmin : min (((i : ℕ) + 1) / 2 - 1) (2 * m - 1 - ((i : ℕ) + 1) / 2) =
      ((i : ℕ) + 1) / 2 - 1 := by
    omega
  simp [heven, hmin]

/-- At even 1-based positions `2 * m + 2 ≤ idx ≤ 4 * m - 2`, `lowerSeq m` equals
`1 - 2^(2 * m - 1 - idx / 2) * lowerDelta m`. -/
theorem lowerSeq_right {m : ℕ} {i : Fin (4 * m - 1)} (heven : ((i : ℕ) + 1) % 2 = 0)
    (hle : 2 * m + 2 ≤ (i : ℕ) + 1) :
    lowerSeq m i = 1 - (2 : ℝ) ^ (2 * m - 1 - ((i : ℕ) + 1) / 2) * lowerDelta m := by
  rw [lowerSeq_apply]
  have hmin : min (((i : ℕ) + 1) / 2 - 1) (2 * m - 1 - ((i : ℕ) + 1) / 2) =
      2 * m - 1 - ((i : ℕ) + 1) / 2 := by
    omega
  simp [heven, hmin]

private lemma lowerSeq_two_mul {m k : ℕ} (hk : 2 * k < 4 * m - 1) :
    lowerSeq m ⟨2 * k, hk⟩ = 1 :=
  lowerSeq_of_odd_idx (by dsimp; omega)

private lemma lowerSeq_two_mul_sub_one {m k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ 2 * m - 1) :
    lowerSeq m ⟨2 * k - 1, by omega⟩ =
      1 - (2 : ℝ) ^ min (k - 1) (2 * m - 1 - k) * lowerDelta m := by
  rw [lowerSeq_apply]
  have heven : ((2 * k - 1) + 1) % 2 = 0 := by omega
  have hdiv : ((2 * k - 1) + 1) / 2 = k := by omega
  simp [heven, hdiv]

/-- Verification of the concrete `m = 4` example (`n = 15`). -/
theorem lowerSeq_four_eq :
    lowerSeq 4 = ![1, 22 / 23, 1, 21 / 23, 1, 19 / 23, 1, 15 / 23,
      1, 19 / 23, 1, 21 / 23, 1, 22 / 23, 1] := by
  ext i
  fin_cases i <;> simp [lowerSeq_apply, lowerDelta_apply] <;> norm_num

/-- For `m ≥ 1`, every entry of `lowerSeq m` lies in `[0, 1]`. -/
theorem lowerSeq_mem_unitCube {m : ℕ} (hm : 1 ≤ m) :
    lowerSeq m ∈ unitCube (4 * m - 1) := by
  rw [mem_unitCube_iff]
  intro i
  rw [lowerSeq_apply]
  dsimp only
  split_ifs with hodd
  · exact ⟨zero_le_one, le_rfl⟩
  · have hmin : min (((i : ℕ) + 1) / 2 - 1) (2 * m - 1 - ((i : ℕ) + 1) / 2) ≤ m - 1 := by
      omega
    have hpow : (2 : ℝ) ^ min (((i : ℕ) + 1) / 2 - 1) (2 * m - 1 - ((i : ℕ) + 1) / 2) ≤
        (2 : ℝ) ^ (m - 1) := pow_le_pow_right₀ (by norm_num) hmin
    have hd_nonneg : 0 ≤ lowerDelta m := (lowerDelta_pos m).le
    have hterm_nonneg : 0 ≤
        (2 : ℝ) ^ min (((i : ℕ) + 1) / 2 - 1) (2 * m - 1 - ((i : ℕ) + 1) / 2) *
          lowerDelta m := mul_nonneg (by positivity) hd_nonneg
    have hterm_le :
        (2 : ℝ) ^ min (((i : ℕ) + 1) / 2 - 1) (2 * m - 1 - ((i : ℕ) + 1) / 2) *
          lowerDelta m ≤ 1 / 2 :=
      (mul_le_mul_of_nonneg_right hpow hd_nonneg).trans (pow_mul_lowerDelta_le_half m)
    exact ⟨by linarith, by linarith⟩

/-- Palindromic symmetry of `lowerSeq m`. -/
theorem lowerSeq_symm {m : ℕ} (i : Fin (4 * m - 1)) :
    lowerSeq m ⟨4 * m - 2 - (i : ℕ), by omega⟩ = lowerSeq m i := by
  rw [lowerSeq_apply, lowerSeq_apply]
  have hsum : ((4 * m - 2 - (i : ℕ)) + 1) + ((i : ℕ) + 1) = 4 * m := by omega
  by_cases hodd : ((i : ℕ) + 1) % 2 = 1
  · have hodd' : ((4 * m - 2 - (i : ℕ)) + 1) % 2 = 1 := by omega
    simp [hodd, hodd']
  · have hodd' : ((4 * m - 2 - (i : ℕ)) + 1) % 2 ≠ 1 := by omega
    have hdiv : ((4 * m - 2 - (i : ℕ)) + 1) / 2 = 2 * m - ((i : ℕ) + 1) / 2 := by omega
    have h1 : 2 * m - ((i : ℕ) + 1) / 2 - 1 = 2 * m - 1 - ((i : ℕ) + 1) / 2 := by omega
    have h2 : 2 * m - 1 - (2 * m - ((i : ℕ) + 1) / 2) = ((i : ℕ) + 1) / 2 - 1 := by omega
    simp only [hodd, hodd', ↓reduceIte, hdiv, h1, h2]
    rw [min_comm]

private def revSigns {n : ℕ} (e : Fin n → ℤˣ) : Fin n → ℤˣ :=
  fun i ↦ e ⟨n - 1 - (i : ℕ), by omega⟩

private lemma revSigns_involutive {n : ℕ} (e : Fin n → ℤˣ) :
    revSigns (revSigns e) = e := by
  funext i
  simp only [revSigns]
  congr 1
  exact Fin.ext (by dsimp; omega)

private lemma partialSum_revSigns {n : ℕ} (e : Fin n → ℤˣ) {a : Fin n → ℝ}
    (ha : ∀ i : Fin n, a ⟨n - 1 - (i : ℕ), by omega⟩ = a i) (v : Fin (n + 1)) :
    partialSum (revSigns e) a v =
      partialSum e a ⟨n, Nat.lt_succ_self n⟩ - partialSum e a ⟨n - (v : ℕ), by omega⟩ := by
  let φ : Fin n ≃ Fin n :=
    { toFun := fun k ↦ ⟨n - 1 - (k : ℕ), by omega⟩
      invFun := fun k ↦ ⟨n - 1 - (k : ℕ), by omega⟩
      left_inv := fun k ↦ Fin.ext (by dsimp; omega)
      right_inv := fun k ↦ Fin.ext (by dsimp; omega) }
  have hle : (⟨n - (v : ℕ), by omega⟩ : Fin (n + 1)) ≤ ⟨n, Nat.lt_succ_self n⟩ :=
    Fin.mk_le_mk.mpr (by omega)
  rw [partialSum_sub_eq_sum e a hle, partialSum_apply]
  trans ∑ k : Fin n,
      if (k : ℕ) < (v : ℕ) then ((e (φ k) : ℤ) : ℝ) * a (φ k) else 0
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [revSigns, φ, ha k]
  · refine Fintype.sum_equiv φ _ (fun k ↦
        if n - (v : ℕ) ≤ (k : ℕ) ∧ (k : ℕ) < n then ((e k : ℤ) : ℝ) * a k else 0) fun k ↦ ?_
    have hφ_val : (φ k : ℕ) = n - 1 - (k : ℕ) := rfl
    have hcond : (k : ℕ) < (v : ℕ) ↔ n - (v : ℕ) ≤ (φ k : ℕ) ∧ (φ k : ℕ) < n := by
      rw [hφ_val]
      omega
    simp only [hcond]

private lemma partialSum_revSigns_sub {n : ℕ} (e : Fin n → ℤˣ) {a : Fin n → ℝ}
    (ha : ∀ i : Fin n, a ⟨n - 1 - (i : ℕ), by omega⟩ = a i) (u v : Fin (n + 1)) :
    partialSum (revSigns e) a v - partialSum (revSigns e) a u =
      partialSum e a ⟨n - (u : ℕ), by omega⟩ - partialSum e a ⟨n - (v : ℕ), by omega⟩ := by
  rw [partialSum_revSigns e ha v, partialSum_revSigns e ha u]
  ring

private lemma hingeRange_revSigns_le {n : ℕ} (e : Fin n → ℤˣ) {a : Fin n → ℝ}
    (ha : ∀ i : Fin n, a ⟨n - 1 - (i : ℕ), by omega⟩ = a i) :
    hingeRange (revSigns e) a ≤ hingeRange e a := by
  rw [hingeRange_le_iff]
  intro i j
  rw [partialSum_revSigns_sub e ha j i]
  exact partialSum_sub_le_hingeRange e a _ _

private lemma hingeRange_revSigns {n : ℕ} (e : Fin n → ℤˣ) {a : Fin n → ℝ}
    (ha : ∀ i : Fin n, a ⟨n - 1 - (i : ℕ), by omega⟩ = a i) :
    hingeRange (revSigns e) a = hingeRange e a := by
  refine le_antisymm (hingeRange_revSigns_le e ha) ?_
  have h := hingeRange_revSigns_le (revSigns e) ha
  rwa [revSigns_involutive] at h

private lemma right_half_induction {m : ℕ} (hm : 1 ≤ m) :
    ∀ (r j : ℕ) (_ : m ≤ j) (_ : j ≤ 2 * m - 1) (_ : 2 * m - 1 - j = r)
      (e : Fin (4 * m - 1) → ℤˣ) (u : Fin (4 * m - 1 + 1)), (u : ℕ) ≤ 2 * j + 1 →
        2 - (2 : ℝ) ^ r * lowerDelta m ≤
          |partialSum e (lowerSeq m) ⟨2 * j + 1, by omega⟩ -
            partialSum e (lowerSeq m) u| →
        2 - lowerDelta m ≤ hingeRange e (lowerSeq m)
  | 0, j, hj1, hj2, hr, e, u, _, hdiff => by
    have hr0 : (2 : ℝ) ^ (0 : ℕ) = 1 := by norm_num
    rw [hr0, one_mul] at hdiff
    exact hdiff.trans (abs_partialSum_sub_le_hingeRange e (lowerSeq m) ⟨2 * j + 1, by omega⟩ u)
  | r + 1, j, hj1, hj2, hr, e, u, hu, hdiff => by
    have hstep_pos : ∀ (e' : Fin (4 * m - 1) → ℤˣ) (u' : Fin (4 * m - 1 + 1)),
        (u' : ℕ) ≤ 2 * j + 1 →
        2 - (2 : ℝ) ^ (r + 1) * lowerDelta m ≤
          partialSum e' (lowerSeq m) ⟨2 * j + 1, by omega⟩ -
            partialSum e' (lowerSeq m) u' →
        2 - lowerDelta m ≤ hingeRange e' (lowerSeq m) := by
      intro e' u' hu' hpos
      have hm2 : 2 ≤ m := by omega
      have hrm : r ≤ m - 2 := by omega
      let k₁ : Fin (4 * m - 1) := ⟨2 * j + 1, by omega⟩
      let k₂ : Fin (4 * m - 1) := ⟨2 * j + 2, by omega⟩
      have hk1_cast : k₁.castSucc = ⟨2 * j + 1, by omega⟩ := Fin.ext rfl
      have hk1_succ : k₁.succ = k₂.castSucc :=
        Fin.ext (by simp [k₁, k₂])
      have hk2_succ : k₂.succ = ⟨2 * (j + 1) + 1, by omega⟩ :=
        Fin.ext (by simp [k₂]; omega)
      have ha1 : lowerSeq m k₁ = 1 - (2 : ℝ) ^ r * lowerDelta m := by
        have hk1_eq : k₁ = ⟨2 * (j + 1) - 1, by omega⟩ :=
          Fin.ext (by dsimp [k₁]; omega)
        rw [hk1_eq, lowerSeq_two_mul_sub_one (by omega) (by omega)]
        have hmin : min (j + 1 - 1) (2 * m - 1 - (j + 1)) = r := by omega
        rw [hmin]
      have ha2 : lowerSeq m k₂ = 1 := by
        have hk2_eq : k₂ = ⟨2 * (j + 1), by omega⟩ :=
          Fin.ext (by dsimp [k₂]; omega)
        rw [hk2_eq, lowerSeq_two_mul]
      rcases Int.units_eq_one_or (e' k₁) with he1 | he1
      · have hs1 : partialSum e' (lowerSeq m) k₁.succ - partialSum e' (lowerSeq m) u' =
            (partialSum e' (lowerSeq m) ⟨2 * j + 1, by omega⟩ -
              partialSum e' (lowerSeq m) u') + (1 - (2 : ℝ) ^ r * lowerDelta m) := by
          rw [partialSum_succ, hk1_cast, he1, ha1]
          simp
          ring
        have h3 : 3 * (2 : ℝ) ^ r * lowerDelta m ≤ 1 :=
          three_mul_pow_mul_lowerDelta_le_one hm2 hrm
        have hpow_mul : (2 : ℝ) ^ (r + 1) * lowerDelta m =
            2 * ((2 : ℝ) ^ r * lowerDelta m) := by
          rw [pow_succ']
          ring
        have hd : 0 < lowerDelta m := lowerDelta_pos m
        have hbound : 2 - lowerDelta m ≤
            partialSum e' (lowerSeq m) k₁.succ - partialSum e' (lowerSeq m) u' := by
          linarith
        exact hbound.trans (partialSum_sub_le_hingeRange e' (lowerSeq m) k₁.succ u')
      · rcases Int.units_eq_one_or (e' k₂) with he2 | he2
        · have hs2 : partialSum e' (lowerSeq m) ⟨2 * (j + 1) + 1, by omega⟩ -
              partialSum e' (lowerSeq m) u' =
              (partialSum e' (lowerSeq m) ⟨2 * j + 1, by omega⟩ -
                partialSum e' (lowerSeq m) u') + (2 : ℝ) ^ r * lowerDelta m := by
            rw [← hk2_succ, partialSum_succ, ← hk1_succ, partialSum_succ, hk1_cast,
              he1, he2, ha1, ha2]
            simp
            ring
          have hpow_mul : (2 : ℝ) ^ (r + 1) * lowerDelta m =
              2 * ((2 : ℝ) ^ r * lowerDelta m) := by
            rw [pow_succ']
            ring
          have hnext : 2 - (2 : ℝ) ^ r * lowerDelta m ≤
              |partialSum e' (lowerSeq m) ⟨2 * (j + 1) + 1, by omega⟩ -
                partialSum e' (lowerSeq m) u'| :=
            (by linarith : 2 - (2 : ℝ) ^ r * lowerDelta m ≤
              partialSum e' (lowerSeq m) ⟨2 * (j + 1) + 1, by omega⟩ -
                partialSum e' (lowerSeq m) u').trans (le_abs_self _)
          exact right_half_induction hm r (j + 1) (by omega) (by omega) (by omega)
            e' u' (by omega) hnext
        · have hs2 : partialSum e' (lowerSeq m) ⟨2 * (j + 1) + 1, by omega⟩ -
              partialSum e' (lowerSeq m) ⟨2 * j + 1, by omega⟩ =
              -(2 - (2 : ℝ) ^ r * lowerDelta m) := by
            rw [← hk2_succ, partialSum_succ, ← hk1_succ, partialSum_succ, hk1_cast,
              he1, he2, ha1, ha2]
            simp
            ring
          have hnext : 2 - (2 : ℝ) ^ r * lowerDelta m ≤
              |partialSum e' (lowerSeq m) ⟨2 * (j + 1) + 1, by omega⟩ -
                partialSum e' (lowerSeq m) ⟨2 * j + 1, by omega⟩| := by
            rw [hs2, abs_neg]
            exact le_abs_self _
          exact right_half_induction hm r (j + 1) (by omega) (by omega) (by omega)
            e' ⟨2 * j + 1, by omega⟩ (by dsimp; omega) hnext
    rcases le_or_gt 0
        (partialSum e (lowerSeq m) ⟨2 * j + 1, by omega⟩ - partialSum e (lowerSeq m) u) with
        hnonneg | hneg
    · rw [abs_of_nonneg hnonneg] at hdiff
      exact hstep_pos e u hu hdiff
    · rw [abs_of_neg hneg] at hdiff
      have hneg_diff : 2 - (2 : ℝ) ^ (r + 1) * lowerDelta m ≤
          partialSum (-e) (lowerSeq m) ⟨2 * j + 1, by omega⟩ -
            partialSum (-e) (lowerSeq m) u := by
        simp only [partialSum_neg]
        linarith
      rw [← hingeRange_neg e (lowerSeq m)]
      exact hstep_pos (-e) u hu hneg_diff

/-- If `e` has an equal pair on the right half (`e_{2k} = e_{2k+1}` for some `m ≤ k ≤ 2m - 1`),
then `hingeRange e (lowerSeq m) ≥ 2 - lowerDelta m`. -/
theorem hingeRange_ge_of_right_bad_pair {m : ℕ} (hm : 1 ≤ m) (e : Fin (4 * m - 1) → ℤˣ)
    {k : ℕ} (hk1 : m ≤ k) (hk2 : k ≤ 2 * m - 1)
    (heq : e ⟨2 * k - 1, by omega⟩ = e ⟨2 * k, by omega⟩) :
    2 - lowerDelta m ≤ hingeRange e (lowerSeq m) := by
  let k₁ : Fin (4 * m - 1) := ⟨2 * k - 1, by omega⟩
  let k₂ : Fin (4 * m - 1) := ⟨2 * k, by omega⟩
  have hk1_cast : k₁.castSucc = ⟨2 * k - 1, by omega⟩ := Fin.ext rfl
  have hk1_succ : k₁.succ = k₂.castSucc := Fin.ext (by simp [k₁, k₂]; omega)
  have hk2_succ : k₂.succ = ⟨2 * k + 1, by omega⟩ := Fin.ext rfl
  have ha1 : lowerSeq m k₁ = 1 - (2 : ℝ) ^ (2 * m - 1 - k) * lowerDelta m := by
    change lowerSeq m ⟨2 * k - 1, _⟩ = _
    rw [lowerSeq_two_mul_sub_one (by omega) hk2]
    have hmin : min (k - 1) (2 * m - 1 - k) = 2 * m - 1 - k := by omega
    rw [hmin]
  have ha2 : lowerSeq m k₂ = 1 := lowerSeq_two_mul (by omega)
  have hdiff : partialSum e (lowerSeq m) ⟨2 * k + 1, by omega⟩ -
      partialSum e (lowerSeq m) ⟨2 * k - 1, by omega⟩ =
      ((e k₁ : ℤ) : ℝ) * (2 - (2 : ℝ) ^ (2 * m - 1 - k) * lowerDelta m) := by
    rw [← hk2_succ, partialSum_succ, ← hk1_succ, partialSum_succ, hk1_cast]
    have heq' : e k₂ = e k₁ := heq.symm
    rw [heq', ha1, ha2]
    ring
  have habs : 2 - (2 : ℝ) ^ (2 * m - 1 - k) * lowerDelta m ≤
      |partialSum e (lowerSeq m) ⟨2 * k + 1, by omega⟩ -
        partialSum e (lowerSeq m) ⟨2 * k - 1, by omega⟩| := by
    rw [hdiff]
    rcases Int.units_eq_one_or (e k₁) with he | he <;> rw [he]
    · simp [le_abs_self]
    · simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul, one_mul,
        abs_neg]
      exact le_abs_self _
  exact right_half_induction hm (2 * m - 1 - k) k hk1 hk2 rfl e
    ⟨2 * k - 1, by omega⟩ (by dsimp; omega) habs

/-- If `e` has an equal pair on the left half (`e_{2k-1} = e_{2k}` for some `1 ≤ k ≤ m`),
then `hingeRange e (lowerSeq m) ≥ 2 - lowerDelta m`. -/
theorem hingeRange_ge_of_left_bad_pair {m : ℕ} (hm : 1 ≤ m) (e : Fin (4 * m - 1) → ℤˣ)
    {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ m)
    (heq : e ⟨2 * k - 2, by omega⟩ = e ⟨2 * k - 1, by omega⟩) :
    2 - lowerDelta m ≤ hingeRange e (lowerSeq m) := by
  let k' : ℕ := 2 * m - k
  have hk'1 : m ≤ k' := by omega
  have hk'2 : k' ≤ 2 * m - 1 := by omega
  have heq' : revSigns e ⟨2 * k' - 1, by omega⟩ = revSigns e ⟨2 * k', by omega⟩ := by
    simp only [revSigns]
    have h1 : (⟨4 * m - 1 - 1 - (2 * k' - 1), by omega⟩ : Fin (4 * m - 1)) =
        ⟨2 * k - 1, by omega⟩ := Fin.ext (by dsimp; omega)
    have h2 : (⟨4 * m - 1 - 1 - 2 * k', by omega⟩ : Fin (4 * m - 1)) =
        ⟨2 * k - 2, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [h1, h2, heq]
  rw [← hingeRange_revSigns e lowerSeq_symm]
  exact hingeRange_ge_of_right_bad_pair hm (revSigns e) hk'1 hk'2 heq'

private lemma units_eq_neg_of_ne {u v : ℤˣ} (h : u ≠ v) : u = -v := by
  rcases Int.units_eq_one_or u with rfl | rfl <;>
    rcases Int.units_eq_one_or v with rfl | rfl <;> simp_all

private lemma hingeRange_ge_of_right_non_alt {m : ℕ} (hm : 1 ≤ m) (e : Fin (4 * m - 1) → ℤˣ)
    (hleft : ∀ (k : ℕ) (_ : 1 ≤ k) (_ : k ≤ m),
      e ⟨2 * k - 2, by omega⟩ ≠ e ⟨2 * k - 1, by omega⟩)
    (hright : ∀ (k : ℕ) (_ : m ≤ k) (_ : k ≤ 2 * m - 1),
      e ⟨2 * k - 1, by omega⟩ ≠ e ⟨2 * k, by omega⟩)
    (hmid : e ⟨2 * m - 1, by omega⟩ = -1)
    (hex : ∃ (j : ℕ) (_ : m + 1 ≤ j) (_ : j ≤ 2 * m - 1), e ⟨2 * j - 1, by omega⟩ = 1) :
    ∃ (j : ℕ) (_ : m + 1 ≤ j) (_ : j ≤ 2 * m - 1),
      2 ≤ partialSum e (lowerSeq m) ⟨2 * j, by omega⟩ -
        partialSum e (lowerSeq m) ⟨2 * m - 2, by omega⟩ := by
  let f : ℕ → ℤˣ := fun r ↦ if hr : 2 * r - 1 < 4 * m - 1 then e ⟨2 * r - 1, hr⟩ else 1
  let S : Finset ℕ := (Finset.Icc (m + 1) (2 * m - 1)).filter (fun r ↦ f r = 1)
  have hne : S.Nonempty := by
    obtain ⟨j₀, hj₀1, hj₀2, hj₀e⟩ := hex
    refine ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hj₀1, hj₀2⟩, ?_⟩⟩
    have hlt : 2 * j₀ - 1 < 4 * m - 1 := by omega
    simp [f, hlt, hj₀e]
  let j : ℕ := S.min' hne
  have hj_mem : j ∈ S := Finset.min'_mem S hne
  have hj_icc := (Finset.mem_filter.mp hj_mem).1
  have hj1 : m + 1 ≤ j := (Finset.mem_Icc.mp hj_icc).1
  have hj2 : j ≤ 2 * m - 1 := (Finset.mem_Icc.mp hj_icc).2
  have hj_val : e ⟨2 * j - 1, by omega⟩ = 1 := by
    have hf := (Finset.mem_filter.mp hj_mem).2
    have hlt : 2 * j - 1 < 4 * m - 1 := by omega
    simpa [f, hlt] using hf
  have hj_min : ∀ (r : ℕ) (_ : m + 1 ≤ r) (_ : r < j), e ⟨2 * r - 1, by omega⟩ ≠ 1 := by
    intro r hr1 hr2 hre
    have hrS : r ∈ S := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hr1, by omega⟩, ?_⟩
      have hlt : 2 * r - 1 < 4 * m - 1 := by omega
      simp [f, hlt, hre]
    exact absurd (Finset.min'_le S r hrS) (not_le_of_gt hr2)
  have he_odd : ∀ (r : ℕ) (_ : m ≤ r) (_ : r < j), e ⟨2 * r - 1, by omega⟩ = -1 := by
    intro r hr1 hr2
    rcases Nat.eq_or_lt_of_le hr1 with rfl | hr1'
    · exact hmid
    · exact units_eq_neg_of_ne (hj_min r hr1' hr2)
  have he_even : ∀ (r : ℕ) (_ : m ≤ r) (_ : r < j), e ⟨2 * r, by omega⟩ = 1 := by
    intro r hr1 hr2
    have hne' := (hright r hr1 (by omega)).symm
    rw [units_eq_neg_of_ne hne', he_odd r hr1 hr2]
    simp
  have hpair : ∀ (r : ℕ) (_ : m ≤ r) (_ : r < j),
      partialSum e (lowerSeq m) ⟨2 * r + 1, by omega⟩ -
        partialSum e (lowerSeq m) ⟨2 * r - 1, by omega⟩ =
        (2 : ℝ) ^ (2 * m - 1 - r) * lowerDelta m := by
    intro r hr1 hr2
    let k₁ : Fin (4 * m - 1) := ⟨2 * r - 1, by omega⟩
    let k₂ : Fin (4 * m - 1) := ⟨2 * r, by omega⟩
    have hk1_cast : k₁.castSucc = ⟨2 * r - 1, by omega⟩ := Fin.ext rfl
    have hk1_succ : k₁.succ = k₂.castSucc := Fin.ext (by simp [k₁, k₂]; omega)
    have hk2_succ : k₂.succ = ⟨2 * r + 1, by omega⟩ := Fin.ext rfl
    have ha1 : lowerSeq m k₁ = 1 - (2 : ℝ) ^ (2 * m - 1 - r) * lowerDelta m := by
      change lowerSeq m ⟨2 * r - 1, _⟩ = _
      rw [lowerSeq_two_mul_sub_one (by omega) (by omega)]
      have hmin : min (r - 1) (2 * m - 1 - r) = 2 * m - 1 - r := by omega
      rw [hmin]
    have ha2 : lowerSeq m k₂ = 1 := lowerSeq_two_mul (by omega)
    rw [← hk2_succ, partialSum_succ, ← hk1_succ, partialSum_succ, hk1_cast,
      he_odd r hr1 hr2, he_even r hr1 hr2, ha1, ha2]
    simp
    ring
  have hchain : ∀ (t : ℕ) (_ : m + t ≤ j - 1),
      partialSum e (lowerSeq m) ⟨2 * m - 1, by omega⟩ ≤
        partialSum e (lowerSeq m) ⟨2 * (m + t) - 1, by omega⟩ := by
    intro t
    induction t with
    | zero =>
      intro _
      simp
    | succ t ih =>
      intro ht
      have hprev := ih (by omega)
      have hp := hpair (m + t) (by omega) (by omega)
      have heq_idx : (⟨2 * (m + t) + 1, by omega⟩ : Fin (4 * m - 1 + 1)) =
          ⟨2 * (m + (t + 1)) - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [heq_idx] at hp
      have hnonneg : 0 ≤ (2 : ℝ) ^ (2 * m - 1 - (m + t)) * lowerDelta m :=
        mul_nonneg (by positivity) (lowerDelta_pos m).le
      linarith
  have hm_le : partialSum e (lowerSeq m) ⟨2 * m - 1, by omega⟩ ≤
      partialSum e (lowerSeq m) ⟨2 * (j - 1) - 1, by omega⟩ := by
    have hc := hchain (j - 1 - m) (by omega)
    have heq_idx : (⟨2 * (m + (j - 1 - m)) - 1, by omega⟩ : Fin (4 * m - 1 + 1)) =
        ⟨2 * (j - 1) - 1, by omega⟩ := Fin.ext (by dsimp; omega)
    rwa [heq_idx] at hc
  have hlast_pair := hpair (j - 1) (by omega) (by omega)
  have heq_last : (⟨2 * (j - 1) + 1, by omega⟩ : Fin (4 * m - 1 + 1)) =
      ⟨2 * j - 1, by omega⟩ := Fin.ext (by dsimp; omega)
  rw [heq_last] at hlast_pair
  have hpow : (2 : ℝ) ^ (2 * m - 1 - (j - 1)) = 2 * (2 : ℝ) ^ (2 * m - 1 - j) := by
    have hsub : 2 * m - 1 - (j - 1) = (2 * m - 1 - j) + 1 := by omega
    rw [hsub, pow_succ']
  rw [hpow, mul_assoc] at hlast_pair
  have hfirst : partialSum e (lowerSeq m) ⟨2 * m - 1, by omega⟩ -
      partialSum e (lowerSeq m) ⟨2 * m - 2, by omega⟩ = 1 := by
    let k₀ : Fin (4 * m - 1) := ⟨2 * m - 2, by omega⟩
    have hk0_cast : k₀.castSucc = ⟨2 * m - 2, by omega⟩ := Fin.ext rfl
    have hk0_succ : k₀.succ = ⟨2 * m - 1, by omega⟩ := Fin.ext (by simp [k₀]; omega)
    have he0 : e k₀ = 1 := by
      have hne0 := hleft m (by omega) le_rfl
      rw [units_eq_neg_of_ne hne0, hmid]
      simp
    have ha0 : lowerSeq m k₀ = 1 := by
      have hk0_eq : k₀ = ⟨2 * (m - 1), by omega⟩ := Fin.ext (by dsimp [k₀]; omega)
      rw [hk0_eq, lowerSeq_two_mul]
    rw [← hk0_succ, partialSum_succ, hk0_cast, he0, ha0]
    simp
  have hlast : partialSum e (lowerSeq m) ⟨2 * j, by omega⟩ -
      partialSum e (lowerSeq m) ⟨2 * j - 1, by omega⟩ =
      1 - (2 : ℝ) ^ (2 * m - 1 - j) * lowerDelta m := by
    let kj : Fin (4 * m - 1) := ⟨2 * j - 1, by omega⟩
    have hkj_cast : kj.castSucc = ⟨2 * j - 1, by omega⟩ := Fin.ext rfl
    have hkj_succ : kj.succ = ⟨2 * j, by omega⟩ := Fin.ext (by simp [kj]; omega)
    have haj : lowerSeq m kj = 1 - (2 : ℝ) ^ (2 * m - 1 - j) * lowerDelta m := by
      change lowerSeq m ⟨2 * j - 1, _⟩ = _
      rw [lowerSeq_two_mul_sub_one (by omega) hj2]
      have hmin : min (j - 1) (2 * m - 1 - j) = 2 * m - 1 - j := by omega
      rw [hmin]
    rw [← hkj_succ, partialSum_succ, hkj_cast, hj_val, haj]
    simp
  have hnonneg : 0 ≤ (2 : ℝ) ^ (2 * m - 1 - j) * lowerDelta m :=
    mul_nonneg (by positivity) (lowerDelta_pos m).le
  exact ⟨j, hj1, hj2, by linarith⟩

private lemma hingeRange_ge_of_left_non_alt {m : ℕ} (hm : 1 ≤ m) (e : Fin (4 * m - 1) → ℤˣ)
    (hleft : ∀ (k : ℕ) (_ : 1 ≤ k) (_ : k ≤ m),
      e ⟨2 * k - 2, by omega⟩ ≠ e ⟨2 * k - 1, by omega⟩)
    (hright : ∀ (k : ℕ) (_ : m ≤ k) (_ : k ≤ 2 * m - 1),
      e ⟨2 * k - 1, by omega⟩ ≠ e ⟨2 * k, by omega⟩)
    (hmid : e ⟨2 * m - 1, by omega⟩ = -1)
    (hex : ∃ (j : ℕ) (_ : 1 ≤ j) (_ : j ≤ m - 1), e ⟨2 * j - 1, by omega⟩ = 1) :
    ∃ (j : ℕ) (_ : 1 ≤ j) (_ : j ≤ m - 1),
      2 ≤ partialSum e (lowerSeq m) ⟨2 * m + 1, by omega⟩ -
        partialSum e (lowerSeq m) ⟨2 * j - 1, by omega⟩ := by
  have hleft' : ∀ (k : ℕ) (_ : 1 ≤ k) (_ : k ≤ m),
      revSigns e ⟨2 * k - 2, by omega⟩ ≠ revSigns e ⟨2 * k - 1, by omega⟩ := by
    intro k hk1 hk2
    simp only [revSigns]
    have h1 : (⟨4 * m - 1 - 1 - (2 * k - 2), by omega⟩ : Fin (4 * m - 1)) =
        ⟨2 * (2 * m - k), by omega⟩ := Fin.ext (by dsimp; omega)
    have h2 : (⟨4 * m - 1 - 1 - (2 * k - 1), by omega⟩ : Fin (4 * m - 1)) =
        ⟨2 * (2 * m - k) - 1, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [h1, h2]
    exact (hright (2 * m - k) (by omega) (by omega)).symm
  have hright' : ∀ (k : ℕ) (_ : m ≤ k) (_ : k ≤ 2 * m - 1),
      revSigns e ⟨2 * k - 1, by omega⟩ ≠ revSigns e ⟨2 * k, by omega⟩ := by
    intro k hk1 hk2
    simp only [revSigns]
    have h1 : (⟨4 * m - 1 - 1 - (2 * k - 1), by omega⟩ : Fin (4 * m - 1)) =
        ⟨2 * (2 * m - k) - 1, by omega⟩ := Fin.ext (by dsimp; omega)
    have h2 : (⟨4 * m - 1 - 1 - 2 * k, by omega⟩ : Fin (4 * m - 1)) =
        ⟨2 * (2 * m - k) - 2, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [h1, h2]
    exact (hleft (2 * m - k) (by omega) (by omega)).symm
  have hmid' : revSigns e ⟨2 * m - 1, by omega⟩ = -1 := by
    simp only [revSigns]
    have h1 : (⟨4 * m - 1 - 1 - (2 * m - 1), by omega⟩ : Fin (4 * m - 1)) =
        ⟨2 * m - 1, by omega⟩ := Fin.ext (by dsimp; omega)
    rwa [h1]
  have hex' : ∃ (j' : ℕ) (_ : m + 1 ≤ j') (_ : j' ≤ 2 * m - 1),
      revSigns e ⟨2 * j' - 1, by omega⟩ = 1 := by
    obtain ⟨j, hj1, hj2, hje⟩ := hex
    refine ⟨2 * m - j, by omega, by omega, ?_⟩
    simp only [revSigns]
    have h1 : (⟨4 * m - 1 - 1 - (2 * (2 * m - j) - 1), by omega⟩ : Fin (4 * m - 1)) =
        ⟨2 * j - 1, by omega⟩ := Fin.ext (by dsimp; omega)
    rwa [h1]
  obtain ⟨j', hj'1, hj'2, hge⟩ :=
    hingeRange_ge_of_right_non_alt hm (revSigns e) hleft' hright' hmid' hex'
  refine ⟨2 * m - j', by omega, by omega, ?_⟩
  rw [partialSum_revSigns_sub e lowerSeq_symm] at hge
  have hu : (⟨4 * m - 1 - (2 * m - 2), by omega⟩ : Fin (4 * m - 1 + 1)) =
      ⟨2 * m + 1, by omega⟩ := Fin.ext (by dsimp; omega)
  have hv : (⟨4 * m - 1 - 2 * j', by omega⟩ : Fin (4 * m - 1 + 1)) =
      ⟨2 * (2 * m - j') - 1, by omega⟩ := Fin.ext (by dsimp; omega)
  rwa [hu, hv] at hge

private lemma sum_range_two_pow (n : ℕ) :
    ∑ k ∈ Finset.range n, (2 : ℝ) ^ k = (2 : ℝ) ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    ring

private lemma sum_range_two_pow_rev (n : ℕ) :
    ∑ k ∈ Finset.range n, (2 : ℝ) ^ (n - 1 - k) = (2 : ℝ) ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ']
    have hcongr : ∑ k ∈ Finset.range n, (2 : ℝ) ^ (n + 1 - 1 - (k + 1)) =
        ∑ k ∈ Finset.range n, (2 : ℝ) ^ (n - 1 - k) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hexp : n + 1 - 1 - (k + 1) = n - 1 - k := by omega
      rw [hexp]
    have hexp0 : n + 1 - 1 - 0 = n := by omega
    rw [hcongr, ih, hexp0, pow_succ]
    ring

private lemma sum_min_two_pow {m : ℕ} (hm : 1 ≤ m) :
    ∑ k ∈ Finset.range (2 * m - 1), (2 : ℝ) ^ min k (2 * m - 2 - k) =
      3 * (2 : ℝ) ^ (m - 1) - 2 := by
  have hsplit1 : 2 * m - 1 = (m - 1) + 1 + (m - 1) := by omega
  rw [hsplit1, Finset.sum_range_add, Finset.sum_range_add, Finset.sum_range_one]
  have hL : ∑ k ∈ Finset.range (m - 1), (2 : ℝ) ^ min k (2 * m - 2 - k) =
      (2 : ℝ) ^ (m - 1) - 1 := by
    rw [← sum_range_two_pow (m - 1)]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_lt : k < m - 1 := Finset.mem_range.mp hk
    have hmin : min k (2 * m - 2 - k) = k := by omega
    rw [hmin]
  have hM : (2 : ℝ) ^ min (m - 1 + 0) (2 * m - 2 - (m - 1 + 0)) = (2 : ℝ) ^ (m - 1) := by
    have hmin : min (m - 1 + 0) (2 * m - 2 - (m - 1 + 0)) = m - 1 := by omega
    rw [hmin]
  have hR : ∑ k ∈ Finset.range (m - 1),
      (2 : ℝ) ^ min (m - 1 + 1 + k) (2 * m - 2 - (m - 1 + 1 + k)) =
      (2 : ℝ) ^ (m - 1) - 1 := by
    rw [← sum_range_two_pow_rev (m - 1)]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_lt : k < m - 1 := Finset.mem_range.mp hk
    have hmin : min (m - 1 + 1 + k) (2 * m - 2 - (m - 1 + 1 + k)) = m - 1 - 1 - k := by omega
    rw [hmin]
  rw [hL, hM, hR]
  ring

private lemma partialSum_alt_eq {m : ℕ} (hm : 1 ≤ m) (e : Fin (4 * m - 1) → ℤˣ)
    (halt : ∀ i : Fin (4 * m - 1), e i = (-1 : ℤˣ) ^ (i : ℕ)) :
    partialSum e (lowerSeq m) ⟨4 * m - 1, by omega⟩ = 2 - lowerDelta m := by
  have hstep : ∀ (t : ℕ) (_ : t ≤ 2 * m - 1),
      partialSum e (lowerSeq m) ⟨2 * t, by omega⟩ =
        (∑ k ∈ Finset.range t, (2 : ℝ) ^ min k (2 * m - 2 - k)) * lowerDelta m := by
    intro t
    induction t with
    | zero =>
      intro _
      simp
    | succ t ih =>
      intro ht
      have hprev := ih (by omega)
      let k₁ : Fin (4 * m - 1) := ⟨2 * t, by omega⟩
      let k₂ : Fin (4 * m - 1) := ⟨2 * t + 1, by omega⟩
      have hk1_cast : k₁.castSucc = ⟨2 * t, by omega⟩ := Fin.ext rfl
      have hk1_succ : k₁.succ = k₂.castSucc := Fin.ext rfl
      have hk2_succ : k₂.succ = ⟨2 * (t + 1), by omega⟩ := Fin.ext (by simp [k₂]; omega)
      have he1 : ((e k₁ : ℤ) : ℝ) = 1 := by
        rw [halt k₁]
        simp [k₁]
      have he2 : ((e k₂ : ℤ) : ℝ) = -1 := by
        rw [halt k₂]
        have hpow : ((-1 : ℤˣ) ^ (2 * t + 1)) = -1 := by
          rw [pow_add, pow_mul]
          norm_num
        simp [k₂, hpow]
      have ha1 : lowerSeq m k₁ = 1 := lowerSeq_two_mul (by omega)
      have ha2 : lowerSeq m k₂ = 1 - (2 : ℝ) ^ min t (2 * m - 2 - t) * lowerDelta m := by
        have hk2_eq : k₂ = ⟨2 * (t + 1) - 1, by omega⟩ := Fin.ext (by dsimp [k₂]; omega)
        rw [hk2_eq, lowerSeq_two_mul_sub_one (by omega) (by omega)]
        have hmin : min (t + 1 - 1) (2 * m - 1 - (t + 1)) = min t (2 * m - 2 - t) := by omega
        rw [hmin]
      rw [← hk2_succ, partialSum_succ, ← hk1_succ, partialSum_succ, hk1_cast, hprev,
        he1, he2, ha1, ha2, Finset.sum_range_succ, add_mul]
      ring
  have hpen := hstep (2 * m - 1) le_rfl
  let klast : Fin (4 * m - 1) := ⟨4 * m - 2, by omega⟩
  have hklast_cast : klast.castSucc = ⟨2 * (2 * m - 1), by omega⟩ :=
    Fin.ext (by simp [klast]; omega)
  have hklast_succ : klast.succ = ⟨4 * m - 1, by omega⟩ :=
    Fin.ext (by simp [klast]; omega)
  have helast : ((e klast : ℤ) : ℝ) = 1 := by
    rw [halt klast]
    have heven : 4 * m - 2 = 2 * (2 * m - 1) := by omega
    change (((-1 : ℤˣ) ^ (4 * m - 2) : ℤ) : ℝ) = 1
    rw [heven, pow_mul]
    norm_num
  have halast : lowerSeq m klast = 1 := by
    have hklast_eq : klast = ⟨2 * (2 * m - 1), by omega⟩ := Fin.ext (by dsimp [klast]; omega)
    rw [hklast_eq, lowerSeq_two_mul]
  rw [← hklast_succ, partialSum_succ, hklast_cast, hpen, helast, halast, sum_min_two_pow hm,
    one_mul, add_comm, one_add_mul_lowerDelta]

private lemma hingeRange_lowerSeq_ge_of_mid_neg_one {m : ℕ} (hm : 1 ≤ m)
    (e : Fin (4 * m - 1) → ℤˣ)
    (hleft : ∀ (k : ℕ) (_ : 1 ≤ k) (_ : k ≤ m),
      e ⟨2 * k - 2, by omega⟩ ≠ e ⟨2 * k - 1, by omega⟩)
    (hright : ∀ (k : ℕ) (_ : m ≤ k) (_ : k ≤ 2 * m - 1),
      e ⟨2 * k - 1, by omega⟩ ≠ e ⟨2 * k, by omega⟩)
    (hmid : e ⟨2 * m - 1, by omega⟩ = -1) :
    2 - lowerDelta m ≤ hingeRange e (lowerSeq m) := by
  have hd : 0 < lowerDelta m := lowerDelta_pos m
  by_cases hexR : ∃ (j : ℕ) (_ : m + 1 ≤ j) (_ : j ≤ 2 * m - 1), e ⟨2 * j - 1, by omega⟩ = 1
  · obtain ⟨j, _, _, hge⟩ := hingeRange_ge_of_right_non_alt hm e hleft hright hmid hexR
    exact le_hingeRange_of_exists e (lowerSeq m) ⟨2 * j, by omega⟩ ⟨2 * m - 2, by omega⟩
      (by linarith)
  · by_cases hexL : ∃ (j : ℕ) (_ : 1 ≤ j) (_ : j ≤ m - 1), e ⟨2 * j - 1, by omega⟩ = 1
    · obtain ⟨j, _, _, hge⟩ := hingeRange_ge_of_left_non_alt hm e hleft hright hmid hexL
      exact le_hingeRange_of_exists e (lowerSeq m) ⟨2 * m + 1, by omega⟩ ⟨2 * j - 1, by omega⟩
        (by linarith)
    · have halt : ∀ i : Fin (4 * m - 1), e i = (-1 : ℤˣ) ^ (i : ℕ) := by
        intro i
        by_cases hmod : (i : ℕ) % 2 = 1
        · let k : ℕ := ((i : ℕ) + 1) / 2
          have hi_eq : i = ⟨2 * k - 1, by omega⟩ := Fin.ext (by dsimp; omega)
          have hei : e i = -1 := by
            rw [hi_eq]
            rcases lt_trichotomy k m with hk | hk | hk
            · exact units_eq_neg_of_ne fun h ↦ hexL ⟨k, by omega, by omega, h⟩
            · have hmid_k : (⟨2 * k - 1, by omega⟩ : Fin (4 * m - 1)) =
                  ⟨2 * m - 1, by omega⟩ := Fin.ext (by dsimp; omega)
              rwa [hmid_k]
            · exact units_eq_neg_of_ne fun h ↦ hexR ⟨k, by omega, by omega, h⟩
          have hpow : (-1 : ℤˣ) ^ (i : ℕ) = -1 := by
            have hodd : (i : ℕ) = 2 * (k - 1) + 1 := by omega
            rw [hodd, pow_add, pow_mul]
            norm_num
          rw [hei, hpow]
        · have he_odd : ∀ (r : ℕ) (_ : 1 ≤ r) (_ : r ≤ 2 * m - 1),
              e ⟨2 * r - 1, by omega⟩ = -1 := by
            intro r hr1 hr2
            rcases lt_trichotomy r m with hr | hr | hr
            · exact units_eq_neg_of_ne fun h ↦ hexL ⟨r, hr1, by omega, h⟩
            · have hmid_r : (⟨2 * r - 1, by omega⟩ : Fin (4 * m - 1)) =
                  ⟨2 * m - 1, by omega⟩ := Fin.ext (by dsimp; omega)
              rwa [hmid_r]
            · exact units_eq_neg_of_ne fun h ↦ hexR ⟨r, by omega, hr2, h⟩
          have hei : e i = 1 := by
            rcases le_or_gt (i : ℕ) (2 * m - 2) with hi_le | hi_gt
            · let k : ℕ := (i : ℕ) / 2 + 1
              have hi_eq : i = ⟨2 * k - 2, by omega⟩ := Fin.ext (by dsimp; omega)
              rw [hi_eq, units_eq_neg_of_ne (hleft k (by omega) (by omega)),
                he_odd k (by omega) (by omega)]
              simp
            · let k : ℕ := (i : ℕ) / 2
              have hi_eq : i = ⟨2 * k, by omega⟩ := Fin.ext (by dsimp; omega)
              rw [hi_eq, units_eq_neg_of_ne (hright k (by omega) (by omega)).symm,
                he_odd k (by omega) (by omega)]
              simp
          have hpow : (-1 : ℤˣ) ^ (i : ℕ) = 1 := by
            have heven : (i : ℕ) = 2 * ((i : ℕ) / 2) := by omega
            rw [heven, pow_mul]
            norm_num
          rw [hei, hpow]
      have hps := partialSum_alt_eq hm e halt
      refine le_hingeRange_of_exists e (lowerSeq m) ⟨4 * m - 1, by omega⟩ 0 ?_
      rw [hps, partialSum_zero, sub_zero]

/-- For `m ≥ 1`, every sign assignment on `lowerSeq m` has folding range at least
`2 - lowerDelta m`. -/
theorem hingeRange_lowerSeq_ge {m : ℕ} (hm : 1 ≤ m) (e : Fin (4 * m - 1) → ℤˣ) :
    2 - lowerDelta m ≤ hingeRange e (lowerSeq m) := by
  by_cases hleft : ∀ (k : ℕ) (_ : 1 ≤ k) (_ : k ≤ m),
      e ⟨2 * k - 2, by omega⟩ ≠ e ⟨2 * k - 1, by omega⟩
  · by_cases hright : ∀ (k : ℕ) (_ : m ≤ k) (_ : k ≤ 2 * m - 1),
        e ⟨2 * k - 1, by omega⟩ ≠ e ⟨2 * k, by omega⟩
    · rcases Int.units_eq_one_or (e ⟨2 * m - 1, by omega⟩) with hmid | hmid
      · have hleft' : ∀ (k : ℕ) (_ : 1 ≤ k) (_ : k ≤ m),
            (-e) ⟨2 * k - 2, by omega⟩ ≠ (-e) ⟨2 * k - 1, by omega⟩ := by
          intro k hk1 hk2 h
          exact hleft k hk1 hk2 (neg_inj.mp h)
        have hright' : ∀ (k : ℕ) (_ : m ≤ k) (_ : k ≤ 2 * m - 1),
            (-e) ⟨2 * k - 1, by omega⟩ ≠ (-e) ⟨2 * k, by omega⟩ := by
          intro k hk1 hk2 h
          exact hright k hk1 hk2 (neg_inj.mp h)
        have hmid' : (-e) ⟨2 * m - 1, by omega⟩ = -1 := by
          simp [hmid]
        rw [← hingeRange_neg e (lowerSeq m)]
        exact hingeRange_lowerSeq_ge_of_mid_neg_one hm (-e) hleft' hright' hmid'
      · exact hingeRange_lowerSeq_ge_of_mid_neg_one hm e hleft hright hmid
    · push Not at hright
      obtain ⟨k, hk1, hk2, heq⟩ := hright
      exact hingeRange_ge_of_right_bad_pair hm e hk1 hk2 heq
  · push Not at hleft
    obtain ⟨k, hk1, hk2, heq⟩ := hleft
    exact hingeRange_ge_of_left_bad_pair hm e hk1 hk2 heq

/-- For `m ≥ 1`, the step-cover of `lowerSeq m` is at least `2 - lowerDelta m`. -/
theorem stepCover_lowerSeq_ge {m : ℕ} (hm : 1 ≤ m) :
    2 - lowerDelta m ≤ stepCover (lowerSeq m) :=
  (le_stepCover_iff (lowerSeq m)).mpr (hingeRange_lowerSeq_ge hm)

/-- Lower bound on the worst-case fit when `n = 4m - 1` (`m ≥ 1`):
`2 - 1 / (3 * 2^(m - 1) - 1) ≤ fit (4 * m - 1)`. -/
theorem le_fit_four_mul_sub_one {m : ℕ} (hm : 1 ≤ m) :
    2 - 1 / (3 * (2 : ℝ) ^ (m - 1) - 1) ≤ fit (4 * m - 1) := by
  rw [← lowerDelta_apply]
  exact (stepCover_lowerSeq_ge hm).trans (stepCover_le_fit (lowerSeq_mem_unitCube hm))

/-- General-`n` lower bound for `n ≥ 3`:
`2 - 1 / (3 * 2^((n + 1) / 4 - 1) - 1) ≤ fit n`. -/
theorem le_fit_of_ge_three {n : ℕ} (hn : 3 ≤ n) :
    2 - 1 / (3 * (2 : ℝ) ^ ((n + 1) / 4 - 1) - 1) ≤ fit n := by
  have hm : 1 ≤ (n + 1) / 4 := by omega
  have hle : 4 * ((n + 1) / 4) - 1 ≤ n := by omega
  exact (le_fit_four_mul_sub_one hm).trans (fit_le_mono hle)

end Papers.arxiv_2301_08465
