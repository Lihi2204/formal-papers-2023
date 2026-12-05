module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junyuan Huang, Xueqing Chen, Zhiqi Chen,
   Ming Ding, "On a conjecture of transposed Poisson $n$-Lie algebras", arXiv:2312.04010,
   https://arxiv.org/abs/2312.04010v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.TransposedPoisson.NLie

import Mathlib.Tactic.FinCases

/-!
# Identities in Transposed Poisson $n$-Lie Algebras (Section 2 of arXiv:2312.04010v1)

Formalization of Definitions 2.1--2.2 and Theorem 2.3 (identities `(np1)`--`(np4)`) in Section 2
(*Identities in transposed Poisson $n$-Lie algebras*) of Junyuan Huang, Xueqing Chen, Zhiqi Chen,
and Ming Ding, *On a conjecture of transposed Poisson $n$-Lie algebras* (`arXiv:2312.04010v1`):

* Filippov $n$-Lie brackets and transposed Poisson $n$-Lie algebras over a characteristic-zero
  field `K` (`def2.2`, `def2.3`).
* The four fundamental identities `(np1)`--`(np4)` (`thm:2.4`).

## Main declarations

* `Papers.arxiv_2312_04010.def2_2_isNLieBracket`
* `Papers.arxiv_2312_04010.def2_3_isTransposedPoissonNLie`
* `Papers.arxiv_2312_04010.thm2_4_identity_np1`
* `Papers.arxiv_2312_04010.thm2_4_identity_np2`
* `Papers.arxiv_2312_04010.thm2_4_identity_np3`
* `Papers.arxiv_2312_04010.thm2_4_identity_np4`

## Source correspondence

From `main.tex` (`arXiv:2312.04010v1`, lines 233--423):
* `\label{def2.2}` (Definition 2.1; `\label{(nl)}`): `def2_2_isNLieBracket`.
* `\label{def2.3}` (Definition 2.2; `\label{(np)}`): `def2_3_isTransposedPoissonNLie`.
* `\label{2.4}` (Theorem 2.3; `\label{(np1)}`--`\label{(np4)}`):
  `thm2_4_identity_np1`, `thm2_4_identity_np2`, `thm2_4_identity_np3`, `thm2_4_identity_np4`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2312_04010

section Helpers

private lemma eq_zero_of_nsmul_eq_zero (K : Type*) {L : Type*} [Field K] [AddCommGroup L]
    [Module K L] (k : ℕ) [Invertible (k : K)] {x : L} (hx : k • x = 0) : x = 0 := by
  have hk : (k : K) • x = 0 := by rwa [Nat.cast_smul_eq_nsmul]
  calc
    x = ⅟(k : K) • ((k : K) • x) := (invOf_smul_smul (k : K) x).symm
    _ = 0 := by rw [hk, smul_zero]

private lemma removeNth_update_of_le {L : Type*} {n : ℕ} (v : Fin (n + 2) → L)
    {i j : Fin (n + 1)} (hij : i ≤ j) (z : L) :
    i.castSucc.removeNth (Function.update v j.succ z) =
      j.insertNth z (j.removeNth (i.castSucc.removeNth v)) := by
  rw [Fin.insertNth_removeNth]
  ext k
  simp only [Fin.removeNth_apply, Function.update_apply]
  have hs : i.castSucc.succAbove j = j.succ :=
    Fin.succAbove_of_le_castSucc i.castSucc j (Fin.castSucc_le_castSucc_iff.mpr hij)
  have hiff : i.castSucc.succAbove k = j.succ ↔ k = j :=
    ⟨fun h ↦ Fin.succAbove_right_injective (h.trans hs.symm), fun h ↦ h ▸ hs⟩
  simp [hiff]

private lemma removeNth_update_of_lt {L : Type*} {n : ℕ} (v : Fin (n + 2) → L)
    {i j : Fin (n + 1)} (hij : i ≤ j) (z : L) :
    j.succ.removeNth (Function.update v i.castSucc z) =
      i.insertNth z (i.removeNth (j.succ.removeNth v)) := by
  rw [Fin.insertNth_removeNth]
  ext k
  simp only [Fin.removeNth_apply, Function.update_apply]
  have hs : j.succ.succAbove i = i.castSucc :=
    Fin.succAbove_of_castSucc_lt j.succ i (Fin.castSucc_lt_succ_iff.mpr hij)
  have hiff : j.succ.succAbove k = i.castSucc ↔ k = i :=
    ⟨fun h ↦ Fin.succAbove_right_injective (h.trans hs.symm), fun h ↦ h ▸ hs⟩
  simp [hiff]

private lemma neg_one_pow_smul_removeNth_update_add_eq_zero {R L : Type*} [CommRing R]
    [AddCommGroup L] [Module R L] {n : ℕ} (μ : L [⋀^Fin (n + 1)]→ₗ[R] L) (v : Fin (n + 2) → L)
    {i j : Fin (n + 2)} (hij : i ≠ j) (z : L) :
    (-1 : ℤ) ^ (i : ℕ) • μ (i.removeNth (Function.update v j z)) +
        (-1 : ℤ) ^ (j : ℕ) • μ (j.removeNth (Function.update v i z)) = 0 := by
  suffices hlt : ∀ {a b : Fin (n + 2)}, a < b →
      (-1 : ℤ) ^ (a : ℕ) • μ (a.removeNth (Function.update v b z)) +
        (-1 : ℤ) ^ (b : ℕ) • μ (b.removeNth (Function.update v a z)) = 0 by
    rcases lt_or_gt_of_ne hij with h | h
    · exact hlt h
    · rw [add_comm]; exact hlt h
  intro a b hab
  obtain ⟨p, hp⟩ : ∃ p : Fin (n + 1), p.castSucc = a :=
    Fin.exists_castSucc_eq.mpr (Fin.ne_last_of_lt hab)
  obtain ⟨q, hq⟩ : ∃ q : Fin (n + 1), q.succ = b :=
    Fin.exists_succ_eq.mpr (Fin.ne_zero_of_lt hab)
  subst hp hq
  have hpq : p ≤ q := by simpa [Fin.castSucc_lt_succ_iff] using hab
  have hswap_rem : p.removeNth (q.succ.removeNth v) = q.removeNth (p.castSucc.removeNth v) := by
    rw [Fin.removeNth_removeNth_eq_swap]
    have hp1 : p.predAbove q.succ = q := by simp [Fin.predAbove, hpq]
    have hp2 : q.succ.succAbove p = p.castSucc :=
      Fin.succAbove_of_castSucc_lt q.succ p (Fin.castSucc_lt_succ_iff.mpr hpq)
    rw [hp1, hp2]
  rw [removeNth_update_of_le v hpq z, removeNth_update_of_lt v hpq z,
    ← hswap_rem, μ.map_insertNth, μ.map_insertNth]
  simp only [smul_smul, Fin.val_castSucc, Fin.val_succ, pow_succ, mul_neg, mul_one]
  rw [← pow_add, neg_mul, ← pow_add, add_comm (q : ℕ) (p : ℕ), neg_smul, add_neg_cancel]

private lemma sum_removeNth_update_eq_zero_of_symm {R L : Type*} [CommRing R] [AddCommGroup L]
    [Module R L] {n : ℕ} (μ : L [⋀^Fin (n + 1)]→ₗ[R] L) (v : Fin (n + 2) → L)
    (a : Fin (n + 2) → Fin (n + 2) → L) (ha : ∀ i j, i ≠ j → a i j = a j i) :
    (∑ i : Fin (n + 2), ∑ j : Fin (n + 2),
      if j = i then 0 else (-1 : ℤ) ^ (i : ℕ) • μ (i.removeNth (Function.update v j (a i j)))) =
      0 := by
  have htri : ∀ f : Fin (n + 2) → Fin (n + 2) → L, (∀ i, f i i = 0) →
      ∑ i : Fin (n + 2), ∑ j : Fin (n + 2), f i j =
        ∑ i : Fin (n + 1), ∑ j ≥ i, (f i.castSucc j.succ + f j.succ i.castSucc) := by
    intro f hf
    let g : Fin (n + 2) → Fin (n + 1) → L := fun i k ↦ f i (i.succAbove k)
    have hrow : ∀ i : Fin (n + 2), ∑ j : Fin (n + 2), f i j = ∑ k : Fin (n + 1), g i k :=
      fun i ↦ by rw [Fin.sum_univ_succAbove (f i) i, hf i, zero_add]
    simp_rw [hrow]
    rw [Fin.sum_sum_eq_sum_triangle_add (f := g)]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j hj ↦ ?_
    have hij : i ≤ j := Finset.mem_Ici.mp hj
    have h1 : i.castSucc.succAbove j = j.succ :=
      Fin.succAbove_of_le_castSucc i.castSucc j (Fin.castSucc_le_castSucc_iff.mpr hij)
    have h2 : j.succ.succAbove i = i.castSucc :=
      Fin.succAbove_of_castSucc_lt j.succ i (Fin.castSucc_lt_succ_iff.mpr hij)
    simp only [g, h1, h2]
  rw [htri _ (fun i ↦ ite_eq_left rfl)]
  refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j hij ↦ ?_
  have hij_ne : j.succ ≠ i.castSucc :=
    Fin.ne_of_gt (Fin.castSucc_lt_succ_iff.mpr (Finset.mem_Ici.mp hij))
  rw [ite_eq_right hij_ne, ite_eq_right hij_ne.symm, ha i.castSucc j.succ hij_ne.symm]
  exact neg_one_pow_smul_removeNth_update_add_eq_zero μ v hij_ne.symm (a j.succ i.castSucc)

private lemma sum_eq_add_sum_ite_ne {L : Type*} [AddCommGroup L] {n : ℕ}
    (j : Fin n) (f : Fin n → L) :
    ∑ i : Fin n, f i = f j + ∑ i : Fin n, if i = j then 0 else f i := by
  have h1 := (Finset.add_sum_erase Finset.univ f (Finset.mem_univ j)).symm
  have h2 := (Finset.add_sum_erase Finset.univ (fun i ↦ if i = j then 0 else f i)
    (Finset.mem_univ j)).symm
  rw [ite_eq_left rfl, zero_add] at h2
  rw [h1, h2]
  congr 1
  exact Finset.sum_congr rfl fun i hi ↦ (ite_eq_right (Finset.ne_of_mem_erase hi)).symm

private lemma sum_ite_ne_eq_sum_succAbove {L : Type*} [AddCommGroup L] {n : ℕ}
    (j : Fin (n + 1)) (f : Fin (n + 1) → L) :
    (∑ i : Fin (n + 1), if i = j then 0 else f i) = ∑ k : Fin n, f (j.succAbove k) := by
  have hsplit : ∑ i : Fin (n + 1), f i = f j + ∑ k : Fin n, f (j.succAbove k) :=
    Fin.sum_univ_succAbove f j
  rw [sum_eq_add_sum_ite_ne j f] at hsplit
  exact add_left_cancel hsplit

private lemma removeNth_update_self {L : Type*} {n : ℕ} (j : Fin (n + 1))
    (v : Fin (n + 1) → L) (a : L) :
    j.removeNth (Function.update v j a) = j.removeNth v := by
  ext r
  simp [Fin.removeNth_apply, Fin.succAbove_ne]

end Helpers

section Definitions

variable {K L : Type*} [Field K]

/-- Filippov `(m + 2)`-Lie algebra condition (`n = m + 2 ≥ 2`): an alternating `(m + 2)`-linear
map `μ : L [⋀^Fin (m + 2)]→ₗ[K] L` satisfies the Filippov fundamental identity if and only if
`μ.IsNLieBracket`. -/
theorem def2_2_isNLieBracket [AddCommGroup L] [Module K L] {m : ℕ}
    (μ : L [⋀^Fin (m + 2)]→ₗ[K] L) :
    μ.IsNLieBracket ↔
      ∀ (y : Fin (m + 2) → L) (x : Fin (m + 1) → L),
        μ (Fin.cons (μ y) x) =
          ∑ i : Fin (m + 2),
            (-1 : ℤ) ^ (i : ℕ) • μ (Fin.cons (μ (Fin.cons (y i) x)) (i.removeNth y)) :=
  AlternatingMap.isNLieBracket_iff

variable [NonUnitalCommRing L] [Module K L]

/-- Transposed Poisson `(m + 2)`-Lie algebra condition (`n = m + 2 ≥ 2`): `(L, *, μ)` is a
transposed Poisson `(m + 2)`-Lie algebra if and only if `μ` is a Filippov `(m + 2)`-Lie bracket
satisfying the transposed Leibniz rule
`((m + 2 : ℕ) : K) • (h * μ x) = ∑ i, μ (Function.update x i (h * x i))`. -/
theorem def2_3_isTransposedPoissonNLie {m : ℕ} (μ : L [⋀^Fin (m + 2)]→ₗ[K] L) :
    μ.IsTransposedPoissonNLie ↔
      μ.IsNLieBracket ∧
        ∀ (h : L) (x : Fin (m + 2) → L),
          ((m + 2 : ℕ) : K) • (h * μ x) =
            ∑ i : Fin (m + 2), μ (Function.update x i (h * x i)) := by
  simp only [AlternatingMap.isTransposedPoissonNLie_iff, Nat.cast_smul_eq_nsmul]

/-- Double transposed-Leibniz off-diagonal identity `(np4)` for a transposed Poisson `(m + 2)`-Lie
algebra over a field `K`: `∑ i, ∑ j ≠ i, μ (update (update y i (y i * x₁)) j (y j * x₂))` equals
`(((m + 2) * (m + 1) : ℕ) : K) • (x₁ * x₂ * μ y)`. -/
theorem thm2_4_identity_np4 {m : ℕ} {μ : L [⋀^Fin (m + 2)]→ₗ[K] L}
    (hμ : μ.IsTransposedPoissonNLie) (x₁ x₂ : L) (y : Fin (m + 2) → L) :
    (∑ i : Fin (m + 2), ∑ j : Fin (m + 2),
      if j = i then 0 else
        μ (Function.update (Function.update y i (y i * x₁)) j (y j * x₂))) =
      (((m + 2) * (m + 1) : ℕ) : K) • (x₁ * x₂ * μ y) := by
  rw [Nat.cast_smul_eq_nsmul]
  have hdiag : ∀ i : Fin (m + 2),
      (∑ j : Fin (m + 2),
        if j = i then 0 else
          μ (Function.update (Function.update y i (y i * x₁)) j (y j * x₂))) +
        μ (Function.update y i ((y i * x₁) * x₂)) =
      ∑ j : Fin (m + 2),
        μ (Function.update (Function.update y i (y i * x₁)) j
          ((Function.update y i (y i * x₁)) j * x₂)) := by
    intro i
    rw [sum_eq_add_sum_ite_ne i (fun j ↦ μ (Function.update (Function.update y i (y i * x₁)) j
      ((Function.update y i (y i * x₁)) j * x₂)))]
    have hdiag_i : μ (Function.update (Function.update y i (y i * x₁)) i
        ((Function.update y i (y i * x₁)) i * x₂)) =
        μ (Function.update y i ((y i * x₁) * x₂)) := by
      simp only [Function.update_idem, Function.update_self]
    rw [hdiag_i, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs with hji
    · rfl
    · rw [Function.update_of_ne hji]
  have hsum_all :
      (∑ i : Fin (m + 2), ∑ j : Fin (m + 2),
        if j = i then 0 else
          μ (Function.update (Function.update y i (y i * x₁)) j (y j * x₂))) +
        (m + 2 : ℕ) • (x₁ * x₂ * μ y) =
      ((m + 2) * (m + 2)) • (x₁ * x₂ * μ y) := by
    calc
      (∑ i : Fin (m + 2), ∑ j : Fin (m + 2),
          if j = i then 0 else
            μ (Function.update (Function.update y i (y i * x₁)) j (y j * x₂))) +
          (m + 2 : ℕ) • (x₁ * x₂ * μ y)
          = (∑ i : Fin (m + 2), ∑ j : Fin (m + 2),
              if j = i then 0 else
                μ (Function.update (Function.update y i (y i * x₁)) j (y j * x₂))) +
              ∑ i : Fin (m + 2), μ (Function.update y i ((y i * x₁) * x₂)) := by
            congr 1
            have htl := hμ.transposedLeibniz (x₁ * x₂) y
            rw [htl]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [mul_comm (x₁ * x₂) (y i), mul_assoc]
      _ = ∑ i : Fin (m + 2), ∑ j : Fin (m + 2),
            μ (Function.update (Function.update y i (y i * x₁)) j
              ((Function.update y i (y i * x₁)) j * x₂)) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ ↦ hdiag i
      _ = ∑ i : Fin (m + 2), (m + 2 : ℕ) • (x₂ * μ (Function.update y i (y i * x₁))) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            have htl := hμ.transposedLeibniz x₂ (Function.update y i (y i * x₁))
            rw [htl]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [mul_comm x₂]
      _ = (m + 2 : ℕ) • (x₂ * ∑ i : Fin (m + 2), μ (Function.update y i (y i * x₁))) := by
            rw [← Finset.smul_sum, Finset.mul_sum]
      _ = ((m + 2) * (m + 2)) • (x₁ * x₂ * μ y) := by
            have htl := hμ.transposedLeibniz x₁ y
            have hsum : (∑ i : Fin (m + 2), μ (Function.update y i (y i * x₁))) =
                (m + 2 : ℕ) • (x₁ * μ y) := by
              rw [htl]; refine Finset.sum_congr rfl fun i _ ↦ by rw [mul_comm]
            rw [hsum, mul_smul_comm, ← mul_nsmul, ← mul_assoc x₂ x₁ (μ y), mul_comm x₂ x₁]
  have hmul : (m + 2) * (m + 2) = (m + 2) * (m + 1) + (m + 2) := by ring
  conv_rhs at hsum_all => rw [hmul, add_nsmul]
  exact add_right_cancel hsum_all

end Definitions

section CharZeroIdentities

variable {K L : Type*} [Field K] [CharZero K] [NonUnitalCommRing L] [Module K L]

/-- First fundamental transposed Poisson `(m + 2)`-Lie identity `(np1)` over a
characteristic-zero field `K`: `∑ i, (-1)^i • (x i * μ (i.removeNth x)) = 0` for all
`x : Fin (m + 3) → L`. -/
theorem thm2_4_identity_np1 {m : ℕ} {μ : L [⋀^Fin (m + 2)]→ₗ[K] L}
    (hμ : μ.IsTransposedPoissonNLie) (x : Fin (m + 3) → L) :
    ∑ i : Fin (m + 3), (-1 : ℤ) ^ (i : ℕ) • (x i * μ (i.removeNth x)) = 0 := by
  have hinv : Invertible ((m + 2 : ℕ) : K) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero (m + 1)))
  refine eq_zero_of_nsmul_eq_zero K (m + 2) ?_
  rw [Finset.smul_sum]
  calc
    ∑ i : Fin (m + 3), (m + 2 : ℕ) • ((-1 : ℤ) ^ (i : ℕ) • (x i * μ (i.removeNth x)))
        = ∑ i : Fin (m + 3),
            (-1 : ℤ) ^ (i : ℕ) • ((m + 2 : ℕ) • (x i * μ (i.removeNth x))) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [smul_comm]
    _ = ∑ i : Fin (m + 3), (-1 : ℤ) ^ (i : ℕ) •
          ∑ k : Fin (m + 2), μ (Function.update (i.removeNth x) k (x i * (i.removeNth x) k)) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [hμ.transposedLeibniz (x i) (i.removeNth x)]
    _ = ∑ i : Fin (m + 3), ∑ k : Fin (m + 2),
          (-1 : ℤ) ^ (i : ℕ) • μ (i.removeNth (Function.update x (i.succAbove k)
            (x i * x (i.succAbove k)))) := by
          simp only [Finset.smul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
          congr 2
          ext r
          simp only [Fin.removeNth_apply, Function.update_apply, Fin.succAbove_right_inj]
    _ = ∑ i : Fin (m + 3), ∑ j : Fin (m + 3),
          if j = i then 0 else
            (-1 : ℤ) ^ (i : ℕ) • μ (i.removeNth (Function.update x j (x i * x j))) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          exact (sum_ite_ne_eq_sum_succAbove i (fun j ↦
            (-1 : ℤ) ^ (i : ℕ) • μ (i.removeNth (Function.update x j (x i * x j))))).symm
    _ = 0 :=
          sum_removeNth_update_eq_zero_of_symm μ x (fun i j ↦ x i * x j)
            (fun _ _ _ ↦ mul_comm _ _)

/-- Second fundamental transposed Poisson `(m + 2)`-Lie identity `(np2)` over a
characteristic-zero field `K`:
`∑ i, (-1)^i • μ (Fin.cons (h * μ (Fin.cons (y i) x)) (i.removeNth y)) = μ (Fin.cons (h * μ y) x)`.
-/
theorem thm2_4_identity_np2 {m : ℕ} {μ : L [⋀^Fin (m + 2)]→ₗ[K] L}
    (hμ : μ.IsTransposedPoissonNLie) (h : L) (x : Fin (m + 1) → L) (y : Fin (m + 2) → L) :
    ∑ i : Fin (m + 2),
        (-1 : ℤ) ^ (i : ℕ) • μ (Fin.cons (h * μ (Fin.cons (y i) x)) (i.removeNth y)) =
      μ (Fin.cons (h * μ y) x) := by
  have hinv : Invertible ((m + 1 : ℕ) : K) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m))
  apply sub_eq_zero.mp
  apply eq_zero_of_nsmul_eq_zero K (m + 1)
  rw [smul_sub, sub_eq_zero]
  have h1 : μ (Fin.cons (h * μ y) x) +
      ∑ k : Fin (m + 1), μ (Fin.cons (μ y) (Function.update x k (h * x k))) =
      (m + 2 : ℕ) • (h * μ (Fin.cons (μ y) x)) := by
    have htl := hμ.transposedLeibniz h (Fin.cons (μ y) x)
    rw [Fin.sum_univ_succ] at htl
    simp only [Fin.cons_zero, Fin.update_cons_zero, ← Fin.cons_update, Fin.cons_succ] at htl
    exact htl.symm
  have h2 : ∀ j : Fin (m + 2),
      (-1 : ℤ) ^ (j : ℕ) •
        (μ (Fin.cons (h * μ (Fin.cons (y j) x)) (j.removeNth y)) +
          ∑ r : Fin (m + 1),
            μ (Fin.cons (μ (Fin.cons (y j) x))
              (Function.update (j.removeNth y) r (h * (j.removeNth y) r)))) =
        (-1 : ℤ) ^ (j : ℕ) • ((m + 2 : ℕ) • (h * μ (Fin.cons (μ (Fin.cons (y j) x))
          (j.removeNth y)))) := by
    intro j
    congr 1
    have htl := hμ.transposedLeibniz h (Fin.cons (μ (Fin.cons (y j) x)) (j.removeNth y))
    rw [Fin.sum_univ_succ] at htl
    simp only [Fin.cons_zero, Fin.update_cons_zero, ← Fin.cons_update, Fin.cons_succ] at htl
    exact htl.symm
  have hfil : μ (Fin.cons (μ y) x) =
      ∑ j : Fin (m + 2),
        (-1 : ℤ) ^ (j : ℕ) • μ (Fin.cons (μ (Fin.cons (y j) x)) (j.removeNth y)) :=
    hμ.isNLieBracket.filippov y x
  have hrhs_zero :
      -((m + 2 : ℕ) • (h * μ (Fin.cons (μ y) x))) +
        ∑ j : Fin (m + 2),
          (-1 : ℤ) ^ (j : ℕ) •
            ((m + 2 : ℕ) • (h * μ (Fin.cons (μ (Fin.cons (y j) x)) (j.removeNth y)))) = 0 := by
    calc
      -((m + 2 : ℕ) • (h * μ (Fin.cons (μ y) x))) +
          ∑ j : Fin (m + 2),
            (-1 : ℤ) ^ (j : ℕ) •
              ((m + 2 : ℕ) • (h * μ (Fin.cons (μ (Fin.cons (y j) x)) (j.removeNth y))))
          = -((m + 2 : ℕ) • (h * μ (Fin.cons (μ y) x))) +
              (m + 2 : ℕ) • (h * ∑ j : Fin (m + 2),
                (-1 : ℤ) ^ (j : ℕ) • μ (Fin.cons (μ (Fin.cons (y j) x)) (j.removeNth y))) := by
            congr 1
            rw [Finset.mul_sum, Finset.smul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [← smul_comm (m + 2 : ℕ) ((-1 : ℤ) ^ (j : ℕ)), mul_smul_comm]
      _ = 0 := by rw [← hfil, neg_add_cancel]
  have hA :
      (∑ i : Fin (m + 2), ∑ r : Fin (m + 1),
        (-1 : ℤ) ^ (i : ℕ) • μ (Fin.cons (μ (Fin.cons (y i) x))
          (Function.update (i.removeNth y) r (h * (i.removeNth y) r)))) =
      (m + 2 : ℕ) • μ (Fin.cons (h * μ y) x) -
        ∑ j : Fin (m + 2), (-1 : ℤ) ^ (j : ℕ) •
          μ (Fin.cons (μ (Fin.cons (h * y j) x)) (j.removeNth y)) := by
    have hswap_sum :
        (∑ i : Fin (m + 2), ∑ r : Fin (m + 1),
          (-1 : ℤ) ^ (i : ℕ) • μ (Fin.cons (μ (Fin.cons (y i) x))
            (Function.update (i.removeNth y) r (h * (i.removeNth y) r)))) =
        ∑ j : Fin (m + 2), ∑ i : Fin (m + 2),
          if i = j then 0 else
            (-1 : ℤ) ^ (i : ℕ) • μ (Fin.cons (μ (Fin.cons (y i) x))
              (i.removeNth (Function.update y j (h * y j)))) := by
      calc
        _ = ∑ i : Fin (m + 2), ∑ r : Fin (m + 1),
              (-1 : ℤ) ^ (i : ℕ) • μ (Fin.cons (μ (Fin.cons (y i) x))
                (i.removeNth (Function.update y (i.succAbove r) (h * y (i.succAbove r))))) := by
              refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
              congr 3
              ext s
              simp only [Fin.removeNth_apply, Function.update_apply, Fin.succAbove_right_inj]
        _ = ∑ i : Fin (m + 2), ∑ j : Fin (m + 2),
              if j = i then 0 else
                (-1 : ℤ) ^ (i : ℕ) • μ (Fin.cons (μ (Fin.cons (y i) x))
                  (i.removeNth (Function.update y j (h * y j)))) := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              exact (sum_ite_ne_eq_sum_succAbove i (fun j ↦
                (-1 : ℤ) ^ (i : ℕ) • μ (Fin.cons (μ (Fin.cons (y i) x))
                  (i.removeNth (Function.update y j (h * y j)))))).symm
        _ = ∑ j : Fin (m + 2), ∑ i : Fin (m + 2),
              if i = j then 0 else
                (-1 : ℤ) ^ (i : ℕ) • μ (Fin.cons (μ (Fin.cons (y i) x))
                  (i.removeNth (Function.update y j (h * y j)))) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
              simp [eq_comm]
    rw [hswap_sum]
    have hterm : ∀ j : Fin (m + 2),
        (∑ i : Fin (m + 2), if i = j then 0 else
          (-1 : ℤ) ^ (i : ℕ) • μ (Fin.cons (μ (Fin.cons (y i) x))
            (i.removeNth (Function.update y j (h * y j))))) =
        μ (Fin.cons (μ (Function.update y j (h * y j))) x) -
          (-1 : ℤ) ^ (j : ℕ) • μ (Fin.cons (μ (Fin.cons (h * y j) x)) (j.removeNth y)) := by
      intro j
      have hf := hμ.isNLieBracket.filippov (Function.update y j (h * y j)) x
      rw [sum_eq_add_sum_ite_ne j] at hf
      rw [Function.update_self, removeNth_update_self] at hf
      have hcongr :
          (∑ i : Fin (m + 2), if i = j then 0 else
            (-1 : ℤ) ^ (i : ℕ) • μ (Fin.cons (μ (Fin.cons (Function.update y j (h * y j) i) x))
              (i.removeNth (Function.update y j (h * y j))))) =
          ∑ i : Fin (m + 2), if i = j then 0 else
            (-1 : ℤ) ^ (i : ℕ) • μ (Fin.cons (μ (Fin.cons (y i) x))
              (i.removeNth (Function.update y j (h * y j)))) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        split_ifs with hij
        · rfl
        · rw [Function.update_of_ne hij]
      rw [hcongr] at hf
      exact eq_sub_of_add_eq' hf.symm
    simp_rw [hterm, Finset.sum_sub_distrib]
    congr 1
    calc
      ∑ j : Fin (m + 2), μ (Fin.cons (μ (Function.update y j (h * y j))) x)
          = μ.rightAdjoint x (∑ j : Fin (m + 2), μ (Function.update y j (h * y j))) := by
            rw [map_sum]; rfl
      _ = μ (Fin.cons ((m + 2 : ℕ) • (h * μ y)) x) := by
            rw [← hμ.transposedLeibniz h y, AlternatingMap.rightAdjoint_apply]
      _ = (m + 2 : ℕ) • μ (Fin.cons (h * μ y) x) :=
            map_nsmul (μ.rightAdjoint x) (m + 2) (h * μ y)
  have hB :
      (∑ k : Fin (m + 1), μ (Fin.cons (μ y) (Function.update x k (h * x k)))) =
        (m + 2 : ℕ) •
          ∑ j : Fin (m + 2), (-1 : ℤ) ^ (j : ℕ) •
            μ (Fin.cons (h * μ (Fin.cons (y j) x)) (j.removeNth y)) -
          ∑ j : Fin (m + 2), (-1 : ℤ) ^ (j : ℕ) •
            μ (Fin.cons (μ (Fin.cons (h * y j) x)) (j.removeNth y)) := by
    calc
      ∑ k : Fin (m + 1), μ (Fin.cons (μ y) (Function.update x k (h * x k)))
          = ∑ k : Fin (m + 1), ∑ j : Fin (m + 2),
              (-1 : ℤ) ^ (j : ℕ) • μ (Fin.cons (μ (Fin.cons (y j) (Function.update x k (h * x k))))
                (j.removeNth y)) := by
            refine Finset.sum_congr rfl fun k _ ↦
              hμ.isNLieBracket.filippov y (Function.update x k (h * x k))
      _ = ∑ j : Fin (m + 2), (-1 : ℤ) ^ (j : ℕ) •
            ∑ k : Fin (m + 1),
              μ (Fin.cons (μ (Fin.cons (y j) (Function.update x k (h * x k))))
                (j.removeNth y)) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ ↦ by rw [Finset.smul_sum]
      _ = ∑ j : Fin (m + 2), (-1 : ℤ) ^ (j : ℕ) •
            μ (Fin.cons (∑ k : Fin (m + 1), μ (Fin.cons (y j) (Function.update x k (h * x k))))
              (j.removeNth y)) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            congr 1
            exact (map_sum (μ.rightAdjoint (j.removeNth y)) _ _).symm
      _ = ∑ j : Fin (m + 2), (-1 : ℤ) ^ (j : ℕ) •
            μ (Fin.cons ((m + 2 : ℕ) • (h * μ (Fin.cons (y j) x)) - μ (Fin.cons (h * y j) x))
              (j.removeNth y)) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            have hsum_k :
                ∑ k : Fin (m + 1), μ (Fin.cons (y j) (Function.update x k (h * x k))) =
                  (m + 2 : ℕ) • (h * μ (Fin.cons (y j) x)) - μ (Fin.cons (h * y j) x) := by
              have htl := hμ.transposedLeibniz h (Fin.cons (y j) x)
              rw [Fin.sum_univ_succ] at htl
              simp only [Fin.cons_zero, Fin.update_cons_zero, ← Fin.cons_update, Fin.cons_succ]
                at htl
              exact eq_sub_of_add_eq' htl.symm
            rw [hsum_k]
      _ = _ := by
            simp only [← AlternatingMap.rightAdjoint_apply, map_sub, map_nsmul, smul_sub,
              Finset.sum_sub_distrib, Finset.smul_sum, smul_comm ((-1 : ℤ) ^ (_ : ℕ)) (m + 2 : ℕ)]
  have hcomb :
      -(μ (Fin.cons (h * μ y) x) +
          ∑ k : Fin (m + 1), μ (Fin.cons (μ y) (Function.update x k (h * x k)))) +
        ∑ j : Fin (m + 2), (-1 : ℤ) ^ (j : ℕ) •
          (μ (Fin.cons (h * μ (Fin.cons (y j) x)) (j.removeNth y)) +
            ∑ r : Fin (m + 1),
              μ (Fin.cons (μ (Fin.cons (y j) x))
                (Function.update (j.removeNth y) r (h * (j.removeNth y) r)))) = 0 := by
    rw [h1]
    simp_rw [h2]
    exact hrhs_zero
  simp only [Finset.smul_sum, Finset.sum_add_distrib, smul_add] at hcomb
  rw [hA, hB] at hcomb
  have hgoal :
      (m + 1 : ℕ) • ∑ j : Fin (m + 2),
          (-1 : ℤ) ^ (j : ℕ) • μ (Fin.cons (h * μ (Fin.cons (y j) x)) (j.removeNth y)) -
        (m + 1 : ℕ) • μ (Fin.cons (h * μ y) x) = 0 := by
    have hscale : ∀ u v : L,
        ((m + 2 : ℕ) • u - u) - ((m + 2 : ℕ) • v - v) =
          (m + 1 : ℕ) • u - (m + 1 : ℕ) • v := by
      intro u v
      have hm : m + 2 = (m + 1) + 1 := rfl
      rw [hm, add_nsmul u (m + 1) 1, add_nsmul v (m + 1) 1, one_nsmul, one_nsmul]
      abel
    have hcomb' := congrArg Neg.neg hcomb
    rw [neg_zero] at hcomb'
    rw [← hscale, ← hcomb']
    abel
  exact sub_eq_zero.mp hgoal

/-- Third fundamental transposed Poisson `(m + 2)`-Lie identity `(np3)` over a
characteristic-zero field `K`: `∑ i, (-1)^i • (μ (Fin.cons (y i) x) * μ (i.removeNth y)) = 0`. -/
theorem thm2_4_identity_np3 {m : ℕ} {μ : L [⋀^Fin (m + 2)]→ₗ[K] L}
    (hμ : μ.IsTransposedPoissonNLie) (x : Fin (m + 1) → L) (y : Fin (m + 3) → L) :
    ∑ i : Fin (m + 3), (-1 : ℤ) ^ (i : ℕ) • (μ (Fin.cons (y i) x) * μ (i.removeNth y)) = 0 := by
  have hinv2 : Invertible ((m + 2 : ℕ) : K) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero (m + 1)))
  apply eq_zero_of_nsmul_eq_zero K (m + 2)
  rw [Finset.smul_sum]
  calc
    ∑ j : Fin (m + 3),
        (m + 2 : ℕ) • ((-1 : ℤ) ^ (j : ℕ) • (μ (Fin.cons (y j) x) * μ (j.removeNth y)))
        = ∑ j : Fin (m + 3), (-1 : ℤ) ^ (j : ℕ) •
            ∑ k : Fin (m + 2), μ (Function.update (j.removeNth y) k
              (μ (Fin.cons (y j) x) * (j.removeNth y) k)) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [smul_comm, hμ.transposedLeibniz (μ (Fin.cons (y j) x)) (j.removeNth y)]
    _ = ∑ j : Fin (m + 3), ∑ k : Fin (m + 2),
          (-1 : ℤ) ^ (j : ℕ) • μ (j.removeNth (Function.update y (j.succAbove k)
            (y (j.succAbove k) * μ (Fin.cons (y j) x)))) := by
          simp only [Finset.smul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
          congr 2
          ext r
          simp only [Fin.removeNth_apply, Function.update_apply, Fin.succAbove_right_inj,
            mul_comm]
    _ = ∑ j : Fin (m + 3), ∑ i : Fin (m + 3),
          if i = j then 0 else
            (-1 : ℤ) ^ (j : ℕ) • μ (j.removeNth (Function.update y i
              (y i * μ (Fin.cons (y j) x)))) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          exact (sum_ite_ne_eq_sum_succAbove j (fun i ↦
            (-1 : ℤ) ^ (j : ℕ) • μ (j.removeNth (Function.update y i
              (y i * μ (Fin.cons (y j) x)))))).symm
    _ = ∑ i : Fin (m + 3), ∑ j : Fin (m + 3),
          if j = i then 0 else
            (-1 : ℤ) ^ (j : ℕ) • μ (j.removeNth (Function.update y i
              (y i * μ (Fin.cons (y j) x)))) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          simp [eq_comm]
    _ = ∑ i : Fin (m + 3), ∑ j : Fin (m + 3),
          if j = i then 0 else
            -((-1 : ℤ) ^ (i : ℕ) • μ (i.removeNth (Function.update y j
              (y i * μ (Fin.cons (y j) x))))) := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          split_ifs with hji
          · rfl
          · exact eq_neg_of_add_eq_zero_left
              (neg_one_pow_smul_removeNth_update_add_eq_zero μ y hji
                (y i * μ (Fin.cons (y j) x)))
    _ = ∑ i : Fin (m + 3), -((-1 : ℤ) ^ (i : ℕ) •
          ∑ k : Fin (m + 2), (-1 : ℤ) ^ (k : ℕ) •
            μ (Fin.cons (y i * μ (Fin.cons ((i.removeNth y) k) x))
              (k.removeNth (i.removeNth y)))) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [sum_ite_ne_eq_sum_succAbove i (fun j ↦
            -((-1 : ℤ) ^ (i : ℕ) • μ (i.removeNth (Function.update y j
              (y i * μ (Fin.cons (y j) x))))))]
          rw [Finset.sum_neg_distrib, Finset.smul_sum]
          congr 1
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          have hrem : i.removeNth (Function.update y (i.succAbove k)
              (y i * μ (Fin.cons (y (i.succAbove k)) x))) =
              k.insertNth (y i * μ (Fin.cons ((i.removeNth y) k) x))
                (k.removeNth (i.removeNth y)) := by
            rw [Fin.insertNth_removeNth]
            ext r
            simp [Fin.removeNth_apply, Function.update_apply]
          have hcons : Matrix.vecCons (y i * μ (Fin.cons ((i.removeNth y) k) x))
              (k.removeNth (i.removeNth y)) =
              Fin.cons (y i * μ (Fin.cons ((i.removeNth y) k) x))
                (k.removeNth (i.removeNth y)) := rfl
          rw [hrem, μ.map_insertNth, hcons, smul_comm]
    _ = ∑ i : Fin (m + 3), -((-1 : ℤ) ^ (i : ℕ) • μ (Fin.cons (y i * μ (i.removeNth y)) x)) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          congr 2
          exact thm2_4_identity_np2 hμ (y i) x (i.removeNth y)
    _ = -μ (Fin.cons (∑ i : Fin (m + 3), (-1 : ℤ) ^ (i : ℕ) • (y i * μ (i.removeNth y))) x) := by
          rw [Finset.sum_neg_distrib]
          congr 1
          change _ =
            μ.rightAdjoint x (∑ i : Fin (m + 3), (-1 : ℤ) ^ (i : ℕ) • (y i * μ (i.removeNth y)))
          rw [map_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          exact (map_zsmul (μ.rightAdjoint x) _ _).symm
    _ = 0 := by
          rw [thm2_4_identity_np1 hμ y]
          change -(μ.rightAdjoint x 0) = 0
          rw [LinearMap.map_zero, neg_zero]

end CharZeroIdentities

end Papers.arxiv_2312_04010
