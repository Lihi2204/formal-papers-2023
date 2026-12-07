module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juemin Lin, Jianchun Wu, "Deciding whether
   a mapping torus is of full rank", arXiv:2306.07602v1, https://arxiv.org/abs/2306.07602v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_07602.Defs

import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.PrimeFin
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Tactic.Linarith

/-!
# Section 3 (Part 1): Conjugation Reductions to Type $\mathcal{H}$ and $\mathcal{H}_n$

This module formalizes the three conjugation and vector-GCD results from Section 3 of Juemin Lin
and Jianchun Wu, *Deciding whether a mapping torus is of full rank* (`arXiv:2306.07602v1`):
- `prop_3_2_exists_conj_typeH` (Proposition 3.2): every $n \times n$ integer
  matrix ($n \ge 3$) is integrally conjugate to a type $\mathcal{H}$ matrix with the same
  top-left entry.
- `lemma_3_4_exists_gcd_linear_comb` and `lemma_3_4_int` (Lemma 3.4):
  for $v_1 \neq 0$ and $v_2, v_3 \in \mathbb{Z}^n$ ($n \ge 1$), there exists $k \in \mathbb{Z}$
  such that $\gcd(v_1, v_3 + k v_2) = \gcd(v_1, v_2, v_3)$.
- `prop_3_5_exists_conj_typeHn` (Proposition 3.5): every type $\mathcal{H}_0$
  matrix $A$ with $\gcd(A) = 1$ is integrally conjugate to a type $\mathcal{H}_n$ matrix.
-/

public section

namespace Papers.arxiv_2306_07602

open PaperLib

/-! ### Proposition 3.2: Conjugating an integer matrix to type $\mathcal{H}$ -/

section TypeH

private def twoRowMat {n : ℕ} (i₀ k : Fin n) (a b c d : ℤ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j ↦
    if i = i₀ then (if j = i₀ then a else if j = k then b else 0)
    else if i = k then (if j = i₀ then c else if j = k then d else 0)
    else if i = j then 1 else 0

private lemma twoRowMat_sum_two {n : ℕ} {i₀ k : Fin n} (hne : i₀ ≠ k) (f : Fin n → ℤ)
    (c₀ c₁ : ℤ) (hf : ∀ t, t ≠ i₀ → t ≠ k → f t = 0) (h0 : f i₀ = c₀) (h1 : f k = c₁) :
    (∑ t : Fin n, f t) = c₀ + c₁ := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ k⟩)]
  have hrest : ∑ t ∈ (Finset.univ.erase i₀).erase k, f t = 0 := Finset.sum_eq_zero fun t ht ↦
    hf t (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1 (Finset.mem_erase.mp ht).1
  rw [hrest, add_zero, h0, h1]

private lemma twoRowMat_mul_left_apply {n m : ℕ} {i₀ k : Fin n} (hne : i₀ ≠ k)
    (a b c d : ℤ) (A : Matrix (Fin n) (Fin m) ℤ) (i : Fin n) (j : Fin m) :
    (twoRowMat i₀ k a b c d * A) i j =
      if i = i₀ then a * A i₀ j + b * A k j
      else if i = k then c * A i₀ j + d * A k j else A i j := by
  rw [Matrix.mul_apply]; by_cases hi0 : i = i₀
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hi0 h), hi0]
    exact twoRowMat_sum_two hne _ _ _ (fun t ht0 htk ↦ by simp [twoRowMat, ht0, htk])
      (by simp [twoRowMat]) (by simp [twoRowMat, hne.symm])
  · by_cases hik : i = k
    · simp only [hi0, ↓reduceIte]; rw [ite_eq_left_iff.mpr (fun h ↦ absurd hik h), hik]
      exact twoRowMat_sum_two hne _ _ _ (fun t ht0 htk ↦ by simp [twoRowMat, hne.symm, ht0, htk])
        (by simp [twoRowMat, hne.symm]) (by simp [twoRowMat, hne.symm])
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hi0), ite_eq_right_iff.mpr (fun h ↦ absurd h hik)]
      exact (Finset.sum_eq_single i (fun t _ hti ↦ by simp [twoRowMat, hi0, hik, hti.symm])
        (fun hi ↦ absurd (Finset.mem_univ i) hi)).trans (by simp [twoRowMat, hi0, hik])

private lemma mul_twoRowMat_apply {m n : ℕ} {i₀ k : Fin n} (hne : i₀ ≠ k)
    (a b c d : ℤ) (A : Matrix (Fin m) (Fin n) ℤ) (i : Fin m) (j : Fin n) :
    (A * twoRowMat i₀ k a b c d) i j =
      if j = i₀ then A i i₀ * a + A i k * c
      else if j = k then A i i₀ * b + A i k * d else A i j := by
  rw [Matrix.mul_apply]; by_cases hj0 : j = i₀
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hj0 h), hj0]
    exact twoRowMat_sum_two hne _ _ _ (fun t ht0 htk ↦ by simp [twoRowMat, ht0, htk])
      (by simp [twoRowMat]) (by simp [twoRowMat, hne.symm])
  · by_cases hjk : j = k
    · simp only [hj0, ↓reduceIte]; rw [ite_eq_left_iff.mpr (fun h ↦ absurd hjk h), hjk]
      exact twoRowMat_sum_two hne _ _ _ (fun t ht0 htk ↦ by simp [twoRowMat, ht0, htk])
        (by simp [twoRowMat, hne.symm]) (by simp [twoRowMat, hne.symm])
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hj0), ite_eq_right_iff.mpr (fun h ↦ absurd h hjk)]
      refine (Finset.sum_eq_single j ?_ (fun hj ↦ absurd (Finset.mem_univ j) hj)).trans
        (by simp [twoRowMat, hj0, hjk])
      intro t _ htj; by_cases ht0 : t = i₀
      · simp [twoRowMat, ht0, hj0, hjk]
      · by_cases htk : t = k <;> simp [twoRowMat, ht0, htk, hj0, hjk, htj]

private lemma twoRowMat_mul {n : ℕ} {i₀ k : Fin n} (hne : i₀ ≠ k) (a b c d a' b' c' d' : ℤ) :
    twoRowMat i₀ k a b c d * twoRowMat i₀ k a' b' c' d' =
      twoRowMat i₀ k (a * a' + b * c') (a * b' + b * d') (c * a' + d * c') (c * b' + d * d') := by
  ext i j; rw [twoRowMat_mul_left_apply hne]; simp only [twoRowMat, Matrix.of_apply]
  split_ifs <;> simp_all [hne.symm]

private lemma twoRowMat_one {n : ℕ} {i₀ k : Fin n} (hne : i₀ ≠ k) :
    twoRowMat i₀ k 1 0 0 1 = 1 := by
  ext i j; simp only [twoRowMat, Matrix.of_apply, Matrix.one_apply]
  split_ifs <;> simp_all [hne.symm]

private def twoRowGL {n : ℕ} {i₀ k : Fin n} (hne : i₀ ≠ k)
    (a b c d : ℤ) (hdet : a * d - b * c = 1) : GL (Fin n) ℤ where
  val := twoRowMat i₀ k a b c d; inv := twoRowMat i₀ k d (-b) (-c) a
  val_inv := by rw [twoRowMat_mul hne, ← twoRowMat_one hne]; congr 1 <;> linarith
  inv_val := by rw [twoRowMat_mul hne, ← twoRowMat_one hne]; congr 1 <;> linarith

private lemma twoRowGL_conj_col {n : ℕ} {i₀ k : Fin n} (hne : i₀ ≠ k)
    {j₀ : Fin n} (hj0 : j₀ ≠ i₀) (hjk : j₀ ≠ k)
    (a b c d : ℤ) (hdet : a * d - b * c = 1) (A : Matrix (Fin n) (Fin n) ℤ) (i : Fin n) :
    ((twoRowGL hne a b c d hdet : Matrix (Fin n) (Fin n) ℤ) * A *
      (↑(twoRowGL hne a b c d hdet)⁻¹ : Matrix (Fin n) (Fin n) ℤ)) i j₀ =
      if i = i₀ then a * A i₀ j₀ + b * A k j₀
      else if i = k then c * A i₀ j₀ + d * A k j₀ else A i j₀ := by
  change (twoRowMat i₀ k a b c d * A * twoRowMat i₀ k d (-b) (-c) a) i j₀ = _
  rw [mul_twoRowMat_apply hne]; simp only [hj0, hjk, ↓reduceIte]
  exact twoRowMat_mul_left_apply hne a b c d A i j₀

private lemma exists_elim_entry_typeH {n : ℕ} (hn : 3 ≤ n) (A : Matrix (Fin n) (Fin n) ℤ)
    (k : Fin n) (hk : 2 ≤ k.val) :
    ∃ B : Matrix (Fin n) (Fin n) ℤ,
      IsIntegrallyConjugate A B ∧
      B ⟨0, by omega⟩ ⟨0, by omega⟩ = A ⟨0, by omega⟩ ⟨0, by omega⟩ ∧ B k ⟨0, by omega⟩ = 0 ∧
      ∀ i : Fin n, i.val ≠ 1 → i ≠ k → B i ⟨0, by omega⟩ = A i ⟨0, by omega⟩ := by
  let i₀ : Fin n := ⟨0, by omega⟩; let i₁ : Fin n := ⟨1, by omega⟩
  have hne : i₁ ≠ k := fun h ↦ by have : (1 : ℕ) = k.val := congrArg Fin.val h; omega
  have hi01 : i₀ ≠ i₁ := fun h ↦ by have : (0 : ℕ) = 1 := congrArg Fin.val h; omega
  have hi0k : i₀ ≠ k := fun h ↦ by have : (0 : ℕ) = k.val := congrArg Fin.val h; omega
  have hmk : ∀ (X : GL (Fin n) ℤ) {a b c d : ℤ} {hdet : a * d - b * c = 1}
      (hX : X = twoRowGL hne a b c d hdet) (hzero : c * A i₁ i₀ + d * A k i₀ = 0),
      ∃ B : Matrix (Fin n) (Fin n) ℤ, IsIntegrallyConjugate A B ∧
        B i₀ i₀ = A i₀ i₀ ∧ B k i₀ = 0 ∧ ∀ i : Fin n, i.val ≠ 1 → i ≠ k → B i i₀ = A i i₀ := by
    intro X a b c d hdet hX hzero; subst hX
    let B := (twoRowGL hne a b c d hdet : Matrix (Fin n) (Fin n) ℤ) * A *
      (↑(twoRowGL hne a b c d hdet)⁻¹ : Matrix (Fin n) (Fin n) ℤ)
    refine ⟨B, (isIntegrallyConjugate_def A B).mpr ⟨twoRowGL hne a b c d hdet, rfl⟩, ?_, ?_, ?_⟩
    · simp only [B, twoRowGL_conj_col hne hi01 hi0k, hi01, hi0k, ↓reduceIte]
    · simp only [B, twoRowGL_conj_col hne hi01 hi0k, hne.symm, ↓reduceIte, hzero]
    · intro i hi1 hik; have hine : i ≠ i₁ := fun h ↦ hi1 (congrArg Fin.val h)
      simp only [B, twoRowGL_conj_col hne hi01 hi0k, hine, hik, ↓reduceIte]
  by_cases hA1 : A i₁ i₀ = 0
  · exact hmk (twoRowGL hne 0 1 (-1) 0 (by norm_num)) rfl (by simp [hA1])
  · let x := A i₁ i₀; let y := A k i₀; let g : ℤ := (Int.gcd x y : ℤ)
    have hg_pos : 0 < g := Int.natCast_pos.mpr
      (Nat.pos_of_ne_zero fun h ↦ hA1 (Int.natAbs_eq_zero.mp (Nat.gcd_eq_zero_iff.mp h).1))
    let s := Int.gcdA x y; let t := Int.gcdB x y; let x' := x / g; let y' := y / g
    have hx' : g * x' = x := Int.mul_ediv_cancel' (Int.gcd_dvd_left x y)
    have hy' : g * y' = y := Int.mul_ediv_cancel' (Int.gcd_dvd_right x y)
    have hdet : s * x' - t * (-y') = 1 := Int.eq_of_mul_eq_mul_left hg_pos.ne' (by
      calc g * (s * x' - t * (-y')) = (g * x') * s + (g * y') * t := by ring
        _ = x * s + y * t := by rw [hx', hy']
        _ = g * 1 := by rw [← Int.gcd_eq_gcd_ab x y, mul_one])
    exact hmk (twoRowGL hne s t (-y') x' hdet) rfl (by
      change (-y') * x + x' * y = 0; rw [← hx', ← hy']; ring)

private lemma prop_3_2_aux {n : ℕ} (hn : 3 ≤ n) :
    ∀ (m : ℕ) (A : Matrix (Fin n) (Fin n) ℤ),
      ∃ B : Matrix (Fin n) (Fin n) ℤ, IsIntegrallyConjugate A B ∧
        B ⟨0, by omega⟩ ⟨0, by omega⟩ = A ⟨0, by omega⟩ ⟨0, by omega⟩ ∧
        ∀ i : Fin n, 2 ≤ i.val → i.val < m → B i ⟨0, by omega⟩ = 0
  | 0, A => ⟨A, isIntegrallyConjugate_refl A, rfl, fun _ _ hi ↦ by omega⟩
  | m + 1, A => by
    obtain ⟨B₁, hAB₁, h00, hzero⟩ := prop_3_2_aux hn m A
    by_cases hm : 2 ≤ m ∧ m < n
    · obtain ⟨B₂, hB₁₂, h00', hk0, hother⟩ := exists_elim_entry_typeH hn B₁ ⟨m, hm.2⟩ hm.1
      refine ⟨B₂, isIntegrallyConjugate_trans hAB₁ hB₁₂, h00'.trans h00, fun i hi2 him ↦ ?_⟩
      by_cases him_eq : i.val = m
      · rw [show i = ⟨m, hm.2⟩ from Fin.ext him_eq]; exact hk0
      · rw [hother i (by omega) (fun h ↦ him_eq (congrArg Fin.val h))]; exact hzero i hi2 (by omega)
    · exact ⟨B₁, hAB₁, h00, fun i hi2 him ↦ hzero i hi2 (by omega)⟩

/-- **Proposition 3.2**: Every $n \times n$ integer matrix $A$ with $n \ge 3$
is integrally conjugate to a type $\mathcal{H}$ matrix $B$ having the same top-left entry
$b_{11} = a_{11}$. -/
theorem prop_3_2_exists_conj_typeH {n : ℕ} (hn : 3 ≤ n) (A : Matrix (Fin n) (Fin n) ℤ) :
    ∃ B : Matrix (Fin n) (Fin n) ℤ,
      IsIntegrallyConjugate A B ∧ IsTypeH B ∧
      B ⟨0, by omega⟩ ⟨0, by omega⟩ = A ⟨0, by omega⟩ ⟨0, by omega⟩ := by
  obtain ⟨B, hAB, h00, hzero⟩ := prop_3_2_aux hn n A
  refine ⟨B, hAB, (isTypeH_def B).mpr ⟨hn, fun i j hi2 hj0 ↦ ?_⟩, h00⟩
  rw [show j = ⟨0, by omega⟩ from Fin.ext hj0]; exact hzero i hi2 i.isLt

end TypeH

/-! ### Lemma 3.4: Vector GCD linear combination -/

section VectorGcdLinearComb

private lemma vecGcd_linear_comb_coprime {n : ℕ} {v₁ : Fin n → ℤ} (hv₁ : v₁ ≠ 0)
    (v₂ v₃ : Fin n → ℤ)
    (hcop : Nat.gcd (Matrix.vecGcd v₁) (Nat.gcd (Matrix.vecGcd v₂) (Matrix.vecGcd v₃)) = 1) :
    ∃ k : ℤ, Nat.gcd (Matrix.vecGcd v₁) (Matrix.vecGcd (v₃ + k • v₂)) = 1 := by
  classical
  let g₁ := Matrix.vecGcd v₁; have hg₁_ne : g₁ ≠ 0 := mt Matrix.vecGcd_eq_zero_iff.mp hv₁
  let P₃ : Finset ℕ :=
    g₁.primeFactors.filter fun p ↦ ¬ p ∣ Matrix.vecGcd v₃ ∧ ¬ p ∣ Matrix.vecGcd v₂
  let kNat : ℕ := ∏ p ∈ P₃, p; let k : ℤ := (kNat : ℤ); refine ⟨k, ?_⟩
  by_contra hne1; obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne1
  have hpg₁ : p ∣ g₁ := hpdvd.trans (Nat.gcd_dvd_left _ _)
  have hpv3k : p ∣ Matrix.vecGcd (v₃ + k • v₂) := hpdvd.trans (Nat.gcd_dvd_right _ _)
  have hpP : p ∈ g₁.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpg₁, hg₁_ne⟩
  have hp_dvd_v3k : ∀ i : Fin n, (p : ℤ) ∣ v₃ i + k * v₂ i := fun i ↦ by
    simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using
      (Int.natCast_dvd_natCast.mpr hpv3k).trans (Matrix.intCast_vecGcd_dvd (v₃ + k • v₂) i)
  have hp_v2_of_v3 : p ∣ Matrix.vecGcd v₃ → p ∣ Matrix.vecGcd v₂ := fun hpv3 ↦ by
    have hp_not_dvd_kNat : ¬ p ∣ kNat := fun hpk ↦ by
      dsimp [kNat] at hpk; rw [← P₃.prod_toList] at hpk
      obtain ⟨q, hqL, hpq⟩ := hp.prime.dvd_prod_iff.mp hpk
      have hqP₃ : q ∈ P₃ := Finset.mem_toList.mp hqL
      have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hqP₃).1
      exact (Finset.mem_filter.mp hqP₃).2.1 ((Nat.prime_dvd_prime_iff_eq hp hq_prime).mp hpq ▸ hpv3)
    refine Int.natCast_dvd_natCast.mp (Matrix.intCast_dvd_vecGcd_iff.mpr fun i ↦ ?_)
    have hp_v3i : (p : ℤ) ∣ v₃ i :=
      (Int.natCast_dvd_natCast.mpr hpv3).trans (Matrix.intCast_vecGcd_dvd v₃ i)
    have hp_kv2i : p ∣ (k * v₂ i).natAbs :=
      Int.natCast_dvd.mp ((Int.dvd_add_right hp_v3i).mp (hp_dvd_v3k i))
    rw [Int.natAbs_mul, Int.natAbs_natCast] at hp_kv2i
    exact Int.natCast_dvd.mpr ((hp.dvd_mul.mp hp_kv2i).resolve_left hp_not_dvd_kNat)
  have hpv3 : p ∣ Matrix.vecGcd v₃ := by
    by_cases h3 : p ∣ Matrix.vecGcd v₃
    · exact h3
    · have hp_not_v2 : ¬ p ∣ Matrix.vecGcd v₂ := fun h2 ↦ h3 (Int.natCast_dvd_natCast.mp
        (Matrix.intCast_dvd_vecGcd_iff.mpr fun i ↦ (Int.dvd_add_left (dvd_mul_of_dvd_right
          ((Int.natCast_dvd_natCast.mpr h2).trans (Matrix.intCast_vecGcd_dvd v₂ i)) k)).mp
          (hp_dvd_v3k i)))
      have hpk : (p : ℤ) ∣ k := Int.natCast_dvd_natCast.mpr
        (Finset.dvd_prod_of_mem (fun q ↦ q) (Finset.mem_filter.mpr ⟨hpP, h3, hp_not_v2⟩))
      exact Int.natCast_dvd_natCast.mp (Matrix.intCast_dvd_vecGcd_iff.mpr fun i ↦
        (Int.dvd_add_left (dvd_mul_of_dvd_left hpk (v₂ i))).mp (hp_dvd_v3k i))
  exact hp.not_dvd_one (hcop ▸ Nat.dvd_gcd hpg₁ (Nat.dvd_gcd (hp_v2_of_v3 hpv3) hpv3))

/-- **Lemma 3.4**: For any $n \ge 1$, any nonzero vector $v_1 \in \mathbb{Z}^n$,
and any $v_2, v_3 \in \mathbb{Z}^n$, there exists $k \in \mathbb{Z}$ such that
$\gcd(v_1, v_3 + k v_2) = \gcd(v_1, v_2, v_3)$. -/
theorem lemma_3_4_exists_gcd_linear_comb {n : ℕ} (_hn : 1 ≤ n)
    {v₁ : Fin n → ℤ} (hv₁ : v₁ ≠ 0) (v₂ v₃ : Fin n → ℤ) :
    ∃ k : ℤ,
      Nat.gcd (Matrix.vecGcd v₁) (Matrix.vecGcd (v₃ + k • v₂)) =
        Nat.gcd (Matrix.vecGcd v₁) (Nat.gcd (Matrix.vecGcd v₂) (Matrix.vecGcd v₃)) := by
  let d : ℕ := Nat.gcd (Matrix.vecGcd v₁) (Nat.gcd (Matrix.vecGcd v₂) (Matrix.vecGcd v₃))
  have hd_dvd_1 : d ∣ Matrix.vecGcd v₁ := Nat.gcd_dvd_left _ _
  have hd_dvd_2 : d ∣ Matrix.vecGcd v₂ := (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left _ _)
  have hd_dvd_3 : d ∣ Matrix.vecGcd v₃ := (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right _ _)
  have hd_pos : 0 < d := Nat.pos_of_ne_zero fun hd0 ↦
    hv₁ (Matrix.vecGcd_eq_zero_iff.mp (zero_dvd_iff.mp (hd0 ▸ hd_dvd_1)))
  let divD : (Fin n → ℤ) → (Fin n → ℤ) := fun v i ↦ v i / (d : ℤ)
  have hdiv : ∀ v : Fin n → ℤ, d ∣ Matrix.vecGcd v →
      v = (d : ℤ) • divD v ∧ Matrix.vecGcd v = d * Matrix.vecGcd (divD v) := fun v hd ↦ by
    have hs : v = (d : ℤ) • divD v := funext fun i ↦ (Int.mul_ediv_cancel'
      ((Int.natCast_dvd_natCast.mpr hd).trans (Matrix.intCast_vecGcd_dvd v i))).symm
    exact ⟨hs, by conv_lhs => rw [hs, Matrix.vecGcd_smul, Int.natAbs_natCast]⟩
  obtain ⟨hv₁_smul, hg1⟩ := hdiv v₁ hd_dvd_1
  obtain ⟨hv₂_smul, hg2⟩ := hdiv v₂ hd_dvd_2
  obtain ⟨hv₃_smul, hg3⟩ := hdiv v₃ hd_dvd_3
  have hcop : Nat.gcd (Matrix.vecGcd (divD v₁))
      (Nat.gcd (Matrix.vecGcd (divD v₂)) (Matrix.vecGcd (divD v₃))) = 1 :=
    Nat.mul_left_cancel hd_pos (by
      calc d * Nat.gcd (Matrix.vecGcd (divD v₁))
            (Nat.gcd (Matrix.vecGcd (divD v₂)) (Matrix.vecGcd (divD v₃)))
          = Nat.gcd (d * Matrix.vecGcd (divD v₁)) (Nat.gcd (d * Matrix.vecGcd (divD v₂))
              (d * Matrix.vecGcd (divD v₃))) := by simp only [Nat.gcd_mul_left]
        _ = d * 1 := by rw [← hg1, ← hg2, ← hg3, mul_one])
  obtain ⟨k, hk⟩ := vecGcd_linear_comb_coprime (fun h0 ↦ hv₁ (by rw [hv₁_smul, h0, smul_zero]))
    (divD v₂) (divD v₃) hcop
  refine ⟨k, ?_⟩
  have hgcomb : Matrix.vecGcd (v₃ + k • v₂) = d * Matrix.vecGcd (divD v₃ + k • divD v₂) := by
    have hcomb : v₃ + k • v₂ = (d : ℤ) • (divD v₃ + k • divD v₂) := by
      conv_lhs => rw [hv₃_smul, hv₂_smul]
      rw [smul_add, smul_comm k (d : ℤ) (divD v₂)]
    rw [hcomb, Matrix.vecGcd_smul, Int.natAbs_natCast]
  change Nat.gcd (Matrix.vecGcd v₁) (Matrix.vecGcd (v₃ + k • v₂)) = d
  rw [hg1, hgcomb, Nat.gcd_mul_left, hk, mul_one]

/-- **Lemma 3.4 (scalar form)**: For integers $a_1, a_2, a_3$ with $a_1 \neq 0$, there exists
$k \in \mathbb{Z}$ such that $\gcd(a_1, a_3 + k a_2) = \gcd(a_1, a_2, a_3)$. -/
theorem lemma_3_4_int {a₁ : ℤ} (ha₁ : a₁ ≠ 0) (a₂ a₃ : ℤ) :
    ∃ k : ℤ,
      Nat.gcd a₁.natAbs (a₃ + k * a₂).natAbs =
        Nat.gcd a₁.natAbs (Nat.gcd a₂.natAbs a₃.natAbs) := by
  have hvec : ∀ a : ℤ, Matrix.vecGcd (fun _ : Fin 1 ↦ a) = a.natAbs := fun a ↦ by
    rw [Matrix.vecGcd_def]; simp
  obtain ⟨k, hk⟩ := lemma_3_4_exists_gcd_linear_comb (le_refl 1)
    (show (fun _ : Fin 1 ↦ a₁) ≠ 0 from fun h ↦ ha₁ (congrFun h 0))
    (fun _ : Fin 1 ↦ a₂) (fun _ : Fin 1 ↦ a₃)
  refine ⟨k, ?_⟩
  have hcomb : Matrix.vecGcd ((fun _ : Fin 1 ↦ a₃) + k • fun _ : Fin 1 ↦ a₂) =
      (a₃ + k * a₂).natAbs := by
    change Matrix.vecGcd (fun _ : Fin 1 ↦ a₃ + k * a₂) = _; exact hvec _
  rw [← hvec a₁, ← hvec a₂, ← hvec a₃, ← hcomb]; exact hk

end VectorGcdLinearComb

/-! ### Proposition 3.5: Conjugating a type $\mathcal{H}_0$ matrix with $\gcd(A) = 1$ to
type $\mathcal{H}_n$ -/

section TypeHn

private def embedTailMat {m : ℕ} (W : Matrix (Fin m) (Fin m) ℤ) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ := Matrix.of fun i j ↦
  Fin.cases (Fin.cases 1 (fun _ ↦ 0) j) (fun i' ↦ Fin.cases 0 (fun j' ↦ W i' j') j) i

private lemma embedTailMat_mul {m : ℕ} (W₁ W₂ : Matrix (Fin m) (Fin m) ℤ) :
    embedTailMat W₁ * embedTailMat W₂ = embedTailMat (W₁ * W₂) := by
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_succ]
  refine Fin.cases ?_ ?_ i <;> refine Fin.cases ?_ ?_ j <;> simp [embedTailMat, Matrix.mul_apply]

private lemma embedTailMat_one {m : ℕ} : embedTailMat (1 : Matrix (Fin m) (Fin m) ℤ) = 1 := by
  ext i j; refine Fin.cases ?_ ?_ i <;> refine Fin.cases ?_ ?_ j <;>
    simp [embedTailMat, Matrix.one_apply, Fin.succ_ne_zero, Ne.symm (Fin.succ_ne_zero _)]

private def embedTailGL {m : ℕ} (W : GL (Fin m) ℤ) : GL (Fin (m + 1)) ℤ where
  val := embedTailMat (W : Matrix (Fin m) (Fin m) ℤ)
  inv := embedTailMat (↑W⁻¹ : Matrix (Fin m) (Fin m) ℤ)
  val_inv := by rw [embedTailMat_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
    embedTailMat_one]
  inv_val := by rw [embedTailMat_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
    embedTailMat_one]

private def permGL {m : ℕ} (σ : Equiv.Perm (Fin m)) : GL (Fin m) ℤ where
  val := σ.permMatrix ℤ; inv := σ⁻¹.permMatrix ℤ
  val_inv := by rw [← Matrix.permMatrix_mul, inv_mul_cancel, Matrix.permMatrix_one]
  inv_val := by rw [← Matrix.permMatrix_mul, mul_inv_cancel, Matrix.permMatrix_one]

private lemma exists_unit_entry_abs_one_of_entryGcd_eq_one {r c : ℕ}
    (M : Matrix (Fin r) (Fin c) ℤ) (hgcd : Matrix.entryGcd M = 1) :
    ∃ (U : GL (Fin r) ℤ) (V : GL (Fin c) ℤ) (i₀ : Fin r) (j₀ : Fin c),
      (((U : Matrix (Fin r) (Fin r) ℤ) * M * (V : Matrix (Fin c) (Fin c) ℤ)) i₀ j₀).natAbs =
        1 := by
  classical
  let P : ℕ → Prop := fun d ↦ 0 < d ∧
    ∃ (U : GL (Fin r) ℤ) (V : GL (Fin c) ℤ) (i : Fin r) (j : Fin c),
      (((U : Matrix (Fin r) (Fin r) ℤ) * M * (V : Matrix (Fin c) (Fin c) ℤ)) i j).natAbs = d
  have hEx : ∃ d, P d := by
    have hM0 : M ≠ 0 := mt Matrix.entryGcd_eq_zero_iff.mpr (by omega)
    have hne : ∃ p : Fin r × Fin c, M p.1 p.2 ≠ 0 := by
      by_contra h; push Not at h; exact hM0 (Matrix.ext fun i j ↦ h (i, j))
    rcases hne with ⟨⟨i, j⟩, hij⟩
    exact ⟨(M i j).natAbs, Int.natAbs_pos.mpr hij, 1, 1, i, j, by simp⟩
  let d := Nat.find hEx
  obtain ⟨hd_pos, U, V, i₀, j₀, hd_eq⟩ := Nat.find_spec hEx
  have hmin : ∀ (U' : GL (Fin r) ℤ) (V' : GL (Fin c) ℤ) (i : Fin r) (j : Fin c),
      (((U' : Matrix (Fin r) (Fin r) ℤ) * M * (V' : Matrix (Fin c) (Fin c) ℤ)) i j) ≠ 0 →
      d ≤ (((U' : Matrix (Fin r) (Fin r) ℤ) * M *
        (V' : Matrix (Fin c) (Fin c) ℤ)) i j).natAbs :=
    fun U' V' i j hne ↦ Nat.find_min' hEx ⟨Int.natAbs_pos.mpr hne, U', V', i, j, rfl⟩
  have hrow_div : ∀ (U₁ : GL (Fin r) ℤ) (V₁ : GL (Fin c) ℤ) (i : Fin r) (j₀' j : Fin c),
      let M₁ := (U₁ : Matrix (Fin r) (Fin r) ℤ) * M * (V₁ : Matrix (Fin c) (Fin c) ℤ)
      (M₁ i j₀').natAbs = d → M₁ i j₀' ∣ M₁ i j := by
    intro U₁ V₁ i j₀' j M₁ hM1
    by_cases hj : j = j₀'
    · subst hj; exact dvd_refl _
    · by_contra hndvd
      have hne0 : M₁ i j₀' ≠ 0 := fun h0 ↦ by rw [h0] at hM1; simp at hM1; omega
      let q : ℤ := M₁ i j / M₁ i j₀'
      let rem : ℤ := M₁ i j % M₁ i j₀'
      have hrem_ne : rem ≠ 0 := mt Int.dvd_of_emod_eq_zero hndvd
      have hrem_lt : rem.natAbs < d := by
        have hlt := Int.emod_lt_abs (M₁ i j) hne0
        have hnn := Int.emod_nonneg (M₁ i j) hne0
        have habs : |M₁ i j₀'| = (d : ℤ) := by rw [← Int.natCast_natAbs, hM1]
        have hrem_abs : (rem.natAbs : ℤ) = rem := Int.natAbs_of_nonneg hnn
        omega
      let E : GL (Fin c) ℤ := twoRowGL (Ne.symm hj) 1 (-q) 0 1 (by ring)
      have hmul : ((U₁ : Matrix (Fin r) (Fin r) ℤ) * M *
          ((V₁ * E : GL (Fin c) ℤ) : Matrix (Fin c) (Fin c) ℤ)) i j = rem := by
        rw [Units.val_mul, ← Matrix.mul_assoc]
        change (M₁ * twoRowMat j₀' j 1 (-q) 0 1) i j = rem
        rw [mul_twoRowMat_apply (Ne.symm hj)]
        simp only [hj, ↓reduceIte, mul_one]
        have heq := Int.mul_ediv_add_emod (M₁ i j) (M₁ i j₀')
        dsimp only [q, rem]; linarith
      have hle := hmin U₁ (V₁ * E) i j (hmul ▸ hrem_ne)
      rw [hmul] at hle; omega
  have hcol_div : ∀ (U₁ : GL (Fin r) ℤ) (V₁ : GL (Fin c) ℤ) (i₀' i : Fin r) (j : Fin c),
      let M₁ := (U₁ : Matrix (Fin r) (Fin r) ℤ) * M * (V₁ : Matrix (Fin c) (Fin c) ℤ)
      (M₁ i₀' j).natAbs = d → M₁ i₀' j ∣ M₁ i j := by
    intro U₁ V₁ i₀' i j M₁ hM1
    by_cases hi : i = i₀'
    · subst hi; exact dvd_refl _
    · by_contra hndvd
      have hne0 : M₁ i₀' j ≠ 0 := fun h0 ↦ by rw [h0] at hM1; simp at hM1; omega
      let q : ℤ := M₁ i j / M₁ i₀' j
      let rem : ℤ := M₁ i j % M₁ i₀' j
      have hrem_ne : rem ≠ 0 := mt Int.dvd_of_emod_eq_zero hndvd
      have hrem_lt : rem.natAbs < d := by
        have hlt := Int.emod_lt_abs (M₁ i j) hne0
        have hnn := Int.emod_nonneg (M₁ i j) hne0
        have habs : |M₁ i₀' j| = (d : ℤ) := by rw [← Int.natCast_natAbs, hM1]
        have hrem_abs : (rem.natAbs : ℤ) = rem := Int.natAbs_of_nonneg hnn
        omega
      let E : GL (Fin r) ℤ := twoRowGL (Ne.symm hi) 1 0 (-q) 1 (by ring)
      have hmul : (((E * U₁ : GL (Fin r) ℤ) : Matrix (Fin r) (Fin r) ℤ) * M *
          (V₁ : Matrix (Fin c) (Fin c) ℤ)) i j = rem := by
        rw [Units.val_mul, Matrix.mul_assoc, Matrix.mul_assoc,
          ← Matrix.mul_assoc (U₁ : Matrix (Fin r) (Fin r) ℤ) M (V₁ : Matrix (Fin c) (Fin c) ℤ)]
        change (twoRowMat i₀' i 1 0 (-q) 1 * M₁) i j = rem
        rw [twoRowMat_mul_left_apply (Ne.symm hi)]
        simp only [hi, ↓reduceIte, one_mul]
        have heq := Int.mul_ediv_add_emod (M₁ i j) (M₁ i₀' j)
        dsimp only [q, rem]; linarith
      have hle := hmin (E * U₁) V₁ i j (hmul ▸ hrem_ne)
      rw [hmul] at hle; omega
  let M' : Matrix (Fin r) (Fin c) ℤ :=
    (U : Matrix (Fin r) (Fin r) ℤ) * M * (V : Matrix (Fin c) (Fin c) ℤ)
  have hall_dvd : ∀ (i : Fin r) (j : Fin c), M' i₀ j₀ ∣ M' i j := fun i j ↦ by
    by_cases hi : i = i₀
    · rw [hi]; exact hrow_div U V i₀ j₀ j hd_eq
    · obtain ⟨k, hk⟩ := hcol_div U V i₀ i j₀ hd_eq
      let E₁ : GL (Fin r) ℤ := twoRowGL (Ne.symm hi) 1 0 (-(k - 1)) 1 (by ring)
      let M₁ : Matrix (Fin r) (Fin c) ℤ :=
        ((E₁ * U : GL (Fin r) ℤ) : Matrix (Fin r) (Fin r) ℤ) * M *
          (V : Matrix (Fin c) (Fin c) ℤ)
      have hM₁_eq : ∀ s : Fin c, M₁ i s = -(k - 1) * M' i₀ s + M' i s := fun s ↦ by
        dsimp only [M₁, M']
        rw [Units.val_mul, Matrix.mul_assoc, Matrix.mul_assoc,
          ← Matrix.mul_assoc (U : Matrix (Fin r) (Fin r) ℤ) M (V : Matrix (Fin c) (Fin c) ℤ)]
        change (twoRowMat i₀ i 1 0 (-(k - 1)) 1 *
          ((U : Matrix (Fin r) (Fin r) ℤ) * M * (V : Matrix (Fin c) (Fin c) ℤ))) i s = _
        rw [twoRowMat_mul_left_apply (Ne.symm hi)]
        simp only [hi, ↓reduceIte, one_mul]
      have hM₁_j0 : M₁ i j₀ = M' i₀ j₀ := by
        rw [hM₁_eq j₀]
        change -(k - 1) * M' i₀ j₀ +
          ((U : Matrix (Fin r) (Fin r) ℤ) * M * (V : Matrix (Fin c) (Fin c) ℤ)) i j₀ = _
        rw [hk]; dsimp only [M']; ring
      have hM₁_j0_nat : (M₁ i j₀).natAbs = d := by rw [hM₁_j0]; exact hd_eq
      have hdvd₁ : M₁ i j₀ ∣ M₁ i j := hrow_div (E₁ * U) V i j₀ j hM₁_j0_nat
      rw [hM₁_j0, hM₁_eq j] at hdvd₁
      exact (dvd_add_right (dvd_mul_of_dvd_right (hrow_div U V i₀ j₀ j hd_eq) _)).mp hdvd₁
  have hd_dvd : d ∣ 1 := by
    have hM'gcd : Matrix.entryGcd M' = 1 := by
      dsimp only [M']; rw [Matrix.entryGcd_unit_mul_unit, hgcd]
    rw [← hM'gcd]
    refine Int.ofNat_dvd.mp (Matrix.intCast_dvd_entryGcd_iff.mpr fun i j ↦ ?_)
    have h1 : (d : ℤ) ∣ M' i₀ j₀ := by
      rw [show d = (M' i₀ j₀).natAbs from hd_eq.symm]
      exact Int.natAbs_dvd.mpr dvd_rfl
    exact h1.trans (hall_dvd i j)
  have hd1 : d = 1 := Nat.dvd_one.mp hd_dvd
  exact ⟨U, V, i₀, j₀, hd_eq.trans hd1⟩

private lemma prop_3_5_case1 {m : ℕ} (hm : 2 ≤ m) (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ)
    (hcol0 : ∀ i : Fin (m + 1), A i 0 = 0) (hgcd : entryGcd A = 1) :
    ∃ B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ, IsIntegrallyConjugate A B ∧ IsTypeHn B := by
  have hn : 3 ≤ m + 1 := by omega
  let M : Matrix (Fin (m + 1)) (Fin m) ℤ := Matrix.of fun i j ↦ A i j.succ
  have hMgcd : Matrix.entryGcd M = 1 := (Nat.dvd_antisymm
    (Matrix.dvd_entryGcd_iff.mpr fun i j ↦
      Fin.cases (by simp [hcol0 i]) (fun j' ↦ Matrix.entryGcd_dvd_natAbs M i j') j)
    (Matrix.dvd_entryGcd_iff.mpr fun i (j : Fin m) ↦ Matrix.entryGcd_dvd_natAbs A i j.succ)).trans
    hgcd
  obtain ⟨U, V, i₀, j₀, hUV_one⟩ := exists_unit_entry_abs_one_of_entryGcd_eq_one M hMgcd
  let lastM : Fin m := ⟨m - 1, by omega⟩
  let D : GL (Fin m) ℤ := permGL (Equiv.swap j₀ lastM)
  let W : GL (Fin m) ℤ := V * D; let T : GL (Fin (m + 1)) ℤ := embedTailGL W
  let B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ :=
    (↑T⁻¹ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ) * A * (T : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ)
  have hB0 : ∀ i : Fin (m + 1), B i 0 = 0 := fun i ↦ by
    have hAT0 : ∀ t : Fin (m + 1), (A * (T : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ)) t 0 = 0 :=
      fun t ↦ by rw [Matrix.mul_apply, Fin.sum_univ_succ]; simp [T, embedTailGL, embedTailMat,
        hcol0 t]
    simp only [B, Matrix.mul_assoc, Matrix.mul_apply]
    exact Finset.sum_eq_zero fun t _ ↦ by
      change (↑T⁻¹ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ) i t *
        (A * (T : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ)) t 0 = 0
      rw [hAT0 t, mul_zero]
  refine ⟨B, (isIntegrallyConjugate_def A B).mpr ⟨T⁻¹, by simp [B]⟩,
    (isTypeHn_iff hn B).mpr ⟨(isTypeH0_def B).mpr ⟨(isTypeH_def B).mpr
      ⟨hn, fun i j _ hj0 ↦ by rw [show j = 0 from Fin.ext hj0]; exact hB0 i⟩,
      fun i j hi0 hj0 ↦ by
        rw [show i = 0 from Fin.ext hi0, show j = 0 from Fin.ext hj0]; exact hB0 0⟩, ?_⟩⟩
  rw [typeHnGcd_def hn B, show B ⟨1, by omega⟩ ⟨0, by omega⟩ = 0 from hB0 ⟨1, by omega⟩,
    Int.natAbs_zero, Nat.gcd_zero_left]
  let colAT : Fin (m + 1) → ℤ :=
    fun i ↦ (A * (T : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ)) i lastM.succ
  let colMV : Fin (m + 1) → ℤ :=
    fun i ↦ (M * (V : Matrix (Fin m) (Fin m) ℤ)) i j₀
  have hcol_eq : colAT = colMV := by
    ext i
    have hcol_M : colAT i = (M * (W : Matrix (Fin m) (Fin m) ℤ)) i lastM := by
      dsimp only [colAT]
      rw [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.mul_apply]; simp [T, embedTailGL,
        embedTailMat, M]
    rw [hcol_M]
    rw [show (W : Matrix (Fin m) (Fin m) ℤ) =
        (V : Matrix (Fin m) (Fin m) ℤ) * ((Equiv.swap j₀ lastM).permMatrix ℤ) from
      Units.val_mul V D, ← Matrix.mul_assoc]
    change Matrix.vecMul ((M * (V : Matrix (Fin m) (Fin m) ℤ)) i)
      ((Equiv.swap j₀ lastM).permMatrix ℤ) lastM = colMV i
    rw [Matrix.vecMul_permMatrix, Function.comp_apply, Equiv.symm_swap, Equiv.swap_apply_right]
  have hB_last : (fun i : Fin (m + 1) ↦ B i ⟨m + 1 - 1, by omega⟩) =
      Matrix.mulVec (↑T⁻¹ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ) colAT := by
    ext i; rw [show (⟨m + 1 - 1, by omega⟩ : Fin (m + 1)) = lastM.succ from
      Fin.ext (by simp [lastM]; omega)]
    simp only [B, Matrix.mul_assoc, Matrix.mul_apply, colAT, Matrix.mulVec, dotProduct]
  have hUcol : Matrix.vecGcd (Matrix.mulVec (U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ) colMV) =
      1 := by
    refine Nat.dvd_one.mp ?_
    have hd := Matrix.vecGcd_dvd_natAbs
      (Matrix.mulVec (U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ) colMV) i₀
    have heq : Matrix.mulVec (U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ) colMV i₀ =
        ((U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ) * M * (V : Matrix (Fin m) (Fin m) ℤ)) i₀
          j₀ := by
      rw [Matrix.mul_assoc]; rfl
    rwa [heq, hUV_one] at hd
  rwa [hB_last, Matrix.vecGcd_unit_mulVec, hcol_eq,
    ← Matrix.vecGcd_unit_mulVec U colMV]

private lemma exists_col_comb_seq {n : ℕ} (hn : 3 ≤ n) (A : Matrix (Fin n) (Fin n) ℤ)
    (hv₁ : (fun i : Fin n ↦ A i ⟨0, by omega⟩) ≠ 0) :
    ∀ m : ℕ, 1 ≤ m →
      ∃ (k : ℕ → ℤ) (w : ℕ → Fin n → ℤ),
        w 1 = (fun i : Fin n ↦ A i ⟨1, by omega⟩) ∧
        (∀ j, 1 ≤ j → j < m → ∀ hj : j + 1 < n,
          w (j + 1) = (fun i : Fin n ↦ A i ⟨j + 1, hj⟩) + k (j + 1) • w j) ∧
        (∀ j, 1 ≤ j → j ≤ m → ∀ hj : j < n,
          Nat.gcd (Matrix.vecGcd (fun i ↦ A i ⟨0, by omega⟩)) (Matrix.vecGcd (w j)) =
            (Finset.Iic (⟨j, hj⟩ : Fin n)).gcd fun r : Fin n ↦ Matrix.vecGcd (fun i ↦ A i r))
  | 0, hm => by omega
  | 1, _ => by
    refine ⟨fun _ ↦ 0, fun _ i ↦ A i ⟨1, by omega⟩, rfl, fun j hj1 hjm ↦ by omega, ?_⟩
    intro j hj1 hjm hj; obtain rfl : j = 1 := by omega
    refine Nat.dvd_antisymm (Finset.dvd_gcd_iff.mpr fun r hr ↦ by
      have hrle : r.val ≤ 1 := by simpa [Fin.le_def] using Finset.mem_Iic.mp hr
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hrle with hr0 | hr1
      · exact (Fin.ext hr0 : r = ⟨0, by omega⟩) ▸ Nat.gcd_dvd_left _ _
      · exact (Fin.ext hr1 : r = ⟨1, by omega⟩) ▸ Nat.gcd_dvd_right _ _)
      (Nat.dvd_gcd (Finset.gcd_dvd (Finset.mem_Iic.mpr (Fin.mk_le_mk.mpr (by omega))))
        (Finset.gcd_dvd (Finset.mem_Iic.mpr (le_refl _))))
  | m + 2, _ => by
    obtain ⟨k, w, hw1, hstep, hgcd⟩ := exists_col_comb_seq hn A hv₁ (m + 1) (by omega)
    by_cases hm2 : m + 2 < n
    · obtain ⟨k₀, hk₀⟩ := lemma_3_4_exists_gcd_linear_comb (by omega : 1 ≤ n) hv₁
        (w (m + 1)) (fun i ↦ A i ⟨m + 2, hm2⟩)
      let k' : ℕ → ℤ := Function.update k (m + 2) k₀
      let w' : ℕ → Fin n → ℤ :=
        Function.update w (m + 2) ((fun i ↦ A i ⟨m + 2, hm2⟩) + k₀ • w (m + 1))
      refine ⟨k', w', by simp [w', hw1], ?_, ?_⟩
      · intro j hj1 hjm hj; by_cases hj_eq : j = m + 1
        · subst hj_eq; simp [w', k']
        · change Function.update w (m + 2) _ (j + 1) = (fun i ↦ A i ⟨j + 1, hj⟩) +
            Function.update k (m + 2) k₀ (j + 1) • Function.update w (m + 2) _ j
          rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            Function.update_of_ne (by omega)]
          exact hstep j hj1 (by omega) hj
      · intro j hj1 hjm hj; by_cases hj_eq : j = m + 2
        · subst hj_eq
          have hIic : (Finset.Iic (⟨m + 2, hm2⟩ : Fin n)).gcd
              (fun r : Fin n ↦ Matrix.vecGcd (fun i ↦ A i r)) =
              Nat.gcd ((Finset.Iic (⟨m + 1, by omega⟩ : Fin n)).gcd
                (fun r : Fin n ↦ Matrix.vecGcd (fun i ↦ A i r)))
                (Matrix.vecGcd (fun i ↦ A i ⟨m + 2, hm2⟩)) := Nat.dvd_antisymm
            (Nat.dvd_gcd (Finset.dvd_gcd_iff.mpr fun r hr ↦ Finset.gcd_dvd (Finset.mem_Iic.mpr
              (le_trans (Finset.mem_Iic.mp hr) (Fin.mk_le_mk.mpr (by omega)))))
              (Finset.gcd_dvd (Finset.mem_Iic.mpr (le_refl _))))
            (Finset.dvd_gcd_iff.mpr fun r hr ↦ by
              have hrle : r.val ≤ m + 2 := by simpa [Fin.le_def] using Finset.mem_Iic.mp hr
              by_cases hrm : r.val = m + 2
              · exact (Fin.ext hrm : r = ⟨m + 2, hm2⟩) ▸ Nat.gcd_dvd_right _ _
              · exact (Nat.gcd_dvd_left _ _).trans
                  (Finset.gcd_dvd (Finset.mem_Iic.mpr (Fin.mk_le_mk.mpr (by omega)))))
          rw [hIic, ← hgcd (m + 1) (by omega) (le_refl _) (by omega), Nat.gcd_assoc, ← hk₀]
          simp [w']
        · simpa [w', hj_eq] using hgcd j hj1 (by omega) hj
    · exact ⟨k, w, hw1, fun j hj1 hjm hj ↦ hstep j hj1 (by omega) hj,
        fun j hj1 hjm hj ↦ hgcd j hj1 (by omega) hj⟩

private def upperTailMat {n : ℕ} (k : ℕ → ℤ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j ↦
    if i.val = 0 then (if j.val = 0 then 1 else 0)
    else if i.val ≤ j.val then ∏ l ∈ Finset.Ioc i.val j.val, k l else 0

private lemma upperTailMat_isUpperTriangular {n : ℕ} (k : ℕ → ℤ) :
    (upperTailMat (n := n) k).IsUpperTriangular := fun i j hij ↦ by
  have hij_val : j.val < i.val := hij
  simp only [upperTailMat, Matrix.of_apply, show i.val ≠ 0 by omega,
    show ¬ i.val ≤ j.val by omega, ↓reduceIte]

private lemma upperTailMat_diag {n : ℕ} (k : ℕ → ℤ) (i : Fin n) : upperTailMat k i i = 1 := by
  simp only [upperTailMat, Matrix.of_apply]
  split_ifs with hi0 hii <;> [rfl; simp; exact absurd (le_refl i.val) hii]

private lemma upperTailMat_col_succ {n : ℕ} (k : ℕ → ℤ) {j : ℕ} (hj1 : 1 ≤ j) (hj : j + 1 < n)
    (t : Fin n) :
    upperTailMat k t ⟨j + 1, hj⟩ =
      (if t.val = j + 1 then 1 else 0) + k (j + 1) * upperTailMat k t ⟨j, by omega⟩ := by
  simp only [upperTailMat, Matrix.of_apply]
  by_cases ht0 : t.val = 0
  · simp [ht0, show j ≠ 0 by omega]
  · simp only [ht0, ↓reduceIte]
    by_cases ht_lt : t.val ≤ j
    · simp [show t.val ≤ j + 1 by omega, show t.val ≠ j + 1 by omega, ht_lt,
        Finset.prod_Ioc_succ_top ht_lt, mul_comm]
    · by_cases ht_eq : t.val = j + 1
      · simp [ht_eq]
      · simp [show ¬ t.val ≤ j + 1 by omega, ht_eq, ht_lt]

private lemma prop_3_5_case2 {n : ℕ} (hn : 3 ≤ n) (A : Matrix (Fin n) (Fin n) ℤ) (hA : IsTypeH0 A)
    (hgcd : entryGcd A = 1) (hv₁ : (fun i : Fin n ↦ A i ⟨0, by omega⟩) ≠ 0) :
    ∃ B : Matrix (Fin n) (Fin n) ℤ, IsIntegrallyConjugate A B ∧ IsTypeHn B := by
  have hn1lt : n - 1 < n := by omega
  let i0 : Fin n := ⟨0, by omega⟩; let i1 : Fin n := ⟨1, by omega⟩
  let ilast : Fin n := ⟨n - 1, hn1lt⟩
  have hA00 : A i0 i0 = 0 := ((isTypeH0_def A).mp hA).2 i0 i0 rfl rfl
  have hAi0 : ∀ i : Fin n, 2 ≤ i.val → A i i0 = 0 := fun i hi2 ↦
    ((isTypeH_def A).mp ((isTypeH0_def A).mp hA).1).2 i i0 hi2 rfl
  obtain ⟨k, w, hw1, hstep, hgcd_w⟩ := exists_col_comb_seq hn A hv₁ (n - 1) (by omega)
  let Tmat : Matrix (Fin n) (Fin n) ℤ := upperTailMat k
  let T : GL (Fin n) ℤ := Matrix.GeneralLinearGroup.mk'' Tmat (by
    rw [Matrix.det_of_isUpperTriangular (upperTailMat_isUpperTriangular k),
      Finset.prod_eq_one fun i _ ↦ upperTailMat_diag k i]
    exact isUnit_one)
  have hAT_col : ∀ j : ℕ, 1 ≤ j → ∀ hj : j < n,
      (fun i : Fin n ↦ (A * Tmat) i ⟨j, hj⟩) = w j := by
    intro j hj1; induction j with
    | zero => omega
    | succ j ih =>
      intro hj; by_cases hj0 : j = 0
      · subst hj0; rw [hw1]; ext i; rw [Matrix.mul_apply]
        refine (Finset.sum_eq_single i1 ?_ (fun h ↦ absurd (Finset.mem_univ _) h)).trans
          (by rw [show Tmat i1 ⟨0 + 1, hj⟩ = 1 from upperTailMat_diag k i1, mul_one])
        intro t _ hne; have htval : t.val ≠ 1 := fun h ↦ hne (Fin.ext h)
        have hT0 : Tmat t ⟨1, hj⟩ = 0 := by
          simp only [Tmat, upperTailMat, Matrix.of_apply]
          by_cases ht0 : t.val = 0
          · simp [ht0]
          · simp [ht0, show ¬ t.val ≤ 1 by omega]
        rw [hT0, mul_zero]
      · have hj1' : 1 ≤ j := by omega
        have hjn' : j < n := by omega
        rw [hstep j hj1' (by omega) hj]; ext i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mul_apply]
        have hsplit : (∑ t : Fin n, A i t * Tmat t ⟨j + 1, hj⟩) =
            (∑ t : Fin n, A i t * if t.val = j + 1 then (1 : ℤ) else 0) +
            (∑ t : Fin n, A i t * (k (j + 1) * Tmat t ⟨j, hjn'⟩)) := by
          rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun t _ ↦ ?_
          change A i t * upperTailMat k t ⟨j + 1, hj⟩ = _
          rw [upperTailMat_col_succ k hj1' hj t, mul_add]
        have h1 : (∑ t : Fin n, A i t * if t.val = j + 1 then (1 : ℤ) else 0) =
            A i ⟨j + 1, hj⟩ := (Finset.sum_eq_single ⟨j + 1, hj⟩
          (fun t _ hne ↦ by simp [show t.val ≠ j + 1 from fun h ↦ hne (Fin.ext h)])
          (fun h ↦ absurd (Finset.mem_univ _) h)).trans (by simp)
        have h2 : (∑ t : Fin n, A i t * (k (j + 1) * Tmat t ⟨j, hjn'⟩)) = k (j + 1) * w j i := by
          rw [← ih hj1' hjn']; simp only [Matrix.mul_apply, Finset.mul_sum]
          exact Finset.sum_congr rfl fun t _ ↦ by ring
        rw [hsplit, h1, h2]
  have hTe0 : Matrix.mulVec Tmat (Pi.single i0 (1 : ℤ)) = Pi.single i0 (1 : ℤ) := by
    ext i; rw [Matrix.mulVec_single]; simp only [MulOpposite.op_one, one_smul, Matrix.col_apply,
      Tmat, upperTailMat, Matrix.of_apply]
    by_cases hi0 : i.val = 0
    · rw [show i = i0 from Fin.ext hi0]; simp [i0]
    · simp [i0, hi0, show i ≠ i0 from fun h ↦ hi0 (congrArg Fin.val h)]
  have hTinv_e1 : Matrix.mulVec (↑T⁻¹ : Matrix (Fin n) (Fin n) ℤ) (Pi.single i1 (1 : ℤ)) =
      Pi.single i1 (1 : ℤ) := by
    have hTe1 : Matrix.mulVec Tmat (Pi.single i1 (1 : ℤ)) = Pi.single i1 (1 : ℤ) := by
      ext i; rw [Matrix.mulVec_single]; simp only [MulOpposite.op_one, one_smul, Matrix.col_apply,
        Tmat, upperTailMat, Matrix.of_apply]
      by_cases hi1 : i.val = 1
      · rw [show i = i1 from Fin.ext hi1]; simp [i1]
      · have hne : i ≠ i1 := fun h ↦ hi1 (congrArg Fin.val h)
        by_cases hi0 : i.val = 0
        · simp [i1, hi0, hne]
        · simp [i1, hi0, hne, show ¬ i.val ≤ 1 by omega]
    have h1 := congrArg (Matrix.mulVec (↑T⁻¹ : Matrix (Fin n) (Fin n) ℤ)) hTe1
    change Matrix.mulVec (↑T⁻¹ : Matrix (Fin n) (Fin n) ℤ) (Matrix.mulVec Tmat _) = _ at h1
    rwa [show Tmat = (T : Matrix (Fin n) (Fin n) ℤ) from rfl, Matrix.mulVec_mulVec,
      ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mulVec, eq_comm] at h1
  have hv1_eq : (fun i : Fin n ↦ A i i0) = A i1 i0 • Pi.single i1 (1 : ℤ) := by
    ext i; simp only [Pi.smul_apply, smul_eq_mul]
    rcases Nat.lt_trichotomy i.val 1 with hi0 | hi1 | hi2
    · rw [show i = i0 from Fin.ext (Nat.lt_one_iff.mp hi0), hA00, Pi.single_eq_of_ne
        (fun h ↦ by have : (0 : ℕ) = 1 := congrArg Fin.val h; omega), mul_zero]
    · rw [show i = i1 from Fin.ext hi1, Pi.single_eq_same, mul_one]
    · rw [hAi0 i hi2, Pi.single_eq_of_ne
        (fun h ↦ by have : i.val = 1 := congrArg Fin.val h; omega), mul_zero]
  let B : Matrix (Fin n) (Fin n) ℤ :=
    (↑T⁻¹ : Matrix (Fin n) (Fin n) ℤ) * A * (T : Matrix (Fin n) (Fin n) ℤ)
  have hB_col0 : ∀ i : Fin n, B i i0 = A i i0 := fun i ↦ by
    have hAT0 : (fun r : Fin n ↦ (A * Tmat) r i0) = fun r : Fin n ↦ A r i0 := by
      ext r; have hr := congrFun (congrArg (Matrix.mulVec A) hTe0) r
      rwa [Matrix.mulVec_mulVec, Matrix.mulVec_single, Matrix.mulVec_single,
        MulOpposite.op_one, one_smul, one_smul] at hr
    dsimp only [B]; rw [Matrix.mul_assoc]
    change Matrix.mulVec (↑T⁻¹ : Matrix (Fin n) (Fin n) ℤ) (fun r ↦ (A * Tmat) r i0) i = _
    rw [hAT0, hv1_eq, Matrix.mulVec_smul, hTinv_e1, ← hv1_eq]
  refine ⟨B, (isIntegrallyConjugate_def A B).mpr ⟨T⁻¹, by simp [B]⟩,
    (isTypeHn_iff hn B).mpr ⟨(isTypeH0_def B).mpr ⟨(isTypeH_def B).mpr
      ⟨hn, fun i j hi2 hj0 ↦ by rw [show j = i0 from Fin.ext hj0, hB_col0 i]; exact hAi0 i hi2⟩,
      fun i j hi0 hj0 ↦ by
        rw [show i = i0 from Fin.ext hi0, show j = i0 from Fin.ext hj0, hB_col0 i0]; exact hA00⟩,
      ?_⟩⟩
  rw [typeHnGcd_def hn B, show (⟨1, by omega⟩ : Fin n) = i1 from rfl,
    show (⟨0, by omega⟩ : Fin n) = i0 from rfl,
    show (⟨n - 1, by omega⟩ : Fin n) = ilast from rfl, hB_col0 i1]
  have hv1_gcd : Matrix.vecGcd (fun i : Fin n ↦ A i i0) = (A i1 i0).natAbs := by
    refine Nat.dvd_antisymm (Matrix.vecGcd_dvd_natAbs _ i1) (Matrix.dvd_vecGcd_iff.mpr fun i ↦ ?_)
    rcases Nat.lt_trichotomy i.val 1 with hi0 | hi1 | hi2
    · rw [show i = i0 from Fin.ext (Nat.lt_one_iff.mp hi0)]; simp [hA00]
    · rw [show i = i1 from Fin.ext hi1]
    · simp [hAi0 i hi2]
  have hB_last : (fun i : Fin n ↦ B i ilast) =
      Matrix.mulVec (↑T⁻¹ : Matrix (Fin n) (Fin n) ℤ) (w (n - 1)) := by
    ext i; rw [← hAT_col (n - 1) (by omega) hn1lt]
    simp only [B, Matrix.mulVec, dotProduct, Matrix.mul_assoc, Matrix.mul_apply]; rfl
  have hIic_univ : Finset.Iic ilast = Finset.univ := by
    ext r; simp only [Finset.mem_Iic, Finset.mem_univ, iff_true, Fin.le_def, ilast]; omega
  have hgcd_all :
      (Finset.univ : Finset (Fin n)).gcd (fun r : Fin n ↦ Matrix.vecGcd (fun i ↦ A i r)) = 1 := by
    rw [← hgcd]; exact Nat.dvd_antisymm (Matrix.dvd_entryGcd_iff.mpr fun i r ↦
      (Finset.gcd_dvd (Finset.mem_univ r)).trans (Matrix.vecGcd_dvd_natAbs _ i))
      (Finset.dvd_gcd_iff.mpr fun r _ ↦ Matrix.dvd_vecGcd_iff.mpr fun i ↦
        Matrix.entryGcd_dvd_natAbs A i r)
  rw [← hv1_gcd, hB_last, Matrix.vecGcd_unit_mulVec,
    hgcd_w (n - 1) (by omega) (le_refl _) hn1lt, hIic_univ, hgcd_all]

/-- **Proposition 3.5**: Any $n \times n$ integer matrix $A$ of type
$\mathcal{H}_0$ with $\gcd(A) = 1$ is integrally conjugate to a matrix of type
$\mathcal{H}_n$. -/
theorem prop_3_5_exists_conj_typeHn {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (hA : IsTypeH0 A) (hgcd : entryGcd A = 1) :
    ∃ B : Matrix (Fin n) (Fin n) ℤ, IsIntegrallyConjugate A B ∧ IsTypeHn B := by
  have hn : 3 ≤ n := ((isTypeH_def A).mp ((isTypeH0_def A).mp hA).1).1
  by_cases hv₁ : (fun i : Fin n ↦ A i ⟨0, by omega⟩) = 0
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    exact prop_3_5_case1 (by omega) A (fun i ↦ congrFun hv₁ i) hgcd
  · exact prop_3_5_case2 hn A hA hgcd hv₁

end TypeHn

end Papers.arxiv_2306_07602
