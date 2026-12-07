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
public import TauCeti.LinearAlgebra.Matrix.MaximalMinor
public import Papers.arxiv_2306_07602.BasisExtension
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Int.GCD
import Mathlib.Tactic.LinearCombination

/-!
# Minor-GCD Basis Extension and Lemma 3.6 Reduction

This module formalizes Lemma 3.6 of Juemin Lin and Jianchun Wu, *Deciding whether a mapping torus
is of full rank* (`arXiv:2306.07602v1`), using `minOrbitGen_lt_of_twoVec_minorGcd_eq_one` imported
and re-exported from `Papers.arxiv_2306_07602.BasisExtension`:
- `lemma_3_6_caseI`, `lemma_3_6_caseII`, `lemma_3_6_caseIII`, and
  `lemma_3_6_minOrbitGen_lt_of_typeHn`: any type $\mathcal{H}_n$ matrix satisfying condition (I),
  (II), or (III) has $m_A < n$.

All results in this module rely only on standard Lean axioms.
-/

public section

namespace Papers.arxiv_2306_07602

open Matrix PaperLib

/-! ### Private arithmetic and minor helpers -/

private lemma prime_dvd_finset_prod_primes {S : Finset ℕ} (hS : ∀ q ∈ S, q.Prime)
    {p : ℕ} (hp : p.Prime) : p ∣ ∏ q ∈ S, q ↔ p ∈ S := by
  classical
  constructor
  · induction S using Finset.induction_on with
    | empty => intro h; exact absurd h hp.not_dvd_one
    | @insert a s has ih =>
      intro h
      rw [Finset.prod_insert has] at h
      rcases hp.dvd_mul.mp h with hpa | hps
      · have ha : a.Prime := hS a (Finset.mem_insert_self _ _)
        rw [(Nat.prime_dvd_prime_iff_eq hp ha).mp hpa]
        exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (ih (fun q hq ↦ hS q (Finset.mem_insert_of_mem hq)) hps)
  · exact Finset.dvd_prod_of_mem _

private lemma prime_dvd_int_mul {p : ℕ} (hp : p.Prime) {a b : ℤ}
    (h : (p : ℤ) ∣ a * b) : (p : ℤ) ∣ a ∨ (p : ℤ) ∣ b := by
  rw [Int.natCast_dvd, Int.natAbs_mul] at h
  exact (hp.dvd_mul.mp h).imp Int.natCast_dvd.mpr Int.natCast_dvd.mpr

private lemma nat_coprime_of_no_common_prime {a b : ℕ}
    (h : ∀ p : ℕ, p.Prime → p ∣ a → p ∣ b → False) : Nat.Coprime a b := by
  by_contra hnc
  obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hnc
  exact h p hp (dvd_trans hpdvd (Nat.gcd_dvd_left a b)) (dvd_trans hpdvd (Nat.gcd_dvd_right a b))

private lemma exists_int_gcd_linear_comb {a b c : ℤ} (ha : a ≠ 0)
    (hgcd : Nat.gcd a.natAbs (Nat.gcd b.natAbs c.natAbs) = 1) :
    ∃ k : ℤ, Nat.gcd a.natAbs (c + k * b).natAbs = 1 := by
  classical
  let P3 : Finset ℕ :=
    a.natAbs.primeFactors.filter fun p ↦ ¬((p : ℤ) ∣ c) ∧ ¬((p : ℤ) ∣ b)
  have hP3 : ∀ q ∈ P3, q.Prime := fun q hq ↦
    Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
  refine ⟨(∏ q ∈ P3, q : ℕ), ?_⟩
  apply nat_coprime_of_no_common_prime
  intro p hp hpa hpc
  have hpP : p ∈ a.natAbs.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp, hpa, Int.natAbs_ne_zero.mpr ha⟩
  have hpc' : (p : ℤ) ∣ c + ((∏ q ∈ P3, q : ℕ) : ℤ) * b := Int.natCast_dvd.mpr hpc
  by_cases hdivc : (p : ℤ) ∣ c
  · have hpkb : (p : ℤ) ∣ ((∏ q ∈ P3, q : ℕ) : ℤ) * b := (dvd_add_right hdivc).mp hpc'
    have hnotk : ¬((p : ℤ) ∣ ((∏ q ∈ P3, q : ℕ) : ℤ)) := by
      rw [Int.natCast_dvd_natCast, prime_dvd_finset_prod_primes hP3 hp]
      exact fun hmem ↦ (Finset.mem_filter.mp hmem).2.1 hdivc
    have hpb : (p : ℤ) ∣ b := (prime_dvd_int_mul hp hpkb).resolve_left hnotk
    have h1 : p ∣ Nat.gcd a.natAbs (Nat.gcd b.natAbs c.natAbs) :=
      Nat.dvd_gcd hpa (Nat.dvd_gcd (Int.natCast_dvd.mp hpb) (Int.natCast_dvd.mp hdivc))
    rw [hgcd] at h1
    exact hp.not_dvd_one h1
  · by_cases hdivb : (p : ℤ) ∣ b
    · exact hdivc ((dvd_add_left (dvd_mul_of_dvd_right hdivb _)).mp hpc')
    · have hpk : (p : ℤ) ∣ ((∏ q ∈ P3, q : ℕ) : ℤ) := Int.natCast_dvd_natCast.mpr
        (Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr ⟨hpP, hdivc, hdivb⟩))
      exact hdivc ((dvd_add_left (dvd_mul_of_dvd_left hpk _)).mp hpc')

private lemma finset_gcd_mul_left {ι : Type*} (s : Finset ι) (c : ℕ) (f : ι → ℕ) :
    s.gcd (fun i ↦ c * f i) = c * s.gcd f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih => simp [Finset.gcd_insert, ih]

private def twoVecMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (v : Fin n → ℤ) :
    Matrix (Fin 2) (Fin n) ℤ :=
  Matrix.of fun i j ↦ if i = 0 then v j else (A *ᵥ v) j

private lemma minorGcd_natAbs_dvd_twoMinor {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (v : Fin n → ℤ)
    (a b : Fin n) :
    (twoVecMatrix A v).minorGcd.natAbs ∣ (v a * (A *ᵥ v) b - v b * (A *ᵥ v) a).natAbs := by
  apply Int.natAbs_dvd_natAbs.mpr
  by_cases hab : a = b
  · subst hab; simp
  · let e : Fin 2 ↪ Fin n :=
      ⟨fun i ↦ if i = 0 then a else b, by
        intro i j hij; fin_cases i <;> fin_cases j <;> simp_all⟩
    have hdet : ((twoVecMatrix A v).submatrix id e).det =
        v a * (A *ᵥ v) b - v b * (A *ᵥ v) a := by
      simp [Matrix.det_fin_two, twoVecMatrix]
      rfl
    rw [← hdet]
    exact Matrix.minorGcd_dvd (twoVecMatrix A v) e

private lemma minorGcd_eq_one_of_natAbs_dvd_one {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (v : Fin n → ℤ) (h : (twoVecMatrix A v).minorGcd.natAbs ∣ 1) :
    (twoVecMatrix A v).minorGcd = 1 := by
  have hnonneg : 0 ≤ (twoVecMatrix A v).minorGcd := Matrix.minorGcd_nonneg _
  have h1 : (twoVecMatrix A v).minorGcd.natAbs = 1 := Nat.eq_one_of_dvd_one h
  omega

/-! ### Test vector and 2×2 minor formulas for type $\mathcal{H}_0$ matrices -/

private def testVec {n : ℕ} (s t : ℤ) : Fin n → ℤ :=
  fun i ↦ if i.val = 0 then s else if i.val = n - 1 then t else 0

private lemma mulVec_testVec_apply {n : ℕ} (hn : 3 ≤ n) (A : Matrix (Fin n) (Fin n) ℤ)
    (s t : ℤ) (i : Fin n) :
    (A *ᵥ testVec s t) i = A i ⟨0, by omega⟩ * s + A i ⟨n - 1, by omega⟩ * t := by
  let i0 : Fin n := ⟨0, by omega⟩
  let in1 : Fin n := ⟨n - 1, by omega⟩
  have hne : i0 ≠ in1 := fun h ↦ by
    have := congrArg Fin.val h; simp [i0, in1] at this; omega
  simp only [Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_add i0 in1 hne]
  · simp [testVec, i0, in1, show n - 1 ≠ 0 by omega]
  · intro j _ ⟨hji0, hjin1⟩
    simp [testVec, show j.val ≠ 0 from fun h ↦ hji0 (Fin.ext h),
      show j.val ≠ n - 1 from fun h ↦ hjin1 (Fin.ext h)]
  · exact fun h ↦ absurd (Finset.mem_univ _) h
  · exact fun h ↦ absurd (Finset.mem_univ _) h

private lemma testVec_minor_f1 {n : ℕ} (hn : 3 ≤ n) {A : Matrix (Fin n) (Fin n) ℤ} (s t : ℤ) :
    let v := testVec (n := n) s t
    v ⟨0, by omega⟩ * (A *ᵥ v) ⟨1, by omega⟩ - v ⟨1, by omega⟩ * (A *ᵥ v) ⟨0, by omega⟩ =
      (A ⟨1, by omega⟩ ⟨0, by omega⟩ * s + A ⟨1, by omega⟩ ⟨n - 1, by omega⟩ * t) * s := by
  simp only [mulVec_testVec_apply hn]
  rw [show testVec (n := n) s t ⟨0, by omega⟩ = s by simp [testVec],
    show testVec (n := n) s t ⟨1, by omega⟩ = 0 by
      simp [testVec, show (1 : ℕ) ≠ n - 1 by omega]]
  ring

private lemma testVec_minor_f1' {n : ℕ} (hn : 3 ≤ n) {A : Matrix (Fin n) (Fin n) ℤ} (s t : ℤ) :
    let v := testVec (n := n) s t
    v ⟨1, by omega⟩ * (A *ᵥ v) ⟨n - 1, by omega⟩ - v ⟨n - 1, by omega⟩ * (A *ᵥ v) ⟨1, by omega⟩ =
      -((A ⟨1, by omega⟩ ⟨0, by omega⟩ * s + A ⟨1, by omega⟩ ⟨n - 1, by omega⟩ * t) * t) := by
  simp only [mulVec_testVec_apply hn]
  rw [show testVec (n := n) s t ⟨1, by omega⟩ = 0 by
      simp [testVec, show (1 : ℕ) ≠ n - 1 by omega],
    show testVec (n := n) s t ⟨n - 1, by omega⟩ = t by
      simp [testVec, show n - 1 ≠ 0 by omega]]
  ring

private lemma testVec_minor_f2 {n : ℕ} (hn : 3 ≤ n) {A : Matrix (Fin n) (Fin n) ℤ}
    (hA : IsTypeH0 A) (s t : ℤ) :
    let v := testVec (n := n) s t
    v ⟨0, by omega⟩ * (A *ᵥ v) ⟨n - 1, by omega⟩ - v ⟨n - 1, by omega⟩ * (A *ᵥ v) ⟨0, by omega⟩ =
      t * (A ⟨n - 1, by omega⟩ ⟨n - 1, by omega⟩ * s -
        A ⟨0, by omega⟩ ⟨n - 1, by omega⟩ * t) := by
  have ⟨hH, h00f⟩ := (isTypeH0_def A).mp hA
  have hcol0 := ((isTypeH_def A).mp hH).2
  simp only [mulVec_testVec_apply hn]
  rw [h00f ⟨0, by omega⟩ ⟨0, by omega⟩ rfl rfl,
    hcol0 ⟨n - 1, by omega⟩ ⟨0, by omega⟩ (by simp; omega) rfl,
    show testVec (n := n) s t ⟨0, by omega⟩ = s by simp [testVec],
    show testVec (n := n) s t ⟨n - 1, by omega⟩ = t by
      simp [testVec, show n - 1 ≠ 0 by omega]]
  ring

private lemma testVec_minor_fj {n : ℕ} (hn : 3 ≤ n) {A : Matrix (Fin n) (Fin n) ℤ}
    (hA : IsTypeH0 A) (s t : ℤ) {j : Fin n} (hj2 : 2 ≤ j.val) (hjn : j.val < n - 1) :
    let v := testVec (n := n) s t
    v ⟨0, by omega⟩ * (A *ᵥ v) j - v j * (A *ᵥ v) ⟨0, by omega⟩ =
      A j ⟨n - 1, by omega⟩ * s * t := by
  have hcol0 := ((isTypeH_def A).mp ((isTypeH0_def A).mp hA).1).2
  simp only [mulVec_testVec_apply hn]
  rw [hcol0 _ _ hj2 rfl, show testVec (n := n) s t ⟨0, by omega⟩ = s by simp [testVec],
    show testVec (n := n) s t j = 0 by
      simp [testVec, show j.val ≠ 0 by omega, show j.val ≠ n - 1 by omega]]
  ring

private lemma testVec_minor_fj' {n : ℕ} (hn : 3 ≤ n) {A : Matrix (Fin n) (Fin n) ℤ}
    (hA : IsTypeH0 A) (s t : ℤ) {j : Fin n} (hj2 : 2 ≤ j.val) (hjn : j.val < n - 1) :
    let v := testVec (n := n) s t
    v j * (A *ᵥ v) ⟨n - 1, by omega⟩ - v ⟨n - 1, by omega⟩ * (A *ᵥ v) j =
      -(A j ⟨n - 1, by omega⟩ * t * t) := by
  have hcol0 := ((isTypeH_def A).mp ((isTypeH0_def A).mp hA).1).2
  simp only [mulVec_testVec_apply hn]
  rw [hcol0 _ _ hj2 rfl,
    show testVec (n := n) s t j = 0 by
      simp [testVec, show j.val ≠ 0 by omega, show j.val ≠ n - 1 by omega],
    show testVec (n := n) s t ⟨n - 1, by omega⟩ = t by
      simp [testVec, show n - 1 ≠ 0 by omega]]
  ring

/-! ### Lemma 3.6: Case (I) -/

/-- Lemma 3.6, Case (I): if $A$ is of type $\mathcal{H}_n$ and satisfies Condition (I), then
$m_A < n$. -/
theorem lemma_3_6_caseI {n : ℕ} (hn : 3 ≤ n)
    (A : Matrix (Fin n) (Fin n) ℤ) (hA : IsTypeHn A)
    (hcond : IsTypeHnCondI hn A) :
    minOrbitGen A < n := by
  have hH0 : IsTypeH0 A := ((isTypeHn_iff hn A).mp hA).1
  rcases (isTypeHnCondI_def hn A).mp hcond with ⟨_, _, hmod⟩
  obtain ⟨s₀, hs₀⟩ : ∃ s₀ : ℤ,
      (A ⟨n - 1, by omega⟩ ⟨n - 1, by omega⟩ * s₀ -
        A ⟨0, by omega⟩ ⟨n - 1, by omega⟩).natAbs = 1 := by
    rcases hmod with h1 | hneg1
    · obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp h1
      exact ⟨-k, by rw [show A ⟨n - 1, by omega⟩ ⟨n - 1, by omega⟩ * (-k) -
        A ⟨0, by omega⟩ ⟨n - 1, by omega⟩ = -1 by linarith]; rfl⟩
    · obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp hneg1
      exact ⟨-k, by rw [show A ⟨n - 1, by omega⟩ ⟨n - 1, by omega⟩ * (-k) -
        A ⟨0, by omega⟩ ⟨n - 1, by omega⟩ = 1 by linarith]; rfl⟩
  apply minOrbitGen_lt_of_twoVec_minorGcd_eq_one hn A (testVec s₀ 1)
  apply minorGcd_eq_one_of_natAbs_dvd_one
  have hdvd := minorGcd_natAbs_dvd_twoMinor A (testVec s₀ 1) ⟨0, by omega⟩ ⟨n - 1, by omega⟩
  rw [testVec_minor_f2 hn hH0 s₀ 1, one_mul, mul_one, hs₀] at hdvd
  exact hdvd

/-! ### Lemma 3.6: Case (II) -/

/-- Lemma 3.6, Case (II): if $A$ is of type $\mathcal{H}_n$ and satisfies Condition (II), then
$m_A < n$. -/
theorem lemma_3_6_caseII {n : ℕ} (hn : 3 ≤ n)
    (A : Matrix (Fin n) (Fin n) ℤ) (hA : IsTypeHn A)
    (hcond : IsTypeHnCondII hn A) :
    minOrbitGen A < n := by
  classical
  have ⟨hH0, htypeGcd⟩ := (isTypeHn_iff hn A).mp hA
  rw [typeHnGcd_def] at htypeGcd
  rcases (isTypeHnCondII_def hn A).mp hcond with ⟨ha21, ⟨i₀, hi₀1, hi₀n, hi₀ne⟩⟩
  let in1 : Fin n := ⟨n - 1, by omega⟩
  let S_mid : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ 1 ≤ i.val ∧ i.val < n - 1
  let d_mid : ℕ := S_mid.gcd fun i ↦ (A i in1).natAbs
  have hd_ne : d_mid ≠ 0 := by
    intro h0
    have hdvd : d_mid ∣ (A i₀ in1).natAbs :=
      Finset.gcd_dvd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀1, hi₀n⟩)
    rw [h0, zero_dvd_iff] at hdvd
    exact hi₀ne (Int.natAbs_eq_zero.mp hdvd)
  have hgcd_one : Nat.gcd (d_mid : ℤ).natAbs
      (Nat.gcd (A in1 in1).natAbs (-A ⟨0, by omega⟩ in1).natAbs) = 1 := by
    apply nat_coprime_of_no_common_prime
    intro p hp hpd hpa
    have hpnn : p ∣ (A in1 in1).natAbs := dvd_trans hpa (Nat.gcd_dvd_left _ _)
    have hp1n : p ∣ (A ⟨0, by omega⟩ in1).natAbs := by
      simpa only [Int.natAbs_neg] using dvd_trans hpa (Nat.gcd_dvd_right _ _)
    have hpcol : p ∣ Matrix.vecGcd fun i : Fin n ↦ A i in1 := by
      rw [Matrix.dvd_vecGcd_iff]
      intro i
      by_cases hi0 : i.val = 0
      · rw [show i = ⟨0, by omega⟩ from Fin.ext hi0]; exact hp1n
      · by_cases hin : i.val = n - 1
        · rw [show i = in1 from Fin.ext hin]; exact hpnn
        · exact dvd_trans hpd (Finset.gcd_dvd
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, by omega⟩))
    have h1 : p ∣ Nat.gcd (A ⟨1, by omega⟩ ⟨0, by omega⟩).natAbs
        (Matrix.vecGcd fun i : Fin n ↦ A i in1) :=
      Nat.dvd_gcd (by simp [ha21]) hpcol
    rw [htypeGcd] at h1
    exact hp.not_dvd_one h1
  obtain ⟨k, hk⟩ := exists_int_gcd_linear_comb (Int.natCast_ne_zero.mpr hd_ne) hgcd_one
  rw [Int.natAbs_natCast] at hk
  apply minOrbitGen_lt_of_twoVec_minorGcd_eq_one hn A (testVec k 1)
  apply minorGcd_eq_one_of_natAbs_dvd_one
  let g := (twoVecMatrix A (testVec k 1)).minorGcd.natAbs
  have hg_f2 : g ∣ (-A ⟨0, by omega⟩ in1 + k * A in1 in1).natAbs := by
    have hdvd := minorGcd_natAbs_dvd_twoMinor A (testVec k 1) ⟨0, by omega⟩ in1
    rw [testVec_minor_f2 hn hH0 k 1] at hdvd
    rwa [show 1 * (A in1 in1 * k - A ⟨0, by omega⟩ in1 * 1) =
      -A ⟨0, by omega⟩ in1 + k * A in1 in1 by ring] at hdvd
  have hg_mid : g ∣ d_mid := by
    apply Finset.dvd_gcd
    intro i hi
    rcases (Finset.mem_filter.mp hi).2 with ⟨hi1, hin⟩
    by_cases hi_eq : i.val = 1
    · rw [show i = ⟨1, by omega⟩ from Fin.ext hi_eq]
      have hdvd := minorGcd_natAbs_dvd_twoMinor A (testVec k 1) ⟨1, by omega⟩ in1
      rw [testVec_minor_f1' hn k 1, ha21, zero_mul, zero_add, mul_one, mul_one,
        Int.natAbs_neg] at hdvd
      exact hdvd
    · have hdvd := minorGcd_natAbs_dvd_twoMinor A (testVec k 1) i in1
      rw [testVec_minor_fj' hn hH0 k 1 (by omega) hin, mul_one, mul_one, Int.natAbs_neg] at hdvd
      exact hdvd
  have hg_gcd : g ∣ Nat.gcd d_mid (-A ⟨0, by omega⟩ in1 + k * A in1 in1).natAbs :=
    Nat.dvd_gcd hg_mid hg_f2
  rwa [hk] at hg_gcd

/-! ### Lemma 3.6: Case (III) -/

private lemma caseIII_zero_a1n_a2n {n : ℕ} (hn : 3 ≤ n)
    (A : Matrix (Fin n) (Fin n) ℤ) (hA : IsTypeHn A)
    (ha1n : A ⟨0, by omega⟩ ⟨n - 1, by omega⟩ = 0)
    (ha2n : A ⟨1, by omega⟩ ⟨n - 1, by omega⟩ = 0) :
    minOrbitGen A < n := by
  have ⟨hH0, htypeGcd⟩ := (isTypeHn_iff hn A).mp hA
  rw [typeHnGcd_def] at htypeGcd
  let in1 : Fin n := ⟨n - 1, by omega⟩
  apply minOrbitGen_lt_of_twoVec_minorGcd_eq_one hn A (testVec 1 1)
  apply minorGcd_eq_one_of_natAbs_dvd_one
  let g := (twoVecMatrix A (testVec 1 1)).minorGcd.natAbs
  have hg21 : g ∣ (A ⟨1, by omega⟩ ⟨0, by omega⟩).natAbs := by
    have hdvd := minorGcd_natAbs_dvd_twoMinor A (testVec 1 1) ⟨0, by omega⟩ ⟨1, by omega⟩
    rw [testVec_minor_f1 hn 1 1, ha2n, zero_mul, add_zero, mul_one, mul_one] at hdvd
    exact hdvd
  have hgnn : g ∣ (A in1 in1).natAbs := by
    have hdvd := minorGcd_natAbs_dvd_twoMinor A (testVec 1 1) ⟨0, by omega⟩ in1
    rw [testVec_minor_f2 hn hH0 1 1, ha1n, zero_mul, sub_zero, one_mul, mul_one] at hdvd
    exact hdvd
  have hgcol : g ∣ Matrix.vecGcd fun i : Fin n ↦ A i in1 := by
    rw [Matrix.dvd_vecGcd_iff]
    intro i
    by_cases hi0 : i.val = 0
    · rw [show i = ⟨0, by omega⟩ from Fin.ext hi0, ha1n]; simp
    · by_cases hi1 : i.val = 1
      · rw [show i = ⟨1, by omega⟩ from Fin.ext hi1, ha2n]; simp
      · by_cases hin : i.val = n - 1
        · rw [show i = in1 from Fin.ext hin]; exact hgnn
        · have hdvd := minorGcd_natAbs_dvd_twoMinor A (testVec 1 1) ⟨0, by omega⟩ i
          rw [testVec_minor_fj hn hH0 1 1 (by omega) (by omega), mul_one, mul_one] at hdvd
          exact hdvd
  have h1 : g ∣ Nat.gcd (A ⟨1, by omega⟩ ⟨0, by omega⟩).natAbs
      (Matrix.vecGcd fun i : Fin n ↦ A i in1) :=
    Nat.dvd_gcd hg21 hgcol
  rwa [htypeGcd] at h1

private lemma minorGcd_dvd_bezout_pair {n : ℕ} (hn : 3 ≤ n)
    {A : Matrix (Fin n) (Fin n) ℤ} (hH0 : IsTypeH0 A)
    {k ℓ q₁ q₂ c₁ c₂ c₃ s t : ℤ}
    (hc1 : k * A ⟨0, by omega⟩ ⟨n - 1, by omega⟩ + ℓ * A ⟨1, by omega⟩ ⟨n - 1, by omega⟩ = c₁)
    (hc2 : c₂ = ℓ * A ⟨1, by omega⟩ ⟨0, by omega⟩ - k * A ⟨n - 1, by omega⟩ ⟨n - 1, by omega⟩)
    (hc3 : c₃ = q₁ * A ⟨1, by omega⟩ ⟨0, by omega⟩ + q₂ * A ⟨n - 1, by omega⟩ ⟨n - 1, by omega⟩)
    (hq1 : A ⟨0, by omega⟩ ⟨n - 1, by omega⟩ = c₁ * q₁)
    (hq2 : A ⟨1, by omega⟩ ⟨n - 1, by omega⟩ = c₁ * q₂)
    (hst : Nat.Coprime s.natAbs t.natAbs)
    (ha21t : Nat.Coprime (A ⟨1, by omega⟩ ⟨0, by omega⟩).natAbs t.natAbs) :
    let g := (twoVecMatrix A (testVec s t)).minorGcd.natAbs
    g ∣ (t * c₁ + s * c₂).natAbs ∧ g ∣ (s * c₃).natAbs := by
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  let in1 : Fin n := ⟨n - 1, by omega⟩
  let g := (twoVecMatrix A (testVec s t)).minorGcd.natAbs
  let u := A i1 i0 * s + A i1 in1 * t
  let w := A in1 in1 * s - A i0 in1 * t
  have hgf1 : g ∣ u.natAbs * s.natAbs := by
    have hdvd := minorGcd_natAbs_dvd_twoMinor A (testVec s t) i0 i1
    rw [testVec_minor_f1 hn s t, Int.natAbs_mul] at hdvd
    exact hdvd
  have hgf1' : g ∣ u.natAbs * t.natAbs := by
    have hdvd := minorGcd_natAbs_dvd_twoMinor A (testVec s t) i1 in1
    rw [testVec_minor_f1' hn s t, Int.natAbs_neg, Int.natAbs_mul] at hdvd
    exact hdvd
  have hgu : g ∣ u.natAbs := by
    have h := Nat.dvd_gcd hgf1 hgf1'
    rw [Nat.gcd_mul_left, hst.gcd_eq_one, mul_one] at h
    exact h
  have hcop_ut : Nat.Coprime u.natAbs t.natAbs := by
    apply nat_coprime_of_no_common_prime
    intro p hp hpu hpt
    have hpu' : (p : ℤ) ∣ A i1 i0 * s + A i1 in1 * t := Int.natCast_dvd.mpr hpu
    have hpa21s : (p : ℤ) ∣ A i1 i0 * s :=
      (dvd_add_left (dvd_mul_of_dvd_right (Int.natCast_dvd.mpr hpt) _)).mp hpu'
    have h1 : p ∣ Nat.gcd ((A i1 i0).natAbs * s.natAbs) t.natAbs :=
      Nat.dvd_gcd (by simpa only [Int.natAbs_mul] using Int.natCast_dvd.mp hpa21s) hpt
    rw [(ha21t.mul_left hst).gcd_eq_one] at h1
    exact hp.not_dvd_one h1
  have hgf2 : g ∣ t.natAbs * w.natAbs := by
    have hdvd := minorGcd_natAbs_dvd_twoMinor A (testVec s t) i0 in1
    rw [testVec_minor_f2 hn hH0 s t, Int.natAbs_mul] at hdvd
    exact hdvd
  have hgw : g ∣ w.natAbs := (hcop_ut.coprime_dvd_left hgu).dvd_of_dvd_mul_left hgf2
  have hgu' : (g : ℤ) ∣ u := Int.natCast_dvd.mpr hgu
  have hgw' : (g : ℤ) ∣ w := Int.natCast_dvd.mpr hgw
  have heq1 : t * c₁ + s * c₂ = ℓ * u - k * w := by
    dsimp only [u, w]; linear_combination -t * hc1 + s * hc2
  have heq2 : s * c₃ = q₁ * u + q₂ * w := by
    dsimp only [u, w]; linear_combination s * hc3 - q₁ * t * hq2 + q₂ * t * hq1
  refine ⟨?_, ?_⟩
  · rw [← Int.natCast_dvd, heq1]
    exact dvd_sub (dvd_mul_of_dvd_right hgu' _) (dvd_mul_of_dvd_right hgw' _)
  · rw [← Int.natCast_dvd, heq2]
    exact dvd_add (dvd_mul_of_dvd_right hgu' _) (dvd_mul_of_dvd_right hgw' _)

private lemma minorGcd_dvd_tail {n : ℕ} (hn : 3 ≤ n)
    {A : Matrix (Fin n) (Fin n) ℤ} (hH0 : IsTypeH0 A) {s t : ℤ}
    (hst : Nat.Coprime s.natAbs t.natAbs) :
    let S_tail : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ 2 ≤ j.val ∧ j.val < n - 1
    (twoVecMatrix A (testVec s t)).minorGcd.natAbs ∣
      t.natAbs * S_tail.gcd (fun j ↦ (A j ⟨n - 1, by omega⟩).natAbs) := by
  intro S_tail
  rw [← finset_gcd_mul_left]
  apply Finset.dvd_gcd
  intro j hj
  rcases (Finset.mem_filter.mp hj).2 with ⟨hj2, hjn⟩
  let g := (twoVecMatrix A (testVec s t)).minorGcd.natAbs
  have h1 : g ∣ (t.natAbs * (A j ⟨n - 1, by omega⟩).natAbs) * s.natAbs := by
    have hdvd := minorGcd_natAbs_dvd_twoMinor A (testVec s t) ⟨0, by omega⟩ j
    rw [testVec_minor_fj hn hH0 s t hj2 hjn] at hdvd
    rwa [show (A j ⟨n - 1, by omega⟩ * s * t).natAbs =
      (t.natAbs * (A j ⟨n - 1, by omega⟩).natAbs) * s.natAbs by
      simp only [Int.natAbs_mul]; ring] at hdvd
  have h2 : g ∣ (t.natAbs * (A j ⟨n - 1, by omega⟩).natAbs) * t.natAbs := by
    have hdvd := minorGcd_natAbs_dvd_twoMinor A (testVec s t) j ⟨n - 1, by omega⟩
    rw [testVec_minor_fj' hn hH0 s t hj2 hjn] at hdvd
    rwa [show (-(A j ⟨n - 1, by omega⟩ * t * t)).natAbs =
      (t.natAbs * (A j ⟨n - 1, by omega⟩).natAbs) * t.natAbs by
      simp only [Int.natAbs_neg, Int.natAbs_mul]; ring] at hdvd
  have hgcd := Nat.dvd_gcd h1 h2
  rw [Nat.gcd_mul_left, hst.gcd_eq_one, mul_one] at hgcd
  exact hgcd

/-- Lemma 3.6, Case (III): if $A$ is of type $\mathcal{H}_n$ and satisfies Condition (III)
($a_{21} \neq 0$), then $m_A < n$. -/
theorem lemma_3_6_caseIII {n : ℕ} (hn : 3 ≤ n)
    (A : Matrix (Fin n) (Fin n) ℤ) (hA : IsTypeHn A)
    (hcond : IsTypeHnCondIII hn A) :
    minOrbitGen A < n := by
  classical
  have ⟨hH0, htypeGcd⟩ := (isTypeHn_iff hn A).mp hA
  rw [typeHnGcd_def] at htypeGcd
  have ha21 : A ⟨1, by omega⟩ ⟨0, by omega⟩ ≠ 0 := (isTypeHnCondIII_def hn A).mp hcond
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  let in1 : Fin n := ⟨n - 1, by omega⟩
  by_cases hzero : A i0 in1 = 0 ∧ A i1 in1 = 0
  · exact caseIII_zero_a1n_a2n hn A hA hzero.1 hzero.2
  let c₁Nat : ℕ := Nat.gcd (A i0 in1).natAbs (A i1 in1).natAbs
  have hc1_pos : 0 < c₁Nat := by
    by_contra h
    have h0 : c₁Nat = 0 := by omega
    rw [Nat.gcd_eq_zero_iff] at h0
    exact hzero ⟨Int.natAbs_eq_zero.mp h0.1, Int.natAbs_eq_zero.mp h0.2⟩
  let c₁ : ℤ := c₁Nat
  have hc1_ne : c₁ ≠ 0 := Int.natCast_ne_zero.mpr (Nat.ne_of_gt hc1_pos)
  let k : ℤ := Int.gcdA (A i0 in1) (A i1 in1)
  let ℓ : ℤ := Int.gcdB (A i0 in1) (A i1 in1)
  have hbez : k * A i0 in1 + ℓ * A i1 in1 = c₁ := by
    have h := Int.gcd_eq_gcd_ab (A i0 in1) (A i1 in1)
    rw [Int.gcd_def] at h
    dsimp only [c₁, c₁Nat, k, ℓ]
    linarith
  obtain ⟨q₁, hq1⟩ : c₁ ∣ A i0 in1 := Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
  obtain ⟨q₂, hq2⟩ : c₁ ∣ A i1 in1 := Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _)
  have hdet : k * q₁ + ℓ * q₂ = 1 :=
    mul_left_cancel₀ hc1_ne (by linear_combination hbez - k * hq1 - ℓ * hq2)
  let c₂ : ℤ := ℓ * A i1 i0 - k * A in1 in1
  let c₃ : ℤ := q₁ * A i1 i0 + q₂ * A in1 in1
  let S_tail : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ 2 ≤ j.val ∧ j.val < n - 1
  let c₄ : ℕ := S_tail.gcd fun j ↦ (A j in1).natAbs
  have hc1234 : Nat.gcd (Nat.gcd c₁.natAbs (Nat.gcd c₂.natAbs c₃.natAbs)) c₄ = 1 := by
    apply nat_coprime_of_no_common_prime
    intro p hp hp123 hpc4
    have hpc1 : (p : ℤ) ∣ c₁ := Int.natCast_dvd.mpr (dvd_trans hp123 (Nat.gcd_dvd_left _ _))
    have hp23 : p ∣ Nat.gcd c₂.natAbs c₃.natAbs := dvd_trans hp123 (Nat.gcd_dvd_right _ _)
    have hpc2 : (p : ℤ) ∣ c₂ := Int.natCast_dvd.mpr (dvd_trans hp23 (Nat.gcd_dvd_left _ _))
    have hpc3 : (p : ℤ) ∣ c₃ := Int.natCast_dvd.mpr (dvd_trans hp23 (Nat.gcd_dvd_right _ _))
    have hpa21 : (p : ℤ) ∣ A i1 i0 := by
      rw [show A i1 i0 =
        q₂ * c₂ + k * c₃ by dsimp only [c₂, c₃]; linear_combination A i1 i0 * hdet.symm]
      exact dvd_add (dvd_mul_of_dvd_right hpc2 _) (dvd_mul_of_dvd_right hpc3 _)
    have hpann : (p : ℤ) ∣ A in1 in1 := by
      rw [show A in1 in1 = -q₁ * c₂ + ℓ * c₃ by
        dsimp only [c₂, c₃]; linear_combination A in1 in1 * hdet.symm]
      exact dvd_add (dvd_mul_of_dvd_right hpc2 _) (dvd_mul_of_dvd_right hpc3 _)
    have hpcol : p ∣ Matrix.vecGcd fun i : Fin n ↦ A i in1 := by
      rw [Matrix.dvd_vecGcd_iff]
      intro i
      by_cases hi0 : i.val = 0
      · rw [show i = i0 from Fin.ext hi0]
        exact Int.natCast_dvd.mp (hq1 ▸ dvd_mul_of_dvd_left hpc1 _)
      · by_cases hi1 : i.val = 1
        · rw [show i = i1 from Fin.ext hi1]
          exact Int.natCast_dvd.mp (hq2 ▸ dvd_mul_of_dvd_left hpc1 _)
        · by_cases hin : i.val = n - 1
          · rw [show i = in1 from Fin.ext hin]
            exact Int.natCast_dvd.mp hpann
          · exact dvd_trans hpc4 (Finset.gcd_dvd
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, by omega⟩))
    have h1 : p ∣ Nat.gcd (A i1 i0).natAbs (Matrix.vecGcd fun i : Fin n ↦ A i in1) :=
      Nat.dvd_gcd (Int.natCast_dvd.mp hpa21) hpcol
    rw [htypeGcd] at h1
    exact hp.not_dvd_one h1
  let G : ℕ := Nat.gcd c₃.natAbs c₄
  by_cases hG : G = 0
  · have ⟨hc3_zero, hc4_zero⟩ := Nat.gcd_eq_zero_iff.mp hG
    have hc12 : Nat.gcd c₁.natAbs c₂.natAbs = 1 := by simpa [hc3_zero, hc4_zero] using hc1234
    let t₀ : ℤ := Int.gcdA c₁ c₂
    let s₀ : ℤ := Int.gcdB c₁ c₂
    have hlin : t₀ * c₁ + s₀ * c₂ = 1 := by
      have h := Int.gcd_eq_gcd_ab c₁ c₂
      rw [Int.gcd_def, hc12] at h
      push_cast at h
      dsimp only [t₀, s₀]
      linarith
    have hgcd_t0 : Nat.gcd (A i1 i0).natAbs (Nat.gcd c₂.natAbs t₀.natAbs) = 1 := by
      apply nat_coprime_of_no_common_prime
      intro p hp _ hpct
      have hpc2 : (p : ℤ) ∣ c₂ := Int.natCast_dvd.mpr (dvd_trans hpct (Nat.gcd_dvd_left _ _))
      have hpt0 : (p : ℤ) ∣ t₀ := Int.natCast_dvd.mpr (dvd_trans hpct (Nat.gcd_dvd_right _ _))
      exact hp.not_dvd_one (Int.natCast_dvd.mp
        (hlin ▸ dvd_add (dvd_mul_of_dvd_left hpt0 _) (dvd_mul_of_dvd_right hpc2 _)))
    obtain ⟨m, hm⟩ := exists_int_gcd_linear_comb ha21 hgcd_t0
    let s : ℤ := s₀ - m * c₁
    let t : ℤ := t₀ + m * c₂
    have hlin_st : t * c₁ + s * c₂ = 1 := by dsimp only [s, t]; linear_combination hlin
    have hcop_st : Nat.Coprime s.natAbs t.natAbs := by
      apply nat_coprime_of_no_common_prime
      intro p hp hps hpt
      exact hp.not_dvd_one (Int.natCast_dvd.mp (hlin_st ▸ dvd_add
        (dvd_mul_of_dvd_left (Int.natCast_dvd.mpr hpt) _)
        (dvd_mul_of_dvd_left (Int.natCast_dvd.mpr hps) _)))
    apply minOrbitGen_lt_of_twoVec_minorGcd_eq_one hn A (testVec s t)
    apply minorGcd_eq_one_of_natAbs_dvd_one
    have ⟨hdvd1', _⟩ := minorGcd_dvd_bezout_pair hn hH0 hbez rfl rfl hq1 hq2 hcop_st hm
    rw [hlin_st] at hdvd1'
    exact hdvd1'
  · let P : Finset ℕ := G.primeFactors
    let P₁ : Finset ℕ := P.filter fun p ↦ ¬((p : ℤ) ∣ c₁)
    let P₂ : Finset ℕ := P.filter fun p ↦ (p : ℤ) ∣ c₁ ∧ ¬((p : ℤ) ∣ A i1 i0)
    have hP1_prime : ∀ q ∈ P₁, q.Prime := fun q hq ↦
      Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
    have hP2_prime : ∀ q ∈ P₂, q.Prime := fun q hq ↦
      Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
    let sNat : ℕ := ∏ p ∈ P₁, p
    let tNat : ℕ := ∏ p ∈ P₂, p
    let s : ℤ := sNat
    let t : ℤ := tNat
    have hcop_st : Nat.Coprime s.natAbs t.natAbs := by
      apply nat_coprime_of_no_common_prime
      intro p hp hps hpt
      have hp1 : p ∈ P₁ :=
        (prime_dvd_finset_prod_primes hP1_prime hp).mp (by simpa only [s,
          Int.natAbs_natCast] using hps)
      have hp2 : p ∈ P₂ :=
        (prime_dvd_finset_prod_primes hP2_prime hp).mp (by simpa only [t,
          Int.natAbs_natCast] using hpt)
      exact (Finset.mem_filter.mp hp1).2 (Finset.mem_filter.mp hp2).2.1
    have hcop_a21t : Nat.Coprime (A i1 i0).natAbs t.natAbs := by
      apply nat_coprime_of_no_common_prime
      intro p hp hpa hpt
      have hp2 : p ∈ P₂ :=
        (prime_dvd_finset_prod_primes hP2_prime hp).mp (by simpa only [t,
          Int.natAbs_natCast] using hpt)
      exact (Finset.mem_filter.mp hp2).2.2 (Int.natCast_dvd.mpr hpa)
    apply minOrbitGen_lt_of_twoVec_minorGcd_eq_one hn A (testVec s t)
    apply minorGcd_eq_one_of_natAbs_dvd_one
    have ⟨hdvd_lin, hdvd_sc3⟩ :=
      minorGcd_dvd_bezout_pair hn hH0 hbez rfl rfl hq1 hq2 hcop_st hcop_a21t
    have hdvd_tc4 : (twoVecMatrix A (testVec s t)).minorGcd.natAbs ∣ t.natAbs * c₄ :=
      minorGcd_dvd_tail hn hH0 hcop_st
    have hM_one : Nat.gcd (Nat.gcd (s * c₃).natAbs (t.natAbs * c₄))
        (t * c₁ + s * c₂).natAbs = 1 := by
      apply nat_coprime_of_no_common_prime
      intro p hp hp12 hplin
      have hpsc3 : p ∣ sNat * c₃.natAbs := by
        simpa only [s, Int.natAbs_mul,
          Int.natAbs_natCast] using dvd_trans hp12 (Nat.gcd_dvd_left _ _)
      have hptc4 : p ∣ tNat * c₄ := by
        simpa only [t, Int.natAbs_natCast] using dvd_trans hp12 (Nat.gcd_dvd_right _ _)
      have hpP : p ∈ P := by
        rcases hp.dvd_mul.mp hpsc3 with hps | hpc3
        · exact (Finset.mem_filter.mp ((prime_dvd_finset_prod_primes hP1_prime hp).mp hps)).1
        · rcases hp.dvd_mul.mp hptc4 with hpt | hpc4
          · exact (Finset.mem_filter.mp ((prime_dvd_finset_prod_primes hP2_prime hp).mp hpt)).1
          · exact Nat.mem_primeFactors.mpr ⟨hp, Nat.dvd_gcd hpc3 hpc4, hG⟩
      have hplin' : (p : ℤ) ∣ t * c₁ + s * c₂ := Int.natCast_dvd.mpr hplin
      by_cases hpc1 : (p : ℤ) ∣ c₁
      · have hnot_s : ¬((p : ℤ) ∣ s) := by
          rw [Int.natCast_dvd_natCast, prime_dvd_finset_prod_primes hP1_prime hp]
          exact fun hmem ↦ (Finset.mem_filter.mp hmem).2 hpc1
        have hpsc2 : (p : ℤ) ∣ s * c₂ := (dvd_add_right (dvd_mul_of_dvd_right hpc1 _)).mp hplin'
        have hpc2 : (p : ℤ) ∣ c₂ := (prime_dvd_int_mul hp hpsc2).resolve_left hnot_s
        have hpG : p ∣ G := Nat.dvd_of_mem_primeFactors hpP
        have h1 : p ∣ Nat.gcd (Nat.gcd c₁.natAbs (Nat.gcd c₂.natAbs c₃.natAbs)) c₄ :=
          Nat.dvd_gcd (Nat.dvd_gcd (Int.natCast_dvd.mp hpc1)
            (Nat.dvd_gcd (Int.natCast_dvd.mp hpc2) (dvd_trans hpG (Nat.gcd_dvd_left _ _))))
            (dvd_trans hpG (Nat.gcd_dvd_right _ _))
        rw [hc1234] at h1
        exact hp.not_dvd_one h1
      · have hps : (p : ℤ) ∣ s := Int.natCast_dvd_natCast.mpr
          (Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr ⟨hpP, hpc1⟩))
        have hptc1 : (p : ℤ) ∣ t * c₁ := (dvd_add_left (dvd_mul_of_dvd_left hps _)).mp hplin'
        have hpt : (p : ℤ) ∣ t := (prime_dvd_int_mul hp hptc1).resolve_right hpc1
        have hp2 : p ∈ P₂ :=
          (prime_dvd_finset_prod_primes hP2_prime hp).mp (Int.natCast_dvd_natCast.mp hpt)
        exact hpc1 (Finset.mem_filter.mp hp2).2.1
    have hgM : (twoVecMatrix A (testVec s t)).minorGcd.natAbs ∣
        Nat.gcd (Nat.gcd (s * c₃).natAbs (t.natAbs * c₄)) (t * c₁ + s * c₂).natAbs :=
      Nat.dvd_gcd (Nat.dvd_gcd hdvd_sc3 hdvd_tc4) hdvd_lin
    rwa [hM_one] at hgM

/-! ### Combined Lemma 3.6 -/

/-- Lemma 3.6: if $A$ is an $n \times n$ integer matrix of type $\mathcal{H}_n$ ($n \ge 3$)
satisfying one of Conditions (I), (II), or (III), then $m_A < n$. -/
theorem lemma_3_6_minOrbitGen_lt_of_typeHn {n : ℕ} (hn : 3 ≤ n)
    (A : Matrix (Fin n) (Fin n) ℤ) (hA : IsTypeHn A)
    (hcond : IsTypeHnCondI hn A ∨ IsTypeHnCondII hn A ∨ IsTypeHnCondIII hn A) :
    minOrbitGen A < n := by
  rcases hcond with hI | hII | hIII
  · exact lemma_3_6_caseI hn A hA hI
  · exact lemma_3_6_caseII hn A hA hII
  · exact lemma_3_6_caseIII hn A hA hIII

end Papers.arxiv_2306_07602
