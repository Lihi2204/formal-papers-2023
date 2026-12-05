module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Debopam Chakraborty, Vinodkumar Ghale,
   "Heronian elliptic curves and the size of the $2$-Selmer group", arXiv:2301.08099,
   https://arxiv.org/abs/2301.08099v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_08099.MainTheorems

import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic.NormNum.Prime

/-!
# Concrete Examples, Non-Vacuity Witnesses, and Table 1 Computations

Formalizes general Heronian elliptic curve smoothness (`main.tex:141`), non-vacuity witnesses for
both branches of Lemma 2.1 (, lines 160–165), all 20 rows of Table 1
(`main.tex:247–286`), and formal disproofs/corrections for Table 1 Row 16 (`main.tex:277`) and
Row 18 (`main.tex:281`).
-/

public section

namespace Papers.arxiv_2301_08099

open WeierstrassCurve PaperLib.WeierstrassCurve

/-! ### Smoothness of the general Heronian elliptic curve and Lemma 2.1 witnesses -/

/-- For any nonzero rational numbers $n$ and $\tau$, the general Heronian curve
$E : y^2 = x(x - n\tau)(x + n\tau^{-1})$ is elliptic over $\mathbb{Q}$. -/
theorem isElliptic_generalHeronianCurve {n τ : ℚ} (hn : n ≠ 0) (hτ : τ ≠ 0) :
    (generalHeronianCurve n τ).toAffine.IsElliptic := by
  have h12 : (0 : ℚ) ≠ n * τ := (mul_ne_zero hn hτ).symm
  have h13 : (0 : ℚ) ≠ -n * τ⁻¹ := (mul_ne_zero (neg_ne_zero.mpr hn) (inv_ne_zero hτ)).symm
  have h23 : n * τ ≠ -n * τ⁻¹ := by
    intro h
    have h' := congrArg (fun x : ℚ ↦ x * τ) h
    field_simp [hτ] at h'
    have hpos : (0 : ℚ) < τ ^ 2 + 1 := by positivity
    linarith
  rw [generalHeronianCurve_def]
  exact isElliptic_splitCubic_of_ne (by simp) h12 h13 h23

/-- Non-vacuity witness for the first branch of Lemma 2.1 (`homogSol_padic_val_cases`):
at $l = 2$, $n = 3$, $b_1 = 1$, $b_2 = 10$, $(z_1, z_2, z_3) = (1, 0, 1) \in \mathbb{Q}_2^3$
solves the homogeneous space equations with $v_2(z_i) \ge 0$ for $i = 1, 2, 3$. -/
theorem homogSol_padic_val_cases_witness_nonneg :
    Squarefree (1 : ℤ) ∧ Squarefree (10 : ℤ) ∧
    SplitCubicHomogSol (0 : ℚ_[2]) 1 (-(3 : ℚ_[2]) ^ 2) 1 10 1 0 1 ∧
    0 ≤ (1 : ℚ_[2]).valuation ∧ 0 ≤ (0 : ℚ_[2]).valuation ∧ 0 ≤ (1 : ℚ_[2]).valuation := by
  have hsf10 : Squarefree (10 : ℤ) := by
    rw [show (10 : ℤ) = (2 : ℕ) * (5 : ℕ) by norm_num, ← Nat.cast_mul]
    exact Int.squarefree_natCast.mpr
      (Nat.squarefree_mul_iff.mpr ⟨by decide, Nat.prime_two.squarefree, Nat.prime_five.squarefree⟩)
  refine ⟨squarefree_one, hsf10, by rw [splitCubicHomogSol_def]; exact ⟨by norm_num, by norm_num⟩,
    ?_, ?_, ?_⟩ <;> simp

/-- Non-vacuity witness for the second branch of Lemma 2.1 (`homogSol_padic_val_cases`):
at $l = 2$, $n = 3$, $b_1 = 1$, $b_2 = 5$, $(z_1, z_2, z_3) = (3/2, 1/2, 3/2) \in \mathbb{Q}_2^3$
solves the homogeneous space equations with $v_2(z_1) = v_2(z_2) = v_2(z_3) = -1$. -/
theorem homogSol_padic_val_cases_witness_neg :
    Squarefree (1 : ℤ) ∧ Squarefree (5 : ℤ) ∧
    SplitCubicHomogSol (0 : ℚ_[2]) 1 (-(3 : ℚ_[2]) ^ 2) 1 5 (3 / 2) (1 / 2) (3 / 2) ∧
    ∃ k : ℕ, 0 < k ∧ (3 / 2 : ℚ_[2]) ≠ 0 ∧ (1 / 2 : ℚ_[2]) ≠ 0 ∧ (3 / 2 : ℚ_[2]) ≠ 0 ∧
      (3 / 2 : ℚ_[2]).valuation = -(k : ℤ) ∧
      (1 / 2 : ℚ_[2]).valuation = -(k : ℤ) ∧
      (3 / 2 : ℚ_[2]).valuation = -(k : ℤ) := by
  have hsf5 : Squarefree (5 : ℤ) := (Nat.prime_iff_prime_int.mp Nat.prime_five).squarefree
  have hv2 : (2 : ℚ_[2]).valuation = 1 := by simp
  have hv12 : (1 / 2 : ℚ_[2]).valuation = -(1 : ℤ) := by
    rw [one_div, Padic.valuation_inv, hv2]
  have hv3 : (3 : ℚ_[2]).valuation = 0 := by
    change ((3 : ℤ) : ℚ_[2]).valuation = 0
    rw [Padic.valuation_intCast, padicValInt.eq_zero_of_not_dvd (by norm_num), Nat.cast_zero]
  have hv32 : (3 / 2 : ℚ_[2]).valuation = -(1 : ℤ) := by
    rw [div_eq_mul_inv, Padic.valuation_mul (by norm_num) (by norm_num), hv3,
      Padic.valuation_inv, hv2, zero_add]
  exact ⟨squarefree_one, hsf5, by rw [splitCubicHomogSol_def]; exact ⟨by norm_num, by norm_num⟩,
    ⟨1, Nat.one_pos, by norm_num, by norm_num, by norm_num, hv32, hv12, hv32⟩⟩

/-! ### Private factorization and Table 1 dispatch helpers -/

private lemma factor_step {p m : ℕ} (hp : p.Prime) (hm : Squarefree m) (hndvd : ¬ p ∣ m) :
    Squarefree (p * m) ∧
    (∀ k : ℕ, primeModEightCount k (p * m) =
      (if p % 8 = k then 1 else 0) + primeModEightCount k m) ∧
    (∀ r : ℕ, r.Prime → (r ∣ p * m ↔ r = p ∨ r ∣ m)) := by
  have : Fact p.Prime := ⟨hp⟩
  refine ⟨Nat.squarefree_mul_iff.mpr ⟨hp.coprime_iff_not_dvd.mpr hndvd, hp.squarefree, hm⟩,
    fun k ↦ ?_, fun r hr ↦ ?_⟩
  · rw [primeModEightCount_mul_of_coprime (hp.coprime_iff_not_dvd.mpr hndvd),
      primeModEightCount_prime]
  · rw [hr.dvd_mul, Nat.prime_dvd_prime_iff_eq hr hp]

private lemma factor2 (n p₁ p₂ : ℕ) (hfac : n = p₁ * p₂ := by norm_num)
    (hp₁ : p₁.Prime := by norm_num) (hp₂ : p₂.Prime := by norm_num)
    (h12 : ¬ p₁ ∣ p₂ := by norm_num) :
    Squarefree n ∧
    (∀ k : ℕ, primeModEightCount k n =
      (if p₁ % 8 = k then 1 else 0) + (if p₂ % 8 = k then 1 else 0)) ∧
    (∀ r : ℕ, r.Prime → (r ∣ n ↔ r = p₁ ∨ r = p₂)) := by
  subst hfac; have : Fact p₂.Prime := ⟨hp₂⟩
  obtain ⟨hsf, hcnt, hdvd⟩ := factor_step hp₁ hp₂.squarefree h12
  exact ⟨hsf, fun k ↦ by rw [hcnt, primeModEightCount_prime],
    fun r hr ↦ by rw [hdvd r hr, Nat.prime_dvd_prime_iff_eq hr hp₂]⟩

private lemma factor3 (n p₁ p₂ p₃ : ℕ) (hfac : n = p₁ * (p₂ * p₃) := by norm_num)
    (hp₁ : p₁.Prime := by norm_num) (hp₂ : p₂.Prime := by norm_num)
    (hp₃ : p₃.Prime := by norm_num) (h1 : ¬ p₁ ∣ p₂ * p₃ := by norm_num)
    (h2 : ¬ p₂ ∣ p₃ := by norm_num) :
    Squarefree n ∧
    (∀ k : ℕ, primeModEightCount k n =
      (if p₁ % 8 = k then 1 else 0) + (if p₂ % 8 = k then 1 else 0) +
      (if p₃ % 8 = k then 1 else 0)) ∧
    (∀ r : ℕ, r.Prime → (r ∣ n ↔ r = p₁ ∨ r = p₂ ∨ r = p₃)) := by
  subst hfac; obtain ⟨hsf2, hcnt2, hdvd2⟩ := factor2 (p₂ * p₃) p₂ p₃ rfl hp₂ hp₃ h2
  obtain ⟨hsf, hcnt, hdvd⟩ := factor_step hp₁ hsf2 h1
  exact ⟨hsf, fun k ↦ by rw [hcnt, hcnt2]; ring, fun r hr ↦ by rw [hdvd r hr, hdvd2 r hr]⟩

private lemma factor4 (n p₁ p₂ p₃ p₄ : ℕ) (hfac : n = p₁ * (p₂ * (p₃ * p₄)) := by norm_num)
    (hp₁ : p₁.Prime := by norm_num) (hp₂ : p₂.Prime := by norm_num)
    (hp₃ : p₃.Prime := by norm_num) (hp₄ : p₄.Prime := by norm_num)
    (h1 : ¬ p₁ ∣ p₂ * (p₃ * p₄) := by norm_num) (h2 : ¬ p₂ ∣ p₃ * p₄ := by norm_num)
    (h3 : ¬ p₃ ∣ p₄ := by norm_num) :
    Squarefree n ∧
    (∀ k : ℕ, primeModEightCount k n =
      (if p₁ % 8 = k then 1 else 0) + (if p₂ % 8 = k then 1 else 0) +
      (if p₃ % 8 = k then 1 else 0) + (if p₄ % 8 = k then 1 else 0)) ∧
    (∀ r : ℕ, r.Prime → (r ∣ n ↔ r = p₁ ∨ r = p₂ ∨ r = p₃ ∨ r = p₄)) := by
  subst hfac; obtain ⟨hsf3, hcnt3, hdvd3⟩ := factor3 _ p₂ p₃ p₄ rfl hp₂ hp₃ hp₄ h2 h3
  obtain ⟨hsf, hcnt, hdvd⟩ := factor_step hp₁ hsf3 h1
  exact ⟨hsf, fun k ↦ by rw [hcnt, hcnt3]; ring, fun r hr ↦ by rw [hdvd r hr, hdvd3 r hr]⟩

private lemma factor5 (n p₁ p₂ p₃ p₄ p₅ : ℕ)
    (hfac : n = p₁ * (p₂ * (p₃ * (p₄ * p₅))) := by norm_num)
    (hp₁ : p₁.Prime := by norm_num) (hp₂ : p₂.Prime := by norm_num)
    (hp₃ : p₃.Prime := by norm_num) (hp₄ : p₄.Prime := by norm_num)
    (hp₅ : p₅.Prime := by norm_num)
    (h1 : ¬ p₁ ∣ p₂ * (p₃ * (p₄ * p₅)) := by norm_num)
    (h2 : ¬ p₂ ∣ p₃ * (p₄ * p₅) := by norm_num)
    (h3 : ¬ p₃ ∣ p₄ * p₅ := by norm_num) (h4 : ¬ p₄ ∣ p₅ := by norm_num) :
    Squarefree n ∧
    (∀ k : ℕ, primeModEightCount k n =
      (if p₁ % 8 = k then 1 else 0) + (if p₂ % 8 = k then 1 else 0) +
      (if p₃ % 8 = k then 1 else 0) + (if p₄ % 8 = k then 1 else 0) +
      (if p₅ % 8 = k then 1 else 0)) ∧
    (∀ r : ℕ, r.Prime → (r ∣ n ↔ r = p₁ ∨ r = p₂ ∨ r = p₃ ∨ r = p₄ ∨ r = p₅)) := by
  subst hfac; obtain ⟨hsf4, hcnt4, hdvd4⟩ := factor4 _ p₂ p₃ p₄ p₅ rfl hp₂ hp₃ hp₄ hp₅ h2 h3 h4
  obtain ⟨hsf, hcnt, hdvd⟩ := factor_step hp₁ hsf4 h1
  exact ⟨hsf, fun k ↦ by rw [hcnt, hcnt4]; ring, fun r hr ↦ by rw [hdvd r hr, hdvd4 r hr]⟩

private lemma heronianPair_congr' {n : ℕ} (hn : n ≠ 0) {a₁ a₂ b₁ b₂ : ℚ}
    (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0)
    (h1 : a₁ = b₁) (h2 : a₂ = b₂) :
    heronianPair n hn ha₁ ha₂ = heronianPair n hn hb₁ hb₂ := by
  subst h1 h2; rfl

private lemma table_odd_rank0 (n q : ℕ) (hsf : Squarefree n)
    (h1 : primeModEightCount 1 n = 0) (h5 : primeModEightCount 5 n = 1)
    (hno1 : ∀ p : ℕ, p.Prime → p ∣ n → p % 8 ≠ 1)
    (huniq5 : ∀ t₁ t₂ : ℕ, t₁.Prime → t₂.Prime → t₁ ∣ n → t₂ ∣ n →
      t₁ % 8 = 5 → t₂ % 8 = 5 → t₁ = t₂)
    (hn : n ≠ 0 := by norm_num) (hodd : Odd n := by exact Nat.odd_iff.mpr (by norm_num))
    (hq : q.Prime := by norm_num) (hq_eq : n ^ 2 + 1 = 2 * q := by norm_num) :
    Nat.card (heronianSelmerGroup n hn) = 2 ^ (2 + 0) ∧
    heronianSelmerGroup n hn = heronianTorsionSubgroup n hn := by
  have hcard := card_heronianSelmerGroup_odd_of_omega5_ne_zero hn hsf hodd hq hq_eq (by omega)
  have hcl := heronianSelmerGroup_closure_odd_of_omega5_ne_zero hn hsf hodd hq hq_eq (by omega)
  have hs1 : {x | ∃ (p : ℕ) (hp : p.Prime), p ∣ n ∧ p % 8 = 1 ∧
      x = heronianPair n hn (Nat.cast_ne_zero.mpr hp.ne_zero) one_ne_zero} = ∅ :=
    Set.eq_empty_of_forall_notMem fun _ ⟨p, hp, hpn, hp1, _⟩ ↦ hno1 p hp hpn hp1
  have hs5 : {x | ∃ (t₁ t₂ : ℕ) (ht₁ : t₁.Prime) (ht₂ : t₂.Prime),
      t₁ ∣ n ∧ t₂ ∣ n ∧ t₁ ≠ t₂ ∧ t₁ % 8 = 5 ∧ t₂ % 8 = 5 ∧
      x = heronianPair n hn
        (Nat.cast_ne_zero.mpr (mul_ne_zero ht₁.ne_zero ht₂.ne_zero)) one_ne_zero} = ∅ :=
    Set.eq_empty_of_forall_notMem fun _ ⟨t₁, t₂, ht₁, ht₂, ht1n, ht2n, hne, ht1_8, ht2_8, _⟩ ↦
      hne (huniq5 t₁ t₂ ht₁ ht₂ ht1n ht2n ht1_8 ht2_8)
  rw [h1, h5] at hcard
  rw [hs1, hs5, Set.union_empty, Set.union_empty, Subgroup.closure_eq] at hcl
  exact ⟨hcard, hcl⟩

private lemma table_odd_rank1_pair5 (n q a b : ℕ) (hsf : Squarefree n)
    (h1 : primeModEightCount 1 n = 0) (h5 : primeModEightCount 5 n = 2)
    (hno1 : ∀ p : ℕ, p.Prime → p ∣ n → p % 8 ≠ 1)
    (honly5 : ∀ t : ℕ, t.Prime → t ∣ n → t % 8 = 5 → t = a ∨ t = b)
    (hn : n ≠ 0 := by norm_num) (hodd : Odd n := by exact Nat.odd_iff.mpr (by norm_num))
    (hq : q.Prime := by norm_num) (hq_eq : n ^ 2 + 1 = 2 * q := by norm_num)
    (ha : a.Prime := by norm_num) (hb : b.Prime := by norm_num)
    (han : a ∣ n := by norm_num) (hbn : b ∣ n := by norm_num)
    (hab : a ≠ b := by norm_num) (ha8 : a % 8 = 5 := by norm_num)
    (hb8 : b % 8 = 5 := by norm_num) :
    Nat.card (heronianSelmerGroup n hn) = 2 ^ (2 + 1) ∧
    heronianSelmerGroup n hn = Subgroup.closure
      ((heronianTorsionSubgroup n hn : Set _) ∪
        {heronianPair n hn (Nat.cast_ne_zero.mpr (mul_ne_zero ha.ne_zero hb.ne_zero))
          one_ne_zero}) := by
  have hcard := card_heronianSelmerGroup_odd_of_omega5_ne_zero hn hsf hodd hq hq_eq (by omega)
  have hcl := heronianSelmerGroup_closure_odd_of_omega5_ne_zero hn hsf hodd hq hq_eq (by omega)
  have hs1 : {x | ∃ (p : ℕ) (hp : p.Prime), p ∣ n ∧ p % 8 = 1 ∧
      x = heronianPair n hn (Nat.cast_ne_zero.mpr hp.ne_zero) one_ne_zero} = ∅ :=
    Set.eq_empty_of_forall_notMem fun _ ⟨p, hp, hpn, hp1, _⟩ ↦ hno1 p hp hpn hp1
  have hs5 : {x | ∃ (t₁ t₂ : ℕ) (ht₁ : t₁.Prime) (ht₂ : t₂.Prime),
      t₁ ∣ n ∧ t₂ ∣ n ∧ t₁ ≠ t₂ ∧ t₁ % 8 = 5 ∧ t₂ % 8 = 5 ∧
      x = heronianPair n hn
        (Nat.cast_ne_zero.mpr (mul_ne_zero ht₁.ne_zero ht₂.ne_zero)) one_ne_zero} =
      {heronianPair n hn (Nat.cast_ne_zero.mpr (mul_ne_zero ha.ne_zero hb.ne_zero))
        one_ne_zero} := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    refine ⟨?_, fun rfl ↦ ⟨a, b, ha, hb, han, hbn, hab, ha8, hb8, rfl⟩⟩
    rintro ⟨t₁, t₂, ht₁, ht₂, ht1n, ht2n, hne, ht1_8, ht2_8, rfl⟩
    rcases honly5 t₁ ht₁ ht1n ht1_8 with rfl | rfl <;>
      rcases honly5 t₂ ht₂ ht2n ht2_8 with rfl | rfl
    · exact absurd rfl hne
    · rfl
    · exact heronianPair_congr' hn _ _ _ _ (by push_cast; ring) rfl
    · exact absurd rfl hne
  rw [h1, h5] at hcard; rw [hs1, hs5, Set.union_empty] at hcl; exact ⟨hcard, hcl⟩

private lemma table_odd_omega5_eq_zero (n q r₁ : ℕ) (hsf : Squarefree n)
    (h1 : primeModEightCount 1 n = r₁) (h5 : primeModEightCount 5 n = 0)
    (S : Set (splitCubic 0 1 (-(n : ℚ) ^ 2)).toAffine.M)
    (hn : n ≠ 0 := by norm_num) (hodd : Odd n := by exact Nat.odd_iff.mpr (by norm_num))
    (hq : q.Prime := by norm_num) (hq_eq : n ^ 2 + 1 = 2 * q := by norm_num)
    (hS : ∀ x, x ∈ S ↔ ∃ (p : ℕ) (hp : p.Prime), p ∣ n ∧ p % 8 = 1 ∧
      x = heronianPair n hn (Nat.cast_ne_zero.mpr hp.ne_zero) one_ne_zero) :
    Nat.card (heronianSelmerGroup n hn) = 2 ^ (2 + (r₁ + 1)) ∧
    heronianSelmerGroup n hn = Subgroup.closure
      ((heronianTorsionSubgroup n hn : Set _) ∪ S ∪
        {heronianPair n hn one_ne_zero (Nat.cast_ne_zero.mpr hq.ne_zero)}) := by
  have hcard := card_heronianSelmerGroup_odd_of_omega5_eq_zero hn hsf hodd hq hq_eq h5
  have hcl := heronianSelmerGroup_closure_odd_of_omega5_eq_zero hn hsf hodd hq hq_eq h5
  rw [h1] at hcard
  rw [show {x | ∃ (p : ℕ) (hp : p.Prime), p ∣ n ∧ p % 8 = 1 ∧
    x = heronianPair n hn (Nat.cast_ne_zero.mpr hp.ne_zero) one_ne_zero} = S from
    Set.ext fun x ↦ (hS x).symm] at hcl
  exact ⟨hcard, hcl⟩

private lemma table_even_gen (n q r₁ r₅ : ℕ) (hsf : Squarefree n)
    (h1 : primeModEightCount 1 n = r₁) (h5 : primeModEightCount 5 n = r₅)
    (S : Set (splitCubic 0 1 (-(n : ℚ) ^ 2)).toAffine.M)
    (hn : n ≠ 0 := by norm_num) (heven : Even n := by exact Nat.even_iff.mpr (by norm_num))
    (hq : q.Prime := by norm_num) (hq_eq : n ^ 2 + 1 = q := by norm_num)
    (hS : ∀ x, x ∈ S ↔ ∃ (p : ℕ) (hp : p.Prime), p ∣ n ∧ (p % 8 = 1 ∨ p % 8 = 5) ∧
      x = heronianPair n hn (Nat.cast_ne_zero.mpr hp.ne_zero) one_ne_zero) :
    Nat.card (heronianSelmerGroup n hn) = 2 ^ (2 + (r₁ + r₅)) ∧
    heronianSelmerGroup n hn = Subgroup.closure
      ((heronianTorsionSubgroup n hn : Set _) ∪ S) := by
  have hcard := card_heronianSelmerGroup_even hn hsf heven hq hq_eq
  have hcl := heronianSelmerGroup_closure_even hn hsf heven hq hq_eq
  rw [h1, h5] at hcard
  rw [show {x | ∃ (p : ℕ) (hp : p.Prime), p ∣ n ∧ (p % 8 = 1 ∨ p % 8 = 5) ∧
    x = heronianPair n hn (Nat.cast_ne_zero.mpr hp.ne_zero) one_ne_zero} = S from
    Set.ext fun x ↦ (hS x).symm] at hcl
  exact ⟨hcard, hcl⟩

private def powModAux : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, m => 1 % m
  | k + 1, a, e, m =>
    let r := powModAux k a (e / 2) m
    let sq := r * r % m
    if e % 2 = 0 then sq else sq * a % m

private lemma powModAux_spec (k a e m : ℕ) (he : e < 2 ^ k) :
    (powModAux k a e m : ZMod m) = (a : ZMod m) ^ e := by
  induction k generalizing e with
  | zero =>
    have he0 : e = 0 := by omega
    subst he0; simp [powModAux]
  | succ k ih =>
    simp only [powModAux]
    have hlt : e / 2 < 2 ^ k := by
      have : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      omega
    split_ifs with hev
    · have heq : e / 2 + e / 2 = e := by omega
      push_cast [ZMod.natCast_mod]
      rw [ih (e / 2) hlt, ← pow_add, heq]
    · have heq : e / 2 + e / 2 + 1 = e := by omega
      push_cast [ZMod.natCast_mod]
      rw [ih (e / 2) hlt, ← pow_add, ← pow_succ, heq]

private lemma prime_dvd_list_prod {p : ℕ} (hp : p.Prime) :
    ∀ {ps : List ℕ}, p ∣ ps.prod → ∃ r ∈ ps, p ∣ r
  | [], h => absurd (Nat.dvd_one.mp h) hp.ne_one
  | r :: rs, h => by
    rw [List.prod_cons] at h
    rcases hp.dvd_mul.mp h with hr | hrs
    · exact ⟨r, List.mem_cons_self, hr⟩
    · obtain ⟨t, ht, hpt⟩ := prime_dvd_list_prod hp hrs
      exact ⟨t, List.mem_cons_of_mem r ht, hpt⟩

private lemma prime_of_lucas_cert (q a : ℕ) (ps : List ℕ)
    (hq1 : 1 < q := by norm_num) (hlt : q - 1 < 2 ^ 32 := by norm_num)
    (hprod : ps.prod = q - 1 := by norm_num)
    (hps : ∀ p ∈ ps, p.Prime)
    (ha1 : powModAux 32 a (q - 1) q = 1 := by decide)
    (ha_ne : ps.all (fun p ↦ decide (powModAux 32 a ((q - 1) / p) q ≠ 1 ∧
      powModAux 32 a ((q - 1) / p) q < q)) = true := by decide) :
    q.Prime := by
  have : Fact (1 < q) := ⟨hq1⟩
  refine lucas_primality q (a : ZMod q) ?_ ?_
  · rw [← powModAux_spec 32 a (q - 1) q hlt, ha1]; simp
  · intro p hp hpdvd
    rw [← hprod] at hpdvd
    obtain ⟨r, hr_mem, hpr⟩ := prime_dvd_list_prod hp hpdvd
    have heq : p = r := (Nat.prime_dvd_prime_iff_eq hp (hps r hr_mem)).mp hpr
    subst heq
    have hchk := of_decide_eq_true (List.all_eq_true.mp ha_ne p hr_mem)
    intro h1
    rw [← powModAux_spec 32 a ((q - 1) / p) q
      (lt_of_le_of_lt (Nat.div_le_self _ _) hlt)] at h1
    have hmod := congrArg ZMod.val h1
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hchk.2, ZMod.val_one] at hmod
    exact hchk.1 hmod

private lemma prime_60372901 : Nat.Prime 60372901 :=
  prime_of_lucas_cert 60372901 19 [2, 2, 3, 3, 5, 5, 7, 7, 37, 37]
    (hps := fun p hp ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)

/-! ### Table 1 (`main.tex`, lines 247–286): all 20 curves -/

/-- **Table 1, Row 1 (`main.tex:247`)**: $n = 3 \cdot 5 = 15$, $q = 113$, rank $0$. -/
theorem table1_row1_n15 :
    Nat.card (heronianSelmerGroup 15 (by norm_num)) = 2 ^ (2 + 0) ∧
    heronianSelmerGroup 15 (by norm_num) = heronianTorsionSubgroup 15 (by norm_num) := by
  obtain ⟨hsf, hcnt, hdvd⟩ := factor2 15 3 5
  exact table_odd_rank0 15 113 hsf (by simp [hcnt]) (by simp [hcnt])
    (fun p hp hpn ↦ by rw [hdvd p hp] at hpn; omega)
    (fun t₁ t₂ ht₁ ht₂ ht1n ht2n _ _ ↦ by rw [hdvd t₁ ht₁] at ht1n; rw [hdvd t₂ ht₂] at ht2n; omega)

/-- **Table 1, Row 2 (`main.tex:249`)**: $n = 3 \cdot 5 \cdot 7 \cdot 11 = 1155$, $q = 667013$,
rank $0$. -/
theorem table1_row2_n1155 :
    Nat.card (heronianSelmerGroup 1155 (by norm_num)) = 2 ^ (2 + 0) ∧
    heronianSelmerGroup 1155 (by norm_num) = heronianTorsionSubgroup 1155 (by norm_num) := by
  obtain ⟨hsf, hcnt, hdvd⟩ := factor4 1155 3 5 7 11
  exact table_odd_rank0 1155 667013 hsf (by simp [hcnt]) (by simp [hcnt])
    (fun p hp hpn ↦ by rw [hdvd p hp] at hpn; omega)
    (fun t₁ t₂ ht₁ ht₂ ht1n ht2n _ _ ↦ by rw [hdvd t₁ ht₁] at ht1n; rw [hdvd t₂ ht₂] at ht2n; omega)

/-- **Table 1, Row 3 (`main.tex:251`)**: $n = 5 \cdot 11 \cdot 13 = 715$, $q = 255613$,
rank $1$, generator $(65, 1)$. -/
theorem table1_row3_n715 :
    Nat.card (heronianSelmerGroup 715 (by norm_num)) = 2 ^ (2 + 1) ∧
    heronianSelmerGroup 715 (by norm_num) = Subgroup.closure
      ((heronianTorsionSubgroup 715 (by norm_num) : Set _) ∪
        {heronianPair 715 (by norm_num) (by norm_num : (65 : ℚ) ≠ 0) one_ne_zero}) := by
  obtain ⟨hsf, hcnt, hdvd⟩ := factor3 715 5 11 13
  have h := table_odd_rank1_pair5 715 255613 5 13 hsf (by simp [hcnt]) (by simp [hcnt])
    (fun p hp hpn ↦ by rw [hdvd p hp] at hpn; omega)
    (fun t ht htn _ ↦ by rw [hdvd t ht] at htn; omega)
  simpa [heronianPair_congr' (by norm_num : (715 : ℕ) ≠ 0) _ _ _ _
    (by norm_num : ((5 : ℕ) * (13 : ℕ) : ℚ) = 65) rfl] using h

/-- **Table 1, Row 4 (`main.tex:253`)**: $n = 5 \cdot 17 = 85$, $q = 3613$, rank $1$,
generator $(17, 1)$. -/
theorem table1_row4_n85 :
    Nat.card (heronianSelmerGroup 85 (by norm_num)) = 2 ^ (2 + 1) ∧
    heronianSelmerGroup 85 (by norm_num) = Subgroup.closure
      ((heronianTorsionSubgroup 85 (by norm_num) : Set _) ∪
        {heronianPair 85 (by norm_num) (by norm_num : (17 : ℚ) ≠ 0) one_ne_zero}) := by
  obtain ⟨hsf, hcnt, hdvd⟩ := factor2 85 5 17
  have hcard := card_heronianSelmerGroup_odd_of_omega5_ne_zero (by norm_num) hsf
    (by decide) (by norm_num : Nat.Prime 3613) (by norm_num) (by simp [hcnt])
  have hcl := heronianSelmerGroup_closure_odd_of_omega5_ne_zero (by norm_num) hsf
    (by decide) (by norm_num : Nat.Prime 3613) (by norm_num) (by simp [hcnt])
  have hs1 : {x | ∃ (p : ℕ) (hp : p.Prime), p ∣ 85 ∧ p % 8 = 1 ∧
      x = heronianPair 85 (by norm_num) (Nat.cast_ne_zero.mpr hp.ne_zero) one_ne_zero} =
      {heronianPair 85 (by norm_num) (by norm_num : (17 : ℚ) ≠ 0) one_ne_zero} := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    refine ⟨?_, fun rfl ↦ ⟨17, by norm_num, by norm_num, by norm_num, rfl⟩⟩
    rintro ⟨p, hp, hpn, hp1, rfl⟩; rw [hdvd p hp] at hpn
    rcases hpn with rfl | rfl <;> first | omega | rfl
  have hs5 : {x | ∃ (t₁ t₂ : ℕ) (ht₁ : t₁.Prime) (ht₂ : t₂.Prime),
      t₁ ∣ 85 ∧ t₂ ∣ 85 ∧ t₁ ≠ t₂ ∧ t₁ % 8 = 5 ∧ t₂ % 8 = 5 ∧
      x = heronianPair 85 (by norm_num)
        (Nat.cast_ne_zero.mpr (mul_ne_zero ht₁.ne_zero ht₂.ne_zero)) one_ne_zero} = ∅ :=
    Set.eq_empty_of_forall_notMem fun _ ⟨t₁, t₂, ht₁, ht₂, ht1n, ht2n, hne, _, _, _⟩ ↦ by
      rw [hdvd t₁ ht₁] at ht1n; rw [hdvd t₂ ht₂] at ht2n; omega
  simp only [hcnt] at hcard; rw [hs1, hs5, Set.union_empty] at hcl; exact ⟨hcard, hcl⟩

/-- **Table 1, Row 5 (`main.tex:255`)**: $n = 17 \cdot 23 = 391$, $q = 76441$, rank $2$,
generators $(17, 1), (1, 76441)$. -/
theorem table1_row5_n391 :
    Nat.card (heronianSelmerGroup 391 (by norm_num)) = 2 ^ (2 + 2) ∧
    heronianSelmerGroup 391 (by norm_num) = Subgroup.closure
      ((heronianTorsionSubgroup 391 (by norm_num) : Set _) ∪
        {heronianPair 391 (by norm_num) (by norm_num : (17 : ℚ) ≠ 0) one_ne_zero,
         heronianPair 391 (by norm_num) one_ne_zero (by norm_num : (76441 : ℚ) ≠ 0)}) := by
  obtain ⟨hsf, hcnt, hdvd⟩ := factor2 391 17 23
  obtain ⟨hcard, hcl⟩ := table_odd_omega5_eq_zero 391 76441 1 hsf (by simp [hcnt]) (by simp [hcnt])
    {heronianPair 391 (by norm_num) (by norm_num : (17 : ℚ) ≠ 0) one_ne_zero}
    (hS := fun x ↦ ⟨fun hx ↦ by
        rw [Set.mem_singleton_iff] at hx; subst hx
        exact ⟨17, by norm_num, by norm_num, by norm_num, rfl⟩,
      by rintro ⟨p, hp, hpn, hp1, rfl⟩; rw [hdvd p hp] at hpn
         rcases hpn with rfl | rfl <;> first | exact Set.mem_singleton_iff.mpr rfl | omega⟩)
  refine ⟨hcard, ?_⟩
  rw [hcl, heronianPair_congr' (by norm_num : (391 : ℕ) ≠ 0) one_ne_zero _ one_ne_zero
    (by norm_num : (76441 : ℚ) ≠ 0) rfl (by norm_num : ((76441 : ℕ) : ℚ) = 76441)]
  congr 1; ext x; simp; tauto

/-- **Table 1, Row 6 (`main.tex:257`)**: $n = 7 \cdot 11 \cdot 13 = 1001$, $q = 501001$,
rank $0$. -/
theorem table1_row6_n1001 :
    Nat.card (heronianSelmerGroup 1001 (by norm_num)) = 2 ^ (2 + 0) ∧
    heronianSelmerGroup 1001 (by norm_num) = heronianTorsionSubgroup 1001 (by norm_num) := by
  obtain ⟨hsf, hcnt, hdvd⟩ := factor3 1001 7 11 13
  exact table_odd_rank0 1001 501001 hsf (by simp [hcnt]) (by simp [hcnt])
    (fun p hp hpn ↦ by rw [hdvd p hp] at hpn; omega)
    (fun t₁ t₂ ht₁ ht₂ ht1n ht2n _ _ ↦ by rw [hdvd t₁ ht₁] at ht1n; rw [hdvd t₂ ht₂] at ht2n; omega)

/-- **Table 1, Row 7 (`main.tex:259`)**: $n = 3 \cdot 5 \cdot 7 \cdot 11 \cdot 19 = 21945$,
$q = 240791513$, rank $0$. -/
theorem table1_row7_n21945 :
    Nat.card (heronianSelmerGroup 21945 (by norm_num)) = 2 ^ (2 + 0) ∧
    heronianSelmerGroup 21945 (by norm_num) = heronianTorsionSubgroup 21945 (by norm_num) := by
  obtain ⟨hsf, hcnt, hdvd⟩ := factor5 21945 3 5 7 11 19
  have h10973 : Nat.Prime 10973 :=
    prime_of_lucas_cert 10973 2 [2, 2, 13, 211]
      (hps := fun p hp ↦ by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
                            rcases hp with rfl | rfl | rfl | rfl <;> norm_num)
  have hq : Nat.Prime 240791513 :=
    prime_of_lucas_cert 240791513 3 [2, 2, 2, 13, 211, 10973]
      (hps := fun p hp ↦ by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
                            rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;>
                              first | exact h10973 | norm_num)
  exact table_odd_rank0 21945 240791513 hsf (by simp [hcnt]) (by simp [hcnt])
    (fun p hp hpn ↦ by rw [hdvd p hp] at hpn; omega)
    (fun t₁ t₂ ht₁ ht₂ ht1n ht2n _ _ ↦ by rw [hdvd t₁ ht₁] at ht1n; rw [hdvd t₂ ht₂] at ht2n; omega)
    (hq := hq)

/-- **Table 1, Row 8 (`main.tex:261`)**: $n = 5 \cdot 13 \cdot 3 = 195$, $q = 19013$,
rank $1$, generator $(65, 1)$. -/
theorem table1_row8_n195 :
    Nat.card (heronianSelmerGroup 195 (by norm_num)) = 2 ^ (2 + 1) ∧
    heronianSelmerGroup 195 (by norm_num) = Subgroup.closure
      ((heronianTorsionSubgroup 195 (by norm_num) : Set _) ∪
        {heronianPair 195 (by norm_num) (by norm_num : (65 : ℚ) ≠ 0) one_ne_zero}) := by
  obtain ⟨hsf, hcnt, hdvd⟩ := factor3 195 3 5 13
  have h := table_odd_rank1_pair5 195 19013 5 13 hsf (by simp [hcnt]) (by simp [hcnt])
    (fun p hp hpn ↦ by rw [hdvd p hp] at hpn; omega)
    (fun t ht htn _ ↦ by rw [hdvd t ht] at htn; omega)
  simpa [heronianPair_congr' (by norm_num : (195 : ℕ) ≠ 0) _ _ _ _
    (by norm_num : ((5 : ℕ) * (13 : ℕ) : ℚ) = 65) rfl] using h

/-- **Table 1, Row 9 (`main.tex:263`)**: $n = 2 \cdot 3 \cdot 11 = 66$, $q = 4357$, rank $0$. -/
theorem table1_row9_n66 :
    Nat.card (heronianSelmerGroup 66 (by norm_num)) = 2 ^ (2 + 0) ∧
    heronianSelmerGroup 66 (by norm_num) = heronianTorsionSubgroup 66 (by norm_num) := by
  obtain ⟨hsf, hcnt, hdvd⟩ := factor3 66 2 3 11
  have h := table_even_gen 66 4357 0 0 hsf (by simp [hcnt]) (by simp [hcnt]) ∅
    (hS := fun _ ↦ ⟨False.elim, fun ⟨p, hp, hpn, _, _⟩ ↦ by rw [hdvd p hp] at hpn; omega⟩)
  simpa using h

/-- **Table 1, Row 10 (`main.tex:265`)**: $n = 2 \cdot 5 \cdot 13 = 130$, $q = 16901$,
rank $2$, generators $(5, 1), (13, 1)$. -/
theorem table1_row10_n130 :
    Nat.card (heronianSelmerGroup 130 (by norm_num)) = 2 ^ (2 + 2) ∧
    heronianSelmerGroup 130 (by norm_num) = Subgroup.closure
      ((heronianTorsionSubgroup 130 (by norm_num) : Set _) ∪
        {heronianPair 130 (by norm_num) (by norm_num : (5 : ℚ) ≠ 0) one_ne_zero,
         heronianPair 130 (by norm_num) (by norm_num : (13 : ℚ) ≠ 0) one_ne_zero}) := by
  obtain ⟨hsf, hcnt, hdvd⟩ := factor3 130 2 5 13
  refine table_even_gen 130 16901 0 2 hsf (by simp [hcnt]) (by simp [hcnt]) _ (hS := fun _ ↦ ?_)
  constructor
  · rintro (rfl | rfl)
    · exact ⟨5, by norm_num, by norm_num, Or.inr (by norm_num), rfl⟩
    · exact ⟨13, by norm_num, by norm_num, Or.inr (by norm_num), rfl⟩
  · rintro ⟨p, hp, hpn, _, rfl⟩; rw [hdvd p hp] at hpn
    rcases hpn with rfl | rfl | rfl <;> first | omega | simp

/-- **Table 1, Row 11 (`main.tex:267`)**: $n = 2 \cdot 7 \cdot 29 = 406$, $q = 164837$,
rank $1$, generator $(29, 1)$. -/
theorem table1_row11_n406 :
    Nat.card (heronianSelmerGroup 406 (by norm_num)) = 2 ^ (2 + 1) ∧
    heronianSelmerGroup 406 (by norm_num) = Subgroup.closure
      ((heronianTorsionSubgroup 406 (by norm_num) : Set _) ∪
        {heronianPair 406 (by norm_num) (by norm_num : (29 : ℚ) ≠ 0) one_ne_zero}) := by
  obtain ⟨hsf, hcnt, hdvd⟩ := factor3 406 2 7 29
  exact table_even_gen 406 164837 0 1 hsf (by simp [hcnt]) (by simp [hcnt]) _
    (hS := fun _ ↦ ⟨fun hx ↦ by
        rw [Set.mem_singleton_iff] at hx; subst hx
        exact ⟨29, by norm_num, by norm_num, Or.inr (by norm_num), rfl⟩,
      by rintro ⟨p, hp, hpn, _, rfl⟩; rw [hdvd p hp] at hpn
         rcases hpn with rfl | rfl | rfl <;> first | omega | simp⟩)

/-- **Table 1, Row 12 (`main.tex:269`)**: $n = 2 \cdot 5 \cdot 17 = 170$, $q = 28901$,
rank $2$, generators $(5, 1), (17, 1)$. -/
theorem table1_row12_n170 :
    Nat.card (heronianSelmerGroup 170 (by norm_num)) = 2 ^ (2 + 2) ∧
    heronianSelmerGroup 170 (by norm_num) = Subgroup.closure
      ((heronianTorsionSubgroup 170 (by norm_num) : Set _) ∪
        {heronianPair 170 (by norm_num) (by norm_num : (5 : ℚ) ≠ 0) one_ne_zero,
         heronianPair 170 (by norm_num) (by norm_num : (17 : ℚ) ≠ 0) one_ne_zero}) := by
  obtain ⟨hsf, hcnt, hdvd⟩ := factor3 170 2 5 17
  refine table_even_gen 170 28901 1 1 hsf (by simp [hcnt]) (by simp [hcnt]) _ (hS := fun _ ↦ ?_)
  constructor
  · rintro (rfl | rfl)
    · exact ⟨5, by norm_num, by norm_num, Or.inr (by norm_num), rfl⟩
    · exact ⟨17, by norm_num, by norm_num, Or.inl (by norm_num), rfl⟩
  · rintro ⟨p, hp, hpn, _, rfl⟩; rw [hdvd p hp] at hpn
    rcases hpn with rfl | rfl | rfl <;> first | omega | simp

/-- **Table 1, Row 13 (`main.tex:271`)**: $n = 2 \cdot 7 \cdot 17 \cdot 23 = 5474$,
$q = 29964677$, rank $1$, generator $(17, 1)$. -/
theorem table1_row13_n5474 :
    Nat.card (heronianSelmerGroup 5474 (by norm_num)) = 2 ^ (2 + 1) ∧
    heronianSelmerGroup 5474 (by norm_num) = Subgroup.closure
      ((heronianTorsionSubgroup 5474 (by norm_num) : Set _) ∪
        {heronianPair 5474 (by norm_num) (by norm_num : (17 : ℚ) ≠ 0) one_ne_zero}) := by
  obtain ⟨hsf, hcnt, hdvd⟩ := factor4 5474 2 7 17 23
  have hq : Nat.Prime 29964677 :=
    prime_of_lucas_cert 29964677 2 [2, 2, 7, 7, 17, 17, 23, 23]
      (hps := fun p hp ↦ by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
                            rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
                              norm_num)
  exact table_even_gen 5474 29964677 1 0 hsf (by simp [hcnt]) (by simp [hcnt]) _ (hq := hq)
    (hS := fun _ ↦ ⟨fun hx ↦ by
        rw [Set.mem_singleton_iff] at hx; subst hx
        exact ⟨17, by norm_num, by norm_num, Or.inl (by norm_num), rfl⟩,
      by rintro ⟨p, hp, hpn, _, rfl⟩; rw [hdvd p hp] at hpn
         rcases hpn with rfl | rfl | rfl | rfl <;> first | omega | simp⟩)

/-- **Table 1, Row 14 (`main.tex:273`)**: $n = 2 \cdot 3 \cdot 5 \cdot 7 \cdot 11 = 2310$,
$q = 5336101$, rank $1$, generator $(5, 1)$. -/
theorem table1_row14_n2310 :
    Nat.card (heronianSelmerGroup 2310 (by norm_num)) = 2 ^ (2 + 1) ∧
    heronianSelmerGroup 2310 (by norm_num) = Subgroup.closure
      ((heronianTorsionSubgroup 2310 (by norm_num) : Set _) ∪
        {heronianPair 2310 (by norm_num) (by norm_num : (5 : ℚ) ≠ 0) one_ne_zero}) := by
  obtain ⟨hsf, hcnt, hdvd⟩ := factor5 2310 2 3 5 7 11
  have hq : Nat.Prime 5336101 :=
    prime_of_lucas_cert 5336101 29 [2, 2, 3, 3, 5, 5, 7, 7, 11, 11]
      (hps := fun p hp ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
  exact table_even_gen 2310 5336101 0 1 hsf (by simp [hcnt]) (by simp [hcnt]) _ (hq := hq)
    (hS := fun _ ↦ ⟨fun hx ↦ by
        rw [Set.mem_singleton_iff] at hx; subst hx
        exact ⟨5, by norm_num, by norm_num, Or.inr (by norm_num), rfl⟩,
      by rintro ⟨p, hp, hpn, _, rfl⟩; rw [hdvd p hp] at hpn
         rcases hpn with rfl | rfl | rfl | rfl | rfl <;> first | omega | simp⟩)

/-- **Table 1, Row 15 (`main.tex:275`)**: $n = 2 \cdot 3 \cdot 5 \cdot 7 \cdot 13 = 2730$,
$q = 7452901$, rank $2$, generators $(5, 1), (13, 1)$. -/
theorem table1_row15_n2730 :
    Nat.card (heronianSelmerGroup 2730 (by norm_num)) = 2 ^ (2 + 2) ∧
    heronianSelmerGroup 2730 (by norm_num) = Subgroup.closure
      ((heronianTorsionSubgroup 2730 (by norm_num) : Set _) ∪
        {heronianPair 2730 (by norm_num) (by norm_num : (5 : ℚ) ≠ 0) one_ne_zero,
         heronianPair 2730 (by norm_num) (by norm_num : (13 : ℚ) ≠ 0) one_ne_zero}) := by
  obtain ⟨hsf, hcnt, hdvd⟩ := factor5 2730 2 3 5 7 13
  have hq : Nat.Prime 7452901 :=
    prime_of_lucas_cert 7452901 6 [2, 2, 3, 3, 5, 5, 7, 7, 13, 13]
      (hps := fun p hp ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
  refine table_even_gen 2730 7452901 0 2 hsf (by simp [hcnt]) (by simp [hcnt]) _ (hq := hq)
    (hS := fun _ ↦ ?_)
  constructor
  · rintro (rfl | rfl)
    · exact ⟨5, by norm_num, by norm_num, Or.inr (by norm_num), rfl⟩
    · exact ⟨13, by norm_num, by norm_num, Or.inr (by norm_num), rfl⟩
  · rintro ⟨p, hp, hpn, _, rfl⟩; rw [hdvd p hp] at hpn
    rcases hpn with rfl | rfl | rfl | rfl | rfl <;> first | omega | simp

/-- **Table 1, Row 16 (`main.tex:277`, repaired $q = 60372901$)**:
$n = 2 \cdot 3 \cdot 5 \cdot 7 \cdot 37 = 7770$, $q = 60372901$, rank $2$,
generators $(5, 1), (37, 1)$. -/
theorem table1_row16_n7770 :
    Nat.card (heronianSelmerGroup 7770 (by norm_num)) = 2 ^ (2 + 2) ∧
    heronianSelmerGroup 7770 (by norm_num) = Subgroup.closure
      ((heronianTorsionSubgroup 7770 (by norm_num) : Set _) ∪
        {heronianPair 7770 (by norm_num) (by norm_num : (5 : ℚ) ≠ 0) one_ne_zero,
         heronianPair 7770 (by norm_num) (by norm_num : (37 : ℚ) ≠ 0) one_ne_zero}) := by
  obtain ⟨hsf, hcnt, hdvd⟩ := factor5 7770 2 3 5 7 37
  refine table_even_gen 7770 60372901 0 2 hsf (by simp [hcnt]) (by simp [hcnt]) _
    (hq := prime_60372901) (hS := fun _ ↦ ?_)
  constructor
  · rintro (rfl | rfl)
    · exact ⟨5, by norm_num, by norm_num, Or.inr (by norm_num), rfl⟩
    · exact ⟨37, by norm_num, by norm_num, Or.inr (by norm_num), rfl⟩
  · rintro ⟨p, hp, hpn, _, rfl⟩; rw [hdvd p hp] at hpn
    rcases hpn with rfl | rfl | rfl | rfl | rfl <;> first | omega | simp

/-- **Table 1, Row 17 (`main.tex:279`)**: $n = 2 \cdot 3 \cdot 5 \cdot 7 \cdot 41 = 8610$,
$q = 74132101$, rank $2$, generators $(5, 1), (41, 1)$. -/
theorem table1_row17_n8610 :
    Nat.card (heronianSelmerGroup 8610 (by norm_num)) = 2 ^ (2 + 2) ∧
    heronianSelmerGroup 8610 (by norm_num) = Subgroup.closure
      ((heronianTorsionSubgroup 8610 (by norm_num) : Set _) ∪
        {heronianPair 8610 (by norm_num) (by norm_num : (5 : ℚ) ≠ 0) one_ne_zero,
         heronianPair 8610 (by norm_num) (by norm_num : (41 : ℚ) ≠ 0) one_ne_zero}) := by
  obtain ⟨hsf, hcnt, hdvd⟩ := factor5 8610 2 3 5 7 41
  have hq : Nat.Prime 74132101 :=
    prime_of_lucas_cert 74132101 2 [2, 2, 3, 3, 5, 5, 7, 7, 41, 41]
      (hps := fun p hp ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
  refine table_even_gen 8610 74132101 1 1 hsf (by simp [hcnt]) (by simp [hcnt]) _ (hq := hq)
    (hS := fun _ ↦ ?_)
  constructor
  · rintro (rfl | rfl)
    · exact ⟨5, by norm_num, by norm_num, Or.inr (by norm_num), rfl⟩
    · exact ⟨41, by norm_num, by norm_num, Or.inl (by norm_num), rfl⟩
  · rintro ⟨p, hp, hpn, _, rfl⟩; rw [hdvd p hp] at hpn
    rcases hpn with rfl | rfl | rfl | rfl | rfl <;> first | omega | simp

/-- **Table 1, Row 18 (`main.tex:281`, repaired generator $(1, 770041)$)**:
$n = 17 \cdot 73 = 1241$, $q = 770041$, rank $3$, generators $(17, 1), (73, 1), (1, 770041)$. -/
theorem table1_row18_n1241 :
    Nat.card (heronianSelmerGroup 1241 (by norm_num)) = 2 ^ (2 + 3) ∧
    heronianSelmerGroup 1241 (by norm_num) = Subgroup.closure
      ((heronianTorsionSubgroup 1241 (by norm_num) : Set _) ∪
        {heronianPair 1241 (by norm_num) (by norm_num : (17 : ℚ) ≠ 0) one_ne_zero,
         heronianPair 1241 (by norm_num) (by norm_num : (73 : ℚ) ≠ 0) one_ne_zero,
         heronianPair 1241 (by norm_num) one_ne_zero (by norm_num : (770041 : ℚ) ≠ 0)}) := by
  obtain ⟨hsf, hcnt, hdvd⟩ := factor2 1241 17 73
  obtain ⟨hcard, hcl⟩ :=
    table_odd_omega5_eq_zero 1241 770041 2 hsf (by simp [hcnt]) (by simp [hcnt])
    {heronianPair 1241 (by norm_num) (by norm_num : (17 : ℚ) ≠ 0) one_ne_zero,
     heronianPair 1241 (by norm_num) (by norm_num : (73 : ℚ) ≠ 0) one_ne_zero}
    (hS := fun _ ↦ by
      constructor
      · rintro (rfl | rfl)
        · exact ⟨17, by norm_num, by norm_num, by norm_num, rfl⟩
        · exact ⟨73, by norm_num, by norm_num, by norm_num, rfl⟩
      · rintro ⟨p, hp, hpn, _, rfl⟩; rw [hdvd p hp] at hpn
        rcases hpn with rfl | rfl <;> simp)
  refine ⟨hcard, ?_⟩
  rw [hcl, heronianPair_congr' (by norm_num : (1241 : ℕ) ≠ 0) one_ne_zero _ one_ne_zero
    (by norm_num : (770041 : ℚ) ≠ 0) rfl (by norm_num : ((770041 : ℕ) : ℚ) = 770041)]
  congr 1; ext x; simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto

private lemma union_triple_singleton {α : Type*} (T : Set α) (a b c d : α) :
    T ∪ {a, b, c} ∪ {d} = T ∪ {a, b, c, d} := by
  ext x; simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto

/-- **Table 1, Row 19 (`main.tex:283`)**: $n = 17 \cdot 41 \cdot 97 = 67609$, $q = 2285488441$,
rank $4$, generators $(17, 1), (41, 1), (97, 1), (1, 2285488441)$. -/
theorem table1_row19_n67609 :
    Nat.card (heronianSelmerGroup 67609 (by norm_num)) = 2 ^ (2 + 4) ∧
    heronianSelmerGroup 67609 (by norm_num) = Subgroup.closure
      ((heronianTorsionSubgroup 67609 (by norm_num) : Set _) ∪
        {heronianPair 67609 (by norm_num) (by norm_num : (17 : ℚ) ≠ 0) one_ne_zero,
         heronianPair 67609 (by norm_num) (by norm_num : (41 : ℚ) ≠ 0) one_ne_zero,
         heronianPair 67609 (by norm_num) (by norm_num : (97 : ℚ) ≠ 0) one_ne_zero,
         heronianPair 67609 (by norm_num) one_ne_zero (by norm_num : (2285488441 : ℚ) ≠ 0)}) := by
  obtain ⟨hsf, hcnt, hdvd⟩ := factor3 67609 17 41 97
  have hq : Nat.Prime 2285488441 :=
    prime_of_lucas_cert 2285488441 7 [2, 2, 2, 3, 3, 3, 5, 313, 6761]
      (hps := fun p hp ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
  obtain ⟨hcard, hcl⟩ := table_odd_omega5_eq_zero 67609 2285488441 3 hsf (by simp [hcnt])
    (by simp [hcnt])
    {heronianPair 67609 (by norm_num) (by norm_num : (17 : ℚ) ≠ 0) one_ne_zero,
     heronianPair 67609 (by norm_num) (by norm_num : (41 : ℚ) ≠ 0) one_ne_zero,
     heronianPair 67609 (by norm_num) (by norm_num : (97 : ℚ) ≠ 0) one_ne_zero}
    (hq := hq)
    (hS := fun _ ↦ by
      constructor
      · rintro (rfl | rfl | rfl)
        · exact ⟨17, by norm_num, by norm_num, by norm_num, rfl⟩
        · exact ⟨41, by norm_num, by norm_num, by norm_num, rfl⟩
        · exact ⟨97, by norm_num, by norm_num, by norm_num, rfl⟩
      · rintro ⟨p, hp, hpn, _, rfl⟩; rw [hdvd p hp] at hpn
        rcases hpn with rfl | rfl | rfl <;> simp)
  refine ⟨hcard, ?_⟩
  rw [hcl, heronianPair_congr' (by norm_num : (67609 : ℕ) ≠ 0) one_ne_zero _ one_ne_zero
    (by norm_num : (2285488441 : ℚ) ≠ 0) rfl (by norm_num : ((2285488441 : ℕ) : ℚ) = 2285488441)]
  congr 1
  exact union_triple_singleton _ _ _ _ _

/-- **Table 1, Row 20 (`main.tex:285`)**: $n = 2 \cdot 5 \cdot 13 \cdot 17 = 2210$,
$q = 4884101$, rank $3$, generators $(5, 1), (13, 1), (17, 1)$. -/
theorem table1_row20_n2210 :
    Nat.card (heronianSelmerGroup 2210 (by norm_num)) = 2 ^ (2 + 3) ∧
    heronianSelmerGroup 2210 (by norm_num) = Subgroup.closure
      ((heronianTorsionSubgroup 2210 (by norm_num) : Set _) ∪
        {heronianPair 2210 (by norm_num) (by norm_num : (5 : ℚ) ≠ 0) one_ne_zero,
         heronianPair 2210 (by norm_num) (by norm_num : (13 : ℚ) ≠ 0) one_ne_zero,
         heronianPair 2210 (by norm_num) (by norm_num : (17 : ℚ) ≠ 0) one_ne_zero}) := by
  obtain ⟨hsf, hcnt, hdvd⟩ := factor4 2210 2 5 13 17
  have hq : Nat.Prime 4884101 :=
    prime_of_lucas_cert 4884101 3 [2, 2, 5, 5, 13, 13, 17, 17]
      (hps := fun p hp ↦ by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
                            rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
                              norm_num)
  refine table_even_gen 2210 4884101 1 2 hsf (by simp [hcnt]) (by simp [hcnt]) _ (hq := hq)
    (hS := fun _ ↦ ?_)
  constructor
  · rintro (rfl | rfl | rfl)
    · exact ⟨5, by norm_num, by norm_num, Or.inr (by norm_num), rfl⟩
    · exact ⟨13, by norm_num, by norm_num, Or.inr (by norm_num), rfl⟩
    · exact ⟨17, by norm_num, by norm_num, Or.inl (by norm_num), rfl⟩
  · rintro ⟨p, hp, hpn, _, rfl⟩; rw [hdvd p hp] at hpn
    rcases hpn with rfl | rfl | rfl | rfl <;> first | omega | simp

/-! ### Formal disproofs and corrections for Table 1, Row 16 and Row 18 -/

/-- **Table 1, Row 16 (`main.tex:277`)**: $7770^2 + 1 = 60372901 \ne 7452901$, and
$60372901$ is prime. -/
theorem table1_row16_q_disproof :
    7770 ^ 2 + 1 ≠ 7452901 ∧ 7770 ^ 2 + 1 = 60372901 ∧ Nat.Prime 60372901 :=
  ⟨by norm_num, by norm_num, prime_60372901⟩

/-- **Table 1, Row 18 (`main.tex:281`)**: $(1, 77041) \notin
S^{(2)}(E_{1241}/\mathbb{Q})$, whereas $(1, 770041) \in S^{(2)}(E_{1241}/\mathbb{Q})$. -/
theorem table1_row18_generator_disproof :
    heronianPair 1241 (by norm_num) one_ne_zero (by norm_num : (77041 : ℚ) ≠ 0) ∉
      heronianSelmerGroup 1241 (by norm_num) ∧
    heronianPair 1241 (by norm_num) one_ne_zero (by norm_num : (770041 : ℚ) ≠ 0) ∈
      heronianSelmerGroup 1241 (by norm_num) := by
  obtain ⟨hsf, _, hdvd⟩ := factor2 1241 17 73
  have hodd : Odd 1241 := Nat.odd_iff.mpr (by norm_num)
  refine ⟨?_, ?_⟩
  · intro hmem
    have hnorm : IsNormalizedPair 1241 1 77041 :=
      ⟨zero_lt_one, by norm_num, squarefree_one,
        (Nat.prime_iff_prime_int.mp (by norm_num : Nat.Prime 77041)).squarefree,
        fun _ ↦ by norm_num,
        fun hev ↦ absurd hev (Nat.not_even_iff_odd.mpr hodd)⟩
    have hb := (selmer_odd_bounds (by norm_num) hsf hodd
      (by norm_num : Nat.Prime 770041) (by norm_num) hnorm hmem).2.1
    norm_num at hb
  · rw [← heronianPair_congr' (by norm_num : (1241 : ℕ) ≠ 0) _ _ _ _ rfl
      (by norm_num : ((770041 : ℕ) : ℚ) = 770041)]
    refine one_q_mem_selmerGroup₂ (by norm_num) hsf hodd
      (by norm_num : Nat.Prime 770041) (by norm_num) fun p hp hpn ↦ ?_
    rw [hdvd p hp] at hpn
    rcases hpn with rfl | rfl <;> norm_num

end Papers.arxiv_2301_08099
