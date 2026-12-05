module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Y. Wang, "Prime Hasse principles via
   Diophantine second moments", arXiv:2304.08674, https://arxiv.org/abs/2304.08674, DOI:
   https://doi.org/10.56994/JAMR.003.001.001. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_08674.NonArchimedeanSeries

import PaperLib.NumberTheory.SmoothNumbers.DivisorTotient
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.NatDivisors
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Data.Nat.Totient
import TauCeti.NumberTheory.ArithmeticFunction.DivisorBounds

/-!
# Non-Archimedean Moments and Truncated Approximation (§2.1, Part III)

This module proves the prime-power and multiplicative moment identities for `localExpSum`
in Subsection 2.1 ("Non-archimedean work") of Victor Y. Wang, *Prime Hasse principles via
Diophantine second moments* (`arXiv:2304.08674v1`, `main.tex`,
lines 635--759), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2304_08674.sum_lcm_eq_mul_localExpSum_sq`,
  `Papers.arxiv_2304_08674.sum_lcm_eq_abs_mul_localExpSum_sq_le`: Lemma 2.5.
- `Papers.arxiv_2304_08674.sum_lcm_eq_sum_three_localExpSum`,
  `Papers.arxiv_2304_08674.sum_lcm_eq_abs_sum_three_localExpSum_le`: Lemma 2.6.

## Source correspondence

* `arXiv:2304.08674v1` (`main.tex`, lines 635--759):
  `\label{LEM:double-T_b-key-calculations}`, `\label{LEM:mixed-T_b-key-calculations}`.

## Formalization Notes

None.
-/

public section

open Complex Diophantine Filter Finset Function PaperLib
open scoped Topology

namespace Papers.arxiv_2304_08674

/-! ### 1. Exponential Sum Primitives, Multiplicativity, and CRT Bijections -/

private def coprimeUnits (n : ℕ) : Finset ℕ := (Finset.Icc 1 n).filter (Nat.Coprime · n)

private def lcmDivFilter (m d : ℕ) : Finset ℕ := m.divisors.filter (Nat.lcm · d = m)

private def lcmIccFilter (m d : ℕ) : Finset ℕ :=
  (Finset.Icc 1 m).filter (fun n ↦ Nat.lcm n d = m)

private def dvdBox (m d : ℕ) : Finset ℕ := (Finset.range m).filter (d ∣ ·)

private def modThreeBox (m d : ℕ) : Finset (Fin 3 → ℕ) :=
  (Fintype.piFinset fun _ : Fin 3 ↦ Finset.range m).filter
    (fun e ↦ (d : ℤ) ∣ sumThreeCubes (fun i ↦ (e i : ℤ)))

private def modSixBox (m d : ℕ) : Finset (Fin 6 → ℕ) :=
  (Fintype.piFinset fun _ : Fin 6 ↦ Finset.range m).filter
    (fun x ↦ (d : ℤ) ∣ sumThreeCubes (firstThree fun i ↦ (x i : ℤ)) ∧
      (d : ℤ) ∣ sumThreeCubes (lastThree fun i ↦ (x i : ℤ)))

private lemma lcmDivFilter_eq_lcmIccFilter {m d : ℕ} (hm : 1 ≤ m) :
    lcmDivFilter m d = lcmIccFilter m d := by
  ext n
  simp only [lcmDivFilter, lcmIccFilter, Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨hnm, _⟩, hlcm⟩
    exact ⟨⟨Nat.pos_of_dvd_of_pos hnm hm, Nat.le_of_dvd hm hnm⟩, hlcm⟩
  · rintro ⟨⟨hn1, _⟩, hlcm⟩
    exact ⟨⟨hlcm ▸ Nat.dvd_lcm_left n d, by omega⟩, hlcm⟩

private lemma lcmDivFilter_self {m : ℕ} : lcmDivFilter m m = m.divisors := by
  ext n
  simp only [lcmDivFilter, Finset.mem_filter, Nat.mem_divisors, and_iff_left_iff_imp]
  rintro ⟨hnm, _⟩
  exact Nat.lcm_eq_right hnm

private lemma dvdBox_self {m : ℕ} (hm : 1 ≤ m) : dvdBox m m = {0} := by
  ext b
  simp only [dvdBox, Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
  constructor
  · rintro ⟨hbm, ⟨k, rfl⟩⟩
    rcases eq_or_ne k 0 with rfl | hk0
    · simp
    · exfalso; have : m * 1 ≤ m * k := Nat.mul_le_mul_left m (Nat.one_le_iff_ne_zero.mpr hk0)
      omega
  · rintro rfl; exact ⟨hm, dvd_zero m⟩

private lemma card_coprimeUnits_eq_totient {n : ℕ} (hn : 1 ≤ n) :
    (coprimeUnits n).card = n.totient := by
  rw [Nat.totient_eq_card_coprime]
  rcases eq_or_lt_of_le hn with rfl | hn2
  · decide
  · refine Finset.card_bij (fun u _ ↦ u) ?_ (fun _ _ _ _ h ↦ h) ?_
    · intro u hu
      simp only [coprimeUnits, Finset.mem_filter, Finset.mem_Icc] at hu
      have hun : u ≠ n := by
        rintro rfl
        have := hu.2
        rw [Nat.coprime_self] at this
        omega
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (lt_of_le_of_ne hu.1.2 hun), hu.2.symm⟩
    · intro a ha
      simp only [Finset.mem_filter, Finset.mem_range] at ha
      have ha0 : a ≠ 0 := by
        rintro rfl
        have := ha.2
        rw [Nat.coprime_zero_right] at this
        omega
      exact ⟨a, Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr ha0, ha.1.le⟩, ha.2.symm⟩, rfl⟩

private lemma card_coprimeUnits_le (n : ℕ) : (coprimeUnits n).card ≤ n :=
  (Finset.card_filter_le _ _).trans_eq (by simp)

private lemma sum_modSixBox_eq {M : Type*} [AddCommMonoid M] (m d : ℕ)
    (f : (Fin 3 → ℕ) → (Fin 3 → ℕ) → M) :
    ∑ x ∈ modSixBox m d, f (firstThree x) (lastThree x) =
      ∑ y ∈ modThreeBox m d, ∑ z ∈ modThreeBox m d, f y z := by
  rw [← Finset.sum_product']
  refine (Finset.sum_bij (fun (p : (Fin 3 → ℕ) × (Fin 3 → ℕ)) _ ↦ appendThree p.1 p.2)
    ?_ ?_ ?_ (fun _ _ ↦ by simp)).symm
  · rintro ⟨y, z⟩ hp
    simp only [Finset.mem_product, modThreeBox, Finset.mem_filter, Fintype.mem_piFinset,
      Finset.mem_range] at hp
    simp only [modSixBox, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
    have hf : (firstThree fun i ↦ ((appendThree y z i : ℕ) : ℤ)) = fun i ↦ (y i : ℤ) :=
      funext fun i ↦ by simp
    have hl : (lastThree fun i ↦ ((appendThree y z i : ℕ) : ℤ)) = fun i ↦ (z i : ℤ) :=
      funext fun i ↦ by simp
    exact ⟨Fin.addCases (m := 3) (n := 3) (motive := fun r ↦ appendThree y z r < m)
      (fun i ↦ by simpa only [appendThree_castAdd] using hp.1.1 i)
      (fun k ↦ by simpa only [Fin.natAdd_eq_addNat, appendThree_addNat] using hp.2.1 k),
      by simpa [hf] using hp.1.2, by simpa [hl] using hp.2.2⟩
  · rintro ⟨y₁, z₁⟩ _ ⟨y₂, z₂⟩ _ heq
    exact Prod.ext (by simpa using congrArg firstThree heq) (by simpa using congrArg lastThree heq)
  · intro x hx
    simp only [modSixBox, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range] at hx
    exact ⟨(firstThree x, lastThree x), Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_range.mpr
          (by simpa only [firstThree_apply] using hx.1 _),
          by simpa only [firstThree_def] using hx.2.1⟩,
      Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun k ↦ Finset.mem_range.mpr
          (by simpa only [lastThree_apply] using hx.1 _),
          by simpa only [lastThree_def] using hx.2.2⟩⟩,
      appendThree_firstThree_lastThree x⟩

private lemma card_modSixBox_eq_sq (m d : ℕ) :
    (modSixBox m d).card = (modThreeBox m d).card ^ 2 := by
  simpa [sq, Finset.sum_const, nsmul_eq_mul] using sum_modSixBox_eq m d (fun _ _ ↦ (1 : ℕ))

private lemma modAddExp_mul_left_mul_right {m d : ℤ} (hd : d ≠ 0) (x : ℤ) :
    GaussSum.modAddExp (d * m) (d * x) = GaussSum.modAddExp m x := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp [GaussSum.modAddExp_zero_left]
  · rw [GaussSum.modAddExp_def, GaussSum.modAddExp_def]
    congr 1
    rw [show (2 : ℂ) * ↑Real.pi * I * ↑(d * x) / ↑(d * m) =
        (d : ℂ) * (2 * ↑Real.pi * I * ↑x) / ((d : ℂ) * (m : ℂ)) by push_cast; ring,
      mul_div_mul_left _ _ (Int.cast_ne_zero.mpr hd)]

private lemma modAddExp_nat_pow (m x : ℤ) (a : ℕ) :
    GaussSum.modAddExp m ((a : ℤ) * x) = GaussSum.modAddExp m x ^ a := by
  induction a with
  | zero => simp [GaussSum.modAddExp_zero_right]
  | succ a ih => push_cast; rw [add_mul, one_mul, GaussSum.modAddExp_add, ih, pow_succ]

private lemma modAddExp_eq_one_iff {q : ℕ} (hq : 1 ≤ q) (K : ℤ) :
    GaussSum.modAddExp (q : ℤ) K = 1 ↔ (q : ℤ) ∣ K := by
  refine ⟨fun h1 ↦ ?_, fun ⟨c, hc⟩ ↦ ?_⟩
  · obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp (GaussSum.modAddExp_def (q : ℤ) K ▸ h1)
    have hqC : ((q : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
    have h2pi : (2 * Real.pi * I : ℂ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
    have hkeq : (K : ℂ) = ((q : ℤ) : ℂ) * (k : ℂ) :=
      mul_left_cancel₀ h2pi (by have hdiv := (div_eq_iff hqC).mp hk; linear_combination hdiv)
    exact ⟨k, by exact_mod_cast hkeq⟩
  · subst hc
    exact (GaussSum.modAddExp_congr (by positivity) (Int.modEq_iff_dvd.mpr ⟨-c, by ring⟩)).trans
      (GaussSum.modAddExp_zero_right _)

private lemma sum_range_modAddExp_mul {q : ℕ} (hq : 1 ≤ q) (K : ℤ) :
    ∑ a ∈ Finset.range q, GaussSum.modAddExp (q : ℤ) ((a : ℤ) * K) =
      if (q : ℤ) ∣ K then (q : ℂ) else 0 := by
  simp_rw [modAddExp_nat_pow]
  split_ifs with hdvd
  · rw [(modAddExp_eq_one_iff hq K).mpr hdvd]; simp
  · rw [geom_sum_eq (mt (modAddExp_eq_one_iff hq K).mp hdvd), ← modAddExp_nat_pow,
      (modAddExp_eq_one_iff hq _).mpr (dvd_mul_right _ _)]
    simp

private lemma sum_Icc_modAddExp_mul {q : ℕ} (hq : 1 ≤ q) (K : ℤ) :
    ∑ a ∈ Finset.Icc 1 q, GaussSum.modAddExp (q : ℤ) ((a : ℤ) * K) =
      if (q : ℤ) ∣ K then (q : ℂ) else 0 := by
  rw [← sum_range_modAddExp_mul hq K,
    show Finset.range q = insert 0 (Finset.Ico 1 q) by ext a; simp; omega,
    show Finset.Icc 1 q = insert q (Finset.Ico 1 q) by ext a; simp; omega,
    Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
  simp [(modAddExp_eq_one_iff hq _).mpr (dvd_mul_right _ _), GaussSum.modAddExp_zero_right]

private lemma sum_Icc_eq_sum_divisors_coprimeUnits {M : Type*} [AddCommMonoid M] {q : ℕ}
    (hq : 1 ≤ q) (f : ℕ → M) :
    ∑ a ∈ Finset.Icc 1 q, f a = ∑ m ∈ q.divisors, ∑ u ∈ coprimeUnits m, f ((q / m) * u) := by
  rw [Finset.sum_sigma']
  refine (Finset.sum_bij (fun (p : (m : ℕ) × ℕ) _ ↦ (q / p.1) * p.2) ?_ ?_ ?_
    (fun _ _ ↦ rfl)).symm
  · rintro ⟨m, u⟩ hp
    simp only [mem_sigma, Nat.mem_divisors, coprimeUnits, mem_filter, mem_Icc] at hp
    have hm_pos : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr fun h ↦ by subst h; simp at hp
    exact Finset.mem_Icc.mpr ⟨Nat.mul_pos (Nat.div_pos (Nat.le_of_dvd hq hp.1.1) hm_pos) hp.2.1.1,
      (Nat.mul_le_mul_left _ hp.2.1.2).trans (by rw [Nat.div_mul_cancel hp.1.1])⟩
  · rintro ⟨m₁, u₁⟩ hp₁ ⟨m₂, u₂⟩ hp₂ heq
    simp only [mem_sigma, Nat.mem_divisors, coprimeUnits, mem_filter, mem_Icc] at hp₁ hp₂
    dsimp only at heq
    have hg : ∀ m u : ℕ, m ∣ q → Nat.Coprime u m → Nat.gcd ((q / m) * u) q = q / m :=
      fun m u hmq hcop ↦ by
        conv_lhs => enter [2]; rw [← Nat.div_mul_cancel hmq]
        rw [Nat.gcd_mul_left, hcop.gcd_eq_one, mul_one]
    have hm_eq : m₁ = m₂ := by
      rw [← Nat.div_div_self hp₁.1.1 hp₁.1.2, ← hg m₁ u₁ hp₁.1.1 hp₁.2.2, heq,
        hg m₂ u₂ hp₂.1.1 hp₂.2.2, Nat.div_div_self hp₂.1.1 hp₂.1.2]
    subst hm_eq
    exact Sigma.ext rfl (heq_of_eq
      (Nat.eq_of_mul_eq_mul_left (Nat.div_pos (Nat.le_of_dvd hq hp₁.1.1) (by omega)) heq))
  · intro a ha
    simp only [mem_Icc] at ha
    set g := Nat.gcd a q
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right a hq
    refine ⟨⟨q / g, a / g⟩, ?_, ?_⟩
    · simp only [mem_sigma, Nat.mem_divisors, coprimeUnits, mem_filter, mem_Icc]
      exact ⟨⟨Nat.div_dvd_of_dvd (Nat.gcd_dvd_right a q), by omega⟩,
        ⟨⟨Nat.div_pos (Nat.le_of_dvd ha.1 (Nat.gcd_dvd_left a q)) hg_pos,
          Nat.div_le_div_right ha.2⟩, Nat.coprime_div_gcd_div_gcd hg_pos⟩⟩
    · dsimp only
      rw [Nat.div_div_self (Nat.gcd_dvd_right a q) (by omega),
        Nat.mul_div_cancel' (Nat.gcd_dvd_left a q)]

private lemma primePow_dvd_induction (P : ℕ → ℕ → Prop)
    (h1 : P 1 1)
    (hpp : ∀ p e f : ℕ, p.Prime → e ≤ f → P (p ^ e) (p ^ f))
    (hmul : ∀ d₁ d₂ m₁ m₂ : ℕ, 1 ≤ d₁ → 1 ≤ d₂ → 1 ≤ m₁ → 1 ≤ m₂ →
      d₁ ∣ m₁ → d₂ ∣ m₂ → Nat.Coprime m₁ m₂ → P d₁ m₁ → P d₂ m₂ → P (d₁ * d₂) (m₁ * m₂)) :
    ∀ {d m : ℕ}, 1 ≤ d → 1 ≤ m → d ∣ m → P d m := by
  intro d m hd hm hdm
  refine Nat.recOnPrimePow (motive := fun m ↦ 1 ≤ m → ∀ d, 1 ≤ d → d ∣ m → P d m)
    (fun h0 ↦ by omega)
    (fun _ d hd hdl ↦ by obtain rfl : d = 1 := Nat.dvd_one.mp hdl; exact h1)
    (fun a p f hp hpa hf ih hpf d hd hdm ↦ ?_) m hm d hd hdm
  have ha1 : 1 ≤ a := Nat.one_le_iff_ne_zero.mpr fun ha0 ↦ by subst ha0; simp at hpf
  have hd0 : d ≠ 0 := by omega
  have hcop_pa : Nat.Coprime (p ^ f) a := (hp.coprime_iff_not_dvd.mpr hpa).pow_left f
  set d₁ := p ^ (d.factorization p); set d₂ := d / d₁
  have hd₁_dvd_d : d₁ ∣ d := (hp.pow_dvd_iff_le_factorization hd0).mpr le_rfl
  have hd_mul : d₁ * d₂ = d := Nat.mul_div_cancel' hd₁_dvd_d
  have hd₁_pos : 1 ≤ d₁ := Nat.one_le_pow _ p hp.pos
  have hd₂_pos : 1 ≤ d₂ := Nat.div_pos (Nat.le_of_dvd hd hd₁_dvd_d) hd₁_pos
  have hndvd_d2 : ¬ p ∣ d₂ := fun hpd2 ↦ by
    have h1 := (hp.dvd_iff_one_le_factorization (by omega)).mp hpd2
    have h0 : d₂.factorization p = 0 := by
      rw [Nat.factorization_div hd₁_dvd_d, Finsupp.tsub_apply, hp.factorization_pow]; simp
    omega
  have hd₁_dvd : d₁ ∣ p ^ f :=
    ((hp.coprime_iff_not_dvd.mpr hpa).pow_left _).dvd_of_dvd_mul_right (dvd_trans hd₁_dvd_d hdm)
  have hd₂_dvd : d₂ ∣ a :=
    ((hp.coprime_iff_not_dvd.mpr hndvd_d2).symm.pow_right f).dvd_of_dvd_mul_left
      (dvd_trans (by rw [← hd_mul]; exact dvd_mul_left d₂ d₁) hdm)
  rw [← hd_mul]
  exact hmul d₁ d₂ (p ^ f) a hd₁_pos hd₂_pos (Nat.one_le_pow f p hp.pos) ha1
    hd₁_dvd hd₂_dvd hcop_pa (hpp p (d.factorization p) f hp
      ((Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hd₁_dvd))
    (ih ha1 d₂ hd₂_pos hd₂_dvd)

private lemma lcm_mul_of_coprime {a₁ a₂ b₁ b₂ m₁ m₂ : ℕ} (hcop : Nat.Coprime m₁ m₂)
    (ha₁ : a₁ ∣ m₁) (ha₂ : a₂ ∣ m₂) (hb₁ : b₁ ∣ m₁) (hb₂ : b₂ ∣ m₂) :
    Nat.lcm (a₁ * a₂) (b₁ * b₂) = Nat.lcm a₁ b₁ * Nat.lcm a₂ b₂ := by
  refine Nat.dvd_antisymm
    (Nat.lcm_dvd (mul_dvd_mul (Nat.dvd_lcm_left _ _) (Nat.dvd_lcm_left _ _))
      (mul_dvd_mul (Nat.dvd_lcm_right _ _) (Nat.dvd_lcm_right _ _))) ?_
  have hcop_l : Nat.Coprime (Nat.lcm a₁ b₁) (Nat.lcm a₂ b₂) :=
    (hcop.coprime_dvd_left (Nat.lcm_dvd ha₁ hb₁)).coprime_dvd_right (Nat.lcm_dvd ha₂ hb₂)
  exact hcop_l.mul_dvd_of_dvd_of_dvd
    (Nat.lcm_dvd (dvd_trans (dvd_mul_right _ _) (Nat.dvd_lcm_left _ _))
      (dvd_trans (dvd_mul_right _ _) (Nat.dvd_lcm_right _ _)))
    (Nat.lcm_dvd (dvd_trans (dvd_mul_left _ _) (Nat.dvd_lcm_left _ _))
      (dvd_trans (dvd_mul_left _ _) (Nat.dvd_lcm_right _ _)))

private lemma sum_lcmDivFilter_mul {M : Type*} [AddCommMonoid M]
    {m₁ m₂ d₁ d₂ : ℕ} (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂) (hd₁ : d₁ ∣ m₁) (hd₂ : d₂ ∣ m₂)
    (hcop : Nat.Coprime m₁ m₂) (f : ℕ → M) :
    ∑ n ∈ lcmDivFilter (m₁ * m₂) (d₁ * d₂), f n =
      ∑ n₁ ∈ lcmDivFilter m₁ d₁, ∑ n₂ ∈ lcmDivFilter m₂ d₂, f (n₁ * n₂) := by
  rw [← Finset.sum_product']
  refine (Finset.sum_bij (fun p _ ↦ p.1 * p.2) ?_ ?_ ?_ fun _ _ ↦ rfl).symm
  · rintro ⟨n₁, n₂⟩ hp
    simp only [Finset.mem_product, lcmDivFilter, Finset.mem_filter, Nat.mem_divisors] at hp ⊢
    exact ⟨⟨mul_dvd_mul hp.1.1.1 hp.2.1.1, mul_ne_zero (by omega) (by omega)⟩,
      by rw [lcm_mul_of_coprime hcop hp.1.1.1 hp.2.1.1 hd₁ hd₂, hp.1.2, hp.2.2]⟩
  · rintro ⟨a₁, a₂⟩ ha ⟨b₁, b₂⟩ hb heq
    simp only [Finset.mem_product, lcmDivFilter, Finset.mem_filter, Nat.mem_divisors] at ha hb
    exact hcop.mul_injOn_divisors (Finset.mem_coe.mpr <|
      Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr ha.1.1, Nat.mem_divisors.mpr ha.2.1⟩)
      (Finset.mem_coe.mpr <| Finset.mem_product.mpr
        ⟨Nat.mem_divisors.mpr hb.1.1, Nat.mem_divisors.mpr hb.2.1⟩) heq
  · intro n hn
    simp only [lcmDivFilter, Finset.mem_filter] at hn
    rw [hcop.divisors_mul, Finset.mem_map] at hn
    obtain ⟨⟨⟨p, hp⟩, _, heq⟩, hlcm⟩ := hn
    change p.1 * p.2 = n at heq
    rw [Finset.mem_coe, Finset.mem_product] at hp
    have hp1_dvd := (Nat.mem_divisors.mp hp.1).1
    have hp2_dvd := (Nat.mem_divisors.mp hp.2).1
    rw [← heq, lcm_mul_of_coprime hcop hp1_dvd hp2_dvd hd₁ hd₂] at hlcm
    have hl1_dvd : Nat.lcm p.1 d₁ ∣ m₁ := Nat.lcm_dvd hp1_dvd hd₁
    have hl2_dvd : Nat.lcm p.2 d₂ ∣ m₂ := Nat.lcm_dvd hp2_dvd hd₂
    refine ⟨p, Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hp.1, Nat.dvd_antisymm hl1_dvd
        ((hcop.coprime_dvd_right hl2_dvd).dvd_of_dvd_mul_right (hlcm ▸ dvd_mul_right m₁ m₂))⟩,
      Finset.mem_filter.mpr ⟨hp.2, Nat.dvd_antisymm hl2_dvd
        ((hcop.symm.coprime_dvd_right hl1_dvd).dvd_of_dvd_mul_left
          (hlcm ▸ dvd_mul_left m₂ m₁))⟩⟩, heq⟩

private lemma rhsDivisorSum_mul {m₁ m₂ d₁ d₂ : ℕ} (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂)
    (hd₁ : d₁ ∣ m₁) (hd₂ : d₂ ∣ m₂) (hcop : Nat.Coprime m₁ m₂) :
    ((m₁ * m₂).divisors.card : ℝ) *
        ∑ n ∈ (m₁ * m₂).divisors.filter (fun n ↦ (m₁ * m₂ / n) ∣ (d₁ * d₂)),
          |sixCubesLocalSum n 1| / (n : ℝ) ^ 6 =
      ((m₁.divisors.card : ℝ) *
          ∑ n₁ ∈ m₁.divisors.filter (fun n ↦ (m₁ / n) ∣ d₁),
            |sixCubesLocalSum n₁ 1| / (n₁ : ℝ) ^ 6) *
        ((m₂.divisors.card : ℝ) *
          ∑ n₂ ∈ m₂.divisors.filter (fun n ↦ (m₂ / n) ∣ d₂),
            |sixCubesLocalSum n₂ 1| / (n₂ : ℝ) ^ 6) := by
  have hsum :
      ∑ n ∈ (m₁ * m₂).divisors.filter (fun n ↦ (m₁ * m₂ / n) ∣ (d₁ * d₂)),
        |sixCubesLocalSum n 1| / (n : ℝ) ^ 6 =
      (∑ n₁ ∈ m₁.divisors.filter (fun n ↦ (m₁ / n) ∣ d₁),
          |sixCubesLocalSum n₁ 1| / (n₁ : ℝ) ^ 6) *
        (∑ n₂ ∈ m₂.divisors.filter (fun n ↦ (m₂ / n) ∣ d₂),
          |sixCubesLocalSum n₂ 1| / (n₂ : ℝ) ^ 6) := by
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
    refine (Finset.sum_bij (fun p _ ↦ p.1 * p.2) ?_ ?_ ?_ ?_).symm
    · rintro ⟨n₁, n₂⟩ hp
      simp only [Finset.mem_product, Finset.mem_filter, Nat.mem_divisors] at hp ⊢
      exact ⟨⟨mul_dvd_mul hp.1.1.1 hp.2.1.1, mul_ne_zero (by omega) (by omega)⟩,
        by rw [Nat.mul_div_mul_comm hp.1.1.1 hp.2.1.1]; exact mul_dvd_mul hp.1.2 hp.2.2⟩
    · rintro ⟨a₁, a₂⟩ ha ⟨b₁, b₂⟩ hb heq
      simp only [Finset.mem_product, Finset.mem_filter] at ha hb
      exact hcop.mul_injOn_divisors (Finset.mem_coe.mpr <| Finset.mem_product.mpr ⟨ha.1.1, ha.2.1⟩)
        (Finset.mem_coe.mpr <| Finset.mem_product.mpr ⟨hb.1.1, hb.2.1⟩) heq
    · intro n hn
      simp only [Finset.mem_filter] at hn
      rw [hcop.divisors_mul, Finset.mem_map] at hn
      obtain ⟨⟨⟨⟨n₁, n₂⟩, hp⟩, _, heq⟩, hdvd⟩ := hn
      change n₁ * n₂ = n at heq
      rw [Finset.mem_coe, Finset.mem_product] at hp
      have hn₁_dvd := (Nat.mem_divisors.mp hp.1).1
      have hn₂_dvd := (Nat.mem_divisors.mp hp.2).1
      rw [← heq, Nat.mul_div_mul_comm hn₁_dvd hn₂_dvd] at hdvd
      have hcop12 := (hcop.coprime_dvd_left (Nat.div_dvd_of_dvd hn₁_dvd)).coprime_dvd_right hd₂
      have hcop21 := (hcop.symm.coprime_dvd_left (Nat.div_dvd_of_dvd hn₂_dvd)).coprime_dvd_right hd₁
      exact ⟨(n₁, n₂), Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨hp.1,
            hcop12.dvd_of_dvd_mul_right (dvd_trans (dvd_mul_right _ _) hdvd)⟩,
          Finset.mem_filter.mpr ⟨hp.2,
            hcop21.dvd_of_dvd_mul_left (dvd_trans (dvd_mul_left _ _) hdvd)⟩⟩,
        heq⟩
    · rintro ⟨n₁, n₂⟩ hp
      simp only [Finset.mem_product, Finset.mem_filter, Nat.mem_divisors] at hp
      have hcop_n : Nat.Coprime (n₁ * 1) (n₂ * 1) := by
        simpa using (hcop.coprime_dvd_left hp.1.1.1).coprime_dvd_right hp.2.1.1
      have hmul := sixCubesLocalSum_mul_of_coprime (Nat.pos_of_dvd_of_pos hp.1.1.1 hm₁)
        (Nat.pos_of_dvd_of_pos hp.2.1.1 hm₂) le_rfl le_rfl hcop_n
      rw [one_mul] at hmul; rw [hmul, abs_mul]; push_cast; rw [mul_pow]; ring
  rw [(by exact_mod_cast hcop.card_divisors_mul :
    ((m₁ * m₂).divisors.card : ℝ) = (m₁.divisors.card : ℝ) * (m₂.divisors.card : ℝ)), hsum]; ring

private lemma crt_inj {m₁ m₂ a b : ℕ} (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂)
    (hcop : Nat.Coprime m₁ m₂) (ha : a < m₁ * m₂) (hb : b < m₁ * m₂)
    (h1 : a % m₁ = b % m₁) (h2 : a % m₂ = b % m₂) : a = b := by
  let _ : NeZero m₁ := ⟨by omega⟩; let _ : NeZero m₂ := ⟨by omega⟩
  let _ : NeZero (m₁ * m₂) := ⟨by positivity⟩
  have h1z : (a : ZMod m₁) = (b : ZMod m₁) := by
    simpa [ZMod.natCast_mod] using congrArg (Nat.cast : ℕ → ZMod m₁) h1
  have h2z : (a : ZMod m₂) = (b : ZMod m₂) := by
    simpa [ZMod.natCast_mod] using congrArg (Nat.cast : ℕ → ZMod m₂) h2
  have he : (a : ZMod (m₁ * m₂)) = (b : ZMod (m₁ * m₂)) :=
    (ZMod.chineseRemainder hcop).injective <| by ext <;> simp [h1z, h2z]
  rw [← ZMod.val_natCast_of_lt ha, ← ZMod.val_natCast_of_lt hb, he]

private lemma exists_crt_lt_mul {m₁ m₂ : ℕ} (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂)
    (hcop : Nat.Coprime m₁ m₂) {b₁ b₂ : ℕ} (hb₁ : b₁ < m₁) (hb₂ : b₂ < m₂) :
    ∃ z < m₁ * m₂, z % m₁ = b₁ ∧ z % m₂ = b₂ := by
  let _ : NeZero m₁ := ⟨by omega⟩; let _ : NeZero m₂ := ⟨by omega⟩
  let _ : NeZero (m₁ * m₂) := ⟨by positivity⟩
  let e := ZMod.chineseRemainder hcop
  set z := e.symm ((b₁ : ZMod m₁), (b₂ : ZMod m₂))
  have hz : ((z.val : ZMod m₁), (z.val : ZMod m₂)) = ((b₁ : ZMod m₁), (b₂ : ZMod m₂)) := by
    have h := e.apply_symm_apply ((b₁ : ZMod m₁), (b₂ : ZMod m₂))
    change e z = _ at h
    conv_lhs at h => rw [← ZMod.natCast_zmod_val z]
    rwa [map_natCast] at h
  refine ⟨z.val, ZMod.val_lt z, ?_, ?_⟩
  · have h := congrArg ZMod.val (congrArg Prod.fst hz)
    rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hb₁] at h
  · have h := congrArg ZMod.val (congrArg Prod.snd hz)
    rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hb₂] at h

private lemma sum_dvdBox_crt {M : Type*} [AddCommMonoid M]
    {m₁ m₂ d₁ d₂ : ℕ} (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂) (hd₁ : d₁ ∣ m₁) (hd₂ : d₂ ∣ m₂)
    (hcop : Nat.Coprime m₁ m₂) (f : ℕ → ℕ → M) (hf : ∀ b : ℕ, f (b % m₁) (b % m₂) = f b b) :
    ∑ b ∈ dvdBox (m₁ * m₂) (d₁ * d₂), f b b =
      ∑ b₁ ∈ dvdBox m₁ d₁, ∑ b₂ ∈ dvdBox m₂ d₂, f b₁ b₂ := by
  have hcop_d : Nat.Coprime d₁ d₂ := (hcop.coprime_dvd_left hd₁).coprime_dvd_right hd₂
  rw [← Finset.sum_product']
  refine Finset.sum_bij (fun b _ ↦ (b % m₁, b % m₂)) ?_ ?_ ?_ (fun b _ ↦ (hf b).symm)
  · intro b hb
    simp only [dvdBox, Finset.mem_filter, Finset.mem_range] at hb
    exact Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt b hm₁),
        (Nat.dvd_mod_iff hd₁).mpr (dvd_trans (dvd_mul_right d₁ d₂) hb.2)⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt b hm₂),
        (Nat.dvd_mod_iff hd₂).mpr (dvd_trans (dvd_mul_left d₂ d₁) hb.2)⟩⟩
  · intro b₁ hb₁ b₂ hb₂ heq
    simp only [dvdBox, Finset.mem_filter, Finset.mem_range] at hb₁ hb₂
    exact crt_inj hm₁ hm₂ hcop hb₁.1 hb₂.1 (congrArg Prod.fst heq) (congrArg Prod.snd heq)
  · rintro ⟨b₁, b₂⟩ hp
    simp only [Finset.mem_product, dvdBox, Finset.mem_filter, Finset.mem_range] at hp
    obtain ⟨z, hz, hz1, hz2⟩ := exists_crt_lt_mul hm₁ hm₂ hcop hp.1.1 hp.2.1
    exact ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hz, hcop_d.mul_dvd_of_dvd_of_dvd
      ((Nat.dvd_mod_iff hd₁).mp (hz1 ▸ hp.1.2)) ((Nat.dvd_mod_iff hd₂).mp (hz2 ▸ hp.2.2))⟩,
      Prod.ext hz1 hz2⟩

private lemma sumThreeCubes_mod_eq {m : ℕ} (y : Fin 3 → ℕ) :
    sumThreeCubes (fun i ↦ ((y i % m : ℕ) : ℤ)) ≡ sumThreeCubes (fun i ↦ (y i : ℤ)) [ZMOD m] := by
  have hcoord : ∀ i : Fin 3, ((y i % m : ℕ) : ℤ) ≡ (y i : ℤ) [ZMOD m] := fun i ↦ by
    rw [← ZMod.intCast_eq_intCast_iff]; simp
  simp only [sumThreeCubes_def]
  exact (((hcoord 0).pow 3).add ((hcoord 1).pow 3)).add ((hcoord 2).pow 3)

private lemma sum_modThreeBox_crt {M : Type*} [AddCommMonoid M]
    {m₁ m₂ d₁ d₂ : ℕ} (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂) (hd₁ : d₁ ∣ m₁) (hd₂ : d₂ ∣ m₂)
    (hcop : Nat.Coprime m₁ m₂) (f : (Fin 3 → ℕ) → (Fin 3 → ℕ) → M)
    (hf : ∀ e : Fin 3 → ℕ, f (fun i ↦ e i % m₁) (fun i ↦ e i % m₂) = f e e) :
    ∑ e ∈ modThreeBox (m₁ * m₂) (d₁ * d₂), f e e =
      ∑ e₁ ∈ modThreeBox m₁ d₁, ∑ e₂ ∈ modThreeBox m₂ d₂, f e₁ e₂ := by
  have hcop_d : Nat.Coprime d₁ d₂ := (hcop.coprime_dvd_left hd₁).coprime_dvd_right hd₂
  have hdvd_mod : ∀ (m d : ℕ) (_ : d ∣ m) (e : Fin 3 → ℕ),
      (d : ℤ) ∣ sumThreeCubes (fun i ↦ (e i : ℤ)) ↔
        (d : ℤ) ∣ sumThreeCubes (fun i ↦ ((e i % m : ℕ) : ℤ)) := fun m d hd e ↦
    ((sumThreeCubes_mod_eq (m := m) e).of_dvd (Int.natCast_dvd_natCast.mpr hd)).dvd_iff.symm
  rw [← Finset.sum_product']
  refine Finset.sum_bij (fun e _ ↦ (fun i ↦ e i % m₁, fun i ↦ e i % m₂)) ?_ ?_ ?_
    (fun e _ ↦ (hf e).symm)
  · intro e he
    simp only [modThreeBox, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range] at he
    exact Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_range.mpr
          (Nat.mod_lt (e i) hm₁),
        (hdvd_mod m₁ d₁ hd₁ e).mp (dvd_trans (by exact_mod_cast dvd_mul_right d₁ d₂) he.2)⟩,
      Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_range.mpr
          (Nat.mod_lt (e i) hm₂),
        (hdvd_mod m₂ d₂ hd₂ e).mp (dvd_trans (by exact_mod_cast dvd_mul_left d₂ d₁) he.2)⟩⟩
  · intro e₁ he₁ e₂ he₂ heq
    simp only [modThreeBox, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range] at he₁ he₂
    exact funext fun i ↦ crt_inj hm₁ hm₂ hcop (he₁.1 i) (he₂.1 i)
      (congr_fun (congrArg Prod.fst heq) i) (congr_fun (congrArg Prod.snd heq) i)
  · rintro ⟨e₁, e₂⟩ hp
    simp only [Finset.mem_product, modThreeBox, Finset.mem_filter, Fintype.mem_piFinset,
      Finset.mem_range] at hp
    choose e he_lt he1 he2 using fun i ↦ exists_crt_lt_mul hm₁ hm₂ hcop (hp.1.1 i) (hp.2.1 i)
    have hdvd1 : (d₁ : ℤ) ∣ sumThreeCubes (fun i ↦ (e i : ℤ)) :=
      (hdvd_mod m₁ d₁ hd₁ e).mpr (by
        rw [show (fun i ↦ ((e i % m₁ : ℕ) : ℤ)) = fun i ↦ (e₁ i : ℤ) from
          funext fun i ↦ congrArg Nat.cast (he1 i)]
        exact hp.1.2)
    have hdvd2 : (d₂ : ℤ) ∣ sumThreeCubes (fun i ↦ (e i : ℤ)) :=
      (hdvd_mod m₂ d₂ hd₂ e).mpr (by
        rw [show (fun i ↦ ((e i % m₂ : ℕ) : ℤ)) = fun i ↦ (e₂ i : ℤ) from
          funext fun i ↦ congrArg Nat.cast (he2 i)]
        exact hp.2.2)
    exact ⟨e, Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i ↦
      Finset.mem_range.mpr (he_lt i), by push_cast; exact hcop_d.isCoprime.mul_dvd hdvd1 hdvd2⟩,
      Prod.ext (funext he1) (funext he2)⟩

/-! ### 2. Pure Exponential Sum Moment Identity and Bound (Lemma 2.5) -/

private noncomputable def pureMomentTerm (m d n₁ n₂ : ℕ) : ℝ :=
  (m : ℝ)⁻¹ * ∑ b ∈ dvdBox m d,
    localExpSum (b : ℤ) n₁ * localExpSum (b : ℤ) n₂ / (((n₁ * n₂ : ℕ) : ℝ) ^ 3)

private noncomputable def pureMomentSum (d m : ℕ) : ℝ :=
  ∑ n₁ ∈ lcmDivFilter m d, ∑ n₂ ∈ lcmDivFilter m d, pureMomentTerm m d n₁ n₂

private noncomputable def pureAbsMomentSum (d m : ℕ) : ℝ :=
  ∑ n₁ ∈ lcmDivFilter m d, ∑ n₂ ∈ lcmDivFilter m d, |pureMomentTerm m d n₁ n₂|

private lemma localExpSum_mod_eq {x n m : ℕ} (hnm : n ∣ m) :
    localExpSum ((x % m : ℕ) : ℤ) n = localExpSum (x : ℤ) n :=
  localExpSum_congr (Int.ModEq.of_dvd (Int.natCast_dvd_natCast.mpr hnm)
    (by rw [← ZMod.intCast_eq_intCast_iff]; simp))

private lemma pureMomentTerm_mul {m₁ m₂ d₁ d₂ a₁ a₂ b₁ b₂ : ℕ}
    (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂) (hd₁ : d₁ ∣ m₁) (hd₂ : d₂ ∣ m₂) (hcop : Nat.Coprime m₁ m₂)
    (ha₁ : a₁ ∣ m₁) (ha₂ : a₂ ∣ m₂) (hb₁ : b₁ ∣ m₁) (hb₂ : b₂ ∣ m₂) :
    pureMomentTerm (m₁ * m₂) (d₁ * d₂) (a₁ * a₂) (b₁ * b₂) =
      pureMomentTerm m₁ d₁ a₁ b₁ * pureMomentTerm m₂ d₂ a₂ b₂ := by
  have hcop_a : Nat.Coprime a₁ a₂ := (hcop.coprime_dvd_left ha₁).coprime_dvd_right ha₂
  have hcop_b : Nat.Coprime b₁ b₂ := (hcop.coprime_dvd_left hb₁).coprime_dvd_right hb₂
  let f : ℕ → ℕ → ℝ := fun x₁ x₂ ↦
    (localExpSum (x₁ : ℤ) a₁ * localExpSum (x₁ : ℤ) b₁ / (((a₁ * b₁ : ℕ) : ℝ) ^ 3)) *
    (localExpSum (x₂ : ℤ) a₂ * localExpSum (x₂ : ℤ) b₂ / (((a₂ * b₂ : ℕ) : ℝ) ^ 3))
  have hf_mod : ∀ x : ℕ, f (x % m₁) (x % m₂) = f x x := fun x ↦ by
    dsimp only [f]
    rw [localExpSum_mod_eq ha₁, localExpSum_mod_eq hb₁,
      localExpSum_mod_eq ha₂, localExpSum_mod_eq hb₂]
  have hdiag : ∀ x : ℕ,
      localExpSum (x : ℤ) (a₁ * a₂) * localExpSum (x : ℤ) (b₁ * b₂) /
        (((a₁ * a₂ * (b₁ * b₂) : ℕ) : ℝ) ^ 3) = f x x := fun x ↦ by
    dsimp only [f]; rw [localExpSum_mul_of_coprime hcop_a, localExpSum_mul_of_coprime hcop_b]
    push_cast; ring
  rw [pureMomentTerm, pureMomentTerm, pureMomentTerm]
  simp_rw [hdiag]
  rw [sum_dvdBox_crt hm₁ hm₂ hd₁ hd₂ hcop f hf_mod, ← Finset.sum_mul_sum]
  push_cast; ring

private lemma pureMomentSum_mul {m₁ m₂ d₁ d₂ : ℕ} (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂)
    (hd₁ : d₁ ∣ m₁) (hd₂ : d₂ ∣ m₂) (hcop : Nat.Coprime m₁ m₂) :
    pureMomentSum (d₁ * d₂) (m₁ * m₂) = pureMomentSum d₁ m₁ * pureMomentSum d₂ m₂ := by
  rw [pureMomentSum, pureMomentSum, pureMomentSum, sum_lcmDivFilter_mul hm₁ hm₂ hd₁ hd₂ hcop,
    Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun a₁ ha₁ ↦ Finset.sum_congr rfl fun a₂ ha₂ ↦ ?_
  rw [sum_lcmDivFilter_mul hm₁ hm₂ hd₁ hd₂ hcop, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun b₁ hb₁ ↦ Finset.sum_congr rfl fun b₂ hb₂ ↦
    pureMomentTerm_mul hm₁ hm₂ hd₁ hd₂ hcop
      (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp ha₁).1)
      (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp ha₂).1)
      (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hb₁).1)
      (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hb₂).1)

private lemma pureAbsMomentSum_mul {m₁ m₂ d₁ d₂ : ℕ} (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂)
    (hd₁ : d₁ ∣ m₁) (hd₂ : d₂ ∣ m₂) (hcop : Nat.Coprime m₁ m₂) :
    pureAbsMomentSum (d₁ * d₂) (m₁ * m₂) = pureAbsMomentSum d₁ m₁ * pureAbsMomentSum d₂ m₂ := by
  rw [pureAbsMomentSum, pureAbsMomentSum, pureAbsMomentSum,
    sum_lcmDivFilter_mul hm₁ hm₂ hd₁ hd₂ hcop, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun a₁ ha₁ ↦ Finset.sum_congr rfl fun a₂ ha₂ ↦ ?_
  rw [sum_lcmDivFilter_mul hm₁ hm₂ hd₁ hd₂ hcop, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun b₁ hb₁ ↦ Finset.sum_congr rfl fun b₂ hb₂ ↦ ?_
  rw [pureMomentTerm_mul hm₁ hm₂ hd₁ hd₂ hcop
    (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp ha₁).1)
    (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp ha₂).1)
    (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hb₁).1)
    (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hb₂).1), abs_mul]

private lemma lcmDivFilter_primePow_lt {p e f : ℕ} (hp : p.Prime) (hef : e < f) :
    lcmDivFilter (p ^ f) (p ^ e) = {p ^ f} := by
  ext n
  simp only [lcmDivFilter, Finset.mem_filter, Nat.mem_divisors, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨hn, _⟩, hlcm⟩
    obtain ⟨k, _, rfl⟩ := (Nat.dvd_prime_pow hp).mp hn
    have h1 : Nat.lcm (p ^ k) (p ^ e) = p ^ max k e := by
      rcases le_total k e with h | h
      · rw [max_eq_right h, Nat.lcm_eq_right (Nat.pow_dvd_pow p h)]
      · rw [max_eq_left h, Nat.lcm_eq_left (Nat.pow_dvd_pow p h)]
    have hke : max k e = f := Nat.pow_right_injective hp.one_lt (h1.symm.trans hlcm)
    have hkf : k = f := by omega
    subst hkf; rfl
  · rintro rfl
    exact ⟨⟨dvd_rfl, pow_ne_zero _ hp.ne_zero⟩, Nat.lcm_eq_left (Nat.pow_dvd_pow p hef.le)⟩

private lemma sum_coprimeUnits_primePow_modAddExp {p f : ℕ} (hp : p.Prime) (hf : 1 ≤ f)
    {K : ℤ} (hK : ¬ ((p ^ (f - 1) : ℕ) : ℤ) ∣ K) :
    ∑ u ∈ coprimeUnits (p ^ f), GaussSum.modAddExp ((p ^ f : ℕ) : ℤ) ((u : ℤ) * K) = 0 := by
  have hpf_pos : 1 ≤ p ^ f := Nat.one_le_pow f p hp.pos
  have hpf1_pos : 1 ≤ p ^ (f - 1) := Nat.one_le_pow (f - 1) p hp.pos
  have hmul_eq : p ^ f = p * p ^ (f - 1) := by rw [← pow_succ', Nat.sub_add_cancel hf]
  have hsplit : Finset.Icc 1 (p ^ f) =
      coprimeUnits (p ^ f) ∪ (Finset.Icc 1 (p ^ (f - 1))).image (p * ·) := by
    ext a
    simp only [Finset.mem_union, coprimeUnits, Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨ha1, haf⟩
      by_cases hpa : p ∣ a
      · obtain ⟨k, rfl⟩ := hpa
        rw [hmul_eq] at haf
        exact Or.inr ⟨k, ⟨Nat.one_le_iff_ne_zero.mpr fun hk ↦ by subst hk; simp at ha1,
          Nat.le_of_mul_le_mul_left haf hp.pos⟩, rfl⟩
      · exact Or.inl ⟨⟨ha1, haf⟩, (hp.coprime_iff_not_dvd.mpr hpa).symm.pow_right f⟩
    · rintro (⟨ha, _⟩ | ⟨k, ⟨hk1, hk⟩, rfl⟩)
      · exact ha
      · exact ⟨Nat.mul_pos hp.pos hk1, hmul_eq ▸ Nat.mul_le_mul_left p hk⟩
  have hdisj : Disjoint (coprimeUnits (p ^ f))
      ((Finset.Icc 1 (p ^ (f - 1))).image (p * ·)) := by
    rw [Finset.disjoint_left]
    intro a ha1 ha2
    simp only [coprimeUnits, Finset.mem_filter] at ha1
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp ha2
    exact hp.not_dvd_one
      (ha1.2.gcd_eq_one ▸ Nat.dvd_gcd (dvd_mul_right p k) (dvd_pow_self p (by omega)))
  have htot := sum_Icc_modAddExp_mul hpf_pos K
  rw [hsplit, Finset.sum_union hdisj,
    Finset.sum_image (fun _ _ _ _ h ↦ mul_left_cancel₀ hp.ne_zero h)] at htot
  have hKf : ¬ ((p ^ f : ℕ) : ℤ) ∣ K := fun h ↦
    hK (dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.pow_dvd_pow p (Nat.sub_le f 1))) h)
  rw [ite_eq_right hKf] at htot
  have hmult : ∑ k ∈ Finset.Icc 1 (p ^ (f - 1)),
      GaussSum.modAddExp ((p ^ f : ℕ) : ℤ) (((p * k : ℕ) : ℤ) * K) = 0 := by
    have hterm : ∀ k : ℕ, GaussSum.modAddExp ((p ^ f : ℕ) : ℤ) (((p * k : ℕ) : ℤ) * K) =
        GaussSum.modAddExp ((p ^ (f - 1) : ℕ) : ℤ) ((k : ℤ) * K) := fun k ↦ by
      rw [show ((p ^ f : ℕ) : ℤ) = (p : ℤ) * ((p ^ (f - 1) : ℕ) : ℤ) by exact_mod_cast hmul_eq,
        Nat.cast_mul, mul_assoc]
      exact modAddExp_mul_left_mul_right (Nat.cast_ne_zero.mpr hp.ne_zero) _
    simp_rw [hterm, sum_Icc_modAddExp_mul hpf1_pos K, ite_eq_right hK]
  rw [hmult, add_zero] at htot
  exact htot

private lemma localExpSum_primePow_eq_sum_modThreeBox {p e f : ℕ} (hp : p.Prime) (hef : e < f)
    {b : ℤ} (hb : ((p ^ e : ℕ) : ℤ) ∣ b) :
    (localExpSum b (p ^ f) : ℂ) =
      ∑ u ∈ coprimeUnits (p ^ f), ∑ y ∈ modThreeBox (p ^ f) (p ^ e),
        GaussSum.modAddExp ((p ^ f : ℕ) : ℤ)
          ((u : ℤ) * (sumThreeCubes (fun i ↦ (y i : ℤ)) - b)) := by
  rw [coe_localExpSum]
  simp_rw [shiftedCubicForm_def]
  change ∑ u ∈ coprimeUnits (p ^ f),
      ∑ y ∈ Fintype.piFinset (fun _ : Fin 3 ↦ Finset.range (p ^ f)), _ = _
  rw [Finset.sum_comm, Finset.sum_comm (s := coprimeUnits (p ^ f)), modThreeBox, Finset.sum_filter]
  have hde : ((p ^ e : ℕ) : ℤ) ∣ ((p ^ (f - 1) : ℕ) : ℤ) :=
    Int.natCast_dvd_natCast.mpr (Nat.pow_dvd_pow p (by omega))
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  split_ifs with hy
  · rfl
  · refine sum_coprimeUnits_primePow_modAddExp hp (by omega) fun hdiv ↦ hy ?_
    simpa only [sub_add_cancel] using dvd_add (dvd_trans hde hdiv) hb

private lemma sum_dvdBox_modAddExp_neg_add {p e f : ℕ} (hp : p.Prime) (hef : e < f) (K : ℤ) :
    ∑ b ∈ dvdBox (p ^ f) (p ^ e),
        GaussSum.modAddExp ((p ^ f : ℕ) : ℤ) ((b : ℤ) * K) =
      if ((p ^ (f - e) : ℕ) : ℤ) ∣ K then ((p ^ (f - e) : ℕ) : ℂ) else 0 := by
  set d := p ^ e; set q := p ^ (f - e)
  have hd_pos : 1 ≤ d := Nat.one_le_pow e p hp.pos
  have hq_pos : 1 ≤ q := Nat.one_le_pow (f - e) p hp.pos
  have hdq : d * q = p ^ f := by rw [← pow_add, Nat.add_sub_cancel' hef.le]
  have hdvdBox : dvdBox (p ^ f) d = (Finset.range q).image (d * ·) := by
    ext b; simp only [dvdBox, Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    exact ⟨fun ⟨hbm, j, hj⟩ ↦ ⟨j, Nat.lt_of_mul_lt_mul_left (by rw [← hj, hdq]; exact hbm),
        hj.symm⟩,
      fun ⟨j, hjq, hj⟩ ↦ ⟨hj ▸ hdq ▸ Nat.mul_lt_mul_of_pos_left hjq hd_pos, j, hj.symm⟩⟩
  rw [hdvdBox, Finset.sum_image (fun _ _ _ _ h ↦ mul_left_cancel₀ (by omega) h)]
  have hterm : ∀ j : ℕ, GaussSum.modAddExp ((p ^ f : ℕ) : ℤ) (((d * j : ℕ) : ℤ) * K) =
      GaussSum.modAddExp (q : ℤ) ((j : ℤ) * K) := fun j ↦ by
    rw [← hdq, Nat.cast_mul, Nat.cast_mul, mul_assoc]
    exact modAddExp_mul_left_mul_right (by positivity) _
  simp_rw [hterm]
  exact sum_range_modAddExp_mul hq_pos K

private lemma card_coprimeUnits_filter_dvd_add {p e f : ℕ} (hp : p.Prime) (hef : e < f)
    {u : ℕ} (hu : u ∈ coprimeUnits (p ^ f)) :
    ((coprimeUnits (p ^ f)).filter
        (fun v : ℕ ↦ ((p ^ (f - e) : ℕ) : ℤ) ∣ (u : ℤ) + (v : ℤ))).card = p ^ e := by
  set d := p ^ e; set q := p ^ (f - e)
  have hdq : d * q = p ^ f := by rw [← pow_add, Nat.add_sub_cancel' hef.le]
  have hq_pos : 1 ≤ q := Nat.one_le_pow (f - e) p hp.pos
  have hpq : p ∣ q := dvd_pow_self p (by omega)
  have hpu : ¬ p ∣ u := fun hdiv ↦ by
    simp only [coprimeUnits, Finset.mem_filter] at hu
    exact hp.not_dvd_one (hu.2.gcd_eq_one ▸ Nat.dvd_gcd hdiv (dvd_pow_self p (by omega)))
  set r := u % q
  have hr_lt : r < q := Nat.mod_lt u hq_pos
  have hr_pos : 1 ≤ r := Nat.one_le_iff_ne_zero.mpr fun hr0 ↦
    hpu (dvd_trans hpq (Nat.dvd_of_mod_eq_zero hr0))
  set k := q - r
  have hk_lt : k < q := by omega
  have hmod_uk : ((q : ℤ) ∣ (u : ℤ) + (k : ℤ)) :=
    Int.natCast_dvd_natCast.mpr ⟨u / q + 1, by
      have hdm : q * (u / q) + r = u := Nat.div_add_mod u q
      rw [mul_add, mul_one]; omega⟩
  have hfilt : (coprimeUnits (p ^ f)).filter
      (fun v : ℕ ↦ ((q : ℤ) ∣ (u : ℤ) + (v : ℤ))) =
      (Finset.range d).image (fun j ↦ j * q + k) := by
    ext v
    simp only [Finset.mem_filter, coprimeUnits, Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨⟨⟨hv1, hvm⟩, _⟩, hdvd⟩
      have hvk_dvd : (q : ℤ) ∣ (v : ℤ) - (k : ℤ) := by
        simpa [add_sub_add_left_eq_sub] using dvd_sub hdvd hmod_uk
      have hvk_mod : v % q = k := by
        have hnat : ((v % q : ℕ) : ℤ) = ((k % q : ℕ) : ℤ) := by
          push_cast
          exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hvk_dvd)
        have hnat' : v % q = k % q := Int.natCast_inj.mp hnat
        rwa [Nat.mod_eq_of_lt hk_lt] at hnat'
      have hjq : (v / q) * q + k = v := by
        have := Nat.div_add_mod v q; rwa [mul_comm, hvk_mod] at this
      have hlt_mul : (v / q) * q < d * q := by
        rw [← hdq] at hvm; exact lt_of_lt_of_le (by omega) hvm
      exact ⟨v / q, Nat.lt_of_mul_lt_mul_right hlt_mul, hjq⟩
    · rintro ⟨j, hj, rfl⟩
      refine ⟨⟨⟨by omega, ?_⟩, ?_⟩, ?_⟩
      · calc j * q + k ≤ j * q + q := by omega
          _ = (j + 1) * q := by ring
          _ ≤ d * q := Nat.mul_le_mul_right q hj
          _ = p ^ f := hdq
      · refine (hp.coprime_iff_not_dvd.mpr fun hpdiv ↦ ?_).symm.pow_right f
        have hpk : p ∣ k := (Nat.dvd_add_right (dvd_mul_of_dvd_right hpq j)).mp hpdiv
        have hpr : p ∣ r := (Nat.dvd_add_right hpk).mp (by rw [show k + r = q by omega]; exact hpq)
        exact hpu (by
          rw [← Nat.div_add_mod u q, mul_comm q (u / q)]
          exact Nat.dvd_add (dvd_mul_of_dvd_right hpq (u / q)) hpr)
      · obtain ⟨c, hc⟩ := hmod_uk
        exact ⟨c + j, by push_cast; linear_combination hc⟩
  rw [hfilt, Finset.card_image_of_injective _ (fun j₁ j₂ h ↦
    mul_right_cancel₀ (by omega) (by omega : j₁ * q = j₂ * q)), Finset.card_range]

private lemma pureMomentSum_primePow_lt {p e f : ℕ} (hp : p.Prime) (hef : e < f) :
    pureMomentSum (p ^ e) (p ^ f) =
      sixCubesLocalSum (p ^ f) (p ^ e) / ((p ^ f : ℕ) : ℝ) ^ 6 := by
  set m := p ^ f; set d := p ^ e; set q := p ^ (f - e)
  have hdq : d * q = m := by rw [← pow_add, Nat.add_sub_cancel' hef.le]
  have hm_pos : 1 ≤ m := Nat.one_le_pow f p hp.pos
  rw [pureMomentSum, lcmDivFilter_primePow_lt hp hef, Finset.sum_singleton,
    Finset.sum_singleton, pureMomentTerm]
  have hC :
      (∑ b ∈ dvdBox m d, (localExpSum (b : ℤ) m : ℂ) * (localExpSum (b : ℤ) m : ℂ)) =
        (m : ℂ) * (sixCubesLocalSum m d : ℂ) := by
    have hterm : ∀ b ∈ dvdBox m d,
        (localExpSum (b : ℤ) m : ℂ) * (localExpSum (b : ℤ) m : ℂ) =
          ∑ u ∈ coprimeUnits m, ∑ v ∈ coprimeUnits m,
            ∑ y ∈ modThreeBox m d, ∑ z ∈ modThreeBox m d,
              GaussSum.modAddExp (m : ℤ) ((b : ℤ) * (-((u : ℤ) + (v : ℤ)))) *
                GaussSum.modAddExp (m : ℤ)
                  ((u : ℤ) * sumThreeCubes (fun i ↦ (y i : ℤ)) +
                    (v : ℤ) * sumThreeCubes (fun i ↦ (z i : ℤ))) := fun b hb ↦ by
      rw [localExpSum_primePow_eq_sum_modThreeBox hp hef
        (Int.natCast_dvd_natCast.mpr (Finset.mem_filter.mp hb).2), Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
      rw [Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun z _ ↦ ?_
      rw [← GaussSum.modAddExp_add, ← GaussSum.modAddExp_add,
        show ((p ^ f : ℕ) : ℤ) = (m : ℤ) from rfl]
      congr 1; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
    simp_rw [Finset.sum_comm (s := dvdBox m d) (t := coprimeUnits m),
      Finset.sum_comm (s := dvdBox m d) (t := modThreeBox m d)]
    have hinner : ∀ u ∈ coprimeUnits m, ∀ v ∈ coprimeUnits m,
        ∑ y ∈ modThreeBox m d, ∑ z ∈ modThreeBox m d, ∑ b ∈ dvdBox m d,
          GaussSum.modAddExp (m : ℤ) ((b : ℤ) * (-((u : ℤ) + (v : ℤ)))) *
            GaussSum.modAddExp (m : ℤ)
              ((u : ℤ) * sumThreeCubes (fun i ↦ (y i : ℤ)) +
                (v : ℤ) * sumThreeCubes (fun i ↦ (z i : ℤ))) =
        if ((q : ℤ) ∣ (u : ℤ) + (v : ℤ)) then
          (q : ℂ) * ∑ y ∈ modThreeBox m d, ∑ z ∈ modThreeBox m d,
            GaussSum.modAddExp (m : ℤ)
              ((u : ℤ) * (sumThreeCubes (fun i ↦ (y i : ℤ)) -
                sumThreeCubes (fun i ↦ (z i : ℤ))))
        else 0 := fun u _ v _ ↦ by
      have hfactor : ∀ y ∈ modThreeBox m d, ∀ z ∈ modThreeBox m d,
          ∑ b ∈ dvdBox m d,
            GaussSum.modAddExp (m : ℤ) ((b : ℤ) * (-((u : ℤ) + (v : ℤ)))) *
              GaussSum.modAddExp (m : ℤ)
                ((u : ℤ) * sumThreeCubes (fun i ↦ (y i : ℤ)) +
                  (v : ℤ) * sumThreeCubes (fun i ↦ (z i : ℤ))) =
          (if ((q : ℤ) ∣ (u : ℤ) + (v : ℤ)) then (q : ℂ) else 0) *
            GaussSum.modAddExp (m : ℤ)
              ((u : ℤ) * (sumThreeCubes (fun i ↦ (y i : ℤ)) -
                sumThreeCubes (fun i ↦ (z i : ℤ)))) := fun y _ z hz ↦ by
        rw [← Finset.sum_mul, sum_dvdBox_modAddExp_neg_add hp hef]
        simp only [dvd_neg]
        split_ifs with hquv
        · congr 1; refine GaussSum.modAddExp_congr (by positivity) (Int.modEq_iff_dvd.mpr ?_)
          have hdz : (d : ℤ) ∣ sumThreeCubes (fun i ↦ (z i : ℤ)) := (Finset.mem_filter.mp hz).2
          have hmq : (m : ℤ) = (d : ℤ) * (q : ℤ) := by exact_mod_cast hdq.symm
          obtain ⟨c, hc⟩ := show (m : ℤ) ∣ ((u : ℤ) + (v : ℤ)) *
              sumThreeCubes (fun i ↦ (z i : ℤ)) by
            rw [hmq, mul_comm (d : ℤ) (q : ℤ)]; exact mul_dvd_mul hquv hdz
          exact ⟨-c, by linear_combination -hc⟩
        · simp
      rw [Finset.sum_congr rfl fun y hy ↦ Finset.sum_congr rfl fun z hz ↦ hfactor y hy z hz]
      split_ifs with hquv
      · simp_rw [← Finset.mul_sum]
      · simp
    rw [Finset.sum_congr rfl fun u hu ↦ Finset.sum_congr rfl fun v hv ↦ hinner u hu v hv]
    have hsum_v : ∀ u ∈ coprimeUnits m,
        ∑ v ∈ coprimeUnits m,
          (if ((q : ℤ) ∣ (u : ℤ) + (v : ℤ)) then
            (q : ℂ) * ∑ y ∈ modThreeBox m d, ∑ z ∈ modThreeBox m d,
              GaussSum.modAddExp (m : ℤ)
                ((u : ℤ) * (sumThreeCubes (fun i ↦ (y i : ℤ)) -
                  sumThreeCubes (fun i ↦ (z i : ℤ))))
          else 0) =
        (m : ℂ) * ∑ x ∈ modSixBox m d,
          GaussSum.modAddExp (m : ℤ) ((u : ℤ) * sixCubesForm (fun i ↦ (x i : ℤ))) := fun u hu ↦ by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
        card_coprimeUnits_filter_dvd_add hp hef hu,
        ← mul_assoc, ← (by exact_mod_cast hdq.symm : (m : ℂ) = (d : ℂ) * (q : ℂ))]
      congr 1; rw [← sum_modSixBox_eq]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      congr 2; simp only [sixCubesForm_def, firstThree_def, lastThree_def]
    rw [Finset.sum_congr rfl hsum_v, ← Finset.mul_sum, coe_sixCubesLocalSum]
    change (m : ℂ) * ∑ u ∈ coprimeUnits m, _ =
      (m : ℂ) * ∑ n ∈ lcmIccFilter m d, ∑ u ∈ coprimeUnits n, ∑ x ∈ modSixBox m d, _
    rw [← lcmDivFilter_eq_lcmIccFilter hm_pos, lcmDivFilter_primePow_lt hp hef,
      Finset.sum_singleton]
  have hR : (∑ b ∈ dvdBox m d, localExpSum (b : ℤ) m * localExpSum (b : ℤ) m) =
      (m : ℝ) * sixCubesLocalSum m d := Complex.ofReal_injective (by push_cast; exact hC)
  rw [← Finset.sum_div, show ((m * m : ℕ) : ℝ) ^ 3 = (m : ℝ) ^ 6 by push_cast; ring, hR]
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp

private lemma sixCubesLocalSum_primePow_lt_le {p e f : ℕ} (hp : p.Prime) (hef : e < f) :
    sixCubesLocalSum (p ^ f) (p ^ e) / ((p ^ f : ℕ) : ℝ) ^ 6 ≤
      ((p ^ f).divisors.card : ℝ) *
        ∑ n ∈ (p ^ f).divisors.filter (fun n ↦ (p ^ f / n) ∣ (p ^ e)),
          |sixCubesLocalSum n 1| / (n : ℝ) ^ 6 := by
  set m := p ^ f; set d := p ^ e
  have hm_pos : 1 ≤ m := Nat.one_le_pow f p hp.pos
  have hd_pos : 1 ≤ d := Nat.one_le_pow e p hp.pos
  have hval : ∀ q : ℕ, q.Prime → q ∣ m → d.factorization q < m.factorization q := fun q hq hqm ↦ by
    have hqp : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hqm)
    subst hqp; dsimp only [d, m]; rw [hp.factorization_pow, hp.factorization_pow]; simpa using hef
  have hle1 : sixCubesLocalSum m d / (m : ℝ) ^ 6 ≤ |sixCubesLocalSum m 1| / (m : ℝ) ^ 6 :=
    div_le_div_of_nonneg_right
      ((le_abs_self _).trans (abs_sixCubesLocalSum_le_one hm_pos hd_pos hval)) (by positivity)
  have hsingle : |sixCubesLocalSum m 1| / (m : ℝ) ^ 6 ≤
      ∑ n ∈ m.divisors.filter (fun n ↦ (m / n) ∣ d), |sixCubesLocalSum n 1| / (n : ℝ) ^ 6 :=
    Finset.single_le_sum (f := fun n : ℕ ↦ |sixCubesLocalSum n 1| / (n : ℝ) ^ 6)
      (fun _ _ ↦ by positivity) (Finset.mem_filter.mpr ⟨Nat.mem_divisors_self m (by omega),
        by rw [Nat.div_self hm_pos]; exact one_dvd d⟩)
  have hcard : (1 : ℝ) ≤ (m.divisors.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨m, Nat.mem_divisors_self m (by omega)⟩
  calc sixCubesLocalSum m d / (m : ℝ) ^ 6
      ≤ 1 * (|sixCubesLocalSum m 1| / (m : ℝ) ^ 6) := by simpa using hle1
    _ ≤ (m.divisors.card : ℝ) *
        ∑ n ∈ m.divisors.filter (fun n ↦ (m / n) ∣ d), |sixCubesLocalSum n 1| / (n : ℝ) ^ 6 :=
        mul_le_mul hcard hsingle (by positivity) (by positivity)

private lemma pureAbsMomentSum_primePow_lt {p e f : ℕ} (hp : p.Prime) (hef : e < f) :
    pureAbsMomentSum (p ^ e) (p ^ f) ≤
      ((p ^ f).divisors.card : ℝ) *
        ∑ n ∈ (p ^ f).divisors.filter (fun n ↦ (p ^ f / n) ∣ (p ^ e)),
          |sixCubesLocalSum n 1| / (n : ℝ) ^ 6 := by
  have heq := pureMomentSum_primePow_lt hp hef
  rw [pureMomentSum, lcmDivFilter_primePow_lt hp hef, Finset.sum_singleton,
    Finset.sum_singleton] at heq
  rw [pureAbsMomentSum, lcmDivFilter_primePow_lt hp hef, Finset.sum_singleton,
    Finset.sum_singleton, heq, abs_div, abs_pow,
    abs_of_nonneg (sixCubesLocalSum_nonneg _ _), abs_of_nonneg (Nat.cast_nonneg _)]
  exact sixCubesLocalSum_primePow_lt_le hp hef

private lemma sum_dvdBox_eq_sum_range {M : Type*} [AddCommMonoid M]
    {Q m d : ℕ} (hm : 1 ≤ m) (hmQ : m ∣ Q) (hdm : d ∣ m) (f : ℕ → M) :
    ∑ b ∈ dvdBox Q d, f b =
      ∑ b₀ ∈ dvdBox m d, ∑ k ∈ Finset.range (Q / m), f (m * k + b₀) := by
  rw [← Finset.sum_product']
  refine (Finset.sum_bij (fun p _ ↦ m * p.2 + p.1) ?_ ?_ ?_ fun _ _ ↦ rfl).symm
  · rintro ⟨b₀, k⟩ hp
    simp only [Finset.mem_product, dvdBox, Finset.mem_filter, Finset.mem_range] at hp ⊢
    exact ⟨lt_of_lt_of_le (by nlinarith [hp.1.1])
      ((Nat.mul_le_mul_left m hp.2).trans_eq (Nat.mul_div_cancel' hmQ)),
      dvd_add (dvd_mul_of_dvd_left hdm k) hp.1.2⟩
  · rintro ⟨b₁, k₁⟩ hp₁ ⟨b₂, k₂⟩ hp₂ heq
    simp only [Finset.mem_product, dvdBox, Finset.mem_filter, Finset.mem_range] at hp₁ hp₂
    dsimp only at heq
    exact Prod.ext
      (by simpa [Nat.mul_add_mod, Nat.mod_eq_of_lt hp₁.1.1, Nat.mod_eq_of_lt hp₂.1.1] using
        congrArg (· % m) heq)
      (by simpa [Nat.mul_add_div hm, Nat.div_eq_of_lt hp₁.1.1, Nat.div_eq_of_lt hp₂.1.1] using
        congrArg (· / m) heq)
  · intro b hb
    simp only [dvdBox, Finset.mem_filter, Finset.mem_range] at hb
    exact ⟨(b % m, b / m), Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.mod_lt b hm), (Nat.dvd_mod_iff hdm).mpr hb.2⟩,
      Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul hm).mpr
        (by rw [mul_comm, Nat.mul_div_cancel' hmQ]; exact hb.1))⟩, Nat.div_add_mod b m⟩

private lemma sumThreeCubes_add_mul_modEq (m : ℕ) (q r : Fin 3 → ℕ) :
    sumThreeCubes (fun i ↦ ((m * q i + r i : ℕ) : ℤ)) ≡
      sumThreeCubes (fun i ↦ (r i : ℤ)) [ZMOD m] := by
  have hc : ∀ i : Fin 3, ((m * q i + r i : ℕ) : ℤ) ≡ (r i : ℤ) [ZMOD m] := fun i ↦ by
    rw [← ZMod.intCast_eq_intCast_iff]; simp
  simp only [sumThreeCubes_def]
  exact (((hc 0).pow 3).add ((hc 1).pow 3)).add ((hc 2).pow 3)

private lemma sum_modThreeBox_eq_sum_pi {M : Type*} [AddCommMonoid M]
    {Q m d : ℕ} (hm : 1 ≤ m) (hmQ : m ∣ Q) (hdm : d ∣ m) (f : (Fin 3 → ℕ) → M)
    (hf : ∀ q r : Fin 3 → ℕ, f (fun i ↦ m * q i + r i) = f r) :
    ∑ e ∈ modThreeBox Q d, f e = ((Q / m) ^ 3) • ∑ r ∈ modThreeBox m d, f r := by
  have hbij : ∑ e ∈ modThreeBox Q d, f e =
      ∑ _q ∈ Fintype.piFinset (fun _ : Fin 3 ↦ Finset.range (Q / m)),
        ∑ r ∈ modThreeBox m d, f r := by
    rw [← Finset.sum_product']
    refine (Finset.sum_bij (fun p _ i ↦ m * p.1 i + p.2 i) ?_ ?_ ?_
      fun p _ ↦ (hf p.1 p.2).symm).symm
    · rintro ⟨q, r⟩ hp
      simp only [Finset.mem_product, modThreeBox, Finset.mem_filter, Fintype.mem_piFinset,
        Finset.mem_range] at hp ⊢
      refine ⟨fun i ↦ lt_of_lt_of_le (by nlinarith [hp.2.1 i])
        ((Nat.mul_le_mul_left m (hp.1 i)).trans_eq (Nat.mul_div_cancel' hmQ)), ?_⟩
      exact (((sumThreeCubes_add_mul_modEq m q r).of_dvd
        (Int.natCast_dvd_natCast.mpr hdm)).dvd_iff).mpr hp.2.2
    · rintro ⟨q₁, r₁⟩ hp₁ ⟨q₂, r₂⟩ hp₂ heq
      simp only [Finset.mem_product, modThreeBox, Finset.mem_filter, Fintype.mem_piFinset,
        Finset.mem_range] at hp₁ hp₂
      ext i
      · simpa [Nat.mul_add_div hm, Nat.div_eq_of_lt (hp₁.2.1 i),
          Nat.div_eq_of_lt (hp₂.2.1 i)] using congrArg (· / m) (congr_fun heq i)
      · simpa [Nat.mul_add_mod, Nat.mod_eq_of_lt (hp₁.2.1 i),
          Nat.mod_eq_of_lt (hp₂.2.1 i)] using congrArg (· % m) (congr_fun heq i)
    · intro e he
      simp only [modThreeBox, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range] at he
      refine ⟨(fun i ↦ e i / m, fun i ↦ e i % m), Finset.mem_product.mpr
        ⟨Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul hm).mpr
          (by rw [mul_comm, Nat.mul_div_cancel' hmQ]; exact he.1 i)),
        Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i ↦
          Finset.mem_range.mpr (Nat.mod_lt (e i) hm),
          ((sumThreeCubes_mod_eq (m := m) e).of_dvd
            (Int.natCast_dvd_natCast.mpr hdm)).dvd_iff.mpr he.2⟩⟩,
        funext fun i ↦ Nat.div_add_mod (e i) m⟩
  rw [hbij, Finset.sum_const, Fintype.card_piFinset]; simp

private lemma sum_divisors_localExpSum_zero_div_cube {m : ℕ} (hm : 1 ≤ m) :
    ∑ n ∈ m.divisors, localExpSum 0 n / (n : ℝ) ^ 3 =
      ((modThreeBox m m).card : ℝ) / (m : ℝ) ^ 2 := by
  apply Complex.ofReal_injective; push_cast
  have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [eq_div_iff (pow_ne_zero 2 hmC)]
  have hmod1 : ∀ N : ℕ, modThreeBox N 1 = Fintype.piFinset fun _ : Fin 3 ↦ Finset.range N :=
    fun N ↦ by ext e; simp [modThreeBox]
  have hm3 : (∑ n ∈ m.divisors, (localExpSum 0 n : ℂ) / (n : ℂ) ^ 3) * (m : ℂ) ^ 3 =
      ((modThreeBox m m).card : ℂ) * (m : ℂ) := by
    rw [Finset.sum_mul]
    have hterm : ∀ n ∈ m.divisors, (localExpSum 0 n : ℂ) / (n : ℂ) ^ 3 * (m : ℂ) ^ 3 =
        ∑ u ∈ coprimeUnits n, ∑ y ∈ Fintype.piFinset (fun _ : Fin 3 ↦ Finset.range m),
          GaussSum.modAddExp (m : ℤ)
            ((((m / n) * u : ℕ) : ℤ) * sumThreeCubes (fun i ↦ (y i : ℤ))) := fun n hn ↦ by
      have hnm := (Nat.mem_divisors.mp hn).1
      have hn1 : 1 ≤ n := Nat.pos_of_dvd_of_pos hnm hm
      have hdiv_cast : (m : ℂ) / (n : ℂ) = ((m / n : ℕ) : ℂ) :=
        (Nat.cast_div hnm (Nat.cast_ne_zero.mpr (by omega))).symm
      rw [show (localExpSum 0 n : ℂ) / (n : ℂ) ^ 3 * (m : ℂ) ^ 3 =
          ((m / n : ℕ) : ℂ) ^ 3 * (localExpSum 0 n : ℂ) by rw [← hdiv_cast, div_pow]; ring,
        coe_localExpSum]
      simp_rw [shiftedCubicForm_zero_left]
      change ((m / n : ℕ) : ℂ) ^ 3 * ∑ u ∈ coprimeUnits n, _ = _
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      have hpi_eq := sum_modThreeBox_eq_sum_pi (M := ℂ) (Q := m) (m := n) (d := 1) hn1 hnm
        (one_dvd n)
        (fun y ↦ GaussSum.modAddExp (n : ℤ) ((u : ℤ) * sumThreeCubes (fun i ↦ (y i : ℤ))))
        (fun q r ↦ GaussSum.modAddExp_congr (by positivity)
          ((Int.ModEq.refl (u : ℤ)).mul (sumThreeCubes_add_mul_modEq n q r)))
      rw [hmod1 m, hmod1 n, nsmul_eq_mul, Nat.cast_pow] at hpi_eq
      rw [← hpi_eq]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [show (m : ℤ) = ((m / n : ℕ) : ℤ) * (n : ℤ) by
        exact_mod_cast (Nat.div_mul_cancel hnm).symm, Nat.cast_mul, mul_assoc]
      exact (modAddExp_mul_left_mul_right
        (Nat.cast_ne_zero.mpr (Nat.div_pos (Nat.le_of_dvd hm hnm) hn1).ne') _).symm
    have hicc := (sum_Icc_eq_sum_divisors_coprimeUnits hm fun a ↦
      ∑ y ∈ Fintype.piFinset (fun _ : Fin 3 ↦ Finset.range m),
        GaussSum.modAddExp (m : ℤ) ((a : ℤ) * sumThreeCubes (fun i ↦ (y i : ℤ)))).symm
    rw [Finset.sum_congr rfl hterm, hicc, Finset.sum_comm]
    simp_rw [sum_Icc_modAddExp_mul hm]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    rfl
  have hzero : ((∑ n ∈ m.divisors, (localExpSum 0 n : ℂ) / (n : ℂ) ^ 3) * (m : ℂ) ^ 2 -
      ((modThreeBox m m).card : ℂ)) * (m : ℂ) = 0 := by linear_combination hm3
  exact sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_right hmC)

private lemma sixCubesLocalSum_self_eq_mul_sq {m : ℕ} (hm : 1 ≤ m) :
    sixCubesLocalSum m m = (m : ℝ) * ((modThreeBox m m).card : ℝ) ^ 2 := by
  apply Complex.ofReal_injective; push_cast
  rw [coe_sixCubesLocalSum]
  change ∑ n ∈ lcmIccFilter m m, ∑ u ∈ coprimeUnits n, ∑ x ∈ modSixBox m m, _ = _
  rw [← lcmDivFilter_eq_lcmIccFilter hm, lcmDivFilter_self]
  have hsum_u : ∑ n ∈ m.divisors, ∑ u ∈ coprimeUnits n, ∑ x ∈ modSixBox m m,
      GaussSum.modAddExp (n : ℤ) ((u : ℤ) * sixCubesForm (fun i ↦ (x i : ℤ))) =
      ∑ n ∈ m.divisors, (n.totient : ℂ) * ((modSixBox m m).card : ℂ) :=
    Finset.sum_congr rfl fun n hn ↦ by
      have hnm := (Nat.mem_divisors.mp hn).1
      have hinner : ∀ u ∈ coprimeUnits n, ∑ x ∈ modSixBox m m,
          GaussSum.modAddExp (n : ℤ) ((u : ℤ) * sixCubesForm (fun i ↦ (x i : ℤ))) =
          ((modSixBox m m).card : ℂ) := fun u _ ↦ by
        rw [Finset.sum_congr rfl fun x hx ↦ (modAddExp_eq_one_iff
            (Nat.pos_of_dvd_of_pos hnm hm) _).mpr (dvd_mul_of_dvd_right (dvd_trans
              (Int.natCast_dvd_natCast.mpr hnm) (by
                have hx2 := (Finset.mem_filter.mp hx).2
                rw [sixCubesForm_def]; exact dvd_sub hx2.1 hx2.2)) _),
          Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul,
        card_coprimeUnits_eq_totient (Nat.pos_of_dvd_of_pos hnm hm)]
  rw [hsum_u, ← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_totient m, card_modSixBox_eq_sq m m]
  push_cast; rfl

private lemma pureMomentSum_self {m : ℕ} (hm : 1 ≤ m) :
    pureMomentSum m m = sixCubesLocalSum m m / (m : ℝ) ^ 6 := by
  rw [pureMomentSum, lcmDivFilter_self]
  have hterm : ∀ n₁ n₂ : ℕ, pureMomentTerm m m n₁ n₂ =
      ((m : ℝ)⁻¹ * (localExpSum 0 n₁ / (n₁ : ℝ) ^ 3)) *
        (localExpSum 0 n₂ / (n₂ : ℝ) ^ 3) := fun n₁ n₂ ↦ by
    rw [pureMomentTerm, dvdBox_self hm, Finset.sum_singleton, Nat.cast_zero]; push_cast; ring
  simp_rw [hterm]
  rw [← Finset.sum_mul_sum, ← Finset.mul_sum, mul_assoc, ← sq,
    sum_divisors_localExpSum_zero_div_cube hm, sixCubesLocalSum_self_eq_mul_sq hm]
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp

private lemma abs_localExpSum_zero_sq_le {n : ℕ} (hn : 1 ≤ n) :
    |localExpSum 0 n| ^ 2 ≤ (n.totient : ℝ) * sixCubesLocalSum n 1 := by
  have htri : |localExpSum 0 n| ≤
      ∑ u ∈ coprimeUnits n, (1 : ℝ) * ‖GaussSum.cubicExpSum (u : ℤ) n‖ ^ 3 := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real (localExpSum 0 n), localExpSum_eq_sum_cubicExpSum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun u _ ↦ ?_)
    rw [mul_zero, GaussSum.modAddExp_zero_right, one_mul, norm_pow, one_mul]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (coprimeUnits n)
    (fun _ ↦ (1 : ℝ)) (fun u ↦ ‖GaussSum.cubicExpSum (u : ℤ) n‖ ^ 3)
  simp only [one_pow, Finset.sum_const, nsmul_eq_mul, mul_one,
    card_coprimeUnits_eq_totient hn] at hcs
  have hpow6 : (∑ u ∈ coprimeUnits n, (‖GaussSum.cubicExpSum (u : ℤ) n‖ ^ 3) ^ 2) =
      sixCubesLocalSum n 1 := by
    rw [sixCubesLocalSum_one_eq_sum_cubicExpSum hn]
    exact Finset.sum_congr rfl fun u _ ↦ by ring
  exact (pow_le_pow_left₀ (abs_nonneg _) htri 2).trans (hpow6 ▸ hcs)

private lemma pureAbsMomentSum_self_eq {m : ℕ} (hm : 1 ≤ m) :
    pureAbsMomentSum m m =
      (m : ℝ)⁻¹ * (∑ n ∈ m.divisors, |localExpSum 0 n| / (n : ℝ) ^ 3) ^ 2 := by
  rw [pureAbsMomentSum, lcmDivFilter_self]
  have hterm : ∀ n₁ n₂ : ℕ, |pureMomentTerm m m n₁ n₂| =
      ((m : ℝ)⁻¹ * (|localExpSum 0 n₁| / (n₁ : ℝ) ^ 3)) *
        (|localExpSum 0 n₂| / (n₂ : ℝ) ^ 3) := fun n₁ n₂ ↦ by
    rw [pureMomentTerm, dvdBox_self hm, Finset.sum_singleton, Nat.cast_zero, abs_mul,
      abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg m)), abs_div, abs_mul, abs_pow,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((n₁ * n₂ : ℕ) : ℝ))]
    push_cast; ring
  simp_rw [hterm]
  rw [← Finset.sum_mul_sum, ← Finset.mul_sum, mul_assoc, ← sq]

private lemma pureAbsMomentSum_self {m : ℕ} (hm : 1 ≤ m) :
    pureAbsMomentSum m m ≤
      (m.divisors.card : ℝ) *
        ∑ n ∈ m.divisors.filter (fun n ↦ (m / n) ∣ m),
          |sixCubesLocalSum n 1| / (n : ℝ) ^ 6 := by
  have hfilt : m.divisors.filter (fun n ↦ (m / n) ∣ m) = m.divisors := by
    ext n; simp only [Finset.mem_filter, and_iff_left_iff_imp, Nat.mem_divisors]
    exact fun h ↦ Nat.div_dvd_of_dvd h.1
  rw [hfilt, pureAbsMomentSum_self_eq hm]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq m.divisors
    (fun _ ↦ (1 : ℝ)) (fun n ↦ |localExpSum 0 n| / (n : ℝ) ^ 3)
  simp only [one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, one_mul] at hcs
  have hsum_le : ∑ n ∈ m.divisors, (|localExpSum 0 n| / (n : ℝ) ^ 3) ^ 2 ≤
      (m : ℝ) * ∑ n ∈ m.divisors, |sixCubesLocalSum n 1| / (n : ℝ) ^ 6 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun n hn ↦ ?_
    have hnm := (Nat.mem_divisors.mp hn).1
    have htot_le : (n.totient : ℝ) ≤ (m : ℝ) := by
      exact_mod_cast (Nat.totient_le n).trans (Nat.le_of_dvd hm hnm)
    rw [div_pow, ← pow_mul, show 3 * 2 = 6 by norm_num,
      abs_of_nonneg (sixCubesLocalSum_nonneg n 1), mul_div_assoc']
    exact div_le_div_of_nonneg_right
      ((abs_localExpSum_zero_sq_le (Nat.pos_of_dvd_of_pos hnm hm)).trans
        (mul_le_mul_of_nonneg_right htot_le (sixCubesLocalSum_nonneg n 1))) (by positivity)
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  calc (m : ℝ)⁻¹ * (∑ n ∈ m.divisors, |localExpSum 0 n| / (n : ℝ) ^ 3) ^ 2
      ≤ (m : ℝ)⁻¹ * ((m.divisors.card : ℝ) *
          ((m : ℝ) * ∑ n ∈ m.divisors, |sixCubesLocalSum n 1| / (n : ℝ) ^ 6)) :=
        mul_le_mul_of_nonneg_left
          (hcs.trans (mul_le_mul_of_nonneg_left hsum_le (Nat.cast_nonneg _))) (by positivity)
    _ = (m.divisors.card : ℝ) * ∑ n ∈ m.divisors, |sixCubesLocalSum n 1| / (n : ℝ) ^ 6 := by
        field_simp

private lemma coprime_mul_of_dvd {m₁ m₂ d₁ d₂ : ℕ} (hcop : Nat.Coprime m₁ m₂)
    (hd₁ : d₁ ∣ m₁) (hd₂ : d₂ ∣ m₂) : Nat.Coprime (m₁ * d₁) (m₂ * d₂) :=
  (hcop.mul_right (hcop.coprime_dvd_right hd₂)).mul_left
    ((hcop.coprime_dvd_left hd₁).mul_right ((hcop.coprime_dvd_left hd₁).coprime_dvd_right hd₂))

/-- Lemma 2.5 (part 1): exact evaluation of the pure second-moment average over
$\mathrm{lcm}(n_1, d) = \mathrm{lcm}(n_2, d) = m$ for $d \mid m$. -/
theorem sum_lcm_eq_mul_localExpSum_sq {d m : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m) (hdm : d ∣ m) :
    ∑ n₁ ∈ m.divisors.filter (Nat.lcm · d = m),
      ∑ n₂ ∈ m.divisors.filter (Nat.lcm · d = m),
        (m : ℝ)⁻¹ * ∑ b ∈ (Finset.range m).filter (d ∣ ·),
          localExpSum (b : ℤ) n₁ * localExpSum (b : ℤ) n₂ / (((n₁ * n₂ : ℕ) : ℝ) ^ 3) =
      sixCubesLocalSum m d / (m : ℝ) ^ 6 := by
  change pureMomentSum d m = sixCubesLocalSum m d / (m : ℝ) ^ 6
  refine primePow_dvd_induction (fun d m ↦ pureMomentSum d m = sixCubesLocalSum m d / (m : ℝ) ^ 6)
    ?_ (fun p e f hp hef ↦ ?_) (fun d₁ d₂ m₁ m₂ hd₁ hd₂ hm₁ hm₂ hd₁m hd₂m hcop ih₁ ih₂ ↦ ?_)
    hd hm hdm
  · simp [pureMomentSum, lcmDivFilter_self, pureMomentTerm, dvdBox_self,
      sixCubesLocalSum_one_eq_sum_cubicExpSum, GaussSum.cubicExpSum_one]
  · rcases lt_or_eq_of_le hef with hlt | rfl
    · exact pureMomentSum_primePow_lt hp hlt
    · exact pureMomentSum_self (Nat.one_le_pow _ _ hp.pos)
  · rw [pureMomentSum_mul hm₁ hm₂ hd₁m hd₂m hcop, ih₁, ih₂,
      sixCubesLocalSum_mul_of_coprime hm₁ hm₂ hd₁ hd₂ (coprime_mul_of_dvd hcop hd₁m hd₂m)]
    push_cast; rw [mul_pow]; ring

/-- Lemma 2.5 (part 2): absolute upper bound for the pure second-moment average over
$\mathrm{lcm}(n_1, d) = \mathrm{lcm}(n_2, d) = m$ in terms of $\tau(m)$ and divisors $rn = m$
with $r \mid d$. -/
theorem sum_lcm_eq_abs_mul_localExpSum_sq_le {d m : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m) (hdm : d ∣ m) :
    ∑ n₁ ∈ m.divisors.filter (Nat.lcm · d = m),
      ∑ n₂ ∈ m.divisors.filter (Nat.lcm · d = m),
        |(m : ℝ)⁻¹ * ∑ b ∈ (Finset.range m).filter (d ∣ ·),
          localExpSum (b : ℤ) n₁ * localExpSum (b : ℤ) n₂ / (((n₁ * n₂ : ℕ) : ℝ) ^ 3)| ≤
      (m.divisors.card : ℝ) *
        ∑ n ∈ m.divisors.filter (fun n ↦ (m / n) ∣ d),
          |sixCubesLocalSum n 1| / (n : ℝ) ^ 6 := by
  change pureAbsMomentSum d m ≤ _
  refine primePow_dvd_induction (fun d m ↦ pureAbsMomentSum d m ≤ (m.divisors.card : ℝ) *
      ∑ n ∈ m.divisors.filter (fun n ↦ (m / n) ∣ d), |sixCubesLocalSum n 1| / (n : ℝ) ^ 6)
    ?_ (fun p e f hp hef ↦ ?_) (fun d₁ d₂ m₁ m₂ hd₁ hd₂ hm₁ hm₂ hd₁m hd₂m hcop ih₁ ih₂ ↦ ?_)
    hd hm hdm
  · rw [show (1 : ℕ).divisors.filter (fun n ↦ (1 / n) ∣ 1) = {1} by decide]
    simp [pureAbsMomentSum, lcmDivFilter_self, pureMomentTerm, dvdBox_self,
      sixCubesLocalSum_one_eq_sum_cubicExpSum, GaussSum.cubicExpSum_one]
  · rcases lt_or_eq_of_le hef with hlt | rfl
    · exact pureAbsMomentSum_primePow_lt hp hlt
    · exact pureAbsMomentSum_self (Nat.one_le_pow _ _ hp.pos)
  · rw [pureAbsMomentSum_mul hm₁ hm₂ hd₁m hd₂m hcop, rhsDivisorSum_mul hm₁ hm₂ hd₁m hd₂m hcop]
    exact mul_le_mul ih₁ ih₂
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
      (mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ ↦ by positivity))

/-! ### 3. Mixed Exponential Sum Moment Identity and Bound (Lemma 2.6) -/

private noncomputable def mixedMomentTerm (m d n : ℕ) : ℝ :=
  ((m : ℝ) ^ 3)⁻¹ * ∑ e ∈ modThreeBox m d,
    localExpSum (sumThreeCubes (fun i ↦ (e i : ℤ))) n / (n : ℝ) ^ 3

private noncomputable def mixedMomentSum (d m : ℕ) : ℝ :=
  ∑ n ∈ lcmDivFilter m d, mixedMomentTerm m d n

private noncomputable def mixedAbsMomentSum (d m : ℕ) : ℝ :=
  ∑ n ∈ lcmDivFilter m d, |mixedMomentTerm m d n|

private lemma mixedMomentTerm_mul {m₁ m₂ d₁ d₂ n₁ n₂ : ℕ}
    (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂) (hd₁ : d₁ ∣ m₁) (hd₂ : d₂ ∣ m₂) (hcop : Nat.Coprime m₁ m₂)
    (hn₁ : n₁ ∣ m₁) (hn₂ : n₂ ∣ m₂) :
    mixedMomentTerm (m₁ * m₂) (d₁ * d₂) (n₁ * n₂) =
      mixedMomentTerm m₁ d₁ n₁ * mixedMomentTerm m₂ d₂ n₂ := by
  have hcop_n : Nat.Coprime n₁ n₂ := (hcop.coprime_dvd_left hn₁).coprime_dvd_right hn₂
  have hcongr : ∀ (n m : ℕ), n ∣ m → ∀ e : Fin 3 → ℕ,
      localExpSum (sumThreeCubes (fun i ↦ ((e i % m : ℕ) : ℤ))) n =
        localExpSum (sumThreeCubes (fun i ↦ (e i : ℤ))) n := fun n m hnm e ↦
    localExpSum_congr ((sumThreeCubes_mod_eq e).of_dvd (Int.natCast_dvd_natCast.mpr hnm))
  let f : (Fin 3 → ℕ) → (Fin 3 → ℕ) → ℝ := fun e₁ e₂ ↦
    (localExpSum (sumThreeCubes (fun i ↦ (e₁ i : ℤ))) n₁ / (n₁ : ℝ) ^ 3) *
      (localExpSum (sumThreeCubes (fun i ↦ (e₂ i : ℤ))) n₂ / (n₂ : ℝ) ^ 3)
  have hf_mod : ∀ e : Fin 3 → ℕ, f (fun i ↦ e i % m₁) (fun i ↦ e i % m₂) = f e e := fun e ↦ by
    dsimp only [f]; rw [hcongr n₁ m₁ hn₁ e, hcongr n₂ m₂ hn₂ e]
  have hdiag : ∀ e : Fin 3 → ℕ,
      localExpSum (sumThreeCubes (fun i ↦ (e i : ℤ))) (n₁ * n₂) / ((n₁ * n₂ : ℕ) : ℝ) ^ 3 =
        f e e := fun e ↦ by
    dsimp only [f]; rw [localExpSum_mul_of_coprime hcop_n]; push_cast; ring
  rw [mixedMomentTerm, mixedMomentTerm, mixedMomentTerm]
  simp_rw [hdiag]
  rw [sum_modThreeBox_crt hm₁ hm₂ hd₁ hd₂ hcop f hf_mod, ← Finset.sum_mul_sum]
  push_cast; ring

private lemma mixedMomentSum_mul {m₁ m₂ d₁ d₂ : ℕ} (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂)
    (hd₁ : d₁ ∣ m₁) (hd₂ : d₂ ∣ m₂) (hcop : Nat.Coprime m₁ m₂) :
    mixedMomentSum (d₁ * d₂) (m₁ * m₂) = mixedMomentSum d₁ m₁ * mixedMomentSum d₂ m₂ := by
  rw [mixedMomentSum, sum_lcmDivFilter_mul hm₁ hm₂ hd₁ hd₂ hcop, mixedMomentSum, mixedMomentSum,
    Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun n₁ hn₁ ↦ Finset.sum_congr rfl fun n₂ hn₂ ↦
    mixedMomentTerm_mul hm₁ hm₂ hd₁ hd₂ hcop
      (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hn₁).1)
      (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hn₂).1)

private lemma mixedAbsMomentSum_mul {m₁ m₂ d₁ d₂ : ℕ} (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂)
    (hd₁ : d₁ ∣ m₁) (hd₂ : d₂ ∣ m₂) (hcop : Nat.Coprime m₁ m₂) :
    mixedAbsMomentSum (d₁ * d₂) (m₁ * m₂) =
      mixedAbsMomentSum d₁ m₁ * mixedAbsMomentSum d₂ m₂ := by
  rw [mixedAbsMomentSum, sum_lcmDivFilter_mul hm₁ hm₂ hd₁ hd₂ hcop, mixedAbsMomentSum,
    mixedAbsMomentSum, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun n₁ hn₁ ↦ Finset.sum_congr rfl fun n₂ hn₂ ↦ ?_
  rw [mixedMomentTerm_mul hm₁ hm₂ hd₁ hd₂ hcop
    (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hn₁).1)
    (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hn₂).1), abs_mul]

private lemma mixedMomentSum_primePow_lt {p e f : ℕ} (hp : p.Prime) (hef : e < f) :
    mixedMomentSum (p ^ e) (p ^ f) =
      sixCubesLocalSum (p ^ f) (p ^ e) / ((p ^ f : ℕ) : ℝ) ^ 6 := by
  set m := p ^ f; set d := p ^ e
  have hm_pos : 1 ≤ m := Nat.one_le_pow f p hp.pos
  rw [mixedMomentSum, lcmDivFilter_primePow_lt hp hef, Finset.sum_singleton, mixedMomentTerm]
  have hC : ∑ eb ∈ modThreeBox m d,
      (localExpSum (sumThreeCubes (fun i ↦ (eb i : ℤ))) m : ℂ) = (sixCubesLocalSum m d : ℂ) := by
    have hterm : ∀ eb ∈ modThreeBox m d,
        (localExpSum (sumThreeCubes (fun i ↦ (eb i : ℤ))) m : ℂ) =
          ∑ u ∈ coprimeUnits m, ∑ y ∈ modThreeBox m d, GaussSum.modAddExp (m : ℤ)
            ((u : ℤ) * (sumThreeCubes (fun i ↦ (y i : ℤ)) -
              sumThreeCubes (fun i ↦ (eb i : ℤ)))) := fun eb heb ↦
      localExpSum_primePow_eq_sum_modThreeBox hp hef (Finset.mem_filter.mp heb).2
    rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
    have hswap : ∑ u ∈ coprimeUnits m, ∑ eb ∈ modThreeBox m d, ∑ y ∈ modThreeBox m d,
          GaussSum.modAddExp (m : ℤ) ((u : ℤ) * (sumThreeCubes (fun i ↦ (y i : ℤ)) -
            sumThreeCubes (fun i ↦ (eb i : ℤ)))) =
        ∑ u ∈ coprimeUnits m, ∑ x ∈ modSixBox m d,
          GaussSum.modAddExp (m : ℤ) ((u : ℤ) * sixCubesForm (fun i ↦ (x i : ℤ))) :=
      Finset.sum_congr rfl fun u _ ↦ by
        rw [Finset.sum_comm, ← sum_modSixBox_eq]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        congr 2; simp only [sixCubesForm_def, firstThree_def, lastThree_def]
    rw [hswap, coe_sixCubesLocalSum]
    change ∑ u ∈ coprimeUnits m, _ =
      ∑ n ∈ lcmIccFilter m d, ∑ u ∈ coprimeUnits n, ∑ x ∈ modSixBox m d, _
    rw [← lcmDivFilter_eq_lcmIccFilter hm_pos, lcmDivFilter_primePow_lt hp hef,
      Finset.sum_singleton]
  have hR : ∑ eb ∈ modThreeBox m d, localExpSum (sumThreeCubes (fun i ↦ (eb i : ℤ))) m =
      sixCubesLocalSum m d := Complex.ofReal_injective (by push_cast; exact hC)
  rw [← Finset.sum_div, hR, show ((p ^ f : ℕ) : ℝ) = (m : ℝ) from rfl]
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp

private lemma mixedAbsMomentSum_primePow_lt {p e f : ℕ} (hp : p.Prime) (hef : e < f) :
    mixedAbsMomentSum (p ^ e) (p ^ f) ≤
      ((p ^ e : ℕ) : ℝ) * ((p ^ f).divisors.card : ℝ) *
        ∑ n ∈ (p ^ f).divisors.filter (fun n ↦ (p ^ f / n) ∣ (p ^ e)),
          |sixCubesLocalSum n 1| / (n : ℝ) ^ 6 := by
  have heq := mixedMomentSum_primePow_lt hp hef
  rw [mixedMomentSum, lcmDivFilter_primePow_lt hp hef, Finset.sum_singleton] at heq
  rw [mixedAbsMomentSum, lcmDivFilter_primePow_lt hp hef, Finset.sum_singleton, heq, abs_div,
    abs_pow, abs_of_nonneg (sixCubesLocalSum_nonneg _ _), abs_of_nonneg (Nat.cast_nonneg _)]
  calc sixCubesLocalSum (p ^ f) (p ^ e) / ((p ^ f : ℕ) : ℝ) ^ 6
      ≤ ((p ^ f).divisors.card : ℝ) *
          ∑ n ∈ (p ^ f).divisors.filter (fun n ↦ (p ^ f / n) ∣ (p ^ e)),
            |sixCubesLocalSum n 1| / (n : ℝ) ^ 6 := sixCubesLocalSum_primePow_lt_le hp hef
    _ = 1 * _ := (one_mul _).symm
    _ ≤ ((p ^ e : ℕ) : ℝ) * _ := mul_le_mul_of_nonneg_right
          (by exact_mod_cast Nat.one_le_pow e p hp.pos) (by positivity)
    _ = _ := by ring

private lemma mixedMomentSum_self {m : ℕ} (hm : 1 ≤ m) :
    mixedMomentSum m m = sixCubesLocalSum m m / (m : ℝ) ^ 6 := by
  rw [mixedMomentSum, lcmDivFilter_self]
  have hterm : ∀ n ∈ m.divisors, mixedMomentTerm m m n =
      ((modThreeBox m m).card : ℝ) / (m : ℝ) ^ 3 * (localExpSum 0 n / (n : ℝ) ^ 3) := by
    intro n hn
    have hcongr : ∀ eb ∈ modThreeBox m m,
        localExpSum (sumThreeCubes (fun i ↦ (eb i : ℤ))) n = localExpSum 0 n := fun eb heb ↦
      localExpSum_congr (Int.modEq_zero_iff_dvd.mpr
        (dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.mem_divisors.mp hn).1)
          (Finset.mem_filter.mp heb).2))
    rw [mixedMomentTerm, ← Finset.sum_div, Finset.sum_congr rfl hcongr, Finset.sum_const,
      nsmul_eq_mul]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, sum_divisors_localExpSum_zero_div_cube hm,
    sixCubesLocalSum_self_eq_mul_sq hm]
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp

private lemma mixedAbsMomentSum_self {m : ℕ} (hm : 1 ≤ m) :
    mixedAbsMomentSum m m ≤
      (m : ℝ) * (m.divisors.card : ℝ) *
        ∑ n ∈ m.divisors.filter (fun n ↦ (m / n) ∣ m),
          |sixCubesLocalSum n 1| / (n : ℝ) ^ 6 := by
  have hcard_le : ((modThreeBox m m).card : ℝ) / (m : ℝ) ^ 3 ≤ 1 := by
    refine div_le_one_of_le₀ ?_ (by positivity)
    exact_mod_cast (Finset.card_filter_le _ _).trans_eq
      (by rw [Fintype.card_piFinset]; simp)
  have hsum_le : mixedAbsMomentSum m m ≤ ∑ n ∈ m.divisors, |localExpSum 0 n| / (n : ℝ) ^ 3 := by
    rw [mixedAbsMomentSum, lcmDivFilter_self]
    refine Finset.sum_le_sum fun n hn ↦ ?_
    have hcongr : ∀ eb ∈ modThreeBox m m,
        localExpSum (sumThreeCubes (fun i ↦ (eb i : ℤ))) n = localExpSum 0 n := fun eb heb ↦
      localExpSum_congr (Int.modEq_zero_iff_dvd.mpr
        (dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.mem_divisors.mp hn).1)
          (Finset.mem_filter.mp heb).2))
    rw [mixedMomentTerm, ← Finset.sum_div, Finset.sum_congr rfl hcongr, Finset.sum_const,
      nsmul_eq_mul, abs_mul, abs_div, abs_mul,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((m : ℝ) ^ 3)⁻¹),
      abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ 3)]
    calc ((m : ℝ) ^ 3)⁻¹ * (((modThreeBox m m).card : ℝ) * |localExpSum 0 n| / (n : ℝ) ^ 3)
        = (((modThreeBox m m).card : ℝ) / (m : ℝ) ^ 3) * (|localExpSum 0 n| / (n : ℝ) ^ 3) := by
          ring
      _ ≤ 1 * (|localExpSum 0 n| / (n : ℝ) ^ 3) :=
          mul_le_mul_of_nonneg_right hcard_le (by positivity)
      _ = |localExpSum 0 n| / (n : ℝ) ^ 3 := one_mul _
  have h1_le : (1 : ℝ) ≤ ∑ n ∈ m.divisors, |localExpSum 0 n| / (n : ℝ) ^ 3 := by
    have h1 := Finset.single_le_sum
      (f := fun n : ℕ ↦ |localExpSum 0 n| / (n : ℝ) ^ 3) (fun _ _ ↦ by positivity)
      (Nat.mem_divisors.mpr ⟨one_dvd m, by omega⟩)
    norm_num [localExpSum_one] at h1
    exact h1
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  calc mixedAbsMomentSum m m
      ≤ ∑ n ∈ m.divisors, |localExpSum 0 n| / (n : ℝ) ^ 3 := hsum_le
    _ ≤ (∑ n ∈ m.divisors, |localExpSum 0 n| / (n : ℝ) ^ 3) ^ 2 := by
        rw [sq]; exact le_mul_of_one_le_right (Finset.sum_nonneg fun _ _ ↦ by positivity) h1_le
    _ = (m : ℝ) * pureAbsMomentSum m m := by rw [pureAbsMomentSum_self_eq hm]; field_simp
    _ ≤ (m : ℝ) * ((m.divisors.card : ℝ) *
          ∑ n ∈ m.divisors.filter (fun n ↦ (m / n) ∣ m), |sixCubesLocalSum n 1| / (n : ℝ) ^ 6) :=
        mul_le_mul_of_nonneg_left (pureAbsMomentSum_self hm) (Nat.cast_nonneg m)
    _ = _ := by ring

/-- Lemma 2.6 (part 1): exact evaluation of the mixed moment average over
$\mathrm{lcm}(n, d) = m$ for $d \mid m$. -/
theorem sum_lcm_eq_sum_three_localExpSum {d m : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m) (hdm : d ∣ m) :
    ∑ n ∈ m.divisors.filter (Nat.lcm · d = m),
      ((m : ℝ) ^ 3)⁻¹ *
        ∑ e ∈ (Fintype.piFinset fun _ : Fin 3 ↦ Finset.range m).filter
          (fun e ↦ (d : ℤ) ∣ sumThreeCubes (fun i ↦ (e i : ℤ))),
          localExpSum (sumThreeCubes (fun i ↦ (e i : ℤ))) n / (n : ℝ) ^ 3 =
      sixCubesLocalSum m d / (m : ℝ) ^ 6 := by
  change mixedMomentSum d m = sixCubesLocalSum m d / (m : ℝ) ^ 6
  refine primePow_dvd_induction (fun d m ↦ mixedMomentSum d m = sixCubesLocalSum m d / (m : ℝ) ^ 6)
    ?_ (fun p e f hp hef ↦ ?_) (fun d₁ d₂ m₁ m₂ hd₁ hd₂ hm₁ hm₂ hd₁m hd₂m hcop ih₁ ih₂ ↦ ?_)
    hd hm hdm
  · have hmod1 : modThreeBox 1 1 = {0} := by ext e; simp [modThreeBox, funext_iff]
    simp [mixedMomentSum, lcmDivFilter_self, mixedMomentTerm, hmod1,
      sixCubesLocalSum_one_eq_sum_cubicExpSum, GaussSum.cubicExpSum_one]
  · rcases lt_or_eq_of_le hef with hlt | rfl
    · exact mixedMomentSum_primePow_lt hp hlt
    · exact mixedMomentSum_self (Nat.one_le_pow _ _ hp.pos)
  · rw [mixedMomentSum_mul hm₁ hm₂ hd₁m hd₂m hcop, ih₁, ih₂,
      sixCubesLocalSum_mul_of_coprime hm₁ hm₂ hd₁ hd₂ (coprime_mul_of_dvd hcop hd₁m hd₂m)]
    push_cast; rw [mul_pow]; ring

/-- Lemma 2.6 (part 2): absolute upper bound for the mixed moment average over
$\mathrm{lcm}(n, d) = m$ in terms of $d \tau(m)$ and divisors $rn = m$ with $r \mid d$. -/
theorem sum_lcm_eq_abs_sum_three_localExpSum_le {d m : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m) (hdm : d ∣ m) :
    ∑ n ∈ m.divisors.filter (Nat.lcm · d = m),
      |((m : ℝ) ^ 3)⁻¹ *
        ∑ e ∈ (Fintype.piFinset fun _ : Fin 3 ↦ Finset.range m).filter
          (fun e ↦ (d : ℤ) ∣ sumThreeCubes (fun i ↦ (e i : ℤ))),
          localExpSum (sumThreeCubes (fun i ↦ (e i : ℤ))) n / (n : ℝ) ^ 3| ≤
      (d : ℝ) * (m.divisors.card : ℝ) *
        ∑ n ∈ m.divisors.filter (fun n ↦ (m / n) ∣ d),
          |sixCubesLocalSum n 1| / (n : ℝ) ^ 6 := by
  change mixedAbsMomentSum d m ≤ _
  refine primePow_dvd_induction (fun d m ↦ mixedAbsMomentSum d m ≤
      (d : ℝ) * (m.divisors.card : ℝ) *
        ∑ n ∈ m.divisors.filter (fun n ↦ (m / n) ∣ d), |sixCubesLocalSum n 1| / (n : ℝ) ^ 6)
    ?_ (fun p e f hp hef ↦ ?_) (fun d₁ d₂ m₁ m₂ hd₁ hd₂ hm₁ hm₂ hd₁m hd₂m hcop ih₁ ih₂ ↦ ?_)
    hd hm hdm
  · have hmod1 : modThreeBox 1 1 = {0} := by ext e; simp [modThreeBox, funext_iff]
    rw [show (1 : ℕ).divisors.filter (fun n ↦ (1 / n) ∣ 1) = {1} by decide]
    simp [mixedAbsMomentSum, lcmDivFilter_self, mixedMomentTerm, hmod1,
      sixCubesLocalSum_one_eq_sum_cubicExpSum, GaussSum.cubicExpSum_one]
  · rcases lt_or_eq_of_le hef with hlt | rfl
    · exact mixedAbsMomentSum_primePow_lt hp hlt
    · exact mixedAbsMomentSum_self (Nat.one_le_pow _ _ hp.pos)
  · rw [mixedAbsMomentSum_mul hm₁ hm₂ hd₁m hd₂m hcop,
      show ((d₁ * d₂ : ℕ) : ℝ) * ((m₁ * m₂).divisors.card : ℝ) *
          ∑ n ∈ (m₁ * m₂).divisors.filter (fun n ↦ (m₁ * m₂ / n) ∣ (d₁ * d₂)),
            |sixCubesLocalSum n 1| / (n : ℝ) ^ 6 =
        ((d₁ : ℝ) * (((m₁ * m₂).divisors.card : ℝ) *
          ∑ n ∈ (m₁ * m₂).divisors.filter (fun n ↦ (m₁ * m₂ / n) ∣ (d₁ * d₂)),
            |sixCubesLocalSum n 1| / (n : ℝ) ^ 6)) * (d₂ : ℝ) by push_cast; ring,
      rhsDivisorSum_mul hm₁ hm₂ hd₁m hd₂m hcop]
    calc mixedAbsMomentSum d₁ m₁ * mixedAbsMomentSum d₂ m₂
        ≤ ((d₁ : ℝ) * (m₁.divisors.card : ℝ) *
            ∑ n ∈ m₁.divisors.filter (fun n ↦ (m₁ / n) ∣ d₁),
              |sixCubesLocalSum n 1| / (n : ℝ) ^ 6) *
          ((d₂ : ℝ) * (m₂.divisors.card : ℝ) *
            ∑ n ∈ m₂.divisors.filter (fun n ↦ (m₂ / n) ∣ d₂),
              |sixCubesLocalSum n 1| / (n : ℝ) ^ 6) :=
          mul_le_mul ih₁ ih₂ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
            (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
              (Finset.sum_nonneg fun _ _ ↦ by positivity))
      _ = _ := by ring

end Papers.arxiv_2304_08674
