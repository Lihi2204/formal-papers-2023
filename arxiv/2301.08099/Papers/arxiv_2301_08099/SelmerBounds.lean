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

public import Papers.arxiv_2301_08099.PadicTools

import Mathlib.NumberTheory.Padics.RingHoms
import TauCeti.NumberTheory.Padics.PadicIntegers

/-!
# Necessary Congruence and Legendre Conditions on the $2$-Selmer Group

This module formalizes Section 2 (Lemmas 2.2 and 2.3) of Chakraborty and Ghale
(`arXiv:2301.08099v1`), establishing the necessary prime-factor, parity, and Legendre-symbol
restrictions on normalized squarefree representatives $(b_1, b_2)$ of elements in
`heronianSelmerGroup n hn` ($S^{(2)}(E_n/\mathbb{Q})$), building on the $p$-adic and reciprocity
lemmas in `Papers.arxiv_2301_08099.PadicTools`:

1. **Lemma 2.2 (, odd $n$ with $n^2 + 1 = 2q$)**: any normalized pair $(b_1, b_2)$
   in $S^{(2)}(E_n/\mathbb{Q})$ satisfies:
   - `[a]` every prime divisor $p \mid b_1$ divides $n$ and satisfies $p \equiv 1, 5 \pmod 8$;
   - `[b]` $b_2 \in \{1, q\}$, and if $n$ has a prime factor $p \equiv 5 \pmod 8$, then
     $b_2 \ne q$ (so $(1, q) \notin S^{(2)}(E_n/\mathbb{Q})$);
   - `[c]` the number $\Omega_{5, b_1}$ of prime divisors of $b_1$ congruent to $5 \pmod 8$ is
     even.
2. **Lemma 2.3 (, even $n$ with $n^2 + 1 = q$)**: any normalized pair $(b_1, b_2)$
   in $S^{(2)}(E_n/\mathbb{Q})$ satisfies $b_2 = 1$ and every prime divisor $p \mid b_1$ divides
   $n$, satisfies $p \equiv 1, 5 \pmod 8$, and differs from $q$.

## Main declarations

- `Papers.arxiv_2301_08099.selmer_odd_bounds`: Lemma 2.2 for odd $n$.
- `Papers.arxiv_2301_08099.one_q_notMem_selmerGroup₂`: Lemma 2.2`[b]` corollary
  $(1, q) \notin S^{(2)}(E_n/\mathbb{Q})$ when $n$ has a prime divisor $p \equiv 5 \pmod 8$.
- `Papers.arxiv_2301_08099.selmer_even_bounds`: Lemma 2.3 for even $n$.

## Source correspondence

- `main.tex` (`arXiv:2301.08099v1`):
  - Section 2, Lemma 2.2 (, lines 169–184): `selmer_odd_bounds`,
    `one_q_notMem_selmerGroup₂`.
  - Section 2, Lemma 2.3 (, lines 185–193): `selmer_even_bounds`.
-/

public section

namespace Papers.arxiv_2301_08099

open WeierstrassCurve PaperLib.WeierstrassCurve NumberField IsDedekindDomain

/-! ### Lemma 2.2: bounds for odd $n$ -/

/-- **Lemma 2.2 (, lines 169–184)**: for squarefree odd $n$ ($n \ne 0$) with
$n^2 + 1 = 2q$ ($q$ prime), any normalized squarefree pair `(b₁, b₂)` in
`heronianSelmerGroup n hn` satisfies:
`[a]` every prime factor `p` of `b₁` divides `n` and satisfies `p ≡ 1, 5 (mod 8)`;
`[b]` `b₂ ∈ {1, q}`, and if `n` has a prime factor `p ≡ 5 (mod 8)`, then `b₂ ≠ q`;
`[c]` the number `intPrimeModEightCount 5 b₁` of prime factors of `b₁` congruent to `5 (mod 8)`
is even. -/
theorem selmer_odd_bounds {n q : ℕ} (hn : n ≠ 0) (hsf : Squarefree n) (hodd : Odd n)
    (hq_prime : q.Prime) (hq_eq : n ^ 2 + 1 = 2 * q)
    {b₁ b₂ : ℤ} (hnorm : IsNormalizedPair n b₁ b₂)
    (hm : heronianPair n hn (Int.cast_ne_zero.mpr hnorm.1.ne')
        (Int.cast_ne_zero.mpr hnorm.2.1.ne') ∈ heronianSelmerGroup n hn) :
    (∀ p : ℕ, p.Prime → (p : ℤ) ∣ b₁ → p ∣ n ∧ (p % 8 = 1 ∨ p % 8 = 5)) ∧
    (b₂ = 1 ∨ b₂ = (q : ℤ)) ∧
    ((∃ p : ℕ, p.Prime ∧ p ∣ n ∧ p % 8 = 5) → b₂ ≠ (q : ℤ)) ∧
    Even (intPrimeModEightCount 5 b₁) := by
  have hne0 : (0 : ℤ) ≠ -((n : ℤ) ^ 2) := by
    have := sq_pos_of_ne_zero (Int.natCast_ne_zero.mpr hn); linarith
  have hne1 : (1 : ℤ) ≠ -((n : ℤ) ^ 2) := by
    have := sq_pos_of_ne_zero (Int.natCast_ne_zero.mpr hn); linarith
  let _ : (splitCubic (0 : ℚ) 1 (-(n : ℚ) ^ 2)).toAffine.IsElliptic :=
    isElliptic_heronianCurve hn
  let W := (splitCubic (0 : ℚ) 1 (-(n : ℚ) ^ 2)).toAffine
  have hm' : heronianPair n hn (Int.cast_ne_zero.mpr hnorm.1.ne')
      (Int.cast_ne_zero.mpr hnorm.2.1.ne') ∈
      W.selmerGroup₂ (𝓞 ℚ) (fun w : InfinitePlace ℚ ↦ w.Completion) := by
    rwa [heronianSelmerGroup_def] at hm
  obtain ⟨hb₁pos, hb₂pos, hsf₁, hsf₂, hodd_b₂, _⟩ := hnorm
  have hnb₂_2 : ¬ (2 : ℤ) ∣ b₂ := hodd_b₂ hodd
  have : Fact q.Prime := ⟨hq_prime⟩
  have hloc (p : ℕ) [Fact p.Prime] :
      ∃ z₁ z₂ z₃ : ℚ_[p], SplitCubicHomogSol (0 : ℚ_[p]) 1 (-(n : ℚ_[p]) ^ 2) b₁ b₂ z₁ z₂ z₃ := by
    let v : HeightOneSpectrum (𝓞 ℚ) := Rat.HeightOneSpectrum.primesEquiv.symm ⟨p, Fact.out⟩
    have hv_gen : Rat.HeightOneSpectrum.natGenerator v = p :=
      congrArg Subtype.val (Rat.HeightOneSpectrum.primesEquiv.apply_symm_apply ⟨p, Fact.out⟩)
    have hvLoc := ((W.mem_selmerGroup₂_iff (𝓞 ℚ)
      (fun w : InfinitePlace ℚ ↦ w.Completion)).mp hm').2.1 v
    rw [heronianPair_def] at hvLoc
    have hpadic := (mem_localCondition_adicCompletion_iff_padic
      (0 : ℚ) 1 (-(n : ℚ) ^ 2)
      (by norm_num)
      (by have : (0 : ℚ) < (n : ℚ) ^ 2 := (by positivity); linarith)
      (by have : (0 : ℚ) < (n : ℚ) ^ 2 := (by positivity); linarith)
      (Int.cast_ne_zero.mpr hb₁pos.ne') (Int.cast_ne_zero.mpr hb₂pos.ne') v hv_gen).mp hvLoc
    simpa using hpadic
  have hsupp {p : ℕ} (hp : p.Prime) (hd : (p : ℤ) ∣ b₁ ∨ (p : ℤ) ∣ b₂) :
      p = 2 ∨ p ∣ n ∨ p = q := by
    have hdvd := dvd_of_mem_selmerGroup₂_splitCubic
      (fun w : InfinitePlace ℚ ↦ w.Completion)
      (e₁ := (0 : ℤ)) (e₂ := (1 : ℤ)) (e₃ := -((n : ℤ) ^ 2))
      (by norm_num) hne0 hne1
      hsf₁ hsf₂ (by rw [heronianPair_def] at hm'; convert hm'; norm_cast) hp hd
    rcases hdvd with hp2 | h12 | h23 | h31
    · exact Or.inl hp2
    · exfalso; norm_num at h12; exact hp.not_dvd_one (Int.ofNat_dvd.mp h12)
    · right; right
      have h2q : (p : ℤ) ∣ 2 * (q : ℤ) := by
        have hcast : (1 : ℤ) - -((n : ℤ) ^ 2) = ((n ^ 2 + 1 : ℕ) : ℤ) := by push_cast; ring
        rw [hcast, hq_eq, Nat.cast_mul, Nat.cast_ofNat] at h23
        exact h23
      have hpInt := Nat.prime_iff_prime_int.mp hp
      rcases hpInt.dvd_or_dvd h2q with h2 | hq
      · exfalso
        rcases (Nat.dvd_prime Nat.prime_two).mp (Int.ofNat_dvd.mp h2) with hp1 | hp2
        · exact hp.ne_one hp1
        · subst hp2; exact hnb₂_2 (hd.resolve_left fun h2b₁ ↦ by
            obtain ⟨z₁, z₂, z₃, hsol⟩ := hloc 2
            by_cases hz₁ : 1 < ‖z₁‖
            · exact hnb₂_2 ((homogSol_dvd_iff_of_one_lt_norm hsf₁ hsf₂ hsol hz₁).mp h2b₁)
            · push Not at hz₁
              obtain ⟨hz₂, hz₃⟩ := homogSol_norm_le_one_of_z₁ hsf₁ hsf₂
                (fun h ↦ hnb₂_2 h.2) hsol hz₁
              obtain ⟨_, _, _, _, hx2, _⟩ := homogSol_zmod_of_norm_le_one hz₁ hz₂ hz₃ hsol
              have hb20 : (b₁ : ZMod 2) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd b₁ 2).mpr h2b₁
              rw [hb20, zero_mul, zero_mul, zero_mul, sub_self, eq_comm, neg_eq_zero,
                sq_eq_zero_iff, ZMod.natCast_eq_zero_iff] at hx2
              exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr hx2))
      · exact (Nat.prime_dvd_prime_iff_eq hp hq_prime).mp (Int.ofNat_dvd.mp hq)
    · right; left
      have hn2 : (p : ℤ) ∣ (n : ℤ) ^ 2 := by
        have : -((n : ℤ) ^ 2) - 0 = -((n : ℤ) ^ 2) := by ring
        rw [this] at h31; exact dvd_neg.mp h31
      exact hp.dvd_of_dvd_pow (Int.ofNat_dvd.mp hn2)
  -- Step 1: `q ∤ b₁`
  have hnb₁_q : ¬ (q : ℤ) ∣ b₁ := by
    intro hqb₁
    obtain ⟨z₁, z₂, z₃, hsol⟩ := hloc q
    have hqn_ndvd : ¬ q ∣ n := fun hqn ↦
      hq_prime.not_dvd_one ((Nat.dvd_add_iff_right (dvd_pow hqn (by norm_num : 2 ≠ 0))).mpr
        ⟨2, by linarith⟩)
    by_cases hz₁ : 1 < ‖z₁‖
    · have hqb₂ : (q : ℤ) ∣ b₂ := (homogSol_dvd_iff_of_one_lt_norm hsf₁ hsf₂ hsol hz₁).mp hqb₁
      have hz₁0 : z₁ ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hz₁; linarith
      have hq1 : (1 : ℝ) < q := by exact_mod_cast hq_prime.one_lt
      have hz₁val : z₁.valuation < 0 := by
        rw [Padic.norm_eq_zpow_neg_valuation hz₁0, ← zpow_zero (q : ℝ),
          (zpow_right_strictMono₀ hq1).lt_iff_lt] at hz₁
        omega
      obtain ⟨_, h2⟩ := (splitCubicHomogSol_def _ _ _ _ _ _ _ _).mp hsol
      simp only [sub_zero] at h2
      have hterm1 : ‖(b₁ : ℚ_[q]) * z₁ ^ 2‖ = (q : ℝ) ^ (-2 * z₁.valuation - 1) := by
        rw [norm_mul, norm_pow, padic_norm_intCast_eq_inv_of_dvd hqb₁ hsf₁,
          Padic.norm_eq_zpow_neg_valuation hz₁0, ← zpow_neg_one, ← zpow_natCast, ← zpow_mul,
          ← zpow_add₀ (by positivity)]
        congr 1; push_cast; ring
      have hterm1_gt1 : 1 < ‖(b₁ : ℚ_[q]) * z₁ ^ 2‖ := by
        rw [hterm1, ← zpow_zero (q : ℝ), (zpow_right_strictMono₀ hq1).lt_iff_lt]; omega
      have hn_norm : ‖-(n : ℚ_[q]) ^ 2‖ = 1 := by
        rw [norm_neg, norm_pow,
          show (n : ℚ_[q]) = ((n : ℤ) : ℚ_[q]) by simp,
          padic_norm_intCast_eq_one_of_not_dvd (fun h ↦ hqn_ndvd (Int.ofNat_dvd.mp h)), one_pow]
      rcases eq_or_ne z₃ 0 with rfl | hz₃0
      · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
          sub_zero] at h2
        linarith [show ‖(b₁ : ℚ_[q]) * z₁ ^ 2‖ = 1 by rw [h2, hn_norm]]
      · have hterm2 : ‖(b₁ : ℚ_[q]) * (b₂ : ℚ_[q]) * z₃ ^ 2‖ =
            (q : ℝ) ^ (-2 * z₃.valuation - 2) := by
          rw [norm_mul, norm_mul, norm_pow, padic_norm_intCast_eq_inv_of_dvd hqb₁ hsf₁,
            padic_norm_intCast_eq_inv_of_dvd hqb₂ hsf₂, Padic.norm_eq_zpow_neg_valuation hz₃0,
            ← zpow_neg_one, ← zpow_natCast, ← zpow_mul, ← zpow_add₀ (by positivity),
            ← zpow_add₀ (by positivity)]
          congr 1; push_cast; ring
        have hne_norm : ‖(b₁ : ℚ_[q]) * z₁ ^ 2‖ ≠ ‖-((b₁ : ℚ_[q]) * (b₂ : ℚ_[q]) * z₃ ^ 2)‖ := by
          rw [norm_neg, hterm1, hterm2]
          intro heq
          have := (zpow_right_strictMono₀ hq1).injective heq
          omega
        have hmax := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hne_norm
        rw [← sub_eq_add_neg, h2, hn_norm] at hmax
        have hle1 : ‖(b₁ : ℚ_[q]) * z₁ ^ 2‖ ≤ 1 :=
          (le_max_left _ _).trans_eq hmax.symm
        linarith
    · push Not at hz₁
      have hq1 : (1 : ℝ) < q := by exact_mod_cast hq_prime.one_lt
      obtain ⟨h1, _⟩ := (splitCubicHomogSol_def _ _ _ _ _ _ _ _).mp hsol
      simp only [sub_zero] at h1
      have hb₁z₁ : ‖(b₁ : ℚ_[q]) * z₁ ^ 2‖ ≤ (q : ℝ)⁻¹ := by
        rw [norm_mul, norm_pow, padic_norm_intCast_eq_inv_of_dvd hqb₁ hsf₁]
        calc (q : ℝ)⁻¹ * ‖z₁‖ ^ 2 ≤ (q : ℝ)⁻¹ * 1 ^ 2 :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz₁ 2) (by positivity)
          _ = (q : ℝ)⁻¹ := by ring
      have hqb₂_ndvd : ¬ (q : ℤ) ∣ b₂ := by
        intro hqb₂
        have hb₂z₂_norm : ‖(b₂ : ℚ_[q]) * z₂ ^ 2‖ = 1 := by
          have heq : (b₂ : ℚ_[q]) * z₂ ^ 2 = (b₁ : ℚ_[q]) * z₁ ^ 2 + -1 := by linear_combination -h1
          have hne : ‖(b₁ : ℚ_[q]) * z₁ ^ 2‖ ≠ ‖(-1 : ℚ_[q])‖ := by
            rw [norm_neg, norm_one]; linarith [inv_lt_one_of_one_lt₀ hq1]
          have hmax := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hne
          rw [← heq] at hmax
          rw [hmax, norm_neg, norm_one, max_eq_right (hb₁z₁.trans (inv_lt_one_of_one_lt₀ hq1).le)]
        rcases eq_or_ne z₂ 0 with rfl | hz₂0
        · simp at hb₂z₂_norm
        · rw [norm_mul, norm_pow, padic_norm_intCast_eq_inv_of_dvd hqb₂ hsf₂,
            Padic.norm_eq_zpow_neg_valuation hz₂0, ← zpow_neg_one, ← zpow_natCast, ← zpow_mul,
            ← zpow_add₀ (by positivity), ← zpow_zero (q : ℝ)] at hb₂z₂_norm
          have := (zpow_right_strictMono₀ hq1).injective hb₂z₂_norm
          omega
      obtain ⟨hz₂, hz₃⟩ := homogSol_norm_le_one_of_z₁ hsf₁ hsf₂
        (fun h ↦ hqb₂_ndvd h.2) hsol hz₁
      obtain ⟨_, _, _, _, hx2, _⟩ := homogSol_zmod_of_norm_le_one hz₁ hz₂ hz₃ hsol
      have hbq0 : (b₁ : ZMod q) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd b₁ q).mpr hqb₁
      rw [hbq0, zero_mul, zero_mul, zero_mul, sub_self, eq_comm, neg_eq_zero, sq_eq_zero_iff,
        ZMod.natCast_eq_zero_iff] at hx2
      exact hqn_ndvd hx2
  -- Step 2: `2 ∤ b₁`
  have hnb₁_2 : ¬ (2 : ℤ) ∣ b₁ := by
    intro h2b₁
    obtain ⟨z₁, z₂, z₃, hsol⟩ := hloc 2
    by_cases hz₁ : 1 < ‖z₁‖
    · exact hnb₂_2 ((homogSol_dvd_iff_of_one_lt_norm hsf₁ hsf₂ hsol hz₁).mp h2b₁)
    · push Not at hz₁
      obtain ⟨hz₂, hz₃⟩ := homogSol_norm_le_one_of_z₁ hsf₁ hsf₂
        (fun h ↦ hnb₂_2 h.2) hsol hz₁
      obtain ⟨_, _, _, _, hx2, _⟩ := homogSol_zmod_of_norm_le_one hz₁ hz₂ hz₃ hsol
      have hb20 : (b₁ : ZMod 2) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd b₁ 2).mpr h2b₁
      rw [hb20, zero_mul, zero_mul, zero_mul, sub_self, eq_comm, neg_eq_zero, sq_eq_zero_iff,
        ZMod.natCast_eq_zero_iff] at hx2
      exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr hx2)
  -- Step 3: `p ∣ b₂ → p = q`, so `b₂ = 1 ∨ b₂ = q`
  have hb₂_prime_eq_q : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ b₂ → p = q := by
    intro p hp hpb₂
    have : Fact p.Prime := ⟨hp⟩
    rcases hsupp hp (Or.inr hpb₂) with hp2 | hpn | hpq
    · subst hp2; exact False.elim (hnb₂_2 hpb₂)
    · exfalso
      obtain ⟨z₁, z₂, z₃, hsol⟩ := hloc p
      have hnpb₁ : ¬ (p : ℤ) ∣ b₁ := fun hpb₁ ↦
        homogSol_not_both_dvd_of_dvd_n hpn hsf₁ hsf₂ hpb₁ hpb₂ hsol
      by_cases hz₁ : 1 < ‖z₁‖
      · exact hnpb₁ ((homogSol_dvd_iff_of_one_lt_norm hsf₁ hsf₂ hsol hz₁).mpr hpb₂)
      · push Not at hz₁
        obtain ⟨hz₂, hz₃⟩ := homogSol_norm_le_one_of_z₁ hsf₁ hsf₂
          (fun h ↦ hnpb₁ h.1) hsol hz₁
        obtain ⟨_, _, _, _, _, hx3⟩ := homogSol_zmod_of_norm_le_one hz₁ hz₂ hz₃ hsol
        have hbp0 : (b₂ : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd b₂ p).mpr hpb₂
        have hn0 : (n : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff n p).mpr hpn
        rw [hbp0, hn0, mul_zero, zero_mul, zero_mul, sub_self, zero_pow (by norm_num), zero_add]
          at hx3
        exact zero_ne_one hx3
    · exact hpq
  have hb₂_cases : b₂ = 1 ∨ b₂ = (q : ℤ) := by
    by_cases hqb₂ : (q : ℤ) ∣ b₂
    · right
      obtain ⟨k, rfl⟩ := hqb₂
      have hkpos : 0 < k := by nlinarith [Int.natCast_pos.mpr hq_prime.pos]
      have hksf : Squarefree k := fun d hd ↦ hsf₂ d (dvd_mul_of_dvd_right hd _)
      have hk1 : k = 1 := by
        by_contra hk1
        have hknat1 : k.natAbs ≠ 1 := by omega
        let r := k.natAbs.minFac
        have hr : r.Prime := Nat.minFac_prime hknat1
        have hrdvd : (r : ℤ) ∣ k := Int.ofNat_dvd_left.mpr (Nat.minFac_dvd k.natAbs)
        have hrq : r = q := hb₂_prime_eq_q r hr (dvd_mul_of_dvd_right hrdvd _)
        rw [hrq] at hrdvd
        exact (Nat.prime_iff_prime_int.mp hq_prime).not_isUnit
          (hsf₂ q (by obtain ⟨u, hu⟩ := hrdvd; exact ⟨u, by rw [hu]; ring⟩))
      rw [hk1, mul_one]
    · left
      by_contra hb₂1
      have hb₂nat1 : b₂.natAbs ≠ 1 := by omega
      let r := b₂.natAbs.minFac
      have hr : r.Prime := Nat.minFac_prime hb₂nat1
      have hrdvd : (r : ℤ) ∣ b₂ := Int.ofNat_dvd_left.mpr (Nat.minFac_dvd b₂.natAbs)
      exact hqb₂ ((hb₂_prime_eq_q r hr hrdvd) ▸ hrdvd)
  -- Step 4: `p ∣ b₁ → p ∣ n ∧ (p % 8 = 1 ∨ p % 8 = 5)` (part [a])
  have hpart_a : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ b₁ → p ∣ n ∧ (p % 8 = 1 ∨ p % 8 = 5) := by
    intro p hp hpb₁
    have : Fact p.Prime := ⟨hp⟩
    have hpn : p ∣ n := by
      rcases hsupp hp (Or.inl hpb₁) with hp2 | hpn | hpq
      · subst hp2; exact False.elim (hnb₁_2 hpb₁)
      · exact hpn
      · subst hpq; exact False.elim (hnb₁_q hpb₁)
    have hp2 : p ≠ 2 := by intro h2; subst h2; exact hnb₁_2 hpb₁
    refine ⟨hpn, ?_⟩
    obtain ⟨z₁, z₂, z₃, hsol⟩ := hloc p
    have hnpb₂ : ¬ (p : ℤ) ∣ b₂ := by
      intro hpb₂
      have hpq : p = q := hb₂_prime_eq_q p hp hpb₂
      exact hnb₁_q (hpq ▸ hpb₁)
    have hz₁le : ‖z₁‖ ≤ 1 := by
      by_contra hgt; push Not at hgt
      exact hnpb₂ ((homogSol_dvd_iff_of_one_lt_norm hsf₁ hsf₂ hsol hgt).mp hpb₁)
    obtain ⟨hz₂le, hz₃le⟩ := homogSol_norm_le_one_of_z₁ hsf₁ hsf₂
      (fun h ↦ hnpb₂ h.2) hsol hz₁le
    obtain ⟨_, x₂, _, hx1, _, _⟩ := homogSol_zmod_of_norm_le_one hz₁le hz₂le hz₃le hsol
    have hbp0 : (b₁ : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd b₁ p).mpr hpb₁
    rw [hbp0, zero_mul, zero_sub] at hx1
    rcases hb₂_cases with rfl | rfl
    · simp only [Int.cast_one, one_mul] at hx1
      have hneg1 : IsSquare (-1 : ZMod p) := ⟨x₂, by linear_combination hx1⟩
      have hp4 : p % 4 ≠ 3 := (ZMod.exists_sq_eq_neg_one_iff (p := p)).mp hneg1
      obtain ⟨k, rfl⟩ := hp.odd_of_ne_two hp2
      omega
    · push_cast at hx1
      have hnegq_sq : IsSquare (-(q : ZMod p)) := by
        refine ⟨x₂⁻¹, ?_⟩
        have hx20 : x₂ ≠ 0 := fun h0 ↦ by
          rw [h0, sq, mul_zero, mul_zero, neg_zero] at hx1; exact zero_ne_one hx1
        calc -(q : ZMod p) = (-(q : ZMod p) * x₂ ^ 2) * (x₂⁻¹) ^ 2 := by
              rw [sq, sq]; field_simp [hx20]
          _ = x₂⁻¹ * x₂⁻¹ := by
              rw [show -(q : ZMod p) * x₂ ^ 2 = 1 by linear_combination hx1, one_mul, sq]
      have hnegq_mod := (isSquare_q_zmod_iff hp2 hq_eq hpn).2.mp hnegq_sq
      have hq_sq : IsSquare (q : ZMod p) := by
        obtain ⟨_, h2_p⟩ := (splitCubicHomogSol_def _ _ _ _ _ _ _ _).mp hsol
        simp only [sub_zero] at h2_p
        push_cast at h2_p
        have hb₁0 : (b₁ : ℚ_[p]) ≠ 0 := Int.cast_ne_zero.mpr hb₁pos.ne'
        have hdiv : z₁ ^ 2 - (q : ℚ_[p]) * z₃ ^ 2 = -((n : ℚ_[p]) ^ 2 / (b₁ : ℚ_[p])) := by
          field_simp [hb₁0]; linear_combination h2_p
        have hnn : ‖(n : ℚ_[p])‖ = (p : ℝ)⁻¹ := by
          simpa using padic_norm_intCast_eq_inv_of_dvd (a := (n : ℤ))
            (Int.ofNat_dvd.mpr hpn) (Int.squarefree_natCast.mpr hsf)
        have hdiv_norm : ‖z₁ ^ 2 - (q : ℚ_[p]) * z₃ ^ 2‖ = (p : ℝ)⁻¹ := by
          rw [hdiv, norm_neg, norm_div, norm_pow, hnn,
            padic_norm_intCast_eq_inv_of_dvd hpb₁ hsf₁, sq]
          field_simp
        have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
        have hq_norm1 : ‖(q : ℚ_[p])‖ = 1 := by
          simpa using padic_norm_intCast_eq_one_of_not_dvd
            (show ¬ (p : ℤ) ∣ (q : ℤ) from fun h ↦ hnpb₂ (by simpa using h))
        have hnot_odd_pow : ∀ z : ℚ_[p], ‖z ^ 2‖ ≠ (p : ℝ)⁻¹ := by
          intro z hz
          rcases eq_or_ne z 0 with rfl | hz0
          · simp at hz; linarith
          · rw [norm_pow, Padic.norm_eq_zpow_neg_valuation hz0, ← zpow_natCast, ← zpow_mul,
              ← zpow_neg_one] at hz
            have := (zpow_right_strictMono₀ hp1).injective hz
            omega
        have hz₃0 : z₃ ≠ 0 := fun h0 ↦
          hnot_odd_pow z₁ (by simpa [h0] using hdiv_norm)
        have hz₃val : z₃.valuation = 0 := by
          have hz₃_nonneg : 0 ≤ z₃.valuation := by
            rw [Padic.norm_eq_zpow_neg_valuation hz₃0, ← zpow_zero (p : ℝ),
              (zpow_right_strictMono₀ hp1).le_iff_le] at hz₃le
            omega
          by_contra hne0
          have hq_z3_lt : ‖(q : ℚ_[p]) * z₃ ^ 2‖ < (p : ℝ)⁻¹ := by
            rw [norm_mul, hq_norm1, one_mul, norm_pow, Padic.norm_eq_zpow_neg_valuation hz₃0,
              ← zpow_natCast, ← zpow_mul, ← zpow_neg_one, (zpow_right_strictMono₀ hp1).lt_iff_lt]
            omega
          have hsum : (z₁ ^ 2 - (q : ℚ_[p]) * z₃ ^ 2) + (q : ℚ_[p]) * z₃ ^ 2 = z₁ ^ 2 := by ring
          have hz1_norm := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm
            (x := z₁ ^ 2 - (q : ℚ_[p]) * z₃ ^ 2) (y := (q : ℚ_[p]) * z₃ ^ 2)
            (by rw [hdiv_norm]; exact hq_z3_lt.ne')
          rw [hsum, hdiv_norm, max_eq_left hq_z3_lt.le] at hz1_norm
          exact hnot_odd_pow z₁ hz1_norm
        have hz₃_norm1 : ‖z₃‖ = 1 := by
          rw [Padic.norm_eq_zpow_neg_valuation hz₃0, hz₃val, neg_zero, zpow_zero]
        let w : ℚ_[p] := z₁ ^ 2 - (q : ℚ_[p]) * z₃ ^ 2
        have hwp_le : ‖w / (p : ℚ_[p])‖ ≤ 1 := by
          rw [norm_div, hdiv_norm, Padic.norm_p, div_self (by positivity)]
        let u₁ : ℤ_[p] := Padic.lift z₁ hz₁le
        let u₃ : ℤ_[p] := Padic.lift z₃ hz₃le
        let uw : ℤ_[p] := Padic.lift (w / (p : ℚ_[p])) hwp_le
        have hZ : u₁ ^ 2 - (q : ℤ_[p]) * u₃ ^ 2 = (p : ℤ_[p]) * uw := by
          apply PadicInt.ext
          push_cast
          simp only [u₁, u₃, uw]
          have hp0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
          calc z₁ ^ 2 - (q : ℚ_[p]) * z₃ ^ 2 = w := rfl
            _ = (p : ℚ_[p]) * (w / (p : ℚ_[p])) := (mul_div_cancel₀ w hp0).symm
        have hmod := congrArg PadicInt.toZMod hZ
        simp only [map_sub, map_mul, map_pow, map_natCast, CharP.cast_eq_zero, zero_mul] at hmod
        have hu₃_unit : IsUnit u₃ :=
          PadicInt.isUnit_iff.mpr ((PadicInt.norm_def (z := u₃)).trans hz₃_norm1)
        have hx₃0 : PadicInt.toZMod u₃ ≠ 0 := (hu₃_unit.map PadicInt.toZMod).ne_zero
        refine ⟨PadicInt.toZMod u₁ * (PadicInt.toZMod u₃)⁻¹, ?_⟩
        calc (q : ZMod p) = ((q : ZMod p) * (PadicInt.toZMod u₃) ^ 2) *
              ((PadicInt.toZMod u₃)⁻¹) ^ 2 := by
              rw [sq, sq]; field_simp [hx₃0]
          _ = (PadicInt.toZMod u₁) ^ 2 * ((PadicInt.toZMod u₃)⁻¹) ^ 2 := by
              rw [sub_eq_zero.mp hmod]
          _ = (PadicInt.toZMod u₁ * (PadicInt.toZMod u₃)⁻¹) *
              (PadicInt.toZMod u₁ * (PadicInt.toZMod u₃)⁻¹) := by ring
      have hq_mod := (isSquare_q_zmod_iff hp2 hq_eq hpn).1.mp hq_sq
      omega
  -- Step 5: part [b] (`p ∣ n`, `p % 8 = 5` → `b₂ ≠ q`)
  have hpart_b : (∃ p : ℕ, p.Prime ∧ p ∣ n ∧ p % 8 = 5) → b₂ ≠ (q : ℤ) := by
    rintro ⟨p, hp, hpn, hp5⟩ rfl
    have : Fact p.Prime := ⟨hp⟩
    have hp2 : p ≠ 2 := by omega
    have hnpq : ¬ (p : ℤ) ∣ (q : ℤ) := fun h ↦
      hq_prime.not_dvd_one ((Nat.dvd_add_iff_right
        (dvd_pow (((Nat.prime_dvd_prime_iff_eq hp hq_prime).mp (Int.ofNat_dvd.mp h)) ▸ hpn)
          (by norm_num : 2 ≠ 0))).mpr ⟨2, by linarith⟩)
    have hnb₁_p : ¬ (p : ℤ) ∣ b₁ := by
      intro hpb₁
      obtain ⟨z₁, z₂, z₃, hsol⟩ := hloc p
      have hz₁le : ‖z₁‖ ≤ 1 := by
        by_contra hgt; push Not at hgt
        exact hnpq ((homogSol_dvd_iff_of_one_lt_norm hsf₁ hsf₂ hsol hgt).mp hpb₁)
      obtain ⟨hz₂le, hz₃le⟩ := homogSol_norm_le_one_of_z₁ hsf₁ hsf₂
        (fun h ↦ hnpq h.2) hsol hz₁le
      obtain ⟨_, x₂, _, hx1, _, _⟩ := homogSol_zmod_of_norm_le_one hz₁le hz₂le hz₃le hsol
      have hbp0 : (b₁ : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd b₁ p).mpr hpb₁
      rw [hbp0, zero_mul, zero_sub] at hx1
      push_cast at hx1
      have hnegq : IsSquare (-(q : ZMod p)) := by
        refine ⟨x₂⁻¹, ?_⟩
        have hx20 : x₂ ≠ 0 := fun h0 ↦ by
          rw [h0, sq, mul_zero, mul_zero, neg_zero] at hx1; exact zero_ne_one hx1
        calc -(q : ZMod p) = (-(q : ZMod p) * x₂ ^ 2) * (x₂⁻¹) ^ 2 := by
              rw [sq, sq]; field_simp [hx20]
          _ = x₂⁻¹ * x₂⁻¹ := by
              rw [show -(q : ZMod p) * x₂ ^ 2 = 1 by linear_combination hx1, one_mul, sq]
      have := (isSquare_q_zmod_iff hp2 hq_eq hpn).2.mp hnegq
      omega
    obtain ⟨z₁, z₂, z₃, hsol⟩ := hloc p
    have hq_sq : IsSquare (q : ZMod p) := by
      by_cases hz₁ : 1 < ‖z₁‖
      · obtain ⟨y₁, y₂, y₃, _, hy₂0, hy₃0, hm1, hm2⟩ :=
          homogSol_zmod_of_one_lt_norm hsf₁ hsf₂ hnb₁_p hnpq hsol hz₁
        push_cast at hm1 hm2
        have hq0 : (q : ZMod p) ≠ 0 := by
          rw [Ne, ZMod.natCast_eq_zero_iff]; exact fun h ↦ hnpq (Int.ofNat_dvd.mpr h)
        have hb₁_eq : (b₁ : ZMod p) * y₃ ^ 2 = y₂ ^ 2 := by
          have hq_fac : (q : ZMod p) * ((b₁ : ZMod p) * y₃ ^ 2 - y₂ ^ 2) = 0 := by
            linear_combination hm1 - hm2
          exact sub_eq_zero.mp ((mul_eq_zero.mp hq_fac).resolve_left hq0)
        refine ⟨y₁ * y₃⁻¹, ?_⟩
        have hq_y2 : (q : ZMod p) * y₂ ^ 2 * y₃ ^ 2 = y₂ ^ 2 * y₁ ^ 2 := by
          calc (q : ZMod p) * y₂ ^ 2 * y₃ ^ 2 = ((q : ZMod p) * y₂ ^ 2) * y₃ ^ 2 := by ring
            _ = ((b₁ : ZMod p) * y₁ ^ 2) * y₃ ^ 2 := by rw [sub_eq_zero.mp hm1]
            _ = ((b₁ : ZMod p) * y₃ ^ 2) * y₁ ^ 2 := by ring
            _ = y₂ ^ 2 * y₁ ^ 2 := by rw [hb₁_eq]
        have hy₂_sq0 : y₂ ^ 2 ≠ 0 := pow_ne_zero 2 hy₂0
        have hy₃_sq0 : y₃ ^ 2 ≠ 0 := pow_ne_zero 2 hy₃0
        calc (q : ZMod p) = ((q : ZMod p) * y₂ ^ 2 * y₃ ^ 2) * (y₂ ^ 2)⁻¹ * (y₃ ^ 2)⁻¹ := by
              field_simp [hy₂_sq0, hy₃_sq0]
          _ = (y₂ ^ 2 * y₁ ^ 2) * (y₂ ^ 2)⁻¹ * (y₃ ^ 2)⁻¹ := by rw [hq_y2]
          _ = (y₁ * y₃⁻¹) * (y₁ * y₃⁻¹) := by
              rw [sq, sq, mul_inv]; field_simp [hy₂0, hy₃0]
      · push Not at hz₁
        obtain ⟨hz₂le, hz₃le⟩ := homogSol_norm_le_one_of_z₁ hsf₁ hsf₂
          (fun h ↦ hnb₁_p h.1) hsol hz₁
        obtain ⟨x₁, x₂, x₃, hx1, hx2, _⟩ := homogSol_zmod_of_norm_le_one hz₁ hz₂le hz₃le hsol
        have hn0 : (n : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff n p).mpr hpn
        have hb10 : (b₁ : ZMod p) ≠ 0 := by
          rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]; exact hnb₁_p
        push_cast at hx1 hx2
        rw [hn0, zero_pow (by norm_num), neg_zero] at hx2
        have heq : (b₁ : ZMod p) * (x₁ ^ 2 - (q : ZMod p) * x₃ ^ 2) = 0 := by
          linear_combination hx2
        have hsub0 : x₁ ^ 2 - (q : ZMod p) * x₃ ^ 2 = 0 :=
          (mul_eq_zero.mp heq).resolve_left hb10
        have hx30 : x₃ ≠ 0 := by
          intro h0
          rw [h0] at hsub0
          simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
            sub_zero, sq_eq_zero_iff] at hsub0
          rw [hsub0, sq, mul_zero, mul_zero, zero_sub] at hx1
          have hnegq : IsSquare (-(q : ZMod p)) := by
            have hx20 : x₂ ≠ 0 := fun h2 ↦ by
              rw [h2, sq, mul_zero, mul_zero, neg_zero] at hx1; exact zero_ne_one hx1
            refine ⟨x₂⁻¹, ?_⟩
            calc -(q : ZMod p) = (-(q : ZMod p) * x₂ ^ 2) * (x₂⁻¹) ^ 2 := by
                  rw [sq, sq]; field_simp [hx20]
              _ = x₂⁻¹ * x₂⁻¹ := by
                  rw [show -(q : ZMod p) * x₂ ^ 2 = 1 by linear_combination hx1, one_mul, sq]
          have := (isSquare_q_zmod_iff hp2 hq_eq hpn).2.mp hnegq
          omega
        refine ⟨x₁ * x₃⁻¹, ?_⟩
        calc (q : ZMod p) = ((q : ZMod p) * x₃ ^ 2) * (x₃⁻¹) ^ 2 := by
              rw [sq, sq]; field_simp [hx30]
          _ = x₁ ^ 2 * (x₃⁻¹) ^ 2 := by rw [sub_eq_zero.mp hsub0]
          _ = (x₁ * x₃⁻¹) * (x₁ * x₃⁻¹) := by ring
    have := (isSquare_q_zmod_iff hp2 hq_eq hpn).1.mp hq_sq
    omega
  -- Step 6: part [c] (`Even (intPrimeModEightCount 5 b₁)`)
  have hpart_c : Even (intPrimeModEightCount 5 b₁) := by
    obtain ⟨z₁, z₂, z₃, hsol⟩ := hloc q
    have hqn_ndvd : ¬ q ∣ n := fun hqn ↦
      hq_prime.not_dvd_one ((Nat.dvd_add_iff_right (dvd_pow hqn (by norm_num : 2 ≠ 0))).mpr
        ⟨2, by linarith⟩)
    have hn0 : (n : ZMod q) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]; exact hqn_ndvd
    have hb₁_sq : IsSquare (b₁ : ZMod q) := by
      by_cases hgt : 1 < ‖z₁‖
      · have hb₂_eq1 : b₂ = 1 := hb₂_cases.resolve_right fun hq_eq2 ↦
          hnb₁_q ((homogSol_dvd_iff_of_one_lt_norm hsf₁ hsf₂ hsol hgt).mpr
            (hq_eq2 ▸ dvd_refl _))
        subst hb₂_eq1
        obtain ⟨y₁, y₂, y₃, _, _, hy₃0, hm1, hm2⟩ :=
          homogSol_zmod_of_one_lt_norm hsf₁ hsf₂ hnb₁_q
            (fun h ↦ hq_prime.not_dvd_one (Int.ofNat_dvd.mp h)) hsol hgt
        simp only [Int.cast_one, mul_one, one_mul] at hm1 hm2
        have hb10 : (b₁ : ZMod q) ≠ 0 := by
          rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]; exact hnb₁_q
        have hy1_eq : y₁ ^ 2 = y₃ ^ 2 := by
          have hfac : (b₁ : ZMod q) * (y₁ ^ 2 - y₃ ^ 2) = 0 := by linear_combination hm2
          exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hb10)
        refine ⟨y₂ * y₃⁻¹, ?_⟩
        have hb1_y2 : (b₁ : ZMod q) * y₃ ^ 2 = y₂ ^ 2 := by
          rw [← hy1_eq]; exact sub_eq_zero.mp hm1
        calc (b₁ : ZMod q) = ((b₁ : ZMod q) * y₃ ^ 2) * (y₃ ^ 2)⁻¹ := by
              field_simp [hy₃0]
          _ = y₂ ^ 2 * (y₃ ^ 2)⁻¹ := by rw [hb1_y2]
          _ = (y₂ * y₃⁻¹) * (y₂ * y₃⁻¹) := by
              rw [sq, sq, mul_inv]; field_simp [hy₃0]
      · push Not at hgt
        obtain ⟨hz₂le, hz₃le⟩ := homogSol_norm_le_one_of_z₁ hsf₁ hsf₂
          (fun h ↦ hnb₁_q h.1) hsol hgt
        obtain ⟨x₁, x₂, x₃, hx1, hx2, _⟩ := homogSol_zmod_of_norm_le_one hgt hz₂le hz₃le hsol
        rcases hb₂_cases with rfl | rfl
        · simp only [Int.cast_one, mul_one, one_mul] at hx1 hx2
          have hq0 : ((n ^ 2 + 1 : ℕ) : ZMod q) = 0 := by
            rw [hq_eq, Nat.cast_mul, ZMod.natCast_self, mul_zero]
          push_cast at hq0
          have hb₁x3 : (b₁ : ZMod q) * x₃ ^ 2 = x₂ ^ 2 := by
            linear_combination hx1 - hx2 + hq0
          by_cases hx30 : x₃ = 0
          · rw [hx30] at hx2
            have hx2' : (b₁ : ZMod q) * x₁ ^ 2 = -(n : ZMod q) ^ 2 := by linear_combination hx2
            have hx10 : x₁ ≠ 0 := by
              intro h0
              rw [h0, sq, mul_zero, mul_zero, eq_comm, neg_eq_zero, sq_eq_zero_iff] at hx2'
              exact hn0 hx2'
            have hq4 : q % 4 ≠ 3 := by
              have := odd_sq_add_one_eq_two_mul_mod_four hodd hq_eq; omega
            obtain ⟨i, hi⟩ := (ZMod.exists_sq_eq_neg_one_iff (p := q)).mpr hq4
            refine ⟨(n : ZMod q) * i * x₁⁻¹, ?_⟩
            calc (b₁ : ZMod q) = ((b₁ : ZMod q) * x₁ ^ 2) * (x₁⁻¹) ^ 2 := by
                  rw [sq, sq]; field_simp [hx10]
              _ = -(n : ZMod q) ^ 2 * (x₁⁻¹) ^ 2 := by rw [hx2']
              _ = (n : ZMod q) ^ 2 * (i * i) * (x₁⁻¹) ^ 2 := by rw [← hi]; ring
              _ = ((n : ZMod q) * i * x₁⁻¹) * ((n : ZMod q) * i * x₁⁻¹) := by ring
          · refine ⟨x₂ * x₃⁻¹, ?_⟩
            calc (b₁ : ZMod q) = ((b₁ : ZMod q) * x₃ ^ 2) * (x₃⁻¹) ^ 2 := by
                  rw [sq, sq]; field_simp [hx30]
              _ = x₂ ^ 2 * (x₃⁻¹) ^ 2 := by rw [hb₁x3]
              _ = (x₂ * x₃⁻¹) * (x₂ * x₃⁻¹) := by ring
        · simp only [Int.cast_natCast, ZMod.natCast_self, mul_zero, zero_mul, sub_zero] at hx1 hx2
          have hq4 : q % 4 ≠ 3 := by
            have := odd_sq_add_one_eq_two_mul_mod_four hodd hq_eq; omega
          obtain ⟨i, hi⟩ := (ZMod.exists_sq_eq_neg_one_iff (p := q)).mpr hq4
          have hx10 : x₁ ≠ 0 := fun h0 ↦ by
            rw [h0, sq, mul_zero, mul_zero] at hx1; exact zero_ne_one hx1
          refine ⟨(n : ZMod q) * i * x₁⁻¹, ?_⟩
          calc (b₁ : ZMod q) = ((b₁ : ZMod q) * x₁ ^ 2) * (x₁⁻¹) ^ 2 := by
                rw [sq, sq]; field_simp [hx10]
            _ = -(n : ZMod q) ^ 2 * (x₁⁻¹) ^ 2 := by rw [hx2]
            _ = (n : ZMod q) ^ 2 * (i * i) * (x₁⁻¹) ^ 2 := by rw [← hi]; ring
            _ = ((n : ZMod q) * i * x₁⁻¹) * ((n : ZMod q) * i * x₁⁻¹) := by ring
    exact (isSquare_zmod_q_iff_even_five_count hodd hq_eq hb₁pos hsf₁ hpart_a).mp hb₁_sq
  exact ⟨hpart_a, hb₂_cases, hpart_b, hpart_c⟩

/-- **Lemma 2.2`[b]` corollary (, lines 173–175)**: for squarefree odd $n$ ($n \ne 0$)
with $n^2 + 1 = 2q$ ($q$ prime), if $n$ has a prime divisor $p \equiv 5 \pmod 8$, then the pair
`(1, q)` does not belong to `heronianSelmerGroup n hn`. -/
theorem one_q_notMem_selmerGroup₂ {n q p : ℕ} (hn : n ≠ 0) (hsf : Squarefree n)
    (hodd : Odd n) (hq_prime : q.Prime) (hq_eq : n ^ 2 + 1 = 2 * q)
    (hp : p.Prime) (hpn : p ∣ n) (hp_mod8 : p % 8 = 5) :
    heronianPair n hn one_ne_zero (Nat.cast_ne_zero.mpr hq_prime.ne_zero) ∉
      heronianSelmerGroup n hn := by
  intro hm
  have hnorm : IsNormalizedPair n 1 (q : ℤ) := by
    refine ⟨zero_lt_one, Int.natCast_pos.mpr hq_prime.pos, squarefree_one,
      Int.squarefree_natCast.mpr hq_prime.squarefree, ?_, ?_⟩
    · intro _ h2q
      have hq4 := odd_sq_add_one_eq_two_mul_mod_four hodd hq_eq
      have h2q' : 2 ∣ q := Int.ofNat_dvd.mp h2q
      omega
    · intro heven
      exact absurd heven (Nat.not_even_iff_odd.mpr hodd)
  have hpair_eq : heronianPair n hn (Int.cast_ne_zero.mpr hnorm.1.ne')
      (Int.cast_ne_zero.mpr hnorm.2.1.ne') =
      heronianPair n hn one_ne_zero (Nat.cast_ne_zero.mpr hq_prime.ne_zero) := by
    simp only [heronianPair_def, Int.cast_one, Int.cast_natCast]
  exact (selmer_odd_bounds hn hsf hodd hq_prime hq_eq hnorm (hpair_eq ▸ hm)).2.2.1
    ⟨p, hp, hpn, hp_mod8⟩ rfl

/-! ### Lemma 2.3: bounds for even $n$ -/

/-- **Lemma 2.3 (, lines 185–193)**: for squarefree even $n$ ($n \ne 0$) with
$n^2 + 1 = q$ ($q$ prime), any normalized squarefree pair `(b₁, b₂)` in
`heronianSelmerGroup n hn` satisfies `b₂ = 1` and every prime factor `p` of `b₁` divides `n`,
satisfies `p ≡ 1, 5 (mod 8)`, and differs from `q`. -/
theorem selmer_even_bounds {n q : ℕ} (hn : n ≠ 0) (hsf : Squarefree n) (heven : Even n)
    (hq_prime : q.Prime) (hq_eq : n ^ 2 + 1 = q)
    {b₁ b₂ : ℤ} (hnorm : IsNormalizedPair n b₁ b₂)
    (hm : heronianPair n hn (Int.cast_ne_zero.mpr hnorm.1.ne')
        (Int.cast_ne_zero.mpr hnorm.2.1.ne') ∈ heronianSelmerGroup n hn) :
    b₂ = 1 ∧ ∀ p : ℕ, p.Prime → (p : ℤ) ∣ b₁ → p ∣ n ∧ (p % 8 = 1 ∨ p % 8 = 5) ∧ p ≠ q := by
  have hne0 : (0 : ℤ) ≠ -((n : ℤ) ^ 2) := by
    have := sq_pos_of_ne_zero (Int.natCast_ne_zero.mpr hn); linarith
  have hne1 : (1 : ℤ) ≠ -((n : ℤ) ^ 2) := by
    have := sq_pos_of_ne_zero (Int.natCast_ne_zero.mpr hn); linarith
  let _ : (splitCubic (0 : ℚ) 1 (-(n : ℚ) ^ 2)).toAffine.IsElliptic :=
    isElliptic_heronianCurve hn
  let W := (splitCubic (0 : ℚ) 1 (-(n : ℚ) ^ 2)).toAffine
  have hm' : heronianPair n hn (Int.cast_ne_zero.mpr hnorm.1.ne')
      (Int.cast_ne_zero.mpr hnorm.2.1.ne') ∈
      W.selmerGroup₂ (𝓞 ℚ) (fun w : InfinitePlace ℚ ↦ w.Completion) := by
    rwa [heronianSelmerGroup_def] at hm
  obtain ⟨hb₁pos, hb₂pos, hsf₁, hsf₂, _, heven_b₂⟩ := hnorm
  have hnb₂_q : ¬ (q : ℤ) ∣ b₂ := heven_b₂ heven q hq_prime hq_eq
  have : Fact q.Prime := ⟨hq_prime⟩
  have hloc (p : ℕ) [Fact p.Prime] :
      ∃ z₁ z₂ z₃ : ℚ_[p], SplitCubicHomogSol (0 : ℚ_[p]) 1 (-(n : ℚ_[p]) ^ 2) b₁ b₂ z₁ z₂ z₃ := by
    let v : HeightOneSpectrum (𝓞 ℚ) := Rat.HeightOneSpectrum.primesEquiv.symm ⟨p, Fact.out⟩
    have hv_gen : Rat.HeightOneSpectrum.natGenerator v = p :=
      congrArg Subtype.val (Rat.HeightOneSpectrum.primesEquiv.apply_symm_apply ⟨p, Fact.out⟩)
    have hvLoc := ((W.mem_selmerGroup₂_iff (𝓞 ℚ)
      (fun w : InfinitePlace ℚ ↦ w.Completion)).mp hm').2.1 v
    rw [heronianPair_def] at hvLoc
    have hpadic := (mem_localCondition_adicCompletion_iff_padic
      (0 : ℚ) 1 (-(n : ℚ) ^ 2)
      (by norm_num)
      (by have : (0 : ℚ) < (n : ℚ) ^ 2 := (by positivity); linarith)
      (by have : (0 : ℚ) < (n : ℚ) ^ 2 := (by positivity); linarith)
      (Int.cast_ne_zero.mpr hb₁pos.ne') (Int.cast_ne_zero.mpr hb₂pos.ne') v hv_gen).mp hvLoc
    simpa using hpadic
  have hsupp {p : ℕ} (hp : p.Prime) (hd : (p : ℤ) ∣ b₁ ∨ (p : ℤ) ∣ b₂) :
      p = 2 ∨ p ∣ n ∨ p = q := by
    have hdvd := dvd_of_mem_selmerGroup₂_splitCubic
      (fun w : InfinitePlace ℚ ↦ w.Completion)
      (e₁ := (0 : ℤ)) (e₂ := (1 : ℤ)) (e₃ := -((n : ℤ) ^ 2))
      (by norm_num) hne0 hne1
      hsf₁ hsf₂ (by rw [heronianPair_def] at hm'; convert hm'; norm_cast) hp hd
    rcases hdvd with hp2 | h12 | h23 | h31
    · exact Or.inl hp2
    · exfalso; norm_num at h12; exact hp.not_dvd_one (Int.ofNat_dvd.mp h12)
    · right; right
      have hq : (p : ℤ) ∣ (q : ℤ) := by
        have hcast : (1 : ℤ) - -((n : ℤ) ^ 2) = ((n ^ 2 + 1 : ℕ) : ℤ) := by push_cast; ring
        rw [hcast, hq_eq] at h23; exact h23
      exact (Nat.prime_dvd_prime_iff_eq hp hq_prime).mp (Int.ofNat_dvd.mp hq)
    · right; left
      have hn2 : (p : ℤ) ∣ (n : ℤ) ^ 2 := by
        have : -((n : ℤ) ^ 2) - 0 = -((n : ℤ) ^ 2) := by ring
        rw [this] at h31; exact dvd_neg.mp h31
      exact hp.dvd_of_dvd_pow (Int.ofNat_dvd.mp hn2)
  have hq_mod8 : q % 8 = 5 := by
    obtain ⟨m, rfl⟩ := heven
    have hm_odd : Odd m := by
      rw [Nat.odd_iff]
      by_contra h2
      have h2m : 2 ∣ m := Nat.dvd_of_mod_eq_zero (by omega)
      obtain ⟨k, rfl⟩ := h2m
      exact Nat.prime_two.not_isUnit (hsf 2 ⟨k, by ring⟩)
    obtain ⟨k, rfl⟩ := hm_odd
    have hcalc : ((2 * k + 1) + (2 * k + 1)) ^ 2 + 1 =
        8 * (2 * k ^ 2 + 2 * k) + 5 := by ring
    omega
  -- Step 1: `q ∤ b₁`
  have hnb₁_q : ¬ (q : ℤ) ∣ b₁ := by
    intro hqb₁
    obtain ⟨z₁, z₂, z₃, hsol⟩ := hloc q
    have hqn_ndvd : ¬ q ∣ n := fun hqn ↦
      hq_prime.not_dvd_one ((Nat.dvd_add_iff_right (dvd_pow hqn (by norm_num : 2 ≠ 0))).mpr
        ⟨1, by omega⟩)
    by_cases hz₁ : 1 < ‖z₁‖
    · exact hnb₂_q ((homogSol_dvd_iff_of_one_lt_norm hsf₁ hsf₂ hsol hz₁).mp hqb₁)
    · push Not at hz₁
      obtain ⟨hz₂, hz₃⟩ := homogSol_norm_le_one_of_z₁ hsf₁ hsf₂
        (fun h ↦ hnb₂_q h.2) hsol hz₁
      obtain ⟨_, _, _, _, hx2, _⟩ := homogSol_zmod_of_norm_le_one hz₁ hz₂ hz₃ hsol
      have hbq0 : (b₁ : ZMod q) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd b₁ q).mpr hqb₁
      rw [hbq0, zero_mul, zero_mul, zero_mul, sub_self, eq_comm, neg_eq_zero, sq_eq_zero_iff,
        ZMod.natCast_eq_zero_iff] at hx2
      exact hqn_ndvd hx2
  -- Step 2: `2 ∤ b₂`
  have hnb₂_2 : ¬ (2 : ℤ) ∣ b₂ := by
    intro h2b₂
    obtain ⟨z₁, z₂, z₃, hsol⟩ := hloc 2
    by_cases hz₁ : 1 < ‖z₁‖
    · exact homogSol_not_both_dvd_of_dvd_n (even_iff_two_dvd.mp heven) hsf₁ hsf₂
        ((homogSol_dvd_iff_of_one_lt_norm hsf₁ hsf₂ hsol hz₁).mpr (by exact_mod_cast h2b₂))
        (by exact_mod_cast h2b₂) hsol
    · push Not at hz₁
      have hnb₁_2' : ¬ (2 : ℤ) ∣ b₁ := fun h2b₁ ↦
        homogSol_not_both_dvd_of_dvd_n (even_iff_two_dvd.mp heven) hsf₁ hsf₂ h2b₁ h2b₂ hsol
      obtain ⟨hz₂, hz₃⟩ := homogSol_norm_le_one_of_z₁ hsf₁ hsf₂
        (fun h ↦ hnb₁_2' h.1) hsol hz₁
      obtain ⟨_, _, _, _, _, hx3⟩ := homogSol_zmod_of_norm_le_one hz₁ hz₂ hz₃ hsol
      have hb20 : (b₂ : ZMod 2) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd b₂ 2).mpr h2b₂
      have hn0 : (n : ZMod 2) = 0 := (ZMod.natCast_eq_zero_iff n 2).mpr (even_iff_two_dvd.mp heven)
      rw [hb20, hn0, mul_zero, zero_mul, zero_mul, sub_self, zero_pow (by norm_num), zero_add]
        at hx3
      exact zero_ne_one hx3
  -- Step 3: `b₂ = 1`
  have hb₂_eq_one : b₂ = 1 := by
    by_contra hb₂1
    have hb₂nat1 : b₂.natAbs ≠ 1 := by omega
    let p := b₂.natAbs.minFac
    have hp : p.Prime := Nat.minFac_prime hb₂nat1
    have : Fact p.Prime := ⟨hp⟩
    have hpb₂ : (p : ℤ) ∣ b₂ := Int.ofNat_dvd_left.mpr (Nat.minFac_dvd b₂.natAbs)
    rcases hsupp hp (Or.inr hpb₂) with hp2 | hpn | hpq
    · rw [hp2] at hpb₂; exact hnb₂_2 hpb₂
    · obtain ⟨z₁, z₂, z₃, hsol⟩ := hloc p
      have hnpb₁ : ¬ (p : ℤ) ∣ b₁ := fun hpb₁ ↦
        homogSol_not_both_dvd_of_dvd_n hpn hsf₁ hsf₂ hpb₁ hpb₂ hsol
      have hz₁le : ‖z₁‖ ≤ 1 := by
        by_contra hgt; push Not at hgt
        exact hnpb₁ ((homogSol_dvd_iff_of_one_lt_norm hsf₁ hsf₂ hsol hgt).mpr hpb₂)
      obtain ⟨hz₂le, hz₃le⟩ := homogSol_norm_le_one_of_z₁ hsf₁ hsf₂
        (fun h ↦ hnpb₁ h.1) hsol hz₁le
      obtain ⟨_, _, _, _, _, hx3⟩ := homogSol_zmod_of_norm_le_one hz₁le hz₂le hz₃le hsol
      have hbp0 : (b₂ : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd b₂ p).mpr hpb₂
      have hn0 : (n : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff n p).mpr hpn
      rw [hbp0, hn0, mul_zero, zero_mul, zero_mul, sub_self, zero_pow (by norm_num), zero_add]
        at hx3
      exact zero_ne_one hx3
    · rw [hpq] at hpb₂; exact hnb₂_q hpb₂
  -- Step 4: for any odd prime `p ∣ b₁`, `p ∣ n`, `p ≡ 1, 5 (mod 8)`, and `p ≠ q`
  have hodd_prime_b₁ : ∀ p : ℕ, p.Prime → p ≠ 2 → (p : ℤ) ∣ b₁ →
      p ∣ n ∧ (p % 8 = 1 ∨ p % 8 = 5) ∧ p ≠ q := by
    intro p hp hp2 hpb₁
    have : Fact p.Prime := ⟨hp⟩
    have hpq : p ≠ q := fun hq ↦ hnb₁_q (hq ▸ hpb₁)
    have hpn : p ∣ n := (hsupp hp (Or.inl hpb₁)).resolve_left hp2 |>.resolve_right hpq
    obtain ⟨z₁, z₂, z₃, hsol⟩ := hloc p
    have hz₁le : ‖z₁‖ ≤ 1 := by
      by_contra hgt; push Not at hgt
      have hpb₂ : (p : ℤ) ∣ b₂ := (homogSol_dvd_iff_of_one_lt_norm hsf₁ hsf₂ hsol hgt).mp hpb₁
      rw [hb₂_eq_one] at hpb₂
      exact hp.not_dvd_one (Int.ofNat_dvd.mp hpb₂)
    obtain ⟨hz₂le, hz₃le⟩ := homogSol_norm_le_one_of_z₁ hsf₁ hsf₂
      (fun h ↦ by rw [hb₂_eq_one] at h; exact hp.not_dvd_one (Int.ofNat_dvd.mp h.2)) hsol hz₁le
    obtain ⟨_, x₂, _, hx1, _, _⟩ := homogSol_zmod_of_norm_le_one hz₁le hz₂le hz₃le hsol
    rw [hb₂_eq_one] at hx1
    have hbp0 : (b₁ : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd b₁ p).mpr hpb₁
    rw [hbp0, zero_mul, Int.cast_one, one_mul, zero_sub] at hx1
    have hneg1 : IsSquare (-1 : ZMod p) := ⟨x₂, by rw [← hx1, neg_neg, sq]⟩
    have hp4 : p % 4 ≠ 3 := ZMod.exists_sq_eq_neg_one_iff.mp hneg1
    have hp_odd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
    exact ⟨hpn, by omega, hpq⟩
  -- Step 5: `2 ∤ b₁` (via `q`-adic solvability and `(2 / q) = -1` for `q ≡ 5 (mod 8)`)
  have hnb₁_2 : ¬ (2 : ℤ) ∣ b₁ := by
    intro h2b₁
    obtain ⟨z₁, z₂, z₃, hsol⟩ := hloc q
    have hb₁_sq : IsSquare (b₁ : ZMod q) := by
      by_cases hz₁ : 1 < ‖z₁‖
      · have hq1 : (1 : ℝ) < q := by exact_mod_cast hq_prime.one_lt
        have hz₁0 : z₁ ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hz₁; linarith
        have hz₁neg : z₁.valuation < 0 := by
          rw [Padic.norm_eq_zpow_neg_valuation hz₁0, ← zpow_zero (q : ℝ),
            (zpow_right_strictMono₀ hq1).lt_iff_lt] at hz₁
          omega
        obtain ⟨hz₂0, hz₂val⟩ := homogSol_padic_val_z₁_eq_z₂ hsf₁ hsf₂ hsol hz₁0 hz₁neg
        obtain ⟨h1, h2⟩ := (splitCubicHomogSol_def _ _ _ _ _ _ _ _).mp hsol
        simp only [sub_zero] at h1 h2
        have hqn_ndvd : ¬ q ∣ n := fun hqn ↦
          hq_prime.not_dvd_one ((Nat.dvd_add_iff_right (dvd_pow hqn (by norm_num : 2 ≠ 0))).mpr
            ⟨1, by omega⟩)
        have hb₁n : ‖(b₁ : ℚ_[q])‖ = 1 := padic_norm_intCast_eq_one_of_not_dvd hnb₁_q
        have hb₂n : ‖(b₂ : ℚ_[q])‖ = 1 := padic_norm_intCast_eq_one_of_not_dvd hnb₂_q
        have hnn1 : ‖(n : ℚ_[q])‖ = 1 := by
          simpa only [Int.cast_natCast] using
            padic_norm_intCast_eq_one_of_not_dvd (a := (n : ℤ)) (Int.ofNat_dvd.not.mpr hqn_ndvd)
        have hnn : ‖-(n : ℚ_[q]) ^ 2‖ = 1 := by rw [norm_neg, norm_pow, hnn1, one_pow]
        have hb₁z₁ : ‖(b₁ : ℚ_[q]) * z₁ ^ 2‖ = (q : ℝ) ^ (-2 * z₁.valuation) := by
          rw [norm_mul, norm_pow, hb₁n, one_mul, Padic.norm_eq_zpow_neg_valuation hz₁0,
            ← zpow_natCast, ← zpow_mul]; congr 1; push_cast; ring
        have hb₁z₁_gt1 : 1 < ‖(b₁ : ℚ_[q]) * z₁ ^ 2‖ := by
          rw [hb₁z₁, ← zpow_zero (q : ℝ), (zpow_right_strictMono₀ hq1).lt_iff_lt]; omega
        have hz₃0 : z₃ ≠ 0 := by
          rintro rfl
          simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
            sub_zero] at h2
          linarith [h2 ▸ hb₁z₁_gt1, hnn]
        have hne_norm : ‖(b₁ : ℚ_[q]) * z₁ ^ 2‖ ≠ ‖-(n : ℚ_[q]) ^ 2‖ := by linarith
        have hprod_norm : ‖(b₁ : ℚ_[q]) * (b₂ : ℚ_[q]) * z₃ ^ 2‖ =
            ‖(b₁ : ℚ_[q]) * z₁ ^ 2‖ := by
          have heq : (b₁ : ℚ_[q]) * (b₂ : ℚ_[q]) * z₃ ^ 2 =
              (b₁ : ℚ_[q]) * z₁ ^ 2 + (n : ℚ_[q]) ^ 2 := by linear_combination -h2
          have hne' : ‖(b₁ : ℚ_[q]) * z₁ ^ 2‖ ≠ ‖(n : ℚ_[q]) ^ 2‖ := by
            simpa only [norm_neg] using hne_norm
          rw [heq, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hne',
            max_eq_left (by linarith [show ‖(n : ℚ_[q]) ^ 2‖ = 1 by simpa using hnn])]
        have hz₃val : z₃.valuation = z₁.valuation := by
          rw [norm_mul, norm_mul, norm_pow, hb₁n, hb₂n, one_mul, one_mul,
            Padic.norm_eq_zpow_neg_valuation hz₃0, ← zpow_natCast, ← zpow_mul, hb₁z₁] at hprod_norm
          have := (zpow_right_strictMono₀ hq1).injective hprod_norm
          omega
        have hu_norm : ‖z₂ / z₃‖ = 1 := by
          rw [norm_div, Padic.norm_eq_zpow_neg_valuation hz₂0,
            Padic.norm_eq_zpow_neg_valuation hz₃0, hz₂val, hz₃val, div_self (by positivity)]
        let u : ℤ_[q] := Padic.lift (z₂ / z₃) hu_norm.le
        have hsub : ((b₁ : ℚ_[q]) * (b₂ : ℚ_[q])) * z₃ ^ 2 - (b₂ : ℚ_[q]) * z₂ ^ 2 =
            ((n ^ 2 + 1 : ℕ) : ℚ_[q]) := by
          push_cast; linear_combination h1 - h2
        rw [hq_eq] at hsub
        have hb₂0 : (b₂ : ℚ_[q]) ≠ 0 := Int.cast_ne_zero.mpr hb₂pos.ne'
        have hz₃sq0 : z₃ ^ 2 ≠ 0 := pow_ne_zero 2 hz₃0
        have hdiff_q : (b₁ : ℚ_[q]) - (z₂ / z₃) ^ 2 =
            (q : ℚ_[q]) * ((b₂ : ℚ_[q]) * z₃ ^ 2)⁻¹ := by
          calc (b₁ : ℚ_[q]) - (z₂ / z₃) ^ 2 =
                (((b₁ : ℚ_[q]) * (b₂ : ℚ_[q])) * z₃ ^ 2 - (b₂ : ℚ_[q]) * z₂ ^ 2) *
                  ((b₂ : ℚ_[q]) * z₃ ^ 2)⁻¹ := by field_simp [hb₂0, hz₃sq0]
            _ = (q : ℚ_[q]) * ((b₂ : ℚ_[q]) * z₃ ^ 2)⁻¹ := by rw [hsub]
        have hdiff_lt : ‖(b₁ : ℚ_[q]) - (z₂ / z₃) ^ 2‖ < 1 := by
          rw [hdiff_q, norm_mul, norm_inv, norm_mul, norm_pow, hb₂n, one_mul,
            Padic.norm_p, Padic.norm_eq_zpow_neg_valuation hz₃0, ← zpow_natCast, ← zpow_mul,
            ← zpow_neg_one, ← zpow_neg, ← zpow_add₀ (by positivity), ← zpow_zero (q : ℝ),
            (zpow_right_strictMono₀ hq1).lt_iff_lt]
          omega
        have hnot_unit : ¬ IsUnit ((b₁ : ℤ_[q]) - u ^ 2) := by
          rw [PadicInt.isUnit_iff, PadicInt.norm_def]; push_cast; exact hdiff_lt.ne
        have hmod0 : PadicInt.toZMod ((b₁ : ℤ_[q]) - u ^ 2) = 0 := by
          rw [← RingHom.mem_ker, PadicInt.ker_toZMod]
          exact not_not.mp (IsLocalRing.notMem_maximalIdeal.not.mpr hnot_unit)
        rw [map_sub, map_intCast, map_pow, sub_eq_zero] at hmod0
        exact ⟨PadicInt.toZMod u, by simpa [sq] using hmod0⟩
      · push Not at hz₁
        obtain ⟨hz₂le, hz₃le⟩ := homogSol_norm_le_one_of_z₁ hsf₁ hsf₂
          (fun h ↦ hnb₁_q h.1) hsol hz₁
        obtain ⟨x₁, x₂, x₃, hx1, hx2, hx3⟩ := homogSol_zmod_of_norm_le_one hz₁ hz₂le hz₃le hsol
        rw [hb₂_eq_one] at hx1 hx2 hx3
        simp only [Int.cast_one, mul_one, one_mul] at hx1 hx2 hx3
        have hq0 : ((n ^ 2 + 1 : ℕ) : ZMod q) = 0 := by rw [hq_eq, ZMod.natCast_self]
        push_cast at hq0
        have hneg_n2 : -((n : ZMod q) ^ 2) = 1 := neg_eq_iff_add_eq_zero.mpr hq0
        by_cases hx30 : x₃ = 0
        · rw [hx30] at hx2
          simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
            sub_zero] at hx2
          have hx1_one : (b₁ : ZMod q) * x₁ ^ 2 = 1 := hx2.trans hneg_n2
          have hx10 : x₁ ≠ 0 := fun h0 ↦ by rw [h0] at hx1_one; simp at hx1_one
          refine ⟨x₁⁻¹, ?_⟩
          calc (b₁ : ZMod q) = ((b₁ : ZMod q) * x₁ ^ 2) * (x₁⁻¹) ^ 2 := by
                rw [sq, sq]; field_simp [hx10]
            _ = x₁⁻¹ * x₁⁻¹ := by rw [hx1_one, one_mul, sq]
        · rw [hq0] at hx3
          have hx3_eq : (b₁ : ZMod q) * x₃ ^ 2 = x₂ ^ 2 := sub_eq_zero.mp hx3
          refine ⟨x₂ * x₃⁻¹, ?_⟩
          calc (b₁ : ZMod q) = ((b₁ : ZMod q) * x₃ ^ 2) * (x₃⁻¹) ^ 2 := by
                rw [sq, sq]; field_simp [hx30]
            _ = x₂ ^ 2 * (x₃⁻¹) ^ 2 := by rw [hx3_eq]
            _ = (x₂ * x₃⁻¹) * (x₂ * x₃⁻¹) := by ring
    obtain ⟨k, rfl⟩ := h2b₁
    have hkpos : 0 < k := by nlinarith
    have hksf : Squarefree k := fun d hd ↦ hsf₁ d (dvd_mul_of_dvd_right hd _)
    have hnk2 : ¬ (2 : ℤ) ∣ k := fun ⟨u, hu⟩ ↦
      (Nat.prime_iff_prime_int.mp Nat.prime_two).not_isUnit (hsf₁ 2 ⟨u, by rw [hu]; ring⟩)
    have hk_sq : ∀ m : ℕ, ∀ y : ℤ, y.natAbs = m → 0 < y → Squarefree y →
        ¬ (2 : ℤ) ∣ y → (∀ p : ℕ, p.Prime → (p : ℤ) ∣ y → (p : ℤ) ∣ (2 : ℤ) * k) →
        IsSquare (y : ZMod q) := by
      intro m
      induction m using Nat.strong_induction_on with
      | ind m ih =>
        intro y hym hypos hysf hny2 hydiv
        rcases eq_or_ne y 1 with rfl | hy1
        · exact ⟨1, by simp⟩
        · have hynat1 : y.natAbs ≠ 1 := by omega
          let p := y.natAbs.minFac
          have hp : p.Prime := Nat.minFac_prime hynat1
          have : Fact p.Prime := ⟨hp⟩
          have hpy_nat : p ∣ y.natAbs := Nat.minFac_dvd y.natAbs
          have hpy : (p : ℤ) ∣ y := Int.ofNat_dvd_left.mpr hpy_nat
          have hp2 : p ≠ 2 := fun h2 ↦ hny2 (by simpa [h2] using hpy)
          obtain ⟨hpn, hpmod, hpq⟩ := hodd_prime_b₁ p hp hp2 (hydiv p hp hpy)
          have hp_mod4 : p % 4 = 1 := by omega
          have hqp_sq : IsSquare (q : ZMod p) := by
            have hn0 : (n : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff n p).mpr hpn
            have hq_mod : (q : ZMod p) = 1 := by
              have hcast : ((n ^ 2 + 1 : ℕ) : ZMod p) = (q : ZMod p) := congrArg Nat.cast hq_eq
              push_cast at hcast; rw [hn0] at hcast; linear_combination -hcast
            rw [hq_mod]; exact ⟨1, by ring⟩
          have hq2 : q ≠ 2 := by omega
          have hpq_sq : IsSquare (p : ZMod q) :=
            (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one hp_mod4 hq2).mp hqp_sq
          obtain ⟨z, hz_eq⟩ := hpy
          have hzpos : 0 < z := by nlinarith [Int.natCast_pos.mpr hp.pos]
          have hzsf : Squarefree z := fun d hd ↦ hysf d (hz_eq ▸ dvd_mul_of_dvd_right hd _)
          have hnz2 : ¬ (2 : ℤ) ∣ z := fun h2z ↦ hny2 (hz_eq ▸ dvd_mul_of_dvd_right h2z _)
          have hzdiv : ∀ r : ℕ, r.Prime → (r : ℤ) ∣ z → (r : ℤ) ∣ (2 : ℤ) * k :=
            fun r hr hrz ↦ hydiv r hr (hz_eq ▸ dvd_mul_of_dvd_right hrz _)
          have hlt : z.natAbs < m := by
            rw [← hym, hz_eq, Int.natAbs_mul, Int.natAbs_natCast]
            exact lt_mul_of_one_lt_left (Int.natAbs_pos.mpr hzpos.ne') hp.one_lt
          obtain ⟨u, hu⟩ := hpq_sq
          obtain ⟨v, hv⟩ := ih z.natAbs hlt z rfl hzpos hzsf hnz2 hzdiv
          refine ⟨u * v, ?_⟩
          rw [hz_eq]; push_cast; rw [hu, hv]; ring
    have hkq_sq : IsSquare (k : ZMod q) :=
      hk_sq k.natAbs k rfl hkpos hksf hnk2 (fun _ _ h ↦ dvd_mul_of_dvd_right h _)
    have hkq0 : (k : ZMod q) ≠ 0 := fun h0 ↦
      hnb₁_q (dvd_mul_of_dvd_right ((ZMod.intCast_zmod_eq_zero_iff_dvd k q).mp h0) _)
    obtain ⟨u, hu⟩ := hb₁_sq
    obtain ⟨v, hv⟩ := hkq_sq
    have hv0 : v ≠ 0 := fun h0 ↦ hkq0 (by rw [hv, h0, mul_zero])
    have h2_sq : IsSquare (2 : ZMod q) := by
      refine ⟨u * v⁻¹, ?_⟩
      have h2k : (2 : ZMod q) * (k : ZMod q) = u * u := by simpa using hu
      calc (2 : ZMod q) = ((2 : ZMod q) * (k : ZMod q)) * (v⁻¹) ^ 2 := by
            rw [hv, sq]; field_simp [hv0]
        _ = (u * v⁻¹) * (u * v⁻¹) := by rw [h2k]; ring
    exact absurd ((ZMod.exists_sq_eq_two_iff (by omega)).mp h2_sq) (by omega)
  exact ⟨hb₂_eq_one, fun p hp hpb₁ ↦
    hodd_prime_b₁ p hp (fun h2 ↦ hnb₁_2 (by simpa [h2] using hpb₁)) hpb₁⟩

end Papers.arxiv_2301_08099
